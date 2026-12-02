//! Bounded-concurrency, bounded-RSS Linux Lean 4 verification runner.
//!
//! Executes `lake env lean -DwarningAsError=true <file>` on synthesized Lean 4 proof files with:
//!   - Pre-flight soundness check rejecting `sorry`, `admit`, and custom `axiom` outside comments/strings;
//!   - Per-child process-tree `VmRSS` monitoring via Linux `/proc/<pid>/status`;
//!   - Strict wall-clock timeout and RSS termination;
//!   - Bounded worker concurrency via `std::thread::scope`.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::env;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::thread;
use std::time::{Duration, Instant};

use crate::json::JsonValue;
use crate::parser::{tokenize, TokKind};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VerifyStatus {
    Pass,
    Fail,
    Timeout,
    Oom,
    SoundnessViolation,
}

impl VerifyStatus {
    pub fn as_str(self) -> &'static str {
        match self {
            VerifyStatus::Pass => "pass",
            VerifyStatus::Fail => "fail",
            VerifyStatus::Timeout => "timeout",
            VerifyStatus::Oom => "oom",
            VerifyStatus::SoundnessViolation => "soundness_violation",
        }
    }
}

#[derive(Debug, Clone)]
pub struct VerifyFileResult {
    pub file: PathBuf,
    pub status: VerifyStatus,
    pub exit_code: Option<i32>,
    pub elapsed_sec: f64,
    pub peak_rss_mb: f64,
    pub diagnostic: String,
}

#[derive(Debug, Clone)]
pub struct VerifySummary {
    pub total: usize,
    pub passed: usize,
    pub failed: usize,
    pub timed_out: usize,
    pub oom: usize,
    pub soundness_violations: usize,
    pub wall_sec: f64,
    pub sum_verify_sec: f64,
    pub peak_rss_mb: f64,
    pub results: Vec<VerifyFileResult>,
}

/// Check Lean source for `sorry`, `admit`, or custom `axiom` outside comments and string literals.
pub fn check_soundness(src: &str) -> Option<String> {
    let tokens = tokenize(src);
    for (idx, tok) in tokens.iter().enumerate() {
        if tok.kind != TokKind::Ident {
            continue;
        }
        match tok.text(src) {
            "sorry" => return Some("soundness violation: proof contains `sorry`".to_string()),
            "admit" => return Some("soundness violation: proof contains `admit`".to_string()),
            "axiom" => {
                // Top-level or visibility-qualified `axiom` declaration
                let is_decl = tok.at_line_start
                    || (idx > 0
                        && tokens[idx - 1].kind == TokKind::Ident
                        && matches!(tokens[idx - 1].text(src), "private" | "protected"));
                if is_decl {
                    return Some("soundness violation: proof introduces custom `axiom`".to_string());
                }
            }
            _ => {}
        }
    }
    None
}

/// Read `PPid` and `VmRSS` (in KiB) from `/proc/<pid>/status`.
pub fn parse_proc_status(status_text: &str) -> (Option<u32>, u64) {
    let mut ppid = None;
    let mut rss_kb = 0u64;
    for line in status_text.lines() {
        if let Some(rest) = line.strip_prefix("PPid:") {
            ppid = rest.trim().parse::<u32>().ok();
        } else if let Some(rest) = line.strip_prefix("VmRSS:") {
            if let Some(num_str) = rest.split_whitespace().next() {
                rss_kb = num_str.parse::<u64>().unwrap_or(0);
            }
        }
    }
    (ppid, rss_kb)
}

/// Collect `root_pid` and all its descendant PIDs on Linux, returning `(tree_pids, total_rss_mb)`.
pub fn read_process_tree_rss_mb(root_pid: u32) -> (Vec<u32>, f64) {
    let mut ppid_children: HashMap<u32, Vec<u32>> = HashMap::new();
    let mut rss_by_pid: HashMap<u32, u64> = HashMap::new();

    if let Ok(entries) = fs::read_dir("/proc") {
        for entry in entries.flatten() {
            let fname = entry.file_name();
            let Some(name_str) = fname.to_str() else {
                continue;
            };
            let Ok(pid) = name_str.parse::<u32>() else {
                continue;
            };
            let status_path = entry.path().join("status");
            let Ok(content) = fs::read_to_string(status_path) else {
                continue;
            };
            let (ppid_opt, rss_kb) = parse_proc_status(&content);
            rss_by_pid.insert(pid, rss_kb);
            if let Some(ppid) = ppid_opt {
                ppid_children.entry(ppid).or_default().push(pid);
            }
        }
    }

    let mut stack = vec![root_pid];
    let mut visited = HashSet::new();
    let mut total_kb = 0u64;
    let mut tree_pids = Vec::new();

    while let Some(pid) = stack.pop() {
        if !visited.insert(pid) {
            continue;
        }
        if let Some(&kb) = rss_by_pid.get(&pid) {
            total_kb += kb;
            tree_pids.push(pid);
        }
        if let Some(kids) = ppid_children.get(&pid) {
            for &k in kids {
                stack.push(k);
            }
        }
    }

    (tree_pids, total_kb as f64 / 1024.0)
}

fn terminate_process_tree(root_pid: u32) {
    let (pids, _) = read_process_tree_rss_mb(root_pid);
    if pids.is_empty() {
        return;
    }
    // Send SIGTERM to descendants first, then SIGKILL
    let mut args_term = vec!["-TERM".to_string()];
    for &p in &pids {
        args_term.push(p.to_string());
    }
    let _ = Command::new("kill")
        .args(&args_term)
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status();

    thread::sleep(Duration::from_millis(150));

    let (still_alive, _) = read_process_tree_rss_mb(root_pid);
    if !still_alive.is_empty() {
        let mut args_kill = vec!["-KILL".to_string()];
        for &p in &still_alive {
            args_kill.push(p.to_string());
        }
        let _ = Command::new("kill")
            .args(&args_kill)
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
    }
}

fn extract_diagnostic(stdout: &str, stderr: &str, max_chars: usize) -> String {
    let mut combined = String::new();
    if !stdout.trim().is_empty() {
        combined.push_str(stdout.trim());
    }
    if !stderr.trim().is_empty() {
        if !combined.is_empty() {
            combined.push('\n');
        }
        combined.push_str(stderr.trim());
    }
    if combined.is_empty() {
        return String::new();
    }
    let lines: Vec<&str> = combined.lines().collect();
    let start_idx = lines
        .iter()
        .position(|l| l.contains("error:"))
        .unwrap_or(0);
    let snippet = lines[start_idx..].join("\n");
    if snippet.len() > max_chars {
        let mut cut = max_chars;
        while cut > 0 && !snippet.is_char_boundary(cut) {
            cut -= 1;
        }
        format!("{}\n... [truncated]", &snippet[..cut])
    } else {
        snippet
    }
}

fn build_lean_env_path() -> String {
    let cur = env::var("PATH").unwrap_or_default();
    if let Ok(home) = env::var("HOME") {
        let elan_bin = format!("{}/.elan/bin", home);
        if !cur.split(':').any(|p| p == elan_bin) {
            return if cur.is_empty() {
                elan_bin
            } else {
                format!("{}:{}", elan_bin, cur)
            };
        }
    }
    cur
}

pub fn verify_single_file(
    lean_file: &Path,
    lean_cwd: &Path,
    max_rss_mb: f64,
    timeout_s: u64,
) -> VerifyFileResult {
    let t0 = Instant::now();
    let src = match fs::read_to_string(lean_file) {
        Ok(s) => s,
        Err(e) => {
            return VerifyFileResult {
                file: lean_file.to_path_buf(),
                status: VerifyStatus::Fail,
                exit_code: None,
                elapsed_sec: t0.elapsed().as_secs_f64(),
                peak_rss_mb: 0.0,
                diagnostic: format!("I/O error reading {}: {}", lean_file.display(), e),
            };
        }
    };

    if let Some(violation) = check_soundness(&src) {
        return VerifyFileResult {
            file: lean_file.to_path_buf(),
            status: VerifyStatus::SoundnessViolation,
            exit_code: Some(2),
            elapsed_sec: t0.elapsed().as_secs_f64(),
            peak_rss_mb: 0.0,
            diagnostic: violation,
        };
    }

    let abs_file = lean_file
        .canonicalize()
        .unwrap_or_else(|_| lean_file.to_path_buf());
    let path_env = build_lean_env_path();

    let mut child = match Command::new("lake")
        .args(["env", "lean", "-DwarningAsError=true"])
        .arg(&abs_file)
        .current_dir(lean_cwd)
        .env("PATH", path_env)
        .env("LEAN_NUM_THREADS", "1")
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    {
        Ok(c) => c,
        Err(e) => {
            return VerifyFileResult {
                file: lean_file.to_path_buf(),
                status: VerifyStatus::Fail,
                exit_code: None,
                elapsed_sec: t0.elapsed().as_secs_f64(),
                peak_rss_mb: 0.0,
                diagnostic: format!("failed to spawn `lake env lean`: {}", e),
            };
        }
    };

    let pid = child.id();
    let mut stdout_pipe = child.stdout.take();
    let mut stderr_pipe = child.stderr.take();

    let out_handle = thread::spawn(move || {
        let mut buf = String::new();
        if let Some(ref mut p) = stdout_pipe {
            let _ = p.read_to_string(&mut buf);
        }
        buf
    });
    let err_handle = thread::spawn(move || {
        let mut buf = String::new();
        if let Some(ref mut p) = stderr_pipe {
            let _ = p.read_to_string(&mut buf);
        }
        buf
    });

    let mut peak_rss_mb = 0.0f64;
    let mut killed_reason: Option<VerifyStatus> = None;
    let timeout = Duration::from_secs(timeout_s.max(1));

    let exit_status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break Some(st),
            Ok(None) => {
                let (_, rss_mb) = read_process_tree_rss_mb(pid);
                if rss_mb > peak_rss_mb {
                    peak_rss_mb = rss_mb;
                }
                if max_rss_mb > 0.0 && rss_mb > max_rss_mb {
                    killed_reason = Some(VerifyStatus::Oom);
                    terminate_process_tree(pid);
                    let _ = child.kill();
                    let _ = child.wait();
                    break None;
                }
                if t0.elapsed() > timeout {
                    killed_reason = Some(VerifyStatus::Timeout);
                    terminate_process_tree(pid);
                    let _ = child.kill();
                    let _ = child.wait();
                    break None;
                }
                thread::sleep(Duration::from_millis(50));
            }
            Err(_) => {
                break None;
            }
        }
    };

    let stdout_str = out_handle.join().unwrap_or_default();
    let stderr_str = err_handle.join().unwrap_or_default();
    let elapsed_sec = t0.elapsed().as_secs_f64();

    if let Some(reason) = killed_reason {
        let msg = match reason {
            VerifyStatus::Oom => format!(
                "terminated: process tree RSS {:.1} MB exceeded limit {:.1} MB",
                peak_rss_mb, max_rss_mb
            ),
            VerifyStatus::Timeout => format!("terminated: timed out after {}s", timeout_s),
            _ => String::new(),
        };
        let extra = extract_diagnostic(&stdout_str, &stderr_str, 800);
        let diagnostic = if extra.is_empty() {
            msg
        } else {
            format!("{}\n{}", msg, extra)
        };
        return VerifyFileResult {
            file: lean_file.to_path_buf(),
            status: reason,
            exit_code: None,
            elapsed_sec,
            peak_rss_mb,
            diagnostic,
        };
    }

    let code = exit_status.and_then(|s| s.code());
    let ok = exit_status.map(|s| s.success()).unwrap_or(false);
    let diagnostic = if ok {
        String::new()
    } else {
        extract_diagnostic(&stdout_str, &stderr_str, 1600)
    };
    VerifyFileResult {
        file: lean_file.to_path_buf(),
        status: if ok { VerifyStatus::Pass } else { VerifyStatus::Fail },
        exit_code: code,
        elapsed_sec,
        peak_rss_mb,
        diagnostic,
    }
}

pub fn discover_verify_files(target: &Path) -> Result<Vec<PathBuf>, String> {
    let mut files = Vec::new();
    if target.is_file() {
        files.push(target.to_path_buf());
        return Ok(files);
    }
    if !target.is_dir() {
        return Err(format!("verify target does not exist: {}", target.display()));
    }
    fn walk(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
        let entries = fs::read_dir(dir)
            .map_err(|e| format!("failed to read {}: {}", dir.display(), e))?;
        let mut paths = Vec::new();
        for e in entries {
            paths.push(e.map_err(|e| format!("read_dir error: {}", e))?.path());
        }
        paths.sort();
        for p in paths {
            if p.is_dir() {
                walk(&p, out)?;
            } else if p.extension().and_then(|s| s.to_str()) == Some("lean") {
                out.push(p);
            }
        }
        Ok(())
    }
    walk(target, &mut files)?;
    files.sort();
    Ok(files)
}

pub fn verify_directory(
    target: &Path,
    lean_cwd: &Path,
    jobs: usize,
    max_rss_mb: f64,
    timeout_s: u64,
) -> Result<VerifySummary, String> {
    let wall_t0 = Instant::now();
    let files = discover_verify_files(target)?;
    let total = files.len();
    if total == 0 {
        return Ok(VerifySummary {
            total: 0,
            passed: 0,
            failed: 0,
            timed_out: 0,
            oom: 0,
            soundness_violations: 0,
            wall_sec: 0.0,
            sum_verify_sec: 0.0,
            peak_rss_mb: 0.0,
            results: Vec::new(),
        });
    }

    let worker_count = jobs.max(1).min(total);
    let results: Vec<VerifyFileResult> = if worker_count == 1 {
        files
            .iter()
            .map(|f| verify_single_file(f, lean_cwd, max_rss_mb, timeout_s))
            .collect()
    } else {
        let next_idx = Mutex::new(0usize);
        let slots: Vec<Mutex<Option<VerifyFileResult>>> =
            (0..total).map(|_| Mutex::new(None)).collect();
        thread::scope(|s| {
            for _ in 0..worker_count {
                let next_idx = &next_idx;
                let slots = &slots;
                let files_ref = &files;
                s.spawn(move || loop {
                    let idx = {
                        let mut g = next_idx.lock().unwrap();
                        if *g >= files_ref.len() {
                            break;
                        }
                        let cur = *g;
                        *g += 1;
                        cur
                    };
                    let r = verify_single_file(&files_ref[idx], lean_cwd, max_rss_mb, timeout_s);
                    *slots[idx].lock().unwrap() = Some(r);
                });
            }
        });
        slots
            .into_iter()
            .map(|sl| sl.into_inner().unwrap().unwrap())
            .collect()
    };

    let mut passed = 0usize;
    let mut failed = 0usize;
    let mut timed_out = 0usize;
    let mut oom = 0usize;
    let mut soundness_violations = 0usize;
    let mut sum_verify_sec = 0.0f64;
    let mut peak_rss_mb = 0.0f64;

    for r in &results {
        match r.status {
            VerifyStatus::Pass => passed += 1,
            VerifyStatus::Fail => failed += 1,
            VerifyStatus::Timeout => timed_out += 1,
            VerifyStatus::Oom => oom += 1,
            VerifyStatus::SoundnessViolation => soundness_violations += 1,
        }
        sum_verify_sec += r.elapsed_sec;
        if r.peak_rss_mb > peak_rss_mb {
            peak_rss_mb = r.peak_rss_mb;
        }
    }

    Ok(VerifySummary {
        total,
        passed,
        failed,
        timed_out,
        oom,
        soundness_violations,
        wall_sec: wall_t0.elapsed().as_secs_f64(),
        sum_verify_sec,
        peak_rss_mb,
        results,
    })
}

pub fn verify_summary_to_json(summary: &VerifySummary) -> JsonValue {
    let mut by_dir: BTreeMap<String, (usize, usize)> = BTreeMap::new();
    for r in &summary.results {
        let dir_name = r
            .file
            .parent()
            .and_then(|p| p.file_name())
            .and_then(|s| s.to_str())
            .unwrap_or("root")
            .to_string();
        let entry = by_dir.entry(dir_name).or_insert((0, 0));
        entry.0 += 1;
        if r.status == VerifyStatus::Pass {
            entry.1 += 1;
        }
    }

    JsonValue::obj([
        ("total_files", JsonValue::usize(summary.total)),
        ("passed", JsonValue::usize(summary.passed)),
        ("failed", JsonValue::usize(summary.failed)),
        ("timed_out", JsonValue::usize(summary.timed_out)),
        ("oom", JsonValue::usize(summary.oom)),
        ("soundness_violations", JsonValue::usize(summary.soundness_violations)),
        ("wall_sec", JsonValue::f64_round(summary.wall_sec, 3)),
        ("sum_verify_sec", JsonValue::f64_round(summary.sum_verify_sec, 3)),
        ("peak_rss_mb", JsonValue::f64_round(summary.peak_rss_mb, 1)),
        (
            "by_project",
            JsonValue::obj(by_dir.iter().map(|(k, &(tot, pass))| {
                (
                    k.as_str(),
                    JsonValue::obj([
                        ("total", JsonValue::usize(tot)),
                        ("passed", JsonValue::usize(pass)),
                        ("failed", JsonValue::usize(tot - pass)),
                    ]),
                )
            })),
        ),
        (
            "files",
            JsonValue::arr(summary.results.iter().map(|r| {
                JsonValue::obj([
                    ("file", JsonValue::str(r.file.display().to_string())),
                    ("status", JsonValue::str(r.status.as_str())),
                    (
                        "exit_code",
                        match r.exit_code {
                            Some(c) => JsonValue::Int(c as i64),
                            None => JsonValue::Null,
                        },
                    ),
                    ("elapsed_sec", JsonValue::f64_round(r.elapsed_sec, 3)),
                    ("peak_rss_mb", JsonValue::f64_round(r.peak_rss_mb, 1)),
                    ("diagnostic", JsonValue::str(&r.diagnostic)),
                ])
            })),
        ),
    ])
}
