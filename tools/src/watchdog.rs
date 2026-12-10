//! Pure-`std` Linux memory & timeout watchdog (`oss-proof watchdog`).
//!
//! Replaces `systemd-run --user --scope` with a deterministic process-tree watchdog:
//! - Places the child and all descendants in an isolated process group (`setpgid`)
//!   with `PR_SET_PDEATHSIG = SIGKILL` so orphans cannot survive.
//! - Polls `/proc` every `--poll-ms` (default 100 ms) to compute aggregate
//!   `VmRSS + VmSwap` across the entire descendant tree (including grandchildren
//!   that start new process groups/sessions) AND checks host `MemAvailable` in
//!   `/proc/meminfo`.
//! - Refuses to start (or immediately `SIGKILL`s the entire tree) if either the
//!   tree exceeds `--max-rss-mb` OR host `MemAvailable` drops below
//!   `--min-avail-mb` OR elapsed wall time exceeds `--timeout-secs`.
//! - Zero external crates, zero wrapper scripts.

use std::collections::{HashMap, HashSet, VecDeque};
use std::fs;
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::process::{Command, ExitCode};
use std::thread;
use std::time::{Duration, Instant};

#[cfg(target_os = "linux")]
const PR_SET_PDEATHSIG: i32 = 1;
const SIGKILL: i32 = 9;

unsafe extern "C" {
    fn setpgid(pid: i32, pgid: i32) -> i32;
    fn kill(pid: i32, sig: i32) -> i32;
    #[cfg(target_os = "linux")]
    fn prctl(option: i32, arg2: usize, arg3: usize, arg4: usize, arg5: usize) -> i32;
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Config {
    max_rss_mb: u64,
    min_avail_mb: u64,
    timeout_secs: u64,
    poll_ms: u64,
    verbose: bool,
    cmd: Vec<String>,
}

impl Default for Config {
    fn default() -> Self {
        Self {
            max_rss_mb: 4096,
            min_avail_mb: 2048,
            timeout_secs: 600,
            poll_ms: 100,
            verbose: false,
            cmd: Vec::new(),
        }
    }
}

fn print_usage() {
    eprintln!(
        "\
oss-proof watchdog — Process-tree memory & timeout guard (replaces systemd-run)

Usage: oss-proof watchdog [OPTIONS] -- <COMMAND> [ARGS...]

Options:
  --max-rss-mb <N>     Kill tree if aggregate RSS+Swap > N MiB (default: 4096, 0 = off)
  --min-avail-mb <N>   Refuse/kill if host MemAvailable < N MiB (default: 2048, 0 = off)
  --timeout-secs <N>   Kill tree if wall time > N seconds (default: 600, 0 = off)
  --poll-ms <N>        Polling interval in ms (default: 100)
  --verbose            Print peak tree RSS+Swap and minimum host MemAvailable to stderr
  -h, --help           Show this help message

Exit codes:
  <child>  Child exit code on normal completion
  124      Killed due to wall-clock timeout
  137      Refused to start or killed due to memory limit / host MemAvailable floor"
    );
}

fn parse_u64_flag(flag: &str, val: &str) -> Result<u64, String> {
    val.parse::<u64>()
        .map_err(|_| format!("invalid integer for `{flag}`: `{val}`"))
}

fn parse_args(args: &[String]) -> Result<Option<Config>, String> {
    let mut cfg = Config::default();
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        if a == "--" {
            cfg.cmd = args[i + 1..].to_vec();
            break;
        }
        if matches!(a, "-h" | "--help") {
            return Ok(None);
        }
        if a == "--verbose" {
            cfg.verbose = true;
            i += 1;
            continue;
        }
        let (flag, inline_val) = match a.split_once('=') {
            Some((f, v)) => (f, Some(v)),
            None => (a, None),
        };
        let next_val = |idx: &mut usize| -> Result<String, String> {
            if let Some(v) = inline_val {
                Ok(v.to_string())
            } else if *idx + 1 < args.len() {
                *idx += 1;
                Ok(args[*idx].clone())
            } else {
                Err(format!("missing value for `{flag}`"))
            }
        };
        match flag {
            "--max-rss-mb" => cfg.max_rss_mb = parse_u64_flag(flag, &next_val(&mut i)?)?,
            "--min-avail-mb" => cfg.min_avail_mb = parse_u64_flag(flag, &next_val(&mut i)?)?,
            "--timeout-secs" => cfg.timeout_secs = parse_u64_flag(flag, &next_val(&mut i)?)?,
            "--poll-ms" => {
                let v = parse_u64_flag(flag, &next_val(&mut i)?)?;
                if v == 0 {
                    return Err("`--poll-ms` must be >= 1".to_string());
                }
                cfg.poll_ms = v;
            }
            other if other.starts_with('-') => {
                return Err(format!("unknown option `{other}` (use `--` before command)"));
            }
            _ => {
                cfg.cmd = args[i..].to_vec();
                break;
            }
        }
        i += 1;
    }
    if cfg.cmd.is_empty() {
        return Err("missing command after `--` (try `oss-proof watchdog --help`)".to_string());
    }
    Ok(Some(cfg))
}

/// Parse `(ppid, pgrp)` from Linux `/proc/<pid>/stat`.
/// Uses `rfind(')')` so process names containing spaces or parentheses parse cleanly.
fn parse_proc_stat(content: &str) -> Option<(u32, i32)> {
    let rparen = content.rfind(')')?;
    let rest = content.get(rparen + 1..)?.trim_start();
    let mut fields = rest.split_whitespace();
    let _state = fields.next()?;
    let ppid = fields.next()?.parse::<u32>().ok()?;
    let pgrp = fields.next()?.parse::<i32>().ok()?;
    Some((ppid, pgrp))
}

/// Parse `VmRSS + VmSwap` (in KiB) from Linux `/proc/<pid>/status`.
fn parse_status_mem_kb(content: &str) -> u64 {
    let mut rss_kb: u64 = 0;
    let mut swap_kb: u64 = 0;
    for line in content.lines() {
        if let Some(rest) = line.strip_prefix("VmRSS:") {
            if let Some(num) = rest.split_whitespace().next().and_then(|s| s.parse::<u64>().ok()) {
                rss_kb = num;
            }
        } else if let Some(rest) = line.strip_prefix("VmSwap:") {
            if let Some(num) = rest.split_whitespace().next().and_then(|s| s.parse::<u64>().ok()) {
                swap_kb = num;
            }
        }
    }
    rss_kb.saturating_add(swap_kb)
}

/// Parse `MemAvailable` (in KiB) from Linux `/proc/meminfo`.
fn parse_meminfo_avail_kb(content: &str) -> Option<u64> {
    let mut mem_free: Option<u64> = None;
    let mut buffers: u64 = 0;
    let mut cached: u64 = 0;
    for line in content.lines() {
        if let Some(rest) = line.strip_prefix("MemAvailable:") {
            return rest.split_whitespace().next()?.parse::<u64>().ok();
        } else if let Some(rest) = line.strip_prefix("MemFree:") {
            mem_free = rest.split_whitespace().next().and_then(|s| s.parse::<u64>().ok());
        } else if let Some(rest) = line.strip_prefix("Buffers:") {
            if let Some(n) = rest.split_whitespace().next().and_then(|s| s.parse::<u64>().ok()) {
                buffers = n;
            }
        } else if let Some(rest) = line.strip_prefix("Cached:") {
            if let Some(n) = rest.split_whitespace().next().and_then(|s| s.parse::<u64>().ok()) {
                cached = n;
            }
        }
    }
    mem_free.map(|f| f.saturating_add(buffers).saturating_add(cached))
}

fn read_host_avail_kb() -> Option<u64> {
    let content = fs::read_to_string("/proc/meminfo").ok()?;
    parse_meminfo_avail_kb(&content)
}

/// Collect every PID belonging to `root_pid`'s descendant tree or process group `root_pgid`.
fn collect_tree_pids(root_pid: u32, root_pgid: i32) -> Vec<u32> {
    let mut children: HashMap<u32, Vec<u32>> = HashMap::new();
    let mut in_group: Vec<u32> = Vec::new();
    let Ok(entries) = fs::read_dir("/proc") else {
        return vec![root_pid];
    };
    for entry in entries.flatten() {
        let name = entry.file_name();
        let Some(name_str) = name.to_str() else {
            continue;
        };
        let Ok(pid) = name_str.parse::<u32>() else {
            continue;
        };
        let stat_path = format!("/proc/{pid}/stat");
        let Ok(stat) = fs::read_to_string(&stat_path) else {
            continue;
        };
        let Some((ppid, pgrp)) = parse_proc_stat(&stat) else {
            continue;
        };
        children.entry(ppid).or_default().push(pid);
        if pgrp == root_pgid {
            in_group.push(pid);
        }
    }
    let mut seen: HashSet<u32> = HashSet::new();
    let mut q: VecDeque<u32> = VecDeque::new();
    seen.insert(root_pid);
    q.push_back(root_pid);
    for pid in in_group {
        if seen.insert(pid) {
            q.push_back(pid);
        }
    }
    let mut out = Vec::new();
    while let Some(pid) = q.pop_front() {
        out.push(pid);
        if let Some(kids) = children.get(&pid) {
            for &kid in kids {
                if seen.insert(kid) {
                    q.push_back(kid);
                }
            }
        }
    }
    out
}

fn measure_tree_mem_kb(root_pid: u32, root_pgid: i32) -> (u64, usize) {
    let pids = collect_tree_pids(root_pid, root_pgid);
    let mut total_kb: u64 = 0;
    let mut live: usize = 0;
    for pid in pids {
        let status_path = format!("/proc/{pid}/status");
        if let Ok(content) = fs::read_to_string(&status_path) {
            total_kb = total_kb.saturating_add(parse_status_mem_kb(&content));
            live += 1;
        }
    }
    (total_kb, live)
}

/// `root_pgid` of a process that is not a group leader of its own: only `root_pid` and its
/// descendants are killed, the group it shares with others is left alone.
pub(crate) const NO_PROCESS_GROUP: i32 = -1;

/// `SIGKILL` the process group `root_pgid` (if positive), `root_pid` and every descendant of it.
pub(crate) fn kill_tree(root_pid: u32, root_pgid: i32) {
    let pids = collect_tree_pids(root_pid, root_pgid);
    unsafe {
        if root_pgid > 0 {
            let _ = kill(-root_pgid, SIGKILL);
        }
        for &pid in &pids {
            if pid > 0 && pid <= i32::MAX as u32 {
                let _ = kill(pid as i32, SIGKILL);
            }
        }
    }
    thread::sleep(Duration::from_millis(25));
    // Second sweep for any child spawned mid-kill.
    let stragglers = collect_tree_pids(root_pid, root_pgid);
    unsafe {
        if root_pgid > 0 {
            let _ = kill(-root_pgid, SIGKILL);
        }
        for pid in stragglers {
            if pid > 0 && pid <= i32::MAX as u32 {
                let _ = kill(pid as i32, SIGKILL);
            }
        }
    }
}

pub fn run_from_args(args: &[String]) -> ExitCode {
    let cfg = match parse_args(args) {
        Ok(Some(c)) => c,
        Ok(None) => {
            print_usage();
            return ExitCode::SUCCESS;
        }
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(2);
        }
    };

    // Pre-flight host memory guard: refuse to launch heavy jobs when host RAM is already low.
    if cfg.min_avail_mb > 0 {
        if let Some(avail_kb) = read_host_avail_kb() {
            let avail_mb = avail_kb / 1024;
            if avail_mb < cfg.min_avail_mb {
                eprintln!(
                    "[watchdog] REFUSED TO START `{}`: host MemAvailable={} MiB < floor {} MiB",
                    cfg.cmd[0], avail_mb, cfg.min_avail_mb
                );
                return ExitCode::from(137);
            }
        }
    }

    let mut command = Command::new(&cfg.cmd[0]);
    command.args(&cfg.cmd[1..]);
    unsafe {
        command.pre_exec(|| {
            let _ = setpgid(0, 0);
            #[cfg(target_os = "linux")]
            {
                let _ = prctl(PR_SET_PDEATHSIG, SIGKILL as usize, 0, 0, 0);
            }
            Ok(())
        });
    }

    let mut child = match command.spawn() {
        Ok(c) => c,
        Err(e) => {
            eprintln!("[watchdog] failed to spawn `{}`: {e}", cfg.cmd[0]);
            return ExitCode::from(127);
        }
    };

    let root_pid = child.id();
    let root_pgid = root_pid as i32;
    let start = Instant::now();
    let poll_dur = Duration::from_millis(cfg.poll_ms);
    let max_rss_kb = cfg.max_rss_mb.saturating_mul(1024);
    let min_avail_kb = cfg.min_avail_mb.saturating_mul(1024);

    let mut peak_kb: u64 = 0;
    let mut min_avail_seen_kb: u64 = u64::MAX;

    loop {
        match child.try_wait() {
            Ok(Some(status)) => {
                if cfg.verbose {
                    let avail_msg = if min_avail_seen_kb == u64::MAX {
                        "n/a".to_string()
                    } else {
                        format!("{} MiB", min_avail_seen_kb / 1024)
                    };
                    eprintln!(
                        "[watchdog] done in {:.2}s (peak tree RSS+Swap={} MiB, min host MemAvailable={})",
                        start.elapsed().as_secs_f64(),
                        peak_kb / 1024,
                        avail_msg
                    );
                }
                if let Some(code) = status.code() {
                    return ExitCode::from((code & 0xff) as u8);
                }
                if let Some(sig) = status.signal() {
                    return ExitCode::from(((128 + sig) & 0xff) as u8);
                }
                return ExitCode::FAILURE;
            }
            Ok(None) => {}
            Err(e) => {
                eprintln!("[watchdog] wait error: {e}");
                kill_tree(root_pid, root_pgid);
                let _ = child.wait();
                return ExitCode::FAILURE;
            }
        }

        let (tree_kb, live_procs) = measure_tree_mem_kb(root_pid, root_pgid);
        if tree_kb > peak_kb {
            peak_kb = tree_kb;
        }
        let host_avail_kb = read_host_avail_kb();
        if let Some(av) = host_avail_kb {
            if av < min_avail_seen_kb {
                min_avail_seen_kb = av;
            }
        }

        if cfg.max_rss_mb > 0 && tree_kb > max_rss_kb {
            let av_mb = host_avail_kb.map(|k| k / 1024).unwrap_or(0);
            eprintln!(
                "[watchdog] KILLED `{}`: tree RSS+Swap={} MiB ({} procs) > max {} MiB (host MemAvailable={} MiB)",
                cfg.cmd[0],
                tree_kb / 1024,
                live_procs,
                cfg.max_rss_mb,
                av_mb
            );
            kill_tree(root_pid, root_pgid);
            let _ = child.wait();
            return ExitCode::from(137);
        }

        if cfg.min_avail_mb > 0 {
            if let Some(av) = host_avail_kb {
                if av < min_avail_kb {
                    eprintln!(
                        "[watchdog] KILLED `{}`: host MemAvailable={} MiB < floor {} MiB (tree RSS+Swap={} MiB, {} procs)",
                        cfg.cmd[0],
                        av / 1024,
                        cfg.min_avail_mb,
                        tree_kb / 1024,
                        live_procs
                    );
                    kill_tree(root_pid, root_pgid);
                    let _ = child.wait();
                    return ExitCode::from(137);
                }
            }
        }

        if cfg.timeout_secs > 0 && start.elapsed().as_secs() >= cfg.timeout_secs {
            eprintln!(
                "[watchdog] KILLED `{}`: timeout {}s exceeded (peak tree RSS+Swap={} MiB)",
                cfg.cmd[0],
                cfg.timeout_secs,
                peak_kb / 1024
            );
            kill_tree(root_pid, root_pgid);
            let _ = child.wait();
            return ExitCode::from(124);
        }

        thread::sleep(poll_dur);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn s(xs: &[&str]) -> Vec<String> {
        xs.iter().map(|x| x.to_string()).collect()
    }

    #[test]
    fn test_parse_proc_stat_with_parens_and_spaces() {
        let line = "12345 (foo (bar) baz) S 999 12340 12340 0 -1 4194304";
        assert_eq!(parse_proc_stat(line), Some((999, 12340)));
    }

    #[test]
    fn test_parse_status_mem_kb_sums_rss_and_swap() {
        let status = "Name:\tlean\nVmPeak:\t4000000 kB\nVmRSS:\t 120000 kB\nVmSwap:\t  30000 kB\n";
        assert_eq!(parse_status_mem_kb(status), 150000);
    }

    #[test]
    fn test_parse_meminfo_avail_kb() {
        let mi = "MemTotal:       30000000 kB\nMemFree:         2000000 kB\nMemAvailable:   14000000 kB\n";
        assert_eq!(parse_meminfo_avail_kb(mi), Some(14000000));
    }

    #[test]
    fn test_parse_args_defaults_and_flags() {
        let cfg = parse_args(&s(&[
            "--max-rss-mb",
            "3072",
            "--min-avail-mb=1536",
            "--timeout-secs",
            "120",
            "--poll-ms",
            "50",
            "--verbose",
            "--",
            "echo",
            "hi",
        ]))
        .unwrap()
        .unwrap();
        assert_eq!(cfg.max_rss_mb, 3072);
        assert_eq!(cfg.min_avail_mb, 1536);
        assert_eq!(cfg.timeout_secs, 120);
        assert_eq!(cfg.poll_ms, 50);
        assert!(cfg.verbose);
        assert_eq!(cfg.cmd, s(&["echo", "hi"]));
    }

    #[test]
    fn test_watchdog_runs_normal_command_and_enforces_timeout() {
        let rc = run_from_args(&s(&["--max-rss-mb", "4096", "--min-avail-mb", "0", "--", "true"]));
        assert_eq!(rc, ExitCode::SUCCESS);

        let rc_to = run_from_args(&s(&[
            "--max-rss-mb",
            "4096",
            "--min-avail-mb",
            "0",
            "--timeout-secs",
            "1",
            "--poll-ms",
            "20",
            "--",
            "sleep",
            "5",
        ]));
        assert_eq!(rc_to, ExitCode::from(124));
    }
}
