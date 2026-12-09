//! Whole-stack `Core.IR` translation, CLI-reachability call graph, Lean footprint ledger,
//! and Core-IR memory-safety hazard scanner (`oss-proof footprint`).
//!
//! Pure-`std` Rust (zero external crates).

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::thread;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use crate::c2lean::json::{parse_str, JsonValue};

fn print_usage() {
    eprintln!(
        "\
Usage: oss-proof footprint <SUBCOMMAND> [OPTIONS]

Subcommands:
  translate   Translate C projects (compile_commands.json / cmds.tsv) into Core-IR JSON
              Options:
                --out <dir>                    Output IR root directory (required)
                --jobs <N>                     Parallel workers (default: 8)
                --cc <proj>=<compile_cmds.json>  CMake/Meson compile_commands.json (repeatable)
                --cmds <proj>=<cmds.tsv>       TSV lines: dir<TAB>file.c<TAB>cmdline (repeatable)
                --extra-cflag <proj>=<flag>    Extra flag for project (repeatable)
  analyze     Build CLI-reachable call graph, Lean footprint ledger, and Core-IR hazard report
              Options:
                --ir <dir>                     IR root directory (required)
                --proof-dir <dir>              Lean proof dir to scan (default: lean/Projects/Curl/Proof)
                --entry <fn>                   Entry symbol name (default: main)
                --top <N>                      Top risky unverified functions to show (default: 50)
                --project <name>               Filter output to one project (optional)
                --hazards                      Emit Core-IR memory-safety hazard list"
    );
}

fn split_shell_words(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut in_single = false;
    let mut in_double = false;
    let mut escaped = false;
    let mut has_tok = false;
    for ch in s.chars() {
        if escaped {
            cur.push(ch);
            escaped = false;
            has_tok = true;
            continue;
        }
        if in_single {
            if ch == '\'' {
                in_single = false;
            } else {
                cur.push(ch);
            }
            has_tok = true;
            continue;
        }
        if in_double {
            if ch == '"' {
                in_double = false;
            } else if ch == '\\' {
                escaped = true;
            } else {
                cur.push(ch);
            }
            has_tok = true;
            continue;
        }
        match ch {
            '\\' => {
                escaped = true;
                has_tok = true;
            }
            '\'' => {
                in_single = true;
                has_tok = true;
            }
            '"' => {
                in_double = true;
                has_tok = true;
            }
            c if c.is_whitespace() => {
                if has_tok {
                    out.push(std::mem::take(&mut cur));
                    has_tok = false;
                }
            }
            c => {
                cur.push(c);
                has_tok = true;
            }
        }
    }
    if has_tok {
        out.push(cur);
    }
    out
}

fn filter_clang_flags(words: &[String], dir: &Path) -> Vec<String> {
    let mut out = Vec::new();
    let mut i = 0;
    let resolve = |p: &str| -> String {
        let pb = Path::new(p);
        if pb.is_absolute() {
            p.to_string()
        } else {
            dir.join(pb).to_string_lossy().into_owned()
        }
    };
    while i < words.len() {
        let w = words[i].as_str();
        if w == "-I" || w == "-isystem" || w == "-iquote" || w == "-include" {
            if let Some(next) = words.get(i + 1) {
                out.push(w.to_string());
                out.push(resolve(next));
                i += 2;
                continue;
            }
        } else if w == "-D" || w == "-U" {
            if let Some(next) = words.get(i + 1) {
                out.push(w.to_string());
                out.push(next.clone());
                i += 2;
                continue;
            }
        } else if let Some(rest) = w.strip_prefix("-I") {
            if !rest.is_empty() {
                out.push(format!("-I{}", resolve(rest)));
            }
        } else if let Some(rest) = w.strip_prefix("-isystem") {
            if !rest.is_empty() {
                out.push("-isystem".to_string());
                out.push(resolve(rest));
            }
        } else if let Some(rest) = w.strip_prefix("-iquote") {
            if !rest.is_empty() {
                out.push("-iquote".to_string());
                out.push(resolve(rest));
            }
        } else if w.starts_with("-D") || w.starts_with("-U") || w.starts_with("-std=") {
            out.push(w.to_string());
        } else if w == "-o" || w == "-MF" || w == "-MT" || w == "-MQ" || w == "-c" {
            i += 2;
            continue;
        }
        i += 1;
    }
    // zstd's `-DZSTD_DISABLE_ASM` disables `.S` assembly loops, but leaves `DYNAMIC_BMI2=1`
    // enabled on x86_64 (`lib/common/portability_macros.h`), which invokes inline `cpuid`
    // assembly in `lib/common/cpu.h`. Pair with `-DDYNAMIC_BMI2=0` unless explicitly set.
    let has_zstd_disable_asm = out.iter().any(|f| {
        matches!(
            f.as_str(),
            "-DZSTD_DISABLE_ASM" | "-DZSTD_DISABLE_ASM=1" | "ZSTD_DISABLE_ASM" | "ZSTD_DISABLE_ASM=1"
        )
    });
    let has_dynamic_bmi2 = out.iter().any(|f| {
        f == "-DDYNAMIC_BMI2"
            || f.starts_with("-DDYNAMIC_BMI2=")
            || f == "DYNAMIC_BMI2"
            || f.starts_with("DYNAMIC_BMI2=")
    });
    if has_zstd_disable_asm && !has_dynamic_bmi2 {
        out.push("-DDYNAMIC_BMI2=0".to_string());
    }
    out
}

struct TranslateJob {
    proj: String,
    dir: PathBuf,
    cfile: PathBuf,
    stem: String,
    cflags: Vec<String>,
    out_json: PathBuf,
}

fn mtime_of(p: &Path) -> Option<SystemTime> {
    fs::metadata(p).ok()?.modified().ok()
}

fn sanitize_stem(cfile: &Path, seen: &mut HashSet<String>) -> String {
    let parts: Vec<String> = cfile
        .components()
        .rev()
        .take(3)
        .map(|c| c.as_os_str().to_string_lossy().into_owned())
        .collect();
    let raw = parts
        .into_iter()
        .rev()
        .collect::<Vec<_>>()
        .join("__");
    let base: String = raw
        .strip_suffix(".c")
        .unwrap_or(&raw)
        .chars()
        .map(|ch| if ch.is_ascii_alphanumeric() || ch == '_' { ch } else { '_' })
        .collect();
    if seen.insert(base.clone()) {
        return base;
    }
    let mut k = 2usize;
    loop {
        let cand = format!("{base}_{k}");
        if seen.insert(cand.clone()) {
            return cand;
        }
        k += 1;
    }
}

fn collect_from_cc(
    proj: &str,
    cc_path: &Path,
    out_root: &Path,
    extra_flags: &[String],
) -> Result<Vec<TranslateJob>, String> {
    let raw = fs::read_to_string(cc_path)
        .map_err(|e| format!("failed to read {}: {e}", cc_path.display()))?;
    let val = parse_str(&raw).map_err(|e| format!("JSON parse error in {}: {e}", cc_path.display()))?;
    let entries = val
        .as_array()
        .ok_or_else(|| format!("{} is not a JSON array", cc_path.display()))?;
    let proj_dir = out_root.join(proj);
    let mut jobs = Vec::new();
    let mut seen_files: HashSet<PathBuf> = HashSet::new();
    let mut seen_stems: HashSet<String> = HashSet::new();
    for entry in entries {
        let dir_s = entry.get_str("directory").unwrap_or(".");
        let file_s = match entry.get_str("file") {
            Some(s) => s,
            None => continue,
        };
        if !file_s.ends_with(".c") {
            continue;
        }
        let dir = PathBuf::from(dir_s);
        let raw_c = if Path::new(file_s).is_absolute() {
            PathBuf::from(file_s)
        } else {
            dir.join(file_s)
        };
        let cfile = raw_c.canonicalize().unwrap_or(raw_c);
        if !cfile.is_file() || !seen_files.insert(cfile.clone()) {
            continue;
        }
        let words: Vec<String> = if let Some(args) = entry.get_array("arguments") {
            args.iter()
                .filter_map(|v| v.as_str().map(String::from))
                .collect()
        } else if let Some(cmd) = entry.get_str("command") {
            split_shell_words(cmd)
        } else {
            Vec::new()
        };
        let mut cflags = filter_clang_flags(&words, &dir);
        cflags.extend(extra_flags.iter().cloned());
        let stem = sanitize_stem(&cfile, &mut seen_stems);
        let out_json = proj_dir.join(format!("{stem}.json"));
        jobs.push(TranslateJob {
            proj: proj.to_string(),
            dir,
            cfile,
            stem,
            cflags,
            out_json,
        });
    }
    Ok(jobs)
}

fn collect_from_cmds(
    proj: &str,
    cmds_path: &Path,
    out_root: &Path,
    extra_flags: &[String],
) -> Result<Vec<TranslateJob>, String> {
    let raw = fs::read_to_string(cmds_path)
        .map_err(|e| format!("failed to read {}: {e}", cmds_path.display()))?;
    let proj_dir = out_root.join(proj);
    let mut jobs = Vec::new();
    let mut seen_files: HashSet<PathBuf> = HashSet::new();
    let mut seen_stems: HashSet<String> = HashSet::new();
    for line in raw.lines() {
        let mut cols = line.splitn(3, '\t');
        let (Some(dir_s), Some(file_s), Some(cmd_s)) = (cols.next(), cols.next(), cols.next()) else {
            continue;
        };
        if !file_s.ends_with(".c") {
            continue;
        }
        let dir = PathBuf::from(dir_s);
        let raw_c = if Path::new(file_s).is_absolute() {
            PathBuf::from(file_s)
        } else {
            dir.join(file_s)
        };
        let cfile = raw_c.canonicalize().unwrap_or(raw_c);
        if !cfile.is_file() || !seen_files.insert(cfile.clone()) {
            continue;
        }
        let words = split_shell_words(cmd_s);
        let mut cflags = filter_clang_flags(&words, &dir);
        cflags.extend(extra_flags.iter().cloned());
        let stem = sanitize_stem(&cfile, &mut seen_stems);
        let out_json = proj_dir.join(format!("{stem}.json"));
        jobs.push(TranslateJob {
            proj: proj.to_string(),
            dir,
            cfile,
            stem,
            cflags,
            out_json,
        });
    }
    Ok(jobs)
}

fn run_translate(args: &[String]) -> Result<(), String> {
    let mut out_root: Option<PathBuf> = None;
    let mut jobs_n: usize = 8;
    let mut cc_specs: Vec<(String, PathBuf)> = Vec::new();
    let mut cmds_specs: Vec<(String, PathBuf)> = Vec::new();
    let mut extra_map: HashMap<String, Vec<String>> = HashMap::new();
    let mut i = 0;
    while i < args.len() {
        let next = |idx: &mut usize, flag: &str| -> Result<String, String> {
            *idx += 1;
            args.get(*idx)
                .cloned()
                .ok_or_else(|| format!("missing value for {flag}"))
        };
        match args[i].as_str() {
            "--out" => out_root = Some(PathBuf::from(next(&mut i, "--out")?)),
            "--jobs" => {
                let v = next(&mut i, "--jobs")?;
                jobs_n = v.parse().map_err(|_| format!("invalid --jobs: {v}"))?;
            }
            "--cc" => {
                let v = next(&mut i, "--cc")?;
                let (k, p) = v
                    .split_once('=')
                    .ok_or_else(|| format!("expected <proj>=<path>, got `{v}`"))?;
                cc_specs.push((k.to_string(), PathBuf::from(p)));
            }
            "--cmds" => {
                let v = next(&mut i, "--cmds")?;
                let (k, p) = v
                    .split_once('=')
                    .ok_or_else(|| format!("expected <proj>=<path>, got `{v}`"))?;
                cmds_specs.push((k.to_string(), PathBuf::from(p)));
            }
            "--extra-cflag" => {
                let v = next(&mut i, "--extra-cflag")?;
                let (k, fl) = v
                    .split_once('=')
                    .ok_or_else(|| format!("expected <proj>=<flag>, got `{v}`"))?;
                extra_map.entry(k.to_string()).or_default().push(fl.to_string());
            }
            other => return Err(format!("unknown translate option: `{other}`")),
        }
        i += 1;
    }
    let out_root = out_root.ok_or("--out <dir> is required")?;
    let out_root = if out_root.is_absolute() {
        out_root
    } else {
        env::current_dir()
            .map_err(|e| format!("current_dir failed: {e}"))?
            .join(out_root)
    };
    let exe = env::current_exe().map_err(|e| format!("current_exe failed: {e}"))?;
    let exe_mtime = mtime_of(&exe).unwrap_or(UNIX_EPOCH);

    let mut all_jobs = Vec::new();
    for (proj, path) in &cc_specs {
        let extra = extra_map.get(proj).map(|v| v.as_slice()).unwrap_or(&[]);
        all_jobs.extend(collect_from_cc(proj, path, &out_root, extra)?);
    }
    for (proj, path) in &cmds_specs {
        let extra = extra_map.get(proj).map(|v| v.as_slice()).unwrap_or(&[]);
        all_jobs.extend(collect_from_cmds(proj, path, &out_root, extra)?);
    }

    let mut by_proj_total: BTreeMap<String, usize> = BTreeMap::new();
    for j in &all_jobs {
        *by_proj_total.entry(j.proj.clone()).or_default() += 1;
        if let Some(parent) = j.out_json.parent() {
            let _ = fs::create_dir_all(parent);
        }
    }

    let todo: Vec<&TranslateJob> = all_jobs
        .iter()
        .filter(|j| {
            let Some(om) = mtime_of(&j.out_json) else {
                return true;
            };
            let sm = mtime_of(&j.cfile).unwrap_or(UNIX_EPOCH);
            om < sm || om < exe_mtime
        })
        .collect();

    println!(
        "[footprint/translate] {} total TUs across {} projects ({} to translate, jobs={})",
        all_jobs.len(),
        by_proj_total.len(),
        todo.len(),
        jobs_n
    );

    let t0 = Instant::now();
    let next_idx = AtomicUsize::new(0);
    let errs: Mutex<Vec<(String, PathBuf, String)>> = Mutex::new(Vec::new());
    let workers = jobs_n.clamp(1, 16);
    thread::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| loop {
                let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                if idx >= todo.len() {
                    break;
                }
                let job = todo[idx];
                let ns = format!("CliIR.{}", job.proj);
                let out = Command::new(&exe)
                    .current_dir(&job.dir)
                    .arg("c2lean")
                    .arg(&job.cfile)
                    .args(["--core-json", "--namespace", &ns, "--tu", &job.stem, "--out"])
                    .arg(&job.out_json)
                    .arg("--")
                    .args(&job.cflags)
                    .output();
                match out {
                    Ok(o) if o.status.success() => {}
                    Ok(o) => {
                        let msg = String::from_utf8_lossy(&o.stderr).trim().to_string();
                        errs.lock()
                            .unwrap()
                            .push((job.proj.clone(), job.cfile.clone(), msg));
                    }
                    Err(e) => {
                        errs.lock()
                            .unwrap()
                            .push((job.proj.clone(), job.cfile.clone(), format!("{e}")));
                    }
                }
            });
        }
    });

    let err_list = errs.into_inner().unwrap();
    let mut fail_by_proj: BTreeMap<String, usize> = BTreeMap::new();
    let mut err_buckets: BTreeMap<String, usize> = BTreeMap::new();
    for (p, _, msg) in &err_list {
        *fail_by_proj.entry(p.clone()).or_default() += 1;
        let first_line = msg
            .lines()
            .find(|l| !l.trim().is_empty())
            .unwrap_or("(empty stderr)");
        let key: String = first_line.chars().take(100).collect();
        *err_buckets.entry(key).or_default() += 1;
    }

    println!(
        "\n[footprint/translate] Finished in {:.1}s — per-project translation summary:",
        t0.elapsed().as_secs_f64()
    );
    let mut grand_ok = 0usize;
    let mut grand_tot = 0usize;
    for (proj, tot) in &by_proj_total {
        let existing = fs::read_dir(out_root.join(proj))
            .map(|rd| {
                rd.filter_map(|e| e.ok())
                    .filter(|e| e.path().extension().and_then(|s| s.to_str()) == Some("json"))
                    .count()
            })
            .unwrap_or(0);
        let fail = fail_by_proj.get(proj).copied().unwrap_or(0);
        grand_ok += existing;
        grand_tot += *tot;
        println!("  {proj:<14} {existing:>4} / {tot:<4} OK  (failed this run: {fail})");
    }
    println!("  {:<14} {:>4} / {:<4} OK", "TOTAL", grand_ok, grand_tot);

    if !err_list.is_empty() {
        let mut sorted: Vec<(usize, String)> = err_buckets.into_iter().map(|(k, v)| (v, k)).collect();
        sorted.sort_by(|a, b| b.0.cmp(&a.0));
        println!("\nTop c2lean error buckets:");
        for (cnt, msg) in sorted.iter().take(20) {
            println!("  [{cnt:>3}] {msg}");
        }
    }
    Ok(())
}

// ============================================================================
// Core-IR Footprint & Memory-Safety Hazard Analyzer
// ============================================================================

#[derive(Default)]
struct FnStats {
    proj: String,
    cfile: String,
    tu_id: String,
    name: String,
    is_static: bool,
    stmt_count: usize,
    loads: usize,
    stores: usize,
    ptr_adds: usize,
    loops: usize,
    indirect_calls: usize,
    alloc_calls: usize,
    memstr_calls: usize,
    bitfields: usize,
    signed_to_unsigned_casts: usize,
    callees: BTreeSet<String>,
    fn_ptrs: BTreeSet<String>,
    hazards: Vec<Hazard>,
}

struct Hazard {
    kind: &'static str,
    detail: String,
}

#[derive(Default)]
struct ScanCtx {
    local_tys: HashMap<String, String>,
    snprintf_vars: HashSet<String>,
    alloc_vars: HashSet<String>,
    checked_vars: HashSet<String>,
    signed_vars: HashSet<String>,
    in_loop: bool,
}

fn cty_kind_str(v: &JsonValue) -> String {
    let Some(arr) = v.as_array() else {
        return String::new();
    };
    match arr.first().and_then(|x| x.as_str()) {
        Some("int") => arr.get(1).and_then(|x| x.as_str()).unwrap_or("i32").to_string(),
        Some("const") => arr.get(1).map(cty_kind_str).unwrap_or_default(),
        Some(other) => other.to_string(),
        None => String::new(),
    }
}

fn is_signed_int_kind(k: &str) -> bool {
    matches!(k, "i8" | "i16" | "i32" | "i64" | "i128")
}

fn is_unsigned_int_kind(k: &str) -> bool {
    matches!(k, "u8" | "u16" | "u32" | "u64" | "u128")
}

fn expr_var_name(v: &JsonValue) -> Option<String> {
    let arr = v.as_array()?;
    match arr.first()?.as_str()? {
        "var" => arr.get(1)?.as_str().map(String::from),
        "cast" => expr_var_name(arr.get(2)?),
        _ => None,
    }
}

fn expr_uses_var(v: &JsonValue, set: &HashSet<String>) -> Option<String> {
    let arr = v.as_array()?;
    let tag = arr.first()?.as_str()?;
    match tag {
        "var" => {
            let n = arr.get(1)?.as_str()?;
            if set.contains(n) {
                Some(n.to_string())
            } else {
                None
            }
        }
        _ => {
            for item in arr.iter().skip(1) {
                if let Some(found) = expr_uses_var(item, set) {
                    return Some(found);
                }
            }
            None
        }
    }
}

fn expr_is_signed_cast_to_u64(v: &JsonValue, ctx: &ScanCtx) -> bool {
    let Some(arr) = v.as_array() else {
        return false;
    };
    if arr.first().and_then(|x| x.as_str()) == Some("cast") {
        let target = arr.get(1).map(cty_kind_str).unwrap_or_default();
        if is_unsigned_int_kind(&target) {
            if let Some(inner) = arr.get(2) {
                if let Some(ia) = inner.as_array() {
                    if ia.first().and_then(|x| x.as_str()) == Some("var") {
                        if let Some(vn) = ia.get(1).and_then(|x| x.as_str()) {
                            let ity = ia.get(2).map(cty_kind_str).unwrap_or_default();
                            if is_signed_int_kind(&ity) || ctx.signed_vars.contains(vn) {
                                return true;
                            }
                        }
                    } else if ia.first().and_then(|x| x.as_str()) == Some("binary") {
                        let ity = ia.get(4).map(cty_kind_str).unwrap_or_default();
                        if is_signed_int_kind(&ity) {
                            return true;
                        }
                    }
                }
            }
        }
    }
    false
}

fn expr_has_arith(v: &JsonValue) -> Option<&'static str> {
    let arr = v.as_array()?;
    let tag = arr.first()?.as_str()?;
    match tag {
        "binary" => {
            let op = arr.get(1)?.as_str()?;
            match op {
                "add" => Some("add"),
                "sub" => Some("sub"),
                "mul" => Some("mul"),
                _ => None,
            }
        }
        "cast" => expr_has_arith(arr.get(2)?),
        _ => None,
    }
}

fn walk_expr(v: &JsonValue, st: &mut FnStats, ctx: &ScanCtx) {
    let Some(arr) = v.as_array() else {
        return;
    };
    let Some(tag) = arr.first().and_then(|x| x.as_str()) else {
        return;
    };
    match tag {
        "addrOfFn" => {
            if let Some(sym) = arr.get(1).and_then(|x| x.as_array()) {
                if let Some(nm) = sym.get(1).and_then(|x| x.as_str()) {
                    st.fn_ptrs.insert(nm.to_string());
                }
            }
        }
        "ptrAdd" => {
            st.ptr_adds += 1;
            if let Some(b) = arr.get(1) {
                walk_expr(b, st, ctx);
            }
            if let Some(idx) = arr.get(3) {
                walk_expr(idx, st, ctx);
            }
        }
        "ptrDiff" => {
            if let Some(l) = arr.get(1) {
                walk_expr(l, st, ctx);
            }
            if let Some(r) = arr.get(2) {
                walk_expr(r, st, ctx);
            }
        }
        "fieldAddr" => {
            if let Some(b) = arr.get(1) {
                walk_expr(b, st, ctx);
            }
        }
        "unary" => {
            if let Some(a) = arr.get(2) {
                walk_expr(a, st, ctx);
            }
        }
        "binary" => {
            if let Some(l) = arr.get(2) {
                walk_expr(l, st, ctx);
            }
            if let Some(r) = arr.get(3) {
                walk_expr(r, st, ctx);
            }
        }
        "cast" => {
            if expr_is_signed_cast_to_u64(v, ctx) {
                st.signed_to_unsigned_casts += 1;
            }
            if let Some(a) = arr.get(2) {
                walk_expr(a, st, ctx);
            }
        }
        "vaArg" => {
            if let Some(a) = arr.get(1) {
                walk_expr(a, st, ctx);
            }
        }
        _ => {}
    }
}

fn walk_global_init_fnptrs(v: &JsonValue, out: &mut BTreeSet<String>) {
    let Some(arr) = v.as_array() else {
        return;
    };
    if arr.first().and_then(|x| x.as_str()) == Some("addrOfFn") {
        if let Some(sym) = arr.get(1).and_then(|x| x.as_array()) {
            if let Some(nm) = sym.get(1).and_then(|x| x.as_str()) {
                out.insert(nm.to_string());
            }
        }
        return;
    }
    for item in arr {
        walk_global_init_fnptrs(item, out);
    }
}

fn walk_stmt(root: &JsonValue, st: &mut FnStats, ctx: &mut ScanCtx) {
    let mut stack: Vec<(&JsonValue, bool)> = vec![(root, false)];
    while let Some((node, restore_loop)) = stack.pop() {
        if restore_loop {
            ctx.in_loop = false;
            continue;
        }
        let Some(arr) = node.as_array() else {
            continue;
        };
        let Some(tag) = arr.first().and_then(|x| x.as_str()) else {
            continue;
        };
        st.stmt_count += 1;
        match tag {
            "seq" => {
                if let Some(s2) = arr.get(2) {
                    stack.push((s2, false));
                }
                if let Some(s1) = arr.get(1) {
                    stack.push((s1, false));
                }
            }
            "scope" => {
                if let Some(decls) = arr.get(1).and_then(|x| x.as_array()) {
                    for d in decls {
                        if let Some(da) = d.as_array() {
                            if let (Some(nm), Some(tyv)) = (da.first().and_then(|x| x.as_str()), da.get(1)) {
                                let k = cty_kind_str(tyv);
                                if is_signed_int_kind(&k) {
                                    ctx.signed_vars.insert(nm.to_string());
                                }
                                ctx.local_tys.insert(nm.to_string(), k);
                            }
                        }
                    }
                }
                if let Some(body) = arr.get(2) {
                    stack.push((body, false));
                }
            }
            "setLocal" => {
                let dst = arr.get(1).and_then(|x| x.as_str()).unwrap_or("");
                if let Some(rhs) = arr.get(2) {
                    walk_expr(rhs, st, ctx);
                    // Detect `pos += snprintf_ret` accumulation
                    if let Some(ra) = rhs.as_array() {
                        if ra.first().and_then(|x| x.as_str()) == Some("binary")
                            && ra.get(1).and_then(|x| x.as_str()) == Some("add")
                        {
                            let uses_sn = ra.get(2).and_then(|x| expr_uses_var(x, &ctx.snprintf_vars))
                                .or_else(|| ra.get(3).and_then(|x| expr_uses_var(x, &ctx.snprintf_vars)));
                            if let Some(snv) = uses_sn {
                                st.hazards.push(Hazard {
                                    kind: "SNPRINTF_ACCUM",
                                    detail: format!("{dst} += ...{snv} (unchecked snprintf return accumulation)"),
                                });
                            }
                        }
                    }
                    // Propagate snprintf_vars through simple cast/copy
                    if let Some(srcv) = expr_var_name(rhs) {
                        if ctx.snprintf_vars.contains(&srcv) {
                            ctx.snprintf_vars.insert(dst.to_string());
                        }
                        if ctx.alloc_vars.contains(&srcv) && !ctx.checked_vars.contains(&srcv) {
                            ctx.alloc_vars.insert(dst.to_string());
                        }
                    }
                }
            }
            "load" => {
                st.loads += 1;
                if let Some(addr) = arr.get(2) {
                    walk_expr(addr, st, ctx);
                    if let Some(av) = expr_uses_var(addr, &ctx.alloc_vars) {
                        if !ctx.checked_vars.contains(&av) {
                            st.hazards.push(Hazard {
                                kind: "ALLOC_DEREF_UNCHECKED",
                                detail: format!("load via unchecked alloc pointer `{av}`"),
                            });
                            ctx.checked_vars.insert(av);
                        }
                    }
                }
            }
            "store" => {
                st.stores += 1;
                if let Some(addr) = arr.get(1) {
                    walk_expr(addr, st, ctx);
                    if let Some(av) = expr_uses_var(addr, &ctx.alloc_vars) {
                        if !ctx.checked_vars.contains(&av) {
                            st.hazards.push(Hazard {
                                kind: "ALLOC_DEREF_UNCHECKED",
                                detail: format!("store via unchecked alloc pointer `{av}`"),
                            });
                            ctx.checked_vars.insert(av);
                        }
                    }
                }
                if let Some(val) = arr.get(3) {
                    walk_expr(val, st, ctx);
                }
            }
            "loadBitfield" => {
                st.bitfields += 1;
                if let Some(b) = arr.get(2) {
                    walk_expr(b, st, ctx);
                }
            }
            "storeBitfield" => {
                st.bitfields += 1;
                if let Some(b) = arr.get(1) {
                    walk_expr(b, st, ctx);
                }
                if let Some(v) = arr.get(4) {
                    walk_expr(v, st, ctx);
                }
            }
            "call" => {
                let dst_opt = arr.get(1).and_then(|x| x.as_str());
                let callee = arr.get(2);
                let call_args = arr.get(3).and_then(|x| x.as_array());
                let mut direct_name: Option<String> = None;
                if let Some(c) = callee {
                    if let Some(ca) = c.as_array() {
                        if ca.first().and_then(|x| x.as_str()) == Some("addrOfFn") {
                            if let Some(nm) = ca
                                .get(1)
                                .and_then(|x| x.as_array())
                                .and_then(|s| s.get(1))
                                .and_then(|x| x.as_str())
                            {
                                direct_name = Some(nm.to_string());
                                st.callees.insert(nm.to_string());
                            }
                        } else {
                            st.indirect_calls += 1;
                            walk_expr(c, st, ctx);
                        }
                    }
                }
                if let Some(cargs) = call_args {
                    for a in cargs {
                        walk_expr(a, st, ctx);
                    }
                }
                if let Some(ref cname) = direct_name {
                    match cname.as_str() {
                        "malloc" | "calloc" | "realloc" | "strdup" | "strndup"
                        | "CRYPTO_malloc" | "CRYPTO_zalloc" | "CRYPTO_realloc"
                        | "ber_memalloc" | "ber_memcalloc" | "ber_memrealloc" => {
                            st.alloc_calls += 1;
                            if let Some(dst) = dst_opt {
                                ctx.alloc_vars.insert(dst.to_string());
                            }
                            // Check arithmetic or signed->unsigned length arg to allocator
                            if let Some(cargs) = call_args {
                                let len_idx = if cname.contains("realloc") { 1 } else { 0 };
                                if let Some(la) = cargs.get(len_idx) {
                                    if expr_is_signed_cast_to_u64(la, ctx) {
                                        st.hazards.push(Hazard {
                                            kind: "ALLOC_SIGNED_LEN",
                                            detail: format!("{cname} called with signed-to-unsigned size cast"),
                                        });
                                    } else if let Some(op) = expr_has_arith(la) {
                                        if op == "mul" || op == "add" {
                                            st.hazards.push(Hazard {
                                                kind: "ALLOC_ARITH_LEN",
                                                detail: format!("{cname} length computed via `{op}` (overflow candidate)"),
                                            });
                                        }
                                    }
                                }
                            }
                        }
                        "memcpy" | "__builtin_memcpy" | "memmove" | "__builtin_memmove"
                        | "memset" | "__builtin_memset" => {
                            st.memstr_calls += 1;
                            if let Some(cargs) = call_args {
                                if let Some(la) = cargs.get(2) {
                                    if expr_is_signed_cast_to_u64(la, ctx) {
                                        st.hazards.push(Hazard {
                                            kind: "MEMOP_SIGNED_LEN",
                                            detail: format!("{cname} length comes from signed-to-unsigned cast"),
                                        });
                                    }
                                }
                                if let Some(dst_arg) = cargs.first() {
                                    if let Some(av) = expr_uses_var(dst_arg, &ctx.alloc_vars) {
                                        if !ctx.checked_vars.contains(&av) {
                                            st.hazards.push(Hazard {
                                                kind: "ALLOC_DEREF_UNCHECKED",
                                                detail: format!("{cname} dst uses unchecked alloc `{av}`"),
                                            });
                                            ctx.checked_vars.insert(av);
                                        }
                                    }
                                }
                            }
                        }
                        "strcpy" | "strcat" | "sprintf" | "vsprintf" => {
                            st.memstr_calls += 1;
                            st.hazards.push(Hazard {
                                kind: "UNBOUNDED_STR_OP",
                                detail: format!("unbounded call to `{cname}`"),
                            });
                        }
                        "snprintf" | "vsnprintf" | "curl_msnprintf" | "BIO_snprintf" => {
                            st.memstr_calls += 1;
                            if let Some(dst) = dst_opt {
                                ctx.snprintf_vars.insert(dst.to_string());
                            }
                        }
                        "strlen" | "strcmp" | "strncmp" | "memcmp" | "strchr" | "memchr"
                        | "strstr" | "strncpy" => {
                            st.memstr_calls += 1;
                        }
                        _ => {}
                    }
                }
            }
            "ifElse" => {
                if let Some(cond) = arr.get(1) {
                    walk_expr(cond, st, ctx);
                    // Mark any alloc variable tested in a branch condition as checked
                    if let Some(av) = expr_uses_var(cond, &ctx.alloc_vars) {
                        ctx.checked_vars.insert(av);
                    }
                }
                if let Some(e) = arr.get(3) {
                    stack.push((e, false));
                }
                if let Some(t) = arr.get(2) {
                    stack.push((t, false));
                }
            }
            "whileLoop" => {
                st.loops += 1;
                if let Some(cond) = arr.get(1) {
                    walk_expr(cond, st, ctx);
                }
                if let Some(body) = arr.get(2) {
                    if !ctx.in_loop {
                        ctx.in_loop = true;
                        stack.push((node, true));
                    }
                    stack.push((body, false));
                }
            }
            "switchStmt" => {
                if let Some(cond) = arr.get(1) {
                    walk_expr(cond, st, ctx);
                }
                if let Some(cases) = arr.get(2) {
                    stack.push((cases, false));
                }
            }
            "switchCase" => {
                if let Some(next) = arr.get(3) {
                    stack.push((next, false));
                }
                if let Some(body) = arr.get(2) {
                    stack.push((body, false));
                }
            }
            "label" => {
                if let Some(body) = arr.get(2) {
                    stack.push((body, false));
                }
            }
            "return" => {
                if let Some(e) = arr.get(1) {
                    if !matches!(e, JsonValue::Null) {
                        walk_expr(e, st, ctx);
                    }
                }
            }
            _ => {}
        }
    }
}

fn collect_proved_fns(proof_dir: &Path) -> BTreeSet<String> {
    let mut proved = BTreeSet::new();
    let Ok(rd) = fs::read_dir(proof_dir) else {
        return proved;
    };
    for ent in rd.flatten() {
        let p = ent.path();
        if p.extension().and_then(|s| s.to_str()) != Some("lean") {
            continue;
        }
        let Ok(txt) = fs::read_to_string(&p) else {
            continue;
        };
        // Match `findFn? ⟨..., "fn_name"⟩ = some`
        let mut rest = txt.as_str();
        while let Some(pos) = rest.find("findFn?") {
            rest = &rest[pos + 7..];
            if let Some(q1) = rest.find('"') {
                let after = &rest[q1 + 1..];
                if let Some(q2) = after.find('"') {
                    let name = &after[..q2];
                    if !name.is_empty() && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                        // Exclude external libc `= none` assumptions
                        let tail = &after[q2 + 1..after.len().min(q2 + 30)];
                        if tail.contains("= some") {
                            proved.insert(name.to_string());
                        }
                    }
                }
            }
        }
    }
    proved
}

fn run_analyze(args: &[String]) -> Result<(), String> {
    let mut ir_root: Option<PathBuf> = None;
    let mut proof_dir = PathBuf::from("lean/Projects/Curl/Proof");
    let mut entry_fn = String::from("main");
    let mut top_n: usize = 50;
    let mut filter_proj: Option<String> = None;
    let mut show_hazards = false;

    let mut i = 0;
    while i < args.len() {
        let next = |idx: &mut usize, flag: &str| -> Result<String, String> {
            *idx += 1;
            args.get(*idx)
                .cloned()
                .ok_or_else(|| format!("missing value for {flag}"))
        };
        match args[i].as_str() {
            "--ir" => ir_root = Some(PathBuf::from(next(&mut i, "--ir")?)),
            "--proof-dir" => proof_dir = PathBuf::from(next(&mut i, "--proof-dir")?),
            "--entry" => entry_fn = next(&mut i, "--entry")?,
            "--top" => {
                let v = next(&mut i, "--top")?;
                top_n = v.parse().map_err(|_| format!("invalid --top: {v}"))?;
            }
            "--project" => filter_proj = Some(next(&mut i, "--project")?),
            "--hazards" => show_hazards = true,
            other => return Err(format!("unknown analyze option: `{other}`")),
        }
        i += 1;
    }
    let ir_root = ir_root.ok_or("--ir <dir> is required")?;
    let proved = collect_proved_fns(&proof_dir);

    let t0 = Instant::now();
    let mut json_files: Vec<(String, PathBuf)> = Vec::new();
    for ent in fs::read_dir(&ir_root).map_err(|e| format!("read_dir {}: {e}", ir_root.display()))?.flatten() {
        let p = ent.path();
        if p.is_dir() {
            let proj = ent.file_name().to_string_lossy().into_owned();
            if let Ok(rd2) = fs::read_dir(&p) {
                for f in rd2.flatten() {
                    let fp = f.path();
                    if fp.extension().and_then(|s| s.to_str()) == Some("json") {
                        json_files.push((proj.clone(), fp));
                    }
                }
            }
        }
    }
    json_files.sort();

    let mut all_fns: Vec<FnStats> = Vec::new();
    let mut by_name: HashMap<String, Vec<usize>> = HashMap::new();
    let mut global_fnptrs: BTreeSet<String> = BTreeSet::new();
    let mut tus_by_proj: BTreeMap<String, usize> = BTreeMap::new();

    for (proj, path) in &json_files {
        let Ok(raw) = fs::read_to_string(path) else {
            continue;
        };
        let Ok(val) = parse_str(&raw) else {
            continue;
        };
        *tus_by_proj.entry(proj.clone()).or_default() += 1;
        let tu_id = val.get_str("tuId").unwrap_or("").to_string();
        let cfile = val.get_str("cFile").unwrap_or("").to_string();
        if let Some(globs) = val.get_array("globals") {
            for g in globs {
                if let Some(ga) = g.as_array() {
                    if let Some(init) = ga.get(3) {
                        walk_global_init_fnptrs(init, &mut global_fnptrs);
                    }
                }
            }
        }
        if let Some(fns) = val.get_array("fns") {
            for f in fns {
                let sym_arr = f.get_array("sym");
                let is_static = sym_arr
                    .and_then(|s| s.first())
                    .map(|x| !matches!(x, JsonValue::Null))
                    .unwrap_or(false);
                let name = sym_arr
                    .and_then(|s| s.get(1))
                    .and_then(|x| x.as_str())
                    .unwrap_or("")
                    .to_string();
                let mut st = FnStats {
                    proj: proj.clone(),
                    cfile: cfile.clone(),
                    tu_id: tu_id.clone(),
                    name: name.clone(),
                    is_static,
                    ..Default::default()
                };
                let mut ctx = ScanCtx::default();
                if let Some(params) = f.get_array("params") {
                    for p in params {
                        if let Some(pa) = p.as_array() {
                            if let (Some(pn), Some(pt)) = (pa.first().and_then(|x| x.as_str()), pa.get(1)) {
                                let k = cty_kind_str(pt);
                                if is_signed_int_kind(&k) {
                                    ctx.signed_vars.insert(pn.to_string());
                                }
                                ctx.local_tys.insert(pn.to_string(), k);
                            }
                        }
                    }
                }
                if let Some(locals) = f.get_array("locals") {
                    for l in locals {
                        if let Some(la) = l.as_array() {
                            if let (Some(ln), Some(lt)) = (la.first().and_then(|x| x.as_str()), la.get(1)) {
                                let k = cty_kind_str(lt);
                                if is_signed_int_kind(&k) {
                                    ctx.signed_vars.insert(ln.to_string());
                                }
                                ctx.local_tys.insert(ln.to_string(), k);
                            }
                        }
                    }
                }
                if let Some(body) = f.get("body") {
                    walk_stmt(body, &mut st, &mut ctx);
                }
                let idx = all_fns.len();
                by_name.entry(name).or_default().push(idx);
                all_fns.push(st);
            }
        }
    }

    // BFS reachability from `entry_fn` (+ global function-pointer tables referenced in linked TUs)
    let mut reachable = vec![false; all_fns.len()];
    let mut queue: VecDeque<usize> = VecDeque::new();
    if let Some(idxs) = by_name.get(&entry_fn) {
        for &idx in idxs {
            reachable[idx] = true;
            queue.push_back(idx);
        }
    }
    // Seed global callback tables (e.g. Curl_handler_*, Curl_cftype_*, OSSL_DISPATCH) for TUs
    // whose functions are reachable: first propagate direct + local fn_ptrs, then include global fn_ptrs
    // defined in any project that became reachable.
    let mut reachable_projs: HashSet<String> = HashSet::new();
    let mut seeded_globals = false;
    loop {
        while let Some(u) = queue.pop_front() {
            reachable_projs.insert(all_fns[u].proj.clone());
            let mut next_names: Vec<String> = all_fns[u].callees.iter().cloned().collect();
            next_names.extend(all_fns[u].fn_ptrs.iter().cloned());
            for nm in next_names {
                if let Some(targets) = by_name.get(&nm) {
                    for &t in targets {
                        if !reachable[t] {
                            // Prefer same TU for static functions; external symbols match globally
                            if !all_fns[t].is_static || all_fns[t].tu_id == all_fns[u].tu_id {
                                reachable[t] = true;
                                queue.push_back(t);
                            }
                        }
                    }
                }
            }
        }
        if !seeded_globals {
            seeded_globals = true;
            let mut added = false;
            for nm in &global_fnptrs {
                if let Some(targets) = by_name.get(nm) {
                    for &t in targets {
                        if !reachable[t] && reachable_projs.contains(&all_fns[t].proj) {
                            reachable[t] = true;
                            queue.push_back(t);
                            added = true;
                        }
                    }
                }
            }
            if added {
                continue;
            }
        }
        break;
    }

    // Per-project Lean footprint ledger
    let mut proj_tot_fns: BTreeMap<String, usize> = BTreeMap::new();
    let mut proj_reach_fns: BTreeMap<String, usize> = BTreeMap::new();
    let mut proj_proved_fns: BTreeMap<String, usize> = BTreeMap::new();
    let mut proj_hazards: BTreeMap<String, usize> = BTreeMap::new();
    for (idx, f) in all_fns.iter().enumerate() {
        *proj_tot_fns.entry(f.proj.clone()).or_default() += 1;
        if reachable[idx] {
            *proj_reach_fns.entry(f.proj.clone()).or_default() += 1;
            if proved.contains(&f.name) {
                *proj_proved_fns.entry(f.proj.clone()).or_default() += 1;
            }
            *proj_hazards.entry(f.proj.clone()).or_default() += f.hazards.len();
        }
    }

    println!(
        "[footprint/analyze] Parsed {} TUs / {} functions in {:.2}s (entry=`{entry_fn}`, proved={})",
        json_files.len(),
        all_fns.len(),
        t0.elapsed().as_secs_f64(),
        proved.len()
    );
    println!(
        "\n{:<14} {:>5} {:>8} {:>9} {:>7} {:>8}",
        "Project", "TUs", "TotFns", "ReachFns", "Proved", "Hazards"
    );
    let (mut g_tus, mut g_tot, mut g_reach, mut g_prov, mut g_haz) = (0, 0, 0, 0, 0);
    for (proj, tus) in &tus_by_proj {
        let tot = proj_tot_fns.get(proj).copied().unwrap_or(0);
        let rch = proj_reach_fns.get(proj).copied().unwrap_or(0);
        let prv = proj_proved_fns.get(proj).copied().unwrap_or(0);
        let haz = proj_hazards.get(proj).copied().unwrap_or(0);
        g_tus += tus;
        g_tot += tot;
        g_reach += rch;
        g_prov += prv;
        g_haz += haz;
        println!("{proj:<14} {tus:>5} {tot:>8} {rch:>9} {prv:>7} {haz:>8}");
    }
    println!("{:<14} {:>5} {:>8} {:>9} {:>7} {:>8}", "TOTAL", g_tus, g_tot, g_reach, g_prov, g_haz);

    // Risk ranking of unverified CLI-reachable functions
    let mut ranked: Vec<(usize, usize)> = all_fns
        .iter()
        .enumerate()
        .filter(|(idx, f)| {
            reachable[*idx]
                && !proved.contains(&f.name)
                && filter_proj.as_ref().map(|p| p == &f.proj).unwrap_or(true)
        })
        .map(|(idx, f)| {
            let score = f.hazards.len() * 40
                + f.ptr_adds * 4
                + f.alloc_calls * 10
                + f.memstr_calls * 8
                + f.stores * 2
                + f.loops * 6
                + f.signed_to_unsigned_casts * 5;
            (score, idx)
        })
        .collect();
    ranked.sort_by(|a, b| b.0.cmp(&a.0));

    println!("\nTop {top_n} highest-risk unverified CLI-reachable functions:");
    for (score, idx) in ranked.iter().take(top_n) {
        let f = &all_fns[*idx];
        let short_file = Path::new(&f.cfile)
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or(&f.cfile);
        println!(
            "  score={score:>5} [{:<10}] {:<26} {:<32} ptrAdd={:<3} alloc={:<2} mem={:<2} loop={:<2} s2u={:<2} haz={}",
            f.proj, short_file, f.name, f.ptr_adds, f.alloc_calls, f.memstr_calls, f.loops, f.signed_to_unsigned_casts, f.hazards.len()
        );
    }

    if show_hazards {
        println!("\nCore-IR Memory-Safety Hazards in CLI-reachable functions:");
        let mut by_kind: BTreeMap<&'static str, Vec<(String, String, String, String)>> = BTreeMap::new();
        for (idx, f) in all_fns.iter().enumerate() {
            if !reachable[idx] {
                continue;
            }
            if let Some(ref fp) = filter_proj {
                if &f.proj != fp {
                    continue;
                }
            }
            for h in &f.hazards {
                by_kind.entry(h.kind).or_default().push((
                    f.proj.clone(),
                    f.cfile.clone(),
                    f.name.clone(),
                    h.detail.clone(),
                ));
            }
        }
        for (kind, items) in &by_kind {
            println!("\n=== {kind} ({}) ===", items.len());
            for (proj, cfile, fname, detail) in items.iter().take(80) {
                let short_file = Path::new(cfile)
                    .file_name()
                    .and_then(|s| s.to_str())
                    .unwrap_or(cfile);
                println!("  [{proj}] {short_file}:{fname}: {detail}");
            }
        }
    }

    Ok(())
}

pub fn run_from_args(args: &[String]) -> ExitCode {
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help" | "help") {
        print_usage();
        return ExitCode::SUCCESS;
    }
    let res = match args[0].as_str() {
        "translate" => run_translate(&args[1..]),
        "analyze" => run_analyze(&args[1..]),
        other => Err(format!("unknown footprint subcommand `{other}`")),
    };
    match res {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("[footprint] ERROR: {e}");
            ExitCode::from(1)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_split_and_filter_flags() {
        let words = split_shell_words(
            "clang -O2 -DFOO=\"a b\" -I include -isystem/usr/inc -c foo.c -o foo.o",
        );
        let flags = filter_clang_flags(&words, Path::new("/tmp/proj"));
        assert!(flags.contains(&"-DFOO=a b".to_string()));
        assert!(flags.contains(&"/tmp/proj/include".to_string()));
        assert!(flags.contains(&"/usr/inc".to_string()));
        assert!(!flags.iter().any(|f| f == "-O2" || f == "foo.o"));
    }

    #[test]
    fn test_zstd_disable_asm_implies_no_dynamic_bmi2() {
        let words = split_shell_words("clang -O2 -DZSTD_DISABLE_ASM -c zstd_decompress.c");
        let flags = filter_clang_flags(&words, Path::new("/tmp/zstd"));
        assert!(flags.contains(&"-DDYNAMIC_BMI2=0".to_string()));

        let words_explicit =
            split_shell_words("clang -O2 -DZSTD_DISABLE_ASM -DDYNAMIC_BMI2=1 -c zstd_decompress.c");
        let flags_explicit = filter_clang_flags(&words_explicit, Path::new("/tmp/zstd"));
        assert!(flags_explicit.contains(&"-DDYNAMIC_BMI2=1".to_string()));
        assert!(!flags_explicit.contains(&"-DDYNAMIC_BMI2=0".to_string()));
    }

    #[test]
    fn test_footprint_help() {
        assert_eq!(run_from_args(&["--help".to_string()]), ExitCode::SUCCESS);
    }
}
