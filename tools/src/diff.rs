//! Unified Lean-vs-Clang differential test runner (`oss-proof diff`).
//!
//! Pure-`std` Rust (zero external crates). Runs:
//! 1. C11 Semantic Corpus: local `tests/sem-diff/*.c`, lossless `--core-json == --core`
//!    roundtrips, plus Cerberus (`ci`, `pnvi`, `suite`, `bytes`, `tcc`) and GCC C-Torture
//!    (`execute`) when `build/cerberus/tests` is present.
//! 2. Config-Driven Multi-TU CLI Projects (`projects/*/cli-diff.cfg` or `--cli <cfg>`):
//!    mechanically translates all CMake target TUs via `c2lean --core-json` and verifies
//!    byte-for-byte agreement between Lean `Semantics.CliExec` and the native binary.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::env;
use std::fs;
use std::io::{Read, Write};
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Mutex;
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use crate::c2lean::json::{parse_str, JsonValue};

const META_SCHEMA_VER: i64 = 3;

const KNOWN_EXCLUSIONS: &[&str] = &[
    "gcc-torture/20021127-1",
    "gcc-torture/20040411-1",
    "gcc-torture/970217-1",
    "gcc-torture/align-3",
    "gcc-torture/call-trap-1",
    "ci/0329-rvalue-temporary-lifetime.undef",
];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum OnlyMode {
    All,
    Corpus,
    Cli,
}

#[derive(Debug)]
struct DiffArgs {
    only: OnlyMode,
    cli_cfgs: Vec<PathBuf>,
    suites: Vec<String>,
    limit: usize,
    fuel: u64,
    mode: String,
    show_issues: usize,
    strict: bool,
}

impl Default for DiffArgs {
    fn default() -> Self {
        Self {
            only: OnlyMode::All,
            cli_cfgs: Vec::new(),
            suites: vec![
                "local",
                "ci",
                "pnvi",
                "suite",
                "bytes",
                "tcc",
                "gcc-torture",
            ]
            .into_iter()
            .map(String::from)
            .collect(),
            limit: 0,
            fuel: 200_000,
            mode: "cli".to_string(),
            show_issues: 25,
            strict: false,
        }
    }
}

fn print_usage() {
    eprintln!(
        "\
Usage: oss-proof diff [OPTIONS]

Options:
  --only <all|corpus|cli>    Suite subset to run (default: all)
  --cli <path/to/cfg>        Specific CLI diff config file (repeatable; default: projects/*/cli-diff.cfg)
  --suites <s1,s2,...>       Corpus suites (local,ci,pnvi,suite,bytes,tcc,gcc-torture,csmith)
  --limit <N>                Optional cap on corpus files
  --fuel <N>                 Step fuel per corpus test (default: 200000)
  --mode <cli|exec|both>     Lean evaluation engine (default: cli)
  --show-issues <N>          Max mismatches to print per category (default: 25)
  --strict                   Also fail non-zero on false-UB cases
  -h, --help                 Show this help message"
    );
}

fn parse_args(raw: &[String]) -> Result<Option<DiffArgs>, String> {
    let mut args = DiffArgs::default();
    let mut i = 0;
    while i < raw.len() {
        let tok = raw[i].as_str();
        let next_val = |idx: &mut usize, flag: &str| -> Result<String, String> {
            *idx += 1;
            raw.get(*idx)
                .cloned()
                .ok_or_else(|| format!("missing value for {flag}"))
        };
        match tok {
            "-h" | "--help" => {
                print_usage();
                return Ok(None);
            }
            "--only" => {
                let v = next_val(&mut i, "--only")?;
                args.only = match v.as_str() {
                    "all" => OnlyMode::All,
                    "corpus" => OnlyMode::Corpus,
                    "cli" => OnlyMode::Cli,
                    other => return Err(format!("invalid --only value: `{other}`")),
                };
            }
            "--cli" => {
                let v = next_val(&mut i, "--cli")?;
                args.cli_cfgs.push(PathBuf::from(v));
            }
            "--suites" => {
                let v = next_val(&mut i, "--suites")?;
                args.suites = v
                    .split(',')
                    .map(|s| s.trim().to_string())
                    .filter(|s| !s.is_empty())
                    .collect();
            }
            "--limit" => {
                let v = next_val(&mut i, "--limit")?;
                args.limit = v
                    .parse()
                    .map_err(|_| format!("invalid --limit integer: `{v}`"))?;
            }
            "--fuel" => {
                let v = next_val(&mut i, "--fuel")?;
                args.fuel = v
                    .parse()
                    .map_err(|_| format!("invalid --fuel integer: `{v}`"))?;
            }
            "--mode" => {
                let v = next_val(&mut i, "--mode")?;
                if !matches!(v.as_str(), "cli" | "exec" | "both") {
                    return Err(format!("invalid --mode value: `{v}`"));
                }
                args.mode = v;
            }
            "--show-issues" => {
                let v = next_val(&mut i, "--show-issues")?;
                args.show_issues = v
                    .parse()
                    .map_err(|_| format!("invalid --show-issues integer: `{v}`"))?;
            }
            "--strict" => args.strict = true,
            other => return Err(format!("unrecognized option: `{other}`")),
        }
        i += 1;
    }
    Ok(Some(args))
}

// ---------------------------------------------------------------------------
// Generic pure-std helpers (temp dirs, timeouts, JSON/hex, shlex)
// ---------------------------------------------------------------------------

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> Result<Self, String> {
        let pid = std::process::id();
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let base = env::temp_dir();
        for attempt in 0..32u32 {
            let p = base.join(format!("{prefix}{pid}_{nanos}_{seq}_{attempt}"));
            match fs::create_dir(&p) {
                Ok(()) => return Ok(Self { path: p }),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(format!("failed to create temp dir {}: {e}", p.display())),
            }
        }
        Err(format!("failed to create unique temp dir `{prefix}`"))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

struct CmdResult {
    exit_code: Option<i32>,
    signal: Option<i32>,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    timed_out: bool,
}

fn run_with_timeout(
    mut cmd: Command,
    stdin_bytes: Option<&[u8]>,
    timeout: Duration,
) -> Result<CmdResult, String> {
    cmd.stdout(Stdio::piped()).stderr(Stdio::piped());
    if stdin_bytes.is_some() {
        cmd.stdin(Stdio::piped());
    } else {
        cmd.stdin(Stdio::null());
    }
    let mut child = cmd
        .spawn()
        .map_err(|e| format!("failed to spawn command: {e}"))?;

    if let Some(input) = stdin_bytes {
        if let Some(mut stdin_pipe) = child.stdin.take() {
            let _ = stdin_pipe.write_all(input);
        }
    }

    let mut out_pipe = child.stdout.take().unwrap();
    let mut err_pipe = child.stderr.take().unwrap();

    let out_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = out_pipe.read_to_end(&mut buf);
        buf
    });
    let err_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = err_pipe.read_to_end(&mut buf);
        buf
    });

    let start = Instant::now();
    let mut timed_out = false;
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) => {
                if start.elapsed() >= timeout {
                    timed_out = true;
                    let _ = child.kill();
                    break child
                        .wait()
                        .map_err(|e| format!("wait after kill failed: {e}"))?;
                }
                thread::sleep(Duration::from_millis(5));
            }
            Err(e) => return Err(format!("try_wait failed: {e}")),
        }
    };

    let stdout = out_handle.join().unwrap_or_default();
    let stderr = err_handle.join().unwrap_or_default();
    Ok(CmdResult {
        exit_code: status.code(),
        signal: status.signal(),
        stdout,
        stderr,
        timed_out,
    })
}

fn mtime_of(p: &Path) -> Option<SystemTime> {
    fs::metadata(p).ok()?.modified().ok()
}

fn is_newer_than(target: &Path, dep1: SystemTime, dep2: SystemTime) -> bool {
    let Some(t) = mtime_of(target) else {
        return false;
    };
    t >= dep1 && t >= dep2
}

fn bytes_to_hex(bs: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bs.len() * 2);
    for &b in bs {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

fn json_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\x08' => out.push_str("\\b"),
            '\x0c' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                use std::fmt::Write as _;
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn shlex_split(input: &str) -> Result<Vec<String>, String> {
    let mut args = Vec::new();
    let mut cur = String::new();
    let mut in_token = false;
    let mut in_single = false;
    let mut in_double = false;
    let mut chars = input.chars().peekable();
    while let Some(c) = chars.next() {
        if in_single {
            if c == '\'' {
                in_single = false;
            } else {
                cur.push(c);
            }
        } else if in_double {
            match c {
                '"' => in_double = false,
                '\\' => {
                    if let Some(&next) = chars.peek() {
                        if matches!(next, '"' | '\\' | '$' | '`' | '\n') {
                            chars.next();
                            if next != '\n' {
                                cur.push(next);
                            }
                        } else {
                            cur.push('\\');
                        }
                    } else {
                        return Err("unterminated escape in double quotes".to_string());
                    }
                }
                _ => cur.push(c),
            }
        } else {
            match c {
                ' ' | '\t' | '\n' | '\r' => {
                    if in_token {
                        args.push(std::mem::take(&mut cur));
                        in_token = false;
                    }
                }
                '\'' => {
                    in_single = true;
                    in_token = true;
                }
                '"' => {
                    in_double = true;
                    in_token = true;
                }
                '\\' => {
                    in_token = true;
                    if let Some(next) = chars.next() {
                        if next != '\n' {
                            cur.push(next);
                        }
                    } else {
                        return Err("trailing backslash".to_string());
                    }
                }
                _ => {
                    cur.push(c);
                    in_token = true;
                }
            }
        }
    }
    if in_single || in_double {
        return Err("unterminated quote".to_string());
    }
    if in_token {
        args.push(cur);
    }
    Ok(args)
}

fn find_repo_root() -> Result<PathBuf, String> {
    let mut cur = env::current_dir().map_err(|e| format!("current_dir failed: {e}"))?;
    loop {
        if cur.join("lakefile.toml").is_file() && cur.join("tools/Cargo.toml").is_file() {
            return Ok(cur);
        }
        if !cur.pop() {
            return Err("could not locate oss-proof repository root (missing lakefile.toml)".into());
        }
    }
}

fn find_clang() -> String {
    if Path::new("/usr/bin/clang").exists() {
        "/usr/bin/clang".to_string()
    } else {
        "clang".to_string()
    }
}

fn collect_c_files(dir: &Path, recursive: bool, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for ent in entries.flatten() {
        let p = ent.path();
        if p.is_dir() {
            if recursive {
                collect_c_files(&p, true, out);
            }
        } else if p.extension().and_then(|e| e.to_str()) == Some("c") {
            out.push(p);
        }
    }
}

fn is_word_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn has_word(hay: &str, word: &str) -> bool {
    let hb = hay.as_bytes();
    let wb = word.as_bytes();
    let mut pos = 0;
    while let Some(rel) = hay[pos..].find(word) {
        let idx = pos + rel;
        let left_ok = idx == 0 || !is_word_byte(hb[idx - 1]);
        let end = idx + wb.len();
        let right_ok = end == hb.len() || !is_word_byte(hb[end]);
        if left_ok && right_ok {
            return true;
        }
        pos = idx + 1;
    }
    false
}

fn has_call_ident(hay: &str, ident: &str) -> bool {
    let hb = hay.as_bytes();
    let ib = ident.as_bytes();
    let mut pos = 0;
    while let Some(rel) = hay[pos..].find(ident) {
        let idx = pos + rel;
        let left_ok = idx == 0 || !is_word_byte(hb[idx - 1]);
        let mut p = idx + ib.len();
        if left_ok {
            while p < hb.len() && hb[p].is_ascii_whitespace() {
                p += 1;
            }
            if p < hb.len() && hb[p] == b'(' {
                return true;
            }
        }
        pos = idx + 1;
    }
    false
}

fn has_unsupported_c_ext(src: &str) -> bool {
    const WORDS: &[&str] = &[
        "__asm__",
        "_Complex",
        "__complex__",
        "__float128",
        "setjmp",
        "longjmp",
        "sigsetjmp",
        "dlopen",
        "__builtin_apply",
        "__builtin_return_address",
        "__builtin_frame_address",
        "__label__",
        "vector_size",
    ];
    if WORDS.iter().any(|w| has_word(src, w)) {
        return true;
    }
    if has_call_ident(src, "asm") || has_call_ident(src, "fork") {
        return true;
    }
    if src.contains("pthread_") || src.contains("long double") {
        return true;
    }
    // Check GNU empty struct `struct {}`
    let bytes = src.as_bytes();
    let mut pos = 0;
    while let Some(rel) = src[pos..].find("struct") {
        let idx = pos + rel;
        let left_ok = idx == 0 || !is_word_byte(bytes[idx - 1]);
        let mut p = idx + 6;
        if left_ok && (p < bytes.len() && !is_word_byte(bytes[p])) {
            while p < bytes.len() && bytes[p].is_ascii_whitespace() {
                p += 1;
            }
            if p < bytes.len() && bytes[p] == b'{' {
                p += 1;
                while p < bytes.len() && bytes[p].is_ascii_whitespace() {
                    p += 1;
                }
                if p < bytes.len() && bytes[p] == b'}' {
                    return true;
                }
            }
        }
        pos = idx + 6;
    }
    false
}

fn has_gnu_nested_fn(src: &str) -> bool {
    const RET_TYPES: &[&str] = &[
        "static", "inline", "int", "void", "long", "char", "short", "unsigned", "double", "float",
    ];
    for line in src.lines() {
        let indent = line.len() - line.trim_start_matches([' ', '\t']).len();
        if indent < 2 {
            continue;
        }
        let trimmed = line.trim();
        if trimmed.contains(';') || !trimmed.ends_with('{') {
            continue;
        }
        let mut parts = trimmed.split_whitespace();
        let Some(first) = parts.next() else {
            continue;
        };
        if RET_TYPES.contains(&first) && trimmed.contains('(') && trimmed.contains(')') {
            if !trimmed.starts_with("if ")
                && !trimmed.starts_with("while ")
                && !trimmed.starts_with("for ")
                && !trimmed.starts_with("switch ")
            {
                return true;
            }
        }
    }
    false
}

fn has_sanitizer_output(stderr: &[u8]) -> bool {
    let text = String::from_utf8_lossy(stderr);
    text.contains("AddressSanitizer")
        || text.contains("UndefinedBehaviorSanitizer")
        || text.contains("LeakSanitizer")
        || text.contains("runtime error:")
        || (text.contains("SUMMARY:") && text.contains("Sanitizer"))
}

// ---------------------------------------------------------------------------
// Part 1: C11 Semantic Corpus + Core-JSON Roundtrip
// ---------------------------------------------------------------------------

struct CorpusCase {
    name: String,
    cpath: PathBuf,
    extra_flags: Vec<String>,
}

struct PreppedCase {
    name: String,
    json_path: PathBuf,
    clang_rc: i64,
    clang_ub: bool,
    clang_abort: bool,
    clang_out_hex: String,
    has_pct_p: bool,
    expected_ub_name: bool,
}

fn verify_json_roundtrip(
    root: &Path,
    oss_proof: &Path,
    cproof: &Path,
    cache_dir: &Path,
) -> Result<(), String> {
    fs::create_dir_all(cache_dir).map_err(|e| format!("mkdir cache failed: {e}"))?;
    let stems = [
        "01_bitfields_signed_bool_crossbyte",
        "10_global_init_and_local_static",
        "20_cerberus_int128_arith_switch",
        "30_audit_global_anon_union_narrow_ovf_and_int128",
    ];
    for stem in stems {
        let sample_c = root.join(format!("tests/sem-diff/{stem}.c"));
        let sample_json = cache_dir.join(format!("_roundtrip_{stem}.json"));
        let r = Command::new(oss_proof)
            .args(["c2lean"])
            .arg(&sample_c)
            .args([
                "--core-json",
                "--namespace",
                &format!("Tests.SemDiff.C_{stem}"),
                "--tu",
                "tu",
                "--out",
            ])
            .arg(&sample_json)
            .output()
            .map_err(|e| format!("c2lean roundtrip failed: {e}"))?;
        if !r.status.success() {
            return Err(format!(
                "FAIL roundtrip c2lean ({stem}):\n{}",
                String::from_utf8_lossy(&r.stderr)
            ));
        }
        let r2 = Command::new(cproof)
            .arg("check-json-eq")
            .arg(&sample_json)
            .arg(stem)
            .output()
            .map_err(|e| format!("cproof check-json-eq failed: {e}"))?;
        if !r2.status.success() {
            return Err(format!(
                "FAIL check-json-eq ({stem}):\n{}{}",
                String::from_utf8_lossy(&r2.stdout),
                String::from_utf8_lossy(&r2.stderr)
            ));
        }
        println!("[diff] {}", String::from_utf8_lossy(&r2.stdout).trim());
    }
    Ok(())
}

fn collect_corpus_cases(root: &Path, cerb_dir: &Path, suites: &[String]) -> Vec<CorpusCase> {
    let mut out = Vec::new();
    if suites.iter().any(|s| s == "local") {
        let mut files = Vec::new();
        collect_c_files(&root.join("tests/sem-diff"), false, &mut files);
        files.sort();
        for p in files {
            let stem = p.file_stem().unwrap().to_string_lossy();
            out.push(CorpusCase {
                name: format!("local/{stem}"),
                cpath: p,
                extra_flags: vec![],
            });
        }
    }

    for sname in suites {
        if sname == "local" {
            continue;
        }
        let (base_dir, subdirs, recursive, extra_flags): (PathBuf, Vec<&str>, bool, Vec<String>) =
            match sname.as_str() {
                "ci" => (cerb_dir.join("ci"), vec!["."], false, vec![]),
                "pnvi" => (cerb_dir.join("pnvi_testsuite"), vec!["."], false, vec![]),
                "suite" => (cerb_dir.join("suite"), vec!["."], true, vec![]),
                "bytes" => (cerb_dir.join("bytes"), vec!["."], false, vec![]),
                "tcc" => (cerb_dir.join("tcc"), vec!["."], false, vec![]),
                "gcc-torture" => (
                    cerb_dir.join("gcc-torture/execute"),
                    vec!["."],
                    false,
                    vec!["-Wno-everything".to_string()],
                ),
                "csmith" => (
                    cerb_dir.join("csmith"),
                    vec!["small_int_arith", "small_arrays", "small_mix"],
                    false,
                    vec![
                        format!("-I{}", cerb_dir.join("csmith/runtime").display()),
                        "-Wno-everything".to_string(),
                    ],
                ),
                _ => continue,
            };
        if !base_dir.is_dir() {
            continue;
        }
        let mut found = Vec::new();
        for sd in subdirs {
            let d = if sd == "." {
                base_dir.clone()
            } else {
                base_dir.join(sd)
            };
            collect_c_files(&d, recursive, &mut found);
        }
        found.sort();
        found.dedup();
        for p in found {
            let Ok(rel) = p.strip_prefix(&base_dir) else {
                continue;
            };
            let rel_s = rel.to_string_lossy().replace('\\', "/");
            let base = p.file_name().unwrap().to_string_lossy();
            if base.contains(".error.") || base.contains(".syntax-only.") || rel_s.starts_with("fs/")
            {
                continue;
            }
            let stem_rel = rel_s.strip_suffix(".c").unwrap_or(&rel_s);
            out.push(CorpusCase {
                name: format!("{sname}/{stem_rel}"),
                cpath: p,
                extra_flags: extra_flags.clone(),
            });
        }
    }
    out
}

fn prep_corpus_one(
    item: &CorpusCase,
    clang: &str,
    oss_proof: &Path,
    tool_mtime: SystemTime,
    cache_dir: &Path,
) -> Result<PreppedCase, String> {
    if KNOWN_EXCLUSIONS.contains(&item.name.as_str()) {
        return Err("known_exclusion".into());
    }
    let src_bytes = fs::read(&item.cpath).map_err(|_| "read_err".to_string())?;
    let src = String::from_utf8_lossy(&src_bytes);
    if !has_call_ident(&src, "main") {
        return Err("no_main".into());
    }
    if has_unsupported_c_ext(&src) {
        return Err("unsupported_c_ext".into());
    }
    if item.name.starts_with("gcc-torture/") && has_gnu_nested_fn(&src) {
        return Err("gnu_nested_fn".into());
    }

    let safe = item.name.replace('/', "__");
    let meta_path = cache_dir.join(format!("{safe}.meta.json"));
    let json_path = cache_dir.join(format!("{safe}.core.json"));
    let src_mtime = mtime_of(&item.cpath).unwrap_or(UNIX_EPOCH);

    let mut clang_info: Option<JsonValue> = None;
    if is_newer_than(&meta_path, src_mtime, UNIX_EPOCH) {
        if let Ok(txt) = fs::read_to_string(&meta_path) {
            if let Ok(v) = parse_str(&txt) {
                if v.get_i64("schema") == Some(META_SCHEMA_VER) {
                    clang_info = Some(v);
                }
            }
        }
    }

    let meta_val = if let Some(v) = clang_info {
        v
    } else {
        let bin0 = cache_dir.join(format!("{safe}.o0.bin"));
        let mut cc0 = Command::new(clang);
        cc0.args([
            "-O0",
            "-g",
            "-fsanitize=address,undefined,float-divide-by-zero",
            "-fsanitize-address-use-after-scope",
            "-fno-sanitize-recover=all",
            "-Wno-everything",
        ])
        .args(&item.extra_flags)
        .arg(&item.cpath)
        .arg("-o")
        .arg(&bin0);
        let c0 = run_with_timeout(cc0, None, Duration::from_secs(15));
        let meta_json = match c0 {
            Ok(res) if !res.timed_out && res.exit_code == Some(0) => {
                let run0_res = TempDir::new("diff_o0_").and_then(|td| {
                    let mut cmd = Command::new(&bin0);
                    cmd.current_dir(&td.path).env("ASAN_OPTIONS", "detect_leaks=0");
                    run_with_timeout(cmd, None, Duration::from_secs(2))
                });
                let _ = fs::remove_file(&bin0);
                match run0_res {
                    Ok(r0) if !r0.timed_out => {
                        let has_san = has_sanitizer_output(&r0.stderr);
                        let clang_abort = r0.signal == Some(6) && !has_san;
                        let clang_ub = has_san || (r0.signal.is_some() && !clang_abort);
                        let clang_rc = r0.exit_code.unwrap_or(0) & 0xFF;
                        let clang_out_hex = bytes_to_hex(&r0.stdout);
                        let mut o2_ok = true;
                        if !clang_ub && !clang_abort {
                            let bin2 = cache_dir.join(format!("{safe}.o2.bin"));
                            let mut cc2 = Command::new(clang);
                            cc2.args(["-O2", "-Wno-everything"])
                                .args(&item.extra_flags)
                                .arg(&item.cpath)
                                .arg("-o")
                                .arg(&bin2);
                            if let Ok(c2) = run_with_timeout(cc2, None, Duration::from_secs(15)) {
                                if !c2.timed_out && c2.exit_code == Some(0) {
                                    let r2 = TempDir::new("diff_o2_").and_then(|td| {
                                        let mut cmd = Command::new(&bin2);
                                        cmd.current_dir(&td.path);
                                        run_with_timeout(cmd, None, Duration::from_secs(2))
                                    });
                                    match r2 {
                                        Ok(rr) if !rr.timed_out => {
                                            if (rr.exit_code.unwrap_or(-1) & 0xFF) != clang_rc
                                                || rr.stdout != r0.stdout
                                            {
                                                o2_ok = false;
                                            }
                                        }
                                        _ => o2_ok = false,
                                    }
                                }
                            }
                            let _ = fs::remove_file(&bin2);
                        }
                        format!(
                            "{{\"schema\":{META_SCHEMA_VER},\"clang_rc\":{clang_rc},\"clang_ub\":{clang_ub},\"clang_abort\":{clang_abort},\"clang_out_hex\":{},\"o2_ok\":{o2_ok},\"has_pct_p\":{}}}",
                            json_str(&clang_out_hex),
                            src.contains("%p")
                        )
                    }
                    _ => format!("{{\"schema\":{META_SCHEMA_VER},\"skip\":\"clang_timeout\"}}"),
                }
            }
            _ => {
                let _ = fs::remove_file(&bin0);
                format!("{{\"schema\":{META_SCHEMA_VER},\"skip\":\"clang_compile_fail\"}}")
            }
        };
        let _ = fs::write(&meta_path, &meta_json);
        parse_str(&meta_json).map_err(|_| "meta_parse_err".to_string())?
    };

    if let Some(sk) = meta_val.get_str("skip") {
        return Err(sk.to_string());
    }
    if meta_val.get_bool("o2_ok") == Some(false) {
        return Err("clang_o0_o2_diverge".into());
    }

    if !is_newer_than(&json_path, src_mtime, tool_mtime) {
        let mut cmd = Command::new(oss_proof);
        cmd.arg("c2lean")
            .arg(&item.cpath)
            .args([
                "--core-json",
                "--namespace",
                "SemCorpus",
                "--tu",
                &safe,
                "--out",
            ])
            .arg(&json_path);
        if !item.extra_flags.is_empty() {
            cmd.arg("--").args(&item.extra_flags);
        }
        let tr = run_with_timeout(cmd, None, Duration::from_secs(15))
            .map_err(|_| "c2lean_err".to_string())?;
        if tr.timed_out || tr.exit_code != Some(0) {
            return Err("c2lean_err".into());
        }
    }

    let base = item
        .cpath
        .file_name()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_default();
    let expected_ub_name = item.name.ends_with(".undef")
        || item.name.contains(".undef.")
        || item.name.contains("/ub_")
        || base.contains("_ub")
        || item.name.contains("/undefined/")
        || item.name.contains("provenance_")
        || item.name.contains("/races/");

    Ok(PreppedCase {
        name: item.name.clone(),
        json_path,
        clang_rc: meta_val.get_i64("clang_rc").unwrap_or(0),
        clang_ub: meta_val.get_bool("clang_ub").unwrap_or(false),
        clang_abort: meta_val.get_bool("clang_abort").unwrap_or(false),
        clang_out_hex: meta_val
            .get_str("clang_out_hex")
            .unwrap_or("")
            .to_string(),
        has_pct_p: meta_val.get_bool("has_pct_p").unwrap_or(false),
        expected_ub_name,
    })
}

fn run_corpus_suite(
    root: &Path,
    oss_proof: &Path,
    cproof: &Path,
    args: &DiffArgs,
) -> Result<bool, String> {
    let cache_dir = root.join("build/sem-corpus-cache");
    verify_json_roundtrip(root, oss_proof, cproof, &cache_dir)?;

    let cerb_dir = root.join("build/cerberus/tests");
    if !cerb_dir.is_dir() && args.suites.iter().any(|s| s != "local") {
        println!(
            "[diff] Note: build/cerberus/tests not found; running local tests/sem-diff/*.c only.\n\
             \x20 To enable the full 1,300+ Cerberus + GCC C-Torture corpus:\n\
             \x20   git clone --depth 1 https://github.com/rems-project/cerberus.git build/cerberus"
        );
    }

    let mut all_items = collect_corpus_cases(root, &cerb_dir, &args.suites);
    if args.limit > 0 && all_items.len() > args.limit {
        all_items.truncate(args.limit);
    }
    println!(
        "[diff/corpus] Discovered {} C test files across suites={:?}",
        all_items.len(),
        args.suites
    );

    let t0 = Instant::now();
    let clang = find_clang();
    let tool_mtime = mtime_of(oss_proof).unwrap_or(UNIX_EPOCH);
    let next_idx = AtomicU64::new(0);
    let prepped_mu: Mutex<Vec<(usize, PreppedCase)>> = Mutex::new(Vec::new());
    let skips_mu: Mutex<BTreeMap<String, usize>> = Mutex::new(BTreeMap::new());
    let workers = 2usize;

    thread::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| loop {
                let idx = next_idx.fetch_add(1, Ordering::Relaxed) as usize;
                if idx >= all_items.len() {
                    break;
                }
                match prep_corpus_one(&all_items[idx], &clang, oss_proof, tool_mtime, &cache_dir) {
                    Ok(p) => prepped_mu.lock().unwrap().push((idx, p)),
                    Err(sk) => {
                        *skips_mu.lock().unwrap().entry(sk).or_insert(0) += 1;
                    }
                }
            });
        }
    });

    let mut prepped_indexed = prepped_mu.into_inner().unwrap();
    prepped_indexed.sort_by_key(|(idx, _)| *idx);
    let prepped: Vec<PreppedCase> = prepped_indexed.into_iter().map(|(_, p)| p).collect();
    let skips = skips_mu.into_inner().unwrap();
    println!(
        "[diff/corpus] Prepared {} executable C tests in {:.1}s (skips={skips:?})",
        prepped.len(),
        t0.elapsed().as_secs_f64()
    );

    // Write batch JSON
    let batch_path = cache_dir.join("_batch.json");
    let mut batch_json = String::from("[");
    for (i, p) in prepped.iter().enumerate() {
        if i > 0 {
            batch_json.push(',');
        }
        batch_json.push_str(&format!(
            "{{\"name\":{},\"jsonPath\":{},\"fuel\":{},\"mode\":{},\"strictC11\":{}}}",
            json_str(&p.name),
            json_str(&p.json_path.to_string_lossy()),
            args.fuel,
            json_str(&args.mode),
            p.expected_ub_name
        ));
    }
    batch_json.push(']');
    fs::write(&batch_path, &batch_json).map_err(|e| format!("write batch.json failed: {e}"))?;

    let t1 = Instant::now();
    let r = Command::new(cproof)
        .arg("eval-json-batch")
        .arg(&batch_path)
        .output()
        .map_err(|e| format!("failed to run cproof eval-json-batch: {e}"))?;
    if !r.status.success() {
        return Err(format!(
            "cproof eval-json-batch failed:\n{}",
            String::from_utf8_lossy(&r.stderr)
        ));
    }
    println!(
        "[diff/corpus] Lean evaluated {} tests in {:.2}s",
        prepped.len(),
        t1.elapsed().as_secs_f64()
    );

    let mut lean_map: HashMap<String, JsonValue> = HashMap::new();
    for line in String::from_utf8_lossy(&r.stdout).lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if let Ok(obj) = parse_str(trimmed) {
            if let Some(nm) = obj.get_str("name") {
                lean_map.insert(nm.to_string(), obj);
            }
        }
    }

    let mut pass_val = 0usize;
    let mut pass_ub_both = 0usize;
    let mut pass_ub_strict = 0usize;
    let mut skip_oof = 0usize;
    let mut skip_unmodeled = 0usize;
    let mut fail_val_mismatch: Vec<(String, String)> = Vec::new();
    let mut fail_stdout_mismatch: Vec<(String, String)> = Vec::new();
    let mut fail_aborted: Vec<(String, String)> = Vec::new();
    let mut fail_missed_ub: Vec<(String, String)> = Vec::new();
    let mut fail_false_ub: Vec<(String, String)> = Vec::new();
    let mut fail_load_err: Vec<(String, String)> = Vec::new();
    let mut fail_parity: Vec<(String, String)> = Vec::new();
    let mut parity_checked = 0usize;

    let use_cli = args.mode == "cli" || args.mode == "both";
    let check_parity = args.mode == "both";
    for p in &prepped {
        let Some(lr) = lean_map.get(&p.name) else {
            fail_load_err.push((p.name.clone(), "missing result".into()));
            continue;
        };
        if let Some(err) = lr.get_str("loadError") {
            fail_load_err.push((p.name.clone(), err.to_string()));
            continue;
        }
        let status = if use_cli {
            lr.get_str("cliStatus")
        } else {
            lr.get_str("execStatus")
        }
        .unwrap_or("");
        let code = if use_cli {
            lr.get_i64("cliExit")
        } else {
            lr.get_i64("execExit")
        }
        .unwrap_or(0);
        let msg = if use_cli {
            lr.get_str("cliMsg")
        } else {
            lr.get_str("execMsg")
        }
        .unwrap_or("");
        let out_hex = if use_cli {
            lr.get_str("cliOutHex").unwrap_or("")
        } else {
            ""
        };

        if status == "oof" {
            skip_oof += 1;
            continue;
        }
        if status == "ub" && msg.contains("unmodeled") {
            skip_unmodeled += 1;
            continue;
        }

        if check_parity {
            let ex_st = lr.get_str("execStatus").unwrap_or("");
            let ex_code = lr.get_i64("execExit").unwrap_or(0);
            let ex_msg = lr.get_str("execMsg").unwrap_or("");
            let ex_unmodeled = ex_st == "ub"
                && (ex_msg.contains("unmodeled") || ex_msg.contains("unknown external"));
            if ex_st != "oof" && !ex_unmodeled {
                parity_checked += 1;
                let ok_match = ex_st == status
                    && (status != "ok" || ex_code.rem_euclid(256) == code.rem_euclid(256));
                if !ok_match {
                    fail_parity.push((
                        p.name.clone(),
                        format!("exec={ex_st}({ex_code},{ex_msg}) vs cli={status}({code},{msg})"),
                    ));
                }
            }
        }

        if p.clang_abort {
            if status == "ub" && msg.contains("program aborted via") {
                pass_val += 1;
            } else {
                fail_val_mismatch.push((
                    p.name.clone(),
                    format!("clang=abort lean={status}({code},{msg})"),
                ));
            }
        } else if p.clang_ub {
            if status == "ub" {
                pass_ub_both += 1;
            } else {
                fail_missed_ub.push((p.name.clone(), format!("clang=UB lean=ok({code})")));
            }
        } else if status == "ok" {
            let lean_rc = code.rem_euclid(256);
            if lean_rc != p.clang_rc {
                fail_val_mismatch
                    .push((p.name.clone(), format!("lean={lean_rc} clang={}", p.clang_rc)));
            } else if use_cli && !p.has_pct_p && out_hex != p.clang_out_hex {
                fail_stdout_mismatch.push((
                    p.name.clone(),
                    format!(
                        "lean_hex={} clang_hex={}",
                        &out_hex[..out_hex.len().min(60)],
                        &p.clang_out_hex[..p.clang_out_hex.len().min(60)]
                    ),
                ));
            } else {
                pass_val += 1;
            }
        } else if status == "ub" {
            if msg.contains("program aborted via") {
                fail_aborted.push((p.name.clone(), msg.to_string()));
            } else if p.expected_ub_name || p.name.starts_with("pnvi/") {
                pass_ub_strict += 1;
            } else {
                fail_false_ub.push((p.name.clone(), msg.to_string()));
            }
        }
    }

    let total_pass = pass_val + pass_ub_both + pass_ub_strict;
    let parity_note = if check_parity {
        format!(
            ", exec==cli={}/{parity_checked}",
            parity_checked - fail_parity.len()
        )
    } else {
        String::new()
    };
    println!(
        "[diff/corpus] OK: {total_pass} passed (val+stdout={pass_val}, ub={pass_ub_both}, strict_c11={pass_ub_strict}{parity_note}; skip_oof={skip_oof}, skip_unmodeled={skip_unmodeled}, false_ub={})",
        fail_false_ub.len()
    );
    for (label, list) in [
        ("fail_val_mismatch", &fail_val_mismatch),
        ("fail_stdout_mismatch", &fail_stdout_mismatch),
        ("fail_aborted", &fail_aborted),
        ("fail_missed_ub", &fail_missed_ub),
        ("fail_load_err", &fail_load_err),
        ("fail_parity", &fail_parity),
    ] {
        if !list.is_empty() {
            eprintln!("[diff/corpus] {label}: {}", list.len());
            for (nm, det) in list.iter().take(args.show_issues) {
                eprintln!("  - {nm}: {det}");
            }
        }
    }

    let mut hard_fails = fail_val_mismatch.len()
        + fail_stdout_mismatch.len()
        + fail_aborted.len()
        + fail_missed_ub.len()
        + fail_load_err.len()
        + fail_parity.len();
    if args.strict {
        hard_fails += fail_false_ub.len();
    }
    Ok(hard_fails == 0)
}

// ---------------------------------------------------------------------------
// Part 2: Config-Driven Multi-TU CLI Project Differential Suites
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
struct CliDiffConfig {
    name: String,
    src_dir: PathBuf,
    build_dir: PathBuf,
    binary: PathBuf,
    data_dir: PathBuf,
    ir_dir: PathBuf,
    argv0: String,
    cmake_targets: Vec<String>,
    extra_cflags: Vec<String>,
    setup_hint: String,
}

impl CliDiffConfig {
    fn parse(text: &str) -> Result<Self, String> {
        let mut kv: HashMap<String, String> = HashMap::new();
        for raw_line in text.lines() {
            let line = raw_line.trim();
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            let Some((k, v)) = line.split_once('=') else {
                return Err(format!("invalid cli-diff.cfg line (expected key = value): `{line}`"));
            };
            kv.insert(k.trim().to_string(), v.trim().to_string());
        }
        let req = |k: &str| -> Result<String, String> {
            kv.get(k)
                .filter(|v| !v.is_empty())
                .cloned()
                .ok_or_else(|| format!("missing required key `{k}` in cli-diff.cfg"))
        };
        let name = req("name")?;
        let src_dir = PathBuf::from(req("src_dir")?);
        let build_dir = PathBuf::from(req("build_dir")?);
        let binary = PathBuf::from(req("binary")?);
        let data_dir = PathBuf::from(req("data_dir")?);
        let ir_dir = PathBuf::from(req("ir_dir")?);
        let argv0 = kv.get("argv0").cloned().unwrap_or_else(|| name.clone());
        let cmake_targets: Vec<String> = req("cmake_targets")?
            .split(',')
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty())
            .collect();
        let extra_cflags = match kv.get("extra_cflags") {
            Some(s) if !s.is_empty() => shlex_split(s)?,
            _ => Vec::new(),
        };
        let setup_hint = kv
            .get("setup_hint")
            .cloned()
            .unwrap_or_else(|| "build target project first".to_string());
        Ok(Self {
            name,
            src_dir,
            build_dir,
            binary,
            data_dir,
            ir_dir,
            argv0,
            cmake_targets,
            extra_cflags,
            setup_hint,
        })
    }

    fn load(path: &Path) -> Result<Self, String> {
        let txt = fs::read_to_string(path)
            .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
        Self::parse(&txt)
    }
}

fn discover_cli_configs(root: &Path) -> Vec<PathBuf> {
    let projects_dir = root.join("projects");
    let mut cfgs = Vec::new();
    if let Ok(rd) = fs::read_dir(&projects_dir) {
        for ent in rd.flatten() {
            let p = ent.path().join("cli-diff.cfg");
            if p.is_file() {
                cfgs.push(p);
            }
        }
    }
    cfgs.sort();
    cfgs
}

struct TuBuildJob {
    cfile: PathBuf,
    stem: String,
    cflags: Vec<String>,
    out_json: PathBuf,
}

fn collect_cmake_tus(
    src_dir: &Path,
    build_dir: &Path,
    cmake_targets: &[String],
    extra_cflags: &[String],
    out_dir: &Path,
) -> Vec<TuBuildJob> {
    let mut jobs = Vec::new();
    let mut seen: HashSet<PathBuf> = HashSet::new();
    let src_prefix = src_dir
        .canonicalize()
        .unwrap_or_else(|_| src_dir.to_path_buf());

    for rel_target in cmake_targets {
        let tdir = build_dir.join(rel_target);
        let bm = tdir.join("build.make");
        let fm = tdir.join("flags.make");
        let (Ok(btxt), Ok(ftxt)) = (fs::read_to_string(&bm), fs::read_to_string(&fm)) else {
            continue;
        };
        let mut cflags = Vec::new();
        for line in ftxt.lines() {
            if let Some(rest) = line.strip_prefix("C_DEFINES =") {
                if let Ok(toks) = shlex_split(rest) {
                    cflags.extend(toks);
                }
            } else if let Some(rest) = line.strip_prefix("C_INCLUDES =") {
                if let Ok(toks) = shlex_split(rest) {
                    cflags.extend(toks);
                }
            }
        }
        cflags.extend(extra_cflags.iter().cloned());

        for line in btxt.lines() {
            let trimmed = line.trim_end();
            if !trimmed.ends_with(".c") {
                continue;
            }
            let tok = trimmed
                .rsplit(|c: char| c.is_whitespace() || c == ':')
                .next()
                .unwrap_or("");
            if !tok.starts_with('/') {
                continue;
            }
            let cfile = PathBuf::from(tok)
                .canonicalize()
                .unwrap_or_else(|_| PathBuf::from(tok));
            if !cfile.starts_with(&src_prefix) || !seen.insert(cfile.clone()) {
                continue;
            }
            let rel = cfile
                .strip_prefix(&src_prefix)
                .unwrap()
                .to_string_lossy()
                .replace('\\', "/");
            let stem = rel.strip_suffix(".c").unwrap_or(&rel).replace('/', "__");
            let out_json = out_dir.join(format!("{stem}.json"));
            jobs.push(TuBuildJob {
                cfile,
                stem,
                cflags: cflags.clone(),
                out_json,
            });
        }
    }
    jobs.sort_by(|a, b| a.out_json.cmp(&b.out_json));
    jobs
}

fn translate_project_tus(
    proj_name: &str,
    jobs: &[TuBuildJob],
    oss_proof: &Path,
    out_dir: &Path,
) -> Result<PathBuf, String> {
    fs::create_dir_all(out_dir).map_err(|e| format!("mkdir ir dir failed: {e}"))?;
    let tool_mtime = mtime_of(oss_proof).unwrap_or(UNIX_EPOCH);
    let todo: Vec<&TuBuildJob> = jobs
        .iter()
        .filter(|j| {
            let src_m = mtime_of(&j.cfile).unwrap_or(UNIX_EPOCH);
            !is_newer_than(&j.out_json, src_m, tool_mtime)
        })
        .collect();

    let ns = format!("CliIR.{proj_name}");
    if !todo.is_empty() {
        println!(
            "[diff/cli:{proj_name}] Translating {}/{} C files via c2lean --core-json...",
            todo.len(),
            jobs.len()
        );
        let t0 = Instant::now();
        let next_idx = AtomicU64::new(0);
        let errs_mu: Mutex<Vec<(PathBuf, String)>> = Mutex::new(Vec::new());
        thread::scope(|s| {
            for _ in 0..2 {
                s.spawn(|| loop {
                    let idx = next_idx.fetch_add(1, Ordering::Relaxed) as usize;
                    if idx >= todo.len() {
                        break;
                    }
                    let job = todo[idx];
                    let res = Command::new(oss_proof)
                        .arg("c2lean")
                        .arg(&job.cfile)
                        .args([
                            "--core-json",
                            "--namespace",
                            &ns,
                            "--tu",
                            &job.stem,
                            "--out",
                        ])
                        .arg(&job.out_json)
                        .arg("--")
                        .args(&job.cflags)
                        .output();
                    match res {
                        Ok(o) if o.status.success() => {}
                        Ok(o) => errs_mu.lock().unwrap().push((
                            job.cfile.clone(),
                            String::from_utf8_lossy(&o.stderr).into_owned(),
                        )),
                        Err(e) => errs_mu
                            .lock()
                            .unwrap()
                            .push((job.cfile.clone(), format!("{e}"))),
                    }
                });
            }
        });
        let errs = errs_mu.into_inner().unwrap();
        if !errs.is_empty() {
            for (f, e) in errs.iter().take(5) {
                eprintln!(
                    "[diff/cli:{proj_name}] ERROR translating {}:\n{}",
                    f.display(),
                    &e[..e.len().min(400)]
                );
            }
            return Err(format!("{} TU translation(s) failed", errs.len()));
        }
        println!(
            "[diff/cli:{proj_name}] Translated {} TUs in {:.2}s (0 errors).",
            todo.len(),
            t0.elapsed().as_secs_f64()
        );
    } else {
        println!(
            "[diff/cli:{proj_name}] All {} Core-IR JSON files up-to-date.",
            jobs.len()
        );
    }

    let manifest = out_dir.join(format!("manifest_{proj_name}.txt"));
    let mut mtxt = String::new();
    for j in jobs {
        mtxt.push_str(&j.out_json.to_string_lossy());
        mtxt.push('\n');
    }
    fs::write(&manifest, mtxt).map_err(|e| format!("write manifest failed: {e}"))?;
    Ok(manifest)
}

fn expand_repeat_macros(input: &str) -> String {
    let mut out = String::with_capacity(input.len());
    let mut rest = input;
    while let Some(pos) = rest.find("%repeat[") {
        out.push_str(&rest[..pos]);
        let after = &rest[pos + 8..];
        let Some(end) = after.find("]%") else {
            out.push_str("%repeat[");
            rest = after;
            continue;
        };
        let inside = &after[..end];
        let mut expanded = None;
        if let Some(xpos) = inside.find(" x ") {
            if let Ok(cnt) = inside[..xpos].trim().parse::<usize>() {
                expanded = Some(inside[xpos + 3..].repeat(cnt));
            }
        }
        if let Some(exp) = expanded {
            out.push_str(&exp);
        } else {
            out.push_str("%repeat[");
            out.push_str(inside);
            out.push_str("]%");
        }
        rest = &after[end + 2..];
    }
    out.push_str(rest);
    out
}

fn hex_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

fn expand_macros_bytes(s: &str, testnum: &str, logdir: &str, srcdir: &str) -> Vec<u8> {
    let mut expanded = expand_repeat_macros(s);
    let repls = [
        ("%HOSTIP", "127.0.0.1"),
        ("%HOST6IP", "[::1]"),
        ("%CLIENTIP", "127.0.0.1"),
        ("%NOLISTENPORT", "1"),
        ("%HTTPPORT", "1"),
        ("%SSHPORT", "1"),
        ("%LOGDIR", logdir),
        ("%TESTNUMBER", testnum),
        ("%SRCDIR", srcdir),
        ("%FILE_PWD", ""),
        ("%SFTP_PWD", ""),
        ("%USER", "testuser"),
        ("%PWD", logdir),
        ("%LT", "<"),
        ("%GT", ">"),
    ];
    for (k, v) in repls {
        expanded = expanded.replace(k, v);
    }

    let mut out = Vec::with_capacity(expanded.len());
    let mut rest = expanded.as_str();
    while let Some(pos) = rest.find("%hex[") {
        out.extend_from_slice(rest[..pos].as_bytes());
        let after = &rest[pos + 5..];
        let Some(end) = after.find("]hex%") else {
            out.extend_from_slice(b"%hex[");
            rest = after;
            continue;
        };
        let inner = after[..end].as_bytes();
        let mut i = 0;
        while i < inner.len() {
            if inner[i] == b'%' && i + 2 < inner.len() {
                if let (Some(hi), Some(lo)) = (hex_val(inner[i + 1]), hex_val(inner[i + 2])) {
                    out.push((hi << 4) | lo);
                    i += 3;
                    continue;
                }
            }
            out.push(inner[i]);
            i += 1;
        }
        rest = &after[end + 5..];
    }
    out.extend_from_slice(rest.as_bytes());
    out
}

fn extract_tag<'a>(text: &'a str, tag: &str) -> Option<(&'a str, &'a str)> {
    let open = format!("<{tag}");
    let close = format!("</{tag}>");
    let mut search = 0;
    while let Some(rel) = text[search..].find(&open) {
        let start = search + rel;
        let after_name = start + open.len();
        let next_b = text.as_bytes().get(after_name).copied();
        if !matches!(next_b, Some(b'>' | b' ' | b'\t' | b'\n' | b'\r')) {
            search = after_name;
            continue;
        }
        let gt = text[after_name..].find('>')? + after_name;
        let attrs = &text[after_name..gt];
        let body_start = gt + 1;
        let body_end = text[body_start..].find(&close)? + body_start;
        return Some((attrs, &text[body_start..body_end]));
    }
    None
}

fn extract_all_tags<'a>(text: &'a str, tag: &str) -> Vec<(&'a str, &'a str)> {
    let open = format!("<{tag}");
    let close = format!("</{tag}>");
    let mut out = Vec::new();
    let mut search = 0;
    while let Some(rel) = text[search..].find(&open) {
        let start = search + rel;
        let after_name = start + open.len();
        let next_b = text.as_bytes().get(after_name).copied();
        if !matches!(next_b, Some(b'>' | b' ' | b'\t' | b'\n' | b'\r')) {
            search = after_name;
            continue;
        }
        let Some(gt_rel) = text[after_name..].find('>') else {
            break;
        };
        let gt = after_name + gt_rel;
        let attrs = &text[after_name..gt];
        let body_start = gt + 1;
        let Some(end_rel) = text[body_start..].find(&close) else {
            break;
        };
        let body_end = body_start + end_rel;
        out.push((attrs, &text[body_start..body_end]));
        search = body_end + close.len();
    }
    out
}

fn attr_value<'a>(attrs: &'a str, name: &str) -> Option<&'a str> {
    let needle = format!("{name}=\"");
    let pos = attrs.find(&needle)?;
    let rest = &attrs[pos + needle.len()..];
    let end = rest.find('"')?;
    Some(&rest[..end])
}

fn has_unexpanded_macro(s: &str) -> bool {
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' && i + 3 < bytes.len() && bytes[i + 1].is_ascii_uppercase() {
            let mut j = i + 2;
            while j < bytes.len()
                && (bytes[j].is_ascii_uppercase() || bytes[j].is_ascii_digit() || bytes[j] == b'_')
            {
                j += 1;
            }
            if j - (i + 1) >= 3 {
                return true;
            }
        }
        i += 1;
    }
    false
}

struct CliDiffCase {
    name: String,
    argv: Vec<String>,
    expected_exit: i32,
    upstream_exit: i32,
    expected_stdout_hex: String,
    expected_stderr_hex: String,
    ro_files_hex: Vec<(String, String)>,
    valid_dirs: Vec<String>,
    env_vars: Vec<(String, String)>,
    stdin_hex: String,
}

fn extract_xml_cli_cases(
    bin_path: &Path,
    argv0: &str,
    data_dir: &Path,
    workdir: &Path,
) -> (Vec<CliDiffCase>, Vec<(String, String)>) {
    let empty_home = workdir.join("_empty_home");
    let _ = fs::create_dir_all(&empty_home);
    let empty_home_s = empty_home.to_string_lossy().into_owned();
    let srcdir_s = data_dir
        .parent()
        .unwrap_or(data_dir)
        .to_string_lossy()
        .into_owned();

    let mut entries: Vec<PathBuf> = fs::read_dir(data_dir)
        .map(|rd| rd.flatten().map(|e| e.path()).collect())
        .unwrap_or_default();
    entries.sort();

    let mut cases = Vec::new();
    let mut skipped = Vec::new();

    for path in entries {
        let Some(base) = path.file_name().and_then(|s| s.to_str()) else {
            continue;
        };
        let Some(testnum) = base.strip_prefix("test") else {
            continue;
        };
        if testnum.is_empty() || !testnum.bytes().all(|b| b.is_ascii_digit()) {
            continue;
        }
        let Ok(raw_bytes) = fs::read(&path) else {
            continue;
        };
        let txt = String::from_utf8_lossy(&raw_bytes);

        if txt.contains("<tool>") {
            continue;
        }
        if let Some((_, kw_body)) = extract_tag(&txt, "keywords") {
            let kws: BTreeSet<String> = kw_body
                .lines()
                .map(|l| l.trim().to_ascii_lowercase())
                .filter(|l| !l.is_empty())
                .collect();
            if kws.contains("libtest") || kws.contains("unittest") || kws.contains("pytest") {
                continue;
            }
        }
        if let Some((_, f_body)) = extract_tag(&txt, "features") {
            if f_body.lines().any(|l| {
                let low = l.trim().to_ascii_lowercase();
                low == "unittest" || low == "libtest"
            }) {
                continue;
            }
        }
        if let Some((_, srv)) = extract_tag(&txt, "server") {
            let s = srv.trim();
            if !s.is_empty() && s != "none" {
                continue;
            }
        }
        let Some((_, cli)) = extract_tag(&txt, "client") else {
            continue;
        };
        let Some((cmd_attrs, cmd_body)) = extract_tag(cli, "command") else {
            continue;
        };
        if cmd_attrs.contains("type=\"perl\"") || cmd_attrs.contains("type=\"shell\"") {
            continue;
        }

        let logdir = workdir.join(base);
        let _ = fs::create_dir_all(&logdir);
        let logdir_s = logdir.to_string_lossy().into_owned();

        let mut ro_files_hex = Vec::new();
        for (fattrs, mut fbody) in extract_all_tags(cli, "file") {
            let Some(raw_name) = attr_value(fattrs, "name") else {
                continue;
            };
            let fname_bytes = expand_macros_bytes(raw_name, testnum, &logdir_s, &srcdir_s);
            let fname = String::from_utf8_lossy(&fname_bytes).into_owned();
            if let Some(stripped) = fbody.strip_prefix('\n') {
                fbody = stripped;
            }
            if fattrs.contains("nonewline=\"yes\"") {
                if let Some(stripped) = fbody.strip_suffix('\n') {
                    fbody = stripped;
                }
            }
            let fbytes = expand_macros_bytes(fbody, testnum, &logdir_s, &srcdir_s);
            let fullp = if Path::new(&fname).is_absolute() {
                PathBuf::from(&fname)
            } else {
                logdir.join(&fname)
            };
            if let Some(parent) = fullp.parent() {
                let _ = fs::create_dir_all(parent);
            }
            let _ = fs::write(&fullp, &fbytes);
            ro_files_hex.push((fullp.to_string_lossy().into_owned(), bytes_to_hex(&fbytes)));
        }

        let mut stdin_bytes = Vec::new();
        if let Some((_, mut sb)) = extract_tag(cli, "stdin") {
            if let Some(stripped) = sb.strip_prefix('\n') {
                sb = stripped;
            }
            stdin_bytes = expand_macros_bytes(sb, testnum, &logdir_s, &srcdir_s);
        }

        let mut env_vars = vec![
            ("HOME".to_string(), empty_home_s.clone()),
            ("LC_ALL".to_string(), "C".to_string()),
            ("PATH".to_string(), "/usr/bin:/bin".to_string()),
        ];
        let mut env_map: HashMap<String, String> = env_vars.iter().cloned().collect();
        for (_, sm) in extract_all_tags(cli, "setenv") {
            for line in sm.lines() {
                let trimmed = line.trim();
                if let Some((k, v)) = trimmed.split_once('=') {
                    let v_exp = String::from_utf8_lossy(&expand_macros_bytes(
                        v, testnum, &logdir_s, &srcdir_s,
                    ))
                    .into_owned();
                    env_map.insert(k.to_string(), v_exp.clone());
                    env_vars.push((k.to_string(), v_exp));
                }
            }
        }

        let cmd_exp_bytes = expand_macros_bytes(cmd_body.trim(), testnum, &logdir_s, &srcdir_s);
        let cmd_exp = String::from_utf8_lossy(&cmd_exp_bytes).into_owned();
        if has_unexpanded_macro(&cmd_exp) {
            skipped.push((
                base.to_string(),
                format!("unexpanded macro: {}", &cmd_exp[..cmd_exp.len().min(60)]),
            ));
            continue;
        }
        let mut argv_args = match shlex_split(&cmd_exp) {
            Ok(a) => a,
            Err(e) => {
                skipped.push((base.to_string(), format!("shlex: {e}")));
                continue;
            }
        };
        if argv_args.first().map(|s| s.as_str()) == Some(argv0) {
            argv_args.remove(0);
        }

        let mut cmd = Command::new(bin_path);
        cmd.args(&argv_args).current_dir(&logdir).env_clear();
        for (k, v) in &env_map {
            cmd.env(k, v);
        }
        let run_res = match run_with_timeout(cmd, Some(&stdin_bytes), Duration::from_secs(5)) {
            Ok(r) if !r.timed_out => r,
            Ok(_) => {
                skipped.push((base.to_string(), "timeout".into()));
                continue;
            }
            Err(e) => {
                skipped.push((base.to_string(), e));
                continue;
            }
        };

        let upstream_exit = extract_tag(&txt, "errorcode")
            .and_then(|(_, b)| b.trim().parse::<i32>().ok())
            .unwrap_or(0);
        let mut full_argv = vec![argv0.to_string()];
        full_argv.extend(argv_args);
        cases.push(CliDiffCase {
            name: base.to_string(),
            argv: full_argv,
            expected_exit: run_res.exit_code.unwrap_or(-1),
            upstream_exit,
            expected_stdout_hex: bytes_to_hex(&run_res.stdout),
            expected_stderr_hex: bytes_to_hex(&run_res.stderr),
            ro_files_hex,
            valid_dirs: vec!["/tmp".to_string(), logdir_s],
            env_vars,
            stdin_hex: bytes_to_hex(&stdin_bytes),
        });
    }
    (cases, skipped)
}

fn serialize_cli_cases(cases: &[CliDiffCase]) -> String {
    let mut out = String::from("[");
    for (i, c) in cases.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let argv_s: Vec<String> = c.argv.iter().map(|s| json_str(s)).collect();
        let ro_s: Vec<String> = c
            .ro_files_hex
            .iter()
            .map(|(p, h)| format!("[{},{}]", json_str(p), json_str(h)))
            .collect();
        let dirs_s: Vec<String> = c.valid_dirs.iter().map(|s| json_str(s)).collect();
        let env_s: Vec<String> = c
            .env_vars
            .iter()
            .map(|(k, v)| format!("[{},{}]", json_str(k), json_str(v)))
            .collect();
        out.push_str(&format!(
            "{{\"name\":{},\"argv\":[{}],\"expectedExit\":{},\"upstreamExit\":{},\"expectedStdoutHex\":{},\"expectedStderrHex\":{},\"checkStderr\":true,\"roFilesHex\":[{}],\"validDirs\":[{}],\"envVars\":[{}],\"stdinHex\":{}}}",
            json_str(&c.name),
            argv_s.join(","),
            c.expected_exit,
            c.upstream_exit,
            json_str(&c.expected_stdout_hex),
            json_str(&c.expected_stderr_hex),
            ro_s.join(","),
            dirs_s.join(","),
            env_s.join(","),
            json_str(&c.stdin_hex)
        ));
    }
    out.push(']');
    out
}

fn run_cli_project_suite(
    root: &Path,
    cfg: &CliDiffConfig,
    oss_proof: &Path,
    cproof: &Path,
    require_present: bool,
) -> Result<bool, String> {
    let src_dir = root.join(&cfg.src_dir);
    let build_dir = root.join(&cfg.build_dir);
    let bin_path = root.join(&cfg.binary);
    let data_dir = root.join(&cfg.data_dir);
    let out_dir = root.join(&cfg.ir_dir);

    if !bin_path.is_file() || !data_dir.is_dir() {
        let msg = format!(
            "[diff/cli:{}] Note: {} not found ({}).",
            cfg.name,
            cfg.build_dir.display(),
            cfg.setup_hint
        );
        if require_present {
            return Err(msg);
        }
        println!("{msg}");
        return Ok(true);
    }

    let jobs = collect_cmake_tus(
        &src_dir,
        &build_dir,
        &cfg.cmake_targets,
        &cfg.extra_cflags,
        &out_dir,
    );
    let manifest = translate_project_tus(&cfg.name, &jobs, oss_proof, &out_dir)?;

    let workdir = TempDir::new(&format!("{}_cli_diff_", cfg.name))?;
    let (cases, skipped) = extract_xml_cli_cases(&bin_path, &cfg.argv0, &data_dir, &workdir.path);
    let upstream_match = cases
        .iter()
        .filter(|c| c.expected_exit == c.upstream_exit)
        .count();
    println!(
        "[diff/cli:{}] Extracted {} direct no-server CLI cases ({upstream_match} matching <errorcode>, {} profile checks, {} skipped).",
        cfg.name,
        cases.len(),
        cases.len() - upstream_match,
        skipped.len()
    );

    let cases_json = out_dir.join(format!("cases_{}_cli.json", cfg.name));
    fs::write(&cases_json, serialize_cli_cases(&cases))
        .map_err(|e| format!("write cases JSON failed: {e}"))?;

    let t0 = Instant::now();
    let status = Command::new(cproof)
        .arg("run-cli")
        .arg(&manifest)
        .arg(&cases_json)
        .status()
        .map_err(|e| format!("failed to run cproof run-cli: {e}"))?;
    println!(
        "[diff/cli:{}] Lean Semantics.CliExec completed in {:.2}s (rc={}).",
        cfg.name,
        t0.elapsed().as_secs_f64(),
        status.code().unwrap_or(1)
    );
    Ok(status.success())
}

pub fn run_from_args(raw: &[String]) -> ExitCode {
    let args = match parse_args(raw) {
        Ok(Some(a)) => a,
        Ok(None) => return ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(2);
        }
    };

    let root = match find_repo_root() {
        Ok(r) => r,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::FAILURE;
        }
    };

    let oss_proof = env::current_exe().unwrap_or_else(|_| root.join("tools/target/release/oss-proof"));
    let cproof = root.join(".lake/build/bin/cproof");
    if !cproof.is_file() {
        eprintln!("[diff] Missing {}. Build first via `lake build`.", cproof.display());
        return ExitCode::FAILURE;
    }

    let mut ok = true;
    if matches!(args.only, OnlyMode::All | OnlyMode::Corpus) {
        match run_corpus_suite(&root, &oss_proof, &cproof, &args) {
            Ok(passed) => ok = ok && passed,
            Err(e) => {
                eprintln!("[diff/corpus] {e}");
                ok = false;
            }
        }
    }
    if matches!(args.only, OnlyMode::All | OnlyMode::Cli) {
        let cfg_paths = if !args.cli_cfgs.is_empty() {
            args.cli_cfgs.clone()
        } else {
            discover_cli_configs(&root)
        };
        let require_present = args.only == OnlyMode::Cli || !args.cli_cfgs.is_empty();
        if cfg_paths.is_empty() && require_present {
            eprintln!("[diff/cli] No CLI project configs found (expected projects/*/cli-diff.cfg or --cli <cfg>).");
            ok = false;
        }
        for cfg_path in &cfg_paths {
            let full_path = if cfg_path.is_absolute() {
                cfg_path.clone()
            } else {
                root.join(cfg_path)
            };
            match CliDiffConfig::load(&full_path) {
                Ok(cfg) => match run_cli_project_suite(&root, &cfg, &oss_proof, &cproof, require_present) {
                    Ok(passed) => ok = ok && passed,
                    Err(e) => {
                        eprintln!("[diff/cli:{}] {e}", cfg.name);
                        ok = false;
                    }
                },
                Err(e) => {
                    eprintln!("[diff/cli] {e}");
                    ok = false;
                }
            }
        }
    }

    if ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_shlex_split() {
        assert_eq!(
            shlex_split(r#"--url "http://a b" 'c d' e\ f"#).unwrap(),
            vec!["--url", "http://a b", "c d", "e f"]
        );
        assert!(shlex_split("\"unclosed").is_err());
    }

    #[test]
    fn test_expand_macros_bytes() {
        let out = expand_macros_bytes(
            "%repeat[3 x ab]% %HOSTIP %hex[hi%00%ff]hex%",
            "42",
            "/tmp/log",
            "/tmp/src",
        );
        assert_eq!(out, b"ababab 127.0.0.1 hi\x00\xff");
    }

    #[test]
    fn test_extract_tags_and_sanitizer() {
        let xml = r#"<client><command option="no-output">app -V</command><file name="a.txt">hello</file></client>"#;
        let (_, cli) = extract_tag(xml, "client").unwrap();
        let (attrs, body) = extract_tag(cli, "command").unwrap();
        assert_eq!(attr_value(attrs, "option"), Some("no-output"));
        assert_eq!(body, "app -V");
        let files = extract_all_tags(cli, "file");
        assert_eq!(files.len(), 1);
        assert_eq!(attr_value(files[0].0, "name"), Some("a.txt"));
        assert!(has_sanitizer_output(b"foo.c:3: runtime error: signed integer overflow"));
        assert!(!has_sanitizer_output(b"Usage: grep [flags]"));
    }

    #[test]
    fn test_unsupported_ext_and_unexpanded_macro() {
        assert!(has_unsupported_c_ext("int main(){ struct {} x; }"));
        assert!(!has_unsupported_c_ext("int main(){ struct foo { int a; } x; }"));
        assert!(has_unexpanded_macro("app %UNKNOWN_MACRO/foo"));
        assert!(!has_unexpanded_macro("app http://example.com/%20%2F"));
    }

    #[test]
    fn test_cli_diff_config_parse() {
        let raw = "\
# sample config
name = myapp
src_dir = build/upstream/myapp
build_dir = build/myapp-build
binary = build/myapp-build/myapp
data_dir = build/upstream/myapp/tests/data
ir_dir = build/myapp-ir
argv0 = myapp
cmake_targets = lib/CMakeFiles/lib.dir, src/CMakeFiles/app.dir
extra_cflags = -DFOO=1 -DBAR
setup_hint = see docs
";
        let cfg = CliDiffConfig::parse(raw).unwrap();
        assert_eq!(cfg.name, "myapp");
        assert_eq!(cfg.cmake_targets, vec!["lib/CMakeFiles/lib.dir", "src/CMakeFiles/app.dir"]);
        assert_eq!(cfg.extra_cflags, vec!["-DFOO=1", "-DBAR"]);
        assert!(CliDiffConfig::parse("name = incomplete\n").is_err());
    }
}
