//! Unified Lean-vs-Clang differential test runner (`oss-proof diff`).
//!
//! Pure-`std` Rust (zero external crates). Runs:
//! 1. C11 Semantic Corpus: local `tests/*.c`, lossless `--core-json == --core`
//!    roundtrips, plus Cerberus (`ci`, `pnvi`, `suite`, `bytes`, `tcc`) and GCC C-Torture
//!    (`execute`) when `build/cerberus/tests` is present.
//! 2. Config-Driven Multi-TU Projects (`projects/*/project.cfg` or `--project <cfg>`):
//!    mechanically translates all CMake target TUs via `c2lean --core-json`.

use std::collections::{BTreeMap, HashMap, HashSet};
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

const META_SCHEMA_VER: i64 = 4;

const KNOWN_EXCLUSIONS: &[&str] = &[
    "gcc-torture/20021127-1",
    "gcc-torture/20040411-1",
    "gcc-torture/970217-1",
    "gcc-torture/align-3",
    "gcc-torture/call-trap-1",
    // `main` declared with a non-`int` return type: its exit status is not specified.
    "ci/0201-main-return-type.undef",
];

/// Corpus programs on which Clang + glibc report UB that the pinned standard defines
/// (`docs/UB-STANDARD.md`, LIB-3 and open item O3): UBSan's `nonnull` attribute check on a
/// zero-length `memcpy` with a null pointer, defined since N3322. The model must run them cleanly.
const N3322_DEFINED: &[&str] = &["ci/0366-memcpy_zero_size_null.undef"];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum OnlyMode {
    All,
    Corpus,
    Projects,
}

/// Only the corpus suite executes programs through `cproof`; project translation
/// (`--only projects`) runs `c2lean` alone, so it also works where Lean is not installed
/// (e.g. inside the `env/Dockerfile` build image).
fn needs_cproof(only: OnlyMode) -> bool {
    matches!(only, OnlyMode::All | OnlyMode::Corpus)
}

#[derive(Debug)]
struct DiffArgs {
    only: OnlyMode,
    project_cfgs: Vec<PathBuf>,
    ir_root: Option<PathBuf>,
    suites: Vec<String>,
    limit: usize,
    fuel: u64,
    show_issues: usize,
    strict: bool,
}

impl Default for DiffArgs {
    fn default() -> Self {
        Self {
            only: OnlyMode::All,
            project_cfgs: Vec::new(),
            ir_root: None,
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
  --only <all|corpus|projects>  Subset to run (default: all)
  --project <path/to/cfg>    Project config to translate (repeatable; default: projects/*/project.cfg)
  --ir-root <dir>            Do not translate C: generate each project's Lean modules from the
                             Core-IR JSON in <dir>/<name>/ (the export of its reference image)
  --suites <s1,s2,...>       Corpus suites (local,ci,pnvi,suite,bytes,tcc,gcc-torture,csmith)
  --limit <N>                Optional cap on corpus files
  --fuel <N>                 Step fuel per corpus test (default: 200000)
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
                    "projects" => OnlyMode::Projects,
                    other => return Err(format!("invalid --only value: `{other}`")),
                };
            }
            "--project" => {
                let v = next_val(&mut i, "--project")?;
                args.project_cfgs.push(PathBuf::from(v));
            }
            "--ir-root" => {
                let v = next_val(&mut i, "--ir-root")?;
                args.ir_root = Some(PathBuf::from(v));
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
        "__vector_size__",
    ];
    if WORDS.iter().any(|w| has_word(src, w)) {
        return true;
    }
    if has_call_ident(src, "asm") || has_call_ident(src, "fork") {
        return true;
    }
    if src.contains("pthread_create")
        || src.contains("long double")
        || src.contains("__attribute__((alias")
        || src.contains("__attribute__ ((alias")
        || src.contains("__attribute__((__alias__")
        || src.contains("__attribute__ ((__alias__")
    {
        return true;
    }
    // Check GNU empty struct/union: `struct {}`, `struct g {}`, `union {}`, `union u {}`
    let bytes = src.as_bytes();
    for kw in ["struct", "union"] {
        let mut pos = 0;
        while let Some(rel) = src[pos..].find(kw) {
            let idx = pos + rel;
            let left_ok = idx == 0 || !is_word_byte(bytes[idx - 1]);
            let mut p = idx + kw.len();
            if left_ok && p < bytes.len() && !is_word_byte(bytes[p]) {
                while p < bytes.len() && bytes[p].is_ascii_whitespace() {
                    p += 1;
                }
                // Optional tag identifier (`struct g {}` / `union u {}`)
                if p < bytes.len() && (bytes[p].is_ascii_alphabetic() || bytes[p] == b'_') {
                    while p < bytes.len() && is_word_byte(bytes[p]) {
                        p += 1;
                    }
                    while p < bytes.len() && bytes[p].is_ascii_whitespace() {
                        p += 1;
                    }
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
            pos = idx + kw.len();
        }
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
/// Exit status of a program that calls `abort` (`Libc.abortStatus`, 128 + SIGABRT).
const ABORT_STATUS: i64 = 134;


fn has_sanitizer_output(stderr: &[u8]) -> bool {
    let text = String::from_utf8_lossy(stderr);
    text.contains("AddressSanitizer")
        || text.contains("UndefinedBehaviorSanitizer")
        || text.contains("LeakSanitizer")
        || text.contains("runtime error:")
        || (text.contains("SUMMARY:") && text.contains("Sanitizer"))
}

fn contains_hex_prefix(bytes: &[u8]) -> bool {
    bytes.windows(2).any(|w| w == b"0x" || w == b"0X")
}

/// Replace `0x[0-9a-fA-F]+` / `0X[0-9a-fA-F]+` sequences with `0x<ADDR>` so ASLR `%p`
/// pointer values do not cause spurious stdout mismatches while all other bytes match exactly.
fn normalize_hex_addrs(bytes: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if i + 2 < bytes.len()
            && bytes[i] == b'0'
            && (bytes[i + 1] == b'x' || bytes[i + 1] == b'X')
            && bytes[i + 2].is_ascii_hexdigit()
        {
            out.extend_from_slice(b"0x<ADDR>");
            i += 2;
            while i < bytes.len() && bytes[i].is_ascii_hexdigit() {
                i += 1;
            }
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    out
}

fn preview_bytes(bs: &[u8], max_chars: usize) -> String {
    let s = String::from_utf8_lossy(bs);
    let mut out = String::new();
    for (idx, ch) in s.chars().enumerate() {
        if idx >= max_chars {
            out.push_str("...");
            break;
        }
        match ch {
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c.is_control() => {
                use std::fmt::Write as _;
                let _ = write!(out, "\\x{:02x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out
}


// ---------------------------------------------------------------------------
// Part 1: C Semantic Corpus + Core-JSON Roundtrip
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
    clang_stdout_hex: String,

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
        let sample_c = root.join(format!("tests/{stem}.c"));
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
        collect_c_files(&root.join("tests"), false, &mut files);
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
    // The textual pre-filter is for third-party corpora. The repository's own regression
    // tests are never skipped: each of them must translate and run.
    if !item.name.starts_with("local/") && has_unsupported_c_ext(&src) {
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
        .arg(&bin0)
        .arg("-lm");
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
                        let mut o2_ok = true;
                        if !clang_ub && !clang_abort {
                            let bin2 = cache_dir.join(format!("{safe}.o2.bin"));
                            let mut cc2 = Command::new(clang);
                            cc2.args(["-O2", "-Wno-everything"])
                                .args(&item.extra_flags)
                                .arg(&item.cpath)
                                .arg("-o")
                                .arg(&bin2)
                                .arg("-lm");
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
                        let clang_stdout_hex = crate::os_bridge::encode_hex(&r0.stdout);
                        format!(
                            "{{\"schema\":{META_SCHEMA_VER},\"clang_rc\":{clang_rc},\"clang_ub\":{clang_ub},\"clang_abort\":{clang_abort},\"o2_ok\":{o2_ok},\"clang_stdout\":\"{clang_stdout_hex}\"}}"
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
        clang_stdout_hex: meta_val
            .get_str("clang_stdout")
            .unwrap_or("")
            .to_string(),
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
            "[diff] Note: build/cerberus/tests not found; running local tests/*.c only.\n\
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
    // The repository's own programs (`tests/`) are regression tests: one that cannot be
    // prepared (the translator rejects it, Clang does not compile it, …) fails the run.
    let local_skips_mu: Mutex<Vec<(String, String)>> = Mutex::new(Vec::new());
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
                        if all_items[idx].name.starts_with("local/") {
                            local_skips_mu.lock().unwrap().push((all_items[idx].name.clone(), sk.clone()));
                        }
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
    let mut fail_local_skip = local_skips_mu.into_inner().unwrap();
    fail_local_skip.sort();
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
            "{{\"name\":{},\"jsonPath\":{},\"fuel\":{}}}",
            json_str(&p.name),
            json_str(&p.json_path.to_string_lossy()),
            args.fuel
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
    let mut pass_ub_stricter = 0usize;
    let mut pass_n3322 = 0usize;
    let mut skip_oof = 0usize;
    let mut fail_val_mismatch: Vec<(String, String)> = Vec::new();
    let mut fail_missed_ub: Vec<(String, String)> = Vec::new();
    let mut fail_false_ub: Vec<(String, String)> = Vec::new();
    let mut fail_load_err: Vec<(String, String)> = Vec::new();

    for p in &prepped {
        let Some(lr) = lean_map.get(&p.name) else {
            fail_load_err.push((p.name.clone(), "missing result".into()));
            continue;
        };
        if let Some(err) = lr.get_str("loadError") {
            fail_load_err.push((p.name.clone(), err.to_string()));
            continue;
        }
        let status = lr.get_str("status").unwrap_or("");
        let code = lr.get_i64("exit").unwrap_or(0);
        let msg = lr.get_str("msg").unwrap_or("");

        if status == "oof" {
            skip_oof += 1;
        } else if p.clang_ub && N3322_DEFINED.contains(&p.name.as_str()) {
            if status == "ok" {
                pass_n3322 += 1;
            } else {
                fail_val_mismatch.push((
                    p.name.clone(),
                    format!("clang=UB(nonnull) N3322=defined lean={status}({code},{msg})"),
                ));
            }
        } else if p.clang_ub {
            if status == "ub" {
                pass_ub_both += 1;
            } else {
                fail_missed_ub.push((p.name.clone(), format!("clang=UB lean=ok({code})")));
            }
        } else if status == "ok" {
            // Clang ran to an exit status or to `abort`; the model must end the same way.
            let clang_rc = if p.clang_abort { ABORT_STATUS } else { p.clang_rc };
            let lean_rc = code.rem_euclid(256);
            if lean_rc == clang_rc {
                let stdout_mismatch = if let Some(lean_hex) = lr.get_str("stdout") {
                    if lean_hex.eq_ignore_ascii_case(&p.clang_stdout_hex) {
                        None
                    } else {
                        let lean_bs = crate::os_bridge::decode_hex(lean_hex).unwrap_or_default();
                        let clang_bs =
                            crate::os_bridge::decode_hex(&p.clang_stdout_hex).unwrap_or_default();
                        let same =
                            if contains_hex_prefix(&lean_bs) && contains_hex_prefix(&clang_bs) {
                                normalize_hex_addrs(&lean_bs) == normalize_hex_addrs(&clang_bs)
                            } else {
                                lean_bs == clang_bs
                            };
                        if same {
                            None
                        } else {
                            Some(format!(
                                "stdout mismatch: lean=\"{}\" clang=\"{}\"",
                                preview_bytes(&lean_bs, 80),
                                preview_bytes(&clang_bs, 80)
                            ))
                        }
                    }
                } else {
                    None
                };
                if let Some(detail) = stdout_mismatch {
                    fail_val_mismatch.push((p.name.clone(), detail));
                } else {
                    pass_val += 1;
                }
            } else if p.clang_abort {
                fail_val_mismatch.push((p.name.clone(), format!("lean={lean_rc} clang=abort")));
            } else {
                fail_val_mismatch.push((p.name.clone(), format!("lean={lean_rc} clang={clang_rc}")));
            }
        } else if p.expected_ub_name || p.name.starts_with("pnvi/") {
            pass_ub_stricter += 1;
        } else {
            // The model reports UB (or stops at an external it does not model) where Clang's
            // sanitizers report nothing: a completeness gap, counted but only fatal with --strict.
            fail_false_ub.push((p.name.clone(), msg.to_string()));
        }
    }

    let total_pass = pass_val + pass_ub_both + pass_ub_stricter + pass_n3322;
    println!(
        "[diff/corpus] OK: {total_pass} passed (val={pass_val}, ub={pass_ub_both}, stricter={pass_ub_stricter}, n3322={pass_n3322}; skip_oof={skip_oof}, false_ub={})",
        fail_false_ub.len()
    );
    for (label, list) in [
        ("fail_val_mismatch", &fail_val_mismatch),
        ("fail_missed_ub", &fail_missed_ub),
        ("fail_load_err", &fail_load_err),
        ("fail_local_skip", &fail_local_skip),
        ("false_ub", &fail_false_ub),
    ] {
        if !list.is_empty() {
            eprintln!("[diff/corpus] {label}: {}", list.len());
            for (nm, det) in list.iter().take(args.show_issues) {
                eprintln!("  - {nm}: {det}");
            }
        }
    }

    let mut hard_fails =
        fail_val_mismatch.len() + fail_missed_ub.len() + fail_load_err.len() + fail_local_skip.len();
    if args.strict {
        hard_fails += fail_false_ub.len();
    }
    Ok(hard_fails == 0)
}

// ---------------------------------------------------------------------------
// Part 2: Config-Driven Translation of Multi-TU Projects
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
struct ProjectConfig {
    name: String,
    src_dir: PathBuf,
    build_dir: PathBuf,
    ir_dir: PathBuf,
    cmake_targets: Vec<String>,
    c_files: Vec<String>,
    extra_cflags: Vec<String>,
    setup_hint: String,
    lean_code_dir: Option<PathBuf>,
    lean_namespace: Option<String>,
    lean_aggregator: Option<PathBuf>,
    lean_existing_units: HashMap<String, String>,
}

impl ProjectConfig {
    fn parse(text: &str) -> Result<Self, String> {
        let mut kv: HashMap<String, String> = HashMap::new();
        for raw_line in text.lines() {
            let line = raw_line.trim();
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            if let Some((k, v)) = line.split_once("+=") {
                let key = k.trim().to_string();
                let val = v.trim();
                let entry = kv.entry(key).or_default();
                if !entry.is_empty() && !val.is_empty() {
                    entry.push(' ');
                }
                entry.push_str(val);
            } else if let Some((k, v)) = line.split_once('=') {
                kv.insert(k.trim().to_string(), v.trim().to_string());
            } else {
                return Err(format!("invalid project.cfg line (expected key = value): `{line}`"));
            }
        }
        let req = |k: &str| -> Result<String, String> {
            kv.get(k)
                .filter(|v| !v.is_empty())
                .cloned()
                .ok_or_else(|| format!("missing required key `{k}` in project.cfg"))
        };
        let name = req("name")?;
        let src_dir = PathBuf::from(req("src_dir")?);
        let c_files: Vec<String> = kv
            .get("c_files")
            .map(|raw| {
                raw.split(|c: char| c == ',' || c.is_ascii_whitespace())
                    .map(|s| s.trim().to_string())
                    .filter(|s| !s.is_empty())
                    .collect()
            })
            .unwrap_or_default();
        let (build_dir, ir_dir, cmake_targets) = if !c_files.is_empty() {
            let bdir = kv.get("build_dir").filter(|v| !v.is_empty()).map(PathBuf::from).unwrap_or_default();
            let idir = kv.get("ir_dir").filter(|v| !v.is_empty()).map(PathBuf::from).unwrap_or_default();
            (bdir, idir, Vec::new())
        } else {
            let bdir = PathBuf::from(req("build_dir")?);
            let idir = PathBuf::from(req("ir_dir")?);
            let tgts: Vec<String> = req("cmake_targets")?
                .split(',')
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
                .collect();
            (bdir, idir, tgts)
        };
        let extra_cflags = match kv.get("extra_cflags") {
            Some(s) if !s.is_empty() => shlex_split(s)?,
            _ => Vec::new(),
        };
        let setup_hint = kv
            .get("setup_hint")
            .cloned()
            .unwrap_or_else(|| "build target project first".to_string());
        let lean_code_dir = kv
            .get("lean_code_dir")
            .filter(|v| !v.is_empty())
            .map(PathBuf::from);
        let lean_namespace = kv
            .get("lean_namespace")
            .filter(|v| !v.is_empty())
            .cloned();
        let lean_aggregator = kv
            .get("lean_aggregator")
            .filter(|v| !v.is_empty())
            .map(PathBuf::from);
        let mut lean_existing_units = HashMap::new();
        if let Some(raw) = kv.get("lean_existing_units") {
            for entry in raw.split(',') {
                let e = entry.trim();
                if let Some((rel_c, mod_name)) = e.split_once(':') {
                    lean_existing_units.insert(rel_c.trim().to_string(), mod_name.trim().to_string());
                }
            }
        }
        Ok(Self {
            name,
            src_dir,
            build_dir,
            ir_dir,
            cmake_targets,
            c_files,
            extra_cflags,
            setup_hint,
            lean_code_dir,
            lean_namespace,
            lean_aggregator,
            lean_existing_units,
        })
    }

    fn load(path: &Path) -> Result<Self, String> {
        let txt = fs::read_to_string(path)
            .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
        Self::parse(&txt)
    }
}

fn discover_project_configs(root: &Path) -> Vec<PathBuf> {
    let projects_dir = root.join("projects");
    let mut cfgs = Vec::new();
    if let Ok(rd) = fs::read_dir(&projects_dir) {
        for ent in rd.flatten() {
            let p = ent.path().join("project.cfg");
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
    rel_c: String,
    stem: String,
    cflags: Vec<String>,
    out_json: PathBuf,
}

fn lean_mod_ident(rel_c: &str) -> String {
    let base = rel_c.strip_suffix(".c").unwrap_or(rel_c).replace('/', "__");
    let mut cleaned: String = base
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
        .collect();
    if let Some(first) = cleaned.chars().next() {
        if first.is_ascii_lowercase() {
            cleaned.replace_range(0..1, &first.to_ascii_uppercase().to_string());
        } else if !first.is_ascii_uppercase() {
            cleaned.insert_str(0, "U_");
        }
    } else {
        cleaned.push_str("U_unit");
    }
    cleaned
}

/// The flags of a CMake `flags.make` that decide what the preprocessor sees: `C_DEFINES`,
/// `C_INCLUDES`, and the `-D`, `-U` and `-std=` words of `C_FLAGS` (a build type or
/// `CFLAGS` puts `-DNDEBUG` and library switches such as `-DZ_NO_ADLER32_SIMD` there).
/// The translation then reads the source the compiler read.
fn cmake_preprocessor_flags(flags_make: &str) -> Vec<String> {
    let mut cflags = Vec::new();
    for line in flags_make.lines() {
        if let Some(rest) = line
            .strip_prefix("C_DEFINES =")
            .or_else(|| line.strip_prefix("C_INCLUDES ="))
        {
            if let Ok(toks) = shlex_split(rest) {
                cflags.extend(toks);
            }
        } else if let Some(rest) = line.strip_prefix("C_FLAGS =") {
            if let Ok(toks) = shlex_split(rest) {
                cflags.extend(toks.into_iter().filter(|t| {
                    t.starts_with("-D") || t.starts_with("-U") || t.starts_with("-std=")
                }));
            }
        }
    }
    cflags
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
    let build_prefix = build_dir
        .canonicalize()
        .unwrap_or_else(|_| build_dir.to_path_buf());

    for rel_target in cmake_targets {
        let tdir = build_dir.join(rel_target);
        let bm = tdir.join("build.make");
        let fm = tdir.join("flags.make");
        let (Ok(btxt), Ok(ftxt)) = (fs::read_to_string(&bm), fs::read_to_string(&fm)) else {
            continue;
        };
        let mut cflags = cmake_preprocessor_flags(&ftxt);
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
            let rel_path = if let Ok(r) = cfile.strip_prefix(&src_prefix) {
                r
            } else if let Ok(r) = cfile.strip_prefix(&build_prefix) {
                r
            } else {
                continue;
            };
            if !seen.insert(cfile.clone()) {
                continue;
            }
            let rel_c = rel_path.to_string_lossy().replace('\\', "/");
            let stem = rel_c.strip_suffix(".c").unwrap_or(&rel_c).replace('/', "__");
            let out_json = out_dir.join(format!("{stem}.json"));
            jobs.push(TuBuildJob {
                cfile,
                rel_c,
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
) -> Result<(), String> {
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
            "[diff/project:{proj_name}] Translating {}/{} C files via c2lean --core-json...",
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
                    "[diff/project:{proj_name}] ERROR translating {}:\n{}",
                    f.display(),
                    &e[..e.len().min(400)]
                );
            }
            return Err(format!("{} TU translation(s) failed", errs.len()));
        }
        println!(
            "[diff/project:{proj_name}] Translated {} TUs in {:.2}s (0 errors).",
            todo.len(),
            t0.elapsed().as_secs_f64()
        );
    } else {
        println!(
            "[diff/project:{proj_name}] All {} Core-IR JSON files up-to-date.",
            jobs.len()
        );
    }
    Ok(())
}

fn translate_project_lean_code(
    root: &Path,
    cfg: &ProjectConfig,
    jobs: &[TuBuildJob],
    oss_proof: &Path,
    code_dir_rel: &Path,
) -> Result<(), String> {
    let code_dir = root.join(code_dir_rel);
    fs::create_dir_all(&code_dir).map_err(|e| format!("mkdir lean_code_dir failed: {e}"))?;
    let base_ns = cfg
        .lean_namespace
        .as_deref()
        .unwrap_or("Curl.Code.All");
    let tool_mtime = mtime_of(oss_proof).unwrap_or(UNIX_EPOCH);

    let mut all_imports: Vec<String> = Vec::new();
    let mut gen_jobs: Vec<(&TuBuildJob, String, PathBuf)> = Vec::new();
    let mut expected_files: HashSet<String> = HashSet::new();

    for job in jobs {
        if let Some(existing_mod) = cfg.lean_existing_units.get(&job.rel_c) {
            all_imports.push(existing_mod.clone());
            continue;
        }
        let mod_ident = lean_mod_ident(&job.rel_c);
        let full_ns = format!("{base_ns}.{mod_ident}");
        let file_name = format!("{mod_ident}.lean");
        expected_files.insert(file_name.clone());
        let out_lean = code_dir.join(&file_name);
        all_imports.push(full_ns.clone());
        let src_m = mtime_of(&job.cfile).unwrap_or(UNIX_EPOCH);
        if !is_newer_than(&out_lean, src_m, tool_mtime) {
            gen_jobs.push((job, full_ns, out_lean));
        }
    }

    prune_stale_lean_units(&code_dir, &expected_files);

    if !gen_jobs.is_empty() {
        println!(
            "[diff/project:{}] Translating {}/{} C files directly into {} via c2lean --core...",
            cfg.name,
            gen_jobs.len(),
            jobs.len(),
            code_dir_rel.display()
        );
        let t0 = Instant::now();
        let next_idx = AtomicU64::new(0);
        let errs_mu: Mutex<Vec<(PathBuf, String)>> = Mutex::new(Vec::new());
        thread::scope(|s| {
            for _ in 0..2 {
                s.spawn(|| loop {
                    let idx = next_idx.fetch_add(1, Ordering::Relaxed) as usize;
                    if idx >= gen_jobs.len() {
                        break;
                    }
                    let (job, full_ns, out_lean) = &gen_jobs[idx];
                    let res = Command::new(oss_proof)
                        .arg("c2lean")
                        .arg(&job.cfile)
                        .args(["--core", "--namespace", full_ns, "--tu", "tu", "--out"])
                        .arg(out_lean)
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
                    "[diff/project:{}] ERROR translating {}:\n{}",
                    cfg.name,
                    f.display(),
                    &e[..e.len().min(400)]
                );
            }
            return Err(format!("{} Lean Code TU translation(s) failed", errs.len()));
        }
        println!(
            "[diff/project:{}] Generated {} Lean Code TUs in {:.2}s (0 errors).",
            cfg.name,
            gen_jobs.len(),
            t0.elapsed().as_secs_f64()
        );
    } else {
        println!(
            "[diff/project:{}] All {} Lean Code TUs under {} up-to-date.",
            cfg.name,
            jobs.len(),
            code_dir_rel.display()
        );
    }

    write_lean_aggregator(root, cfg, all_imports)
}

/// Remove generated `.lean` units of `code_dir` that the current translation no longer has.
fn prune_stale_lean_units(code_dir: &Path, expected_files: &HashSet<String>) {
    if let Ok(rd) = fs::read_dir(code_dir) {
        for ent in rd.flatten() {
            let fname = ent.file_name().to_string_lossy().into_owned();
            if fname.ends_with(".lean") && !expected_files.contains(&fname) {
                let _ = fs::remove_file(ent.path());
            }
        }
    }
}

fn write_lean_aggregator(
    root: &Path,
    cfg: &ProjectConfig,
    mut all_imports: Vec<String>,
) -> Result<(), String> {
    if let Some(ref agg_rel) = cfg.lean_aggregator {
        let agg_path = root.join(agg_rel);
        all_imports.sort();
        all_imports.dedup();
        let mut agg = String::new();
        for m in &all_imports {
            agg.push_str(&format!("import {m}\n"));
        }
        agg.push_str("\n/-!\n# Auto-generated Whole-Program Code Aggregator\n");
        agg.push_str(&format!(
            "Imports all {} kernel-verified `Core.TranslationUnit` modules for `{}`.\n",
            all_imports.len(),
            cfg.name
        ));
        agg.push_str("Shared identically by both proofs and `cproof run-curl-worker --module`.\n-/\n");
        write_if_changed(&agg_path, &agg)?;
    }
    Ok(())
}

fn write_if_changed(path: &Path, text: &str) -> Result<(), String> {
    if fs::read_to_string(path).map(|old| old == text).unwrap_or(false) {
        return Ok(());
    }
    fs::write(path, text).map_err(|e| format!("failed to write {}: {e}", path.display()))
}

/// Generate the Lean `core_tu` modules of a project from Core-IR JSON files `<stem>.json`
/// (`stem` = the C file's path relative to the project with `/` written `__`): the files
/// `translate_project_tus` just wrote, or the export of the project's reference image
/// (`--ir-root`). A module is the JSON wrapped by `c2lean::wrap_core_json_as_lean`, the
/// same text `c2lean --core` emits, so no compiler and no source tree is needed here.
fn lean_code_from_ir(
    root: &Path,
    cfg: &ProjectConfig,
    ir_files: &[(String, PathBuf)],
    code_dir_rel: &Path,
) -> Result<(), String> {
    let code_dir = root.join(code_dir_rel);
    fs::create_dir_all(&code_dir).map_err(|e| format!("mkdir lean_code_dir failed: {e}"))?;
    let base_ns = cfg.lean_namespace.as_deref().unwrap_or("Curl.Code.All");
    let existing: HashMap<String, &String> = cfg
        .lean_existing_units
        .iter()
        .map(|(rel_c, m)| (tu_stem(rel_c), m))
        .collect();
    let mut all_imports: Vec<String> = Vec::new();
    let mut expected_files: HashSet<String> = HashSet::new();
    let mut written = 0usize;
    for (stem, json_path) in ir_files {
        if let Some(existing_mod) = existing.get(stem) {
            all_imports.push((*existing_mod).clone());
            continue;
        }
        let mod_ident = lean_mod_ident(stem);
        let full_ns = format!("{base_ns}.{mod_ident}");
        let file_name = format!("{mod_ident}.lean");
        if !expected_files.insert(file_name.clone()) {
            return Err(format!("two translation units map to the Lean module `{full_ns}`"));
        }
        let json = fs::read_to_string(json_path)
            .map_err(|e| format!("failed to read {}: {e}", json_path.display()))?;
        let json = json.trim_end();
        let c_name = json
            .strip_prefix("{\"tuId\":\"")
            .and_then(|rest| rest.split_once('"'))
            .map(|(id, _)| id)
            .ok_or_else(|| format!("{} is not a Core-IR translation unit", json_path.display()))?;
        let lean = crate::c2lean::wrap_core_json_as_lean(json, c_name, &full_ns, "tu");
        let out_lean = code_dir.join(&file_name);
        if !fs::read_to_string(&out_lean).map(|old| old == lean).unwrap_or(false) {
            fs::write(&out_lean, lean)
                .map_err(|e| format!("failed to write {}: {e}", out_lean.display()))?;
            written += 1;
        }
        all_imports.push(full_ns);
    }
    prune_stale_lean_units(&code_dir, &expected_files);
    println!(
        "[diff/project:{}] {} Lean Code TUs under {} from Core-IR JSON ({written} written, {} unchanged, {} existing units kept).",
        cfg.name,
        expected_files.len(),
        code_dir_rel.display(),
        expected_files.len() - written,
        all_imports.len() - expected_files.len(),
    );
    write_lean_aggregator(root, cfg, all_imports)
}

/// The Core-IR JSON files of one project in an exported IR tree: `<ir_root>/<name>/*.json`.
fn exported_ir_files(ir_root: &Path, name: &str) -> Result<Vec<(String, PathBuf)>, String> {
    let dir = ir_root.join(name);
    let rd = fs::read_dir(&dir).map_err(|e| format!("failed to read {}: {e}", dir.display()))?;
    let mut files: Vec<(String, PathBuf)> = rd
        .flatten()
        .map(|ent| ent.path())
        .filter(|p| p.extension().is_some_and(|x| x == "json"))
        .filter_map(|p| Some((p.file_stem()?.to_str()?.to_string(), p)))
        .collect();
    files.sort();
    if files.is_empty() {
        return Err(format!("no Core-IR JSON files in {}", dir.display()));
    }
    Ok(files)
}

/// `lib/curlx/dynbuf.c` -> `lib__curlx__dynbuf`: the file stem of a translation unit's IR.
fn tu_stem(rel_c: &str) -> String {
    rel_c.strip_suffix(".c").unwrap_or(rel_c).replace('/', "__")
}

/// Translate every C translation unit of a configured project build.
/// - `ir_dir` receives the Core-IR JSON of every unit (`c2lean --core-json`);
/// - `lean_code_dir` receives the Lean `core_tu` modules, so execution and proof share the
///   exact same kernel-checked `.olean` modules. With an `ir_dir` they are that JSON wrapped;
///   without one (`projects/musl/musl.cfg`) `c2lean --core` writes them directly.
///
/// With `ir_root` nothing is translated: the modules are generated from `<ir_root>/<name>/`,
/// the JSON the project's reference image exported. The host needs neither the image's
/// compiler nor its source trees and runs what the image translated.
fn translate_project(
    root: &Path,
    cfg: &ProjectConfig,
    oss_proof: &Path,
    require_present: bool,
    ir_root: Option<&Path>,
) -> Result<(), String> {
    if let Some(ir_root) = ir_root {
        let code_dir_rel = cfg.lean_code_dir.as_ref().ok_or_else(|| {
            format!("[diff/project:{}] --ir-root needs `lean_code_dir` in the project config", cfg.name)
        })?;
        let files = exported_ir_files(ir_root, &cfg.name)?;
        return lean_code_from_ir(root, cfg, &files, code_dir_rel);
    }
    let out_dir = root.join(&cfg.ir_dir);
    let jobs = if !cfg.c_files.is_empty() {
        let src_dir = root.join(&cfg.src_dir);
        if !src_dir.is_dir() {
            let msg = format!(
                "[diff/project:{}] Note: {} not found ({}).",
                cfg.name,
                cfg.src_dir.display(),
                cfg.setup_hint
            );
            if require_present {
                return Err(msg);
            }
            println!("{msg}");
            return Ok(());
        }
        let mut direct_jobs = Vec::with_capacity(cfg.c_files.len());
        for rel_c in &cfg.c_files {
            let cfile = {
                let from_root = root.join(rel_c);
                if from_root.is_file() {
                    from_root
                } else {
                    src_dir.join(rel_c)
                }
            };
            if !cfile.is_file() {
                return Err(format!(
                    "[diff/project:{}] missing C file: {}",
                    cfg.name,
                    cfile.display()
                ));
            }
            let stem = rel_c.strip_suffix(".c").unwrap_or(rel_c).replace('/', "__");
            direct_jobs.push(TuBuildJob {
                cfile,
                rel_c: rel_c.clone(),
                out_json: out_dir.join(format!("{stem}.json")),
                stem,
                cflags: cfg.extra_cflags.clone(),
            });
        }
        direct_jobs
    } else {
        let build_dir = root.join(&cfg.build_dir);
        if !build_dir.is_dir() {
            let msg = format!(
                "[diff/project:{}] Note: {} not found ({}).",
                cfg.name,
                cfg.build_dir.display(),
                cfg.setup_hint
            );
            if require_present {
                return Err(msg);
            }
            println!("{msg}");
            return Ok(());
        }
        collect_cmake_tus(
            &root.join(&cfg.src_dir),
            &build_dir,
            &cfg.cmake_targets,
            &cfg.extra_cflags,
            &out_dir,
        )
    };
    match &cfg.lean_code_dir {
        Some(code_dir_rel) if cfg.ir_dir.as_os_str().is_empty() => {
            translate_project_lean_code(root, cfg, &jobs, oss_proof, code_dir_rel)
        }
        Some(code_dir_rel) => {
            translate_project_tus(&cfg.name, &jobs, oss_proof, &out_dir)?;
            let files: Vec<(String, PathBuf)> = jobs
                .iter()
                .map(|j| (j.stem.clone(), j.out_json.clone()))
                .collect();
            lean_code_from_ir(root, cfg, &files, code_dir_rel)
        }
        None => translate_project_tus(&cfg.name, &jobs, oss_proof, &out_dir),
    }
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
    if needs_cproof(args.only) && !cproof.is_file() {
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
    if matches!(args.only, OnlyMode::All | OnlyMode::Projects) {
        let cfg_paths = if !args.project_cfgs.is_empty() {
            args.project_cfgs.clone()
        } else {
            discover_project_configs(&root)
        };
        let require_present = args.only == OnlyMode::Projects || !args.project_cfgs.is_empty();
        if cfg_paths.is_empty() && require_present {
            eprintln!("[diff/project] No project configs found (expected projects/*/project.cfg or --project <cfg>).");
            ok = false;
        }
        for cfg_path in &cfg_paths {
            let full_path = if cfg_path.is_absolute() {
                cfg_path.clone()
            } else {
                root.join(cfg_path)
            };
            match ProjectConfig::load(&full_path) {
                Ok(cfg) => {
                    let ir_root = args.ir_root.as_ref().map(|p| {
                        if p.is_absolute() { p.clone() } else { root.join(p) }
                    });
                    if let Err(e) =
                        translate_project(&root, &cfg, &oss_proof, require_present, ir_root.as_deref())
                    {
                        eprintln!("[diff/project:{}] {e}", cfg.name);
                        ok = false;
                    }
                }
                Err(e) => {
                    eprintln!("[diff/project] {e}");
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
    fn test_needs_cproof_only_for_corpus_runs() {
        assert!(needs_cproof(OnlyMode::All));
        assert!(needs_cproof(OnlyMode::Corpus));
        assert!(!needs_cproof(OnlyMode::Projects));
    }

    #[test]
    fn test_shlex_split() {
        assert_eq!(
            shlex_split(r#"--url "http://a b" 'c d' e\ f"#).unwrap(),
            vec!["--url", "http://a b", "c d", "e f"]
        );
        assert!(shlex_split("\"unclosed").is_err());
    }

    #[test]
    fn test_sanitizer_output_and_unsupported_ext() {
        assert!(has_sanitizer_output(b"foo.c:3: runtime error: signed integer overflow"));
        assert!(!has_sanitizer_output(b"Usage: grep [flags]"));
        assert!(has_unsupported_c_ext("int main(){ struct {} x; }"));
        assert!(has_unsupported_c_ext("struct g {}; int main(){ return 0; }"));
        assert!(has_unsupported_c_ext("static union u { } x; int main(){ return 0; }"));
        assert!(has_unsupported_c_ext("int main(){ union {} x; }"));
        assert!(has_unsupported_c_ext(
            "typedef int V __attribute__((__vector_size__(16)));"
        ));
        assert!(has_unsupported_c_ext(
            "extern int b __attribute__((alias(\"a\")));"
        ));
        assert!(has_unsupported_c_ext(
            "extern int b __attribute__ ((alias (\"a\")));"
        ));
        assert!(!has_unsupported_c_ext("int main(){ struct foo { int a; } x; }"));
        assert!(!has_unsupported_c_ext("int main(){ union bar { int a; } x; }"));
        assert!(!has_unsupported_c_ext(
            "__attribute__((optimize(\"-fno-strict-aliasing\"))) int f(void) { return 0; }"
        ));
    }

    #[test]
    fn test_project_config_parse() {
        let raw = "\
# sample config
name = demo
src_dir = build/upstream/demo
build_dir = build/demo
ir_dir = build/demo-ir
cmake_targets = lib/CMakeFiles/a.dir, src/CMakeFiles/b.dir
extra_cflags = -DFOO \"-DBAR=a b\"
";
        let cfg = ProjectConfig::parse(raw).unwrap();
        assert_eq!(cfg.name, "demo");
        assert_eq!(cfg.ir_dir, PathBuf::from("build/demo-ir"));
        assert_eq!(cfg.cmake_targets, vec!["lib/CMakeFiles/a.dir", "src/CMakeFiles/b.dir"]);
        assert_eq!(cfg.extra_cflags, vec!["-DFOO", "-DBAR=a b"]);
        assert!(ProjectConfig::parse("name = x\n").is_err());

        let direct = "\
name = musl
src_dir = build/upstream/musl
extra_cflags = -U__GNUC__
extra_cflags += -Iprojects/musl/shim
c_files = src/string/strstr.c src/stdlib/atoi.c
c_files += src/stdlib/bsearch.c
lean_code_dir = proof/Musl/All
";
        let mcfg = ProjectConfig::parse(direct).unwrap();
        assert_eq!(mcfg.c_files, vec!["src/string/strstr.c", "src/stdlib/atoi.c", "src/stdlib/bsearch.c"]);
        assert_eq!(mcfg.extra_cflags, vec!["-U__GNUC__", "-Iprojects/musl/shim"]);
    }

    #[test]
    fn test_cmake_preprocessor_flags_take_defines_from_c_flags() {
        let fm = "\
# CMAKE generated file: DO NOT EDIT!
C_DEFINES = -DHAVE_HIDDEN -D_LARGEFILE64_SOURCE=1 \"-DNAME=\\\"a b\\\"\"

C_INCLUDES = -I/work/build/dep/zlib -isystem /opt/prefix/include

C_FLAGS = -O2 -DNDEBUG -ffunction-sections -DZ_NO_ADLER32_SIMD -O3 -std=c99 -Wall -UFOO -fPIC
";
        assert_eq!(
            cmake_preprocessor_flags(fm),
            vec![
                "-DHAVE_HIDDEN",
                "-D_LARGEFILE64_SOURCE=1",
                "-DNAME=\"a b\"",
                "-I/work/build/dep/zlib",
                "-isystem",
                "/opt/prefix/include",
                "-DNDEBUG",
                "-DZ_NO_ADLER32_SIMD",
                "-std=c99",
                "-UFOO",
            ]
        );
    }

    #[test]
    fn test_lean_code_from_exported_ir() {
        let nanos = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
        let root = env::temp_dir().join(format!("cproof_ir_root_{}_{nanos}", std::process::id()));
        let ir = root.join("ir/demo");
        fs::create_dir_all(&ir).unwrap();
        let tu = |id: &str| format!("{{\"tuId\":\"{id}\",\"cFile\":\"{id}\",\"fns\":[]}}\n");
        fs::write(ir.join("lib__a-b.json"), tu("a-b.c")).unwrap();
        fs::write(ir.join("src__main.json"), tu("main.c")).unwrap();
        fs::write(ir.join("src__kept.json"), tu("kept.c")).unwrap();
        fs::write(ir.join("notes.txt"), "not IR").unwrap();
        let cfg = ProjectConfig::parse(
            "name = demo\nsrc_dir = s\nbuild_dir = b\nir_dir = i\ncmake_targets = t\n\
             lean_code_dir = proof/Demo/All\nlean_namespace = Demo.All\n\
             lean_aggregator = proof/Demo/All.lean\n\
             lean_existing_units = src/kept.c:Demo.Kept\n",
        )
        .unwrap();
        let code = root.join("proof/Demo/All");
        fs::create_dir_all(&code).unwrap();
        fs::write(code.join("Stale.lean"), "old").unwrap();

        let files = exported_ir_files(&root.join("ir"), "demo").unwrap();
        assert_eq!(files.len(), 3);
        lean_code_from_ir(&root, &cfg, &files, Path::new("proof/Demo/All")).unwrap();

        let unit = fs::read_to_string(code.join("Lib__a_b.lean")).unwrap();
        assert_eq!(
            unit,
            crate::c2lean::wrap_core_json_as_lean(tu("a-b.c").trim_end(), "a-b.c", "Demo.All.Lib__a_b", "tu")
        );
        assert!(unit.contains("namespace Demo.All.Lib__a_b\n\ncore_tu tu r###\"{\"tuId\":\"a-b.c\""));
        assert!(code.join("Src__main.lean").is_file());
        assert!(!code.join("Src__kept.lean").exists());
        assert!(!code.join("Stale.lean").exists());
        let agg = fs::read_to_string(root.join("proof/Demo/All.lean")).unwrap();
        assert!(agg.starts_with(
            "import Demo.All.Lib__a_b\nimport Demo.All.Src__main\nimport Demo.Kept\n"
        ));
        assert!(exported_ir_files(&root.join("ir"), "absent").is_err());
        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn test_normalize_hex_addrs() {
        assert_eq!(
            normalize_hex_addrs(b"p=0x7ffd1234abcd q=0XDEADBEEF!\n"),
            b"p=0x<ADDR> q=0x<ADDR>!\n"
        );
        assert_eq!(normalize_hex_addrs(b"plain 12345 text"), b"plain 12345 text");
        assert_eq!(normalize_hex_addrs(b"0x 0xgg 0x0"), b"0x 0xgg 0x<ADDR>");
        assert!(contains_hex_prefix(b"addr=0x1000"));
        assert!(contains_hex_prefix(b"addr=0X1000"));
        assert!(!contains_hex_prefix(b"hello world"));
    }
}
