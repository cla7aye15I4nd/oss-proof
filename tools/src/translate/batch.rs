//! Translate the actual members of static archives from a Clang compilation database.
//!
//! Pure-`std` Rust replacement for `scripts/translation_batch.py`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, OpenOptions};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

#[cfg(unix)]
use std::os::unix::process::CommandExt;

use crate::common::detect_repo_root;
use crate::common::sha256::sha256_bytes;
use crate::common::toml::TomlValue;
use crate::proof_driver::json::{
    escape_string, to_python_compact_string, JsonValue,
};

use super::ar::{build_disambiguated_inventory, normalize_relpath_py, parse_ar_archive, resolve_path};
use super::build::{expand_glob, resolve_oss_proof_binary, verify_frontend, which};
use super::elf::difference;
use super::report::{read_tsv_dicts, write_tsv_row};
use super::shard::{
    artifact_dir, artifact_file, cache_restore_unit, cache_store_unit, compute_dsl_hash,
    compute_preprocessed_sha256, copy_artifact, extract_compiler_args, load_lakefile, make_cache_key,
    partition_units, read_json, relative_artifact, save_json, unit_canonical_key, unit_dir_name,
};

#[cfg(unix)]
extern "C" {
    fn setsid() -> i32;
    fn kill(pid: i32, sig: i32) -> i32;
}

#[cfg(unix)]
const SIGKILL: i32 = 9;

#[cfg(unix)]
struct LockedFile(File);

#[cfg(unix)]
impl LockedFile {
    fn try_batch(file: File) -> Result<Self, String> {
        file.try_lock().map_err(|err| match err {
            std::fs::TryLockError::WouldBlock => "another phase is writing this batch".to_string(),
            std::fs::TryLockError::Error(err) => format!("failed to lock .batch.lock: {err}"),
        })?;
        Ok(Self(file))
    }
}

#[cfg(unix)]
impl Drop for LockedFile {
    fn drop(&mut self) {
        // A concurrent fork can retain the open file description until its child execs.
        // Release the lock when this phase ends, even while that duplicate is still open.
        let _ = self.0.unlock();
    }
}

pub const COVERAGE_COLUMNS: &[&str] = &[
    "archive",
    "member",
    "source",
    "generated",
    "elaborated",
    "matched",
    "reference_sha256",
    "emitted_sha256",
    "reason",
    "archive_id",
    "canonical_key",
];

// ---------------------------------------------------------------------------
// Dependency-injection hooks (real tools in production, deterministic mocks in tests)
// ---------------------------------------------------------------------------

pub type LeanBuilderFn = Box<dyn Fn() -> Result<(), String> + Send + Sync>;

pub struct PipelineHooks {
    pub verify_frontend: Box<dyn Fn(&Path, Option<&Path>) -> Result<String, String> + Sync>,
    pub invoke: Box<dyn Fn(&[String], &Path, &Path, u64) -> Option<String> + Sync>,
    pub make_lean_builder: Box<dyn Fn(&Path) -> LeanBuilderFn + Sync>,
    pub has_lake: Box<dyn Fn() -> bool + Sync>,
}

impl PipelineHooks {
    pub fn real() -> Self {
        Self {
            verify_frontend: Box::new(|root, frontend| verify_frontend(root, frontend)),
            invoke: Box::new(invoke_real),
            make_lean_builder: Box::new(make_lean_builder_real),
            has_lake: Box::new(|| which("lake").is_some()),
        }
    }
}

// ---------------------------------------------------------------------------
// CLI options & shard validation
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub struct BatchArgs {
    pub phase: Option<String>,
    pub build: Option<PathBuf>,
    pub source: Option<PathBuf>,
    pub database: Option<PathBuf>,
    pub archives: Vec<PathBuf>,
    pub out: PathBuf,
    pub frontend: Option<PathBuf>,
    pub engine: String,
    pub jobs: usize,
    pub timeout: u64,
    pub ar: String,
    pub ranlib: String,
    pub export: Option<PathBuf>,
    pub require_complete: bool,
    pub shard_index: usize,
    pub shard_count: usize,
    pub cache_dir: Option<PathBuf>,
    pub cache_hash_mode: String,
    pub dialect: Option<String>,
    pub dsl_hash: Option<String>,
    pub shard_dirs: Vec<PathBuf>,
    pub shards_glob: Option<String>,
    pub expected_shards: Option<usize>,
    pub project: Option<String>,
    pub all_engines: bool,
}

impl Default for BatchArgs {
    fn default() -> Self {
        Self {
            phase: None,
            build: None,
            source: None,
            database: None,
            archives: Vec::new(),
            out: PathBuf::new(),
            frontend: None,
            engine: "frontend".to_string(),
            jobs: 2,
            timeout: 600,
            ar: "ar".to_string(),
            ranlib: "ranlib".to_string(),
            export: None,
            require_complete: false,
            shard_index: 0,
            shard_count: 1,
            cache_dir: None,
            cache_hash_mode: "preprocess".to_string(),
            dialect: None,
            dsl_hash: None,
            shard_dirs: Vec::new(),
            shards_glob: None,
            expected_shards: None,
            project: None,
            all_engines: false,
        }
    }
}

fn validate_shard_args(shard_index: usize, shard_count: usize) -> Result<(), String> {
    if shard_count < 1 {
        return Err("--shard-count must be >= 1".to_string());
    }
    if shard_index >= shard_count {
        return Err(format!(
            "--shard-index must be in [0, {}]",
            shard_count - 1
        ));
    }
    Ok(())
}

fn slice_batch_for_shard(
    batch: &JsonValue,
    shard_index: usize,
    shard_count: usize,
) -> Result<JsonValue, String> {
    validate_shard_args(shard_index, shard_count)?;
    if let Some(existing) = batch.get("shard") {
        let ex_count = existing.get_usize("shard_count").unwrap_or(1);
        if ex_count > 1 {
            let ex_index = existing.get_usize("shard_index").unwrap_or(0);
            if shard_count > 1 && (ex_index != shard_index || ex_count != shard_count) {
                return Err(format!(
                    "inventory is already partitioned for shard {ex_index}/{ex_count}, cannot run shard {shard_index}/{shard_count}"
                ));
            }
            return Ok(batch.clone());
        }
    }
    if shard_count == 1 {
        return Ok(batch.clone());
    }
    let full_units = batch.get_array("units").ok_or("inventory missing `units`")?;
    let (bins, plan) = partition_units(full_units, shard_count, 0.2)?;
    let shard_units = bins[shard_index].clone();
    let mut arch_counts: BTreeMap<String, usize> = BTreeMap::new();
    for u in full_units {
        if let Some(a) = u.get_str("archive") {
            *arch_counts.entry(a.to_string()).or_insert(0) += 1;
        }
    }
    let arch_counts_json: BTreeMap<String, JsonValue> = arch_counts
        .into_iter()
        .map(|(k, v)| (k, JsonValue::usize(v)))
        .collect();

    let mut out = batch.clone();
    if let Some(obj) = out.as_object_mut() {
        obj.insert("units".into(), JsonValue::Array(shard_units.clone()));
        obj.insert(
            "shard".into(),
            JsonValue::obj([
                ("shard_index", JsonValue::usize(shard_index)),
                ("shard_count", JsonValue::usize(shard_count)),
                (
                    "total_units",
                    JsonValue::usize(plan.get_usize("total_units").unwrap_or(full_units.len())),
                ),
                ("shard_units", JsonValue::usize(shard_units.len())),
                (
                    "load_skew_ratio",
                    plan.get("load_skew_ratio")
                        .cloned()
                        .unwrap_or(JsonValue::Float(1.0)),
                ),
                ("archive_member_counts", JsonValue::Object(arch_counts_json)),
            ]),
        );
    }
    Ok(out)
}

pub fn build_inventory(args: &BatchArgs) -> Result<JsonValue, String> {
    let build = if let Some(b_path) = &args.build {
        if args.database.is_some() || args.source.is_some() || !args.archives.is_empty() {
            return Err(
                "choose either --build or --source, --database and --archive".to_string(),
            );
        }
        read_json(b_path)?
    } else {
        let (Some(src), Some(db)) = (&args.source, &args.database) else {
            return Err(
                "supply --build or all of --source, --database and --archive".to_string(),
            );
        };
        if args.archives.is_empty() {
            return Err(
                "supply --build or all of --source, --database and --archive".to_string(),
            );
        }
        JsonValue::obj([
            (
                "source",
                JsonValue::str(resolve_path(src).to_string_lossy().into_owned()),
            ),
            (
                "database",
                JsonValue::str(resolve_path(db).to_string_lossy().into_owned()),
            ),
            (
                "archives",
                JsonValue::arr(
                    args.archives
                        .iter()
                        .map(|p| JsonValue::str(resolve_path(p).to_string_lossy().into_owned())),
                ),
            ),
        ])
    };

    let archives_arr = build
        .get_array("archives")
        .ok_or("build manifest missing `archives`")?;
    let resolved_archives: Vec<PathBuf> = archives_arr
        .iter()
        .filter_map(|v| v.as_str().map(|s| resolve_path(Path::new(s))))
        .collect();
    let uniq: BTreeSet<&PathBuf> = resolved_archives.iter().collect();
    if resolved_archives.is_empty() || uniq.len() != resolved_archives.len() {
        return Err("expected distinct reference archives".to_string());
    }

    validate_shard_args(args.shard_index, args.shard_count)?;

    let db_path = PathBuf::from(build.get_str("database").ok_or("missing `database`")?);
    let src_path = PathBuf::from(build.get_str("source").ok_or("missing `source`")?);
    let snap_dir = args.out.join("references");

    let mut inv = build_disambiguated_inventory(
        &resolved_archives,
        &db_path,
        &src_path,
        Some(&snap_dir),
        build.get_str("project"),
    )?;

    // Preserve all build.json metadata (commit, compiler, target, bootstrap_commits, ...)
    if let (Some(orig_b), Some(inv_b)) = (
        build.as_object(),
        inv.as_object_mut()
            .and_then(|m| m.get_mut("build"))
            .and_then(JsonValue::as_object_mut),
    ) {
        let mut merged = orig_b.clone();
        for (k, v) in inv_b.iter() {
            merged.insert(k.clone(), v.clone());
        }
        *inv_b = merged;
    }

    slice_batch_for_shard(&inv, args.shard_index, args.shard_count)
}

// ---------------------------------------------------------------------------
// Helpers: object paths, reference bytes, process invocation, namespaces
// ---------------------------------------------------------------------------

pub fn member_obj_path(work: &Path, member: &str, key: &str) -> PathBuf {
    let name = Path::new(member)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("");
    let safe = if name.is_empty() || matches!(name, "." | "..") {
        format!("member_{key}.o")
    } else {
        name.to_string()
    };
    work.join(safe)
}

fn reference_bytes(args: &BatchArgs, row: &JsonValue) -> Result<Vec<u8>, String> {
    if let Some(snap) = row.get_str("snapshot") {
        let p = args.out.join(snap);
        return fs::read(&p).map_err(|e| format!("failed to read snapshot {}: {e}", p.display()));
    }
    let archive = row.get_str("archive").ok_or("row missing `archive`")?;
    let member = row.get_str("member").ok_or("row missing `member`")?;
    let occ = row.get_usize("occurrence_index").unwrap_or(0);
    let target_name = normalize_relpath_py(member);
    if let Ok(members) = parse_ar_archive(Path::new(archive), None, true) {
        for mem in members {
            if mem.member_name == target_name && mem.occurrence_index == occ {
                return Ok(mem.data);
            }
        }
    }
    let out = Command::new(&args.ar)
        .args(["p", archive, member])
        .output()
        .map_err(|e| format!("failed to run `{}`: {e}", args.ar))?;
    if !out.status.success() {
        return Err(format!("`{} p {archive} {member}` failed", args.ar));
    }
    Ok(out.stdout)
}

fn truncate_reason(reason: &str) -> String {
    let trimmed = reason.trim_end_matches(['\r', '\n']);
    let char_len = trimmed.chars().count();
    if char_len <= 260 {
        return trimmed.to_string();
    }
    // Check trailing ` [-W...]`
    if trimmed.ends_with(']') {
        if let Some(idx) = trimmed.rfind(" [-W") {
            let suffix = &trimmed[idx..];
            if !suffix[4..suffix.len() - 1].contains(']') && suffix.len() > 5 {
                let suf_chars = suffix.chars().count();
                let prefix_budget = 254usize.saturating_sub(suf_chars);
                let head: String = trimmed.chars().take(prefix_budget).collect();
                return format!("{head} ...{suffix}");
            }
        }
    }
    trimmed.chars().take(260).collect()
}

fn extract_log_diagnostic(log_text: &str, exit_code: i32) -> String {
    let lines: Vec<&str> = log_text.lines().collect();
    // Pass 1: ValueError / NotImplementedError / RuntimeError
    for line in &lines {
        for tag in ["ValueError: ", "NotImplementedError: ", "RuntimeError: "] {
            if let Some(pos) = line.find(tag) {
                let rest = &line[pos + tag.len()..];
                if !rest.is_empty() {
                    return truncate_reason(rest);
                }
            }
        }
    }
    // Pass 2: (fatal )?error: (.+)
    for line in &lines {
        if let Some(pos) = line.find("fatal error: ") {
            let rest = &line[pos + "fatal error: ".len()..];
            if !rest.is_empty() {
                return truncate_reason(rest);
            }
        } else if let Some(pos) = line.find("error: ") {
            let rest = &line[pos + "error: ".len()..];
            if !rest.is_empty() {
                return truncate_reason(rest);
            }
        }
    }
    format!("exit {exit_code}")
}

pub fn invoke_real(cmd: &[String], cwd: &Path, log: &Path, timeout_secs: u64) -> Option<String> {
    if cmd.is_empty() {
        return Some("empty command".to_string());
    }
    if let Some(parent) = log.parent() {
        let _ = fs::create_dir_all(parent);
    }
    let log_file = match File::create(log) {
        Ok(f) => f,
        Err(e) => return Some(format!("failed to create log {}: {e}", log.display())),
    };
    let err_file = match log_file.try_clone() {
        Ok(f) => f,
        Err(e) => return Some(format!("failed to clone log fd: {e}")),
    };

    let mut command = Command::new(&cmd[0]);
    command
        .args(&cmd[1..])
        .current_dir(cwd)
        .stdin(Stdio::null())
        .stdout(Stdio::from(log_file))
        .stderr(Stdio::from(err_file));

    #[cfg(unix)]
    unsafe {
        command.pre_exec(|| {
            setsid();
            Ok(())
        });
    }

    let mut child = match command.spawn() {
        Ok(c) => c,
        Err(e) => return Some(format!("failed to spawn {}: {e}", cmd[0])),
    };

    let start = Instant::now();
    let timeout = Duration::from_secs(timeout_secs);
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) => {
                if start.elapsed() >= timeout {
                    #[cfg(unix)]
                    unsafe {
                        kill(-(child.id() as i32), SIGKILL);
                    }
                    let _ = child.kill();
                    let _ = child.wait();
                    return Some("timeout".to_string());
                }
                std::thread::sleep(Duration::from_millis(20));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                return Some(format!("wait failed: {e}"));
            }
        }
    };

    if status.success() {
        return None;
    }
    let raw = fs::read(log).unwrap_or_default();
    let text = String::from_utf8_lossy(&raw);
    Some(extract_log_diagnostic(&text, status.code().unwrap_or(1)))
}

pub fn namespace(batch: &JsonValue, row: &JsonValue) -> String {
    let lib = Path::new(row.get_str("archive").unwrap_or(""))
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("");
    let project = batch
        .get("build")
        .and_then(|b| b.get_str("project"))
        .unwrap_or(lib);
    let key_prefix = row
        .get_str("key")
        .unwrap_or("")
        .split('-')
        .next()
        .unwrap_or("");
    let member = row.get_str("member").unwrap_or("");
    let unit = row.get_str("unit").unwrap_or("");
    let occ = row.get_usize("occurrence_index").unwrap_or(0);

    let mut parts = vec![
        JsonValue::str(project),
        JsonValue::str(lib),
        JsonValue::str(key_prefix),
        JsonValue::str(member),
        JsonValue::str(unit),
    ];
    if occ > 0 {
        parts.push(JsonValue::usize(occ));
    }
    let key_bytes = to_python_compact_string(&JsonValue::Array(parts));
    let digest = sha256_bytes(key_bytes.as_bytes());
    let stem_raw = Path::new(unit)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("");
    let stem: String = stem_raw
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect();
    format!("AutoTranslation.TU_{stem}_{}", &digest[..16])
}

fn rewrite_namespace(text: &str, old_ns: &str, new_ns: &str) -> String {
    if old_ns.is_empty() || old_ns == new_ns {
        return text.to_string();
    }
    let old_open = format!("namespace {old_ns}");
    let old_close = format!("end {old_ns}");
    let new_open = format!("namespace {new_ns}");
    let new_close = format!("end {new_ns}");

    let mut out = String::with_capacity(text.len());
    for chunk in text.split_inclusive('\n') {
        let (line, nl) = match chunk.strip_suffix('\n') {
            Some(l) => (l, "\n"),
            None => (chunk, ""),
        };
        if line == old_open {
            out.push_str(&new_open);
        } else if line == old_close {
            out.push_str(&new_close);
        } else {
            out.push_str(line);
        }
        out.push_str(nl);
    }
    out
}

fn effective_dialect(
    args: &BatchArgs,
    batch: &JsonValue,
    pins: &BTreeMap<String, TomlValue>,
) -> String {
    if let Some(explicit) = &args.dialect {
        if !explicit.is_empty() {
            return explicit.clone();
        }
    }
    let build = batch.get("build");
    let target = build
        .and_then(|b| b.get_str("target"))
        .filter(|s| !s.is_empty())
        .or_else(|| pins.get("clang-target").and_then(TomlValue::as_str))
        .unwrap_or("");
    let standard = pins
        .get("clang-standard")
        .and_then(TomlValue::as_str)
        .unwrap_or("");
    let compiler = build
        .and_then(|b| b.get_str("compiler"))
        .unwrap_or("");
    let parts: Vec<&str> = [target, standard, compiler]
        .into_iter()
        .filter(|s| !s.is_empty())
        .collect();
    if parts.is_empty() {
        "default".to_string()
    } else {
        parts.join(":")
    }
}

// ---------------------------------------------------------------------------
// Thread-safe content-addressed cache context
// ---------------------------------------------------------------------------

#[derive(Default)]
struct CacheCounts {
    hits: usize,
    misses: usize,
    stores: usize,
    errors: usize,
}

pub struct CacheContext {
    pub cache_dir: PathBuf,
    pub frontend_rev: String,
    pub dsl_hash: String,
    pub dialect: String,
    pub hash_mode: String,
    counts: Mutex<CacheCounts>,
}

impl CacheContext {
    pub fn new(
        cache_dir: &Path,
        frontend_rev: String,
        dsl_hash: String,
        dialect: String,
        hash_mode: String,
    ) -> Self {
        Self {
            cache_dir: resolve_path(cache_dir),
            frontend_rev,
            dsl_hash,
            dialect,
            hash_mode,
            counts: Mutex::new(CacheCounts::default()),
        }
    }

    pub fn record_hit(&self) {
        self.counts.lock().unwrap().hits += 1;
    }
    pub fn record_miss(&self) {
        self.counts.lock().unwrap().misses += 1;
    }
    pub fn record_store(&self) {
        self.counts.lock().unwrap().stores += 1;
    }
    pub fn record_error(&self) {
        self.counts.lock().unwrap().errors += 1;
    }

    pub fn snapshot(&self, stage_name: &str) -> JsonValue {
        let c = self.counts.lock().unwrap();
        JsonValue::obj([
            ("stage", JsonValue::str(stage_name)),
            (
                "cache_dir",
                JsonValue::str(self.cache_dir.to_string_lossy().into_owned()),
            ),
            ("frontend_rev", JsonValue::str(&self.frontend_rev)),
            ("dsl_hash", JsonValue::str(&self.dsl_hash)),
            ("dialect", JsonValue::str(&self.dialect)),
            ("hash_mode", JsonValue::str(&self.hash_mode)),
            ("hits", JsonValue::usize(c.hits)),
            ("misses", JsonValue::usize(c.misses)),
            ("stores", JsonValue::usize(c.stores)),
            ("errors", JsonValue::usize(c.errors)),
        ])
    }
}

// ---------------------------------------------------------------------------
// Stage 1: generate
// ---------------------------------------------------------------------------

fn stage_generate(
    root: &Path,
    args: &BatchArgs,
    batch: &JsonValue,
    row: &JsonValue,
    work: &Path,
    cache_ctx: Option<&CacheContext>,
    hooks: &PipelineHooks,
) -> Result<JsonValue, String> {
    if let Some(issue) = row.get_str("issue") {
        return Ok(JsonValue::obj([
            ("generated", JsonValue::Bool(false)),
            ("reason", JsonValue::str(issue)),
        ]));
    }
    let (cc, flags, original_input) = extract_compiler_args(row)?;
    let file_name = Path::new(row.get_str("file").ok_or("row missing `file`")?)
        .file_name()
        .and_then(|s| s.to_str())
        .ok_or("invalid file path")?;
    let unit_name = row.get_str("unit").ok_or("row missing `unit`")?;
    let cwd = Path::new(row.get_str("cwd").ok_or("row missing `cwd`")?);
    let model_name = format!("{file_name}.lean");
    let model = work.join(&model_name);
    let ns = namespace(batch, row);

    let mut pp_sha: Option<String> = None;
    let mut ckey: Option<String> = None;

    if let Some(ctx) = cache_ctx {
        match compute_preprocessed_sha256(row, &ctx.hash_mode, None, args.timeout) {
            Ok(s) => pp_sha = Some(s),
            Err(_) => {
                ctx.record_error();
                pp_sha = None;
            }
        }
        if let Some(ref sha_val) = pp_sha {
            let key_val = make_cache_key(
                sha_val,
                &ctx.frontend_rev,
                &ctx.dsl_hash,
                "generate",
                &ctx.dialect,
            );
            let meta = cache_restore_unit(&ctx.cache_dir, &key_val, work, Path::new(&model_name), true)?;
            let index_path = work.join("index.json");
            if let Some(m) = meta {
                if index_path.is_file() {
                    if let Some(cached_ns) = m.get_str("namespace") {
                        if !cached_ns.is_empty() && cached_ns != ns {
                            let text = fs::read_to_string(&model)
                                .map_err(|e| format!("failed to read {}: {e}", model.display()))?;
                            fs::write(&model, rewrite_namespace(&text, cached_ns, &ns))
                                .map_err(|e| format!("failed to write {}: {e}", model.display()))?;
                        }
                    }
                    let mut indexed = read_json(&index_path)?;
                    if let Some(cached_unit) = m.get_str("unit") {
                        if !cached_unit.is_empty() && cached_unit != unit_name {
                            if let JsonValue::Array(ref mut items) = indexed {
                                for item in items.iter_mut() {
                                    if let JsonValue::Array(ref mut tuple) = item {
                                        if tuple.first().and_then(JsonValue::as_str)
                                            == Some(cached_unit)
                                        {
                                            tuple[0] = JsonValue::str(unit_name);
                                        }
                                    }
                                }
                            }
                            save_json(&index_path, &indexed)?;
                        }
                    }
                    let fn_count = indexed.as_array().map(|a| a.len()).unwrap_or(0);
                    ctx.record_hit();
                    return Ok(JsonValue::obj([
                        ("generated", JsonValue::Bool(true)),
                        ("functions", JsonValue::usize(fn_count)),
                        ("cached", JsonValue::Bool(true)),
                        ("preprocessed_sha256", JsonValue::str(sha_val)),
                        ("cache_key", JsonValue::str(&key_val)),
                    ]));
                }
            }
            ctx.record_miss();
            ckey = Some(key_val);
        }
    }

    let oss_bin = resolve_oss_proof_binary(root, args.frontend.as_deref());
    let build = batch.get("build").ok_or("batch missing `build`")?;
    let src_dir = build.get_str("source").ok_or("build missing `source`")?;
    let db_path = Path::new(build.get_str("database").ok_or("build missing `database`")?);
    let gen_hdrs = db_path
        .parent()
        .unwrap_or(Path::new("."))
        .to_string_lossy()
        .into_owned();

    let mut cmd: Vec<String> = vec![
        oss_bin.to_string_lossy().into_owned(),
        "c2lean".into(),
        "--self-contained".into(),
        "--project-headers".into(),
        src_dir.to_string(),
        "--generated-headers".into(),
        gen_hdrs,
        "--function-index".into(),
        work.join("index.json").to_string_lossy().into_owned(),
        "--clang".into(),
        cc,
        "--namespace".into(),
        ns.clone(),
        "--tu".into(),
        "sourceTU".into(),
        "--c-name".into(),
        unit_name.to_string(),
        "--out".into(),
        model.to_string_lossy().into_owned(),
        original_input,
        "--".into(),
    ];
    cmd.extend(flags);

    let err = (hooks.invoke)(&cmd, cwd, &work.join("generate.log"), args.timeout);
    if err.is_none() {
        let indexed = read_json(&work.join("index.json"))?;
        let fn_count = indexed.as_array().map(|a| a.len()).unwrap_or(0);
        let mut res: BTreeMap<String, JsonValue> = BTreeMap::new();
        res.insert("generated".into(), JsonValue::Bool(true));
        res.insert("functions".into(), JsonValue::usize(fn_count));
        if let (Some(ctx), Some(sha_val), Some(key_val)) = (cache_ctx, pp_sha, ckey) {
            let mut meta = BTreeMap::new();
            meta.insert("unit".into(), JsonValue::str(unit_name));
            meta.insert("namespace".into(), JsonValue::str(&ns));
            meta.insert("functions".into(), JsonValue::usize(fn_count));
            meta.insert("preprocessed_sha256".into(), JsonValue::str(&sha_val));
            meta.insert("frontend_rev".into(), JsonValue::str(&ctx.frontend_rev));
            meta.insert("dsl_hash".into(), JsonValue::str(&ctx.dsl_hash));
            meta.insert("dialect".into(), JsonValue::str(&ctx.dialect));
            let mut extras = BTreeMap::new();
            extras.insert("index.json".into(), work.join("index.json"));
            let gen_log = work.join("generate.log");
            if gen_log.is_file() {
                extras.insert("generate.log".into(), gen_log);
            }
            cache_store_unit(&ctx.cache_dir, &key_val, &model, meta, Some(&extras))?;
            ctx.record_store();
            res.insert("cached".into(), JsonValue::Bool(false));
            res.insert("preprocessed_sha256".into(), JsonValue::str(&sha_val));
            res.insert("cache_key".into(), JsonValue::str(&key_val));
        }
        return Ok(JsonValue::Object(res));
    }
    Ok(JsonValue::obj([
        ("generated", JsonValue::Bool(false)),
        ("reason", JsonValue::str(err.unwrap())),
    ]))
}

// ---------------------------------------------------------------------------
// Stage 2: emit
// ---------------------------------------------------------------------------

/// Adapt frontend syntax to the unified proof DSL (which natively supports
/// `__c_fallthrough` and `externHidden`).
pub fn proof_model(model: &str) -> String {
    model.replace("#[unproved]\n", "")
}

pub fn restore_system_headers(source: &Path) -> Result<(), String> {
    const BEGIN: &str = "/* c2lean:system-begin */";
    const END: &str = "/* c2lean:system-end */";

    let content = fs::read_to_string(source)
        .map_err(|e| format!("failed to read {}: {e}", source.display()))?;
    if !content.contains(BEGIN) {
        return Ok(());
    }

    // Step 1: Collapse consecutive `^END\s+BEGIN$` spans into "".
    let mut merged = String::with_capacity(content.len());
    let bytes = content.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let at_line_start = i == 0 || bytes[i - 1] == b'\n';
        if at_line_start && content[i..].starts_with(END) {
            let mut j = i + END.len();
            let ws_start = j;
            while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            if j > ws_start && content[j..].starts_with(BEGIN) {
                let after = j + BEGIN.len();
                if after == bytes.len() || bytes[after] == b'\n' {
                    i = after;
                    continue;
                }
            }
        }
        let ch = content[i..].chars().next().unwrap();
        merged.push(ch);
        i += ch.len_utf8();
    }

    // Step 2: Replace each `^BEGIN\n(.*?)^END$` block with `#include "c2lean-system-N.h"`.
    let mut result = String::with_capacity(merged.len());
    let mbytes = merged.as_bytes();
    let parent = source.parent().unwrap_or(Path::new("."));
    let mut number = 0usize;
    let mut pos = 0usize;
    while pos < mbytes.len() {
        let at_line_start = pos == 0 || mbytes[pos - 1] == b'\n';
        let begin_nl = format!("{BEGIN}\n");
        if at_line_start && merged[pos..].starts_with(&begin_nl) {
            let body_start = pos + begin_nl.len();
            let mut search = body_start;
            let mut found_end = None;
            while search < mbytes.len() {
                if (search == 0 || mbytes[search - 1] == b'\n') && merged[search..].starts_with(END)
                {
                    let after_end = search + END.len();
                    if after_end == mbytes.len() || mbytes[after_end] == b'\n' {
                        found_end = Some((search, after_end));
                        break;
                    }
                }
                if let Some(nl) = merged[search..].find('\n') {
                    search += nl + 1;
                } else {
                    break;
                }
            }
            if let Some((body_end, after_end)) = found_end {
                number += 1;
                let name = format!("c2lean-system-{number}.h");
                let hdr_body = format!("#pragma clang system_header\n{}", &merged[body_start..body_end]);
                fs::write(parent.join(&name), hdr_body)
                    .map_err(|e| format!("failed to write {name}: {e}"))?;
                result.push_str(&format!("#include \"{name}\""));
                pos = after_end;
                continue;
            }
        }
        let ch = merged[pos..].chars().next().unwrap();
        result.push(ch);
        pos += ch.len_utf8();
    }

    if result.contains(BEGIN) || result.contains(END) {
        return Err("unbalanced system declaration markers".to_string());
    }
    fs::write(source, result).map_err(|e| format!("failed to write {}: {e}", source.display()))
}

fn is_bitfield_width_after(slice: &str) -> bool {
    let bytes = slice.as_bytes();
    for (idx, &b) in bytes.iter().enumerate() {
        if b == b':' {
            let mut j = idx + 1;
            while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            let d_start = j;
            while j < bytes.len() && bytes[j].is_ascii_digit() {
                j += 1;
            }
            if j > d_start {
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j < bytes.len() && bytes[j] == b';' {
                    return true;
                }
            }
        }
    }
    false
}

fn is_compound_literal_prefix(prefix: &str) -> bool {
    let trimmed = prefix.trim_end();
    if !trimmed.ends_with(')') {
        return false;
    }
    let Some(open) = trimmed.rfind('(') else {
        return false;
    };
    if open > 0 {
        let prev = trimmed[..open].chars().next_back().unwrap();
        if prev.is_ascii_alphanumeric() || prev == '_' || prev == ')' {
            return false;
        }
    }
    let inside = &trimmed[open + 1..trimmed.len() - 1];
    let rest = inside
        .strip_prefix("struct ")
        .or_else(|| inside.strip_prefix("union "))
        .unwrap_or(inside);
    let mut chars = rest.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == '_') {
        return false;
    }
    chars.all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | ' ' | '*'))
}

fn elaboration_reason(issue: &str, runner: &Path, log: &Path) -> String {
    let raw = fs::read(log).unwrap_or_default();
    let log_text = String::from_utf8_lossy(&raw);
    let mut found = None;
    for line in log_text.lines() {
        if let Some(pos) = line.find("Emit.lean:") {
            let rest = &line[pos + "Emit.lean:".len()..];
            let mut parts = rest.splitn(3, ':');
            if let (Some(l_s), Some(c_s), Some(msg_part)) =
                (parts.next(), parts.next(), parts.next())
            {
                if let (Ok(l_num), Ok(c_num)) = (l_s.parse::<usize>(), c_s.parse::<usize>()) {
                    if let Some(err_msg) = msg_part.strip_prefix(" error: ") {
                        found = Some((l_num, c_num, err_msg.to_string()));
                        break;
                    }
                }
            }
        }
    }
    let Some((line_no, col, msg)) = found else {
        return issue.to_string();
    };
    if msg != issue {
        return issue.to_string();
    }
    let Ok(src) = fs::read_to_string(runner) else {
        return issue.to_string();
    };
    let lines: Vec<&str> = src.lines().collect();
    if line_no == 0 || line_no > lines.len() {
        return issue.to_string();
    }
    let line = lines[line_no - 1];
    let byte_col = line
        .char_indices()
        .nth(col)
        .map(|(idx, _)| idx)
        .unwrap_or(line.len());
    let after = &line[byte_col..];
    let before = &line[..byte_col];

    let token: String = {
        let mut chars = after.chars();
        let mut tok = String::new();
        if let Some(first) = chars.next() {
            if first.is_ascii_alphabetic() || first == '_' {
                tok.push(first);
                for c in chars {
                    if c.is_ascii_alphanumeric() || c == '_' {
                        tok.push(c);
                    } else {
                        break;
                    }
                }
            }
        }
        tok
    };

    if issue.contains("registered C typedef name") && !token.is_empty() {
        return format!("unrecognized DSL type: {token}");
    }
    if issue.starts_with("unexpected token ':'") && is_bitfield_width_after(after) {
        return "unsupported DSL syntax: bit-field width".to_string();
    }
    if issue.starts_with("unexpected token '{'") {
        if before.ends_with("__c_stmt_expr(") {
            return "unsupported DSL syntax: statement expression".to_string();
        }
        if is_compound_literal_prefix(before) {
            return "unsupported DSL syntax: compound literal".to_string();
        }
    }
    issue.to_string()
}

fn inject_hidden_macro(model: &str) -> String {
    if !(model.contains("c_link_alias C2L_HIDDEN := hidden")
        || model.contains("c_link_alias C2L_EXTERN_HIDDEN := externHidden"))
        || model.contains("#undef C99_HIDDEN")
    {
        return model.to_string();
    }
    let mut out = String::with_capacity(model.len() + 128);
    let mut inserted = false;
    for chunk in model.split_inclusive('\n') {
        let (line, nl) = match chunk.strip_suffix('\n') {
            Some(l) => (l, "\n"),
            None => (chunk, ""),
        };
        out.push_str(line);
        if !inserted && line.starts_with("c_tu_begin ") {
            out.push_str("\nc_pp \"#undef C99_HIDDEN\"");
            out.push_str("\nc_pp \"#define C99_HIDDEN __attribute__((visibility(\\\"hidden\\\")))\"");
            inserted = true;
        }
        out.push_str(nl);
    }
    out
}

fn json_quote_str(s: &str) -> String {
    let mut out = String::new();
    escape_string(s, &mut out);
    out
}

fn stage_emit(
    root: &Path,
    args: &BatchArgs,
    batch: &JsonValue,
    row: &JsonValue,
    work: &Path,
    cache_ctx: Option<&CacheContext>,
    ensure_lean_built: Option<&LeanBuilderFn>,
    hooks: &PipelineHooks,
) -> Result<JsonValue, String> {
    let key = row.get_str("key").ok_or("row missing `key`")?;
    let parent = args.out.join("units").join(key);
    let generated = read_json(&parent.join("generate.json"))?;
    if let Some(reason) = generated.get_str("reason") {
        return Ok(JsonValue::obj([
            ("elaborated", JsonValue::Bool(false)),
            ("reason", JsonValue::str(reason)),
        ]));
    }
    let filename = Path::new(row.get_str("file").ok_or("row missing `file`")?)
        .file_name()
        .and_then(|s| s.to_str())
        .ok_or("invalid file path")?;
    let unit_name = row.get_str("unit").ok_or("row missing `unit`")?;
    let ns = namespace(batch, row);
    let dest = work.join(filename);
    let model_name = format!("{filename}.lean");
    let model_dest = work.join(&model_name);

    // Clean stale generated headers and emitted.c
    if let Ok(rd) = fs::read_dir(work) {
        for entry in rd.flatten() {
            let p = entry.path();
            if p.extension().and_then(|s| s.to_str()) == Some("h") {
                let _ = fs::remove_file(&p);
            }
        }
    }
    let _ = fs::remove_file(work.join("emitted.c"));

    let mut pp_sha: Option<String> = None;
    let mut ckey: Option<String> = None;

    if let Some(ctx) = cache_ctx {
        pp_sha = generated.get_str("preprocessed_sha256").map(String::from);
        if pp_sha.is_none() {
            match compute_preprocessed_sha256(row, &ctx.hash_mode, None, args.timeout) {
                Ok(s) => pp_sha = Some(s),
                Err(_) => {
                    ctx.record_error();
                    pp_sha = None;
                }
            }
        }
        if let Some(ref sha_val) = pp_sha {
            let key_val = make_cache_key(
                sha_val,
                &ctx.frontend_rev,
                &ctx.dsl_hash,
                &args.engine,
                &ctx.dialect,
            );
            let meta = cache_restore_unit(&ctx.cache_dir, &key_val, work, Path::new(&model_name), true)?;
            let restored_c = work.join("emitted.c");
            if let Some(m) = meta {
                if restored_c.is_file() {
                    if restored_c != dest {
                        fs::rename(&restored_c, &dest).map_err(|e| {
                            format!("failed to move restored emitted.c -> {}: {e}", dest.display())
                        })?;
                    }
                    if let Some(cached_ns) = m.get_str("namespace") {
                        if !cached_ns.is_empty() && cached_ns != ns {
                            let text = fs::read_to_string(&model_dest).map_err(|e| {
                                format!("failed to read {}: {e}", model_dest.display())
                            })?;
                            fs::write(&model_dest, rewrite_namespace(&text, cached_ns, &ns))
                                .map_err(|e| {
                                    format!("failed to write {}: {e}", model_dest.display())
                                })?;
                        }
                    }
                    ctx.record_hit();
                    return Ok(JsonValue::obj([
                        ("elaborated", JsonValue::Bool(true)),
                        ("cached", JsonValue::Bool(true)),
                        ("cache_key", JsonValue::str(&key_val)),
                    ]));
                }
            }
            ctx.record_miss();
            ckey = Some(key_val);
        }
    }

    if let Some(ensure) = ensure_lean_built {
        ensure()?;
    }

    let mut model = fs::read_to_string(parent.join(format!("{filename}.lean")))
        .map_err(|e| format!("failed to read generated lean file: {e}"))?;
    model = rewrite_namespace(&model, "Translation.Unit", &ns);
    model = inject_hidden_macro(&model);
    if args.engine == "proof" {
        model = proof_model(&model);
    }
    fs::write(&model_dest, &model)
        .map_err(|e| format!("failed to write {}: {e}", model_dest.display()))?;

    let index = read_json(&parent.join("index.json"))?;
    let index_arr = index.as_array().ok_or("index.json is not an array")?;
    let mut local_names = Vec::new();
    let mut expected_names = Vec::new();
    for entry in index_arr {
        if let Some(tuple) = entry.as_array() {
            let origin = tuple.first().and_then(JsonValue::as_str).unwrap_or("");
            let fname = tuple.get(1).and_then(JsonValue::as_str).unwrap_or("");
            if origin == unit_name {
                local_names.push(JsonValue::str(fname));
            }
            expected_names.push(fname.to_string());
        }
    }

    let dest_json = json_quote_str(&dest.to_string_lossy());
    let local_json = to_python_compact_string(&JsonValue::Array(local_names));
    let runner = work.join("Emit.lean");
    let runner_src = format!(
        "import C99.EmitC\n{model}\n#eval show IO Unit from do\n  let dest : System.FilePath := {dest_json}\n  let localNames : List String := {local_json}\n  let tu := {ns}.sourceTU\n  let items ← tu.items.mapM fun item => do\n    if let C99.TopItem.fnDef fn := item then\n      if fn.linkage == .staticInline && !localNames.contains fn.name then\n        let header := fn.name ++ \".inline.h\"\n        IO.FS.writeFile (dest.parent.get! / header) (C99.EmitC.emitTopItem item ++ \"\\n\")\n        return C99.TopItem.includeLocal header\n    return item\n  IO.FS.writeFile dest (C99.EmitC.emitTU {{ tu with items := items }})\n  IO.FS.writeFile (dest.parent.get! / \"names.txt\")\n    (String.intercalate \"\\n\" (tu.items.filterMap fun | .fnDef fn => some fn.name | _ => none))\n"
    );
    fs::write(&runner, &runner_src)
        .map_err(|e| format!("failed to write {}: {e}", runner.display()))?;

    let cmd = vec![
        "lake".to_string(),
        "env".to_string(),
        "lean".to_string(),
        "-j".to_string(),
        "1".to_string(),
        "-DwarningAsError=true".to_string(),
        runner.to_string_lossy().into_owned(),
    ];
    let emit_log = work.join("emit.log");
    let mut issue = (hooks.invoke)(&cmd, root, &emit_log, args.timeout);
    if issue.is_none() {
        restore_system_headers(&dest)?;
    }
    if let Some(ref iss) = issue {
        issue = Some(elaboration_reason(iss, &runner, &emit_log));
    }
    if issue.is_none() {
        let names_text = fs::read_to_string(work.join("names.txt"))
            .map_err(|e| format!("failed to read names.txt: {e}"))?;
        let actual: Vec<&str> = names_text.lines().collect();
        let actual_set: BTreeSet<&str> = actual.iter().copied().collect();
        let expected_set: BTreeSet<&str> = expected_names.iter().map(String::as_str).collect();
        if actual_set.len() != actual.len()
            || expected_set.len() != expected_names.len()
            || !expected_set.is_subset(&actual_set)
        {
            issue = Some("function-body inventory disagrees with Clang".to_string());
        }
    }

    let mut res: BTreeMap<String, JsonValue> = BTreeMap::new();
    res.insert("elaborated".into(), JsonValue::Bool(issue.is_none()));
    if let Some(ref iss) = issue {
        res.insert("reason".into(), JsonValue::str(iss));
    }
    if issue.is_none() {
        if let (Some(ctx), Some(sha_val), Some(key_val)) = (cache_ctx, pp_sha, ckey) {
            let mut extra = BTreeMap::new();
            extra.insert("emitted.c".into(), dest.clone());
            let mut hdrs = Vec::new();
            if let Ok(rd) = fs::read_dir(work) {
                for entry in rd.flatten() {
                    let p = entry.path();
                    if p.extension().and_then(|s| s.to_str()) == Some("h") {
                        hdrs.push(p);
                    }
                }
            }
            hdrs.sort();
            for hdr in hdrs {
                if let Some(name) = hdr.file_name().and_then(|s| s.to_str()) {
                    extra.insert(name.to_string(), hdr);
                }
            }
            let mut meta = BTreeMap::new();
            meta.insert("unit".into(), JsonValue::str(unit_name));
            meta.insert("namespace".into(), JsonValue::str(&ns));
            meta.insert("engine".into(), JsonValue::str(&args.engine));
            meta.insert("preprocessed_sha256".into(), JsonValue::str(&sha_val));
            meta.insert("frontend_rev".into(), JsonValue::str(&ctx.frontend_rev));
            meta.insert("dsl_hash".into(), JsonValue::str(&ctx.dsl_hash));
            meta.insert("dialect".into(), JsonValue::str(&ctx.dialect));
            cache_store_unit(&ctx.cache_dir, &key_val, &model_dest, meta, Some(&extra))?;
            ctx.record_store();
            res.insert("cached".into(), JsonValue::Bool(false));
            res.insert("cache_key".into(), JsonValue::str(&key_val));
        }
    }
    Ok(JsonValue::Object(res))
}

// ---------------------------------------------------------------------------
// Stage 3: compare
// ---------------------------------------------------------------------------

/// Return unique warning groups already emitted on the original upstream C source.
pub fn original_warnings(generate_log: &Path) -> Vec<String> {
    let Ok(bytes) = fs::read(generate_log) else {
        return Vec::new();
    };
    let text = String::from_utf8_lossy(&bytes);
    let mut seen: Vec<String> = Vec::new();
    for line in text.lines() {
        if !line.contains(": warning:") {
            continue;
        }
        let trimmed = line.trim_end();
        let Some(without_rbracket) = trimmed.strip_suffix(']') else {
            continue;
        };
        let Some(pos) = without_rbracket.rfind("[-W") else {
            continue;
        };
        let group = &without_rbracket[pos + 3..];
        if !group.is_empty()
            && group
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
            && !seen.iter().any(|s| s == group)
        {
            seen.push(group.to_string());
        }
    }
    seen
}

fn stage_compare(
    args: &BatchArgs,
    row: &JsonValue,
    work: &Path,
    hooks: &PipelineHooks,
) -> Result<JsonValue, String> {
    let _ = fs::remove_file(work.join("object-diff.json"));
    let emitted = read_json(&work.join("emit.json"))?;
    if !emitted.get_bool("elaborated").unwrap_or(false) {
        return Ok(JsonValue::obj([
            ("matched", JsonValue::Bool(false)),
            (
                "reason",
                JsonValue::str(emitted.get_str("reason").unwrap_or("")),
            ),
        ]));
    }
    let (cc, flags, _) = extract_compiler_args(row)?;
    let filename = Path::new(row.get_str("file").ok_or("row missing `file`")?)
        .file_name()
        .and_then(|s| s.to_str())
        .ok_or("invalid file path")?;
    let cwd = Path::new(row.get_str("cwd").ok_or("row missing `cwd`")?);
    let member = row.get_str("member").ok_or("row missing `member`")?;
    let key = row.get_str("key").ok_or("row missing `key`")?;
    let dest = work.join(filename);
    let obj = member_obj_path(work, member, key);
    let _ = fs::remove_file(&obj);

    let mut cmd = vec![cc];
    cmd.extend(flags);
    cmd.push("-Werror".into());
    for w in original_warnings(&args.out.join("units").join(key).join("generate.log")) {
        cmd.push(format!("-Wno-error={w}"));
    }
    cmd.push("-c".into());
    cmd.push(dest.to_string_lossy().into_owned());
    cmd.push("-o".into());
    cmd.push(obj.to_string_lossy().into_owned());

    if let Some(err) = (hooks.invoke)(&cmd, cwd, &work.join("compile.log"), args.timeout) {
        return Ok(JsonValue::obj([
            ("matched", JsonValue::Bool(false)),
            ("reason", JsonValue::str(err)),
        ]));
    }

    let produced =
        fs::read(&obj).map_err(|e| format!("failed to read compiled {}: {e}", obj.display()))?;
    let reference = reference_bytes(args, row)?;
    let digest = sha256_bytes(&produced);
    let expected_sha = row.get_str("reference_sha256").unwrap_or("");
    if sha256_bytes(&reference) != expected_sha {
        return Err(format!("reference member changed during the batch: {member}"));
    }
    if produced != reference {
        let mut reason = "object bytes differ".to_string();
        if let Some(detail) = difference(&reference, &produced) {
            save_json(&work.join("object-diff.json"), &detail.to_json())?;
            reason.push_str(" \u{2013} ");
            reason.push_str(&detail.category);
        }
        return Ok(JsonValue::obj([
            ("matched", JsonValue::Bool(false)),
            ("emitted_sha256", JsonValue::str(digest)),
            ("reason", JsonValue::str(reason)),
        ]));
    }
    Ok(JsonValue::obj([
        ("matched", JsonValue::Bool(true)),
        ("emitted_sha256", JsonValue::str(digest)),
    ]))
}

// ---------------------------------------------------------------------------
// Lean builder + stage parallel driver
// ---------------------------------------------------------------------------

fn make_lean_builder_real(project: &Path) -> LeanBuilderFn {
    let project = project.to_path_buf();
    let built = Arc::new(Mutex::new(false));
    Box::new(move || {
        let mut guard = built.lock().unwrap();
        if *guard {
            return Ok(());
        }
        if which("lake").is_none() {
            return Err("lake is required for Lean elaboration".to_string());
        }
        let lock_dir = project.join(".lake");
        fs::create_dir_all(&lock_dir)
            .map_err(|e| format!("failed to create {}: {e}", lock_dir.display()))?;
        let lock_file = OpenOptions::new()
            .create(true)
            .write(true)
            .truncate(false)
            .open(lock_dir.join("translation-emit-build.lock"))
            .map_err(|e| format!("failed to open lean build lock: {e}"))?;
        #[cfg(unix)]
        let lock_file = {
            lock_file
                .lock()
                .map_err(|e| format!("failed to lock lean build: {e}"))?;
            LockedFile(lock_file)
        };
        let status = Command::new("lake")
            .args(["build", "--wfail", "C99.DSL", "C99.EmitC"])
            .current_dir(&project)
            .status()
            .map_err(|e| format!("failed to run lake build: {e}"))?;
        drop(lock_file);
        if !status.success() {
            return Err(format!("lake build failed with {:?}", status.code()));
        }
        *guard = true;
        Ok(())
    })
}

#[derive(Clone, Copy)]
enum StageKind {
    Generate,
    Emit,
    Compare,
}

impl StageKind {
    fn name(self) -> &'static str {
        match self {
            StageKind::Generate => "generate",
            StageKind::Emit => "emit",
            StageKind::Compare => "compare",
        }
    }
    fn bool_key(self) -> &'static str {
        match self {
            StageKind::Generate => "generated",
            StageKind::Emit => "elaborated",
            StageKind::Compare => "matched",
        }
    }
}

fn run_stage(
    root: &Path,
    args: &BatchArgs,
    batch: &JsonValue,
    kind: StageKind,
    cache_ctx: Option<&CacheContext>,
    hooks: &PipelineHooks,
) -> Result<(), String> {
    let stage_name = match kind {
        StageKind::Generate => "units",
        StageKind::Emit | StageKind::Compare => &args.engine,
    };
    let dest = artifact_dir(&args.out, Path::new(stage_name), true)?;
    if matches!(kind, StageKind::Emit | StageKind::Compare) {
        for old in ["summary.json", "summary.md", "coverage.tsv"] {
            let _ = fs::remove_file(dest.join(old));
        }
    }

    let ensure_lean_built = if matches!(kind, StageKind::Emit) {
        let builder = (hooks.make_lean_builder)(root);
        if cache_ctx.is_none() {
            builder()?;
        }
        Some(builder)
    } else {
        None
    };

    let units = batch.get_array("units").ok_or("batch missing `units`")?;
    let next_idx = Mutex::new(0usize);
    let fatal_err: Mutex<Option<String>> = Mutex::new(None);
    let worker_count = args.jobs.max(1).min(units.len().max(1));

    std::thread::scope(|scope| {
        for _ in 0..worker_count {
            scope.spawn(|| loop {
                if fatal_err.lock().unwrap().is_some() {
                    break;
                }
                let idx = {
                    let mut g = next_idx.lock().unwrap();
                    let cur = *g;
                    if cur >= units.len() {
                        break;
                    }
                    *g += 1;
                    cur
                };
                let row = &units[idx];
                let key = row.get_str("key").unwrap_or("unknown");
                let member = row.get_str("member").unwrap_or("unknown");
                let work = match artifact_dir(&dest, Path::new(key), true) {
                    Ok(work) => work,
                    Err(e) => {
                        *fatal_err.lock().unwrap() = Some(e);
                        break;
                    }
                };
                let artifact = work.join(format!("{}.json", kind.name()));
                let _ = fs::remove_file(&artifact);
                if matches!(kind, StageKind::Emit) {
                    let _ = fs::remove_file(work.join("compare.json"));
                }

                let res = match kind {
                    StageKind::Generate => {
                        stage_generate(root, args, batch, row, &work, cache_ctx, hooks)
                    }
                    StageKind::Emit => stage_emit(
                        root,
                        args,
                        batch,
                        row,
                        &work,
                        cache_ctx,
                        ensure_lean_built.as_ref(),
                        hooks,
                    ),
                    StageKind::Compare => stage_compare(args, row, &work, hooks),
                };

                let result_val = match res {
                    Ok(v) => v,
                    Err(msg) => {
                        if msg.starts_with("reference member changed during the batch:") {
                            *fatal_err.lock().unwrap() = Some(msg);
                            break;
                        }
                        JsonValue::obj([
                            (kind.bool_key(), JsonValue::Bool(false)),
                            ("reason", JsonValue::str(msg)),
                        ])
                    }
                };

                if let Err(e) = save_json(&artifact, &result_val) {
                    *fatal_err.lock().unwrap() = Some(e);
                    break;
                }
                let suffix = if result_val.get_bool("cached").unwrap_or(false) {
                    " (cached)"
                } else {
                    ""
                };
                println!(
                    "{}: {member}: {}{suffix}",
                    kind.name(),
                    result_val.get_str("reason").unwrap_or("ok")
                );
            });
        }
    });

    if let Some(err) = fatal_err.into_inner().unwrap() {
        return Err(err);
    }

    if let Some(ctx) = cache_ctx {
        let stage_label = match kind {
            StageKind::Generate => "generate".to_string(),
            _ => format!("emit:{}", args.engine),
        };
        let stats = ctx.snapshot(&stage_label);
        save_json(&dest.join("cache-stats.json"), &stats)?;
        println!(
            "cache ({}): {} hits, {} misses, {} stored",
            stats.get_str("stage").unwrap_or(""),
            stats.get_usize("hits").unwrap_or(0),
            stats.get_usize("misses").unwrap_or(0),
            stats.get_usize("stores").unwrap_or(0),
        );
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Reporting & failure classification
// ---------------------------------------------------------------------------

pub fn failure_group(reason: &str) -> String {
    // Match `\[-W(?:error,)?(-W[\w-]+)\]`
    let bytes = reason.as_bytes();
    let mut pos = 0usize;
    while let Some(rel) = reason[pos..].find("[-W") {
        let start = pos + rel;
        let mut j = start + 3;
        if reason[j..].starts_with("error,") {
            j += 6;
        }
        if reason[j..].starts_with("-W") {
            let cap_start = j;
            j += 2;
            let name_start = j;
            while j < bytes.len()
                && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_' || bytes[j] == b'-')
            {
                j += 1;
            }
            if j > name_start && j < bytes.len() && bytes[j] == b']' {
                return reason[cap_start..j].to_string();
            }
        }
        pos = start + 3;
    }

    let lower = reason.to_lowercase();
    for prefix in [
        "unexpected token",
        "unexpected identifier",
        "unknown identifier",
        "expected expected registered C typedef name",
        "use of undeclared identifier",
        "call to undeclared function",
        "invalid application of",
        "unsupported source language",
        "incompatible",
        "conflicting types for",
        "redefinition of",
        "unknown type name",
    ] {
        if lower.starts_with(prefix) {
            return prefix.to_string();
        }
    }
    reason.to_string()
}

fn html_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#x27;"),
            c => out.push(c),
        }
    }
    out
}

#[derive(Debug, Clone)]
struct CoverageRow {
    archive: String,
    member: String,
    source: String,
    generated: bool,
    elaborated: bool,
    matched: bool,
    reference_sha256: String,
    emitted_sha256: String,
    reason: String,
    archive_id: String,
    canonical_key: String,
}

fn bool_py(b: bool) -> &'static str {
    if b { "True" } else { "False" }
}

fn write_summary_outputs(
    root: &Path,
    out_dir: &Path,
    summary_path: &Path,
    coverage_rows: &[CoverageRow],
    archive_order: &[String],
    archive_results: &BTreeMap<String, JsonValue>,
    archive_counts: &BTreeMap<String, (usize, usize)>,
    failures: &BTreeMap<(String, String), usize>,
    engine: &str,
    frontend_tree: &str,
    project: Option<&str>,
    shard_meta: Option<JsonValue>,
    enforce_thresholds: bool,
) -> Result<(JsonValue, bool), String> {
    fs::create_dir_all(out_dir)
        .map_err(|e| format!("failed to create {}: {e}", out_dir.display()))?;

    let mut tsv = String::new();
    tsv.push_str(&write_tsv_row(COVERAGE_COLUMNS));
    for r in coverage_rows {
        tsv.push_str(&write_tsv_row(&[
            &r.archive,
            &r.member,
            &r.source,
            bool_py(r.generated),
            bool_py(r.elaborated),
            bool_py(r.matched),
            &r.reference_sha256,
            &r.emitted_sha256,
            &r.reason,
            &r.archive_id,
            &r.canonical_key,
        ]));
    }
    fs::write(out_dir.join("coverage.tsv"), tsv)
        .map_err(|e| format!("failed to write coverage.tsv: {e}"))?;

    let total_generated = coverage_rows.iter().filter(|r| r.generated).count();
    let total_elaborated = coverage_rows.iter().filter(|r| r.elaborated).count();
    let total_matched = coverage_rows.iter().filter(|r| r.matched).count();

    let cfg = load_lakefile(root)?;
    let presets = cfg.get_table("translation");
    let proj_spec = project.and_then(|p| presets.and_then(|t| t.get(p)));
    let expected_members: BTreeSet<String> = proj_spec
        .and_then(|s| s.get_table("expected-members"))
        .and_then(|em| em.get(engine))
        .and_then(TomlValue::as_array)
        .map(|arr| {
            arr.iter()
                .filter_map(|v| v.as_str().map(String::from))
                .collect()
        })
        .unwrap_or_default();

    let matched_members: BTreeSet<String> = coverage_rows
        .iter()
        .filter(|r| r.matched)
        .map(|r| {
            let aname = Path::new(&r.archive)
                .file_name()
                .and_then(|s| s.to_str())
                .unwrap_or(&r.archive);
            format!("{aname}/{}", r.member)
        })
        .collect();

    let minimum: usize = if engine == "frontend" {
        proj_spec
            .and_then(|s| s.get_i64("minimum-object-percent"))
            .unwrap_or(0)
            .max(0) as usize
    } else {
        0
    };

    let (missing_expected, below_minimum) = if enforce_thresholds {
        let missing: Vec<String> = expected_members
            .difference(&matched_members)
            .cloned()
            .collect();
        let below = total_matched * 100 < minimum * coverage_rows.len();
        (missing, below)
    } else {
        (Vec::new(), false)
    };

    let mut ordered_failures: Vec<(&(String, String), &usize)> = failures.iter().collect();
    ordered_failures.sort_by(|a, b| {
        b.1.cmp(a.1)
            .then_with(|| a.0 .0.cmp(&b.0 .0))
            .then_with(|| a.0 .1.cmp(&b.0 .1))
    });

    let failures_json: Vec<JsonValue> = ordered_failures
        .iter()
        .map(|((stage, reason), &count)| {
            JsonValue::obj([
                ("stage", JsonValue::str(stage)),
                ("reason", JsonValue::str(reason)),
                ("count", JsonValue::usize(count)),
            ])
        })
        .collect();

    let mut summary_map: BTreeMap<String, JsonValue> = BTreeMap::new();
    summary_map.insert("minimum_object_percent".into(), JsonValue::usize(minimum));
    summary_map.insert(
        "missing_expected".into(),
        JsonValue::arr(missing_expected.iter().map(JsonValue::str)),
    );
    summary_map.insert("engine".into(), JsonValue::str(engine));
    summary_map.insert("frontend_tree".into(), JsonValue::str(frontend_tree));
    summary_map.insert("total".into(), JsonValue::usize(coverage_rows.len()));
    summary_map.insert("generated".into(), JsonValue::usize(total_generated));
    summary_map.insert("elaborated".into(), JsonValue::usize(total_elaborated));
    summary_map.insert("matched".into(), JsonValue::usize(total_matched));
    summary_map.insert(
        "archives".into(),
        JsonValue::Object(archive_results.clone()),
    );
    summary_map.insert("failures".into(), JsonValue::Array(failures_json));
    if let Some(sm) = shard_meta {
        summary_map.insert("shard".into(), sm);
    }
    let summary = JsonValue::Object(summary_map);
    save_json(summary_path, &summary)?;

    let matched_archives = archive_results
        .values()
        .filter(|r| r.get_bool("matched").unwrap_or(false))
        .count();
    let text = format!(
        "**{engine}**: {total_generated}/{} generated, {total_elaborated} elaborated, {total_matched} byte-identical objects, {matched_archives}/{} byte-identical archives.",
        coverage_rows.len(),
        archive_results.len()
    );
    let mut lines = vec![
        text.clone(),
        String::new(),
        "| Archive | Matched objects | Complete archive |".to_string(),
        "| --- | ---: | --- |".to_string(),
    ];
    for lib in archive_order {
        let (matched_n, total_n) = archive_counts[lib];
        let ok = archive_results[lib].get_bool("matched").unwrap_or(false);
        let label = if ok { "yes" } else { "no" };
        let aname = Path::new(lib)
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or(lib);
        lines.push(format!(
            "| {} | {matched_n}/{total_n} | {label} |",
            html_escape(aname)
        ));
    }
    if !ordered_failures.is_empty() {
        lines.push(String::new());
        lines.push("| Stage | Most frequent diagnostics | Members |".to_string());
        lines.push("| --- | --- | ---: |".to_string());
        for ((stage_name, reason), &n) in ordered_failures.iter().take(10) {
            let safe = html_escape(reason).replace('|', "&#124;");
            lines.push(format!("| {stage_name} | {safe} | {n} |"));
        }
    }
    if !missing_expected.is_empty() {
        lines.push(format!(
            "\nPreviously matched members requiring review: {}",
            missing_expected.join(", ")
        ));
    }
    if below_minimum {
        lines.push(format!(
            "\nObject coverage is below the registered {minimum}% threshold."
        ));
    }
    let mut md = lines.join("\n");
    md.push('\n');
    fs::write(out_dir.join("summary.md"), md)
        .map_err(|e| format!("failed to write summary.md: {e}"))?;
    println!("{text}");

    if enforce_thresholds {
        if !missing_expected.is_empty() {
            return Err(format!(
                "Previously matched members lost: {}",
                missing_expected.join(", ")
            ));
        }
        if below_minimum {
            return Err(format!(
                "Object coverage below {minimum}%: {total_matched}/{}",
                coverage_rows.len()
            ));
        }
    }
    let all_archives_matched = archive_results
        .values()
        .all(|r| r.get_bool("matched").unwrap_or(false));
    Ok((summary, all_archives_matched))
}

fn rebuild_and_check_archive(
    archive: &Path,
    expected_sha: &str,
    obj_paths: &[PathBuf],
    staging_dir: &Path,
    ar: &str,
    ranlib: &str,
) -> Result<(String, bool), String> {
    let orig_bytes = fs::read(archive)
        .map_err(|e| format!("failed to read {}: {e}", archive.display()))?;
    if sha256_bytes(&orig_bytes) != expected_sha {
        return Err(format!(
            "reference archive changed during run: {}",
            archive.display()
        ));
    }
    fs::create_dir_all(staging_dir)
        .map_err(|e| format!("failed to create {}: {e}", staging_dir.display()))?;
    let aname = archive
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("archive.a");
    let dest = staging_dir.join(aname);
    let _ = fs::remove_file(&dest);

    let mut ar_cmd = Command::new(ar);
    ar_cmd.arg("qc").arg(&dest);
    for p in obj_paths {
        ar_cmd.arg(p);
    }
    let st = ar_cmd
        .status()
        .map_err(|e| format!("failed to run `{ar}`: {e}"))?;
    if !st.success() {
        return Err(format!("`{ar} qc` exited with {:?}", st.code()));
    }
    let st2 = Command::new(ranlib)
        .arg(&dest)
        .status()
        .map_err(|e| format!("failed to run `{ranlib}`: {e}"))?;
    if !st2.success() {
        return Err(format!("`{ranlib}` exited with {:?}", st2.code()));
    }
    let rebuilt = fs::read(&dest)
        .map_err(|e| format!("failed to read rebuilt {}: {e}", dest.display()))?;
    let digest = sha256_bytes(&rebuilt);
    let matched = rebuilt == orig_bytes;
    Ok((digest, matched))
}

fn run_report(root: &Path, args: &BatchArgs, batch: &JsonValue) -> Result<bool, String> {
    let base = args.out.join(&args.engine);
    let shard_info = batch.get("shard");
    let is_partial_shard = shard_info
        .and_then(|s| s.get_usize("shard_count"))
        .map(|n| n > 1)
        .unwrap_or(false);

    let units = batch.get_array("units").ok_or("batch missing `units`")?;
    let mut results = Vec::with_capacity(units.len());
    let mut archive_order: Vec<String> = Vec::new();
    let mut by_archive: BTreeMap<String, Vec<(&JsonValue, bool, PathBuf)>> = BTreeMap::new();
    let mut failures: BTreeMap<(String, String), usize> = BTreeMap::new();

    for unit in units {
        let key = unit.get_str("key").ok_or("unit missing `key`")?;
        let work = base.join(key);
        let gen = read_json(&args.out.join("units").join(key).join("generate.json"))?;
        let elab = read_json(&work.join("emit.json"))?;
        let cmp = read_json(&work.join("compare.json"))?;
        let gen_ok = gen.get_bool("generated").unwrap_or(false);
        let elab_ok = elab.get_bool("elaborated").unwrap_or(false);
        let match_ok = cmp.get_bool("matched").unwrap_or(false);
        let reason = cmp.get_str("reason").unwrap_or("").to_string();
        let status = if unit.get("issue").is_some() {
            "inventory"
        } else if !gen_ok {
            "generate"
        } else if !elab_ok {
            "elaborate"
        } else {
            "compare"
        };
        if !reason.is_empty() {
            *failures
                .entry((status.to_string(), failure_group(&reason)))
                .or_insert(0) += 1;
        }
        let arch = unit.get_str("archive").unwrap_or("").to_string();
        let member = unit.get_str("member").unwrap_or("").to_string();
        results.push(CoverageRow {
            archive: arch.clone(),
            member,
            source: unit.get_str("unit").unwrap_or("").to_string(),
            generated: gen_ok,
            elaborated: elab_ok,
            matched: match_ok,
            reference_sha256: unit.get_str("reference_sha256").unwrap_or("").to_string(),
            emitted_sha256: cmp.get_str("emitted_sha256").unwrap_or("").to_string(),
            reason,
            archive_id: unit.get_str("archive_id").unwrap_or("").to_string(),
            canonical_key: unit_canonical_key(unit),
        });
        if !by_archive.contains_key(&arch) {
            archive_order.push(arch.clone());
        }
        by_archive
            .entry(arch)
            .or_default()
            .push((unit, match_ok, work));
    }

    let archive_sha = batch
        .get_object("archive_sha256")
        .ok_or("batch missing `archive_sha256`")?;
    let full_member_counts = shard_info.and_then(|s| s.get_object("archive_member_counts"));

    let mut archive_results: BTreeMap<String, JsonValue> = BTreeMap::new();
    let mut archive_counts: BTreeMap<String, (usize, usize)> = BTreeMap::new();
    for (i, archive) in archive_order.iter().enumerate() {
        let rows = &by_archive[archive];
        let expected = archive_sha
            .get(archive)
            .and_then(JsonValue::as_str)
            .ok_or_else(|| format!("missing archive_sha256 for {archive}"))?;
        let orig_bytes =
            fs::read(archive).map_err(|e| format!("failed to read {archive}: {e}"))?;
        if sha256_bytes(&orig_bytes) != expected {
            return Err(format!("reference archive changed during run: {archive}"));
        }

        let mut res_map: BTreeMap<String, JsonValue> = BTreeMap::new();
        res_map.insert("members".into(), JsonValue::usize(rows.len()));
        res_map.insert("reference_sha256".into(), JsonValue::str(expected));
        res_map.insert("matched".into(), JsonValue::Bool(false));

        let can_check_archive = !is_partial_shard
            || full_member_counts
                .and_then(|m| m.get(archive))
                .and_then(JsonValue::as_usize)
                == Some(rows.len());

        if can_check_archive && rows.iter().all(|(_, ok, _)| *ok) {
            let obj_paths: Vec<PathBuf> = rows
                .iter()
                .map(|(u, _, w)| {
                    member_obj_path(
                        w,
                        u.get_str("member").unwrap_or(""),
                        u.get_str("key").unwrap_or(""),
                    )
                })
                .collect();
            let (em_sha, matched) = rebuild_and_check_archive(
                Path::new(archive),
                expected,
                &obj_paths,
                &base.join(format!("archive-{i}")),
                &args.ar,
                &args.ranlib,
            )?;
            res_map.insert("emitted_sha256".into(), JsonValue::str(em_sha));
            res_map.insert("matched".into(), JsonValue::Bool(matched));
        }

        archive_results.insert(archive.clone(), JsonValue::Object(res_map));
        let ok_cnt = rows.iter().filter(|(_, ok, _)| *ok).count();
        archive_counts.insert(archive.clone(), (ok_cnt, rows.len()));
    }

    let project = batch.get("build").and_then(|b| b.get_str("project"));
    let shard_meta = if is_partial_shard {
        let mut sm = shard_info
            .and_then(JsonValue::as_object)
            .cloned()
            .unwrap_or_default();
        sm.insert(
            "project".into(),
            project.map(JsonValue::str).unwrap_or(JsonValue::Null),
        );
        sm.insert(
            "unit_keys".into(),
            JsonValue::arr(
                units
                    .iter()
                    .map(|u| JsonValue::str(u.get_str("key").unwrap_or(""))),
            ),
        );
        Some(JsonValue::Object(sm))
    } else {
        None
    };

    let frontend_tree = batch.get_str("frontend_tree").unwrap_or("");
    let (_, complete) = write_summary_outputs(
        root,
        &base,
        &base.join("summary.json"),
        &results,
        &archive_order,
        &archive_results,
        &archive_counts,
        &failures,
        &args.engine,
        frontend_tree,
        project,
        shard_meta,
        !is_partial_shard,
    )?;

    if let Some(export_dir) = &args.export {
        if export_dir.exists() {
            return Err(format!(
                "export directory already exists: {}",
                export_dir.display()
            ));
        }
        fs::create_dir_all(export_dir)
            .map_err(|e| format!("failed to create {}: {e}", export_dir.display()))?;
        let mut variants: BTreeMap<(String, String), usize> = BTreeMap::new();
        for u in units {
            let k = (
                u.get_str("archive").unwrap_or("").to_string(),
                u.get_str("unit").unwrap_or("").to_string(),
            );
            *variants.entry(k).or_insert(0) += 1;
        }
        for u in units {
            let key = u.get_str("key").unwrap_or("");
            let work = base.join(key);
            if read_json(&work.join("compare.json"))?
                .get_bool("matched")
                .unwrap_or(false)
            {
                let fname = Path::new(u.get_str("file").unwrap_or(""))
                    .file_name()
                    .and_then(|s| s.to_str())
                    .unwrap_or("");
                let name = format!("{fname}.lean");
                let arch = u.get_str("archive").unwrap_or("");
                let aname = Path::new(arch)
                    .file_name()
                    .and_then(|s| s.to_str())
                    .unwrap_or(arch);
                let group = format!("{}-{aname}", key.split('-').next().unwrap_or("00"));
                let mut group_rel = PathBuf::from(unit_dir_name(&group)?);
                let unit_rel = u.get_str("unit").unwrap_or("");
                if *variants
                    .get(&(arch.to_string(), unit_rel.to_string()))
                    .unwrap_or(&0)
                    > 1
                {
                    let occ = u.get_usize("occurrence_index").unwrap_or(0);
                    let mbase = Path::new(u.get_str("member").unwrap_or(""))
                        .file_name()
                        .and_then(|s| s.to_str())
                        .unwrap_or("member.o");
                    let vname = if occ > 0 {
                        format!("{mbase}#{occ}")
                    } else {
                        mbase.to_string()
                    };
                    group_rel = group_rel.join("variants").join(unit_dir_name(&vname)?);
                }
                let rel = relative_artifact(unit_rel)?;
                let target = group_rel.join("Code").join(format!("{}.lean", rel.display()));
                let target = artifact_file(export_dir, &target, true)?;
                copy_artifact(&work.join(name), &target)?;
            }
        }
    }

    if is_partial_shard {
        Ok(results.iter().all(|r| r.matched))
    } else {
        Ok(complete)
    }
}

// ---------------------------------------------------------------------------
// Shard merging
// ---------------------------------------------------------------------------

fn expand_glob_path(pattern: &str) -> Vec<PathBuf> {
    if let Some(rest) = pattern.strip_prefix('/') {
        expand_glob(Path::new("/"), rest)
    } else {
        expand_glob(Path::new("."), pattern)
    }
}

fn resolve_shard_inputs(shard_dirs: &[PathBuf], shards_glob: Option<&str>) -> Vec<PathBuf> {
    let mut paths: Vec<PathBuf> = shard_dirs.to_vec();
    if let Some(pat) = shards_glob {
        paths.extend(expand_glob_path(pat));
    }
    let mut dedup = Vec::new();
    let mut seen = BTreeSet::new();
    for p in paths {
        let res = resolve_path(&p);
        if seen.insert(res.clone()) {
            dedup.push(res);
        }
    }
    dedup
}

fn locate_shard_engine_files(path: &Path, engine: &str) -> Option<(PathBuf, PathBuf, PathBuf)> {
    if path.is_file() {
        let dir = path.parent()?.to_path_buf();
        return Some((path.to_path_buf(), dir.join("coverage.tsv"), dir));
    }
    let direct = path.join("summary.json");
    if direct.is_file() {
        return Some((direct, path.join("coverage.tsv"), path.to_path_buf()));
    }
    let eng_dir = path.join(engine);
    let nested = eng_dir.join("summary.json");
    if nested.is_file() {
        return Some((nested, eng_dir.join("coverage.tsv"), eng_dir));
    }
    None
}

pub fn merge_shards(
    root: &Path,
    shard_paths: &[PathBuf],
    engine: &str,
    out: &Path,
    project: Option<&str>,
    expected_shards: Option<usize>,
    require_complete: bool,
    ar: &str,
    ranlib: &str,
) -> Result<(JsonValue, bool), String> {
    if shard_paths.is_empty() {
        return Err("no shard metric paths provided to merge-shards".to_string());
    }
    let out_res = resolve_path(out);
    let (out_dir, summary_path) = if out_res.extension().and_then(|s| s.to_str()) == Some("json") {
        (
            out_res.parent().unwrap_or(Path::new(".")).to_path_buf(),
            out_res,
        )
    } else {
        let d = out_res.join(engine);
        let sp = d.join("summary.json");
        (d, sp)
    };

    let mut shards_loaded = Vec::with_capacity(shard_paths.len());
    for p in shard_paths {
        let Some((s_path, c_path, eng_dir)) = locate_shard_engine_files(p, engine) else {
            return Err(format!(
                "missing {engine} shard summary/coverage in {}",
                p.display()
            ));
        };
        if !c_path.is_file() {
            return Err(format!(
                "missing {engine} shard summary/coverage in {}",
                p.display()
            ));
        }
        let s_data = read_json(&s_path)?;
        let c_rows = read_tsv_dicts(&c_path)?;
        shards_loaded.push((p.clone(), eng_dir, s_data, c_rows));
    }

    let frontend_trees: BTreeSet<String> = shards_loaded
        .iter()
        .map(|(_, _, s, _)| s.get_str("frontend_tree").unwrap_or("").to_string())
        .collect();
    if frontend_trees.len() != 1 {
        return Err(format!(
            "shards disagree on frontend_tree: {:?}",
            frontend_trees
        ));
    }
    let frontend_tree = frontend_trees.into_iter().next().unwrap();

    let engines: BTreeSet<String> = shards_loaded
        .iter()
        .map(|(_, _, s, _)| s.get_str("engine").unwrap_or("").to_string())
        .collect();
    if engines.len() != 1 || !engines.contains(engine) {
        return Err(format!("expected engine `{engine}`, found {:?}", engines));
    }

    let mut shard_counts: BTreeSet<usize> = BTreeSet::new();
    let mut total_units_expected: BTreeSet<usize> = BTreeSet::new();
    let mut detected_projects: BTreeSet<String> = BTreeSet::new();
    let mut seen_indices: BTreeSet<usize> = BTreeSet::new();
    let mut merged_entries: Vec<(String, PathBuf, BTreeMap<String, String>)> = Vec::new();
    let mut archive_ref_sha: BTreeMap<String, String> = BTreeMap::new();
    let mut preverified_archives: BTreeMap<String, JsonValue> = BTreeMap::new();

    for (src_path, eng_dir, s_data, c_rows) in shards_loaded {
        let total = s_data.get_usize("total").unwrap_or(usize::MAX);
        if c_rows.len() != total {
            return Err(format!(
                "inconsistent row count in {}: {} != {total}",
                src_path.display(),
                c_rows.len()
            ));
        }
        let s_meta = s_data
            .get("shard")
            .ok_or_else(|| format!("missing shard metadata in {}", src_path.display()))?;
        let s_count = s_meta
            .get_usize("shard_count")
            .ok_or("shard metadata missing `shard_count`")?;
        let s_index = s_meta
            .get_usize("shard_index")
            .ok_or("shard metadata missing `shard_index`")?;
        shard_counts.insert(s_count);
        if let Some(tu) = s_meta.get_usize("total_units") {
            total_units_expected.insert(tu);
        }
        if let Some(p) = s_meta.get_str("project") {
            if !p.is_empty() {
                detected_projects.insert(p.to_string());
            }
        }
        if !seen_indices.insert(s_index) {
            return Err(format!("duplicate shard index {s_index}"));
        }

        if let Some(archives) = s_data.get_object("archives") {
            for (arch, a_info) in archives {
                let ref_sha = a_info.get_str("reference_sha256").unwrap_or("").to_string();
                if let Some(prev) = archive_ref_sha.get(arch) {
                    if prev != &ref_sha {
                        return Err(format!(
                            "shards disagree on reference_sha256 for archive {arch}"
                        ));
                    }
                }
                archive_ref_sha.insert(arch.clone(), ref_sha);
                if a_info.get_bool("matched").unwrap_or(false)
                    && a_info.get_str("emitted_sha256").is_some()
                {
                    preverified_archives.insert(arch.clone(), a_info.clone());
                }
            }
        }

        let unit_keys: Option<Vec<String>> = s_meta.get_array("unit_keys").map(|arr| {
            arr.iter()
                .filter_map(|v| v.as_str().map(String::from))
                .collect()
        });
        if let Some(ref uk) = unit_keys {
            if uk.len() != c_rows.len() {
                return Err(format!("unit_keys length mismatch in shard {s_index}"));
            }
        }
        for (idx, row) in c_rows.into_iter().enumerate() {
            let ukey = match &unit_keys {
                Some(uk) => uk[idx].clone(),
                None => format!("{s_index:04}-{idx:06}"),
            };
            unit_dir_name(&ukey)?;
            merged_entries.push((ukey, eng_dir.clone(), row));
        }
    }

    if shard_counts.len() != 1 {
        return Err(format!("shards disagree on shard_count: {:?}", shard_counts));
    }
    let shard_count = *shard_counts.iter().next().unwrap();
    if let Some(exp) = expected_shards {
        if shard_count != exp {
            return Err(format!(
                "expected {exp} shards, found shard_count={shard_count}"
            ));
        }
    }
    let missing_shards: Vec<usize> = (0..shard_count)
        .filter(|i| !seen_indices.contains(i))
        .collect();
    if !missing_shards.is_empty() {
        return Err(format!(
            "missing shard(s) {:?} of {shard_count}",
            missing_shards
        ));
    }

    if detected_projects.len() > 1 {
        return Err(format!(
            "shards disagree on project: {:?}",
            detected_projects
        ));
    }
    let resolved_project: Option<String> = project
        .map(String::from)
        .or_else(|| detected_projects.into_iter().next());

    if total_units_expected.len() == 1 {
        let exp_total = *total_units_expected.iter().next().unwrap();
        if merged_entries.len() != exp_total {
            return Err(format!(
                "merged unit count {} != expected total_units {exp_total}",
                merged_entries.len()
            ));
        }
    }

    // Restore exact original inventory order via unit_key.
    merged_entries.sort_by(|a, b| a.0.cmp(&b.0));

    // Verify canonical key disjointness across shards.
    let mut ck_counts: BTreeMap<String, usize> = BTreeMap::new();
    for (_, _, row) in &merged_entries {
        let ck = row.get("canonical_key").map(|s| s.trim()).unwrap_or("");
        if !ck.is_empty() {
            *ck_counts.entry(ck.to_string()).or_insert(0) += 1;
        }
    }
    let dups: Vec<String> = ck_counts
        .into_iter()
        .filter_map(|(k, c)| (c > 1).then_some(k))
        .take(5)
        .collect();
    if !dups.is_empty() {
        return Err(format!("overlapping canonical keys across shards: {:?}", dups));
    }

    let mut coverage_rows = Vec::with_capacity(merged_entries.len());
    let mut archive_order: Vec<String> = Vec::new();
    let mut by_archive: BTreeMap<String, Vec<(String, PathBuf, BTreeMap<String, String>, bool)>> =
        BTreeMap::new();
    let mut failures: BTreeMap<(String, String), usize> = BTreeMap::new();

    for (ukey, eng_dir, row) in merged_entries {
        let arch = row.get("archive").cloned().unwrap_or_default();
        let member = row.get("member").cloned().unwrap_or_default();
        let source = row.get("source").cloned().unwrap_or_default();
        let reason = row.get("reason").cloned().unwrap_or_default();
        let gen_ok = row.get("generated").map(String::as_str) == Some("True");
        let elab_ok = row.get("elaborated").map(String::as_str) == Some("True");
        let match_ok = row.get("matched").map(String::as_str) == Some("True");
        let status = if source.is_empty() || !source.ends_with(".c") {
            "inventory"
        } else if !gen_ok {
            "generate"
        } else if !elab_ok {
            "elaborate"
        } else {
            "compare"
        };
        if !reason.is_empty() {
            *failures
                .entry((status.to_string(), failure_group(&reason)))
                .or_insert(0) += 1;
        }
        let aid = row.get("archive_id").cloned().unwrap_or_default();
        let ckey_raw = row.get("canonical_key").map(|s| s.trim()).unwrap_or("");
        let ckey = if !ckey_raw.is_empty() {
            ckey_raw.to_string()
        } else {
            let prefix = if !aid.is_empty() {
                aid.as_str()
            } else {
                Path::new(&arch)
                    .file_name()
                    .and_then(|s| s.to_str())
                    .unwrap_or(&arch)
            };
            format!("{prefix}::{member}")
        };
        coverage_rows.push(CoverageRow {
            archive: arch.clone(),
            member,
            source,
            generated: gen_ok,
            elaborated: elab_ok,
            matched: match_ok,
            reference_sha256: row.get("reference_sha256").cloned().unwrap_or_default(),
            emitted_sha256: row.get("emitted_sha256").cloned().unwrap_or_default(),
            reason,
            archive_id: aid,
            canonical_key: ckey,
        });
        if !by_archive.contains_key(&arch) {
            archive_order.push(arch.clone());
        }
        by_archive
            .entry(arch)
            .or_default()
            .push((ukey, eng_dir, row, match_ok));
    }

    let mut archive_results: BTreeMap<String, JsonValue> = BTreeMap::new();
    let mut archive_counts: BTreeMap<String, (usize, usize)> = BTreeMap::new();
    fs::create_dir_all(&out_dir)
        .map_err(|e| format!("failed to create {}: {e}", out_dir.display()))?;

    for (i, archive) in archive_order.iter().enumerate() {
        let entries = &by_archive[archive];
        let expected = archive_ref_sha.get(archive).map(String::as_str).unwrap_or("");
        let mut res_map: BTreeMap<String, JsonValue> = BTreeMap::new();
        res_map.insert("members".into(), JsonValue::usize(entries.len()));
        res_map.insert("reference_sha256".into(), JsonValue::str(expected));
        res_map.insert("matched".into(), JsonValue::Bool(false));

        let all_ok = entries.iter().all(|(_, _, _, ok)| *ok);
        if all_ok {
            if let Some(pv) = preverified_archives.get(archive) {
                if pv.get_usize("members") == Some(entries.len()) {
                    if let Some(es) = pv.get_str("emitted_sha256") {
                        res_map.insert("emitted_sha256".into(), JsonValue::str(es));
                    }
                    res_map.insert(
                        "matched".into(),
                        JsonValue::Bool(pv.get_bool("matched").unwrap_or(false)),
                    );
                }
            }
            if res_map.get("emitted_sha256").is_none() {
                let obj_paths: Vec<PathBuf> = entries
                    .iter()
                    .map(|(ukey, eng_dir, row, _)| {
                        member_obj_path(
                            &eng_dir.join(ukey),
                            row.get("member").map(String::as_str).unwrap_or(""),
                            ukey,
                        )
                    })
                    .collect();
                let arch_path = Path::new(archive);
                if arch_path.is_file() && obj_paths.iter().all(|p| p.is_file()) {
                    let (em_sha, matched) = rebuild_and_check_archive(
                        arch_path,
                        expected,
                        &obj_paths,
                        &out_dir.join(format!("archive-{i}")),
                        ar,
                        ranlib,
                    )?;
                    res_map.insert("emitted_sha256".into(), JsonValue::str(em_sha));
                    res_map.insert("matched".into(), JsonValue::Bool(matched));
                }
            }
        }
        archive_results.insert(archive.clone(), JsonValue::Object(res_map));
        let ok_cnt = entries.iter().filter(|(_, _, _, ok)| *ok).count();
        archive_counts.insert(archive.clone(), (ok_cnt, entries.len()));
    }

    let (summary, complete) = write_summary_outputs(
        root,
        &out_dir,
        &summary_path,
        &coverage_rows,
        &archive_order,
        &archive_results,
        &archive_counts,
        &failures,
        engine,
        &frontend_tree,
        resolved_project.as_deref(),
        None,
        true,
    )?;
    if require_complete && !complete {
        return Err("incomplete archives".to_string());
    }
    Ok((summary, complete))
}

// ---------------------------------------------------------------------------
// Phase orchestration & CLI parser
// ---------------------------------------------------------------------------

fn creates_inventory(args: &BatchArgs) -> bool {
    let phase = args.phase.as_deref().unwrap_or("");
    matches!(phase, "run" | "inventory")
        || (phase == "generate"
            && (args.build.is_some()
                || args.source.is_some()
                || args.database.is_some()
                || !args.archives.is_empty()))
}

fn make_cache_ctx(
    root: &Path,
    args: &BatchArgs,
    batch: &JsonValue,
    pins: &BTreeMap<String, TomlValue>,
) -> Result<Option<CacheContext>, String> {
    let Some(ref cd) = args.cache_dir else {
        return Ok(None);
    };
    let dsl_hash = match &args.dsl_hash {
        Some(h) if !h.is_empty() => h.clone(),
        _ => compute_dsl_hash(root)?,
    };
    let dialect = effective_dialect(args, batch, pins);
    let rev = batch.get_str("frontend_tree").unwrap_or("").to_string();
    Ok(Some(CacheContext::new(
        cd,
        rev,
        dsl_hash,
        dialect,
        args.cache_hash_mode.clone(),
    )))
}

fn run_phases(
    root: &Path,
    args: &BatchArgs,
    tree: &str,
    pins: &BTreeMap<String, TomlValue>,
    hooks: &PipelineHooks,
) -> Result<ExitCode, String> {
    let phase = args.phase.as_deref().unwrap_or("");
    let batch = if creates_inventory(args) {
        let mut b = build_inventory(args)?;
        if let Some(obj) = b.as_object_mut() {
            obj.insert("frontend_tree".into(), JsonValue::str(tree));
        }
        save_json(&args.out.join("inventory.json"), &b)?;
        if phase == "inventory" {
            let shard_note = if let Some(s) = b.get("shard") {
                format!(
                    " (shard {}/{}, total={}, skew={:.3}x)",
                    s.get_usize("shard_index").unwrap_or(0),
                    s.get_usize("shard_count").unwrap_or(1),
                    s.get_usize("total_units").unwrap_or(0),
                    s.get("load_skew_ratio")
                        .and_then(JsonValue::as_f64)
                        .unwrap_or(1.0),
                )
            } else {
                String::new()
            };
            let n_units = b.get_array("units").map(|a| a.len()).unwrap_or(0);
            let n_arch = b.get_object("archive_sha256").map(|m| m.len()).unwrap_or(0);
            println!("{n_units} members across {n_arch} reference archives{shard_note}");
            return Ok(ExitCode::SUCCESS);
        }
        b
    } else {
        let b = read_json(&args.out.join("inventory.json"))?;
        if b.get_str("frontend_tree") != Some(tree) {
            return Err("the frontend changed; start a fresh batch".to_string());
        }
        slice_batch_for_shard(&b, args.shard_index, args.shard_count)?
    };

    let mut keys = BTreeSet::new();
    for row in batch.get_array("units").ok_or("batch missing `units`")? {
        let key = unit_dir_name(row.get_str("key").ok_or("row missing `key`")?)?;
        if !keys.insert(key) {
            return Err(format!("duplicate unit directory: {}", key.display()));
        }
    }
    if matches!(phase, "run" | "generate") {
        if args.out.join("units").exists() {
            return Err(
                "this inventory already has a generation attempt; start a fresh batch".to_string(),
            );
        }
        let cache = make_cache_ctx(root, args, &batch, pins)?;
        run_stage(root, args, &batch, StageKind::Generate, cache.as_ref(), hooks)?;
    }
    if matches!(phase, "run" | "emit") {
        let cache = make_cache_ctx(root, args, &batch, pins)?;
        run_stage(root, args, &batch, StageKind::Emit, cache.as_ref(), hooks)?;
    }
    if matches!(phase, "run" | "compare") {
        run_stage(root, args, &batch, StageKind::Compare, None, hooks)?;
        let complete = run_report(root, args, &batch)?;
        if args.require_complete && !complete {
            return Ok(ExitCode::from(1));
        }
    }
    Ok(ExitCode::SUCCESS)
}

fn print_usage() {
    eprintln!(
        "\
Usage: oss-proof translate-batch [PHASE] --out <DIR> [OPTIONS]

Translate the actual members of static archives from a Clang compilation database.

Phases:
  inventory       Build canonical disambiguated archive inventory
  run             Execute inventory, generate, emit, and compare
  generate        Run `oss-proof c2lean` on inventoried units
  emit            Elaborate Lean models and emit C via `lake env lean`
  compare         Compile emitted C and compare against archive objects
  merge-shards    Merge per-shard summaries & coverage tables

Key options:
  --build <FILE>              build.json from `oss-proof translate build`
  --source <DIR>              Upstream source directory
  --database <FILE>           compile_commands.json path
  --archive <FILE>            Reference static archive (repeatable)
  --out <DIR|FILE>            Output directory (or JSON path for merge-shards)
  --frontend <PATH>           Staged oss-proof binary or directory
  --engine <frontend|proof>   Emission engine (default: frontend)
  --jobs <N>                  Parallel workers (default: 2)
  --timeout <SEC>             Seconds per tool invocation (default: 600)
  --shard-index <K>           0-based shard index (default: 0)
  --shard-count <N>           Total shard count (default: 1)
  --cache-dir <DIR>           Optional content-addressed TU cache
  --cache-hash-mode <MODE>    preprocess | source (default: preprocess)
  --dialect <TAG>             Override cache dialect tag
  --dsl-hash <SHA>            Override C99 DSL SHA-256
  --export <DIR>              Copy byte-matched Lean modules to a new directory
  --require-complete          Fail on incomplete archives
  --shard-dir <PATH>          Shard directory/summary for merge-shards (repeatable)
  --shards-glob, --merge-metrics <GLOB>
                              Glob matching shard directories or summary.json files
  --expected-shards <N>       Require exactly N shards in merge-shards
  --project <NAME>            Override logical project name in merge-shards
  --all-engines               Merge both frontend and proof engines"
    );
}

fn take_val(args: &[String], i: &mut usize, flag: &str) -> Result<String, String> {
    *i += 1;
    args.get(*i)
        .cloned()
        .ok_or_else(|| format!("{flag} requires a value"))
}

pub fn parse_batch_args(args: &[String]) -> Result<Option<BatchArgs>, String> {
    let mut parsed = BatchArgs::default();
    let mut out_set = false;
    let mut i = 0;

    while i < args.len() {
        let tok = args[i].as_str();
        if matches!(tok, "-h" | "--help") {
            print_usage();
            return Ok(None);
        }
        // Support --opt=val syntax cleanly
        let (flag, inline_val) = if tok.starts_with("--") {
            if let Some(eq) = tok.find('=') {
                (&tok[..eq], Some(&tok[eq + 1..]))
            } else {
                (tok, None)
            }
        } else {
            (tok, None)
        };
        let mut get_v = |f: &str| -> Result<String, String> {
            match inline_val {
                Some(v) => Ok(v.to_string()),
                None => take_val(args, &mut i, f),
            }
        };

        match flag {
            "--build" => parsed.build = Some(PathBuf::from(get_v("--build")?)),
            "--source" => parsed.source = Some(PathBuf::from(get_v("--source")?)),
            "--database" => parsed.database = Some(PathBuf::from(get_v("--database")?)),
            "--archive" => parsed.archives.push(PathBuf::from(get_v("--archive")?)),
            "--out" => {
                parsed.out = PathBuf::from(get_v("--out")?);
                out_set = true;
            }
            "--frontend" => parsed.frontend = Some(PathBuf::from(get_v("--frontend")?)),
            "--engine" => {
                let v = get_v("--engine")?;
                if !matches!(v.as_str(), "frontend" | "proof") {
                    return Err(format!("invalid --engine `{v}` (expected frontend|proof)"));
                }
                parsed.engine = v;
            }
            "--jobs" => {
                let v = get_v("--jobs")?;
                parsed.jobs = v.parse().map_err(|_| format!("invalid --jobs `{v}`"))?;
            }
            "--timeout" => {
                let v = get_v("--timeout")?;
                parsed.timeout = v.parse().map_err(|_| format!("invalid --timeout `{v}`"))?;
            }
            "--ar" => parsed.ar = get_v("--ar")?,
            "--ranlib" => parsed.ranlib = get_v("--ranlib")?,
            "--export" => parsed.export = Some(PathBuf::from(get_v("--export")?)),
            "--require-complete" => parsed.require_complete = true,
            "--shard-index" => {
                let v = get_v("--shard-index")?;
                parsed.shard_index = v
                    .parse()
                    .map_err(|_| format!("invalid --shard-index `{v}`"))?;
            }
            "--shard-count" => {
                let v = get_v("--shard-count")?;
                parsed.shard_count = v
                    .parse()
                    .map_err(|_| format!("invalid --shard-count `{v}`"))?;
            }
            "--cache-dir" => parsed.cache_dir = Some(PathBuf::from(get_v("--cache-dir")?)),
            "--cache-hash-mode" => {
                let v = get_v("--cache-hash-mode")?;
                if !matches!(v.as_str(), "preprocess" | "source") {
                    return Err(format!("invalid --cache-hash-mode `{v}`"));
                }
                parsed.cache_hash_mode = v;
            }
            "--dialect" => parsed.dialect = Some(get_v("--dialect")?),
            "--dsl-hash" => parsed.dsl_hash = Some(get_v("--dsl-hash")?),
            "--shard-dir" => parsed.shard_dirs.push(PathBuf::from(get_v("--shard-dir")?)),
            "--shards-glob" | "--merge-metrics" => parsed.shards_glob = Some(get_v(flag)?),
            "--expected-shards" => {
                let v = get_v("--expected-shards")?;
                parsed.expected_shards = Some(
                    v.parse()
                        .map_err(|_| format!("invalid --expected-shards `{v}`"))?,
                );
            }
            "--project" => parsed.project = Some(get_v("--project")?),
            "--all-engines" => parsed.all_engines = true,
            other if other.starts_with('-') => {
                return Err(format!("unknown option `{other}`"));
            }
            pos => {
                if parsed.phase.is_some() {
                    return Err(format!("unexpected positional argument `{pos}`"));
                }
                if !matches!(
                    pos,
                    "inventory" | "run" | "generate" | "emit" | "compare" | "merge-shards"
                ) {
                    return Err(format!("unknown phase `{pos}`"));
                }
                parsed.phase = Some(pos.to_string());
            }
        }
        i += 1;
    }

    if !out_set {
        return Err("--out is required".to_string());
    }
    if parsed.phase.is_none() {
        if parsed.shards_glob.is_some() || !parsed.shard_dirs.is_empty() {
            parsed.phase = Some("merge-shards".to_string());
        } else {
            return Err("the following arguments are required: phase".to_string());
        }
    }
    Ok(Some(parsed))
}

pub fn run_batch_with_hooks(
    args: &[String],
    root: &Path,
    hooks: &PipelineHooks,
) -> Result<ExitCode, String> {
    let Some(mut parsed) = parse_batch_args(args)? else {
        return Ok(ExitCode::SUCCESS);
    };

    if parsed.phase.as_deref() == Some("merge-shards") {
        let shard_paths =
            resolve_shard_inputs(&parsed.shard_dirs, parsed.shards_glob.as_deref());
        if shard_paths.is_empty() {
            return Err(
                "supply --shard-dir or --shards-glob/--merge-metrics matching at least one shard"
                    .to_string(),
            );
        }
        if parsed.all_engines {
            let mut merged_any = false;
            for eng in ["frontend", "proof"] {
                let present: Vec<PathBuf> = shard_paths
                    .iter()
                    .filter(|p| locate_shard_engine_files(p, eng).is_some())
                    .cloned()
                    .collect();
                if present.is_empty() {
                    continue;
                }
                if present.len() != shard_paths.len() {
                    return Err(format!(
                        "incomplete {eng} shard metrics: found {}/{} shards",
                        present.len(),
                        shard_paths.len()
                    ));
                }
                merge_shards(
                    root,
                    &present,
                    eng,
                    &parsed.out,
                    parsed.project.as_deref(),
                    parsed.expected_shards,
                    parsed.require_complete && eng == "frontend",
                    &parsed.ar,
                    &parsed.ranlib,
                )?;
                merged_any = true;
            }
            if !merged_any {
                return Err("no frontend or proof shard metrics found".to_string());
            }
            return Ok(ExitCode::SUCCESS);
        }
        merge_shards(
            root,
            &shard_paths,
            &parsed.engine,
            &parsed.out,
            parsed.project.as_deref(),
            parsed.expected_shards,
            parsed.require_complete,
            &parsed.ar,
            &parsed.ranlib,
        )?;
        return Ok(ExitCode::SUCCESS);
    }

    parsed.out = resolve_path(&parsed.out);
    if let Some(ref fe) = parsed.frontend {
        parsed.frontend = Some(resolve_path(fe));
    }
    if let Some(ref cd) = parsed.cache_dir {
        parsed.cache_dir = Some(resolve_path(cd));
    }
    if parsed.jobs < 1 || parsed.timeout < 1 {
        return Err("--jobs and --timeout must be positive".to_string());
    }
    validate_shard_args(parsed.shard_index, parsed.shard_count)?;

    let phase = parsed.phase.as_deref().unwrap_or("");
    let oss_bin = resolve_oss_proof_binary(root, parsed.frontend.as_deref());
    if matches!(phase, "run" | "generate") && !oss_bin.is_file() {
        return Err(
            "build the Rust frontend with `oss-proof translate build frontend <dir>`".to_string(),
        );
    }
    if matches!(phase, "run" | "emit") && parsed.cache_dir.is_none() && !(hooks.has_lake)() {
        return Err("lake is required for Lean elaboration".to_string());
    }

    let cfg = load_lakefile(root)?;
    let pins = cfg
        .get_table("pins")
        .ok_or("missing [pins] in lakefile.toml")?;
    let tree = (hooks.verify_frontend)(root, parsed.frontend.as_deref())?;

    if creates_inventory(&parsed) {
        if parsed.out.exists() {
            return Err(format!(
                "output directory already exists: {}",
                parsed.out.display()
            ));
        }
        fs::create_dir_all(&parsed.out)
            .map_err(|e| format!("failed to create {}: {e}", parsed.out.display()))?;
    } else if !parsed.out.join("inventory.json").is_file() {
        return Err(
            "record a reference inventory first or supply the configured build".to_string(),
        );
    }

    let lock_file = OpenOptions::new()
        .create(true)
        .append(true)
        .open(parsed.out.join(".batch.lock"))
        .map_err(|e| format!("failed to open .batch.lock: {e}"))?;
    #[cfg(unix)]
    let lock_file = LockedFile::try_batch(lock_file)?;

    let result = run_phases(root, &parsed, &tree, pins, hooks);
    drop(lock_file);
    result
}

pub fn run_batch_cli(args: &[String]) -> Result<ExitCode, String> {
    let root = detect_repo_root(None)?;
    let hooks = PipelineHooks::real();
    run_batch_with_hooks(args, &root, &hooks)
}

pub fn run_batch_from_args(args: &[String]) -> ExitCode {
    match run_batch_cli(args) {
        Ok(code) => code,
        Err(msg) => {
            eprintln!("error: {msg}");
            ExitCode::from(1)
        }
    }
}

#[cfg(all(test, unix))]
mod lock_tests {
    use super::*;
    use crate::common::TempDirGuard;

    #[test]
    fn phase_releases_lock_while_a_duplicate_descriptor_remains_open() {
        let dir = TempDirGuard::new("batch-lock").unwrap();
        let path = dir.path().join(".batch.lock");
        let file = File::create(&path).unwrap();
        let inherited = file.try_clone().unwrap();
        let owner = LockedFile::try_batch(file).unwrap();
        let contender = || {
            LockedFile::try_batch(OpenOptions::new().append(true).open(&path).unwrap())
        };

        assert_eq!(
            contender().err().as_deref(),
            Some("another phase is writing this batch")
        );
        drop(owner);
        let next_owner = contender().unwrap();
        drop(inherited);
        assert!(contender().is_err());
        drop(next_owner);
        assert!(contender().is_ok());
    }
}
