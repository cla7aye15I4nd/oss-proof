//! Deterministic directory-aware balanced N-way sharding, content-addressed
//! TU cache, DSL/c2lean source hashing, and `shard-translation` CLI.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Write as _;
use std::path::{Component, Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use crate::common::detect_repo_root;
use crate::common::sha256::{sha256_bytes, sha256_file, Sha256};
use crate::common::toml::{parse_toml, TomlValue};
use crate::proof_driver::json::{self, to_compact_string, to_pretty_string, JsonValue};

use super::ar::{build_disambiguated_inventory, normalize_relpath_py, resolve_path};

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn atomic_tmp_path(path: &Path) -> PathBuf {
    let pid = std::process::id();
    let seq = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let fname = path
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("tmp");
    path.with_file_name(format!("{fname}.{pid}.{seq}.tmp"))
}

pub fn save_json(path: &Path, value: &JsonValue) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create {}: {e}", parent.display()))?;
        }
    }
    atomic_write(path, None, |file| file.write_all(to_pretty_string(value).as_bytes()))
}

// Never open an existing temporary name for writing. Shared cache directories
// can contain stale files or links, and destination files can have hard links.
fn atomic_write(
    path: &Path,
    permissions: Option<fs::Permissions>,
    write: impl FnOnce(&mut fs::File) -> std::io::Result<()>,
) -> Result<(), String> {
    let mut options = fs::OpenOptions::new();
    options.create_new(true).write(true);
    #[cfg(unix)]
    if permissions.is_some() {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    let (tmp, mut file) = loop {
        let tmp = atomic_tmp_path(path);
        match options.open(&tmp) {
            Ok(file) => break (tmp, file),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(format!("failed to create {}: {e}", tmp.display())),
        }
    };
    let result = write(&mut file).and_then(|()| match permissions {
        Some(perms) => file.set_permissions(perms),
        None => Ok(()),
    });
    drop(file);
    let result = result.and_then(|()| fs::rename(&tmp, path));
    result.map_err(|e| {
        let _ = fs::remove_file(&tmp);
        format!("failed to write {}: {e}", path.display())
    })
}

pub(super) fn copy_artifact(src: &Path, dest: &Path) -> Result<(), String> {
    let mut input = fs::File::open(src)
        .map_err(|e| format!("failed to open {}: {e}", src.display()))?;
    let permissions = input.metadata()
        .map_err(|e| format!("failed to inspect {}: {e}", src.display()))?.permissions();
    // The new inode belongs to this process's user. Imported set-ID bits must
    // never grant privileges associated with the new owner or group.
    #[cfg(unix)]
    let permissions = {
        use std::os::unix::fs::PermissionsExt;
        fs::Permissions::from_mode(permissions.mode() & 0o777)
    };
    atomic_write(dest, Some(permissions), |file| std::io::copy(&mut input, file).map(|_| ()))
}

pub fn read_json(path: &Path) -> Result<JsonValue, String> {
    let text = fs::read_to_string(path)
        .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
    json::parse(&text).map_err(|e| format!("invalid JSON in {}: {e}", path.display()))
}

// ---------------------------------------------------------------------------
// 2. Deterministic directory-aware balanced N-way sharding
// ---------------------------------------------------------------------------

pub fn unit_canonical_key(row: &JsonValue) -> String {
    if let Some(ck) = row.get_str("canonical_key") {
        if !ck.is_empty() {
            return ck.to_string();
        }
    }
    let arch = row
        .get_str("archive_id")
        .filter(|s| !s.is_empty())
        .map(String::from)
        .unwrap_or_else(|| {
            Path::new(row.get_str("archive").unwrap_or(""))
                .file_name()
                .and_then(|s| s.to_str())
                .unwrap_or("")
                .to_string()
        });
    let member = row
        .get_str("member")
        .filter(|s| !s.is_empty())
        .or_else(|| row.get_str("unit").filter(|s| !s.is_empty()))
        .or_else(|| row.get_str("key"))
        .unwrap_or("");
    let occ = row.get_usize("occurrence_index").unwrap_or(0);
    let a = normalize_relpath_py(&arch);
    let m = normalize_relpath_py(member);
    if occ > 0 {
        format!("{a}::{m}#{occ}")
    } else {
        format!("{a}::{m}")
    }
}

pub fn unit_weight(row: &JsonValue) -> usize {
    for field in ["weight", "source_size_bytes", "object_size_bytes"] {
        if let Some(v) = row.get_usize(field) {
            if v > 0 {
                return v;
            }
        }
    }
    if let Some(src) = row.get_str("file") {
        if let Ok(meta) = fs::metadata(src) {
            if meta.is_file() {
                return (meta.len() as usize).max(1);
            }
        }
    }
    4096
}

pub fn unit_directory(row: &JsonValue) -> String {
    let unit_rel = row
        .get_str("unit")
        .filter(|s| !s.is_empty())
        .or_else(|| row.get_str("member").filter(|s| !s.is_empty()))
        .map(String::from)
        .unwrap_or_else(|| unit_canonical_key(row));
    let parent = Path::new(&unit_rel)
        .parent()
        .map(|p| p.to_string_lossy().replace('\\', "/"))
        .unwrap_or_default();
    if parent == "." {
        String::new()
    } else {
        parent
    }
}

pub fn partition_units(
    units: &[JsonValue],
    num_shards: usize,
    dir_split_ratio: f64,
) -> Result<(Vec<Vec<JsonValue>>, JsonValue), String> {
    if num_shards < 1 {
        return Err("num_shards must be >= 1".to_string());
    }

    let raw_keys: Vec<String> = units.iter().map(unit_canonical_key).collect();
    let mut key_counts: BTreeMap<String, usize> = BTreeMap::new();
    for rk in &raw_keys {
        *key_counts.entry(rk.clone()).or_insert(0) += 1;
    }

    let mut key_seen: BTreeMap<String, usize> = BTreeMap::new();
    let mut enriched: Vec<(String, usize, String, JsonValue)> = Vec::with_capacity(units.len());
    for (u, rk) in units.iter().zip(raw_keys.iter()) {
        let seen = *key_seen.entry(rk.clone()).or_insert(0);
        *key_seen.get_mut(rk).unwrap() += 1;
        let ck = if key_counts[rk] > 1 && !rk.rsplit("::").next().unwrap_or(rk).contains('#') {
            format!("{rk}#{seen}")
        } else {
            rk.clone()
        };
        let mut row_copy = u.clone();
        if let Some(obj) = row_copy.as_object_mut() {
            obj.entry("canonical_key".to_string())
                .or_insert_with(|| JsonValue::str(&ck));
        }
        let w = unit_weight(&row_copy);
        let d = unit_directory(&row_copy);
        enriched.push((ck, w, d, row_copy));
    }

    let total_weight: usize = enriched.iter().map(|(_, w, _, _)| *w).sum();
    let target_weight = if total_weight > 0 {
        total_weight as f64 / num_shards as f64
    } else {
        1.0
    };
    let max_group_weight = (dir_split_ratio * target_weight).max(1.0);

    let mut by_dir: BTreeMap<String, Vec<(String, usize, JsonValue)>> = BTreeMap::new();
    for (ck, w, d, row) in enriched {
        by_dir.entry(d).or_default().push((ck, w, row));
    }

    let mut chunks: Vec<(usize, String, Vec<JsonValue>)> = Vec::new();
    for (_, mut items) in by_dir {
        items.sort_by(|a, b| a.0.cmp(&b.0));
        let dir_weight: usize = items.iter().map(|(_, w, _)| *w).sum();
        if items.len() == 1 || (dir_weight as f64) <= max_group_weight {
            let tie = items[0].0.clone();
            let rows = items.into_iter().map(|(_, _, r)| r).collect();
            chunks.push((dir_weight, tie, rows));
        } else {
            for (ck, w, r) in items {
                chunks.push((w, ck, vec![r]));
            }
        }
    }

    // LPT deterministic bin packing: sort descending by weight, ascending by tie key
    chunks.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));

    let mut shard_bins: Vec<Vec<JsonValue>> = vec![Vec::new(); num_shards];
    let mut shard_weights: Vec<usize> = vec![0; num_shards];

    for (cw, _, rows) in chunks {
        let best_idx = (0..num_shards)
            .min_by_key(|&idx| (shard_weights[idx], idx))
            .unwrap_or(0);
        shard_bins[best_idx].extend(rows);
        shard_weights[best_idx] += cw;
    }

    for bin in &mut shard_bins {
        bin.sort_by(|a, b| {
            let ka = a.get_str("canonical_key").unwrap_or("");
            let kb = b.get_str("canonical_key").unwrap_or("");
            ka.cmp(kb)
        });
    }

    let any_non_empty = shard_weights.iter().any(|&w| w > 0);
    let mean_w = total_weight as f64 / num_shards as f64;
    let max_w = shard_weights.iter().copied().max().unwrap_or(0);
    let min_w = shard_weights.iter().copied().min().unwrap_or(0);
    let skew = if mean_w > 0.0 {
        max_w as f64 / mean_w
    } else {
        1.0
    };

    let shard_summaries: Vec<JsonValue> = (0..num_shards)
        .map(|i| {
            let dirs: BTreeSet<String> = shard_bins[i].iter().map(unit_directory).collect();
            JsonValue::obj([
                ("shard_index", JsonValue::usize(i)),
                ("unit_count", JsonValue::usize(shard_bins[i].len())),
                ("weight_bytes", JsonValue::usize(shard_weights[i])),
                ("directories", JsonValue::usize(dirs.len())),
                ("non_empty", JsonValue::Bool(any_non_empty && shard_weights[i] > 0)),
            ])
        })
        .collect();

    let plan = JsonValue::obj([
        ("num_shards", JsonValue::usize(num_shards)),
        ("total_units", JsonValue::usize(units.len())),
        ("total_weight_bytes", JsonValue::usize(total_weight)),
        ("mean_shard_weight_bytes", JsonValue::f64_round(mean_w, 1)),
        ("min_shard_weight_bytes", JsonValue::usize(min_w)),
        ("max_shard_weight_bytes", JsonValue::usize(max_w)),
        ("load_skew_ratio", JsonValue::f64_round(skew, 4)),
        ("shards", JsonValue::Array(shard_summaries)),
    ]);

    Ok((shard_bins, plan))
}

// ---------------------------------------------------------------------------
// 3. Content-addressed cache keys & deterministic source hashing
// ---------------------------------------------------------------------------

fn collect_files_with_ext(dir: &Path, ext: &str, out: &mut BTreeSet<PathBuf>) {
    if !dir.is_dir() {
        return;
    }
    let mut stack = vec![dir.to_path_buf()];
    while let Some(cur) = stack.pop() {
        let Ok(rd) = fs::read_dir(&cur) else {
            continue;
        };
        for entry in rd.flatten() {
            let p = entry.path();
            if p.is_dir() {
                stack.push(p);
            } else if p.is_file() && p.extension().and_then(|s| s.to_str()) == Some(ext) {
                out.insert(p);
            }
        }
    }
}

fn hash_file_set(root: &Path, files: &BTreeSet<PathBuf>) -> Result<String, String> {
    let mut rel_paths: Vec<(String, &PathBuf)> = files
        .iter()
        .filter_map(|p| {
            let rel = p.strip_prefix(root).ok()?;
            Some((normalize_relpath_py(&rel.to_string_lossy()), p))
        })
        .collect();
    rel_paths.sort_by(|a, b| a.0.cmp(&b.0));

    let mut h = Sha256::new();
    for (rel, path) in rel_paths {
        let fsha = sha256_file(path)
            .map_err(|e| format!("failed to hash {}: {e}", path.display()))?;
        h.update(rel.as_bytes());
        h.update(&[0u8]);
        h.update(fsha.as_bytes());
        h.update(b"\n");
    }
    Ok(h.finalize_hex())
}

pub fn compute_dsl_hash(root: &Path) -> Result<String, String> {
    let mut files = BTreeSet::new();
    for rel in [
        "lean-toolchain",
        "lean/framework/C99/AST.lean",
        "lean/framework/C99/EmitC.lean",
        "lean/framework/C99/DSL.lean",
    ] {
        let p = root.join(rel);
        if p.is_file() {
            files.insert(p);
        }
    }
    collect_files_with_ext(&root.join("lean/framework/C99/DSL"), "lean", &mut files);
    if files.is_empty() {
        return Err(format!("no C99 DSL files found under {}", root.display()));
    }
    hash_file_set(root, &files)
}

pub fn compute_c2lean_hash(root: &Path) -> Result<String, String> {
    let mut files = BTreeSet::new();
    for rel in ["tools/Cargo.toml", "tools/Cargo.lock", "tools/src/main.rs"] {
        let p = root.join(rel);
        if p.is_file() {
            files.insert(p);
        }
    }
    collect_files_with_ext(&root.join("tools/src/c2lean"), "rs", &mut files);
    if files.is_empty() {
        return Err(format!(
            "no tools/src/c2lean files found under {}",
            root.display()
        ));
    }
    hash_file_set(root, &files)
}

pub fn compute_c2lean_pin(root: &Path) -> Result<String, String> {
    Ok(compute_c2lean_hash(root)?[..16].to_string())
}

pub fn extract_compiler_args_raw(
    file: &str,
    cwd_str: &str,
    command: &[String],
) -> Result<(String, Vec<String>, String), String> {
    let cwd = Path::new(cwd_str);
    let mut iter = command.iter();
    let mut cc = iter
        .next()
        .ok_or_else(|| format!("empty compile command for {file}"))?
        .clone();
    if matches!(
        Path::new(&cc).file_name().and_then(|s| s.to_str()),
        Some("ccache" | "sccache")
    ) {
        cc = iter
            .next()
            .ok_or_else(|| format!("missing compiler after ccache for {file}"))?
            .clone();
    }
    let mut flags = Vec::new();
    let mut inputs = Vec::new();
    let target_file = resolve_path(Path::new(file));

    while let Some(arg) = iter.next() {
        if matches!(
            arg.as_str(),
            "-o" | "-MF" | "-MT" | "-MQ" | "-MJ" | "-serialize-diagnostics" | "--serialize-diagnostics"
        ) {
            let _ = iter.next();
        } else if matches!(arg.as_str(), "-c" | "-MD" | "-MMD" | "-MP")
            || arg.starts_with("-MF")
            || arg.starts_with("-MT")
            || arg.starts_with("-MQ")
            || arg.starts_with("-MJ")
            || arg.starts_with("-Wp,-MD,")
            || arg.starts_with("-Wp,-MMD,")
        {
            continue;
        } else if arg.starts_with("-o") && arg.ends_with(".o") {
            continue;
        } else if arg.starts_with('@') {
            return Err("expand compiler response files in the compilation database".to_string());
        } else if !arg.starts_with('-') && resolve_path(&cwd.join(arg)) == target_file {
            inputs.push(arg.clone());
        } else {
            flags.push(arg.clone());
        }
    }

    if inputs.len() != 1 {
        return Err(format!(
            "cannot identify exactly one C input in compile command for {file}"
        ));
    }
    Ok((cc, flags, inputs.into_iter().next().unwrap()))
}

pub fn extract_compiler_args(row: &JsonValue) -> Result<(String, Vec<String>, String), String> {
    let file = row
        .get_str("file")
        .ok_or_else(|| "inventory row missing `file`".to_string())?;
    let cwd = row
        .get_str("cwd")
        .ok_or_else(|| "inventory row missing `cwd`".to_string())?;
    let cmd_arr = row
        .get_array("command")
        .ok_or_else(|| "inventory row missing `command`".to_string())?;
    let command: Vec<String> = cmd_arr
        .iter()
        .filter_map(|v| v.as_str().map(String::from))
        .collect();
    extract_compiler_args_raw(file, cwd, &command)
}

pub fn compute_preprocessed_sha256(
    row: &JsonValue,
    mode: &str,
    cc_override: Option<&str>,
    timeout_secs: u64,
) -> Result<String, String> {
    if mode == "source" {
        let file = row
            .get_str("file")
            .ok_or_else(|| "inventory row missing `file`".to_string())?;
        let bytes = fs::read(file).map_err(|e| format!("failed to read {file}: {e}"))?;
        let mut h = Sha256::new();
        h.update(&bytes);
        h.update(&[0u8]);
        if row.get("command").is_some() && row.get("cwd").is_some() {
            let (_, flags, _) = extract_compiler_args(row)?;
            h.update(flags.join("\0").as_bytes());
        }
        return Ok(h.finalize_hex());
    }

    let (cc, flags, input_arg) = extract_compiler_args(row)?;
    let compiler = cc_override.unwrap_or(&cc);
    let cwd = row
        .get_str("cwd")
        .ok_or_else(|| "inventory row missing `cwd`".to_string())?;
    let mut cmd_args = vec!["-E".to_string(), "-P".to_string()];
    for f in flags {
        if !matches!(f.as_str(), "-S" | "-emit-llvm" | "-fsyntax-only" | "-Werror")
            && !f.starts_with("-Werror=")
        {
            cmd_args.push(f);
        }
    }
    cmd_args.push(input_arg);

    let mut child = Command::new(compiler)
        .args(&cmd_args)
        .current_dir(cwd)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to spawn {compiler}: {e}"))?;

    let mut out_pipe = child.stdout.take().unwrap();
    let mut err_pipe = child.stderr.take().unwrap();
    let out_h = std::thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = std::io::Read::read_to_end(&mut out_pipe, &mut buf);
        buf
    });
    let err_h = std::thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = std::io::Read::read_to_end(&mut err_pipe, &mut buf);
        buf
    });

    let start = Instant::now();
    let timeout = Duration::from_secs(timeout_secs);
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) => {
                if start.elapsed() >= timeout {
                    let _ = child.kill();
                    let _ = child.wait();
                    let _ = out_h.join();
                    let _ = err_h.join();
                    return Err(format!(
                        "preprocessing timed out after {timeout_secs}s for {}",
                        row.get_str("file").unwrap_or("")
                    ));
                }
                std::thread::sleep(Duration::from_millis(15));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                let _ = out_h.join();
                let _ = err_h.join();
                return Err(format!("wait error during preprocessing: {e}"));
            }
        }
    };

    let stdout = out_h.join().unwrap_or_default();
    let stderr = err_h.join().unwrap_or_default();
    if !status.success() {
        let snip: String = String::from_utf8_lossy(&stderr)
            .trim()
            .chars()
            .take(300)
            .collect();
        return Err(format!(
            "preprocessing failed ({:?}) for {}: {snip}",
            status.code(),
            row.get_str("file").unwrap_or("")
        ));
    }
    Ok(sha256_bytes(&stdout))
}

pub fn make_cache_key(
    preprocessed_sha256: &str,
    frontend_rev: &str,
    dsl_hash: &str,
    engine: &str,
    dialect: &str,
) -> String {
    let mut fields = vec![
        JsonValue::str("oss-proof-tu-cache-v1"),
        JsonValue::str(engine),
        JsonValue::str(preprocessed_sha256),
        JsonValue::str(frontend_rev),
        JsonValue::str(dsl_hash),
    ];
    if !dialect.is_empty() {
        fields.push(JsonValue::str(dialect));
    }
    let payload = to_compact_string(&JsonValue::Array(fields));
    sha256_bytes(payload.as_bytes())
}

// Inventory keys name a single directory. Cache extras can contain subdirectories.
pub(super) fn relative_artifact(name: &str) -> Result<&Path, String> {
    let path = Path::new(name);
    if name.contains(['\\', '\0'])
        || name.split('/').any(|part| matches!(part, "" | "." | ".."))
        || path.components().any(|c| !matches!(c, Component::Normal(_)))
    {
        return Err(format!("unsafe artifact path: `{name}`"));
    }
    Ok(path)
}

pub(super) fn unit_dir_name(key: &str) -> Result<&Path, String> {
    let path = relative_artifact(key)?;
    if path.components().count() != 1 {
        return Err(format!("invalid unit directory name: `{key}`"));
    }
    Ok(path)
}

// The caller selects the root. Every directory component below it must be a
// real directory, including those already present in an unpacked cache.
pub(super) fn artifact_dir(root: &Path, rel: &Path, create: bool) -> Result<PathBuf, String> {
    let mut dir = root.to_path_buf();
    if create {
        fs::create_dir_all(root)
            .map_err(|e| format!("failed to create {}: {e}", root.display()))?;
    }
    for component in rel.components() {
        let Component::Normal(name) = component else {
            return Err(format!("unsafe artifact directory: {}", rel.display()));
        };
        dir.push(name);
        if create {
            match fs::create_dir(&dir) {
                Ok(()) => continue,
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
                Err(e) => return Err(format!("failed to create {}: {e}", dir.display())),
            }
        }
        let meta = fs::symlink_metadata(&dir)
            .map_err(|e| format!("failed to inspect {}: {e}", dir.display()))?;
        if !meta.is_dir() {
            return Err(format!("expected directory at {}", dir.display()));
        }
    }
    Ok(dir)
}

pub(super) fn artifact_file(root: &Path, rel: &Path, create: bool) -> Result<PathBuf, String> {
    let name = rel.file_name().ok_or_else(|| format!("invalid file: {}", rel.display()))?;
    let parent = artifact_dir(root, rel.parent().unwrap(), create)?;
    let path = parent.join(name);
    match fs::symlink_metadata(&path) {
        Ok(meta) if meta.is_file() => Ok(path),
        Err(e) if create && e.kind() == std::io::ErrorKind::NotFound => Ok(path),
        Ok(_) => Err(format!("expected regular file at {}", path.display())),
        Err(e) => Err(format!("failed to inspect {}: {e}", path.display())),
    }
}

fn cache_bucket(cache_dir: &Path, key: &str, create: bool) -> Result<PathBuf, String> {
    if key.len() != 64 || !key.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err("invalid translation cache digest".into());
    }
    artifact_dir(cache_dir, Path::new(&key[..2]), create)
}

pub fn cache_lookup(cache_dir: &Path, cache_key: &str) -> Option<JsonValue> {
    let bucket = cache_bucket(cache_dir, cache_key, false).ok()?;
    let meta_path = artifact_file(&bucket, Path::new(&format!("{cache_key}.json")), false).ok()?;
    let lean_path = artifact_file(&bucket, Path::new(&format!("{cache_key}.lean")), false).ok()?;
    let meta = read_json(&meta_path).ok()?;
    if meta.get_str("cache_key") != Some(cache_key) {
        return None;
    }
    if let Some(expected_lean_sha) = meta.get_str("lean_sha256") {
        if !expected_lean_sha.is_empty() && sha256_file(&lean_path).ok().as_deref() != Some(expected_lean_sha) {
            return None;
        }
    }
    if let Some(extra_manifest) = meta.get_object("extra_files") {
        let extra_dir = PathBuf::from(format!("{cache_key}.extra"));
        for (relname, expected_val) in extra_manifest {
            let rel = relative_artifact(relname).ok()?;
            let extra_path = artifact_file(&bucket, &extra_dir.join(rel), false).ok()?;
            if let Some(exp_sha) = expected_val.as_str() {
                if !exp_sha.is_empty() && sha256_file(&extra_path).ok().as_deref() != Some(exp_sha) {
                    return None;
                }
            }
        }
    }
    Some(meta)
}

pub fn cache_store_unit(
    cache_dir: &Path,
    cache_key: &str,
    lean_source_path: &Path,
    metadata: BTreeMap<String, JsonValue>,
    extra_files: Option<&BTreeMap<String, PathBuf>>,
) -> Result<PathBuf, String> {
    let bucket = cache_bucket(cache_dir, cache_key, true)?;
    let meta_path = artifact_file(&bucket, Path::new(&format!("{cache_key}.json")), true)?;
    let lean_path = artifact_file(&bucket, Path::new(&format!("{cache_key}.lean")), true)?;
    let mut extras = Vec::new();
    if let Some(files) = extra_files {
        let extra_dir = PathBuf::from(format!("{cache_key}.extra"));
        for (name, src) in files {
            let rel = relative_artifact(name)?;
            let dest = artifact_file(&bucket, &extra_dir.join(rel), true)?;
            extras.push((name, src, dest));
        }
    }
    copy_artifact(lean_source_path, &lean_path)?;
    let mut extra_manifest = BTreeMap::new();
    for (name, src, dest) in extras {
        copy_artifact(src, &dest)?;
        let sha = sha256_file(&dest).map_err(|e| format!("failed to hash {}: {e}", dest.display()))?;
        extra_manifest.insert(name.clone(), JsonValue::str(sha));
    }
    let lean_sha = sha256_file(&lean_path)
        .map_err(|e| format!("failed to hash {}: {e}", lean_path.display()))?;
    let mut full_meta = metadata;
    full_meta.insert("cache_key".into(), JsonValue::str(cache_key));
    full_meta.insert("lean_sha256".into(), JsonValue::str(lean_sha));
    if !extra_manifest.is_empty() {
        full_meta.insert("extra_files".into(), JsonValue::Object(extra_manifest));
    }
    save_json(&meta_path, &JsonValue::Object(full_meta))?;
    Ok(meta_path)
}

pub fn cache_restore_unit(
    cache_dir: &Path,
    cache_key: &str,
    dest_dir: &Path,
    lean_rel: &Path,
    restore_extras: bool,
) -> Result<Option<JsonValue>, String> {
    let Some(meta) = cache_lookup(cache_dir, cache_key) else {
        return Ok(None);
    };
    let bucket = cache_bucket(cache_dir, cache_key, false)?;
    let mut copies = vec![(
        bucket.join(format!("{cache_key}.lean")),
        artifact_file(dest_dir, lean_rel, true)?,
    )];
    if let Some(manifest) = meta.get_object("extra_files").filter(|_| restore_extras) {
        let extra_dir = bucket.join(format!("{cache_key}.extra"));
        for name in manifest.keys() {
            let rel = relative_artifact(name)?;
            if lean_rel.starts_with(rel) || rel.starts_with(lean_rel) {
                return Err(format!("extra cache file conflicts with model: `{name}`"));
            }
            copies.push((extra_dir.join(rel), artifact_file(dest_dir, rel, true)?));
        }
    }
    for (src, dest) in copies {
        copy_artifact(&src, &dest)?;
    }
    Ok(Some(meta))
}

pub fn build_workflow_matrix(root: &Path) -> Result<JsonValue, String> {
    let cfg_text = fs::read_to_string(root.join("lakefile.toml"))
        .map_err(|e| format!("failed to read lakefile.toml: {e}"))?;
    let cfg = parse_toml(&cfg_text)?;
    let configs = cfg
        .get_table("translation")
        .ok_or_else(|| "missing [translation] in lakefile.toml".to_string())?;
    let upstreams = cfg.get_table("upstream");
    let dsl_hash = compute_dsl_hash(root)?;
    let c2lean_pin = compute_c2lean_pin(root)?;

    let mut entries: Vec<(usize, String, usize, JsonValue)> = Vec::new();
    let mut sharded_projects: Vec<(usize, String, JsonValue)> = Vec::new();

    for (project, spec) in configs {
        let shard_count_i = spec.get_i64("shards").unwrap_or(1);
        if shard_count_i < 1 {
            return Err(format!(
                "invalid shards={shard_count_i} for [translation.{project}]"
            ));
        }
        let shard_count = shard_count_i as usize;
        let full = spec.get_bool("require-complete").unwrap_or(false);
        let packages = spec.get_str_list("packages").unwrap_or_default();
        let minutes = spec.get_i64("timeout-minutes").unwrap_or(120) as usize;

        let up = upstreams.and_then(|m| m.get(project));
        let mut up_h = Sha256::new();
        up_h.update(up.and_then(|u| u.get_str("commit")).unwrap_or("").as_bytes());
        if let Some(helpers) = spec.get_array("bootstrap-checkouts") {
            for helper in helpers {
                up_h.update(&[0u8]);
                up_h.update(helper.get_str("directory").unwrap_or("").as_bytes());
                up_h.update(b"=");
                up_h.update(helper.get_str("commit").unwrap_or("").as_bytes());
            }
        }
        if let Some(patch_rel) = up.and_then(|u| u.get_str("patch")) {
            let patch_p = root.join(patch_rel);
            if patch_p.is_file() {
                let psha = sha256_file(&patch_p)
                    .map_err(|e| format!("failed to hash {}: {e}", patch_p.display()))?;
                up_h.update(b"\0patch=");
                up_h.update(psha.as_bytes());
            }
        }
        let upstream_rev = up_h.finalize_hex()[..12].to_string();

        if shard_count > 1 {
            sharded_projects.push((
                shard_count,
                project.clone(),
                JsonValue::obj([
                    ("project", JsonValue::str(project)),
                    ("shards", JsonValue::usize(shard_count)),
                    ("full", JsonValue::Bool(full)),
                ]),
            ));
        }

        for shard_index in 0..shard_count {
            let (label, artifact_suffix, metrics_artifact) = if shard_count > 1 {
                (
                    format!("{project} (shard {shard_index}/{shard_count})"),
                    format!("{project}-shard-{shard_index}"),
                    format!("translation-shard-metrics-{project}-shard-{shard_index}"),
                )
            } else {
                (
                    project.clone(),
                    project.clone(),
                    format!("translation-metrics-{project}"),
                )
            };
            entries.push((
                shard_count,
                project.clone(),
                shard_index,
                JsonValue::obj([
                    ("project", JsonValue::str(project)),
                    ("shard_index", JsonValue::usize(shard_index)),
                    ("shard_count", JsonValue::usize(shard_count)),
                    ("label", JsonValue::str(label)),
                    ("artifact_suffix", JsonValue::str(artifact_suffix)),
                    ("metrics_artifact", JsonValue::str(metrics_artifact)),
                    ("full", JsonValue::Bool(full)),
                    (
                        "packages",
                        JsonValue::arr(packages.iter().map(JsonValue::str)),
                    ),
                    ("minutes", JsonValue::usize(minutes)),
                    ("upstream_rev", JsonValue::str(&upstream_rev)),
                ]),
            ));
        }
    }

    entries.sort_by(|a, b| {
        b.0.cmp(&a.0)
            .then_with(|| a.1.cmp(&b.1))
            .then_with(|| a.2.cmp(&b.2))
    });
    sharded_projects.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));

    Ok(JsonValue::obj([
        (
            "projects",
            JsonValue::arr(entries.into_iter().map(|(_, _, _, v)| v)),
        ),
        (
            "sharded_projects",
            JsonValue::arr(sharded_projects.into_iter().map(|(_, _, v)| v)),
        ),
        ("c2lean_pin", JsonValue::str(c2lean_pin)),
        ("dsl_hash", JsonValue::str(dsl_hash)),
    ]))
}

// ---------------------------------------------------------------------------
// CLI: `oss-proof shard-translation <inventory|shard|cache-key|dsl-hash|workflow-matrix>`
// ---------------------------------------------------------------------------

fn print_usage() {
    eprintln!(
        "\
Usage: oss-proof shard-translation <SUBCOMMAND> [OPTIONS]

Deterministic N-way sharding, canonical archive-member disambiguation, and
content-addressed caching for batch C-to-Lean translation.

Subcommands:
  inventory        Build canonical disambiguated archive inventory
  shard            Partition inventory into N balanced deterministic shards
  cache-key        Compute content-addressed cache keys and check/restore hits
  dsl-hash         Print deterministic SHA-256 of C99 DSL/AST/EmitC + toolchain
  workflow-matrix  Emit sharded translation matrix & cache pins from lakefile.toml"
    );
}

fn take_opt(args: &[String], i: &mut usize, flag: &str) -> Result<String, String> {
    *i += 1;
    args.get(*i)
        .cloned()
        .ok_or_else(|| format!("{flag} requires a value"))
}

pub fn run_shard_cli(args: &[String]) -> Result<ExitCode, String> {
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help") {
        print_usage();
        return Ok(ExitCode::SUCCESS);
    }
    match args[0].as_str() {
        "inventory" => cmd_inventory(&args[1..]),
        "shard" => cmd_shard(&args[1..]),
        "cache-key" => cmd_cache_key(&args[1..]),
        "dsl-hash" => cmd_dsl_hash(&args[1..]),
        "workflow-matrix" => cmd_workflow_matrix(&args[1..]),
        other => Err(format!("unknown shard-translation subcommand `{other}`")),
    }
}

fn cmd_inventory(args: &[String]) -> Result<ExitCode, String> {
    let mut build: Option<PathBuf> = None;
    let mut source: Option<PathBuf> = None;
    let mut database: Option<PathBuf> = None;
    let mut archives: Vec<PathBuf> = Vec::new();
    let mut project: Option<String> = None;
    let mut extract_snapshots = false;
    let mut out: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                print_usage();
                return Ok(ExitCode::SUCCESS);
            }
            "--build" => build = Some(PathBuf::from(take_opt(args, &mut i, "--build")?)),
            "--source" => source = Some(PathBuf::from(take_opt(args, &mut i, "--source")?)),
            "--database" => database = Some(PathBuf::from(take_opt(args, &mut i, "--database")?)),
            "--archive" => archives.push(PathBuf::from(take_opt(args, &mut i, "--archive")?)),
            "--project" => project = Some(take_opt(args, &mut i, "--project")?),
            "--extract-snapshots" => extract_snapshots = true,
            "--out" => out = Some(PathBuf::from(take_opt(args, &mut i, "--out")?)),
            other => return Err(format!("unknown option `{other}` for `inventory`")),
        }
        i += 1;
    }

    let out_path = out.ok_or("--out is required")?;
    let (src_p, db_p, archs, proj) = if let Some(b_path) = build {
        let b = read_json(&b_path)?;
        let s = PathBuf::from(b.get_str("source").ok_or("build.json missing source")?);
        let d = PathBuf::from(b.get_str("database").ok_or("build.json missing database")?);
        let a: Vec<PathBuf> = b
            .get_array("archives")
            .ok_or("build.json missing archives")?
            .iter()
            .filter_map(|v| v.as_str().map(PathBuf::from))
            .collect();
        let p = b.get_str("project").map(String::from);
        (s, d, a, p)
    } else {
        match (source, database) {
            (Some(s), Some(d)) if !archives.is_empty() => (s, d, archives, project),
            _ => {
                return Err(
                    "supply --build or all of --source, --database, and --archive".to_string(),
                )
            }
        }
    };

    let snap_dir = if extract_snapshots {
        Some(out_path.parent().unwrap_or(Path::new(".")).join("references"))
    } else {
        None
    };
    let inv = build_disambiguated_inventory(
        &archs,
        &db_p,
        &src_p,
        snap_dir.as_deref(),
        proj.as_deref(),
    )?;
    save_json(&out_path, &inv)?;
    let units = inv.get_array("units").unwrap_or(&[]);
    let matched = units.iter().filter(|u| u.get("issue").is_none()).count();
    println!(
        "Recorded {} archive members ({matched} matched to compile_commands.json) across {} archive(s) -> {}",
        units.len(),
        archs.len(),
        out_path.display()
    );
    Ok(ExitCode::SUCCESS)
}

fn cmd_shard(args: &[String]) -> Result<ExitCode, String> {
    let mut inventory_path: Option<PathBuf> = None;
    let mut source: Option<PathBuf> = None;
    let mut database: Option<PathBuf> = None;
    let mut archives: Vec<PathBuf> = Vec::new();
    let mut project: Option<String> = None;
    let mut shards: Option<usize> = None;
    let mut shard_index: Option<usize> = None;
    let mut dir_split_ratio: f64 = 0.2;
    let mut out: Option<PathBuf> = None;
    let mut out_dir: Option<PathBuf> = None;
    let mut github_matrix = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                print_usage();
                return Ok(ExitCode::SUCCESS);
            }
            "--inventory" => inventory_path = Some(PathBuf::from(take_opt(args, &mut i, "--inventory")?)),
            "--source" => source = Some(PathBuf::from(take_opt(args, &mut i, "--source")?)),
            "--database" => database = Some(PathBuf::from(take_opt(args, &mut i, "--database")?)),
            "--archive" => archives.push(PathBuf::from(take_opt(args, &mut i, "--archive")?)),
            "--project" => project = Some(take_opt(args, &mut i, "--project")?),
            "--shards" => {
                let v = take_opt(args, &mut i, "--shards")?;
                shards = Some(v.parse().map_err(|_| format!("invalid --shards `{v}`"))?);
            }
            "--shard-index" => {
                let v = take_opt(args, &mut i, "--shard-index")?;
                shard_index = Some(v.parse().map_err(|_| format!("invalid --shard-index `{v}`"))?);
            }
            "--dir-split-ratio" => {
                let v = take_opt(args, &mut i, "--dir-split-ratio")?;
                dir_split_ratio = v
                    .parse()
                    .map_err(|_| format!("invalid --dir-split-ratio `{v}`"))?;
            }
            "--out" => out = Some(PathBuf::from(take_opt(args, &mut i, "--out")?)),
            "--out-dir" => out_dir = Some(PathBuf::from(take_opt(args, &mut i, "--out-dir")?)),
            "--github-matrix" => github_matrix = true,
            other => return Err(format!("unknown option `{other}` for `shard`")),
        }
        i += 1;
    }

    let n_shards = shards.ok_or("--shards is required")?;
    let inv = if let Some(ip) = inventory_path {
        read_json(&ip)?
    } else {
        match (source, database) {
            (Some(s), Some(d)) if !archives.is_empty() => {
                build_disambiguated_inventory(&archives, &d, &s, None, project.as_deref())?
            }
            _ => {
                return Err(
                    "supply --inventory or all of --source, --database, and --archive".to_string(),
                )
            }
        }
    };

    let units = inv.get_array("units").ok_or("inventory missing `units`")?;
    let (bins, plan) = partition_units(units, n_shards, dir_split_ratio)?;
    let total_units = plan.get_usize("total_units").unwrap_or(0);
    let skew = plan
        .get("load_skew_ratio")
        .and_then(JsonValue::as_f64)
        .unwrap_or(1.0);

    if let Some(s_idx) = shard_index {
        if s_idx >= n_shards {
            return Err(format!("--shard-index must be in [0, {}]", n_shards - 1));
        }
        let mut shard_inv = inv.clone();
        if let Some(obj) = shard_inv.as_object_mut() {
            obj.insert("units".into(), JsonValue::Array(bins[s_idx].clone()));
            obj.insert(
                "shard".into(),
                JsonValue::obj([
                    ("shards", JsonValue::usize(n_shards)),
                    ("shard_index", JsonValue::usize(s_idx)),
                    ("total_units", JsonValue::usize(total_units)),
                    ("shard_units", JsonValue::usize(bins[s_idx].len())),
                    ("load_skew_ratio", JsonValue::f64_round(skew, 4)),
                ]),
            );
        }
        if let Some(out_p) = out {
            save_json(&out_p, &shard_inv)?;
            println!(
                "Shard {s_idx}/{n_shards}: {}/{total_units} units (skew={skew:.3}x) -> {}",
                bins[s_idx].len(),
                out_p.display()
            );
        } else {
            print!("{}", to_pretty_string(&shard_inv));
        }
        return Ok(ExitCode::SUCCESS);
    }

    if let Some(od) = out_dir {
        fs::create_dir_all(&od)
            .map_err(|e| format!("failed to create {}: {e}", od.display()))?;
        for (idx, rows) in bins.iter().enumerate() {
            let mut shard_inv = inv.clone();
            if let Some(obj) = shard_inv.as_object_mut() {
                obj.insert("units".into(), JsonValue::Array(rows.clone()));
                obj.insert(
                    "shard".into(),
                    JsonValue::obj([
                        ("shards", JsonValue::usize(n_shards)),
                        ("shard_index", JsonValue::usize(idx)),
                        ("total_units", JsonValue::usize(total_units)),
                        ("shard_units", JsonValue::usize(rows.len())),
                        ("load_skew_ratio", JsonValue::f64_round(skew, 4)),
                    ]),
                );
            }
            save_json(&od.join(format!("shard_{idx:02}_of_{n_shards:02}.json")), &shard_inv)?;
        }
        save_json(&od.join("shard_plan.json"), &plan)?;
        println!(
            "Wrote {n_shards} shards ({total_units} units, load skew={skew:.3}x) -> {}",
            od.display()
        );
        return Ok(ExitCode::SUCCESS);
    }

    if github_matrix {
        let mut inc = Vec::new();
        if let Some(arr) = plan.get_array("shards") {
            for s in arr {
                let uc = s.get_usize("unit_count").unwrap_or(0);
                if uc > 0 {
                    inc.push(JsonValue::obj([
                        ("shard_index", JsonValue::usize(s.get_usize("shard_index").unwrap_or(0))),
                        ("shards", JsonValue::usize(n_shards)),
                        ("units", JsonValue::usize(uc)),
                    ]));
                }
            }
        }
        println!("{}", to_compact_string(&JsonValue::obj([("include", JsonValue::Array(inc))])));
        return Ok(ExitCode::SUCCESS);
    }

    print!("{}", to_pretty_string(&plan));
    Ok(ExitCode::SUCCESS)
}

fn cmd_cache_key(args: &[String]) -> Result<ExitCode, String> {
    let mut inventory_path: Option<PathBuf> = None;
    let mut frontend_rev: Option<String> = None;
    let mut dsl_hash: Option<String> = None;
    let mut engine = "frontend".to_string();
    let mut hash_mode = "preprocess".to_string();
    let mut cc: Option<String> = None;
    let mut timeout: u64 = 120;
    let mut cache_dir: Option<PathBuf> = None;
    let mut restore_dir: Option<PathBuf> = None;
    let mut out: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                print_usage();
                return Ok(ExitCode::SUCCESS);
            }
            "--inventory" => inventory_path = Some(PathBuf::from(take_opt(args, &mut i, "--inventory")?)),
            "--frontend-rev" => frontend_rev = Some(take_opt(args, &mut i, "--frontend-rev")?),
            "--dsl-hash" => dsl_hash = Some(take_opt(args, &mut i, "--dsl-hash")?),
            "--engine" => engine = take_opt(args, &mut i, "--engine")?,
            "--hash-mode" => hash_mode = take_opt(args, &mut i, "--hash-mode")?,
            "--cc" => cc = Some(take_opt(args, &mut i, "--cc")?),
            "--timeout" => {
                let v = take_opt(args, &mut i, "--timeout")?;
                timeout = v.parse().map_err(|_| format!("invalid --timeout `{v}`"))?;
            }
            "--cache-dir" => cache_dir = Some(PathBuf::from(take_opt(args, &mut i, "--cache-dir")?)),
            "--restore-dir" => restore_dir = Some(PathBuf::from(take_opt(args, &mut i, "--restore-dir")?)),
            "--out" => out = Some(PathBuf::from(take_opt(args, &mut i, "--out")?)),
            other => return Err(format!("unknown option `{other}` for `cache-key`")),
        }
        i += 1;
    }

    let inv_p = inventory_path.ok_or("--inventory is required")?;
    let f_rev = frontend_rev.ok_or("--frontend-rev is required")?;
    let inv = read_json(&inv_p)?;
    let dsl_h = match dsl_hash {
        Some(h) => h,
        None => compute_dsl_hash(&detect_repo_root(None)?)?,
    };
    let units = inv.get_array("units").ok_or("inventory missing `units`")?;

    let mut results = Vec::new();
    let mut hits = 0usize;
    let mut misses = 0usize;
    let mut skipped = 0usize;

    for row in units {
        let ckey = unit_canonical_key(row);
        if row.get("issue").is_some() || row.get("file").is_none() {
            skipped += 1;
            results.push(JsonValue::obj([
                ("canonical_key", JsonValue::str(&ckey)),
                ("status", JsonValue::str("skipped")),
                (
                    "issue",
                    JsonValue::str(row.get_str("issue").unwrap_or("missing file")),
                ),
            ]));
            continue;
        }
        let pp_sha = compute_preprocessed_sha256(row, &hash_mode, cc.as_deref(), timeout)?;
        let cache_key = make_cache_key(&pp_sha, &f_rev, &dsl_h, &engine, "");
        let hit_meta = match (cache_dir.as_deref(), restore_dir.as_deref()) {
            (Some(cd), Some(rd)) => {
                let fname = Path::new(row.get_str("file").unwrap_or(""))
                    .file_name().and_then(|s| s.to_str()).unwrap_or("unit.c");
                let fallback = ckey.replace('/', "_");
                let sub = unit_dir_name(row.get_str("key").unwrap_or(&fallback))?;
                cache_restore_unit(cd, &cache_key, rd, &sub.join(format!("{fname}.lean")), false)?
            }
            (Some(cd), None) => cache_lookup(cd, &cache_key),
            _ => None,
        };
        let status = if hit_meta.is_some() {
            hits += 1;
            "hit"
        } else {
            misses += 1;
            "miss"
        };
        results.push(JsonValue::obj([
            ("canonical_key", JsonValue::str(&ckey)),
            (
                "unit",
                row.get_str("unit")
                    .map(JsonValue::str)
                    .unwrap_or(JsonValue::Null),
            ),
            ("preprocessed_sha256", JsonValue::str(&pp_sha)),
            ("frontend_rev", JsonValue::str(&f_rev)),
            ("dsl_hash", JsonValue::str(&dsl_h)),
            ("cache_key", JsonValue::str(&cache_key)),
            ("status", JsonValue::str(status)),
        ]));
    }

    let summary = JsonValue::obj([
        ("engine", JsonValue::str(&engine)),
        ("frontend_rev", JsonValue::str(&f_rev)),
        ("dsl_hash", JsonValue::str(&dsl_h)),
        ("total_units", JsonValue::usize(units.len())),
        ("hits", JsonValue::usize(hits)),
        ("misses", JsonValue::usize(misses)),
        ("skipped", JsonValue::usize(skipped)),
        ("entries", JsonValue::Array(results)),
    ]);

    if let Some(out_p) = out {
        save_json(&out_p, &summary)?;
        println!(
            "Cache check: {hits} hits, {misses} misses, {skipped} skipped -> {}",
            out_p.display()
        );
    } else {
        print!("{}", to_pretty_string(&summary));
    }
    Ok(ExitCode::SUCCESS)
}

fn cmd_dsl_hash(args: &[String]) -> Result<ExitCode, String> {
    let mut root: Option<PathBuf> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                print_usage();
                return Ok(ExitCode::SUCCESS);
            }
            "--root" => root = Some(PathBuf::from(take_opt(args, &mut i, "--root")?)),
            other => return Err(format!("unknown option `{other}` for `dsl-hash`")),
        }
        i += 1;
    }
    let r = match root {
        Some(p) => resolve_path(&p),
        None => detect_repo_root(None)?,
    };
    println!("{}", compute_dsl_hash(&r)?);
    Ok(ExitCode::SUCCESS)
}

fn cmd_workflow_matrix(args: &[String]) -> Result<ExitCode, String> {
    let mut root: Option<PathBuf> = None;
    let mut github_output: Option<PathBuf> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                print_usage();
                return Ok(ExitCode::SUCCESS);
            }
            "--root" => root = Some(PathBuf::from(take_opt(args, &mut i, "--root")?)),
            "--github-output" => {
                github_output = Some(PathBuf::from(take_opt(args, &mut i, "--github-output")?))
            }
            other => return Err(format!("unknown option `{other}` for `workflow-matrix`")),
        }
        i += 1;
    }
    let r = match root {
        Some(p) => resolve_path(&p),
        None => detect_repo_root(None)?,
    };
    let matrix = build_workflow_matrix(&r)?;
    if let Some(gh_out) = github_output {
        let mut f = fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(&gh_out)
            .map_err(|e| format!("failed to open {}: {e}", gh_out.display()))?;
        writeln!(f, "projects={}", to_compact_string(&matrix.get("projects").unwrap()))
            .map_err(|e| format!("write error: {e}"))?;
        writeln!(
            f,
            "sharded_projects={}",
            to_compact_string(&matrix.get("sharded_projects").unwrap())
        )
        .map_err(|e| format!("write error: {e}"))?;
        writeln!(f, "c2lean_pin={}", matrix.get_str("c2lean_pin").unwrap_or(""))
            .map_err(|e| format!("write error: {e}"))?;
        writeln!(f, "dsl_hash={}", matrix.get_str("dsl_hash").unwrap_or(""))
            .map_err(|e| format!("write error: {e}"))?;
    } else {
        print!("{}", to_pretty_string(&matrix));
    }
    Ok(ExitCode::SUCCESS)
}

pub fn run_shard_from_args(args: &[String]) -> ExitCode {
    match run_shard_cli(args) {
        Ok(code) => code,
        Err(msg) => {
            eprintln!("error: {msg}");
            ExitCode::from(2)
        }
    }
}

/// Shared helper to read `lakefile.toml` as a parsed `TomlValue`.
pub fn load_lakefile(root: &Path) -> Result<TomlValue, String> {
    let text = fs::read_to_string(root.join("lakefile.toml"))
        .map_err(|e| format!("failed to read lakefile.toml: {e}"))?;
    parse_toml(&text)
}
