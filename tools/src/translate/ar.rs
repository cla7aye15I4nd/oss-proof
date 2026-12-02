//! Pure-`std` GNU SVR4 and BSD `ar` archive parser, canonical archive-member
//! keys, and disambiguated `compile_commands.json` inventory builder.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Component, Path, PathBuf};

use crate::common::sha256::{sha256_bytes, sha256_file};
use crate::common::shlex;
use crate::proof_driver::json::{self, JsonValue};

use super::shard::extract_compiler_args_raw;

pub const AR_MAGIC: &[u8] = b"!<arch>\n";
const AR_HEADER_SIZE: usize = 60;

#[derive(Debug, Clone)]
pub struct ArchiveMember {
    #[allow(dead_code)]
    pub archive_relpath: String,
    pub member_name: String,
    pub occurrence_index: usize,
    pub canonical_key: String,
    pub size_bytes: usize,
    pub sha256: String,
    pub data: Vec<u8>,
}

/// Match Python's `path_str.replace("\\", "/").lstrip("./")` exactly!
pub fn normalize_relpath_py(path_str: &str) -> String {
    path_str
        .replace('\\', "/")
        .trim_start_matches(['.', '/'])
        .to_string()
}

pub fn canonical_member_key(
    archive_relpath: &str,
    member_name: &str,
    occurrence_index: usize,
    total_occurrences: usize,
) -> String {
    let arch = normalize_relpath_py(archive_relpath);
    let mem = normalize_relpath_py(member_name);
    if total_occurrences > 1 {
        format!("{arch}::{mem}#{occurrence_index}")
    } else {
        format!("{arch}::{mem}")
    }
}

pub fn parse_ar_archive(
    archive_path: &Path,
    archive_relpath: Option<&str>,
    include_data: bool,
) -> Result<Vec<ArchiveMember>, String> {
    let raw = fs::read(archive_path)
        .map_err(|e| format!("failed to read {}: {e}", archive_path.display()))?;
    if !raw.starts_with(AR_MAGIC) {
        return Err(format!(
            "not a valid ar archive (missing magic): {}",
            archive_path.display()
        ));
    }

    let fallback_name = archive_path
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("archive.a");
    let rel = archive_relpath.unwrap_or(fallback_name);

    let mut pos = AR_MAGIC.len();
    let n = raw.len();
    let mut gnu_strtab: Vec<u8> = Vec::new();
    let mut parsed_raw: Vec<(String, Vec<u8>)> = Vec::new();

    while pos + AR_HEADER_SIZE <= n {
        let hdr = &raw[pos..pos + AR_HEADER_SIZE];
        if &hdr[58..60] != b"`\n" {
            return Err(format!(
                "corrupt ar member header at offset {pos} in {}",
                archive_path.display()
            ));
        }
        let name_field = String::from_utf8_lossy(&hdr[0..16])
            .trim_end_matches(' ')
            .to_string();
        let size_str = String::from_utf8_lossy(&hdr[48..58]).trim().to_string();
        let size: usize = size_str.parse().map_err(|_| {
            format!(
                "invalid member size `{size_str}` at offset {pos} in {}",
                archive_path.display()
            )
        })?;
        let data_start = pos + AR_HEADER_SIZE;
        let data_end = data_start
            .checked_add(size)
            .ok_or_else(|| "ar member size overflow".to_string())?;
        if data_end > n {
            return Err(format!(
                "truncated ar member `{name_field}` in {}",
                archive_path.display()
            ));
        }
        let mut payload = &raw[data_start..data_end];
        pos = data_end + (size & 1);

        if name_field == "/" || name_field == "/SYM64/" {
            continue;
        }
        if name_field == "//" {
            gnu_strtab = payload.to_vec();
            continue;
        }

        let member_name = if let Some(ext_len_str) = name_field.strip_prefix("#1/") {
            let ext_len: usize = ext_len_str
                .parse()
                .map_err(|_| format!("invalid BSD extended name len `{name_field}`"))?;
            if ext_len > payload.len() {
                return Err(format!(
                    "truncated BSD extended name in {}",
                    archive_path.display()
                ));
            }
            let name_bytes = &payload[..ext_len];
            let trimmed_end = name_bytes
                .iter()
                .rposition(|&b| b != 0)
                .map(|i| i + 1)
                .unwrap_or(0);
            payload = &payload[ext_len..];
            String::from_utf8_lossy(&name_bytes[..trimmed_end]).into_owned()
        } else if let Some(off_str) = name_field.strip_prefix('/') {
            if !off_str.is_empty() && off_str.bytes().all(|b| b.is_ascii_digit()) {
                let off: usize = off_str
                    .parse()
                    .map_err(|_| format!("invalid GNU strtab offset `{name_field}`"))?;
                if off > gnu_strtab.len() {
                    return Err(format!(
                        "GNU strtab offset {off} out of bounds in {}",
                        archive_path.display()
                    ));
                }
                let slice = &gnu_strtab[off..];
                let end_slash = slice.windows(2).position(|w| w == b"/\n");
                let end_nl = slice.iter().position(|&b| b == b'\n');
                let raw_name = match (end_slash, end_nl) {
                    (Some(es), Some(en)) if es < en => &slice[..es],
                    (Some(es), None) => &slice[..es],
                    (_, Some(en)) => {
                        let s = &slice[..en];
                        s.strip_suffix(b"/").unwrap_or(s)
                    }
                    (None, None) => {
                        let mut end = slice.len();
                        while end > 0 && matches!(slice[end - 1], b'/' | 0) {
                            end -= 1;
                        }
                        &slice[..end]
                    }
                };
                String::from_utf8_lossy(raw_name).into_owned()
            } else {
                name_field.trim_end_matches('/').to_string()
            }
        } else {
            name_field.trim_end_matches('/').to_string()
        };

        if member_name.starts_with("__.SYMDEF") {
            continue;
        }
        parsed_raw.push((member_name, payload.to_vec()));
    }

    let mut totals: BTreeMap<String, usize> = BTreeMap::new();
    for (name, _) in &parsed_raw {
        *totals.entry(name.clone()).or_insert(0) += 1;
    }
    let mut seen: BTreeMap<String, usize> = BTreeMap::new();
    let mut members = Vec::with_capacity(parsed_raw.len());
    for (name, payload) in parsed_raw {
        let occ = *seen.entry(name.clone()).or_insert(0);
        *seen.get_mut(&name).unwrap() += 1;
        let tot = totals[&name];
        let ckey = canonical_member_key(rel, &name, occ, tot);
        let size_bytes = payload.len();
        let sha = sha256_bytes(&payload);
        members.push(ArchiveMember {
            archive_relpath: normalize_relpath_py(rel),
            member_name: normalize_relpath_py(&name),
            occurrence_index: occ,
            canonical_key: ckey,
            size_bytes,
            sha256: sha,
            data: if include_data { payload } else { Vec::new() },
        });
    }
    Ok(members)
}

pub fn resolve_path(p: &Path) -> PathBuf {
    fs::canonicalize(p).unwrap_or_else(|_| lexical_abs(p))
}

pub fn lexical_abs(p: &Path) -> PathBuf {
    let base = if p.is_absolute() {
        PathBuf::new()
    } else {
        std::env::current_dir().unwrap_or_else(|_| PathBuf::from("/"))
    };
    let mut out = PathBuf::new();
    for comp in base.join(p).components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            other => out.push(other.as_os_str()),
        }
    }
    out
}

fn common_path(paths: &[PathBuf]) -> PathBuf {
    if paths.is_empty() {
        return PathBuf::new();
    }
    let first: Vec<Component<'_>> = paths[0].components().collect();
    let mut len = first.len();
    for p in &paths[1..] {
        let comps: Vec<Component<'_>> = p.components().collect();
        let mut k = 0;
        while k < len && k < comps.len() && first[k] == comps[k] {
            k += 1;
        }
        len = k;
    }
    let mut out = PathBuf::new();
    for c in &first[..len] {
        out.push(c.as_os_str());
    }
    out
}

pub fn archive_relpaths(
    archives: &[PathBuf],
    source: Option<&Path>,
    build_dir: Option<&Path>,
) -> Result<BTreeMap<PathBuf, String>, String> {
    let mut roots: Vec<(&str, PathBuf)> = Vec::new();
    if let Some(s) = source {
        roots.push(("source", resolve_path(s)));
    }
    if let Some(b) = build_dir {
        roots.push(("build", resolve_path(b)));
    }
    let resolved: Vec<PathBuf> = archives.iter().map(|p| resolve_path(p)).collect();
    let external_parents: Vec<PathBuf> = resolved
        .iter()
        .filter(|p| !roots.iter().any(|(_, r)| p.starts_with(r)))
        .filter_map(|p| p.parent().map(Path::to_path_buf))
        .collect();
    if !external_parents.is_empty() {
        roots.push(("external", common_path(&external_parents)));
    }

    let mut result: BTreeMap<PathBuf, String> = BTreeMap::new();
    let mut uniq_vals = std::collections::BTreeSet::new();
    for (orig, res) in archives.iter().zip(resolved.iter()) {
        let mut matched = None;
        for (prefix, root) in &roots {
            if let Ok(rel) = res.strip_prefix(root) {
                let joined = Path::new(prefix).join(rel);
                matched = Some(normalize_relpath_py(&joined.to_string_lossy()));
                break;
            }
        }
        let val = matched.unwrap_or_else(|| {
            res.file_name()
                .and_then(|s| s.to_str())
                .unwrap_or("archive.a")
                .to_string()
        });
        uniq_vals.insert(val.clone());
        result.insert(orig.clone(), val);
    }
    if uniq_vals.len() != archives.len() {
        return Err("two archives resolved to the same logical relative path".to_string());
    }
    Ok(result)
}

#[derive(Debug, Clone)]
pub struct CompileCmdEntry {
    pub obj: PathBuf,
    pub src: String,
    pub cwd: String,
    pub argv: Vec<String>,
}

pub fn load_compile_commands(
    database: &Path,
) -> Result<BTreeMap<String, Vec<CompileCmdEntry>>, String> {
    let text = fs::read_to_string(database)
        .map_err(|e| format!("failed to read {}: {e}", database.display()))?;
    let val = json::parse(&text)?;
    let arr = val
        .as_array()
        .ok_or_else(|| format!("{} is not a JSON array", database.display()))?;

    let mut result: BTreeMap<String, Vec<CompileCmdEntry>> = BTreeMap::new();
    for entry in arr {
        let Some(dir_str) = entry.get_str("directory") else {
            continue;
        };
        let Some(file_str) = entry.get_str("file") else {
            continue;
        };
        let cwd = Path::new(dir_str);
        let src = resolve_path(&cwd.join(file_str));
        let argv: Vec<String> = if let Some(a) = entry.get_array("arguments") {
            a.iter()
                .filter_map(|v| v.as_str().map(String::from))
                .collect()
        } else if let Some(cmd_str) = entry.get_str("command") {
            shlex::split(cmd_str)?
        } else {
            continue;
        };
        if !argv.iter().any(|a| a == "-c") {
            continue;
        }
        let output = if let Some(idx) = argv.iter().position(|a| a == "-o") {
            argv.get(idx + 1).cloned().unwrap_or_default()
        } else if let Some(joined) = argv
            .iter()
            .find(|a| a.starts_with("-o") && a.ends_with(".o") && a.len() > 2)
        {
            joined[2..].to_string()
        } else if let Some(out_s) = entry.get_str("output") {
            out_s.to_string()
        } else {
            src.with_extension("o")
                .file_name()
                .and_then(|s| s.to_str())
                .unwrap_or("out.o")
                .to_string()
        };
        let obj = resolve_path(&cwd.join(&output));
        let basename = obj
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("")
            .to_string();
        result.entry(basename).or_default().push(CompileCmdEntry {
            obj,
            src: src.to_string_lossy().into_owned(),
            cwd: dir_str.to_string(),
            argv,
        });
    }
    Ok(result)
}

fn common_dir_prefix_len(a: &Path, b: &Path) -> usize {
    a.components()
        .zip(b.components())
        .take_while(|(x, y)| x == y)
        .count()
}

pub fn build_disambiguated_inventory(
    archives: &[PathBuf],
    database: &Path,
    source: &Path,
    snapshot_dir: Option<&Path>,
    project: Option<&str>,
) -> Result<JsonValue, String> {
    let source_res = resolve_path(source);
    let db_res = resolve_path(database);
    let build_dir = db_res
        .parent()
        .ok_or_else(|| "database path has no parent directory".to_string())?
        .to_path_buf();
    let entries = load_compile_commands(&db_res)?;
    let rel_map = archive_relpaths(archives, Some(&source_res), Some(&build_dir))?;

    let mut obj_sha_cache: BTreeMap<PathBuf, Option<String>> = BTreeMap::new();
    let mut get_obj_sha = |obj_path: &Path| -> Option<String> {
        if let Some(cached) = obj_sha_cache.get(obj_path) {
            return cached.clone();
        }
        let val = if obj_path.is_file() {
            sha256_file(obj_path).ok()
        } else {
            None
        };
        obj_sha_cache.insert(obj_path.to_path_buf(), val.clone());
        val
    };

    let mut units: Vec<JsonValue> = Vec::new();
    let mut archive_hashes: BTreeMap<String, JsonValue> = BTreeMap::new();

    for (lib_idx, archive) in archives.iter().enumerate() {
        let arch_res = resolve_path(archive);
        let arch_sha = sha256_file(&arch_res)
            .map_err(|e| format!("failed to hash {}: {e}", arch_res.display()))?;
        archive_hashes.insert(
            arch_res.to_string_lossy().into_owned(),
            JsonValue::str(arch_sha),
        );
        let arch_rel = &rel_map[archive];
        let members = parse_ar_archive(&arch_res, Some(arch_rel), snapshot_dir.is_some())?;
        if members.is_empty() {
            return Err(format!("empty archive: {}", archive.display()));
        }

        for mem in members {
            let key = format!("{lib_idx:02}-{:05}", units.len());
            let mut row: BTreeMap<String, JsonValue> = BTreeMap::new();
            row.insert("key".into(), JsonValue::str(&key));
            row.insert("canonical_key".into(), JsonValue::str(&mem.canonical_key));
            row.insert(
                "archive".into(),
                JsonValue::str(arch_res.to_string_lossy().into_owned()),
            );
            row.insert("archive_id".into(), JsonValue::str(arch_rel));
            row.insert("member".into(), JsonValue::str(&mem.member_name));
            row.insert(
                "occurrence_index".into(),
                JsonValue::usize(mem.occurrence_index),
            );
            row.insert("object_size_bytes".into(), JsonValue::usize(mem.size_bytes));
            row.insert("reference_sha256".into(), JsonValue::str(&mem.sha256));

            if let Some(snap_root) = snapshot_dir {
                let snap_subdir = snap_root.join(lib_idx.to_string());
                fs::create_dir_all(&snap_subdir)
                    .map_err(|e| format!("failed to create {}: {e}", snap_subdir.display()))?;
                let base_name = Path::new(&mem.member_name)
                    .file_name()
                    .and_then(|s| s.to_str())
                    .unwrap_or("member.o");
                let safe_stem: String = base_name
                    .chars()
                    .map(|c| {
                        if c.is_ascii_alphanumeric() || matches!(c, '.' | '_' | '-') {
                            c
                        } else {
                            '_'
                        }
                    })
                    .collect();
                let snap_path = snap_subdir.join(format!("{safe_stem}.{}.o", &mem.sha256[..12]));
                fs::write(&snap_path, &mem.data)
                    .map_err(|e| format!("failed to write snapshot {}: {e}", snap_path.display()))?;
                let snap_rel = snap_path
                    .strip_prefix(snap_root.parent().unwrap_or(snap_root))
                    .unwrap_or(&snap_path);
                row.insert(
                    "snapshot".into(),
                    JsonValue::str(snap_rel.to_string_lossy().into_owned()),
                );
            }

            let basename = Path::new(&mem.member_name)
                .file_name()
                .and_then(|s| s.to_str())
                .unwrap_or("");
            let candidates = entries.get(basename).map(Vec::as_slice).unwrap_or(&[]);
            let mut matches: Vec<&CompileCmdEntry> = candidates
                .iter()
                .filter(|e| get_obj_sha(&e.obj).as_deref() == Some(mem.sha256.as_str()))
                .collect();

            // Deduplicate identical compilations (e.g., libtool `.libs/foo.o` and `foo.o`)
            if matches.len() > 1 {
                let mut dedup: BTreeMap<String, &CompileCmdEntry> = BTreeMap::new();
                for e in matches {
                    let sig = match extract_compiler_args_raw(&e.src, &e.cwd, &e.argv) {
                        Ok((cc, flags, inp)) => {
                            format!("{}\0{}\0{}\0{}\0{}", e.src, e.cwd, cc, flags.join("\0"), inp)
                        }
                        Err(_) => format!("{}\0{}\0{}", e.src, e.cwd, e.argv.join("\0")),
                    };
                    dedup.insert(sig, e);
                }
                matches = dedup.into_values().collect();
            }

            // Disambiguate by member path suffix when member carries subdirectories
            if matches.len() > 1 && mem.member_name.contains('/') {
                let suffix = format!("/{}", mem.member_name.trim_start_matches('/'));
                let narrowed: Vec<&CompileCmdEntry> = matches
                    .iter()
                    .copied()
                    .filter(|e| normalize_relpath_py(&e.obj.to_string_lossy()).ends_with(&suffix))
                    .collect();
                if narrowed.len() == 1 {
                    matches = narrowed;
                }
            }

            // Prefer strictly closest path to archive when distinct sources produced identical stub bytes
            if matches.len() > 1 {
                if let Some(arch_parent) = arch_res.parent() {
                    let scored: Vec<(usize, &CompileCmdEntry)> = matches
                        .iter()
                        .copied()
                        .map(|e| {
                            let sc = e
                                .obj
                                .parent()
                                .map(|p| common_dir_prefix_len(arch_parent, p))
                                .unwrap_or(0);
                            (sc, e)
                        })
                        .collect();
                    let best_score = scored.iter().map(|(s, _)| *s).max().unwrap_or(0);
                    let best: Vec<&CompileCmdEntry> = scored
                        .into_iter()
                        .filter(|(s, _)| *s == best_score)
                        .map(|(_, e)| e)
                        .collect();
                    if best.len() == 1 {
                        matches = best;
                    }
                }
            }

            if matches.len() != 1 {
                let issue = if !matches.is_empty() {
                    "ambiguous compile command"
                } else {
                    "no matching built object in database"
                };
                row.insert("issue".into(), JsonValue::str(issue));
                units.push(JsonValue::Object(row));
                continue;
            }

            let chosen = matches[0];
            let src_path = Path::new(&chosen.src);
            let src_size = fs::metadata(src_path)
                .map(|m| m.len() as usize)
                .unwrap_or(mem.size_bytes);
            row.insert("file".into(), JsonValue::str(&chosen.src));
            row.insert("cwd".into(), JsonValue::str(&chosen.cwd));
            row.insert(
                "command".into(),
                JsonValue::arr(chosen.argv.iter().map(JsonValue::str)),
            );
            row.insert("source_size_bytes".into(), JsonValue::usize(src_size));

            if let Ok(rel_src) = src_path.strip_prefix(&source_res) {
                row.insert(
                    "unit".into(),
                    JsonValue::str(normalize_relpath_py(&rel_src.to_string_lossy())),
                );
            } else if let Ok(rel_bld) = src_path.strip_prefix(&build_dir) {
                let joined = Path::new("generated").join(rel_bld);
                row.insert(
                    "unit".into(),
                    JsonValue::str(normalize_relpath_py(&joined.to_string_lossy())),
                );
            } else {
                row.insert(
                    "issue".into(),
                    JsonValue::str("source outside source and build trees"),
                );
            }

            let ext = src_path
                .extension()
                .and_then(|s| s.to_str())
                .map(|e| format!(".{e}"))
                .unwrap_or_default();
            if ext != ".c" {
                row.insert(
                    "issue".into(),
                    JsonValue::str(format!("unsupported source language ({ext})")),
                );
            }
            units.push(JsonValue::Object(row));
        }
    }

    let mut build_meta: BTreeMap<String, JsonValue> = BTreeMap::new();
    build_meta.insert(
        "source".into(),
        JsonValue::str(source_res.to_string_lossy().into_owned()),
    );
    build_meta.insert(
        "database".into(),
        JsonValue::str(db_res.to_string_lossy().into_owned()),
    );
    build_meta.insert(
        "archives".into(),
        JsonValue::arr(
            archives
                .iter()
                .map(|p| JsonValue::str(resolve_path(p).to_string_lossy().into_owned())),
        ),
    );
    if let Some(proj) = project {
        build_meta.insert("project".into(), JsonValue::str(proj));
    }

    Ok(JsonValue::obj([
        ("build", JsonValue::Object(build_meta)),
        ("units", JsonValue::Array(units)),
        ("archive_sha256", JsonValue::Object(archive_hashes)),
    ]))
}
