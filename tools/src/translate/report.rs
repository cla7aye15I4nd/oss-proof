//! Aggregate translation coverage and rank recurring diagnostics across real archive members.
//!
//! Pure-`std` Rust replacement for `scripts/translation_report.py`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use crate::common::detect_repo_root;
use crate::proof_driver::json::{to_pretty_string, JsonValue};

use super::batch::failure_group;
use super::shard::{load_lakefile, read_json};

fn markdown_cell(text: &str) -> String {
    text.replace('|', "&#124;").replace('\n', " ")
}

#[derive(Debug, Clone)]
pub struct MemberState {
    pub matched: bool,
    pub reference_sha256: String,
}

/// Parse a TSV file with header row into a list of column-name -> value maps (RFC 4180 aware).
pub fn read_tsv_dicts(path: &Path) -> Result<Vec<BTreeMap<String, String>>, String> {
    let text = fs::read_to_string(path)
        .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
    let rows = parse_tsv_records(&text);
    if rows.is_empty() {
        return Ok(Vec::new());
    }
    let header = &rows[0];
    let mut out = Vec::with_capacity(rows.len().saturating_sub(1));
    for row in &rows[1..] {
        if row.len() == 1 && row[0].is_empty() {
            continue;
        }
        let mut map = BTreeMap::new();
        for (i, col) in header.iter().enumerate() {
            let val = row.get(i).cloned().unwrap_or_default();
            map.insert(col.clone(), val);
        }
        out.push(map);
    }
    Ok(out)
}

pub fn parse_tsv_records(input: &str) -> Vec<Vec<String>> {
    let mut records = Vec::new();
    let mut row = Vec::new();
    let mut field = String::new();
    let mut in_quotes = false;
    let mut chars = input.chars().peekable();

    while let Some(ch) = chars.next() {
        if in_quotes {
            if ch == '"' {
                if chars.peek() == Some(&'"') {
                    chars.next();
                    field.push('"');
                } else {
                    in_quotes = false;
                }
            } else {
                field.push(ch);
            }
        } else {
            match ch {
                '"' if field.is_empty() => in_quotes = true,
                '\t' => {
                    row.push(std::mem::take(&mut field));
                }
                '\r' => {
                    if chars.peek() == Some(&'\n') {
                        chars.next();
                    }
                    row.push(std::mem::take(&mut field));
                    records.push(std::mem::take(&mut row));
                }
                '\n' => {
                    row.push(std::mem::take(&mut field));
                    records.push(std::mem::take(&mut row));
                }
                other => field.push(other),
            }
        }
    }
    if !field.is_empty() || !row.is_empty() {
        row.push(field);
        records.push(row);
    }
    records
}

pub fn write_tsv_row(cols: &[&str]) -> String {
    let mut out = String::new();
    for (i, col) in cols.iter().enumerate() {
        if i > 0 {
            out.push('\t');
        }
        if col.contains(['\t', '\n', '\r', '"']) {
            out.push('"');
            out.push_str(&col.replace('"', "\"\""));
            out.push('"');
        } else {
            out.push_str(col);
        }
    }
    out.push('\n');
    out
}

pub fn stable_members(
    rows: &[BTreeMap<String, String>],
    counterpart_rows: Option<&[BTreeMap<String, String>]>,
) -> (Option<BTreeMap<String, MemberState>>, Option<String>) {
    let mut paths_by_name: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut counterpart_ids_by_name: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

    for row in rows {
        let arch = row.get("archive").map(String::as_str).unwrap_or("");
        let name = Path::new(arch)
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or(arch)
            .to_string();
        paths_by_name.entry(name).or_default().insert(arch.to_string());
    }
    if let Some(crows) = counterpart_rows {
        for row in crows {
            let aid = row.get("archive_id").map(|s| s.trim()).unwrap_or("");
            if !aid.is_empty() {
                let name = Path::new(aid)
                    .file_name()
                    .and_then(|s| s.to_str())
                    .unwrap_or(aid)
                    .to_string();
                counterpart_ids_by_name
                    .entry(name)
                    .or_default()
                    .insert(aid.to_string());
            }
        }
    }

    let mut keys = Vec::with_capacity(rows.len());
    for row in rows {
        let canonical = row.get("canonical_key").map(|s| s.trim()).unwrap_or("");
        if !canonical.is_empty() {
            keys.push(format!("id:{canonical}"));
            continue;
        }
        let archive_id = row.get("archive_id").map(|s| s.trim()).unwrap_or("");
        let archive = if !archive_id.is_empty() {
            format!("id:{archive_id}")
        } else {
            let arch = row.get("archive").map(String::as_str).unwrap_or("");
            let name = Path::new(arch)
                .file_name()
                .and_then(|s| s.to_str())
                .unwrap_or(arch);
            if paths_by_name.get(name).map(BTreeSet::len).unwrap_or(0) != 1 {
                return (None, Some(format!("duplicate archive basename: {name}")));
            }
            let cand_ids = counterpart_ids_by_name.get(name);
            let cand_len = cand_ids.map(BTreeSet::len).unwrap_or(0);
            if cand_len > 1 {
                return (
                    None,
                    Some(format!("multiple archive_id values share basename: {name}")),
                );
            }
            if let Some(first) = cand_ids.and_then(|s| s.iter().next()) {
                format!("id:{first}")
            } else {
                format!("name:{name}")
            }
        };
        let member = row.get("member").map(String::as_str).unwrap_or("");
        keys.push(format!("{archive}::{member}"));
    }

    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    for k in &keys {
        *counts.entry(k.as_str()).or_insert(0) += 1;
    }
    if counts.values().any(|&c| c > 1) {
        return (None, Some("duplicate archive/member identity".to_string()));
    }

    let mut map = BTreeMap::new();
    for (k, row) in keys.into_iter().zip(rows.iter()) {
        map.insert(
            k,
            MemberState {
                matched: row.get("matched").map(String::as_str) == Some("True"),
                reference_sha256: row.get("reference_sha256").cloned().unwrap_or_default(),
            },
        );
    }
    (Some(map), None)
}

pub fn read_coverage(
    root: &Path,
    project: &str,
    engine: &str,
) -> Result<Option<Vec<BTreeMap<String, String>>>, String> {
    let path = root
        .join(format!("translation-metrics-{project}"))
        .join(engine)
        .join("coverage.tsv");
    if !path.is_file() {
        return Ok(None);
    }
    read_tsv_dicts(&path).map(Some)
}

struct ProjectSeen {
    objects: usize,
    matched: usize,
    c_objects: usize,
    c_matched: usize,
    needed_all: usize,
    needed_c: usize,
    members: Option<BTreeMap<String, MemberState>>,
    identity_error: Option<String>,
}

pub fn summarize(
    root: &Path,
    out: &Path,
    projects: &[String],
    previous: Option<&Path>,
) -> Result<(), String> {
    fs::create_dir_all(out)
        .map_err(|e| format!("failed to create {}: {e}", out.display()))?;

    let mut report: BTreeMap<String, JsonValue> = BTreeMap::new();
    let mut lines = vec!["# Roadmap translation coverage".to_string()];
    let mut seen_by_engine: BTreeMap<&str, BTreeMap<String, Option<ProjectSeen>>> = BTreeMap::new();

    for engine in ["frontend", "proof"] {
        let mut projects_seen: BTreeMap<String, Option<ProjectSeen>> = BTreeMap::new();
        let mut projects_json: BTreeMap<String, JsonValue> = BTreeMap::new();
        let mut groups: BTreeMap<(String, String), Vec<(String, String)>> = BTreeMap::new();
        let (mut total, mut matched, mut c_total, mut c_matched) = (0usize, 0usize, 0usize, 0usize);

        lines.extend([
            String::new(),
            format!("## {engine}"),
            String::new(),
            "| Project | All objects | C objects | Further matches to 90% (all / C) |".to_string(),
            "| --- | ---: | ---: | ---: |".to_string(),
        ]);

        for project in projects {
            let path = root
                .join(format!("translation-metrics-{project}"))
                .join(engine);
            let rows_opt = read_coverage(root, project, engine)?;
            let Some(rows) = rows_opt else {
                projects_seen.insert(project.clone(), None);
                projects_json.insert(project.clone(), JsonValue::Null);
                lines.push(format!("| {project} | inventory or run incomplete | — | — |"));
                continue;
            };
            let summary = read_json(&path.join("summary.json"))?;
            let passing_n = rows
                .iter()
                .filter(|r| r.get("matched").map(String::as_str) == Some("True"))
                .count();
            if rows.len() != summary.get_usize("total").unwrap_or(usize::MAX)
                || passing_n != summary.get_usize("matched").unwrap_or(usize::MAX)
            {
                return Err(format!("inconsistent coverage: {project}/{engine}"));
            }
            let c_rows: Vec<&BTreeMap<String, String>> = rows
                .iter()
                .filter(|r| r.get("source").map(|s| s.ends_with(".c")).unwrap_or(false))
                .collect();
            let hits = c_rows
                .iter()
                .filter(|r| r.get("matched").map(String::as_str) == Some("True"))
                .count();
            let needed_c = ((9 * c_rows.len() + 9) / 10).saturating_sub(hits);
            let needed_all = ((9 * rows.len() + 9) / 10).saturating_sub(passing_n);
            let (members, identity_error) = stable_members(&rows, None);

            let members_json = match &members {
                Some(m) => JsonValue::Object(
                    m.iter()
                        .map(|(k, v)| {
                            (
                                k.clone(),
                                JsonValue::obj([
                                    ("matched", JsonValue::Bool(v.matched)),
                                    ("reference_sha256", JsonValue::str(&v.reference_sha256)),
                                ]),
                            )
                        })
                        .collect(),
                ),
                None => JsonValue::Null,
            };

            projects_json.insert(
                project.clone(),
                JsonValue::obj([
                    ("objects", JsonValue::usize(rows.len())),
                    ("matched", JsonValue::usize(passing_n)),
                    ("c_objects", JsonValue::usize(c_rows.len())),
                    ("c_matched", JsonValue::usize(hits)),
                    ("needed_for_90_percent", JsonValue::usize(needed_all)),
                    ("c_needed_for_90_percent", JsonValue::usize(needed_c)),
                    ("members", members_json),
                    (
                        "member_identity_error",
                        identity_error
                            .as_ref()
                            .map(JsonValue::str)
                            .unwrap_or(JsonValue::Null),
                    ),
                ]),
            );
            projects_seen.insert(
                project.clone(),
                Some(ProjectSeen {
                    objects: rows.len(),
                    matched: passing_n,
                    c_objects: c_rows.len(),
                    c_matched: hits,
                    needed_all,
                    needed_c,
                    members,
                    identity_error,
                }),
            );

            total += rows.len();
            matched += passing_n;
            c_total += c_rows.len();
            c_matched += hits;
            lines.push(format!(
                "| {project} | {passing_n}/{} | {hits}/{} | {needed_all} / {needed_c} |",
                rows.len(),
                c_rows.len()
            ));

            for r in &rows {
                if r.get("matched").map(String::as_str) == Some("True") {
                    continue;
                }
                let src = r.get("source").map(String::as_str).unwrap_or("");
                let stage = if src.is_empty() || !src.ends_with(".c") {
                    "inventory"
                } else if r.get("generated").map(String::as_str) != Some("True") {
                    "generate"
                } else if r.get("elaborated").map(String::as_str) != Some("True") {
                    "elaborate"
                } else {
                    "compare"
                };
                let reason = failure_group(r.get("reason").map(String::as_str).unwrap_or(""));
                let member = r.get("member").cloned().unwrap_or_default();
                groups
                    .entry((stage.to_string(), reason))
                    .or_default()
                    .push((project.clone(), member));
            }
        }

        let _ = (&projects_seen,);
        lines.extend([
            String::new(),
            format!("Measured objects: {matched}/{total}. Measured C objects: {c_matched}/{c_total}."),
            String::new(),
            "| Stage | Diagnostic | Objects | Projects | Example |".to_string(),
            "| --- | --- | ---: | ---: | --- |".to_string(),
        ]);

        let mut grouped_vec: Vec<((String, String), Vec<(String, String)>)> =
            groups.into_iter().collect();
        grouped_vec.sort_by(|a, b| b.1.len().cmp(&a.1.len()).then_with(|| a.0.cmp(&b.0)));

        let mut ranking_json = Vec::new();
        for (idx, ((stage, reason), instances)) in grouped_vec.into_iter().enumerate() {
            let names: BTreeSet<String> = instances.iter().map(|(pr, _)| pr.clone()).collect();
            let examples: Vec<String> = instances
                .iter()
                .take(5)
                .map(|(pr, unit)| format!("{pr}/{unit}"))
                .collect();
            if idx < 15 {
                lines.push(format!(
                    "| {stage} | {} | {} | {} | {} |",
                    markdown_cell(&reason),
                    instances.len(),
                    names.len(),
                    markdown_cell(&examples[0])
                ));
            }
            ranking_json.push(JsonValue::obj([
                ("stage", JsonValue::str(stage)),
                ("diagnostic", JsonValue::str(reason)),
                ("members", JsonValue::usize(instances.len())),
                ("projects", JsonValue::arr(names.iter().map(JsonValue::str))),
                ("examples", JsonValue::arr(examples.iter().map(JsonValue::str))),
            ]));
        }

        report.insert(
            engine.to_string(),
            JsonValue::obj([
                ("projects", JsonValue::Object(projects_json)),
                ("measured_objects", JsonValue::usize(total)),
                ("matched_objects", JsonValue::usize(matched)),
                ("measured_c", JsonValue::usize(c_total)),
                ("matched_c", JsonValue::usize(c_matched)),
                ("diagnostics", JsonValue::Array(ranking_json)),
            ]),
        );
        seen_by_engine.insert(engine, projects_seen);
    }

    if let Some(prev_root) = previous {
        let mut comp_json: BTreeMap<String, JsonValue> = BTreeMap::new();
        lines.extend([
            String::new(),
            "## Change from previous metrics".to_string(),
            String::new(),
            "Members use archive_id when present, otherwise a unique archive basename, plus member name; absolute build paths are ignored. Duplicate archive basenames or duplicate archive/member identities are marked identity_ambiguous. Matching names alone do not establish identical source or build configuration. Reference object SHA-256 equality is reported separately. Added or removed members are separate from match transitions; missing project coverage is unmeasured.".to_string(),
        ]);

        for engine in ["frontend", "proof"] {
            let mut per_proj_json: BTreeMap<String, JsonValue> = BTreeMap::new();
            lines.extend([
                String::new(),
                format!("### {engine}"),
                String::new(),
                "| Project | Matched change | Newly matched | Regressed | Added | Removed | Status |"
                    .to_string(),
                "| --- | ---: | ---: | ---: | ---: | ---: | --- |".to_string(),
            ]);

            let seen_map = &seen_by_engine[engine];
            for project in projects {
                let current_opt = seen_map.get(project).and_then(|o| o.as_ref());
                let old_rows_opt = read_coverage(prev_root, project, engine)?;
                let (Some(current), Some(old_rows)) = (current_opt, old_rows_opt) else {
                    per_proj_json.insert(
                        project.clone(),
                        JsonValue::obj([("status", JsonValue::str("unmeasured"))]),
                    );
                    lines.push(format!("| {project} | — | — | — | — | — | unmeasured |"));
                    continue;
                };
                let _ = (current.objects, current.c_objects, current.c_matched, current.needed_all, current.needed_c);
                let current_rows = read_coverage(root, project, engine)?.unwrap_or_default();
                let (old_opt, old_err) = stable_members(&old_rows, Some(&current_rows));
                if old_err.is_some() || current.identity_error.is_some() {
                    let old_matched = old_rows
                        .iter()
                        .filter(|r| r.get("matched").map(String::as_str) == Some("True"))
                        .count() as i64;
                    let delta = current.matched as i64 - old_matched;
                    let reason = old_err
                        .or_else(|| current.identity_error.clone())
                        .unwrap_or_default();
                    per_proj_json.insert(
                        project.clone(),
                        JsonValue::obj([
                            ("status", JsonValue::str("identity_ambiguous")),
                            ("reason", JsonValue::str(reason)),
                            ("matched_delta", JsonValue::Int(delta)),
                        ]),
                    );
                    lines.push(format!(
                        "| {project} | — | — | — | — | — | identity_ambiguous |"
                    ));
                    continue;
                }
                let old = old_opt.unwrap();
                let new = current.members.as_ref().unwrap();
                let old_keys: BTreeSet<&String> = old.keys().collect();
                let new_keys: BTreeSet<&String> = new.keys().collect();
                let shared: Vec<&String> = old_keys.intersection(&new_keys).copied().collect();
                let mut gained: Vec<String> = shared
                    .iter()
                    .filter(|&&k| new[k].matched && !old[k].matched)
                    .map(|&k| k.clone())
                    .collect();
                gained.sort();
                let mut regressed: Vec<String> = shared
                    .iter()
                    .filter(|&&k| old[k].matched && !new[k].matched)
                    .map(|&k| k.clone())
                    .collect();
                regressed.sort();
                let same_bytes = shared
                    .iter()
                    .filter(|&&k| {
                        !old[k].reference_sha256.is_empty()
                            && old[k].reference_sha256 == new[k].reference_sha256
                    })
                    .count();
                let mut added: Vec<String> =
                    new_keys.difference(&old_keys).map(|&k| k.clone()).collect();
                added.sort();
                let mut removed: Vec<String> =
                    old_keys.difference(&new_keys).map(|&k| k.clone()).collect();
                removed.sort();

                let old_matched = old.values().filter(|v| v.matched).count() as i64;
                let delta = current.matched as i64 - old_matched;
                lines.push(format!(
                    "| {project} | {delta:+} | {} | {} | {} | {} | compared |",
                    gained.len(),
                    regressed.len(),
                    added.len(),
                    removed.len()
                ));
                per_proj_json.insert(
                    project.clone(),
                    JsonValue::obj([
                        ("status", JsonValue::str("compared")),
                        ("matched_delta", JsonValue::Int(delta)),
                        ("shared_members", JsonValue::usize(shared.len())),
                        ("same_reference_object_bytes", JsonValue::usize(same_bytes)),
                        (
                            "reference_bytes_comparable",
                            JsonValue::Bool(!shared.is_empty() && same_bytes == shared.len()),
                        ),
                        (
                            "upstream_and_configuration_identical",
                            JsonValue::str("not recorded in coverage metrics"),
                        ),
                        ("added_members", JsonValue::arr(added.iter().map(JsonValue::str))),
                        ("removed_members", JsonValue::arr(removed.iter().map(JsonValue::str))),
                        ("newly_matched", JsonValue::arr(gained.iter().map(JsonValue::str))),
                        ("regressed", JsonValue::arr(regressed.iter().map(JsonValue::str))),
                    ]),
                );
            }
            comp_json.insert(engine.to_string(), JsonValue::Object(per_proj_json));
        }
        report.insert("comparison".into(), JsonValue::Object(comp_json));
    }

    let mut md = lines.join("\n");
    md.push('\n');
    fs::write(out.join("coverage.md"), md)
        .map_err(|e| format!("failed to write coverage.md: {e}"))?;
    fs::write(
        out.join("coverage.json"),
        to_pretty_string(&JsonValue::Object(report)),
    )
    .map_err(|e| format!("failed to write coverage.json: {e}"))?;
    Ok(())
}

pub fn cmd_report(args: &[String]) -> Result<ExitCode, String> {
    let mut positional = Vec::new();
    let mut previous: Option<PathBuf> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                eprintln!(
                    "Usage: oss-proof translate report <metrics> <out> [--previous <DIR>]"
                );
                return Ok(ExitCode::SUCCESS);
            }
            "--previous" => {
                i += 1;
                previous = Some(PathBuf::from(
                    args.get(i).ok_or("--previous requires a directory")?,
                ));
            }
            other => {
                if let Some(v) = other.strip_prefix("--previous=") {
                    previous = Some(PathBuf::from(v));
                } else if other.starts_with('-') {
                    return Err(format!("unknown option `{other}`"));
                } else {
                    positional.push(other.to_string());
                }
            }
        }
        i += 1;
    }
    if positional.len() != 2 {
        return Err("expected <metrics> <out>".to_string());
    }
    let root = detect_repo_root(None)?;
    let cfg = load_lakefile(&root)?;
    let projects: Vec<String> = cfg
        .get_table("translation")
        .ok_or("missing [translation] in lakefile.toml")?
        .keys()
        .cloned()
        .collect();
    summarize(
        Path::new(&positional[0]),
        Path::new(&positional[1]),
        &projects,
        previous.as_deref(),
    )?;
    Ok(ExitCode::SUCCESS)
}
