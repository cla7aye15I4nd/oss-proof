//! `symbol-audit` — Unified ELF Export Symbol & External Libc Import Coverage Audit.
//!
//! Zero external crates (`std`-only). Audits Lean projects and/or compiled ELF archives/objects
//! against Lean contracts, `lean/framework/Machine/Libc.lean`, and
//! `tools/symbol-audit/symbol_exclusions.json`.

mod audit;
mod elf;
mod json;
mod lean;

#[cfg(test)]
mod tests;

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Mutex;
use std::thread;

use audit::{
    audit_archive_standalone, audit_project, discover_projects, preview_list, resolve_project_name,
    ExclusionsManifest, ProjectAuditResult,
};
use json::{to_pretty_string, JsonValue};
use lean::{parse_lakefile, parse_libc_model};

const LIBC_MODEL_REL: &str = "lean/framework/Machine/Libc.lean";
const LAKEFILE_REL: &str = "lakefile.toml";
const DEFAULT_EXCLUSIONS_REL: &str = "tools/symbol-audit/symbol_exclusions.json";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum OutputFormat {
    Terminal,
    Json,
    Markdown,
}

#[derive(Debug, Default)]
struct CliArgs {
    projects: Vec<String>,
    all: bool,
    archives: Vec<PathBuf>,
    strict: bool,
    format: Option<OutputFormat>,
    exclusions: Option<PathBuf>,
    root: Option<PathBuf>,
    no_elf: bool,
    jobs: Option<usize>,
    help: bool,
}

fn print_usage() {
    eprintln!(
        "\
Usage: symbol-audit [OPTIONS]

Audit ELF exported symbols and external libc imports against Lean contracts
and the canonical libc model in lean/framework/Machine/Libc.lean.

Options:
  --all                 Audit all projects under lean/projects/
  --project <NAME>      Audit a specific project (repeatable; case-insensitive)
  --archive <PATH>      Inspect explicit ELF archive (.a) or object (.o/.so) (repeatable)
  --strict              Exit non-zero on unaccounted exports, orphan contracts,
                        unmodeled external imports, or empty exclusion reasons
  --json                Output structured JSON report
  --markdown            Output GitHub-flavored Markdown report
  --exclusions <PATH>   Path to exclusions JSON manifest
                        (default: <root>/{DEFAULT_EXCLUSIONS_REL})
  --root <PATH>         Repository root directory (default: auto-detected)
  --no-elf              Force static-Lean fallback mode even if build/ archives exist
  --jobs <N>            Worker thread count for --all (default: up to 4)
  -h, --help            Show this help message"
    );
}

fn parse_args(args: &[String]) -> Result<CliArgs, String> {
    let mut cli = CliArgs::default();
    let mut i = 0;
    while i < args.len() {
        let arg = &args[i];
        match arg.as_str() {
            "-h" | "--help" => {
                cli.help = true;
                return Ok(cli);
            }
            "--all" => cli.all = true,
            "--strict" => cli.strict = true,
            "--no-elf" => cli.no_elf = true,
            "--json" => {
                if cli.format.is_some() {
                    return Err("--json and --markdown are mutually exclusive".to_string());
                }
                cli.format = Some(OutputFormat::Json);
            }
            "--markdown" => {
                if cli.format.is_some() {
                    return Err("--json and --markdown are mutually exclusive".to_string());
                }
                cli.format = Some(OutputFormat::Markdown);
            }
            "--project" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "--project requires a project name".to_string())?;
                cli.projects.push(val.clone());
            }
            "--archive" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "--archive requires a path".to_string())?;
                cli.archives.push(PathBuf::from(val));
            }
            "--exclusions" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "--exclusions requires a path".to_string())?;
                cli.exclusions = Some(PathBuf::from(val));
            }
            "--root" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "--root requires a directory path".to_string())?;
                cli.root = Some(PathBuf::from(val));
            }
            "--jobs" => {
                i += 1;
                let val = args
                    .get(i)
                    .ok_or_else(|| "--jobs requires a positive integer".to_string())?;
                let n: usize = val
                    .parse()
                    .map_err(|_| format!("invalid --jobs value `{}`", val))?;
                if n == 0 {
                    return Err("--jobs must be >= 1".to_string());
                }
                cli.jobs = Some(n);
            }
            other => {
                if let Some(val) = other.strip_prefix("--project=") {
                    cli.projects.push(val.to_string());
                } else if let Some(val) = other.strip_prefix("--archive=") {
                    cli.archives.push(PathBuf::from(val));
                } else if let Some(val) = other.strip_prefix("--exclusions=") {
                    cli.exclusions = Some(PathBuf::from(val));
                } else if let Some(val) = other.strip_prefix("--root=") {
                    cli.root = Some(PathBuf::from(val));
                } else if let Some(val) = other.strip_prefix("--jobs=") {
                    let n: usize = val
                        .parse()
                        .map_err(|_| format!("invalid --jobs value `{}`", val))?;
                    if n == 0 {
                        return Err("--jobs must be >= 1".to_string());
                    }
                    cli.jobs = Some(n);
                } else {
                    return Err(format!("unknown argument `{}` (try --help)", other));
                }
            }
        }
        i += 1;
    }

    if !cli.all && cli.projects.is_empty() && cli.archives.is_empty() {
        return Err("specify --all, --project <NAME>, and/or --archive <PATH>".to_string());
    }
    if !cli.archives.is_empty() && cli.all {
        return Err("--archive cannot be combined with --all".to_string());
    }
    if !cli.archives.is_empty() && cli.projects.len() > 1 {
        return Err("--archive can only be paired with a single --project".to_string());
    }
    Ok(cli)
}

fn find_repo_root_from(start: &Path) -> Option<PathBuf> {
    let mut cur = Some(start);
    while let Some(dir) = cur {
        if dir.join(LIBC_MODEL_REL).is_file() && dir.join(LAKEFILE_REL).is_file() {
            return Some(dir.to_path_buf());
        }
        cur = dir.parent();
    }
    None
}

fn detect_repo_root(explicit: Option<&Path>) -> Result<PathBuf, String> {
    if let Some(p) = explicit {
        return p
            .canonicalize()
            .map_err(|e| format!("invalid --root {}: {}", p.display(), e));
    }
    if let Ok(cwd) = env::current_dir() {
        if let Some(root) = find_repo_root_from(&cwd) {
            return Ok(root);
        }
    }
    if let Ok(exe) = env::current_exe() {
        if let Some(root) = find_repo_root_from(&exe) {
            return Ok(root);
        }
    }
    if let Some(manifest_dir) = option_env!("CARGO_MANIFEST_DIR") {
        if let Some(root) = find_repo_root_from(Path::new(manifest_dir)) {
            return Ok(root);
        }
    }
    Err(format!(
        "could not auto-detect oss-proof repository root (expected {}); pass --root <PATH>",
        LIBC_MODEL_REL
    ))
}

// ---------------------------------------------------------------------------
// Output formatters
// ---------------------------------------------------------------------------

fn format_terminal(results: &[ProjectAuditResult], libc_model: &BTreeSet<String>) -> String {
    let headers = [
        "Project",
        "Status",
        "Source",
        "Funcs",
        "Contracted",
        "Objs",
        "Excluded",
        "Unacct",
        "Orphans",
        "Imports",
        "Libc",
        "CRT",
        "Unmod",
        "Result",
    ];
    let mut rows: Vec<[String; 14]> = Vec::with_capacity(results.len());
    for r in results {
        rows.push([
            r.project.clone(),
            r.status_label(),
            if r.source == "elf" { "ELF" } else { "Lean" }.to_string(),
            r.exported_funcs.len().to_string(),
            r.contracted_public.len().to_string(),
            r.exported_objects.len().to_string(),
            r.excluded_exports.len().to_string(),
            r.unaccounted_exports.len().to_string(),
            r.orphan_contracts.len().to_string(),
            r.external_imports.len().to_string(),
            r.modeled_imports.len().to_string(),
            r.runtime_imports.len().to_string(),
            r.unmodeled_imports.len().to_string(),
            r.result_badge().to_string(),
        ]);
    }

    let mut widths = [0usize; 14];
    for (idx, h) in headers.iter().enumerate() {
        widths[idx] = h.len();
    }
    for row in &rows {
        for (idx, col) in row.iter().enumerate() {
            widths[idx] = widths[idx].max(col.len());
        }
    }

    let is_numeric = |idx: usize| (3..=12).contains(&idx);
    let fmt_row = |cols: &[&str; 14]| -> String {
        let mut parts = Vec::with_capacity(14);
        for (idx, col) in cols.iter().enumerate() {
            if is_numeric(idx) {
                parts.push(format!("{:>width$}", col, width = widths[idx]));
            } else {
                parts.push(format!("{:<width$}", col, width = widths[idx]));
            }
        }
        parts.join("  ")
    };

    let mut lines = vec![
        format!(
            "ELF Export Symbol & External Libc Import Audit ({} symbols modeled in Machine/Libc.lean)",
            libc_model.len()
        ),
        String::new(),
        fmt_row(&headers),
        widths
            .iter()
            .map(|&w| "-".repeat(w))
            .collect::<Vec<_>>()
            .join("  "),
    ];
    for row in &rows {
        let refs: [&str; 14] = std::array::from_fn(|i| row[i].as_str());
        lines.push(fmt_row(&refs));
    }

    let mut details = Vec::new();
    for r in results {
        let mut notes = Vec::new();
        if !r.archives.is_empty() {
            notes.push(format!("  ELF archive(s): {}", r.archives.join(", ")));
        }
        if !r.invalid_exclusions.is_empty() {
            notes.push(format!(
                "  [ERROR] Invalid/empty exclusion reasons: {}",
                r.invalid_exclusions.join(", ")
            ));
        }
        if !r.orphan_contracts.is_empty() {
            notes.push(format!(
                "  [ERROR] Orphan contracts ({}): {}",
                r.orphan_contracts.len(),
                r.orphan_contracts.join(", ")
            ));
        }
        if !r.unaccounted_funcs.is_empty() {
            notes.push(format!(
                "  [GAP] Unaccounted FUNC exports ({}): {}",
                r.unaccounted_funcs.len(),
                preview_list(&r.unaccounted_funcs, 15)
            ));
        }
        if !r.unaccounted_objects.is_empty() {
            notes.push(format!(
                "  [GAP] Unaccounted OBJECT exports ({}): {}",
                r.unaccounted_objects.len(),
                preview_list(&r.unaccounted_objects, 15)
            ));
        }
        if !r.unmodeled_imports.is_empty() {
            let proj_local: BTreeSet<&str> = r
                .project_external_modeled
                .iter()
                .map(String::as_str)
                .collect();
            let labeled: Vec<String> = r
                .unmodeled_imports
                .iter()
                .map(|s| {
                    if proj_local.contains(s.as_str()) {
                        format!("{} (project External)", s)
                    } else {
                        s.clone()
                    }
                })
                .collect();
            notes.push(format!(
                "  [IMPORT] Unmodeled in Machine/Libc.lean ({}): {}",
                r.unmodeled_imports.len(),
                labeled.join(", ")
            ));
        }
        if !notes.is_empty() {
            details.push(format!(
                "\n{} ({}, {}):",
                r.project,
                r.status_label(),
                r.result_badge()
            ));
            details.extend(notes);
        }
    }
    lines.extend(details);

    let failed: Vec<&str> = results
        .iter()
        .filter(|r| !r.passed())
        .map(|r| r.project.as_str())
        .collect();
    lines.push(String::new());
    if failed.is_empty() {
        lines.push(format!(
            "Summary: {} audited, {} passing",
            results.len(),
            results.len()
        ));
    } else {
        lines.push(format!(
            "Summary: {} audited, {} passing, {} failing ({})",
            results.len(),
            results.len() - failed.len(),
            failed.len(),
            failed.join(", ")
        ));
    }
    lines.join("\n")
}

fn format_markdown(results: &[ProjectAuditResult], libc_model: &BTreeSet<String>) -> String {
    let libc_list: Vec<&str> = libc_model.iter().map(String::as_str).collect();
    let mut lines = vec![
        "# ELF Export Symbol & External Libc Import Coverage Audit".to_string(),
        String::new(),
        format!(
            "Canonical framework libc model (`{}`): **{}** symbols (`{}`).",
            LIBC_MODEL_REL,
            libc_model.len(),
            libc_list.join("`, `")
        ),
        String::new(),
        "| Project | Status | Source | Funcs | Contracted | Objs | Excluded | Unaccounted | Orphans | Imports | Libc | CRT | Unmodeled | Result |"
            .to_string(),
        "| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |"
            .to_string(),
    ];

    for r in results {
        lines.push(format!(
            "| {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | {} | **{}** |",
            r.project,
            r.status_label(),
            if r.source == "elf" { "ELF" } else { "Lean" },
            r.exported_funcs.len(),
            r.contracted_public.len(),
            r.exported_objects.len(),
            r.excluded_exports.len(),
            r.unaccounted_exports.len(),
            r.orphan_contracts.len(),
            r.external_imports.len(),
            r.modeled_imports.len(),
            r.runtime_imports.len(),
            r.unmodeled_imports.len(),
            r.result_badge(),
        ));
    }

    for r in results {
        let mut notes = Vec::new();
        if !r.archives.is_empty() {
            notes.push(format!("- **ELF archive(s):** `{}`", r.archives.join("`, `")));
        }
        if !r.invalid_exclusions.is_empty() {
            notes.push(format!(
                "- **Invalid/empty exclusions:** `{}`",
                r.invalid_exclusions.join("`, `")
            ));
        }
        if !r.orphan_contracts.is_empty() {
            notes.push(format!(
                "- **Orphan contracts ({}):** `{}`",
                r.orphan_contracts.len(),
                r.orphan_contracts.join("`, `")
            ));
        }
        if !r.unaccounted_exports.is_empty() {
            let preview: Vec<&str> = r
                .unaccounted_exports
                .iter()
                .take(20)
                .map(String::as_str)
                .collect();
            let more = if r.unaccounted_exports.len() > 20 {
                format!(" (+{} more)", r.unaccounted_exports.len() - 20)
            } else {
                String::new()
            };
            notes.push(format!(
                "- **Unaccounted exports ({}):** `{}`{}",
                r.unaccounted_exports.len(),
                preview.join("`, `"),
                more
            ));
        }
        if !r.unmodeled_imports.is_empty() {
            notes.push(format!(
                "- **Unmodeled in `Machine/Libc.lean` ({}):** `{}`",
                r.unmodeled_imports.len(),
                r.unmodeled_imports.join("`, `")
            ));
        }
        if !r.excluded_exports.is_empty() {
            let keys: Vec<&str> = r.excluded_exports.keys().map(String::as_str).collect();
            notes.push(format!(
                "- **Audited exclusions ({}):** `{}`",
                keys.len(),
                keys.join("`, `")
            ));
        }
        if !notes.is_empty() {
            lines.push(String::new());
            lines.push(format!("## {}", r.project));
            lines.extend(notes);
        }
    }

    lines.join("\n")
}

fn format_json(
    results: &[ProjectAuditResult],
    libc_model: &BTreeSet<String>,
    libc_path: &Path,
) -> String {
    let mut libc_obj = BTreeMap::new();
    libc_obj.insert("source".into(), JsonValue::Str(libc_path.display().to_string()));
    libc_obj.insert("count".into(), JsonValue::Int(libc_model.len() as i64));
    libc_obj.insert(
        "symbols".into(),
        JsonValue::Array(libc_model.iter().map(|s| JsonValue::Str(s.clone())).collect()),
    );

    let passed = results.iter().filter(|r| r.passed()).count();
    let failed = results.len() - passed;
    let mut summary_obj = BTreeMap::new();
    summary_obj.insert("total".into(), JsonValue::Int(results.len() as i64));
    summary_obj.insert("passed".into(), JsonValue::Int(passed as i64));
    summary_obj.insert("failed".into(), JsonValue::Int(failed as i64));

    let mut root = BTreeMap::new();
    root.insert("libc_model".into(), JsonValue::Object(libc_obj));
    root.insert("summary".into(), JsonValue::Object(summary_obj));
    root.insert(
        "projects".into(),
        JsonValue::Array(results.iter().map(ProjectAuditResult::to_json).collect()),
    );

    to_pretty_string(&JsonValue::Object(root))
}

// ---------------------------------------------------------------------------
// Parallel runner & entrypoint
// ---------------------------------------------------------------------------

fn run_projects_parallel(
    root: &Path,
    projects: &[String],
    lake_cfg: &lean::LakefileConfig,
    libc_model: &BTreeSet<String>,
    manifest: &ExclusionsManifest,
    no_elf: bool,
    jobs: usize,
) -> Result<Vec<ProjectAuditResult>, String> {
    if projects.is_empty() {
        return Ok(Vec::new());
    }
    let worker_count = jobs.max(1).min(projects.len());
    if worker_count == 1 {
        let mut results = Vec::with_capacity(projects.len());
        for proj in projects {
            results.push(audit_project(
                root, proj, lake_cfg, libc_model, manifest, &[], no_elf, false,
            )?);
        }
        return Ok(results);
    }

    let next_idx = Mutex::new(0usize);
    let slots: Vec<Mutex<Option<Result<ProjectAuditResult, String>>>> =
        (0..projects.len()).map(|_| Mutex::new(None)).collect();

    thread::scope(|s| {
        for _ in 0..worker_count {
            let next_idx = &next_idx;
            let slots = &slots;
            s.spawn(move || loop {
                let idx = {
                    let mut guard = next_idx.lock().unwrap();
                    if *guard >= projects.len() {
                        break;
                    }
                    let cur = *guard;
                    *guard += 1;
                    cur
                };
                let res = audit_project(
                    root,
                    &projects[idx],
                    lake_cfg,
                    libc_model,
                    manifest,
                    &[],
                    no_elf,
                    false,
                );
                *slots[idx].lock().unwrap() = Some(res);
            });
        }
    });

    let mut ordered = Vec::with_capacity(projects.len());
    for slot in slots {
        let res = slot
            .into_inner()
            .unwrap()
            .ok_or_else(|| "internal error: missing worker audit slot".to_string())?;
        ordered.push(res?);
    }
    Ok(ordered)
}

fn run_cli(raw_args: &[String]) -> Result<ExitCode, String> {
    let cli = parse_args(raw_args)?;
    if cli.help {
        print_usage();
        return Ok(ExitCode::SUCCESS);
    }

    let root = detect_repo_root(cli.root.as_deref())?;
    let libc_path = root.join(LIBC_MODEL_REL);
    let lakefile_path = root.join(LAKEFILE_REL);
    let excl_path = cli
        .exclusions
        .unwrap_or_else(|| root.join(DEFAULT_EXCLUSIONS_REL));

    let libc_model = parse_libc_model(&libc_path)?;
    let lake_cfg = parse_lakefile(&lakefile_path)?;
    let manifest = ExclusionsManifest::load(&excl_path)?;

    let results = if cli.all {
        let projects = discover_projects(&root)?;
        let default_jobs = thread::available_parallelism()
            .map(|n| n.get().min(4))
            .unwrap_or(2);
        let jobs = cli.jobs.unwrap_or(default_jobs);
        run_projects_parallel(
            &root,
            &projects,
            &lake_cfg,
            &libc_model,
            &manifest,
            cli.no_elf,
            jobs,
        )?
    } else if !cli.projects.is_empty() {
        let mut out = Vec::with_capacity(cli.projects.len());
        for raw_proj in &cli.projects {
            let proj = resolve_project_name(&root, raw_proj)?;
            out.push(audit_project(
                &root,
                &proj,
                &lake_cfg,
                &libc_model,
                &manifest,
                &cli.archives,
                cli.no_elf,
                true,
            )?);
        }
        out
    } else {
        vec![audit_archive_standalone(
            &cli.archives,
            &libc_model,
            &manifest,
        )?]
    };

    let rendered = match cli.format.unwrap_or(OutputFormat::Terminal) {
        OutputFormat::Terminal => format_terminal(&results, &libc_model),
        OutputFormat::Markdown => format_markdown(&results, &libc_model),
        OutputFormat::Json => format_json(&results, &libc_model, &libc_path),
    };
    println!("{}", rendered);

    if cli.strict && results.iter().any(|r| !r.passed()) {
        Ok(ExitCode::from(1))
    } else {
        Ok(ExitCode::SUCCESS)
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    match run_cli(&args) {
        Ok(code) => code,
        Err(msg) => {
            eprintln!("error: {}", msg);
            ExitCode::from(2)
        }
    }
}
