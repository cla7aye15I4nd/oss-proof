//! `ub-audit` — Pragmatic Systems-C / ISO C2y (WG14 N3322) pre-proof UB audit scanner.
//!
//! Pure-`std` Rust replacement for `scripts/ub_audit.py`.

mod corpus;
mod detectors;
mod parser;

#[cfg(test)]
mod tests;

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

#[cfg(unix)]
use std::os::unix::fs::MetadataExt;

use crate::common::detect_repo_root;
use crate::proof_driver::json::{to_pretty_string, JsonValue};

use corpus::verify_patch_corpus;
use detectors::{
    audit_function, severity_rank, sort_findings, Finding, CATEGORIES, STRICT_C17_CATEGORY,
};
use parser::{
    parse_c_lean_functions, parse_raw_c_functions, populate_type_context,
    strip_comments_and_strings,
};

#[derive(Debug, Clone)]
pub struct AuditReport {
    pub target: String,
    pub dialect: String,
    pub elapsed_sec: f64,
    pub files_scanned: usize,
    pub functions_scanned: usize,
    pub severity_counts: BTreeMap<String, usize>,
    pub category_counts: BTreeMap<String, usize>,
    pub findings: Vec<Finding>,
    pub per_target: Vec<AuditReport>,
}

impl AuditReport {
    pub fn total_findings(&self) -> usize {
        self.findings.len()
    }

    fn summary_json(&self) -> JsonValue {
        let mut fields = vec![
            ("target", JsonValue::str(&self.target)),
            ("dialect", JsonValue::str(&self.dialect)),
            ("elapsed_sec", JsonValue::f64_round(self.elapsed_sec, 4)),
            ("files_scanned", JsonValue::usize(self.files_scanned)),
            (
                "functions_scanned",
                JsonValue::usize(self.functions_scanned),
            ),
            ("total_findings", JsonValue::usize(self.findings.len())),
            (
                "severity_counts",
                JsonValue::obj(
                    self.severity_counts
                        .iter()
                        .map(|(k, &v)| (k.as_str(), JsonValue::usize(v))),
                ),
            ),
            (
                "category_counts",
                JsonValue::obj(
                    self.category_counts
                        .iter()
                        .map(|(k, &v)| (k.as_str(), JsonValue::usize(v))),
                ),
            ),
        ];
        if !self.per_target.is_empty() {
            fields.push((
                "per_target",
                JsonValue::arr(self.per_target.iter().map(AuditReport::summary_json)),
            ));
        }
        JsonValue::obj(fields)
    }

    pub fn to_json(&self) -> JsonValue {
        let mut fields = vec![
            ("target", JsonValue::str(&self.target)),
            ("dialect", JsonValue::str(&self.dialect)),
            ("elapsed_sec", JsonValue::f64_round(self.elapsed_sec, 4)),
            ("files_scanned", JsonValue::usize(self.files_scanned)),
            (
                "functions_scanned",
                JsonValue::usize(self.functions_scanned),
            ),
            ("total_findings", JsonValue::usize(self.findings.len())),
            (
                "severity_counts",
                JsonValue::obj(
                    self.severity_counts
                        .iter()
                        .map(|(k, &v)| (k.as_str(), JsonValue::usize(v))),
                ),
            ),
            (
                "category_counts",
                JsonValue::obj(
                    self.category_counts
                        .iter()
                        .map(|(k, &v)| (k.as_str(), JsonValue::usize(v))),
                ),
            ),
        ];
        if !self.per_target.is_empty() {
            fields.push((
                "per_target",
                JsonValue::arr(self.per_target.iter().map(AuditReport::summary_json)),
            ));
        }
        fields.push((
            "findings",
            JsonValue::arr(self.findings.iter().map(finding_to_json)),
        ));
        JsonValue::obj(fields)
    }
}

fn finding_to_json(f: &Finding) -> JsonValue {
    JsonValue::obj([
        ("severity", JsonValue::str(&f.severity)),
        ("category", JsonValue::str(&f.category)),
        ("rule", JsonValue::str(&f.rule)),
        ("file", JsonValue::str(&f.file)),
        ("line", JsonValue::usize(f.line)),
        ("function", JsonValue::str(&f.function)),
        ("message", JsonValue::str(&f.message)),
        ("snippet", JsonValue::str(&f.snippet)),
        ("suggestion", JsonValue::str(&f.suggestion)),
    ])
}

#[cfg(unix)]
fn dir_identity(path: &Path) -> Option<(u64, u64)> {
    fs::metadata(path).ok().map(|m| (m.dev(), m.ino()))
}

#[cfg(not(unix))]
fn dir_identity(path: &Path) -> Option<PathBuf> {
    fs::canonicalize(path).ok()
}

/// Collect `.lean`, `.c`, and `.h` files under `scan_dir`, following symlinked directories
/// safely with a `(st_dev, st_ino)` cycle guard.
fn collect_source_files(scan_dir: &Path) -> (Vec<PathBuf>, Vec<PathBuf>, Vec<PathBuf>) {
    if !scan_dir.is_dir() {
        let mut lean_files = Vec::new();
        let mut c_files = Vec::new();
        let mut h_files = Vec::new();
        if let Some(ext) = scan_dir.extension().and_then(|s| s.to_str()) {
            match ext {
                "lean" => lean_files.push(scan_dir.to_path_buf()),
                "c" => c_files.push(scan_dir.to_path_buf()),
                "h" => h_files.push(scan_dir.to_path_buf()),
                _ => {}
            }
        }
        return (lean_files, c_files, h_files);
    }

    let mut lean_files = Vec::new();
    let mut c_files = Vec::new();
    let mut h_files = Vec::new();
    let mut visited_dirs = BTreeSet::new();
    let mut stack = vec![scan_dir.to_path_buf()];

    if let Some(id) = dir_identity(scan_dir) {
        visited_dirs.insert(id);
    }

    while let Some(dir) = stack.pop() {
        let Ok(rd) = fs::read_dir(&dir) else {
            continue;
        };
        let mut entries: Vec<PathBuf> = rd.filter_map(|e| e.ok().map(|x| x.path())).collect();
        entries.sort();

        let mut subdirs = Vec::new();
        for path in entries {
            let Ok(meta) = fs::metadata(&path) else {
                // Broken symlink or unreadable path: skip cleanly
                continue;
            };
            if meta.is_dir() {
                if let Some(id) = dir_identity(&path) {
                    if visited_dirs.insert(id) {
                        subdirs.push(path);
                    }
                }
            } else if meta.is_file() {
                if let Some(name) = path.file_name().and_then(|s| s.to_str()) {
                    if name.ends_with(".lean") {
                        lean_files.push(path);
                    } else if name.ends_with(".c") {
                        c_files.push(path);
                    } else if name.ends_with(".h") {
                        h_files.push(path);
                    }
                }
            }
        }
        // Push in reverse so lexicographically earlier dirs are popped first
        for sd in subdirs.into_iter().rev() {
            stack.push(sd);
        }
    }

    lean_files.sort();
    c_files.sort();
    h_files.sort();
    (lean_files, c_files, h_files)
}

fn read_lossy(path: &Path) -> String {
    match fs::read(path) {
        Ok(bytes) => String::from_utf8_lossy(&bytes).into_owned(),
        Err(_) => String::new(),
    }
}

pub fn audit_target(
    project: Option<&str>,
    directory: Option<&Path>,
    dialect: &str,
    min_severity: &str,
    root_opt: Option<&Path>,
) -> Result<AuditReport, String> {
    let t0 = Instant::now();
    let root = root_opt
        .map(Path::to_path_buf)
        .or_else(|| detect_repo_root(None).ok());

    let (label, scan_dir) = if let Some(proj) = project {
        let repo_root = root
            .as_ref()
            .ok_or_else(|| "could not detect oss-proof repo root for --project".to_string())?;
        let code_dir = repo_root.join("lean").join("projects").join(proj).join("Code");
        if !code_dir.is_dir() {
            return Err(format!("project code directory not found: {}", code_dir.display()));
        }
        (proj.to_string(), code_dir)
    } else if let Some(dir) = directory {
        let resolved = fs::canonicalize(dir)
            .map_err(|_| format!("directory not found: {}", dir.display()))?;
        let lbl = resolved
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("target")
            .to_string();
        (lbl, resolved)
    } else {
        return Err("supply --project <Name> or --dir <path>".to_string());
    };

    let (lean_files, c_files, h_files) = collect_source_files(&scan_dir);
    let c_lean_files: Vec<PathBuf> = lean_files
        .iter()
        .filter(|p| {
            p.file_name()
                .and_then(|s| s.to_str())
                .map(|n| n.ends_with(".c.lean"))
                .unwrap_or(false)
        })
        .cloned()
        .collect();

    let mut functions_scanned = 0usize;
    let mut files_scanned = 0usize;
    let mut findings: Vec<Finding> = Vec::new();

    if !c_lean_files.is_empty() {
        let mut lean_cache: BTreeMap<PathBuf, (String, String)> = BTreeMap::new();
        for lf in &lean_files {
            let raw = read_lossy(lf);
            let stripped = strip_comments_and_strings(&raw, false);
            lean_cache.insert(lf.clone(), (raw, stripped));
        }
        let ctx = populate_type_context(
            lean_cache.values().map(|(_, s)| s.as_str()),
            true,
        );
        for cf in &c_lean_files {
            if let Some((raw, stripped)) = lean_cache.get(cf) {
                let fns = parse_c_lean_functions(cf, raw, stripped, root.as_deref());
                functions_scanned += fns.len();
                files_scanned += 1;
                for fn_item in &fns {
                    findings.extend(audit_function(fn_item, &ctx, dialect));
                }
            }
        }
    }

    if !c_files.is_empty() {
        let mut c_cache: BTreeMap<PathBuf, (String, String)> = BTreeMap::new();
        for f in h_files.iter().chain(c_files.iter()) {
            let raw = read_lossy(f);
            let stripped = strip_comments_and_strings(&raw, false);
            c_cache.insert(f.clone(), (raw, stripped));
        }
        let ctx_c = populate_type_context(
            c_cache.values().map(|(_, s)| s.as_str()),
            false,
        );
        for cf in &c_files {
            if let Some((raw, stripped)) = c_cache.get(cf) {
                let fns = parse_raw_c_functions(cf, raw, stripped, root.as_deref());
                functions_scanned += fns.len();
                files_scanned += 1;
                for fn_item in &fns {
                    findings.extend(audit_function(fn_item, &ctx_c, dialect));
                }
            }
        }
    }

    let min_rank = severity_rank(min_severity);
    findings.retain(|f| severity_rank(&f.severity) <= min_rank);
    sort_findings(&mut findings);

    let mut sev_counts: BTreeMap<String, usize> = BTreeMap::from([
        ("HIGH".into(), 0),
        ("MEDIUM".into(), 0),
        ("LOW".into(), 0),
    ]);
    let mut cat_counts: BTreeMap<String, usize> = CATEGORIES
        .iter()
        .map(|&c| (c.to_string(), 0))
        .collect();
    if dialect == "strict-c17" {
        cat_counts.insert(STRICT_C17_CATEGORY.to_string(), 0);
    }
    for f in &findings {
        *sev_counts.entry(f.severity.clone()).or_insert(0) += 1;
        *cat_counts.entry(f.category.clone()).or_insert(0) += 1;
    }

    Ok(AuditReport {
        target: label,
        dialect: dialect.to_string(),
        elapsed_sec: t0.elapsed().as_secs_f64(),
        files_scanned,
        functions_scanned,
        severity_counts: sev_counts,
        category_counts: cat_counts,
        findings,
        per_target: Vec::new(),
    })
}

pub fn render_markdown(report: &AuditReport) -> String {
    let dialect_line = if report.dialect == "pragmatic-c2y" {
        format!(
            "- **Dialect:** `{}` (Pragmatic Systems-C / ISO C2y WG14 N3322)",
            report.dialect
        )
    } else {
        format!(
            "- **Dialect:** `{}` (Strict C17 comparison mode)",
            report.dialect
        )
    };
    let high = report.severity_counts.get("HIGH").copied().unwrap_or(0);
    let med = report.severity_counts.get("MEDIUM").copied().unwrap_or(0);
    let low = report.severity_counts.get("LOW").copied().unwrap_or(0);

    let mut lines = vec![
        format!("# Pre-Proof UB Audit Report — `{}`", report.target),
        String::new(),
        dialect_line,
        format!("- **Files scanned:** {}", report.files_scanned),
        format!("- **Functions scanned:** {}", report.functions_scanned),
        format!(
            "- **Findings:** {} (HIGH: {}, MEDIUM: {}, LOW: {})",
            report.findings.len(),
            high,
            med,
            low
        ),
        format!("- **Analysis time:** {:.1} ms", report.elapsed_sec * 1000.0),
        String::new(),
        "## Category Breakdown".to_string(),
        String::new(),
        "| Category | Count |".to_string(),
        "|---|---:|".to_string(),
    ];

    for &cat in CATEGORIES {
        let cnt = report.category_counts.get(cat).copied().unwrap_or(0);
        lines.push(format!("| `{cat}` | {cnt} |"));
    }
    if report.dialect == "strict-c17" {
        let cnt = report
            .category_counts
            .get(STRICT_C17_CATEGORY)
            .copied()
            .unwrap_or(0);
        lines.push(format!("| `{STRICT_C17_CATEGORY}` | {cnt} |"));
    }

    lines.push(String::new());
    lines.push("## Ranked Findings".to_string());
    lines.push(String::new());

    if report.findings.is_empty() {
        lines.push("_No actionable UB findings detected under the selected dialect._".to_string());
    } else {
        lines.push("| Severity | Category | Location | Function | Issue | Suggested Patch |".to_string());
        lines.push("|---|---|---|---|---|---|".to_string());
        for f in &report.findings {
            let fname = Path::new(&f.file)
                .file_name()
                .and_then(|s| s.to_str())
                .unwrap_or(&f.file);
            let short = format!("{fname}:{}", f.line);
            let msg = f.message.replace('|', "\\|");
            let sug = f.suggestion.replace('|', "\\|");
            lines.push(format!(
                "| **{}** | `{}` | `{}` | `{}` | {} | {} |",
                f.severity, f.category, short, f.function, msg, sug
            ));
        }
    }

    let mut out = lines.join("\n");
    out.push('\n');
    out
}

#[derive(Debug, Default)]
struct CliArgs {
    projects: Vec<String>,
    dir: Option<PathBuf>,
    dialect: String,
    strict_c17: bool,
    min_severity: String,
    out: Option<PathBuf>,
    json: bool,
    verify_patch_corpus: bool,
    help: bool,
}

fn print_usage() {
    eprintln!(
        "\
Usage: oss-proof ub-audit [OPTIONS]

Pragmatic Systems-C / ISO C2y (WG14 N3322) pre-proof UB audit scanner.

Options:
  --project <NAME>       Project name under lean/projects/<Name> (repeatable)
  --dir <PATH>           Directory of .c and/or .c.lean files to scan
  --dialect <MODE>       C dialect: pragmatic-c2y (default) or strict-c17
  --strict-c17           Shorthand for --dialect strict-c17
  --min-severity <SEV>   Minimum severity: LOW (default), MEDIUM, HIGH
  --out <DIR>            Directory to write ub_audit.json and ub_audit.md
  --json                 Print JSON to stdout when --out is omitted
  --verify-patch-corpus  Verify recall & precision against zlib.patch & libpsl.patch corpus
  -h, --help             Show this help message"
    );
}

fn parse_args(args: &[String]) -> Result<CliArgs, String> {
    let mut cli = CliArgs {
        dialect: "pragmatic-c2y".to_string(),
        min_severity: "LOW".to_string(),
        ..Default::default()
    };
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                cli.help = true;
                return Ok(cli);
            }
            "--strict-c17" => cli.strict_c17 = true,
            "--json" => cli.json = true,
            "--verify-patch-corpus" => cli.verify_patch_corpus = true,
            "--project" => {
                i += 1;
                let v = args.get(i).ok_or("--project requires a name")?;
                cli.projects.push(v.clone());
            }
            "--dir" => {
                i += 1;
                let v = args.get(i).ok_or("--dir requires a path")?;
                cli.dir = Some(PathBuf::from(v));
            }
            "--dialect" => {
                i += 1;
                let v = args.get(i).ok_or("--dialect requires a value")?;
                cli.dialect = v.clone();
            }
            "--min-severity" => {
                i += 1;
                let v = args.get(i).ok_or("--min-severity requires a value")?;
                cli.min_severity = v.clone();
            }
            "--out" => {
                i += 1;
                let v = args.get(i).ok_or("--out requires a directory path")?;
                cli.out = Some(PathBuf::from(v));
            }
            other => {
                if let Some(v) = other.strip_prefix("--project=") {
                    cli.projects.push(v.to_string());
                } else if let Some(v) = other.strip_prefix("--dir=") {
                    cli.dir = Some(PathBuf::from(v));
                } else if let Some(v) = other.strip_prefix("--dialect=") {
                    cli.dialect = v.to_string();
                } else if let Some(v) = other.strip_prefix("--min-severity=") {
                    cli.min_severity = v.to_string();
                } else if let Some(v) = other.strip_prefix("--out=") {
                    cli.out = Some(PathBuf::from(v));
                } else {
                    return Err(format!("unknown argument `{other}` (try --help)"));
                }
            }
        }
        i += 1;
    }

    if !matches!(cli.dialect.as_str(), "pragmatic-c2y" | "strict-c17") {
        return Err(format!(
            "invalid --dialect `{}` (expected pragmatic-c2y or strict-c17)",
            cli.dialect
        ));
    }
    if !matches!(cli.min_severity.as_str(), "LOW" | "MEDIUM" | "HIGH") {
        return Err(format!(
            "invalid --min-severity `{}` (expected LOW, MEDIUM, or HIGH)",
            cli.min_severity
        ));
    }
    Ok(cli)
}

pub fn run_cli(args: &[String]) -> Result<ExitCode, String> {
    let cli = parse_args(args)?;
    if cli.help {
        print_usage();
        return Ok(ExitCode::SUCCESS);
    }

    let dialect = if cli.strict_c17 {
        "strict-c17"
    } else {
        cli.dialect.as_str()
    };

    if cli.verify_patch_corpus {
        let (ok, results) = verify_patch_corpus(dialect);
        let passed = results.iter().filter(|r| r.ok).count();
        if cli.json {
            let doc = JsonValue::obj([
                ("ok", JsonValue::Bool(ok)),
                ("passed", JsonValue::usize(passed)),
                ("total", JsonValue::usize(results.len())),
                (
                    "cases",
                    JsonValue::arr(results.iter().map(|r| r.to_json())),
                ),
            ]);
            print!("{}", to_pretty_string(&doc));
        } else {
            println!("Patch corpus verification ({dialect}): {passed}/{} passed", results.len());
            for r in &results {
                let tag = if r.ok { "PASS" } else { "FAIL" };
                println!(
                    "  [{tag}] {} ({}): expected={:?} pre={:?} post={:?}",
                    r.id, r.source, r.expected_categories, r.pre_categories, r.post_categories
                );
            }
        }
        return Ok(if ok {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(1)
        });
    }

    if cli.projects.is_empty() && cli.dir.is_none() {
        return Err("supply --project <Name>, --dir <path>, or --verify-patch-corpus".to_string());
    }

    let mut reports = Vec::new();
    for proj in &cli.projects {
        reports.push(audit_target(
            Some(proj),
            None,
            dialect,
            &cli.min_severity,
            None,
        )?);
    }
    if let Some(ref dir) = cli.dir {
        reports.push(audit_target(
            None,
            Some(dir),
            dialect,
            &cli.min_severity,
            None,
        )?);
    }

    let (report, md) = if reports.len() == 1 {
        let rep = reports.pop().unwrap();
        let m = render_markdown(&rep);
        (rep, m)
    } else {
        let mut combined_findings: Vec<Finding> = reports
            .iter()
            .flat_map(|r| r.findings.iter().cloned())
            .collect();
        sort_findings(&mut combined_findings);
        let mut sev_counts: BTreeMap<String, usize> = BTreeMap::new();
        for s in ["HIGH", "MEDIUM", "LOW"] {
            sev_counts.insert(
                s.to_string(),
                reports
                    .iter()
                    .map(|r| r.severity_counts.get(s).copied().unwrap_or(0))
                    .sum(),
            );
        }
        let mut cat_counts: BTreeMap<String, usize> = BTreeMap::new();
        for &c in CATEGORIES {
            cat_counts.insert(
                c.to_string(),
                reports
                    .iter()
                    .map(|r| r.category_counts.get(c).copied().unwrap_or(0))
                    .sum(),
            );
        }
        if dialect == "strict-c17" {
            cat_counts.insert(
                STRICT_C17_CATEGORY.to_string(),
                reports
                    .iter()
                    .map(|r| {
                        r.category_counts
                            .get(STRICT_C17_CATEGORY)
                            .copied()
                            .unwrap_or(0)
                    })
                    .sum(),
            );
        }
        let combined = AuditReport {
            target: reports
                .iter()
                .map(|r| r.target.as_str())
                .collect::<Vec<_>>()
                .join(", "),
            dialect: dialect.to_string(),
            elapsed_sec: reports.iter().map(|r| r.elapsed_sec).sum(),
            files_scanned: reports.iter().map(|r| r.files_scanned).sum(),
            functions_scanned: reports.iter().map(|r| r.functions_scanned).sum(),
            severity_counts: sev_counts,
            category_counts: cat_counts,
            findings: combined_findings,
            per_target: reports,
        };
        let mut md_parts = vec![
            render_markdown(&combined),
            "\n## Per-Project Summary\n".to_string(),
            "| Project | Files | Functions | Total | HIGH | MEDIUM | LOW |".to_string(),
            "|---|---:|---:|---:|---:|---:|---:|".to_string(),
        ];
        for r in &combined.per_target {
            let h = r.severity_counts.get("HIGH").copied().unwrap_or(0);
            let m = r.severity_counts.get("MEDIUM").copied().unwrap_or(0);
            let l = r.severity_counts.get("LOW").copied().unwrap_or(0);
            md_parts.push(format!(
                "| `{}` | {} | {} | {} | {} | {} | {} |",
                r.target,
                r.files_scanned,
                r.functions_scanned,
                r.total_findings(),
                h,
                m,
                l
            ));
        }
        let mut md_full = md_parts.join("\n");
        md_full.push('\n');
        (combined, md_full)
    };

    if let Some(ref out_dir) = cli.out {
        fs::create_dir_all(out_dir)
            .map_err(|e| format!("failed to create {}: {e}", out_dir.display()))?;
        fs::write(out_dir.join("ub_audit.json"), to_pretty_string(&report.to_json()))
            .map_err(|e| format!("failed to write ub_audit.json: {e}"))?;
        fs::write(out_dir.join("ub_audit.md"), &md)
            .map_err(|e| format!("failed to write ub_audit.md: {e}"))?;
        let h = report.severity_counts.get("HIGH").copied().unwrap_or(0);
        let m = report.severity_counts.get("MEDIUM").copied().unwrap_or(0);
        let l = report.severity_counts.get("LOW").copied().unwrap_or(0);
        println!(
            "[{}] {} files, {} functions, {} findings (HIGH={}, MEDIUM={}, LOW={}) in {:.1} ms -> {}",
            report.target,
            report.files_scanned,
            report.functions_scanned,
            report.total_findings(),
            h,
            m,
            l,
            report.elapsed_sec * 1000.0,
            out_dir.display()
        );
    } else if cli.json {
        print!("{}", to_pretty_string(&report.to_json()));
    } else {
        print!("{md}");
    }

    Ok(ExitCode::SUCCESS)
}

pub fn run_from_args(args: &[String]) -> ExitCode {
    match run_cli(args) {
        Ok(code) => code,
        Err(msg) => {
            eprintln!("error: {msg}");
            ExitCode::from(2)
        }
    }
}
