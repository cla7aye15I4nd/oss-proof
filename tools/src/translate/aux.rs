//! Auxiliary translation subcommands:
//! - `registered`   (`scripts/translation_registered.py`)
//! - `dependencies` (`scripts/translation_dependencies.py`)
//! - `round`        (`scripts/translation_round.py`)
//! - `update`       (`scripts/translation_update.py`)

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::sync::Mutex;

use crate::common::sha256::sha256_bytes;
use crate::common::toml::TomlValue;
use crate::common::{detect_repo_root, shlex, TempDirGuard};
use crate::proof_driver::json::{to_pretty_string, JsonValue};

use super::ar::resolve_path;
use super::batch::{build_inventory, BatchArgs};
use super::report::summarize;
use super::shard::{extract_compiler_args, load_lakefile, read_json};

// ===========================================================================
// 1. `translate registered`
// ===========================================================================

pub fn cmd_registered(args: &[String]) -> Result<ExitCode, String> {
    let mut project: Option<String> = None;
    let mut build_path: Option<PathBuf> = None;
    let mut lean_dir: Option<PathBuf> = None;
    let mut ar = "ar".to_string();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                eprintln!(
                    "Usage: oss-proof translate registered <project> --build <FILE> --lean-dir <DIR> [--ar <AR>]"
                );
                return Ok(ExitCode::SUCCESS);
            }
            "--build" => {
                i += 1;
                build_path = Some(PathBuf::from(args.get(i).ok_or("--build requires a path")?));
            }
            "--lean-dir" => {
                i += 1;
                lean_dir = Some(PathBuf::from(
                    args.get(i).ok_or("--lean-dir requires a path")?,
                ));
            }
            "--ar" => {
                i += 1;
                ar = args.get(i).ok_or("--ar requires a value")?.clone();
            }
            other => {
                if let Some(v) = other.strip_prefix("--build=") {
                    build_path = Some(PathBuf::from(v));
                } else if let Some(v) = other.strip_prefix("--lean-dir=") {
                    lean_dir = Some(PathBuf::from(v));
                } else if let Some(v) = other.strip_prefix("--ar=") {
                    ar = v.to_string();
                } else if other.starts_with('-') {
                    return Err(format!("unknown option `{other}`"));
                } else if project.is_none() {
                    project = Some(other.to_string());
                } else {
                    return Err(format!("unexpected positional argument `{other}`"));
                }
            }
        }
        i += 1;
    }

    let project = project.ok_or("missing <project>")?;
    let build_path = build_path.ok_or("--build is required")?;
    let lean_dir = resolve_path(&lean_dir.ok_or("--lean-dir is required")?);

    let root = detect_repo_root(None)?;
    let cfg = load_lakefile(&root)?;
    let upstream = cfg
        .get_table("upstream")
        .and_then(|t| t.get(project.as_str()))
        .ok_or_else(|| format!("missing [upstream.{project}] in lakefile.toml"))?;
    let expected_files = upstream.get_str_list("files").unwrap_or_default();
    if expected_files.is_empty() {
        return Err(format!("no files are registered in [upstream.{project}]"));
    }

    let build = read_json(&build_path)?;
    if build.get_str("project") != Some(project.as_str()) {
        return Err(format!(
            "configured build is for {}, expected {project}",
            build.get_str("project").unwrap_or("<none>")
        ));
    }

    let expected_commit = upstream.get_str("commit").unwrap_or("");
    let helpers = cfg
        .get_table("translation")
        .and_then(|t| t.get(project.as_str()))
        .and_then(|s| s.get_array("bootstrap-checkouts"));
    let mut expected_bootstrap: BTreeMap<String, String> = BTreeMap::new();
    if let Some(arr) = helpers {
        for h in arr {
            if let (Some(d), Some(c)) = (h.get_str("directory"), h.get_str("commit")) {
                expected_bootstrap.insert(d.to_string(), c.to_string());
            }
        }
    }
    let mut actual_bootstrap: BTreeMap<String, String> = BTreeMap::new();
    if let Some(bm) = build.get_object("bootstrap_commits") {
        for (k, v) in bm {
            if let Some(s) = v.as_str() {
                actual_bootstrap.insert(k.clone(), s.to_string());
            }
        }
    }
    if build.get_str("commit") != Some(expected_commit) || actual_bootstrap != expected_bootstrap {
        return Err("configured build does not match the registered source revisions".to_string());
    }

    let temp = TempDirGuard::new(&format!("{project}-inventory"))?;
    let inv_args = BatchArgs {
        build: Some(build_path),
        out: temp.path().to_path_buf(),
        ar: ar.clone(),
        ..BatchArgs::default()
    };
    let batch = build_inventory(&inv_args)?;
    let units = batch.get_array("units").ok_or("inventory missing `units`")?;
    let expected_set: BTreeSet<&str> = expected_files.iter().map(String::as_str).collect();
    let selected: Vec<&JsonValue> = units
        .iter()
        .filter(|row| {
            row.get_str("unit")
                .map(|u| expected_set.contains(u))
                .unwrap_or(false)
        })
        .collect();

    for src in &expected_files {
        let rows: Vec<&&JsonValue> = selected
            .iter()
            .filter(|r| r.get_str("unit") == Some(src.as_str()))
            .collect();
        if rows.is_empty() {
            return Err(format!("registered source has no archive member: {src}"));
        }
        if let Some(bad) = rows.iter().find(|r| r.get_str("issue").is_some()) {
            return Err(format!(
                "ambiguous or unavailable member for {src}: {}",
                bad.get_str("issue").unwrap_or("")
            ));
        }
    }

    let mut covered: BTreeSet<String> = BTreeSet::new();
    for row in &selected {
        let unit = row.get_str("unit").ok_or("row missing `unit`")?;
        let source = lean_dir.join(unit);
        if !source.is_file() {
            return Err(format!(
                "emitted source missing for registered unit {unit}: {}",
                source.display()
            ));
        }
        let (cc, flags, _) = extract_compiler_args(row)?;
        let key = row.get_str("key").unwrap_or("unit");
        let output = temp.path().join(format!("{key}.o"));
        let cwd = row.get_str("cwd").ok_or("row missing `cwd`")?;
        let mut cmd = Command::new(&cc);
        cmd.args(&flags)
            .args(["-Werror", "-c"])
            .arg(&source)
            .arg("-o")
            .arg(&output)
            .current_dir(cwd);
        let st = cmd
            .status()
            .map_err(|e| format!("failed to run `{cc}`: {e}"))?;
        if !st.success() {
            return Err(format!("compiler `{cc}` failed for {unit}"));
        }

        let reference = if let Some(snap) = row.get_str("snapshot") {
            let p = temp.path().join(snap);
            fs::read(&p).map_err(|e| format!("failed to read {}: {e}", p.display()))?
        } else {
            let out = Command::new(&ar)
                .args([
                    "p",
                    row.get_str("archive").unwrap_or(""),
                    row.get_str("member").unwrap_or(""),
                ])
                .output()
                .map_err(|e| format!("failed to run `{ar}`: {e}"))?;
            if !out.status.success() {
                return Err(format!("`{ar} p` failed for {unit}"));
            }
            out.stdout
        };
        let emitted = fs::read(&output)
            .map_err(|e| format!("failed to read {}: {e}", output.display()))?;
        let ref_hash = sha256_bytes(&reference);
        let em_hash = sha256_bytes(&emitted);
        println!(
            "{}/{}: reference={ref_hash} emitted={em_hash}",
            row.get_str("archive_id").unwrap_or(""),
            row.get_str("member").unwrap_or("")
        );
        if reference != emitted {
            return Err(format!(
                "configured archive member differs from emitted C: {unit}"
            ));
        }
        covered.insert(unit.to_string());
    }

    println!(
        "[{project}] {}/{} registered translation units checked ({} byte-identical archive members); whole library not checked",
        covered.len(),
        expected_files.len(),
        selected.len()
    );
    Ok(ExitCode::SUCCESS)
}

// ===========================================================================
// 2. `translate dependencies`
// ===========================================================================

pub fn check_link_dependencies(
    project: &str,
    pc_name: &str,
    flags: &str,
    cfg: &TomlValue,
) -> Result<(bool, String), String> {
    let recipe = cfg
        .get_table("translation")
        .and_then(|t| t.get(project))
        .ok_or_else(|| format!("missing [translation.{project}] in lakefile.toml"))?;
    let providers = recipe
        .get_table("link-dependencies")
        .ok_or_else(|| format!("missing [translation.{project}.link-dependencies]"))?;
    let upstreams = cfg.get_table("upstream").ok_or("missing [upstream]")?;
    let translations = cfg.get_table("translation").ok_or("missing [translation]")?;
    let registered: BTreeSet<&str> = upstreams
        .keys()
        .filter(|k| translations.contains_key(*k))
        .map(String::as_str)
        .collect();

    let tokens = shlex::split(flags)?;
    let mut names: Vec<String> = Vec::new();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    for tok in tokens {
        if let Some(lib) = tok.strip_prefix("-l") {
            if seen.insert(lib.to_string()) {
                names.push(lib.to_string());
            }
        }
    }

    let mut out = String::new();
    out.push_str(&format!("Static link libraries from `{pc_name}`\n"));
    out.push_str(&format!("\n`{flags}`\n\n"));
    out.push_str("| Link name | Roadmap project or system library |\n");
    out.push_str("| --- | --- |\n");

    let mut passed = !names.is_empty();
    for name in &names {
        let provider = providers
            .get(name.as_str())
            .and_then(TomlValue::as_str)
            .map(String::from)
            .unwrap_or_else(|| {
                if registered.contains(name.as_str()) {
                    name.clone()
                } else {
                    format!("lib{name}")
                }
            });
        let label = if provider == "system" {
            "system runtime"
        } else if registered.contains(provider.as_str()) {
            provider.as_str()
        } else {
            passed = false;
            "unregistered"
        };
        out.push_str(&format!("| `-l{name}` | {label} |\n"));
    }

    let req: BTreeSet<String> = recipe
        .get_str_list("required-link-names")
        .unwrap_or_default()
        .into_iter()
        .collect();
    for missing in req.difference(&seen) {
        out.push_str(&format!(
            "\nRequired library `-l{missing}` is absent from the selected configuration.\n"
        ));
        passed = false;
    }

    Ok((passed, out))
}

pub fn cmd_dependencies(args: &[String]) -> Result<ExitCode, String> {
    let mut project: Option<String> = None;
    let mut pc_file: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                eprintln!(
                    "Usage: oss-proof translate dependencies --project <NAME> --pc-file <FILE>"
                );
                return Ok(ExitCode::SUCCESS);
            }
            "--project" => {
                i += 1;
                project = Some(args.get(i).ok_or("--project requires a value")?.clone());
            }
            "--pc-file" => {
                i += 1;
                pc_file = Some(PathBuf::from(
                    args.get(i).ok_or("--pc-file requires a path")?,
                ));
            }
            other => {
                if let Some(v) = other.strip_prefix("--project=") {
                    project = Some(v.to_string());
                } else if let Some(v) = other.strip_prefix("--pc-file=") {
                    pc_file = Some(PathBuf::from(v));
                } else {
                    return Err(format!("unknown option `{other}`"));
                }
            }
        }
        i += 1;
    }

    let project = project.ok_or("--project is required")?;
    let pc_file = pc_file.ok_or("--pc-file is required")?;
    if !pc_file.is_file() {
        return Err(format!("pkg-config metadata missing: {}", pc_file.display()));
    }
    let resolved = resolve_path(&pc_file);
    let output = Command::new("pkg-config")
        .args(["--static", "--libs-only-l"])
        .arg(&resolved)
        .output()
        .map_err(|e| format!("failed to run pkg-config: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "pkg-config failed with {:?}",
            output.status.code()
        ));
    }
    let flags = String::from_utf8_lossy(&output.stdout).trim().to_string();
    let pc_name = pc_file
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("library.pc");
    let root = detect_repo_root(None)?;
    let cfg = load_lakefile(&root)?;
    let (passed, report) = check_link_dependencies(&project, pc_name, &flags, &cfg)?;
    print!("{report}");
    Ok(if passed {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    })
}

// ===========================================================================
// 3. `translate round`
// ===========================================================================

fn run_project_round(
    root: &Path,
    project: &str,
    round_dir: &Path,
    frontend: &Path,
    jobs: usize,
    timeout: u64,
    cc: &str,
) -> JsonValue {
    let report_dir = round_dir.join("runs").join(project);
    let log = round_dir.join("logs").join(format!("{project}.log"));
    let _ = fs::create_dir_all(report_dir.parent().unwrap());
    let _ = fs::create_dir_all(log.parent().unwrap());

    let (success, error) = match File::create(&log).and_then(|f| Ok((f.try_clone()?, f))) {
        Ok((err_f, out_f)) => {
            let status = Command::new("make")
                .args([
                    "translate".to_string(),
                    format!("PROJECT={project}"),
                    format!("REPORT_DIR={}", report_dir.display()),
                    format!("TRANSLATION_FRONTEND={}", frontend.display()),
                    format!("TRANSLATION_JOBS={jobs}"),
                    format!("TRANSLATION_TIMEOUT={timeout}"),
                    format!("CC={cc}"),
                ])
                .current_dir(root)
                .stdout(Stdio::from(out_f))
                .stderr(Stdio::from(err_f))
                .status();
            match status {
                Ok(st) if st.success() => (true, None),
                Ok(st) => (
                    false,
                    Some(format!("make translate exited {}", st.code().unwrap_or(1))),
                ),
                Err(e) => (false, Some(e.to_string())),
            }
        }
        Err(e) => (false, Some(e.to_string())),
    };

    let metrics = round_dir
        .join("metrics")
        .join(format!("translation-metrics-{project}"));
    for engine in ["frontend", "proof"] {
        let source = report_dir.join("results").join(engine);
        if source.join("coverage.tsv").is_file() && source.join("summary.json").is_file() {
            let eng_m = metrics.join(engine);
            if fs::create_dir_all(&eng_m).is_ok() {
                for name in ["coverage.tsv", "summary.json"] {
                    let _ = fs::copy(source.join(name), eng_m.join(name));
                }
            }
        }
    }

    let rel_log = log
        .strip_prefix(round_dir)
        .unwrap_or(&log)
        .to_string_lossy()
        .into_owned();
    let rel_report = report_dir
        .strip_prefix(round_dir)
        .unwrap_or(&report_dir)
        .to_string_lossy()
        .into_owned();
    let rel_metrics = if metrics.exists() {
        JsonValue::str(
            metrics
                .strip_prefix(round_dir)
                .unwrap_or(&metrics)
                .to_string_lossy()
                .into_owned(),
        )
    } else {
        JsonValue::Null
    };

    JsonValue::obj([
        ("project", JsonValue::str(project)),
        ("success", JsonValue::Bool(success)),
        (
            "error",
            error.map(JsonValue::str).unwrap_or(JsonValue::Null),
        ),
        ("log", JsonValue::str(rel_log)),
        ("report_dir", JsonValue::str(rel_report)),
        ("metrics", rel_metrics),
    ])
}

pub fn cmd_round(args: &[String]) -> Result<ExitCode, String> {
    let root = detect_repo_root(None)?;
    let cfg = load_lakefile(&root)?;
    let projects: Vec<String> = cfg
        .get_table("translation")
        .ok_or("missing [translation] in lakefile.toml")?
        .keys()
        .cloned()
        .collect();

    let mut out = root.join("build/translation-rounds");
    let mut rounds: usize = 1;
    let mut workers: usize = 3;
    let mut jobs: usize = 1;
    let mut timeout: u64 = 600;
    let mut previous: Option<PathBuf> = None;
    let mut cc = env::var("CC").unwrap_or_else(|_| "clang-18".to_string());

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                eprintln!(
                    "\
Usage: oss-proof translate round [OPTIONS]

Run bounded, complete translation roadmap rounds and aggregate each result.

Options:
  --out <DIR>        Output directory (default: build/translation-rounds)
  --rounds <N>       Number of rounds (default: 1)
  --workers <N>      Concurrent projects (default: 3)
  --jobs <N>         Translation units per project (default: 1)
  --timeout <SEC>    Seconds per tool invocation (default: 600)
  --previous <DIR>   Metrics root for the first round
  --cc <CLANG>       C compiler (default: $CC or clang-18)"
                );
                return Ok(ExitCode::SUCCESS);
            }
            "--out" => {
                i += 1;
                out = PathBuf::from(args.get(i).ok_or("--out requires a path")?);
            }
            "--rounds" => {
                i += 1;
                let v = args.get(i).ok_or("--rounds requires an integer")?;
                rounds = v.parse().map_err(|_| format!("invalid --rounds `{v}`"))?;
            }
            "--workers" => {
                i += 1;
                let v = args.get(i).ok_or("--workers requires an integer")?;
                workers = v.parse().map_err(|_| format!("invalid --workers `{v}`"))?;
            }
            "--jobs" => {
                i += 1;
                let v = args.get(i).ok_or("--jobs requires an integer")?;
                jobs = v.parse().map_err(|_| format!("invalid --jobs `{v}`"))?;
            }
            "--timeout" => {
                i += 1;
                let v = args.get(i).ok_or("--timeout requires an integer")?;
                timeout = v.parse().map_err(|_| format!("invalid --timeout `{v}`"))?;
            }
            "--previous" => {
                i += 1;
                previous = Some(PathBuf::from(
                    args.get(i).ok_or("--previous requires a path")?,
                ));
            }
            "--cc" => {
                i += 1;
                cc = args.get(i).ok_or("--cc requires a value")?.clone();
            }
            "--python" => {
                // Kept for CLI backwards compatibility; unused by pure-Rust pipeline.
                i += 1;
                let _ = args.get(i).ok_or("--python requires a value")?;
            }
            other => return Err(format!("unknown option `{other}`")),
        }
        i += 1;
    }

    if rounds < 1 || workers < 1 || jobs < 1 || timeout < 1 {
        return Err("rounds, workers, jobs and timeout must be positive".to_string());
    }
    if workers > projects.len() {
        return Err(format!(
            "workers cannot exceed the {} configured projects",
            projects.len()
        ));
    }

    let out = resolve_path(&out);
    fs::create_dir_all(&out).map_err(|e| format!("failed to create {}: {e}", out.display()))?;
    let existing: Vec<String> = (1..=rounds)
        .map(|idx| out.join(format!("round-{idx:03}")))
        .filter(|p| p.exists())
        .map(|p| p.display().to_string())
        .collect();
    if !existing.is_empty() {
        return Err(format!(
            "round output already exists: {}",
            existing.join(", ")
        ));
    }

    let frontend = out.join("frontend");
    let setup_log = out.join("frontend.log");
    let exe = env::current_exe().map_err(|e| format!("failed to locate current exe: {e}"))?;
    let setup_ok = {
        let f_out = File::create(&setup_log)
            .map_err(|e| format!("failed to create {}: {e}", setup_log.display()))?;
        let f_err = f_out
            .try_clone()
            .map_err(|e| format!("failed to clone fd: {e}"))?;
        Command::new(&exe)
            .args(["translate", "build", "frontend"])
            .arg(&frontend)
            .args(["--cc", &cc])
            .current_dir(&root)
            .stdout(Stdio::from(f_out))
            .stderr(Stdio::from(f_err))
            .status()
            .map(|s| s.success())
            .unwrap_or(false)
    };

    let mut prev_metrics = previous.map(|p| resolve_path(&p));
    let mut any_failed = !setup_ok;

    for index in 1..=rounds {
        let round_dir = out.join(format!("round-{index:03}"));
        fs::create_dir_all(&round_dir)
            .map_err(|e| format!("failed to create {}: {e}", round_dir.display()))?;

        let mut states: Vec<JsonValue> = if !setup_ok {
            projects
                .iter()
                .map(|p| {
                    JsonValue::obj([
                        ("project", JsonValue::str(p)),
                        ("success", JsonValue::Bool(false)),
                        ("error", JsonValue::str("frontend setup failed")),
                        ("log", JsonValue::str("../frontend.log")),
                        ("report_dir", JsonValue::Null),
                        ("metrics", JsonValue::Null),
                    ])
                })
                .collect()
        } else {
            let next = Mutex::new(0usize);
            let collected: Mutex<Vec<JsonValue>> = Mutex::new(Vec::new());
            let wcount = workers.min(projects.len().max(1));
            std::thread::scope(|scope| {
                for _ in 0..wcount {
                    scope.spawn(|| loop {
                        let idx = {
                            let mut g = next.lock().unwrap();
                            let cur = *g;
                            if cur >= projects.len() {
                                break;
                            }
                            *g += 1;
                            cur
                        };
                        let st = run_project_round(
                            &root,
                            &projects[idx],
                            &round_dir,
                            &frontend,
                            jobs,
                            timeout,
                            &cc,
                        );
                        collected.lock().unwrap().push(st);
                    });
                }
            });
            let mut v = collected.into_inner().unwrap();
            v.sort_by(|a, b| {
                a.get_str("project")
                    .unwrap_or("")
                    .cmp(b.get_str("project").unwrap_or(""))
            });
            v
        };

        let _ = &mut states;
        fs::write(
            round_dir.join("projects.json"),
            to_pretty_string(&JsonValue::Array(states.clone())),
        )
        .map_err(|e| format!("failed to write projects.json: {e}"))?;

        let metrics_root = round_dir.join("metrics");
        let report_dir = round_dir.join("coverage");
        summarize(&metrics_root, &report_dir, &projects, prev_metrics.as_deref())?;

        let failed_projects: Vec<JsonValue> = states
            .iter()
            .filter(|r| !r.get_bool("success").unwrap_or(false))
            .filter_map(|r| r.get_str("project").map(JsonValue::str))
            .collect();
        if !failed_projects.is_empty() {
            any_failed = true;
        }
        let status_json = JsonValue::obj([
            ("round", JsonValue::usize(index)),
            ("projects", JsonValue::arr(projects.iter().map(JsonValue::str))),
            ("failed_projects", JsonValue::Array(failed_projects)),
            (
                "previous_metrics",
                prev_metrics
                    .as_ref()
                    .map(|p| JsonValue::str(p.to_string_lossy().into_owned()))
                    .unwrap_or(JsonValue::Null),
            ),
            (
                "coverage_report",
                JsonValue::str(
                    report_dir
                        .join("coverage.md")
                        .strip_prefix(&round_dir)
                        .unwrap_or(Path::new("coverage/coverage.md"))
                        .to_string_lossy()
                        .into_owned(),
                ),
            ),
        ]);
        fs::write(round_dir.join("status.json"), to_pretty_string(&status_json))
            .map_err(|e| format!("failed to write status.json: {e}"))?;
        prev_metrics = Some(metrics_root);
    }

    Ok(if any_failed {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    })
}

// ===========================================================================
// 4. `translate update` (2-way and 3-way body-only DSL update + unified diff)
// ===========================================================================

#[derive(Debug, Clone)]
struct DslToken {
    text: String,
    start: usize,
    end: usize,
}

fn tokenize_dsl(text: &str) -> Result<Vec<DslToken>, String> {
    let bytes = text.as_bytes();
    let n = bytes.len();
    let mut pos = 0usize;
    let mut out = Vec::new();

    while pos < n {
        // Nested block comment `/- ... -/`
        if text[pos..].starts_with("/-") {
            pos += 2;
            let mut depth = 1usize;
            while pos < n && depth > 0 {
                if text[pos..].starts_with("/-") {
                    depth += 1;
                    pos += 2;
                } else if text[pos..].starts_with("-/") {
                    depth -= 1;
                    pos += 2;
                } else {
                    let ch = text[pos..].chars().next().unwrap();
                    pos += ch.len_utf8();
                }
            }
            if depth != 0 {
                return Err("unterminated block comment".to_string());
            }
            continue;
        }
        // Line comment `--[^\n]*`
        if text[pos..].starts_with("--") {
            pos += 2;
            while pos < n && bytes[pos] != b'\n' {
                pos += 1;
            }
            continue;
        }
        let ch = text[pos..].chars().next().unwrap();
        // Whitespace
        if ch.is_whitespace() {
            pos += ch.len_utf8();
            continue;
        }
        // Double-quoted string `"(?:\\.|[^"\\])*"`
        if ch == '"' {
            let start = pos;
            pos += 1;
            let mut closed = false;
            while pos < n {
                let c = text[pos..].chars().next().unwrap();
                if c == '\\' {
                    pos += 1;
                    if pos < n {
                        let esc = text[pos..].chars().next().unwrap();
                        pos += esc.len_utf8();
                    }
                } else if c == '"' {
                    pos += 1;
                    closed = true;
                    break;
                } else {
                    pos += c.len_utf8();
                }
            }
            if closed {
                out.push(DslToken {
                    text: text[start..pos].to_string(),
                    start,
                    end: pos,
                });
            } else {
                // Fallback single quote char if unterminated (matching regex fallback `.`)
                pos = start + 1;
                out.push(DslToken {
                    text: "\"".to_string(),
                    start,
                    end: pos,
                });
            }
            continue;
        }
        // Single-quoted char literal `'(?:\\.|[^'\\\n])'`
        if ch == '\'' {
            let start = pos;
            let mut try_pos = pos + 1;
            let mut matched_char = false;
            if try_pos < n {
                let next_c = text[try_pos..].chars().next().unwrap();
                if next_c == '\\' {
                    try_pos += 1;
                    if try_pos < n {
                        let esc = text[try_pos..].chars().next().unwrap();
                        try_pos += esc.len_utf8();
                        if try_pos < n && bytes[try_pos] == b'\'' {
                            try_pos += 1;
                            matched_char = true;
                        }
                    }
                } else if next_c != '\'' && next_c != '\n' {
                    try_pos += next_c.len_utf8();
                    if try_pos < n && bytes[try_pos] == b'\'' {
                        try_pos += 1;
                        matched_char = true;
                    }
                }
            }
            if matched_char {
                out.push(DslToken {
                    text: text[start..try_pos].to_string(),
                    start,
                    end: try_pos,
                });
                pos = try_pos;
                continue;
            }
        }
        // French quotes `«[^»]*»`
        if ch == '«' {
            let start = pos;
            let rest = &text[pos + ch.len_utf8()..];
            if let Some(rel_end) = rest.find('»') {
                let end = pos + ch.len_utf8() + rel_end + '»'.len_utf8();
                out.push(DslToken {
                    text: text[start..end].to_string(),
                    start,
                    end,
                });
                pos = end;
                continue;
            }
        }
        // Word + prime `[\w']+`
        if ch.is_alphanumeric() || ch == '_' || ch == '\'' {
            let start = pos;
            while pos < n {
                let c = text[pos..].chars().next().unwrap();
                if c.is_alphanumeric() || c == '_' || c == '\'' {
                    pos += c.len_utf8();
                } else {
                    break;
                }
            }
            out.push(DslToken {
                text: text[start..pos].to_string(),
                start,
                end: pos,
            });
            continue;
        }
        // Single character token
        let start = pos;
        pos += ch.len_utf8();
        out.push(DslToken {
            text: text[start..pos].to_string(),
            start,
            end: pos,
        });
    }
    Ok(out)
}

#[derive(Debug, Clone)]
struct DslFunction {
    signature: Vec<String>,
    start: usize,
    end: usize,
}

fn parse_dsl_functions(text: &str) -> Result<BTreeMap<String, DslFunction>, String> {
    let parts = tokenize_dsl(text)?;
    let mut out = BTreeMap::new();
    for (i, tok) in parts.iter().enumerate() {
        if tok.text != "c_fn" {
            continue;
        }
        let line_start = text[..tok.start].rfind('\n').map(|p| p + 1).unwrap_or(0);
        if !text[line_start..tok.start].trim().is_empty() {
            continue;
        }
        let mut j = i + 1;
        while j < parts.len() && parts[j].text != "(" {
            j += 1;
        }
        if j == parts.len() || j == i + 1 {
            return Err("missing function parameter list".to_string());
        }
        let name = parts[j - 1].text.clone();
        let mut depth: i32 = 1;
        j += 1;
        while j < parts.len() && depth > 0 {
            if parts[j].text == "(" {
                depth += 1;
            } else if parts[j].text == ")" {
                depth -= 1;
            }
            j += 1;
        }
        let signature: Vec<String> = parts[i + 1..j].iter().map(|t| t.text.clone()).collect();
        while j < parts.len() && matches!(parts[j].text.as_str(), "requires" | "modifies" | "ensures")
        {
            while j < parts.len() && parts[j].text != ";" {
                j += 1;
            }
            j += 1;
        }
        if j >= parts.len() || parts[j].text != "{" {
            return Err(format!("{name}: expected a compound function body"));
        }
        let body_start = parts[j].start;
        let mut bdepth: i32 = 1;
        j += 1;
        while j < parts.len() && bdepth > 0 {
            if parts[j].text == "{" {
                bdepth += 1;
            } else if parts[j].text == "}" {
                bdepth -= 1;
            }
            j += 1;
        }
        if bdepth != 0 || out.contains_key(&name) {
            return Err(format!("{name}: incomplete or ambiguous definition"));
        }
        out.insert(
            name,
            DslFunction {
                signature,
                start: body_start,
                end: parts[j - 1].end,
            },
        );
    }
    Ok(out)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DiffOp {
    Equal(usize, usize),
    Delete(usize),
    Insert(usize),
}

fn split_lines_keepends(s: &str) -> Vec<&str> {
    s.split_inclusive('\n').collect()
}

/// Pure-`std` Myers/LCS line diff formatted as standard unified diff (`context` lines).
pub fn unified_diff(
    before: &str,
    after: &str,
    from_file: &str,
    to_file: &str,
    context: usize,
) -> String {
    let a = split_lines_keepends(before);
    let b = split_lines_keepends(after);
    if a == b {
        return String::new();
    }

    // Trim common prefix and suffix to keep DP small on large files.
    let mut prefix = 0usize;
    while prefix < a.len() && prefix < b.len() && a[prefix] == b[prefix] {
        prefix += 1;
    }
    let mut suffix = 0usize;
    while suffix < (a.len() - prefix)
        && suffix < (b.len() - prefix)
        && a[a.len() - 1 - suffix] == b[b.len() - 1 - suffix]
    {
        suffix += 1;
    }

    let a_mid = &a[prefix..a.len() - suffix];
    let b_mid = &b[prefix..b.len() - suffix];
    let m = a_mid.len();
    let n = b_mid.len();

    // Standard LCS table on the differing middle window.
    let mut dp = vec![vec![0u32; n + 1]; m + 1];
    for i in (0..m).rev() {
        for j in (0..n).rev() {
            if a_mid[i] == b_mid[j] {
                dp[i][j] = dp[i + 1][j + 1] + 1;
            } else {
                dp[i][j] = dp[i + 1][j].max(dp[i][j + 1]);
            }
        }
    }

    let mut ops: Vec<DiffOp> = Vec::with_capacity(a.len() + b.len());
    for k in 0..prefix {
        ops.push(DiffOp::Equal(k, k));
    }
    let (mut i, mut j) = (0usize, 0usize);
    while i < m && j < n {
        if a_mid[i] == b_mid[j] {
            ops.push(DiffOp::Equal(prefix + i, prefix + j));
            i += 1;
            j += 1;
        } else if dp[i + 1][j] >= dp[i][j + 1] {
            ops.push(DiffOp::Delete(prefix + i));
            i += 1;
        } else {
            ops.push(DiffOp::Insert(prefix + j));
            j += 1;
        }
    }
    while i < m {
        ops.push(DiffOp::Delete(prefix + i));
        i += 1;
    }
    while j < n {
        ops.push(DiffOp::Insert(prefix + j));
        j += 1;
    }
    for k in 0..suffix {
        ops.push(DiffOp::Equal(a.len() - suffix + k, b.len() - suffix + k));
    }

    // Group non-Equal ops into hunks separated by > 2*context Equal ops.
    let change_indices: Vec<usize> = ops
        .iter()
        .enumerate()
        .filter_map(|(idx, op)| (!matches!(op, DiffOp::Equal(_, _))).then_some(idx))
        .collect();
    if change_indices.is_empty() {
        return String::new();
    }

    let mut hunks: Vec<(usize, usize)> = Vec::new();
    let mut h_start = change_indices[0].saturating_sub(context);
    let mut h_end = (change_indices[0] + context + 1).min(ops.len());
    for &ci in &change_indices[1..] {
        let next_start = ci.saturating_sub(context);
        let next_end = (ci + context + 1).min(ops.len());
        if next_start <= h_end {
            h_end = h_end.max(next_end);
        } else {
            hunks.push((h_start, h_end));
            h_start = next_start;
            h_end = next_end;
        }
    }
    hunks.push((h_start, h_end));

    let mut out = format!("--- {from_file}\n+++ {to_file}\n");
    for (hs, he) in hunks {
        let slice = &ops[hs..he];
        let a_count = slice
            .iter()
            .filter(|op| matches!(op, DiffOp::Equal(_, _) | DiffOp::Delete(_)))
            .count();
        let b_count = slice
            .iter()
            .filter(|op| matches!(op, DiffOp::Equal(_, _) | DiffOp::Insert(_)))
            .count();
        let a_start = slice
            .iter()
            .find_map(|op| match op {
                DiffOp::Equal(ai, _) | DiffOp::Delete(ai) => Some(*ai + 1),
                _ => None,
            })
            .unwrap_or(0);
        let b_start = slice
            .iter()
            .find_map(|op| match op {
                DiffOp::Equal(_, bi) | DiffOp::Insert(bi) => Some(*bi + 1),
                _ => None,
            })
            .unwrap_or(0);

        let fmt_range = |start: usize, count: usize| -> String {
            if count == 1 {
                format!("{start}")
            } else if count == 0 {
                format!("{},0", start.saturating_sub(1))
            } else {
                format!("{start},{count}")
            }
        };
        out.push_str(&format!(
            "@@ -{} +{} @@\n",
            fmt_range(a_start, a_count),
            fmt_range(b_start, b_count)
        ));
        for op in slice {
            match *op {
                DiffOp::Equal(ai, _) => {
                    out.push(' ');
                    out.push_str(a[ai]);
                    if !a[ai].ends_with('\n') {
                        out.push('\n');
                    }
                }
                DiffOp::Delete(ai) => {
                    out.push('-');
                    out.push_str(a[ai]);
                    if !a[ai].ends_with('\n') {
                        out.push('\n');
                    }
                }
                DiffOp::Insert(bi) => {
                    out.push('+');
                    out.push_str(b[bi]);
                    if !b[bi].ends_with('\n') {
                        out.push('\n');
                    }
                }
            }
        }
    }
    out
}

pub fn preview_update(
    original: &Path,
    generated: &Path,
    dest: &Path,
    previous: Option<&Path>,
) -> Result<(), String> {
    let before = fs::read_to_string(original)
        .map_err(|e| format!("failed to read {}: {e}", original.display()))?;
    let incoming = fs::read_to_string(generated)
        .map_err(|e| format!("failed to read {}: {e}", generated.display()))?;
    let current = parse_dsl_functions(&before)?;
    let new = parse_dsl_functions(&incoming)?;
    let baseline = match previous {
        Some(p) => Some(
            fs::read_to_string(p)
                .map_err(|e| format!("failed to read {}: {e}", p.display()))?,
        ),
        None => None,
    };
    let old_generated = match &baseline {
        Some(text) => parse_dsl_functions(text)?,
        None => BTreeMap::new(),
    };

    let mut edits: Vec<(usize, usize, String)> = Vec::new();
    let mut review: BTreeMap<String, JsonValue> = BTreeMap::new();

    for name in new.keys() {
        if !current.contains_key(name)
            && (previous.is_none() || !old_generated.contains_key(name))
        {
            review.insert(
                name.clone(),
                JsonValue::str("new upstream function requires review"),
            );
        }
    }

    for (name, old) in &current {
        let Some(nfn) = new.get(name) else {
            review.insert(name.clone(), JsonValue::str("missing definition"));
            continue;
        };
        if old.signature != nfn.signature {
            review.insert(name.clone(), JsonValue::str("signature changed"));
            continue;
        }
        let updated = &incoming[nfn.start..nfn.end];
        let current_body: Vec<String> = tokenize_dsl(&before[old.start..old.end])?
            .into_iter()
            .map(|t| t.text)
            .collect();
        let new_body: Vec<String> = tokenize_dsl(updated)?
            .into_iter()
            .map(|t| t.text)
            .collect();
        if current_body == new_body {
            continue;
        }
        if let Some(ref base_text) = baseline {
            let Some(prior) = old_generated.get(name) else {
                review.insert(
                    name.clone(),
                    JsonValue::str("baseline definition missing or signature changed"),
                );
                continue;
            };
            if prior.signature != nfn.signature {
                review.insert(
                    name.clone(),
                    JsonValue::str("baseline definition missing or signature changed"),
                );
                continue;
            }
            let old_body: Vec<String> = tokenize_dsl(&base_text[prior.start..prior.end])?
                .into_iter()
                .map(|t| t.text)
                .collect();
            if old_body == new_body {
                continue;
            }
            if old_body != current_body {
                review.insert(
                    name.clone(),
                    JsonValue::str("both upstream and maintained body differ from baseline"),
                );
                continue;
            }
        }
        edits.push((old.start, old.end, updated.to_string()));
        review.insert(name.clone(), JsonValue::str("body changed"));
    }

    let mut after = before.clone();
    edits.sort_by(|a, b| b.0.cmp(&a.0));
    for (start, end, body) in edits {
        after.replace_range(start..end, &body);
    }

    if dest.exists() {
        return Err(format!("output directory already exists: {}", dest.display()));
    }
    fs::create_dir_all(dest).map_err(|e| format!("failed to create {}: {e}", dest.display()))?;
    let orig_name = original
        .file_name()
        .ok_or("original path has no filename")?;
    let out_file = dest.join(orig_name);
    fs::write(&out_file, &after)
        .map_err(|e| format!("failed to write {}: {e}", out_file.display()))?;

    let patch = unified_diff(
        &before,
        &after,
        &original.display().to_string(),
        &out_file.display().to_string(),
        3,
    );
    fs::write(dest.join("bodies.patch"), patch)
        .map_err(|e| format!("failed to write bodies.patch: {e}"))?;
    fs::write(
        dest.join("review.json"),
        to_pretty_string(&JsonValue::Object(review)),
    )
    .map_err(|e| format!("failed to write review.json: {e}"))?;
    Ok(())
}

pub fn cmd_update(args: &[String]) -> Result<ExitCode, String> {
    let mut positional: Vec<PathBuf> = Vec::new();
    let mut previous: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                eprintln!(
                    "Usage: oss-proof translate update <original> <generated> <out> [--previous-generated <FILE>]"
                );
                return Ok(ExitCode::SUCCESS);
            }
            "--previous-generated" => {
                i += 1;
                previous = Some(PathBuf::from(
                    args.get(i).ok_or("--previous-generated requires a path")?,
                ));
            }
            other => {
                if let Some(v) = other.strip_prefix("--previous-generated=") {
                    previous = Some(PathBuf::from(v));
                } else if other.starts_with('-') {
                    return Err(format!("unknown option `{other}`"));
                } else {
                    positional.push(PathBuf::from(other));
                }
            }
        }
        i += 1;
    }
    if positional.len() != 3 {
        return Err("expected <original> <generated> <out>".to_string());
    }
    preview_update(
        &positional[0],
        &positional[1],
        &positional[2],
        previous.as_deref(),
    )?;
    Ok(ExitCode::SUCCESS)
}
