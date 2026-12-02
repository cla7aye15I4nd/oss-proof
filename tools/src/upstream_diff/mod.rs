//! `upstream-diff` — Check each moving upstream pin in `lakefile.toml` against
//! its remote's advertised default branch.
//!
//! Pure-`std` Rust replacement for `scripts/upstream_diff.py`.

use std::collections::BTreeMap;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::sync::Mutex;
use std::thread;
use std::time::{Duration, Instant};

use crate::common::toml::parse_toml;
use crate::common::{detect_repo_root, TempDirGuard, LAKEFILE_REL};

const GIT_TIMEOUT_SECS: u64 = 180;
const DEFAULT_JOBS: usize = 4;

#[derive(Debug, Clone)]
struct UpstreamTarget {
    name: String,
    url: String,
    commit: String,
    revision_policy: String,
    files: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct CheckRow {
    name: String,
    branch: String,
    pin: String,
    tip: String,
    status: String,
}

fn is_valid_project_name(name: &str) -> bool {
    !name.is_empty()
        && name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
}

fn is_full_sha(s: &str) -> bool {
    s.len() == 40
        && s.bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

struct GitOutput {
    status_code: Option<i32>,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}

fn run_git_with_timeout(
    args: &[&str],
    cwd: Option<&Path>,
    allow_protocol: &str,
    timeout: Duration,
) -> Result<GitOutput, String> {
    let mut cmd = Command::new("git");
    cmd.args(args)
        .env("GIT_TERMINAL_PROMPT", "0")
        .env("GIT_ALLOW_PROTOCOL", allow_protocol)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if let Some(dir) = cwd {
        cmd.current_dir(dir);
    }

    let mut child = cmd
        .spawn()
        .map_err(|e| format!("failed to spawn git: {e}"))?;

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
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) => {
                if start.elapsed() >= timeout {
                    let _ = child.kill();
                    let _ = child.wait();
                    let _ = out_handle.join();
                    let _ = err_handle.join();
                    return Err(format!("git {} timed out after {}s", args.join(" "), timeout.as_secs()));
                }
                thread::sleep(Duration::from_millis(25));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                let _ = out_handle.join();
                let _ = err_handle.join();
                return Err(format!("failed waiting on git: {e}"));
            }
        }
    };

    let stdout = out_handle.join().unwrap_or_default();
    let stderr = err_handle.join().unwrap_or_default();
    Ok(GitOutput {
        status_code: status.code(),
        stdout,
        stderr,
    })
}

fn git_bytes(
    args: &[&str],
    cwd: Option<&Path>,
    allow_protocol: &str,
) -> Result<Vec<u8>, (Option<i32>, String)> {
    let out = run_git_with_timeout(
        args,
        cwd,
        allow_protocol,
        Duration::from_secs(GIT_TIMEOUT_SECS),
    )
    .map_err(|e| (None, e))?;
    if out.status_code == Some(0) {
        Ok(out.stdout)
    } else {
        let stderr_str = String::from_utf8_lossy(&out.stderr).trim().to_string();
        Err((
            out.status_code,
            format!(
                "git {} exited with {:?}: {}",
                args.first().copied().unwrap_or(""),
                out.status_code,
                stderr_str
            ),
        ))
    }
}

fn parse_ls_remote_head(stdout: &str) -> Result<(String, String), String> {
    let mut branch: Option<String> = None;
    let mut tip: Option<String> = None;

    for line in stdout.lines() {
        let Some((lhs, rhs)) = line.split_once('\t') else {
            continue;
        };
        if rhs != "HEAD" {
            continue;
        }
        if let Some(rest) = lhs.strip_prefix("ref: refs/heads/") {
            if branch.is_none() {
                branch = Some(rest.to_string());
            }
        } else if is_full_sha(lhs) && tip.is_none() {
            tip = Some(lhs.to_string());
        }
    }

    match (branch, tip) {
        (Some(b), Some(t)) => Ok((b, t)),
        _ => Err("remote did not advertise a default branch and a commit".to_string()),
    }
}

fn default_head(url: &str, allow_protocol: &str) -> Result<(String, String), String> {
    let query = ["ls-remote", "--symref", "--exit-code", "--", url, "HEAD"];
    let raw = match git_bytes(&query, None, allow_protocol) {
        Ok(bytes) => bytes,
        Err((Some(128), _)) => {
            // Protocol v0 advertises HEAD in the initial response and avoids a second HTTP request.
            let mut v0_query = vec!["-c", "protocol.version=0"];
            v0_query.extend_from_slice(&query);
            git_bytes(&v0_query, None, allow_protocol).map_err(|(_, msg)| msg)?
        }
        Err((_, msg)) => return Err(msg),
    };
    let text = String::from_utf8_lossy(&raw);
    parse_ls_remote_head(&text)
}

fn save_diff(
    out: &Path,
    url: &str,
    pin: &str,
    tip: &str,
    files: &[String],
    allow_protocol: &str,
) -> Result<(), String> {
    let tmp = TempDirGuard::new("oss-proof-upstream-diff")?;
    let repo = tmp.path.as_path();

    git_bytes(&["init", "-q"], Some(repo), allow_protocol).map_err(|(_, m)| m)?;
    git_bytes(&["remote", "add", "upstream", url], Some(repo), allow_protocol)
        .map_err(|(_, m)| m)?;
    git_bytes(
        &[
            "fetch",
            "--quiet",
            "--no-tags",
            "--filter=blob:none",
            "--depth=1",
            "upstream",
            pin,
            tip,
        ],
        Some(repo),
        allow_protocol,
    )
    .map_err(|(_, m)| m)?;

    let changed = git_bytes(
        &[
            "diff",
            "--no-ext-diff",
            "--no-textconv",
            "--no-renames",
            "--name-status",
            pin,
            tip,
        ],
        Some(repo),
        allow_protocol,
    )
    .map_err(|(_, m)| m)?;
    fs::write(out.join("changed-files.txt"), changed)
        .map_err(|e| format!("failed to write changed-files.txt: {e}"))?;

    if !files.is_empty() {
        let mut diff_args: Vec<&str> = vec![
            "--literal-pathspecs",
            "diff",
            "--no-ext-diff",
            "--no-textconv",
            "--no-renames",
            pin,
            tip,
            "--",
        ];
        for f in files {
            diff_args.push(f.as_str());
        }
        let patch = git_bytes(&diff_args, Some(repo), allow_protocol).map_err(|(_, m)| m)?;
        fs::write(out.join("translated-files.patch"), patch)
            .map_err(|e| format!("failed to write translated-files.patch: {e}"))?;
    }
    Ok(())
}

fn load_targets(config_path: &Path) -> Result<Vec<UpstreamTarget>, String> {
    let content = fs::read_to_string(config_path)
        .map_err(|e| format!("failed to read {}: {e}", config_path.display()))?;
    let doc = parse_toml(&content)?;
    let upstream = doc
        .get_table("upstream")
        .ok_or_else(|| format!("missing [upstream] table in {}", config_path.display()))?;

    let mut targets: BTreeMap<String, UpstreamTarget> = BTreeMap::new();
    for (name, val) in upstream {
        let url = val
            .get_str("url")
            .ok_or_else(|| format!("upstream.{name} missing `url`"))?
            .to_string();
        let commit = val
            .get_str("commit")
            .ok_or_else(|| format!("upstream.{name} missing `commit`"))?
            .to_string();
        let revision_policy = val
            .get_str("revision-policy")
            .unwrap_or("default-branch")
            .to_string();
        let files = val.get_str_list("files").unwrap_or_default();
        targets.insert(
            name.clone(),
            UpstreamTarget {
                name: name.clone(),
                url,
                commit,
                revision_policy,
                files,
            },
        );
    }

    if let Some(translation) = doc.get_table("translation") {
        for (name, recipe) in translation {
            let Some(checkouts) = recipe.get_array("bootstrap-checkouts") else {
                continue;
            };
            let parent_files = targets
                .get(name)
                .map(|t| t.files.clone())
                .unwrap_or_default();
            for source in checkouts {
                if source.get_str("revision-policy") != Some("default-branch") {
                    continue;
                }
                let dir = source
                    .get_str("directory")
                    .ok_or_else(|| format!("translation.{name}.bootstrap-checkouts missing `directory`"))?;
                let url = source
                    .get_str("url")
                    .ok_or_else(|| format!("translation.{name}.bootstrap-checkouts.{dir} missing `url`"))?
                    .to_string();
                let commit = source
                    .get_str("commit")
                    .ok_or_else(|| format!("translation.{name}.bootstrap-checkouts.{dir} missing `commit`"))?
                    .to_string();
                let files = source
                    .get_str_list("files")
                    .unwrap_or_else(|| parent_files.clone());
                let full_name = format!("{name}-bootstrap-{dir}");
                targets.insert(
                    full_name.clone(),
                    UpstreamTarget {
                        name: full_name,
                        url,
                        commit,
                        revision_policy: "default-branch".to_string(),
                        files,
                    },
                );
            }
        }
    }

    Ok(targets.into_values().collect())
}

fn check_target(
    target: &UpstreamTarget,
    report: Option<&Path>,
    allow_protocol: &str,
) -> Result<CheckRow, String> {
    if !is_valid_project_name(&target.name) {
        return Err(format!("invalid project name `{}`", target.name));
    }
    if !is_full_sha(&target.commit) {
        return Err(format!("{} needs a full commit ID", target.name));
    }
    if target.revision_policy == "proved-pin" {
        return Ok(CheckRow {
            name: target.name.clone(),
            branch: "—".to_string(),
            pin: target.commit.clone(),
            tip: "—".to_string(),
            status: "proved pin".to_string(),
        });
    }
    if target.revision_policy != "default-branch" {
        return Err(format!(
            "{} has unknown revision-policy `{}`",
            target.name, target.revision_policy
        ));
    }

    let mut branch = "—".to_string();
    let mut tip = "—".to_string();

    match default_head(&target.url, allow_protocol) {
        Ok((b, t)) => {
            branch = b;
            tip = t;
            if target.commit == tip {
                return Ok(CheckRow {
                    name: target.name.clone(),
                    branch,
                    pin: target.commit.clone(),
                    tip,
                    status: "current".to_string(),
                });
            }
            if let Some(out_dir) = report {
                let dest = out_dir.join(&target.name);
                if let Err(e) = fs::create_dir_all(&dest)
                    .map_err(|e| format!("failed to create {}: {e}", dest.display()))
                    .and_then(|()| {
                        save_diff(
                            &dest,
                            &target.url,
                            &target.commit,
                            &tip,
                            &target.files,
                            allow_protocol,
                        )
                    })
                {
                    println!("{}: {e}", target.name);
                    return Ok(CheckRow {
                        name: target.name.clone(),
                        branch,
                        pin: target.commit.clone(),
                        tip,
                        status: "check failed".to_string(),
                    });
                }
            }
            Ok(CheckRow {
                name: target.name.clone(),
                branch,
                pin: target.commit.clone(),
                tip,
                status: "different".to_string(),
            })
        }
        Err(e) => {
            println!("{}: {e}", target.name);
            Ok(CheckRow {
                name: target.name.clone(),
                branch,
                pin: target.commit.clone(),
                tip,
                status: "check failed".to_string(),
            })
        }
    }
}

fn check_all_parallel(
    targets: &[UpstreamTarget],
    report: Option<&Path>,
    allow_protocol: &str,
    jobs: usize,
) -> Result<Vec<CheckRow>, String> {
    if targets.is_empty() {
        return Ok(Vec::new());
    }
    let worker_count = jobs.max(1).min(targets.len());
    if worker_count == 1 {
        let mut rows = Vec::with_capacity(targets.len());
        for t in targets {
            rows.push(check_target(t, report, allow_protocol)?);
        }
        return Ok(rows);
    }

    let next_idx = Mutex::new(0usize);
    let slots: Vec<Mutex<Option<Result<CheckRow, String>>>> =
        (0..targets.len()).map(|_| Mutex::new(None)).collect();

    thread::scope(|s| {
        for _ in 0..worker_count {
            let next_idx = &next_idx;
            let slots = &slots;
            s.spawn(move || loop {
                let idx = {
                    let mut g = next_idx.lock().unwrap();
                    if *g >= targets.len() {
                        break;
                    }
                    let cur = *g;
                    *g += 1;
                    cur
                };
                let res = check_target(&targets[idx], report, allow_protocol);
                *slots[idx].lock().unwrap() = Some(res);
            });
        }
    });

    let mut rows = Vec::with_capacity(targets.len());
    for slot in slots {
        let res = slot
            .into_inner()
            .unwrap()
            .ok_or_else(|| "internal error: missing worker slot".to_string())?;
        rows.push(res?);
    }
    Ok(rows)
}

fn render_markdown_table(rows: &[CheckRow]) -> String {
    let mut lines = Vec::with_capacity(rows.len() + 2);
    lines.push("| Library or bootstrap source | Default branch | Pin | Remote HEAD | Result |".to_string());
    lines.push("| --- | --- | --- | --- | --- |".to_string());
    for r in rows {
        lines.push(format!(
            "| {} | `{}` | `{}` | `{}` | {} |",
            r.name, r.branch, r.pin, r.tip, r.status
        ));
    }
    let mut s = lines.join("\n");
    s.push('\n');
    s
}

#[derive(Debug, Default)]
struct CliArgs {
    config: Option<PathBuf>,
    report: Option<PathBuf>,
    jobs: Option<usize>,
    help: bool,
}

fn print_usage() {
    eprintln!(
        "\
Usage: oss-proof upstream-diff [OPTIONS]

Check each moving upstream pin in lakefile.toml against the remote's
advertised default branch.

Options:
  --config <PATH>  Path to lakefile.toml (default: <repo>/lakefile.toml)
  --report <DIR>   Save summary.md and per-library diffs in a new or empty directory
  --jobs <N>       Parallel git ls-remote workers (default: {DEFAULT_JOBS})
  -h, --help       Show this help message"
    );
}

fn parse_args(args: &[String]) -> Result<CliArgs, String> {
    let mut cli = CliArgs::default();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                cli.help = true;
                return Ok(cli);
            }
            "--config" => {
                i += 1;
                let v = args.get(i).ok_or("--config requires a path")?;
                cli.config = Some(PathBuf::from(v));
            }
            "--report" => {
                i += 1;
                let v = args.get(i).ok_or("--report requires a directory path")?;
                cli.report = Some(PathBuf::from(v));
            }
            "--jobs" => {
                i += 1;
                let v = args.get(i).ok_or("--jobs requires a positive integer")?;
                let n: usize = v.parse().map_err(|_| format!("invalid --jobs `{v}`"))?;
                if n == 0 {
                    return Err("--jobs must be >= 1".to_string());
                }
                cli.jobs = Some(n);
            }
            other => {
                if let Some(v) = other.strip_prefix("--config=") {
                    cli.config = Some(PathBuf::from(v));
                } else if let Some(v) = other.strip_prefix("--report=") {
                    cli.report = Some(PathBuf::from(v));
                } else if let Some(v) = other.strip_prefix("--jobs=") {
                    let n: usize = v.parse().map_err(|_| format!("invalid --jobs `{v}`"))?;
                    if n == 0 {
                        return Err("--jobs must be >= 1".to_string());
                    }
                    cli.jobs = Some(n);
                } else {
                    return Err(format!("unknown argument `{other}` (try --help)"));
                }
            }
        }
        i += 1;
    }
    Ok(cli)
}

fn run_with_protocol(cli: CliArgs, allow_protocol: &str) -> Result<ExitCode, String> {
    if cli.help {
        print_usage();
        return Ok(ExitCode::SUCCESS);
    }

    let config_path = match cli.config {
        Some(p) => p,
        None => detect_repo_root(None)?.join(LAKEFILE_REL),
    };

    if let Some(ref rep) = cli.report {
        fs::create_dir_all(rep)
            .map_err(|e| format!("failed to create --report {}: {e}", rep.display()))?;
        let mut rd = fs::read_dir(rep)
            .map_err(|e| format!("failed to read --report {}: {e}", rep.display()))?;
        if rd.next().is_some() {
            return Err("--report must be empty".to_string());
        }
    }

    let targets = load_targets(&config_path)?;
    let jobs = cli.jobs.unwrap_or(DEFAULT_JOBS);
    let rows = check_all_parallel(&targets, cli.report.as_deref(), allow_protocol, jobs)?;
    let summary = render_markdown_table(&rows);
    print!("{summary}");
    if let Some(ref rep) = cli.report {
        fs::write(rep.join("summary.md"), &summary)
            .map_err(|e| format!("failed to write summary.md: {e}"))?;
    }

    let any_failed = rows
        .iter()
        .any(|r| r.status != "current" && r.status != "proved pin");
    if any_failed {
        Ok(ExitCode::from(1))
    } else {
        Ok(ExitCode::SUCCESS)
    }
}

pub fn run_from_args(args: &[String]) -> ExitCode {
    let cli = match parse_args(args) {
        Ok(c) => c,
        Err(msg) => {
            eprintln!("error: {msg}");
            return ExitCode::from(2);
        }
    };
    match run_with_protocol(cli, "https") {
        Ok(code) => code,
        Err(msg) => {
            eprintln!("error: {msg}");
            ExitCode::from(2)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_parse_ls_remote_head() {
        let sample = "\
ref: refs/heads/main\tHEAD
0123456789abcdef0123456789abcdef01234567\tHEAD
";
        let (branch, tip) = parse_ls_remote_head(sample).unwrap();
        assert_eq!(branch, "main");
        assert_eq!(tip, "0123456789abcdef0123456789abcdef01234567");

        assert!(parse_ls_remote_head("0123456789abcdef0123456789abcdef01234567\tHEAD\n").is_err());
        assert!(parse_ls_remote_head("ref: refs/heads/main\tHEAD\n").is_err());
    }

    #[test]
    fn test_load_real_lakefile_targets() {
        let root = detect_repo_root(None).expect("repo root");
        let targets = load_targets(&root.join("lakefile.toml")).expect("load targets");
        // 15 upstream libraries + 1 default-branch bootstrap checkout (libunistring-bootstrap-gnulib)
        assert_eq!(targets.len(), 16);
        let zlib = targets.iter().find(|t| t.name == "zlib").unwrap();
        assert_eq!(zlib.revision_policy, "proved-pin");
        let gnulib = targets
            .iter()
            .find(|t| t.name == "libunistring-bootstrap-gnulib")
            .unwrap();
        assert_eq!(gnulib.revision_policy, "default-branch");
        assert_eq!(gnulib.files.len(), 592);
        assert!(gnulib.files.iter().any(|f| f == "lib/unistr/u32-check.c"));
    }

    fn git_ok(dir: &Path, args: &[&str]) -> String {
        let out = Command::new("git")
            .args(args)
            .current_dir(dir)
            .env("GIT_AUTHOR_NAME", "test")
            .env("GIT_AUTHOR_EMAIL", "test@example.com")
            .env("GIT_COMMITTER_NAME", "test")
            .env("GIT_COMMITTER_EMAIL", "test@example.com")
            .output()
            .expect("spawn git");
        assert!(
            out.status.success(),
            "git {:?} failed: {}",
            args,
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).trim().to_string()
    }

    #[test]
    fn test_end_to_end_local_git_repos_and_report() {
        let tmp = TempDirGuard::new("oss-proof-udiff-test").unwrap();
        let repo_a = tmp.path.join("repo_a");
        fs::create_dir_all(&repo_a).unwrap();
        git_ok(&repo_a, &["init", "-b", "main"]);
        fs::write(repo_a.join("tracked.c"), "int f(void) { return 1; }\n").unwrap();
        fs::write(repo_a.join("other.c"), "int g(void) { return 0; }\n").unwrap();
        git_ok(&repo_a, &["add", "."]);
        git_ok(&repo_a, &["commit", "-m", "init"]);
        let c1 = git_ok(&repo_a, &["rev-parse", "HEAD"]);

        fs::write(repo_a.join("tracked.c"), "int f(void) { return 2; }\n").unwrap();
        fs::write(repo_a.join("other.c"), "int g(void) { return 3; }\n").unwrap();
        git_ok(&repo_a, &["add", "."]);
        git_ok(&repo_a, &["commit", "-m", "update"]);
        let c2 = git_ok(&repo_a, &["rev-parse", "HEAD"]);

        // Make a bare clone to serve over file://
        let bare = tmp.path.join("bare.git");
        git_ok(
            &tmp.path,
            &["clone", "--bare", repo_a.to_str().unwrap(), bare.to_str().unwrap()],
        );
        let url = format!("file://{}", bare.display());

        let cfg_path = tmp.path.join("test_lakefile.toml");
        let cfg = format!(
            r#"
[upstream.lib_current]
url = "{url}"
commit = "{c2}"
files = ["tracked.c"]

[upstream.lib_stale]
url = "{url}"
commit = "{c1}"
files = ["tracked.c"]

[upstream.lib_proved]
revision-policy = "proved-pin"
url = "{url}"
commit = "{c1}"
"#
        );
        fs::write(&cfg_path, cfg).unwrap();

        let report_dir = tmp.path.join("report");
        let cli = CliArgs {
            config: Some(cfg_path.clone()),
            report: Some(report_dir.clone()),
            jobs: Some(2),
            help: false,
        };
        let code = run_with_protocol(cli, "file").unwrap();
        assert_eq!(code, ExitCode::from(1)); // lib_stale is different

        let summary = fs::read_to_string(report_dir.join("summary.md")).unwrap();
        assert!(summary.contains(&format!("| lib_current | `main` | `{c2}` | `{c2}` | current |")));
        assert!(summary.contains(&format!("| lib_stale | `main` | `{c1}` | `{c2}` | different |")));
        assert!(summary.contains(&format!("| lib_proved | `—` | `{c1}` | `—` | proved pin |")));

        let changed = fs::read_to_string(report_dir.join("lib_stale/changed-files.txt")).unwrap();
        assert!(changed.contains("tracked.c"));
        assert!(changed.contains("other.c"));

        let patch = fs::read_to_string(report_dir.join("lib_stale/translated-files.patch")).unwrap();
        assert!(patch.contains("tracked.c"));
        assert!(patch.contains("return 2;"));
        assert!(!patch.contains("other.c"));

        // Non-empty report directory must be rejected
        let cli_non_empty = CliArgs {
            config: Some(cfg_path),
            report: Some(report_dir),
            jobs: Some(1),
            help: false,
        };
        assert!(run_with_protocol(cli_non_empty, "file").is_err());
    }
}
