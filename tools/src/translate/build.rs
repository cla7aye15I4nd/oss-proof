//! Reference build preparation, frontend staging, and compiler-command capture.
//!
//! Pure-`std` Rust replacement for `scripts/translation_build.py` and `scripts/translation_cc.py`.

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
#[cfg(unix)]
use std::os::unix::process::CommandExt;

use crate::common::detect_repo_root;
use crate::common::toml::TomlValue;
use crate::compression_objects::targets as compression_targets;
use crate::proof_driver::json::{self, to_pretty_string, JsonValue};

use super::ar::resolve_path;
use super::shard::{compute_c2lean_hash, load_lakefile};

static CC_FRAG_SEQ: AtomicU64 = AtomicU64::new(0);

pub fn which(bin: &str) -> Option<PathBuf> {
    let p = Path::new(bin);
    if p.components().count() > 1 {
        return p.is_file().then(|| p.to_path_buf());
    }
    let path_env = env::var_os("PATH")?;
    for dir in env::split_paths(&path_env) {
        let cand = dir.join(bin);
        if cand.is_file() {
            return Some(cand);
        }
    }
    None
}

pub fn find_cargo() -> Result<PathBuf, String> {
    if let Ok(c) = env::var("CARGO") {
        if !c.is_empty() {
            return Ok(PathBuf::from(c));
        }
    }
    if let Some(p) = which("cargo") {
        return Ok(p);
    }
    if let Ok(home) = env::var("HOME") {
        let home_cargo = PathBuf::from(home).join(".cargo/bin/cargo");
        if home_cargo.is_file() {
            return Ok(home_cargo);
        }
    }
    Err("cargo executable missing; required to build tools/Cargo.toml".to_string())
}

pub fn resolve_oss_proof_binary(root: &Path, frontend: Option<&Path>) -> PathBuf {
    let default_bin = root.join("tools/target/release/oss-proof");
    let Some(fe) = frontend else {
        return default_bin;
    };
    if fe.is_file() {
        return fe.to_path_buf();
    }
    for cand in [fe.join("oss-proof"), fe.join("target/release/oss-proof")] {
        if cand.is_file() {
            return cand;
        }
    }
    fe.join("oss-proof")
}

pub fn build_frontend(root: &Path, dest: &Path) -> Result<String, String> {
    let cargo = find_cargo()?;
    let manifest = root.join("tools/Cargo.toml");
    let status = Command::new(&cargo)
        .args(["build", "--release", "--manifest-path"])
        .arg(&manifest)
        .current_dir(root)
        .status()
        .map_err(|e| format!("failed to run cargo build: {e}"))?;
    if !status.success() {
        return Err(format!("cargo build failed with {:?}", status.code()));
    }
    let digest = compute_c2lean_hash(root)?;
    fs::create_dir_all(dest)
        .map_err(|e| format!("failed to create {}: {e}", dest.display()))?;
    let built_bin = root.join("tools/target/release/oss-proof");
    let staged = dest.join("oss-proof");
    if resolve_path(&staged) != resolve_path(&built_bin) {
        fs::copy(&built_bin, &staged)
            .map_err(|e| format!("failed to stage {}: {e}", staged.display()))?;
        #[cfg(unix)]
        if let Ok(meta) = fs::metadata(&built_bin) {
            let _ = fs::set_permissions(&staged, meta.permissions());
        }
    }
    fs::write(dest.join("c2lean.sha256"), format!("{digest}\n"))
        .map_err(|e| format!("failed to write c2lean.sha256: {e}"))?;
    Ok(digest)
}

pub fn verify_frontend(root: &Path, dest: Option<&Path>) -> Result<String, String> {
    let digest = compute_c2lean_hash(root)?;
    let binary = resolve_oss_proof_binary(root, dest);
    if !binary.is_file() {
        return Err(
            "oss-proof binary missing; run `oss-proof translate build frontend <dir>`".to_string(),
        );
    }
    if let Some(fe_dir) = dest {
        let stamp = fe_dir.join("c2lean.sha256");
        if stamp.is_file() {
            let recorded = fs::read_to_string(&stamp)
                .map_err(|e| format!("failed to read {}: {e}", stamp.display()))?;
            if recorded.trim() != digest {
                return Err("frontend sources changed; rebuild the frontend directory".to_string());
            }
        }
    }
    Ok(digest)
}

fn run_checked(
    program: &str,
    args: &[String],
    cwd: Option<&Path>,
    extra_env: Option<&BTreeMap<String, String>>,
) -> Result<(), String> {
    let mut cmd = Command::new(program);
    cmd.args(args);
    if let Some(dir) = cwd {
        cmd.current_dir(dir);
    }
    if let Some(envs) = extra_env {
        cmd.envs(envs);
    }
    let status = cmd
        .status()
        .map_err(|e| format!("failed to run `{program}`: {e}"))?;
    if !status.success() {
        return Err(format!(
            "command `{program} {}` exited with {:?}",
            args.join(" "),
            status.code()
        ));
    }
    Ok(())
}

fn is_full_hex_sha(s: &str) -> bool {
    s.len() == 40
        && s.bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

fn checkout(
    root: &Path,
    dest: &Path,
    url: &str,
    commit: &str,
    cache: &Path,
    patch: Option<&str>,
    mirrors: &[String],
) -> Result<(), String> {
    if !is_full_hex_sha(commit) {
        return Err("an upstream checkout needs a full commit ID".to_string());
    }
    fs::create_dir_all(dest)
        .map_err(|e| format!("failed to create {}: {e}", dest.display()))?;
    run_checked(
        "git",
        &["init".into(), "-q".into(), dest.to_string_lossy().into_owned()],
        None,
        None,
    )?;

    let local_ok = Command::new("git")
        .args(["-C", &cache.to_string_lossy(), "cat-file", "-e", &format!("{commit}^{{commit}}")])
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .map(|s| s.success())
        .unwrap_or(false);

    let mut sources = Vec::new();
    if local_ok {
        sources.push(cache.to_string_lossy().into_owned());
    }
    sources.push(url.to_string());
    sources.extend(mirrors.iter().cloned());

    let mut last_err = None;
    for src in &sources {
        match run_checked(
            "git",
            &[
                "-C".into(),
                dest.to_string_lossy().into_owned(),
                "fetch".into(),
                "-q".into(),
                "--depth=1".into(),
                src.clone(),
                commit.to_string(),
            ],
            None,
            None,
        ) {
            Ok(()) => {
                last_err = None;
                break;
            }
            Err(e) => last_err = Some(e),
        }
    }
    if let Some(e) = last_err {
        return Err(e);
    }

    run_checked(
        "git",
        &[
            "-C".into(),
            dest.to_string_lossy().into_owned(),
            "-c".into(),
            "advice.detachedHead=false".into(),
            "checkout".into(),
            "-q".into(),
            "--detach".into(),
            commit.to_string(),
        ],
        None,
        None,
    )?;

    if let Some(patch_rel) = patch {
        run_checked(
            "git",
            &[
                "-C".into(),
                dest.to_string_lossy().into_owned(),
                "apply".into(),
                root.join(patch_rel).to_string_lossy().into_owned(),
            ],
            None,
            None,
        )?;
    }
    Ok(())
}

/// Simple `*` glob matching on path segments (handles patterns like `lib/lib*.a`, `*.o.json`).
pub fn glob_match(pattern: &str, text: &str) -> bool {
    let pb = pattern.as_bytes();
    let tb = text.as_bytes();
    let (mut pi, mut ti) = (0usize, 0usize);
    let mut star_pi: Option<usize> = None;
    let mut star_ti = 0usize;

    while ti < tb.len() {
        if pi < pb.len() && (pb[pi] == b'?' || pb[pi] == tb[ti]) {
            pi += 1;
            ti += 1;
        } else if pi < pb.len() && pb[pi] == b'*' {
            star_pi = Some(pi);
            star_ti = ti;
            pi += 1;
        } else if let Some(sp) = star_pi {
            pi = sp + 1;
            star_ti += 1;
            ti = star_ti;
        } else {
            return false;
        }
    }
    while pi < pb.len() && pb[pi] == b'*' {
        pi += 1;
    }
    pi == pb.len()
}

pub fn expand_glob(base: &Path, pattern: &str) -> Vec<PathBuf> {
    let norm = pattern.replace('\\', "/");
    let segs: Vec<&str> = norm.split('/').filter(|s| !s.is_empty()).collect();
    let mut current = vec![base.to_path_buf()];

    for seg in segs {
        let mut next = Vec::new();
        for dir in &current {
            if seg.contains('*') || seg.contains('?') {
                let Ok(rd) = fs::read_dir(dir) else {
                    continue;
                };
                let mut matched = Vec::new();
                for entry in rd.flatten() {
                    if let Some(name) = entry.file_name().to_str() {
                        if glob_match(seg, name) {
                            matched.push(entry.path());
                        }
                    }
                }
                matched.sort();
                next.extend(matched);
            } else {
                let p = dir.join(seg);
                if p.exists() {
                    next.push(p);
                }
            }
        }
        current = next;
    }
    current.sort();
    current
}

fn find_files_ending_with(root: &Path, suffix: &str) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let Ok(rd) = fs::read_dir(&dir) else {
            continue;
        };
        for entry in rd.flatten() {
            let p = entry.path();
            if p.is_dir() {
                stack.push(p);
            } else if p.is_file() {
                if let Some(name) = p.file_name().and_then(|s| s.to_str()) {
                    if name.ends_with(suffix) {
                        out.push(p);
                    }
                }
            }
        }
    }
    out.sort();
    out
}

fn parse_mj_fragments(files: &[PathBuf]) -> Result<Vec<JsonValue>, String> {
    let mut entries = Vec::new();
    for f in files {
        let text = fs::read_to_string(f)
            .map_err(|e| format!("failed to read {}: {e}", f.display()))?;
        let trimmed = text.trim_end();
        if trimmed.is_empty() {
            continue;
        }
        let body = trimmed.strip_suffix(',').unwrap_or(trimmed);
        entries.push(json::parse(body)?);
    }
    Ok(entries)
}

fn create_cc_wrapper(build_dir: &Path) -> Result<PathBuf, String> {
    let exe = env::current_exe().map_err(|e| format!("failed to locate current exe: {e}"))?;
    let wrapper = build_dir.join("translation-cc.sh");
    let exe_escaped = exe.to_string_lossy().replace('\'', "'\\''");
    let script = format!("#!/bin/sh\nexec '{exe_escaped}' translate cc \"$@\"\n");
    fs::write(&wrapper, script)
        .map_err(|e| format!("failed to write {}: {e}", wrapper.display()))?;
    #[cfg(unix)]
    fs::set_permissions(&wrapper, fs::Permissions::from_mode(0o755))
        .map_err(|e| format!("failed to chmod {}: {e}", wrapper.display()))?;
    Ok(wrapper)
}

fn configured_make(
    root: &Path,
    source: &Path,
    build: &Path,
    recipe: &TomlValue,
    cc: &str,
    jobs: usize,
    pins: &BTreeMap<String, TomlValue>,
) -> Result<Vec<PathBuf>, String> {
    let work = source.join(recipe.get_str("directory").unwrap_or("."));
    fs::create_dir_all(build)
        .map_err(|e| format!("failed to create {}: {e}", build.display()))?;
    let fragments = build.join("fragments");
    fs::create_dir_all(&fragments)
        .map_err(|e| format!("failed to create {}: {e}", fragments.display()))?;

    let cc_wrapper = create_cc_wrapper(build)?;
    let std_pin = pins
        .get("clang-standard")
        .and_then(TomlValue::as_str)
        .unwrap_or("gnu17");
    let target_pin = pins
        .get("clang-target")
        .and_then(TomlValue::as_str)
        .unwrap_or("x86_64-unknown-linux-gnu");
    let cflags = recipe
        .get_str_list("cflags")
        .unwrap_or_default()
        .join(" ")
        .replace("{standard}", std_pin);

    let mut envs: BTreeMap<String, String> = env::vars().collect();
    if let Some(env_tbl) = recipe.get_table("environment") {
        for (k, v) in env_tbl {
            if let Some(s) = v.as_str() {
                envs.insert(k.clone(), s.to_string());
            }
        }
    }
    envs.insert("TRANSLATION_CLANG".into(), cc.to_string());
    envs.insert("CC".into(), cc_wrapper.to_string_lossy().into_owned());
    envs.insert("CFLAGS".into(), cflags);
    envs.insert("TRANSLATION_TARGET".into(), target_pin.to_string());
    envs.insert(
        "TRANSLATION_SOURCE".into(),
        source.to_string_lossy().into_owned(),
    );
    envs.insert("SOURCE_DATE_EPOCH".into(), "0".into());

    if let Some(helpers) = recipe.get_array("bootstrap-checkouts") {
        for helper in helpers {
            let name = helper
                .get_str("directory")
                .ok_or("bootstrap-checkout missing `directory`")?;
            if Path::new(name).file_name().and_then(|s| s.to_str()) != Some(name)
                || matches!(name, "" | "." | "..")
            {
                return Err("bootstrap checkout must be a single directory name".to_string());
            }
            let url = helper.get_str("url").ok_or("bootstrap-checkout missing `url`")?;
            let commit = helper
                .get_str("commit")
                .ok_or("bootstrap-checkout missing `commit`")?;
            let mirrors = helper.get_str_list("mirrors").unwrap_or_default();
            let helper_dest = work.join(name);
            checkout(
                root,
                &helper_dest,
                url,
                commit,
                &root.join("build/upstream").join(name),
                None,
                &mirrors,
            )?;
            if let Some(var) = helper.get_str("environment-variable") {
                envs.insert(var.to_string(), helper_dest.to_string_lossy().into_owned());
            }
        }
    }

    if let Some(boot_cmds) = recipe.get_array("bootstrap") {
        for cmd_val in boot_cmds {
            let arr: Vec<String> = cmd_val
                .as_array()
                .ok_or("bootstrap command must be an array")?
                .iter()
                .filter_map(|v| v.as_str().map(String::from))
                .collect();
            if !arr.is_empty() {
                run_checked(&arr[0], &arr[1..], Some(&work), Some(&envs))?;
            }
        }
    }

    let cfg_cmd = recipe
        .get_str_list("configure")
        .ok_or("configure recipe missing `configure`")?;
    run_checked(&cfg_cmd[0], &cfg_cmd[1..], Some(&work), Some(&envs))?;

    envs.insert(
        "TRANSLATION_FRAGMENTS".into(),
        fragments.to_string_lossy().into_owned(),
    );
    if let Some(make_cmds) = recipe.get_array("make") {
        for mval in make_cmds {
            let mut margs = vec![format!("-j{jobs}")];
            if let Some(arr) = mval.as_array() {
                for a in arr {
                    if let Some(s) = a.as_str() {
                        margs.push(s.to_string());
                    }
                }
            }
            run_checked("make", &margs, Some(&work), Some(&envs))?;
        }
    }

    let frag_files = find_files_ending_with(&fragments, ".json");
    let entries = parse_mj_fragments(&frag_files)?;
    if entries.is_empty() {
        return Err("the configured build produced no Clang compilation records".to_string());
    }
    fs::write(
        build.join("compile_commands.json"),
        to_pretty_string(&JsonValue::Array(entries)),
    )
    .map_err(|e| format!("failed to write compile_commands.json: {e}"))?;

    let mut archives = Vec::new();
    for pattern in recipe.get_str_list("archives").unwrap_or_default() {
        let found = expand_glob(&work, &pattern);
        if found.is_empty() {
            return Err(format!("no built archive matches {pattern}"));
        }
        archives.extend(found);
    }
    Ok(archives)
}

pub fn prepare(
    root: &Path,
    project: &str,
    out: &Path,
    cc_arg: &str,
    jobs: usize,
    cfg: &TomlValue,
) -> Result<(), String> {
    let pins = cfg.get_table("pins").ok_or("missing [pins] in lakefile.toml")?;
    let cc_path = which(cc_arg).ok_or("Clang executable missing")?;
    let cc = cc_path.to_string_lossy().into_owned();
    let triple = pins
        .get("clang-target")
        .and_then(TomlValue::as_str)
        .ok_or("missing pins.clang-target")?;
    let expected_ver = pins
        .get("clang-version")
        .and_then(TomlValue::as_str)
        .ok_or("missing pins.clang-version")?;

    let ver_out = Command::new(&cc)
        .arg("--version")
        .output()
        .map_err(|e| format!("failed to run {cc} --version: {e}"))?;
    let version = String::from_utf8_lossy(&ver_out.stdout)
        .lines()
        .next()
        .unwrap_or("")
        .to_string();
    if version != expected_ver {
        return Err(format!("expected {expected_ver}, found {version}"));
    }

    let upstream = cfg
        .get_table("upstream")
        .and_then(|t| t.get(project))
        .ok_or_else(|| format!("missing [upstream.{project}]"))?;
    let source = out.join("source");
    let build = out.join("reference");
    checkout(
        root,
        &source,
        upstream.get_str("url").ok_or("missing upstream url")?,
        upstream.get_str("commit").ok_or("missing upstream commit")?,
        &root.join("build/upstream").join(project),
        upstream.get_str("patch"),
        &upstream.get_str_list("mirrors").unwrap_or_default(),
    )?;

    let flags = format!(
        "--target={triple} \"-ffile-prefix-map={}=/src\"",
        source.display()
    );
    let recipe = cfg
        .get_table("translation")
        .and_then(|t| t.get(project))
        .ok_or_else(|| format!("missing [translation.{project}]"))?;
    let system = recipe
        .get_str("build-system")
        .ok_or("missing build-system")?;

    if let Some(submods) = recipe.get_str_list("submodules") {
        if !submods.is_empty() {
            let mut args = vec![
                "-C".into(),
                source.to_string_lossy().into_owned(),
                "submodule".into(),
                "update".into(),
                "--init".into(),
                "--depth=1".into(),
                "--".into(),
            ];
            args.extend(submods);
            run_checked("git", &args, None, None)?;
        }
    }

    let archives: Vec<PathBuf> = match system {
        "configure" => configured_make(root, &source, &build, recipe, &cc, jobs, pins)?,
        "meson" => {
            let mut envs: BTreeMap<String, String> = env::vars().collect();
            envs.insert("CC".into(), cc.clone());
            envs.insert("CFLAGS".into(), flags.clone());
            let mut setup_args = vec![
                "setup".into(),
                build.to_string_lossy().into_owned(),
                source.to_string_lossy().into_owned(),
                "--default-library=static".into(),
                "--buildtype=release".into(),
            ];
            setup_args.extend(recipe.get_str_list("options").unwrap_or_default());
            run_checked("meson", &setup_args, None, Some(&envs))?;

            let mut comp_args = vec![
                "compile".into(),
                "-C".into(),
                build.to_string_lossy().into_owned(),
                "-j".into(),
                jobs.to_string(),
            ];
            comp_args.extend(recipe.get_str_list("targets").unwrap_or_default());
            run_checked("meson", &comp_args, None, None)?;

            recipe
                .get_str_list("archives")
                .unwrap_or_default()
                .into_iter()
                .map(|p| build.join(p))
                .collect()
        }
        "make" => {
            let work = source.join(recipe.get_str("directory").unwrap_or("."));
            let flags_var = recipe
                .get_str("compile-flags-variable")
                .ok_or("make recipe missing compile-flags-variable")?;
            let mut margs = vec![
                "-C".into(),
                work.to_string_lossy().into_owned(),
                format!("-j{jobs}"),
            ];
            margs.extend(recipe.get_str_list("targets").unwrap_or_default());
            margs.extend(recipe.get_str_list("options").unwrap_or_default());
            margs.push(format!("CC={cc}"));
            margs.push(format!("{flags_var}={flags} -MJ $@.json"));
            run_checked("make", &margs, None, None)?;
            fs::create_dir_all(&build)
                .map_err(|e| format!("failed to create {}: {e}", build.display()))?;
            let frags = find_files_ending_with(&work, ".o.json");
            let entries = parse_mj_fragments(&frags)?;
            fs::write(
                build.join("compile_commands.json"),
                to_pretty_string(&JsonValue::Array(entries)),
            )
            .map_err(|e| format!("failed to write compile_commands.json: {e}"))?;
            recipe
                .get_str_list("archives")
                .unwrap_or_default()
                .into_iter()
                .map(|p| work.join(p))
                .collect()
        }
        "cmake" | "compression" => {
            let (subdir, options, names) = if system == "compression" {
                let (s, o, n) = compression_targets(project, "full")?;
                (s.to_string(), o, n)
            } else {
                (
                    recipe.get_str("directory").unwrap_or(".").to_string(),
                    recipe.get_str_list("options").unwrap_or_default(),
                    recipe.get_str_list("targets").unwrap_or_default(),
                )
            };
            let mut cfg_args = vec![
                "-S".into(),
                source.join(&subdir).to_string_lossy().into_owned(),
                "-B".into(),
                build.to_string_lossy().into_owned(),
                "-DCMAKE_BUILD_TYPE=Release".into(),
                "-DCMAKE_EXPORT_COMPILE_COMMANDS=ON".into(),
                format!("-DCMAKE_C_COMPILER={cc}"),
                format!("-DCMAKE_C_FLAGS={flags}"),
                format!("-DCMAKE_ASM_COMPILER={cc}"),
                format!("-DCMAKE_ASM_COMPILER_TARGET={triple}"),
            ];
            cfg_args.extend(options);
            run_checked("cmake", &cfg_args, None, None)?;

            let mut bld_args = vec![
                "--build".into(),
                build.to_string_lossy().into_owned(),
                "--parallel".into(),
                jobs.to_string(),
                "--target".into(),
            ];
            bld_args.extend(names.iter().cloned());
            run_checked("cmake", &bld_args, None, None)?;

            if system == "compression" {
                let mut found = Vec::new();
                for name in names {
                    let filename = if name == "libzstd_static" {
                        "libzstd.a".to_string()
                    } else {
                        format!("lib{name}.a")
                    };
                    let matches: Vec<PathBuf> = find_files_ending_with(&build, &filename)
                        .into_iter()
                        .filter(|p| {
                            p.file_name().and_then(|s| s.to_str()) == Some(filename.as_str())
                        })
                        .collect();
                    if matches.len() != 1 {
                        return Err(format!("expected 1 `{filename}` in {}", build.display()));
                    }
                    found.push(matches.into_iter().next().unwrap());
                }
                found
            } else {
                recipe
                    .get_str_list("archives")
                    .unwrap_or_default()
                    .into_iter()
                    .map(|p| build.join(p))
                    .collect()
            }
        }
        other => return Err(format!("unknown build system `{other}`")),
    };

    if archives.is_empty() || !archives.iter().all(|p| p.is_file()) {
        return Err("configured archive missing from the completed build".to_string());
    }

    let mut manifest: BTreeMap<String, JsonValue> = BTreeMap::new();
    manifest.insert("project".into(), JsonValue::str(project));
    manifest.insert(
        "commit".into(),
        JsonValue::str(upstream.get_str("commit").unwrap_or("")),
    );
    manifest.insert("compiler".into(), JsonValue::str(&version));
    manifest.insert("target".into(), JsonValue::str(triple));
    manifest.insert(
        "source".into(),
        JsonValue::str(source.to_string_lossy().into_owned()),
    );
    manifest.insert(
        "database".into(),
        JsonValue::str(build.join("compile_commands.json").to_string_lossy().into_owned()),
    );
    manifest.insert(
        "archives".into(),
        JsonValue::arr(
            archives
                .iter()
                .map(|p| JsonValue::str(p.to_string_lossy().into_owned())),
        ),
    );
    if let Some(helpers) = recipe.get_array("bootstrap-checkouts") {
        if !helpers.is_empty() {
            let mut bm = BTreeMap::new();
            for h in helpers {
                if let (Some(d), Some(c)) = (h.get_str("directory"), h.get_str("commit")) {
                    bm.insert(d.to_string(), JsonValue::str(c));
                }
            }
            manifest.insert("bootstrap_commits".into(), JsonValue::Object(bm));
        }
    }

    fs::write(
        out.join("build.json"),
        to_pretty_string(&JsonValue::Object(manifest)),
    )
    .map_err(|e| format!("failed to write build.json: {e}"))?;
    Ok(())
}

/// Forward a configured build's CC call to Clang and capture `-MJ` compilation fragments.
pub fn cmd_cc(args: &[String]) -> Result<ExitCode, String> {
    let cc = env::var("TRANSLATION_CLANG")
        .map_err(|_| "TRANSLATION_CLANG env var missing".to_string())?;
    let target = env::var("TRANSLATION_TARGET")
        .map_err(|_| "TRANSLATION_TARGET env var missing".to_string())?;
    let source = env::var("TRANSLATION_SOURCE")
        .map_err(|_| "TRANSLATION_SOURCE env var missing".to_string())?;

    let mut fwd = vec![
        format!("--target={target}"),
        format!("-ffile-prefix-map={source}=/src"),
    ];
    fwd.extend(args.iter().cloned());

    if let Ok(dest) = env::var("TRANSLATION_FRAGMENTS") {
        if !dest.is_empty() && fwd.iter().any(|a| a == "-c") {
            let pid = std::process::id();
            let seq = CC_FRAG_SEQ.fetch_add(1, Ordering::Relaxed);
            let nanos = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.as_nanos())
                .unwrap_or(0);
            let frag = Path::new(&dest).join(format!("frag-{pid}-{nanos}-{seq}.json"));
            fwd.push("-MJ".to_string());
            fwd.push(frag.to_string_lossy().into_owned());
        }
    }

    #[cfg(unix)]
    {
        let err = Command::new(&cc).args(&fwd).exec();
        Err(format!("failed to exec {cc}: {err}"))
    }
    #[cfg(not(unix))]
    {
        let st = Command::new(&cc)
            .args(&fwd)
            .status()
            .map_err(|e| format!("failed to run {cc}: {e}"))?;
        Ok(ExitCode::from(st.code().unwrap_or(1) as u8))
    }
}

pub fn cmd_build(args: &[String]) -> Result<ExitCode, String> {
    let mut positional: Vec<String> = Vec::new();
    let mut cc = env::var("CC").unwrap_or_else(|_| "clang-18".to_string());
    let mut jobs: usize = 3;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                eprintln!(
                    "\
Usage: oss-proof translate build <frontend|project> <out> [--cc <CLANG>] [--jobs <N>]"
                );
                return Ok(ExitCode::SUCCESS);
            }
            "--cc" => {
                i += 1;
                cc = args.get(i).ok_or("--cc requires a value")?.clone();
            }
            "--jobs" => {
                i += 1;
                let v = args.get(i).ok_or("--jobs requires a positive integer")?;
                jobs = v.parse().map_err(|_| format!("invalid --jobs `{v}`"))?;
            }
            other => {
                if let Some(v) = other.strip_prefix("--cc=") {
                    cc = v.to_string();
                } else if let Some(v) = other.strip_prefix("--jobs=") {
                    jobs = v.parse().map_err(|_| format!("invalid --jobs `{v}`"))?;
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
        return Err("expected <frontend|project> <out>".to_string());
    }
    let project = &positional[0];
    let out = resolve_path(Path::new(&positional[1]));
    if (out.exists() && project != "frontend") || jobs < 1 {
        return Err("use a new output directory and a positive job count".to_string());
    }

    let root = detect_repo_root(None)?;
    let cfg = load_lakefile(&root)?;

    if project == "frontend" {
        build_frontend(&root, &out)?;
        verify_frontend(&root, Some(&out))?;
    } else {
        if cfg
            .get_table("translation")
            .and_then(|t| t.get(project.as_str()))
            .is_none()
        {
            return Err(format!("unknown translation project `{project}`"));
        }
        prepare(&root, project, &out, &cc, jobs, &cfg)?;
    }
    Ok(ExitCode::SUCCESS)
}
