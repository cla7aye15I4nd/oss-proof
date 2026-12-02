//! `compression-objects` — Compare maintained Lean translations with the members
//! of upstream CMake archives (`brotli` and `zstd`).
//!
//! Pure-`std` Rust replacement for `scripts/compression_objects.py`.

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::process::{Command, ExitCode};

use crate::c2lean::json::{self as cjson, JsonValue as CJsonValue};
use crate::common::shlex;

pub fn targets(project: &str, scope: &str) -> Result<(&'static str, Vec<String>, Vec<String>), String> {
    match project {
        "brotli" => {
            let mut names = vec!["brotlicommon".to_string(), "brotlidec".to_string()];
            if scope != "decoder" {
                names.push("brotlienc".to_string());
            }
            Ok((".", vec!["-DBUILD_SHARED_LIBS=OFF".to_string()], names))
        }
        "zstd" => {
            let mut options = vec![
                "-DZSTD_BUILD_SHARED=OFF".to_string(),
                "-DZSTD_BUILD_STATIC=ON".to_string(),
                "-DZSTD_BUILD_PROGRAMS=OFF".to_string(),
                "-DZSTD_BUILD_TESTS=OFF".to_string(),
                "-DZSTD_MULTITHREAD_SUPPORT=OFF".to_string(),
                "-DZSTD_LEGACY_SUPPORT=OFF".to_string(),
            ];
            if scope == "decoder" {
                options.push("-DZSTD_BUILD_COMPRESSION=OFF".to_string());
                options.push("-DZSTD_BUILD_DICTBUILDER=OFF".to_string());
            }
            Ok(("build/cmake", options, vec!["libzstd_static".to_string()]))
        }
        other => Err(format!("unknown compression project `{other}` (expected brotli or zstd)")),
    }
}

fn run_checked(program: &str, args: &[String], cwd: Option<&Path>) -> Result<(), String> {
    let mut cmd = Command::new(program);
    cmd.args(args);
    if let Some(dir) = cwd {
        cmd.current_dir(dir);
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

fn check_output(program: &str, args: &[String]) -> Result<Vec<u8>, String> {
    let out = Command::new(program)
        .args(args)
        .output()
        .map_err(|e| format!("failed to run `{program}`: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "command `{program} {}` failed ({:?}): {}",
            args.join(" "),
            out.status.code(),
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    Ok(out.stdout)
}

fn find_files_recursive(root: &Path, pred: &dyn Fn(&Path) -> bool) -> Result<Vec<PathBuf>, String> {
    let mut out = Vec::new();
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let rd = fs::read_dir(&dir)
            .map_err(|e| format!("failed to read dir {}: {e}", dir.display()))?;
        for entry in rd {
            let entry = entry.map_err(|e| format!("read_dir entry error: {e}"))?;
            let path = entry.path();
            if path.is_dir() {
                stack.push(path);
            } else if path.is_file() && pred(&path) {
                out.push(path);
            }
        }
    }
    out.sort();
    Ok(out)
}

fn find_unique_file(root: &Path, filename: &str) -> Result<PathBuf, String> {
    let matches = find_files_recursive(root, &|p| {
        p.file_name().and_then(|s| s.to_str()) == Some(filename)
    })?;
    if matches.len() != 1 {
        return Err(format!(
            "expected exactly 1 `{filename}` under {}, found {}",
            root.display(),
            matches.len()
        ));
    }
    Ok(matches.into_iter().next().unwrap())
}

#[derive(Debug, Clone)]
struct ArchiveUnit {
    archive: PathBuf,
    obj: PathBuf,
    directory: PathBuf,
    command: Vec<String>,
}

fn normalize_path(p: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in p.components() {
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

fn archive_units(
    build: &Path,
    source: &Path,
    names: &[String],
    database: &[CJsonValue],
) -> Result<BTreeMap<PathBuf, ArchiveUnit>, String> {
    let mut units: BTreeMap<PathBuf, ArchiveUnit> = BTreeMap::new();
    for name in names {
        let archive_name = if name == "libzstd_static" {
            "libzstd.a".to_string()
        } else {
            format!("lib{name}.a")
        };
        let archive = find_unique_file(build, &archive_name)?;
        let ar_out = check_output(
            "ar",
            &["t".to_string(), archive.to_string_lossy().into_owned()],
        )?;
        let members: Vec<String> = String::from_utf8_lossy(&ar_out)
            .lines()
            .filter(|m| !m.is_empty() && !m.starts_with("__.SYMDEF"))
            .map(String::from)
            .collect();

        let dir_marker = format!("{name}.dir");
        let mut entries: Vec<(&CJsonValue, PathBuf, Vec<String>)> = Vec::new();
        for entry in database {
            let command: Vec<String> = if let Some(arr) = entry.get_array("arguments") {
                arr.iter()
                    .filter_map(|v| v.as_str().map(String::from))
                    .collect()
            } else if let Some(cmd_str) = entry.get_str("command") {
                shlex::split(cmd_str)?
            } else {
                continue;
            };
            let Some(o_idx) = command.iter().position(|a| a == "-o") else {
                continue;
            };
            let Some(o_val) = command.get(o_idx + 1) else {
                continue;
            };
            let Some(dir_str) = entry.get_str("directory") else {
                continue;
            };
            let obj = normalize_path(&Path::new(dir_str).join(o_val));
            let has_marker = obj
                .components()
                .any(|c| c.as_os_str().to_str() == Some(dir_marker.as_str()));
            if has_marker {
                entries.push((entry, obj, command));
            }
        }

        let mut obj_counts: BTreeMap<String, usize> = BTreeMap::new();
        for (_, obj, _) in &entries {
            let fname = obj
                .file_name()
                .and_then(|s| s.to_str())
                .unwrap_or("")
                .to_string();
            *obj_counts.entry(fname).or_insert(0) += 1;
        }
        let mut mem_counts: BTreeMap<String, usize> = BTreeMap::new();
        for m in &members {
            *mem_counts.entry(m.clone()).or_insert(0) += 1;
        }
        if entries.is_empty() || obj_counts != mem_counts {
            return Err(format!(
                "compile database disagrees with {}",
                archive.display()
            ));
        }
        if members.len() != mem_counts.len() {
            return Err(format!(
                "ambiguous archive member names in {}",
                archive.display()
            ));
        }
        for (entry, obj, command) in entries {
            let file_str = entry
                .get_str("file")
                .ok_or_else(|| "compile_commands entry missing `file`".to_string())?;
            let dir_str = entry
                .get_str("directory")
                .ok_or_else(|| "compile_commands entry missing `directory`".to_string())?;
            let file_norm = normalize_path(Path::new(file_str));
            let rel = file_norm
                .strip_prefix(source)
                .map_err(|_| {
                    format!(
                        "source {} is not under {}",
                        file_norm.display(),
                        source.display()
                    )
                })?
                .to_path_buf();
            if units.contains_key(&rel) {
                return Err(format!("multiple compile commands for {}", rel.display()));
            }
            units.insert(
                rel,
                ArchiveUnit {
                    archive: archive.clone(),
                    obj,
                    directory: PathBuf::from(dir_str),
                    command,
                },
            );
        }
    }
    Ok(units)
}

fn defined_functions(paths: &[PathBuf], prefix: &str) -> Result<BTreeSet<String>, String> {
    let mut symbols = BTreeSet::new();
    for path in paths {
        let out = check_output(
            "nm",
            &["-g".to_string(), path.to_string_lossy().into_owned()],
        )?;
        for line in String::from_utf8_lossy(&out).lines() {
            let fields: Vec<&str> = line.split_whitespace().collect();
            if fields.len() == 3 && matches!(fields[1], "T" | "W") {
                let name = fields[2].strip_prefix('_').unwrap_or(fields[2]);
                if name.starts_with(prefix) {
                    symbols.insert(name.to_string());
                }
            }
        }
    }
    Ok(symbols)
}

fn decoder_api(
    project: &str,
    source: &Path,
    work: &Path,
    compiler: &str,
    target: Option<&str>,
    archives: &[PathBuf],
    objects: &[PathBuf],
) -> Result<(), String> {
    let (headers, prefix, includes): (&[&str], &str, Vec<String>) = if project == "brotli" {
        (
            &[
                "c/include/brotli/decode.h",
                "c/include/brotli/shared_dictionary.h",
            ],
            "Brotli",
            vec![
                "-I".to_string(),
                source.join("c/include").to_string_lossy().into_owned(),
            ],
        )
    } else {
        (&["lib/zstd.h", "lib/zstd_errors.h"], "ZSTD_", Vec::new())
    };

    let mut declared = BTreeSet::new();
    for header in headers {
        let mut args = Vec::new();
        if let Some(t) = target {
            args.push(format!("--target={t}"));
        }
        args.extend(includes.iter().cloned());
        args.extend([
            "-x".to_string(),
            "c".to_string(),
            "-fsyntax-only".to_string(),
            "-Xclang".to_string(),
            "-ast-dump=json".to_string(),
            source.join(header).to_string_lossy().into_owned(),
        ]);
        let ast_bytes = check_output(compiler, &args)?;
        let ast_str = String::from_utf8_lossy(&ast_bytes);
        let ast = cjson::parse_str(&ast_str)?;
        if let Some(inner) = ast.get_array("inner") {
            for node in inner {
                if node.get_str("kind") == Some("FunctionDecl")
                    && node.get_str("storageClass") != Some("static")
                {
                    if let Some(name) = node.get_str("name") {
                        if name.starts_with(prefix) {
                            declared.insert(name.to_string());
                        }
                    }
                }
            }
        }
    }

    let arch_syms = defined_functions(archives, prefix)?;
    let obj_syms = defined_functions(objects, prefix)?;
    let api: BTreeSet<String> = declared.intersection(&arch_syms).cloned().collect();
    let translated: BTreeSet<String> = api.intersection(&obj_syms).cloned().collect();
    if api.is_empty() {
        return Err("no declared decoder functions found in the reference archives".to_string());
    }
    let mut tsv = String::from("function\tbyte_identical_object\n");
    for name in &api {
        let hit = usize::from(translated.contains(name));
        tsv.push_str(&format!("{name}\t{hit}\n"));
    }
    fs::write(work.join("decoder-api.tsv"), tsv)
        .map_err(|e| format!("failed to write decoder-api.tsv: {e}"))?;
    println!(
        "{}/{} default-header functions in matched decoder objects",
        translated.len(),
        api.len()
    );
    Ok(())
}

#[derive(Debug)]
struct CliArgs {
    project: String,
    scope: String,
    source: PathBuf,
    work: PathBuf,
    cc: String,
    files: Vec<PathBuf>,
    target: Option<String>,
}

fn print_usage() {
    eprintln!(
        "\
Usage: oss-proof compression-objects <project> <scope> <source> <work> <cc> <files...> [--target <TRIPLE>]

Compare maintained Lean translations with the members of upstream CMake archives.

Arguments:
  <project>   brotli | zstd
  <scope>     covered | decoder | full
  <source>    Upstream source tree
  <work>      Working directory containing lean/
  <cc>        C compiler executable
  <files...>  Pinned covered relative C file paths

Options:
  --target <TRIPLE>  Target triple for Clang and the assembler driver
  -h, --help         Show this help message"
    );
}

fn parse_args(args: &[String]) -> Result<Option<CliArgs>, String> {
    let mut target: Option<String> = None;
    let mut positional: Vec<String> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                print_usage();
                return Ok(None);
            }
            "--target" => {
                i += 1;
                let v = args.get(i).ok_or("--target requires a triple")?;
                target = Some(v.clone());
            }
            other => {
                if let Some(v) = other.strip_prefix("--target=") {
                    target = Some(v.to_string());
                } else if other.starts_with('-') {
                    return Err(format!("unknown option `{other}`"));
                } else {
                    positional.push(other.to_string());
                }
            }
        }
        i += 1;
    }
    if positional.len() < 6 {
        return Err(
            "expected <project> <scope> <source> <work> <cc> <files...> (try --help)".to_string(),
        );
    }
    let project = positional[0].clone();
    let scope = positional[1].clone();
    if !matches!(project.as_str(), "brotli" | "zstd") {
        return Err(format!("invalid project `{project}` (expected brotli or zstd)"));
    }
    if !matches!(scope.as_str(), "covered" | "decoder" | "full") {
        return Err(format!(
            "invalid scope `{scope}` (expected covered, decoder, or full)"
        ));
    }
    Ok(Some(CliArgs {
        project,
        scope,
        source: PathBuf::from(&positional[2]),
        work: PathBuf::from(&positional[3]),
        cc: positional[4].clone(),
        files: positional[5..].iter().map(PathBuf::from).collect(),
        target,
    }))
}

fn run(opt: CliArgs) -> Result<ExitCode, String> {
    let src = fs::canonicalize(&opt.source)
        .map_err(|e| format!("invalid source {}: {e}", opt.source.display()))?;
    let work = fs::canonicalize(&opt.work)
        .map_err(|e| format!("invalid work {}: {e}", opt.work.display()))?;
    let build = work.join("cmake");
    let (subdir, mut flags, names) = targets(&opt.project, &opt.scope)?;
    if let Some(ref triple) = opt.target {
        flags.push(format!("-DCMAKE_C_COMPILER_TARGET={triple}"));
        if opt.project == "zstd" {
            flags.push(format!("-DCMAKE_ASM_COMPILER={}", opt.cc));
            flags.push(format!("-DCMAKE_ASM_COMPILER_TARGET={triple}"));
        }
    }

    let mut cmake_cfg = vec![
        "-S".to_string(),
        src.join(subdir).to_string_lossy().into_owned(),
        "-B".to_string(),
        build.to_string_lossy().into_owned(),
        "-DCMAKE_BUILD_TYPE=Release".to_string(),
        "-DCMAKE_EXPORT_COMPILE_COMMANDS=ON".to_string(),
        format!("-DCMAKE_C_COMPILER={}", opt.cc),
    ];
    cmake_cfg.extend(flags);
    run_checked("cmake", &cmake_cfg, None)?;

    let parallel = env::var("CMAKE_BUILD_PARALLEL_LEVEL").unwrap_or_else(|_| "3".to_string());
    let mut cmake_bld = vec![
        "--build".to_string(),
        build.to_string_lossy().into_owned(),
        "--parallel".to_string(),
        parallel,
        "--target".to_string(),
    ];
    cmake_bld.extend(names.iter().cloned());
    run_checked("cmake", &cmake_bld, None)?;

    let db_text = fs::read_to_string(build.join("compile_commands.json"))
        .map_err(|e| format!("failed to read compile_commands.json: {e}"))?;
    let db_val = cjson::parse_str(&db_text)?;
    let db = db_val
        .as_array()
        .ok_or_else(|| "compile_commands.json is not a JSON array".to_string())?;
    let units = archive_units(&build, &src, &names, db)?;

    let lean = work.join("lean");
    let emitted_paths = find_files_recursive(&lean, &|p| {
        p.extension().and_then(|s| s.to_str()) == Some("c")
    })?;
    let emitted: BTreeSet<PathBuf> = emitted_paths
        .iter()
        .map(|p| p.strip_prefix(&lean).unwrap().to_path_buf())
        .collect();
    let expected_files: BTreeSet<PathBuf> = opt.files.iter().cloned().collect();
    if emitted.is_empty() || emitted != expected_files || opt.files.len() != emitted.len() {
        return Err("emitted C files differ from the pinned coverage list".to_string());
    }
    let unit_keys: BTreeSet<PathBuf> = units.keys().cloned().collect();
    if opt.scope != "decoder" && !emitted.is_subset(&unit_keys) {
        let diff: Vec<String> = emitted
            .difference(&unit_keys)
            .map(|p| p.display().to_string())
            .collect();
        return Err(format!(
            "registered files missing from reference build: {diff:?}"
        ));
    }

    let mut checked: BTreeSet<PathBuf> = BTreeSet::new();
    for path in unit_keys.intersection(&emitted) {
        let unit = &units[path];
        let out = work.join("objects").join(path.with_extension("o"));
        if let Some(parent) = out.parent() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create {}: {e}", parent.display()))?;
        }
        let mut args = unit.command.clone();
        let src_full = src.join(path).to_string_lossy().into_owned();
        let lean_full = lean.join(path).to_string_lossy().into_owned();
        let src_pos = args
            .iter()
            .position(|a| a == &src_full)
            .ok_or_else(|| format!("source path `{src_full}` not found in compile command"))?;
        args[src_pos] = lean_full;
        let o_pos = args
            .iter()
            .position(|a| a == "-o")
            .ok_or_else(|| "missing `-o` in compile command".to_string())?;
        args[o_pos + 1] = out.to_string_lossy().into_owned();
        args.push("-Werror".to_string());

        run_checked(&args[0], &args[1..], Some(&unit.directory))?;
        let obj_name = unit
            .obj
            .file_name()
            .and_then(|s| s.to_str())
            .ok_or_else(|| "invalid object filename".to_string())?;
        let reference = check_output(
            "ar",
            &[
                "p".to_string(),
                unit.archive.to_string_lossy().into_owned(),
                obj_name.to_string(),
            ],
        )?;
        let orig_obj = fs::read(&unit.obj)
            .map_err(|e| format!("failed to read {}: {e}", unit.obj.display()))?;
        let new_obj = fs::read(&out)
            .map_err(|e| format!("failed to read {}: {e}", out.display()))?;
        if reference != orig_obj || reference != new_obj {
            return Err(format!(
                "{} differs from archive member {}({})",
                path.display(),
                unit.archive.file_name().unwrap().to_string_lossy(),
                obj_name
            ));
        }
        checked.insert(path.clone());
    }

    println!(
        "{}: {}/{} archive members have byte-identical Lean output",
        opt.project,
        checked.len(),
        units.len()
    );
    let missing: Vec<&PathBuf> = unit_keys.difference(&checked).collect();
    let manifest = work.join("coverage.tsv");
    let mut tsv = String::from("archive\tsource\tbyte_identical\n");
    for (p, unit) in &units {
        let aname = unit.archive.file_name().unwrap().to_string_lossy();
        let hit = usize::from(checked.contains(p));
        tsv.push_str(&format!("{aname}\t{}\t{hit}\n", p.display()));
    }
    fs::write(&manifest, tsv).map_err(|e| format!("failed to write coverage.tsv: {e}"))?;
    println!("{}", manifest.display());

    if opt.scope == "decoder" {
        let unique_archives: BTreeSet<PathBuf> = units.values().map(|u| u.archive.clone()).collect();
        let archives_vec: Vec<PathBuf> = unique_archives.into_iter().collect();
        let objects_vec: Vec<PathBuf> = checked
            .iter()
            .map(|p| work.join("objects").join(p.with_extension("o")))
            .collect();
        decoder_api(
            &opt.project,
            &src,
            &work,
            &opt.cc,
            opt.target.as_deref(),
            &archives_vec,
            &objects_vec,
        )?;
    }
    if checked.is_empty() {
        eprintln!("no registered translation occurs in this build");
        return Ok(ExitCode::from(1));
    }
    if opt.scope != "covered" && !missing.is_empty() {
        eprintln!("missing translations:");
        for p in missing {
            eprintln!("{}", p.display());
        }
        return Ok(ExitCode::from(1));
    }
    Ok(ExitCode::SUCCESS)
}

pub fn run_from_args(args: &[String]) -> ExitCode {
    let opt = match parse_args(args) {
        Ok(Some(o)) => o,
        Ok(None) => return ExitCode::SUCCESS,
        Err(msg) => {
            eprintln!("error: {msg}");
            return ExitCode::from(2);
        }
    };
    match run(opt) {
        Ok(code) => code,
        Err(msg) => {
            eprintln!("error: {msg}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::common::TempDirGuard;

    #[test]
    fn test_targets_brotli_and_zstd() {
        let (sub, opts, names) = targets("brotli", "decoder").unwrap();
        assert_eq!(sub, ".");
        assert_eq!(opts, vec!["-DBUILD_SHARED_LIBS=OFF"]);
        assert_eq!(names, vec!["brotlicommon", "brotlidec"]);

        let (_, _, names_full) = targets("brotli", "full").unwrap();
        assert_eq!(names_full, vec!["brotlicommon", "brotlidec", "brotlienc"]);

        let (sub_z, opts_z, names_z) = targets("zstd", "decoder").unwrap();
        assert_eq!(sub_z, "build/cmake");
        assert_eq!(names_z, vec!["libzstd_static"]);
        assert!(opts_z.contains(&"-DZSTD_BUILD_COMPRESSION=OFF".to_string()));
        assert!(opts_z.contains(&"-DZSTD_BUILD_DICTBUILDER=OFF".to_string()));

        let (_, opts_zf, _) = targets("zstd", "full").unwrap();
        assert!(!opts_zf.contains(&"-DZSTD_BUILD_COMPRESSION=OFF".to_string()));
    }

    #[test]
    fn test_archive_units_and_defined_functions_real_ar() {
        let cc = ["clang", "cc", "gcc"]
            .into_iter()
            .find(|c| Command::new(c).arg("--version").output().is_ok());
        let Some(cc) = cc else { return };
        if Command::new("ar").arg("--version").output().is_err()
            || Command::new("nm").arg("--version").output().is_err()
        {
            return;
        }
        let tmp = TempDirGuard::new("oss-proof-comp-obj").unwrap();
        let src = tmp.path.join("src");
        let bld = tmp.path.join("build");
        let obj_dir = bld.join("CMakeFiles/brotlicommon.dir");
        fs::create_dir_all(&src).unwrap();
        fs::create_dir_all(&obj_dir).unwrap();

        let c_file = src.join("platform.c");
        fs::write(&c_file, "int BrotliGetVal(void) { return 42; }\n").unwrap();
        let o_file = obj_dir.join("platform.c.o");
        run_checked(
            cc,
            &[
                "-O2".into(),
                "-c".into(),
                c_file.to_string_lossy().into_owned(),
                "-o".into(),
                o_file.to_string_lossy().into_owned(),
            ],
            Some(&bld),
        )
        .unwrap();

        let archive = bld.join("libbrotlicommon.a");
        run_checked(
            "ar",
            &[
                "rcs".into(),
                archive.to_string_lossy().into_owned(),
                o_file.to_string_lossy().into_owned(),
            ],
            None,
        )
        .unwrap();

        let db_json = format!(
            r#"[{{"directory": "{}", "file": "{}", "arguments": ["{}", "-O2", "-c", "{}", "-o", "CMakeFiles/brotlicommon.dir/platform.c.o"]}}]"#,
            bld.display(),
            c_file.display(),
            cc,
            c_file.display()
        );
        let db_val = cjson::parse_str(&db_json).unwrap();
        let units = archive_units(
            &bld,
            &src,
            &["brotlicommon".to_string()],
            db_val.as_array().unwrap(),
        )
        .unwrap();
        assert_eq!(units.len(), 1);
        assert!(units.contains_key(&PathBuf::from("platform.c")));

        let syms = defined_functions(&[archive], "Brotli").unwrap();
        assert!(syms.contains("BrotliGetVal"));
    }
}
