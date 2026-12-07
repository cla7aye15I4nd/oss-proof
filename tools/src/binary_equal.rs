//! `oss-proof binary-equal` — Byte-for-byte ELF `.o` equality verifier.
//!
//! Emits C source from a Lean `Core.TranslationUnit` via `Core.EmitC.emitTU`,
//! compiles it with Clang using the exact `C_DEFINES` / `C_INCLUDES` / optimization
//! flags from CMake's `flags.make`, and compares the resulting `.o` file byte-for-byte
//! against the upstream compiled `.c.o`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

#[derive(Debug, Default)]
struct Args {
    module: Option<String>,
    tu: String,
    c_name: Option<String>,
    upstream_o: Option<PathBuf>,
    flags_make: Option<PathBuf>,
    clang: String,
    extra: Vec<String>,
}

fn print_usage() {
    eprintln!(
        "Usage: oss-proof binary-equal --module <Lean.Mod> [--tu <tuName>] --c-name <file.c> \\\n\
         \x20        --upstream-o <path/to/file.c.o> [--flags-make <flags.make>] [-- <extra clang flags>...]"
    );
}

fn parse_args(raw: &[String]) -> Result<Option<Args>, String> {
    let mut args = Args {
        tu: "tu".to_string(),
        clang: "/usr/bin/clang".to_string(),
        ..Default::default()
    };
    let mut i = 0;
    let mut after_dd = false;
    while i < raw.len() {
        let tok = &raw[i];
        if after_dd {
            args.extra.push(tok.clone());
            i += 1;
            continue;
        }
        match tok.as_str() {
            "-h" | "--help" => {
                print_usage();
                return Ok(None);
            }
            "--" => {
                after_dd = true;
                i += 1;
            }
            "--module" => {
                i += 1;
                args.module = Some(raw.get(i).ok_or("missing value for --module")?.clone());
                i += 1;
            }
            "--tu" => {
                i += 1;
                args.tu = raw.get(i).ok_or("missing value for --tu")?.clone();
                i += 1;
            }
            "--c-name" => {
                i += 1;
                args.c_name = Some(raw.get(i).ok_or("missing value for --c-name")?.clone());
                i += 1;
            }
            "--upstream-o" => {
                i += 1;
                args.upstream_o = Some(PathBuf::from(
                    raw.get(i).ok_or("missing value for --upstream-o")?,
                ));
                i += 1;
            }
            "--flags-make" => {
                i += 1;
                args.flags_make = Some(PathBuf::from(
                    raw.get(i).ok_or("missing value for --flags-make")?,
                ));
                i += 1;
            }
            "--clang" => {
                i += 1;
                args.clang = raw.get(i).ok_or("missing value for --clang")?.clone();
                i += 1;
            }
            other => return Err(format!("unrecognized option: {other}")),
        }
    }
    if args.module.is_none() {
        return Err("missing --module".to_string());
    }
    if args.upstream_o.is_none() {
        return Err("missing --upstream-o".to_string());
    }
    Ok(Some(args))
}

/// Extract `C_DEFINES`, `C_INCLUDES`, and opt/config flags (`-O*`, `-DNDEBUG`, `-f*`, `-m*`)
/// from a CMake `flags.make` file.
pub fn parse_flags_make(path: &Path) -> Result<Vec<String>, String> {
    let text = fs::read_to_string(path)
        .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
    let mut flags = Vec::new();
    for line in text.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("C_DEFINES =") {
            flags.extend(rest.split_whitespace().map(|s| s.to_string()));
        } else if let Some(rest) = trimmed.strip_prefix("C_INCLUDES =") {
            flags.extend(rest.split_whitespace().map(|s| s.to_string()));
        } else if let Some(rest) = trimmed.strip_prefix("C_FLAGS =") {
            for tok in rest.split_whitespace() {
                if tok.starts_with("-O")
                    || tok.starts_with("-D")
                    || tok.starts_with("-U")
                    || tok.starts_with("-std=")
                    || tok.starts_with("-f")
                    || tok.starts_with("-m")
                {
                    flags.push(tok.to_string());
                }
            }
        }
    }
    Ok(flags)
}

fn find_lake() -> String {
    if let Ok(home) = std::env::var("HOME") {
        let p = PathBuf::from(home).join(".elan/bin/lake");
        if p.exists() {
            return p.to_string_lossy().into_owned();
        }
    }
    "lake".to_string()
}

pub fn run_from_args(raw: &[String]) -> ExitCode {
    let args = match parse_args(raw) {
        Ok(Some(a)) => a,
        Ok(None) => return ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(2);
        }
    };
    match run(args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("[binary-equal] FAIL: {e}");
            ExitCode::from(1)
        }
    }
}

fn run(args: Args) -> Result<(), String> {
    let module = args.module.unwrap();
    let upstream_o = args.upstream_o.unwrap();
    let c_name = args.c_name.unwrap_or_else(|| {
        let fname = upstream_o
            .file_name()
            .map(|s| s.to_string_lossy().into_owned())
            .unwrap_or_else(|| "unit.c.o".to_string());
        fname.strip_suffix(".o").unwrap_or(&fname).to_string()
    });

    let tmp_dir = PathBuf::from("build/binary-equal").join(module.replace('.', "_"));
    fs::create_dir_all(&tmp_dir)
        .map_err(|e| format!("failed to create {}: {e}", tmp_dir.display()))?;

    let emit_lean = tmp_dir.join("emit.lean");
    let lean_src = format!(
        "import {module}\n#eval IO.println (Core.EmitC.emitTU {module}.{})\n",
        args.tu
    );
    fs::write(&emit_lean, lean_src)
        .map_err(|e| format!("failed to write {}: {e}", emit_lean.display()))?;

    let lake = find_lake();
    let emit_out = Command::new("scripts/memguard.sh")
        .arg(&lake)
        .args(["env", "lean"])
        .arg(&emit_lean)
        .output()
        .map_err(|e| format!("failed to run lake env lean: {e}"))?;
    if !emit_out.status.success() {
        return Err(format!(
            "lake env lean failed:\n{}",
            String::from_utf8_lossy(&emit_out.stderr)
        ));
    }

    let c_path = tmp_dir.join(&c_name);
    let o_path = tmp_dir.join(format!("{c_name}.o"));
    fs::write(&c_path, &emit_out.stdout)
        .map_err(|e| format!("failed to write {}: {e}", c_path.display()))?;

    let mut clang_flags = Vec::new();
    if let Some(fm) = &args.flags_make {
        clang_flags.extend(parse_flags_make(fm)?);
    }
    clang_flags.extend(args.extra.clone());
    clang_flags.push("-Wno-everything".to_string());

    let cc_out = Command::new(&args.clang)
        .args(&clang_flags)
        .arg("-c")
        .arg(&c_path)
        .arg("-o")
        .arg(&o_path)
        .output()
        .map_err(|e| format!("failed to invoke {}: {e}", args.clang))?;
    if !cc_out.status.success() {
        return Err(format!(
            "clang failed compiling {}:\n{}",
            c_path.display(),
            String::from_utf8_lossy(&cc_out.stderr)
        ));
    }

    let orig_bytes = fs::read(&upstream_o)
        .map_err(|e| format!("failed to read {}: {e}", upstream_o.display()))?;
    let new_bytes = fs::read(&o_path)
        .map_err(|e| format!("failed to read {}: {e}", o_path.display()))?;

    if orig_bytes == new_bytes {
        println!(
            "[binary-equal] PASS: {module}.{} == {} ({} bytes identical)",
            args.tu,
            upstream_o.display(),
            orig_bytes.len()
        );
        Ok(())
    } else {
        let first_diff = orig_bytes
            .iter()
            .zip(new_bytes.iter())
            .position(|(a, b)| a != b)
            .unwrap_or_else(|| orig_bytes.len().min(new_bytes.len()));
        Err(format!(
            "object mismatch for {module}.{}: upstream={} bytes, emitted={} bytes, first diff at byte {first_diff} (emitted C at {})",
            args.tu,
            orig_bytes.len(),
            new_bytes.len(),
            c_path.display()
        ))
    }
}
