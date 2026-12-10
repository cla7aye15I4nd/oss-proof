//! `c2lean` — Mechanical Clang AST to Lean 4 `Core.IR` translator for `oss-proof`.
//!
//! Pure-`std` Rust CLI (`[dependencies]` empty). Emits `Core.TranslationUnit` in Lean
//! (default / `--core`) or compact JSON (`--core-json`).

mod clang_ast;
mod ctype;
pub mod emit_core;
mod emit_json;
mod emit_lean;
mod ir;
pub(crate) mod json;
mod layout;
mod lower_expr;
mod lower_init;
mod lower_stmt;
mod lower_tu;

#[cfg(test)]
mod tests;

use std::fs;
use std::io::{self, Write as _};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use clang_ast::{erase_noop_asm, load_ast, offsetof_args};
pub use emit_lean::wrap_core_json_as_lean;

#[derive(Debug, Default)]
struct CliArgs {
    c_file: Option<String>,
    namespace: Option<String>,
    tu: Option<String>,
    c_name: Option<String>,
    clang: String,
    out: Option<PathBuf>,
    core_json: bool,
    flags_make: Option<PathBuf>,
    extra: Vec<String>,
}

fn print_usage() {
    eprintln!(
        "Usage: oss-proof c2lean <input.c> [OPTIONS] [-- <clang flags>...]\n\
         \n\
         Options:\n\
           --namespace <NS>           Lean namespace (required for Lean output)\n\
           --tu <NAME>                Translation unit identifier (required for Lean output)\n\
           --c-name <NAME>            C filename recorded in Core.TranslationUnit.cFile\n\
           --clang <PATH>             Clang executable (default: /usr/bin/clang)\n\
           --out <PATH>               Output file path (default: stdout)\n\
           --core                     Emit Lean Core.TranslationUnit (default)\n\
           --core-json                Emit compact JSON Core.TranslationUnit\n\
           --flags-make <PATH>        Read CMake flags.make for C_DEFINES/C_INCLUDES/C_FLAGS"
    );
}

fn take_val(
    flag: &str,
    inline: Option<&str>,
    iter: &mut std::vec::IntoIter<String>,
) -> Result<String, String> {
    if let Some(v) = inline {
        return Ok(v.to_string());
    }
    iter.next()
        .ok_or_else(|| format!("missing value for option {flag}"))
}

fn parse_args(raw: Vec<String>) -> Result<Option<CliArgs>, String> {
    let mut args = CliArgs {
        clang: "/usr/bin/clang".to_string(),
        ..Default::default()
    };
    let mut iter = raw.into_iter();
    let mut after_dashdash = false;
    while let Some(tok) = iter.next() {
        if after_dashdash {
            args.extra.push(tok);
            continue;
        }
        if tok == "--" {
            after_dashdash = true;
            continue;
        }
        if tok == "-h" || tok == "--help" {
            print_usage();
            return Ok(None);
        }
        if let Some(rest) = tok.strip_prefix("--") {
            let (flag_name, inline) = match rest.split_once('=') {
                Some((k, v)) => (k, Some(v)),
                None => (rest, None),
            };
            match flag_name {
                "namespace" => args.namespace = Some(take_val("--namespace", inline, &mut iter)?),
                "tu" => args.tu = Some(take_val("--tu", inline, &mut iter)?),
                "c-name" => args.c_name = Some(take_val("--c-name", inline, &mut iter)?),
                "clang" => args.clang = take_val("--clang", inline, &mut iter)?,
                "out" => args.out = Some(PathBuf::from(take_val("--out", inline, &mut iter)?)),
                "core" => {
                    if inline.is_some() {
                        return Err("--core does not take a value".to_string());
                    }
                }
                "core-json" => {
                    if inline.is_some() {
                        return Err("--core-json does not take a value".to_string());
                    }
                    args.core_json = true;
                }
                "flags-make" => {
                    args.flags_make =
                        Some(PathBuf::from(take_val("--flags-make", inline, &mut iter)?))
                }
                _ => return Err(format!("unrecognized option: {tok}")),
            }
        } else if args.c_file.is_none() {
            args.c_file = Some(tok);
        } else {
            args.extra.push(tok);
        }
    }
    if args.c_file.is_none() {
        return Err("missing required positional argument <c_file>".to_string());
    }
    if args.namespace.is_none() {
        if args.core_json {
            args.namespace = Some("CoreJson".to_string());
        } else {
            return Err("missing required option --namespace".to_string());
        }
    }
    if args.tu.is_none() {
        if args.core_json {
            args.tu = Some("tu".to_string());
        } else {
            return Err("missing required option --tu".to_string());
        }
    }
    Ok(Some(args))
}

/// Extract `C_DEFINES`, `C_INCLUDES`, and opt/config flags from a CMake `flags.make` file.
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

/// Reject compiler flags under which the translator's fixed assumptions do not hold: the
/// x86-64 LP64 data model with signed plain `char`, 32-bit `wchar_t`, enumerations of at least
/// `int` size and Clang's default record packing (docs/UB-STANDARD.md "Data model"), C99
/// `inline` (C17 6.7.4), and IEEE-754 arithmetic without value-changing optimisation. Such a
/// flag is an error, never passed on to Clang unseen. So is `-w`: it silences the diagnostic
/// by which a variable length array is rejected (`load_ast`).
pub fn check_data_model_flags(flags: &[String]) -> Result<(), String> {
    for f in flags {
        if f == "-w" {
            return Err("compiler flag `-w` hides the diagnostics the translator relies on to reject \
                        variable length arrays"
                .to_string());
        }
        let bad = matches!(
            f.as_str(),
            "-m32" | "-mx32" | "-m16" | "-funsigned-char" | "-fno-signed-char" | "-fshort-enums"
                | "-fshort-wchar" | "-funsigned-bitfields" | "-fgnu89-inline" | "-ffast-math"
                | "-Ofast" | "-ffinite-math-only" | "-funsafe-math-optimizations"
                | "-fno-signed-zeros" | "-fassociative-math" | "-freciprocal-math"
                | "-fms-extensions" | "-fms-compatibility"
        ) || f.starts_with("-fpack-struct")
            || f.starts_with("-mlong-double-")
            || f.starts_with("-fmax-type-align")
            || (f.starts_with("--target=") && !f.starts_with("--target=x86_64"));
        if bad {
            return Err(format!(
                "compiler flag `{f}` changes the data model or arithmetic the translator assumes"
            ));
        }
    }
    Ok(())
}

fn run(args: CliArgs) -> Result<(), String> {
    let c_file = args.c_file.unwrap();
    let namespace = args.namespace.unwrap();
    let tu = args.tu.unwrap();
    let c_name = args.c_name.unwrap_or_else(|| {
        Path::new(&c_file)
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_else(|| c_file.clone())
    });

    let mut clang_extra = Vec::new();
    if let Some(fm) = &args.flags_make {
        clang_extra.extend(parse_flags_make(fm)?);
    }
    clang_extra.extend(args.extra);
    check_data_model_flags(&clang_extra)?;


    let mut ast = load_ast(&args.clang, &clang_extra, &c_file)?;
    erase_noop_asm(&args.clang, &clang_extra, &c_file, &mut ast);
    let includes = emit_core::extract_active_includes(&args.clang, &clang_extra, &c_file)?;
    let layouts = emit_core::extract_record_layouts(&args.clang, &clang_extra, &c_file)?;
    let offsetofs = offsetof_args(&args.clang, &clang_extra, &c_file, &ast);
    let text = emit_core::translate_to_core_lean(
        &ast,
        &emit_core::CoreConfig {
            source_name: c_file,
            namespace,
            tu_name: tu,
            c_name,
            includes,
            layouts,
            offsetofs,
            emit_json: args.core_json,
        },
    )?;

    if let Some(out_path) = args.out {
        if let Some(parent) = out_path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent)
                    .map_err(|e| format!("failed to create output directory: {e}"))?;
            }
        }
        fs::write(&out_path, text).map_err(|e| format!("failed to write output file: {e}"))?;
    } else {
        let mut stdout = io::stdout().lock();
        stdout
            .write_all(text.as_bytes())
            .map_err(|e| format!("failed to write stdout: {e}"))?;
    }
    Ok(())
}

pub fn run_from_args(raw: &[String]) -> ExitCode {
    let parsed = match parse_args(raw.to_vec()) {
        Ok(Some(a)) => a,
        Ok(None) => return ExitCode::SUCCESS,
        Err(msg) => {
            eprintln!("error: {msg}");
            return ExitCode::from(2);
        }
    };
    match run(parsed) {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) => {
            eprintln!("error: {msg}");
            ExitCode::FAILURE
        }
    }
}
