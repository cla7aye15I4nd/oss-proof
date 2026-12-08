//! `c2lean` — Mechanical Clang AST to Lean 4 `C99.DSL` translator for `oss-proof`.
//!
//! Pure `std` Rust CLI (`[dependencies]` empty). Targets the unified `C99.DSL` directly.

mod clang_ast;
pub mod emit_core;
mod emit_dsl;
mod headers;
pub(crate) mod json;
mod types;

#[cfg(test)]
mod tests;

use std::collections::HashSet;
use std::fs;
use std::io::{self, Write as _};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use clang_ast::{
    declarations_with_sources, extract_text_ast_metadata, load_ast, offsetof_args, source_spellings,
};
use emit_dsl::{C2Lean, Config};
use headers::HeaderContext;
use json::JsonValue;

#[derive(Debug, Default)]
struct CliArgs {
    c_file: Option<String>,
    namespace: Option<String>,
    tu: Option<String>,
    c_name: Option<String>,
    clang: String,
    out: Option<PathBuf>,
    import_mod: Vec<String>,
    include: Vec<String>,
    compiler_header: Vec<String>,
    include_local: Vec<String>,
    project_headers: Option<PathBuf>,
    generated_headers: Option<PathBuf>,
    function_index: Option<PathBuf>,
    no_protos: bool,
    self_contained: bool,
    core_mode: bool,
    core_json: bool,
    flags_make: Option<PathBuf>,
    extra: Vec<String>,
}

fn print_usage() {
    eprintln!(
        "Usage: oss-proof c2lean <input.c> --namespace <Lean.Ns> --tu <tuName> [OPTIONS] [-- <clang flags>...]\n\
         \n\
         Options:\n\
           --namespace <NS>           Lean namespace (required)\n\
           --tu <NAME>                Translation unit identifier (required)\n\
           --c-name <NAME>            C filename recorded in c_tu_begin\n\
           --clang <PATH>             Clang executable (default: /usr/bin/clang)\n\
           --out <PATH>               Output .lean path (default: stdout)\n\
           --import-mod <MOD>         Extra Lean module import (repeatable)\n\
           --include <HDR>            System c_include \"...\" (repeatable)\n\
           --compiler-header <HDR>    Clang resource header for target intrinsics (repeatable)\n\
           --include-local <HDR>      Local c_include_local \"...\" (repeatable)\n\
           --project-headers <DIR>    Translate definitions in headers under this source root\n\
           --generated-headers <DIR>  Also index project definitions generated in this build tree\n\
           --function-index <PATH>    Write JSON list of project function definitions\n\
           --no-protos                Skip forward function prototypes\n\
           --self-contained           Emit header declarations the file uses"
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
                "import-mod" => args
                    .import_mod
                    .push(take_val("--import-mod", inline, &mut iter)?),
                "include" => args.include.push(take_val("--include", inline, &mut iter)?),
                "compiler-header" => args
                    .compiler_header
                    .push(take_val("--compiler-header", inline, &mut iter)?),
                "include-local" => args
                    .include_local
                    .push(take_val("--include-local", inline, &mut iter)?),
                "project-headers" => {
                    args.project_headers =
                        Some(PathBuf::from(take_val("--project-headers", inline, &mut iter)?))
                }
                "generated-headers" => {
                    args.generated_headers = Some(PathBuf::from(take_val(
                        "--generated-headers",
                        inline,
                        &mut iter,
                    )?))
                }
                "function-index" => {
                    args.function_index =
                        Some(PathBuf::from(take_val("--function-index", inline, &mut iter)?))
                }
                "no-protos" => {
                    if inline.is_some() {
                        return Err("--no-protos does not take a value".to_string());
                    }
                    args.no_protos = true;
                }
                "self-contained" => {
                    if inline.is_some() {
                        return Err("--self-contained does not take a value".to_string());
                    }
                    args.self_contained = true;
                }
                "core" => {
                    if inline.is_some() {
                        return Err("--core does not take a value".to_string());
                    }
                    args.core_mode = true;
                }
                "core-json" => {
                    if inline.is_some() {
                        return Err("--core-json does not take a value".to_string());
                    }
                    args.core_mode = true;
                    args.core_json = true;
                }
                "flags-make" => {
                    args.flags_make =
                        Some(PathBuf::from(take_val("--flags-make", inline, &mut iter)?))
                }
                _ => {
                    return Err(format!("unrecognized option: {tok}"));
                }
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

fn resolve_compiler_headers(
    clang: &str,
    extra: &[String],
    headers: &[String],
) -> Result<HashSet<PathBuf>, String> {
    if headers.is_empty() {
        return Ok(HashSet::new());
    }
    let out = Command::new(clang)
        .args(extra)
        .arg("-print-resource-dir")
        .output()
        .map_err(|e| format!("failed to run clang -print-resource-dir: {e}"))?;
    if !out.status.success() {
        return Err("clang -print-resource-dir failed".to_string());
    }
    let resource = String::from_utf8_lossy(&out.stdout).trim().to_string();
    let include = fs::canonicalize(Path::new(&resource).join("include"))
        .map_err(|e| format!("invalid Clang resource include dir: {e}"))?;
    let mut resolved = HashSet::new();
    for header in headers {
        if Path::new(header).is_absolute() {
            return Err(format!(
                "expected a header from the selected Clang resource directory: {header}"
            ));
        }
        let path = fs::canonicalize(include.join(header)).map_err(|_| {
            format!("expected a header from the selected Clang resource directory: {header}")
        })?;
        if !path.starts_with(&include) || !path.is_file() {
            return Err(format!(
                "expected a header from the selected Clang resource directory: {header}"
            ));
        }
        resolved.insert(path);
    }
    Ok(resolved)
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

    if args.function_index.is_some() && args.project_headers.is_none() {
        return Err("--function-index needs --project-headers".to_string());
    }

    let mut clang_extra = Vec::new();
    if let Some(fm) = &args.flags_make {
        clang_extra.extend(parse_flags_make(fm)?);
    }
    clang_extra.extend(args.extra.clone());

    if args.core_mode {
        let ast = load_ast(&args.clang, &clang_extra, &c_file)?;
        let includes = emit_core::extract_active_includes(&args.clang, &clang_extra, &c_file)?;
        let layouts = emit_core::extract_record_layouts(&args.clang, &clang_extra, &c_file);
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
        return Ok(());
    }

    let ast = load_ast(&args.clang, &clang_extra, &c_file)?;
    let meta = extract_text_ast_metadata(&args.clang, &args.extra, &c_file, &ast)?;
    let compiler_headers = resolve_compiler_headers(&args.clang, &args.extra, &args.compiler_header)?;

    let mut extra_includes = args.include.clone();
    extra_includes.extend(args.compiler_header.clone());

    let mut tr = C2Lean::new(Config {
        source_name: c_file.clone(),
        namespace,
        tu_name: tu,
        c_name,
        extra_imports: args.import_mod,
        extra_includes,
        local_includes: args.include_local,
        emit_decls: !args.no_protos,
        self_contained: args.self_contained,
        compiler_headers,
        project_headers: args.project_headers.clone(),
        generated_headers: args.generated_headers.clone(),
    });
    tr.visibility = meta.visibility;
    tr.attr_args = meta.attr_args;
    tr.offsetofs = offsetof_args(&args.clang, &args.extra, &c_file, &ast);
    tr.pre_cmd = Some((args.clang.clone(), args.extra.clone(), c_file.clone()));
    tr.atomic_ops = meta.atomic_ops;

    let spellings = source_spellings(&ast);
    tr.asm_texts = spellings.assembly;
    for (id, op) in spellings.atomic {
        tr.atomic_ops.insert(id, op);
    }
    tr.types.source_names = spellings.source_names;

    if tr.project_headers.is_some()
        && args
            .extra
            .iter()
            .any(|f| f == "-Wreserved-identifier" || f == "-Weverything")
    {
        let ph = tr.project_headers.clone();
        let gh = tr.generated_headers.clone();
        tr.header_context = Some(HeaderContext::from_clang(
            &args.clang,
            &args.extra,
            &c_file,
            |p| C2Lean::compute_project_path(p, ph.as_deref(), gh.as_deref()),
        )?);
    }

    let text = tr.translate(&ast)?;

    if let Some(index_path) = args.function_index {
        let mut index_items: Vec<JsonValue> = Vec::new();
        for (decl, origin) in declarations_with_sources(&ast) {
            let Some(orig) = origin.as_deref() else {
                continue;
            };
            if orig.is_empty() || decl.get_str("kind") != Some("FunctionDecl") {
                continue;
            }
            if let Some(path) = tr.project_path(orig) {
                let has_body = decl
                    .get_array("inner")
                    .unwrap_or(&[])
                    .iter()
                    .any(|c| c.get_str("kind") == Some("CompoundStmt"));
                if has_body {
                    let name = decl.get_str("name").unwrap_or("").to_string();
                    let sc = decl.get_str("storageClass").unwrap_or("external").to_string();
                    let is_inline = decl.get_bool("inline").unwrap_or(false);
                    index_items.push(JsonValue::Array(vec![
                        JsonValue::Str(path),
                        JsonValue::Str(name),
                        JsonValue::Str(sc),
                        JsonValue::Bool(is_inline),
                    ]));
                }
            }
        }
        if let Some(parent) = index_path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent)
                    .map_err(|e| format!("failed to create dir for function index: {e}"))?;
            }
        }
        fs::write(&index_path, JsonValue::Array(index_items).to_compact_string())
            .map_err(|e| format!("failed to write function index: {e}"))?;
    }

    if !tr.attrs_ignored.is_empty() {
        let joined: Vec<&str> = tr.attrs_ignored.iter().map(|s| s.as_str()).collect();
        eprintln!("note: attributes not carried over: {}", joined.join(", "));
    }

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
