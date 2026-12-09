//! Lean 4 `Core.TranslationUnit` module emitter backed by `CoreLoader`'s `core_tu` command.
//!
//! Single-source-of-truth design: wraps the exact compact Core-IR JSON produced by
//! `emit_core_json_tu` inside a collision-free Lean raw string literal (`core_tu <tu> r###"..."###`).
//! Lean's `core_tu` command builds the concrete kernel-typechecked `Core.TranslationUnit` directly
//! via `addDecl` (zero syntax elaboration, zero C codegen, zero TCB axioms), and both proofs and
//! `cproof` execution consume that exact `.olean` kernel definition.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;

use super::emit_json::emit_core_json_tu;
use super::ir::{CTy, FnDef, FnProto, GlobalDef};
use super::lower_tu::CoreConfig;

fn raw_str_hashes(payload: &str) -> String {
    let mut max_run = 2usize; // emit at least 3 `#`s (`r###"..."###`)
    let bytes = payload.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'"' {
            let mut run = 0usize;
            let mut j = i + 1;
            while j < bytes.len() && bytes[j] == b'#' {
                run += 1;
                j += 1;
            }
            if run > max_run {
                max_run = run;
            }
            i = j;
        } else {
            i += 1;
        }
    }
    "#".repeat(max_run + 1)
}

pub(super) fn emit_core_lean_tu(
    cfg: &CoreConfig,
    used_tags: &BTreeSet<String>,
    typedefs: &HashMap<String, CTy>,
    globals: &[GlobalDef],
    ext_protos: &BTreeMap<String, FnProto>,
    const_asserts: &BTreeMap<String, i128>,
    fns: &[FnDef],
) -> Result<String, String> {
    let json = emit_core_json_tu(
        cfg,
        used_tags,
        typedefs,
        globals,
        ext_protos,
        const_asserts,
        fns,
    )?;
    let hashes = raw_str_hashes(&json);
    let mut out = String::with_capacity(json.len() + 320);
    writeln!(out, "import Core").unwrap();
    writeln!(out, "import CoreLoader\n").unwrap();
    writeln!(out, "/-!").unwrap();
    writeln!(
        out,
        "# Auto-translated Core-IR unit: `{}` (`{}`)",
        cfg.c_name, cfg.namespace
    )
    .unwrap();
    writeln!(out, "Generated mechanically by `oss-proof c2lean --core`.").unwrap();
    writeln!(
        out,
        "Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`."
    )
    .unwrap();
    writeln!(out, "-/\n").unwrap();
    writeln!(out, "namespace {}\n", cfg.namespace).unwrap();
    writeln!(out, "core_tu {} r{hashes}\"{json}\"{hashes}\n", cfg.tu_name).unwrap();
    writeln!(out, "end {}", cfg.namespace).unwrap();
    Ok(out)
}
