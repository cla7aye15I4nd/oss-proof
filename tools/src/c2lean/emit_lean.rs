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

/// Longest list for which `core_tu` is left at Lean's default recursion depth (the largest
/// table of the checked-in musl units has 4,000 entries).
const DEEP_LIST_LEN: usize = 4096;

/// Number of elements of the longest array in a JSON text.
pub(super) fn longest_json_array(json: &str) -> usize {
    let bytes = json.as_bytes();
    let mut open: Vec<usize> = Vec::new();
    let mut longest = 0;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'"' => {
                i += 1;
                while i < bytes.len() && bytes[i] != b'"' {
                    i += if bytes[i] == b'\\' { 2 } else { 1 };
                }
            }
            b'[' => {
                let mut j = i + 1;
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                open.push(if bytes.get(j) == Some(&b']') { 0 } else { 1 });
            }
            // An object's commas must not count for the array around it.
            b'{' => open.push(usize::MAX),
            b',' => {
                if let Some(n) = open.last_mut() {
                    if *n != usize::MAX {
                        *n += 1;
                    }
                }
            }
            b']' | b'}' => {
                if let Some(n) = open.pop() {
                    if n != usize::MAX {
                        longest = longest.max(n);
                    }
                }
            }
            _ => {}
        }
        i += 1;
    }
    longest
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
    Ok(wrap_core_json_as_lean(&json, &cfg.c_name, &cfg.namespace, &cfg.tu_name))
}

/// The Lean module of one translation unit: its compact Core-IR JSON (`c2lean --core-json`)
/// inside a `core_tu` command. `c2lean --core` and the project driver's IR import
/// (`oss-proof diff --ir-root`) both produce their modules here, so a module generated
/// from an exported JSON file equals the one generated from the C source.
pub fn wrap_core_json_as_lean(json: &str, c_name: &str, namespace: &str, tu_name: &str) -> String {
    let hashes = raw_str_hashes(json);
    let mut out = String::with_capacity(json.len() + 320);
    writeln!(out, "import Core").unwrap();
    writeln!(out, "import CoreLoader\n").unwrap();
    writeln!(out, "/-!").unwrap();
    writeln!(
        out,
        "# Auto-translated Core-IR unit: `{c_name}` (`{namespace}`)"
    )
    .unwrap();
    writeln!(out, "Generated mechanically by `oss-proof c2lean --core`.").unwrap();
    writeln!(
        out,
        "Enforced by `check-arch`: NEVER imports `Semantics`, `Libc`, `Tests`, `Logic`, or `Spec`."
    )
    .unwrap();
    writeln!(out, "-/\n").unwrap();
    writeln!(out, "namespace {namespace}\n").unwrap();
    // `core_tu` hands the kernel one list cell per element, nested: a table of some ten
    // thousand entries (a compressed manual, a public-suffix DAFSA) exceeds Lean's default
    // recursion depth. Units without such a table keep the default and their text.
    let longest = longest_json_array(json);
    if longest > DEEP_LIST_LEN {
        writeln!(out, "set_option maxRecDepth {} in", 2 * longest + 1024).unwrap();
    }
    writeln!(out, "core_tu {tu_name} r{hashes}\"{json}\"{hashes}\n").unwrap();
    writeln!(out, "end {namespace}").unwrap();
    out
}
