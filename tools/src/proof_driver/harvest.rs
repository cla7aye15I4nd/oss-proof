//! End-to-end auto-prover harvester (`oss-proof proof-driver harvest`).
//!
//! Pipeline:
//!   1. Scan `lean/projects/<Name>/Code/` and `tools/symbol_exclusions.json` to target
//!      uncontracted exported public symbols (`--public-only`, default true) plus any
//!      transitive Wave `< k` internal helper callees needed by `c2_forward_pcm` forwarders.
//!   2. Run `dedup` + `dag` + `classify` + `synth` (C0 + C1 + C2), skipping TUs whose
//!      global initializers are unsupported by `initProg` (e.g. float literals or `sizeof`).
//!   3. Inject wide Verus-style `requires` / `modifies` / `ensures` directly onto `c_fn`
//!      declarations in `lean/projects/<Name>/Code/<tu>.c.lean` (keeping helper
//!      `c_spec_pred` definitions local inside `.c.lean` so `Contract.lean`/`Safety.lean`
//!      stay within Statement LOC budgets and emitted C changes by 0 bytes).
//!   4. Generate compact `lean/projects/<Name>/Proof/AutoHarvest.lean` backed by
//!      `SepLogic.PCM.ContractBridge` and wire `<Name>.lean` + `<Name>/Proof.lean`.
//!   5. Run Lean verification (locally via `lake build --wfail` or remotely via
//!      `--verify-cmd`), parse compiler error diagnostics (`file:line:col: error:`),
//!      automatically revert ONLY failing functions + dependent callers, and re-verify
//!      until 0 errors (or restore all snapshots cleanly if 0 survive).
//!   6. Update `tools/symbol_exclusions.json` removing ONLY cleanly verified public symbols.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use super::classify::{classify_bottom_up, extract_all_features, FnAnalysis};
use super::dag::build_call_graph_and_waves;
use super::dedup::{parse_and_deduplicate_library, DedupLibrary};
use super::json::{parse as parse_json, to_pretty_string, JsonValue};
use super::parser::{discover_files, find_matching, tokenize, ParsedFn, TokKind};
use super::synth::{
    sanitize_ident, synthesize_all_specs, ContractSummary, GeneratedSpec, ReturnContractKind,
};

// ---------------------------------------------------------------------------
// Configuration & Public Data Structures
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub struct HarvestConfig {
    pub project: String,
    pub repo_root: PathBuf,
    pub max_fns: Option<usize>,
    pub max_tus: Option<usize>,
    pub dry_run: bool,
    pub verify_cmd: Option<String>,
    pub public_only: bool,
    pub threads: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum LocalPredKind {
    Freeable,
    AllocRet,
    SepSlices,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VerusContract {
    pub requires: String,
    pub modifies: String,
    pub ensures: String,
    pub needed_preds: Vec<LocalPredKind>,
}

#[derive(Debug, Clone)]
pub struct HarvestCandidate {
    pub canonical_id: usize,
    pub fn_name: String,
    pub tu_file: PathBuf,
    pub lean_module: String,
    pub namespace: String,
    pub tu_name: String,
    #[allow(dead_code)]
    pub start_line: u32,
    #[allow(dead_code)]
    pub end_line: u32,
    pub is_public_export: bool,
    pub spec: GeneratedSpec,
    pub verus: Option<VerusContract>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FnLineSpan {
    pub canonical_id: usize,
    pub fn_name: String,
    pub start_line: usize,
    pub end_line: usize,
}

#[derive(Debug, Clone)]
pub struct TuInjectionResult {
    pub content: String,
    #[allow(dead_code)]
    pub injected_fns: Vec<String>,
    pub fn_spans: Vec<FnLineSpan>,
}

#[derive(Debug, Clone)]
pub struct RenderedHarvestProof {
    pub content: String,
    pub fn_spans: Vec<FnLineSpan>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeanDiagnostic {
    pub file: String,
    pub line: usize,
    pub col: usize,
    pub message: String,
}

#[derive(Debug, Clone)]
pub struct HarvestPlan {
    #[allow(dead_code)]
    pub project: String,
    pub total_unique_fns: usize,
    pub total_synthesized: usize,
    pub excluded_exports_count: usize,
    pub skipped_tus: Vec<(PathBuf, String)>,
    pub candidates: Vec<HarvestCandidate>,
}

#[derive(Debug, Clone)]
pub struct HarvestOutcome {
    pub project: String,
    pub dry_run: bool,
    pub total_unique_fns: usize,
    pub total_synthesized: usize,
    pub excluded_exports_count: usize,
    pub rounds: usize,
    pub initial_public_candidates: usize,
    pub verified_public_fns: Vec<String>,
    pub verified_helper_fns: Vec<String>,
    pub pruned_fns: Vec<(String, String)>,
    pub skipped_tus: Vec<(PathBuf, String)>,
    pub touched_tus: Vec<PathBuf>,
    pub auto_harvest_path: Option<PathBuf>,
    pub exclusions_removed: Vec<String>,
    pub elapsed_sec: f64,
}

// ---------------------------------------------------------------------------
// Contract Summary -> Wide Verus-Style Clause Mapping
// ---------------------------------------------------------------------------

fn unwrap_contract(c: &ContractSummary) -> &ContractSummary {
    match c {
        ContractSummary::ForwardWrapper { inner, .. } => unwrap_contract(inner),
        other => other,
    }
}

fn ensures_for_ret(ret: &ReturnContractKind, fn_rec: &ParsedFn) -> String {
    match ret {
        ReturnContractKind::Void | ReturnContractKind::Scalar | ReturnContractKind::Bool => {
            "true".to_string()
        }
        ReturnContractKind::CStr => "cstring(ret)".to_string(),
        ReturnContractKind::OptCStr => "opt_cstring(ret)".to_string(),
        ReturnContractKind::NullPtr => "ret == NULL".to_string(),
        ReturnContractKind::SameAsParam(idx) => fn_rec
            .params
            .get(*idx)
            .filter(|p| !p.name.is_empty())
            .map(|p| format!("ret == {}", p.name))
            .unwrap_or_else(|| "true".to_string()),
        ReturnContractKind::ReadFieldPtr { .. } => "true".to_string(),
        ReturnContractKind::GlobalAddr { nullable, .. } => {
            if *nullable {
                "ptr_or_null(ret)".to_string()
            } else {
                "ret != NULL".to_string()
            }
        }
    }
}

/// Convert a synthesized `ContractSummary` into wide Verus-style `requires` / `modifies` /
/// `ensures` clauses suitable for direct injection onto `c_fn` inside `Code/<tu>.c.lean`.
///
/// Returns `None` if the pattern cannot yet be soundly expressed as a standalone public
/// Verus clause (e.g. mutable global setters whose global block cannot be named in `modifies`).
pub fn render_verus_contract(summary: &ContractSummary, fn_rec: &ParsedFn) -> Option<VerusContract> {
    match unwrap_contract(summary) {
        ContractSummary::PureLeaf { ret } => Some(VerusContract {
            requires: "true".to_string(),
            modifies: "nothing".to_string(),
            ensures: ensures_for_ret(ret, fn_rec),
            needed_preds: Vec::new(),
        }),
        ContractSummary::GlobalGetter { ret, .. } => Some(VerusContract {
            requires: "true".to_string(),
            modifies: "nothing".to_string(),
            ensures: ensures_for_ret(ret, fn_rec),
            needed_preds: Vec::new(),
        }),
        ContractSummary::GlobalSetter { .. } => {
            // Do not emit an unsound `modifies nothing;` for mutable global writes.
            None
        }
        ContractSummary::StructGetter {
            ptr_param_name,
            is_union,
            fields,
            nullable,
            ret,
            ..
        } => {
            if *is_union || ptr_param_name.is_empty() || fields.is_empty() {
                return None;
            }
            let init_conj = fields
                .iter()
                .map(|(f, _)| format!("initialized({}->{})", ptr_param_name, f))
                .collect::<Vec<_>>()
                .join(" && ");
            let req = if *nullable {
                if fields.len() == 1 {
                    format!("{} == NULL || {}", ptr_param_name, init_conj)
                } else {
                    format!("{} == NULL || ({})", ptr_param_name, init_conj)
                }
            } else {
                init_conj
            };
            Some(VerusContract {
                requires: req,
                modifies: "nothing".to_string(),
                ensures: ensures_for_ret(ret, fn_rec),
                needed_preds: Vec::new(),
            })
        }
        ContractSummary::MultiStructGetter {
            p1_name,
            s1_fields,
            p2_name,
            s2_fields,
            ..
        } => {
            if p1_name.is_empty() || p2_name.is_empty() || s1_fields.is_empty() || s2_fields.is_empty()
            {
                return None;
            }
            let mut parts = Vec::new();
            for (f, _) in s1_fields {
                parts.push(format!("initialized({}->{})", p1_name, f));
            }
            for (f, _) in s2_fields {
                parts.push(format!("initialized({}->{})", p2_name, f));
            }
            Some(VerusContract {
                requires: parts.join(" && "),
                modifies: "nothing".to_string(),
                ensures: "true".to_string(),
                needed_preds: Vec::new(),
            })
        }
        ContractSummary::StructSetter {
            ptr_param_name,
            is_union,
            ..
        } => {
            if *is_union || ptr_param_name.is_empty() {
                return None;
            }
            Some(VerusContract {
                requires: format!("valid({})", ptr_param_name),
                modifies: ptr_param_name.clone(),
                ensures: "true".to_string(),
                needed_preds: Vec::new(),
            })
        }
        ContractSummary::ScalarPtrGetter {
            ptr_param_name,
            ret,
            ..
        } => {
            if ptr_param_name.is_empty() {
                return None;
            }
            Some(VerusContract {
                requires: format!("valid({})", ptr_param_name),
                modifies: "nothing".to_string(),
                ensures: ensures_for_ret(ret, fn_rec),
                needed_preds: Vec::new(),
            })
        }
        ContractSummary::ScalarPtrSetter { ptr_param_name, .. } => {
            if ptr_param_name.is_empty() {
                return None;
            }
            Some(VerusContract {
                requires: format!("valid({})", ptr_param_name),
                modifies: ptr_param_name.clone(),
                ensures: "true".to_string(),
                needed_preds: Vec::new(),
            })
        }
        ContractSummary::FreeWrapper { ptr_param_name, .. } => {
            if ptr_param_name.is_empty() {
                return None;
            }
            Some(VerusContract {
                requires: format!("auto_harvest_freeable({})", ptr_param_name),
                modifies: ptr_param_name.clone(),
                ensures: "true".to_string(),
                needed_preds: vec![LocalPredKind::Freeable],
            })
        }
        ContractSummary::MallocWrapper {
            size_param_name, ..
        } => {
            if size_param_name.is_empty() {
                return None;
            }
            Some(VerusContract {
                requires: "true".to_string(),
                modifies: "nothing".to_string(),
                ensures: format!("auto_harvest_alloc_ret({}, ret)", size_param_name),
                needed_preds: vec![LocalPredKind::AllocRet],
            })
        }
        ContractSummary::MemcpyWrapper {
            dst_param_name,
            src_param_name,
            len_param_name,
            ret,
            ..
        } => {
            if dst_param_name.is_empty() || src_param_name.is_empty() || len_param_name.is_empty() {
                return None;
            }
            Some(VerusContract {
                requires: format!(
                    "{n} == 0 || (writable({d}, {n}) && readable({s}, {n}) && auto_harvest_sep_slices({d}, {s}, {n}))",
                    d = dst_param_name,
                    s = src_param_name,
                    n = len_param_name
                ),
                modifies: dst_param_name.clone(),
                ensures: ensures_for_ret(ret, fn_rec),
                needed_preds: vec![LocalPredKind::SepSlices],
            })
        }
        ContractSummary::MemsetWrapper {
            dst_param_name,
            len_param_name,
            ret,
            ..
        } => {
            if dst_param_name.is_empty() || len_param_name.is_empty() {
                return None;
            }
            Some(VerusContract {
                requires: format!(
                    "{n} == 0 || writable({d}, {n})",
                    d = dst_param_name,
                    n = len_param_name
                ),
                modifies: dst_param_name.clone(),
                ensures: ensures_for_ret(ret, fn_rec),
                needed_preds: Vec::new(),
            })
        }
        ContractSummary::ForwardWrapper { .. } => unreachable!(),
    }
}

fn local_pred_lean_snippet(kind: LocalPredKind) -> (&'static str, &'static str) {
    match kind {
        LocalPredKind::Freeable => (
            "auto_harvest_freeable",
            "private def AutoHarvestFreeable (m : Machine.Mem) (p : Machine.Val) : Prop :=\n\
  p = .null ∨ ∃ b blk, p = .ptr b 0 ∧ m.blocks b = some blk ∧ blk.kind = .heap\n\
c_spec_pred auto_harvest_freeable [m] := AutoHarvestFreeable\n",
        ),
        LocalPredKind::AllocRet => (
            "auto_harvest_alloc_ret",
            "private def AutoHarvestAllocRet (m' : Machine.Mem) (sz : Machine.UInt64) (ret : Machine.Val) : Prop :=\n\
  ret = .null ∨ ∃ b blk, ret = .ptr b 0 ∧ m'.blocks b = some blk ∧\n\
    blk.kind = .heap ∧ blk.perm = .rw ∧ blk.size = sz.toNat\n\
c_spec_pred auto_harvest_alloc_ret [m'] := AutoHarvestAllocRet\n",
        ),
        LocalPredKind::SepSlices => (
            "auto_harvest_sep_slices",
            "private def AutoHarvestSepSlices (_m : Machine.Mem) (d s : Machine.Val) (n : Machine.UInt64) : Prop :=\n\
  n.toNat = 0 ∨ ∀ b od os, d = .ptr b od → s = .ptr b os →\n\
    od.toInt + (n.toNat : Int) ≤ os.toInt ∨ os.toInt + (n.toNat : Int) ≤ od.toInt\n\
c_spec_pred auto_harvest_sep_slices [m] := AutoHarvestSepSlices\n",
        ),
    }
}

// ---------------------------------------------------------------------------
// Unsupported `initProg` Global Initializer Scanner
// ---------------------------------------------------------------------------

/// Scan a `.c.lean` TU for global initializers or structural issues known to fail `initProg`
/// (e.g. floating-point literals or `sizeof(...)` expressions in `c_global` initializers, or
/// missing `c_tu_begin` / `c_tu_end`).
pub fn tu_has_unsupported_init_globals(src: &str) -> Option<String> {
    if !src.contains("c_tu_begin ") || !src.contains("c_tu_end ") {
        return Some("missing c_tu_begin / c_tu_end".to_string());
    }
    let toks = tokenize(src);
    let mut i = 0usize;
    while i < toks.len() {
        if toks[i].kind == TokKind::Ident && toks[i].text(src) == "c_global" {
            // Find the `;` ending this c_global declaration (respecting balanced braces/parens).
            let mut j = i + 1;
            let mut eq_idx: Option<usize> = None;
            let mut brace = 0usize;
            let mut paren = 0usize;
            while j < toks.len() {
                match toks[j].kind {
                    TokKind::LBrace => brace += 1,
                    TokKind::RBrace => brace = brace.saturating_sub(1),
                    TokKind::LParen => paren += 1,
                    TokKind::RParen => paren = paren.saturating_sub(1),
                    TokKind::Eq if brace == 0 && paren == 0 && eq_idx.is_none() => {
                        eq_idx = Some(j);
                    }
                    TokKind::Semi if brace == 0 && paren == 0 => break,
                    _ => {}
                }
                j += 1;
            }
            if let Some(eq_i) = eq_idx {
                for tok in &toks[eq_i + 1..j.min(toks.len())] {
                    let txt = tok.text(src);
                    if tok.kind == TokKind::Ident && txt == "sizeof" {
                        return Some("unsupported `sizeof` in `c_global` initializer".to_string());
                    }
                    if tok.kind == TokKind::Number {
                        let lower = txt.to_ascii_lowercase();
                        let is_hex = lower.starts_with("0x");
                        let is_float = txt.contains('.')
                            || (!is_hex && (lower.contains('e') || lower.ends_with('f')));
                        if is_float {
                            return Some(format!(
                                "unsupported float literal `{}` in `c_global` initializer",
                                txt
                            ));
                        }
                    }
                }
            }
            i = j + 1;
            continue;
        }
        i += 1;
    }
    None
}

// ---------------------------------------------------------------------------
// `tools/symbol_exclusions.json` Reader & Updater
// ---------------------------------------------------------------------------

pub fn load_project_excluded_exports(
    exclusions_path: &Path,
    project: &str,
) -> Result<BTreeSet<String>, String> {
    if !exclusions_path.is_file() {
        return Ok(BTreeSet::new());
    }
    let raw = fs::read_to_string(exclusions_path)
        .map_err(|e| format!("failed to read {}: {}", exclusions_path.display(), e))?;
    let val = parse_json(&raw)
        .map_err(|e| format!("failed to parse {}: {}", exclusions_path.display(), e))?;
    let mut out = BTreeSet::new();
    if let Some(proj_obj) = val.get(project).and_then(JsonValue::as_object) {
        if let Some(excl) = proj_obj
            .get("excluded_exports")
            .and_then(JsonValue::as_object)
        {
            for sym in excl.keys() {
                out.insert(sym.clone());
            }
        }
    }
    Ok(out)
}

/// Remove `verified_public_fns` from `<project>.excluded_exports` inside
/// `tools/symbol_exclusions.json`, returning the exact list of removed symbols.
pub fn update_symbol_exclusions_file(
    exclusions_path: &Path,
    project: &str,
    verified_public_fns: &[String],
) -> Result<Vec<String>, String> {
    if verified_public_fns.is_empty() || !exclusions_path.is_file() {
        return Ok(Vec::new());
    }
    let raw = fs::read_to_string(exclusions_path)
        .map_err(|e| format!("failed to read {}: {}", exclusions_path.display(), e))?;
    let mut root = parse_json(&raw)
        .map_err(|e| format!("failed to parse {}: {}", exclusions_path.display(), e))?;
    let mut removed = Vec::new();
    if let Some(proj_val) = root.as_object_mut().and_then(|m| m.get_mut(project)) {
        if let Some(excl_map) = proj_val
            .as_object_mut()
            .and_then(|m| m.get_mut("excluded_exports"))
            .and_then(JsonValue::as_object_mut)
        {
            for sym in verified_public_fns {
                if excl_map.remove(sym).is_some() {
                    removed.push(sym.clone());
                }
            }
        }
    }
    if !removed.is_empty() {
        let mut serialized = to_pretty_string(&root);
        if !serialized.ends_with('\n') {
            serialized.push('\n');
        }
        fs::write(exclusions_path, serialized)
            .map_err(|e| format!("failed to write {}: {}", exclusions_path.display(), e))?;
    }
    Ok(removed)
}

// ---------------------------------------------------------------------------
// Candidate Selection (with Transitive Wave < k Callee Closure)
// ---------------------------------------------------------------------------

pub fn build_harvest_plan(cfg: &HarvestConfig) -> Result<(HarvestPlan, DedupLibrary, Vec<FnAnalysis>), String> {
    let code_dir = cfg
        .repo_root
        .join("lean")
        .join("projects")
        .join(&cfg.project)
        .join("Code");
    if !code_dir.is_dir() {
        return Err(format!(
            "project Code directory not found: {}",
            code_dir.display()
        ));
    }

    let exclusions_path = cfg.repo_root.join("tools").join("symbol_exclusions.json");
    let excluded_exports = load_project_excluded_exports(&exclusions_path, &cfg.project)?;

    let discovered = discover_files(&[code_dir], Some(&cfg.project), None)?;
    if discovered.is_empty() {
        return Err(format!(
            "no *.c.lean or *.h.lean files found for project {}",
            cfg.project
        ));
    }

    let dedup = parse_and_deduplicate_library(cfg.project.clone(), &discovered, cfg.threads)?;
    let mut analyses = extract_all_features(&dedup, cfg.threads);
    let dag = build_call_graph_and_waves(&dedup, &mut analyses);
    classify_bottom_up(&dedup, &dag, &mut analyses);
    let specs = synthesize_all_specs(&dedup, &analyses, cfg.threads);

    let mut skipped_tus: Vec<(PathBuf, String)> = Vec::new();
    let mut skipped_tu_set: HashSet<PathBuf> = HashSet::new();
    for f in &discovered {
        let is_hdr = f
            .path
            .file_name()
            .and_then(|s| s.to_str())
            .map(|s| s.ends_with(".h.lean"))
            .unwrap_or(false);
        if is_hdr {
            continue;
        }
        if let Ok(raw) = fs::read_to_string(&f.path) {
            if let Some(reason) = tu_has_unsupported_init_globals(&raw) {
                skipped_tu_set.insert(f.path.clone());
                skipped_tus.push((f.path.clone(), reason));
            }
        }
    }
    skipped_tus.sort_by(|a, b| a.0.cmp(&b.0));

    let spec_by_cid: HashMap<usize, &GeneratedSpec> =
        specs.iter().map(|s| (s.canonical_id, s)).collect();

    // Verify whether all transitive callees of a cid are provable and in non-skipped .c.lean TUs.
    let valid_callee_closure = |start_cid: usize| -> Option<Vec<usize>> {
        let mut stack = vec![start_cid];
        let mut seen = HashSet::new();
        let mut deps = Vec::new();
        while let Some(cid) = stack.pop() {
            if !seen.insert(cid) {
                continue;
            }
            let sp = *spec_by_cid.get(&cid)?;
            if !sp.is_provable {
                return None;
            }
            let cf = &dedup.canonical_fns[cid];
            if cf.rep.is_inline
                || cf
                    .rep
                    .file
                    .file_name()
                    .and_then(|s| s.to_str())
                    .map(|s| s.ends_with(".h.lean"))
                    .unwrap_or(false)
                || skipped_tu_set.contains(&cf.rep.file)
            {
                return None;
            }
            if cid != start_cid {
                deps.push(cid);
            }
            for &callee in &sp.callee_cids {
                stack.push(callee);
            }
        }
        Some(deps)
    };

    let has_exclusions = !excluded_exports.is_empty();
    let mut eligible_public: Vec<(usize, VerusContract, Vec<usize>)> = Vec::new();

    for sp in &specs {
        if !sp.is_provable {
            continue;
        }
        let Some(summary) = sp.contract.as_ref() else {
            continue;
        };
        let cf = &dedup.canonical_fns[sp.canonical_id];
        let fn_rec = &cf.rep;

        // Skip headers, inline functions, skipped TUs, and already-contracted functions.
        if fn_rec.is_inline
            || fn_rec
                .file
                .file_name()
                .and_then(|s| s.to_str())
                .map(|s| s.ends_with(".h.lean"))
                .unwrap_or(false)
            || skipped_tu_set.contains(&fn_rec.file)
            || !fn_rec.requires.is_empty()
            || !fn_rec.modifies.is_empty()
            || !fn_rec.ensures.is_empty()
        {
            continue;
        }

        if cfg.public_only {
            if fn_rec.is_static {
                continue;
            }
            if has_exclusions && !excluded_exports.contains(&fn_rec.name) {
                continue;
            }
        }

        let Some(verus) = render_verus_contract(summary, fn_rec) else {
            continue;
        };
        let Some(deps) = valid_callee_closure(sp.canonical_id) else {
            continue;
        };
        eligible_public.push((sp.canonical_id, verus, deps));
    }

    // Deterministic order: lowest wave first, then TU path, line, name.
    eligible_public.sort_by(|(a_cid, _, _), (b_cid, _, _)| {
        let a_cf = &dedup.canonical_fns[*a_cid];
        let b_cf = &dedup.canonical_fns[*b_cid];
        let a_w = analyses[*a_cid].wave;
        let b_w = analyses[*b_cid].wave;
        a_w.cmp(&b_w)
            .then_with(|| a_cf.rep.file.cmp(&b_cf.rep.file))
            .then_with(|| a_cf.rep.start_line.cmp(&b_cf.rep.start_line))
            .then_with(|| a_cf.rep.name.cmp(&b_cf.rep.name))
    });

    // Apply `--max-tus` and `--max-fns` caps on public targets.
    let mut selected_public: BTreeMap<usize, VerusContract> = BTreeMap::new();
    let mut selected_helpers: BTreeSet<usize> = BTreeSet::new();
    let mut selected_tus: BTreeSet<PathBuf> = BTreeSet::new();

    for (cid, verus, deps) in eligible_public {
        if let Some(max_f) = cfg.max_fns {
            if selected_public.len() >= max_f {
                break;
            }
        }
        let tu_path = dedup.canonical_fns[cid].rep.file.clone();
        if let Some(max_t) = cfg.max_tus {
            if !selected_tus.contains(&tu_path) && selected_tus.len() >= max_t {
                continue;
            }
        }
        selected_tus.insert(tu_path);
        selected_public.insert(cid, verus);
        for d in deps {
            selected_helpers.insert(d);
        }
    }

    // Build final ordered candidate list (Wave ascending; helpers included if not already public).
    let mut all_cids: Vec<usize> = selected_public
        .keys()
        .copied()
        .chain(selected_helpers.iter().copied())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    all_cids.sort_by(|&a, &b| {
        let aw = analyses[a].wave;
        let bw = analyses[b].wave;
        aw.cmp(&bw)
            .then_with(|| {
                dedup.canonical_fns[a]
                    .rep
                    .file
                    .cmp(&dedup.canonical_fns[b].rep.file)
            })
            .then_with(|| {
                dedup.canonical_fns[a]
                    .rep
                    .start_line
                    .cmp(&dedup.canonical_fns[b].rep.start_line)
            })
            .then_with(|| {
                dedup.canonical_fns[a]
                    .rep
                    .name
                    .cmp(&dedup.canonical_fns[b].rep.name)
            })
    });

    let mut candidates = Vec::with_capacity(all_cids.len());
    for cid in all_cids {
        let cf = &dedup.canonical_fns[cid];
        let sp = (*spec_by_cid.get(&cid).unwrap()).clone();
        let verus = selected_public.get(&cid).cloned();
        let is_public_export = verus.is_some();
        candidates.push(HarvestCandidate {
            canonical_id: cid,
            fn_name: cf.rep.name.clone(),
            tu_file: cf.rep.file.clone(),
            lean_module: cf.rep.lean_module.clone(),
            namespace: cf.rep.namespace.clone(),
            tu_name: cf.rep.tu_name.clone(),
            start_line: cf.rep.start_line,
            end_line: cf.rep.end_line,
            is_public_export,
            spec: sp,
            verus,
        });
    }

    let total_synthesized = specs.iter().filter(|s| s.is_provable).count();
    let plan = HarvestPlan {
        project: cfg.project.clone(),
        total_unique_fns: dedup.unique_count(),
        total_synthesized,
        excluded_exports_count: excluded_exports.len(),
        skipped_tus,
        candidates,
    };
    Ok((plan, dedup, analyses))
}

// ---------------------------------------------------------------------------
// Direct Verus-Style Contract Injection into `Code/<tu>.c.lean`
// ---------------------------------------------------------------------------

fn line_of_byte_offset(src: &str, byte_off: usize) -> usize {
    let clamped = byte_off.min(src.len());
    src[..clamped].bytes().filter(|&b| b == b'\n').count() + 1
}

/// Inject Verus-style `requires` / `modifies` / `ensures` clauses directly onto the targeted
/// `c_fn` declarations inside a `.c.lean` translation unit.
///
/// Guarantees:
/// - Never alters any function body (`{ ... }`), preserving byte-for-byte emitted C equality.
/// - Never modifies functions that already carry `requires`/`modifies`/`ensures` clauses.
/// - Places `c_spec_lib C99.Spec` and any needed local `c_spec_pred` right before `c_tu_begin`
///   (adding 0 LOC to `Contract.lean` and `Safety.lean`).
pub fn inject_contracts_in_tu_source(
    orig_src: &str,
    tu_candidates: &[&HarvestCandidate],
) -> Result<TuInjectionResult, String> {
    let public_cands: Vec<&HarvestCandidate> = tu_candidates
        .iter()
        .copied()
        .filter(|c| c.is_public_export && c.verus.is_some())
        .collect();
    if public_cands.is_empty() {
        return Ok(TuInjectionResult {
            content: orig_src.to_string(),
            injected_fns: Vec::new(),
            fn_spans: Vec::new(),
        });
    }

    let cand_by_name: HashMap<&str, &HarvestCandidate> = public_cands
        .iter()
        .map(|c| (c.fn_name.as_str(), *c))
        .collect();

    let toks = tokenize(orig_src);
    let mut insertions: Vec<(usize, String, Option<(usize, String, usize)>)> = Vec::new();
    let mut needed_preds: BTreeSet<LocalPredKind> = BTreeSet::new();
    let mut injected_fns: Vec<String> = Vec::new();

    // Locate each target `c_fn ... <name>(...) { ... }` and compute exact insertion byte offset
    // right after the parameter list closing `)`.
    let mut i = 0usize;
    while i < toks.len() {
        if toks[i].kind == TokKind::Ident && toks[i].text(orig_src) == "c_fn" {
            // Find the first `(` starting the parameter list (skipping any `c_fn` attributes).
            let mut lparen_idx = None;
            let mut j = i + 1;
            while j < toks.len() {
                if toks[j].kind == TokKind::LParen {
                    lparen_idx = Some(j);
                    break;
                }
                if toks[j].kind == TokKind::LBrace || toks[j].kind == TokKind::Semi {
                    break;
                }
                j += 1;
            }
            let Some(lp) = lparen_idx else {
                i += 1;
                continue;
            };
            if lp == 0 || toks[lp - 1].kind != TokKind::Ident {
                i = lp + 1;
                continue;
            }
            let fn_name = toks[lp - 1].text(orig_src);
            let Some(rp) = find_matching(&toks, lp, TokKind::LParen, TokKind::RParen) else {
                i = lp + 1;
                continue;
            };
            // Find the opening `{` of the function body and check whether contracts already exist.
            let mut body_lbrace = None;
            let mut has_existing_contract = false;
            let mut k = rp + 1;
            while k < toks.len() {
                if toks[k].kind == TokKind::LBrace {
                    body_lbrace = Some(k);
                    break;
                }
                if toks[k].kind == TokKind::Ident {
                    let kw = toks[k].text(orig_src);
                    if kw == "requires" || kw == "modifies" || kw == "ensures" {
                        has_existing_contract = true;
                    }
                }
                k += 1;
            }
            let Some(lb) = body_lbrace else {
                i = rp + 1;
                continue;
            };
            let rb = find_matching(&toks, lb, TokKind::LBrace, TokKind::RBrace).unwrap_or(lb);

            if !has_existing_contract {
                if let Some(&cand) = cand_by_name.get(fn_name) {
                    if let Some(vc) = cand.verus.as_ref() {
                        for &pk in &vc.needed_preds {
                            needed_preds.insert(pk);
                        }
                        let insert_pos = toks[rp].end as usize;
                        let clause = format!(
                            "\n  requires {};\n  modifies {};\n  ensures {};",
                            vc.requires, vc.modifies, vc.ensures
                        );
                        insertions.push((
                            insert_pos,
                            clause,
                            Some((cand.canonical_id, cand.fn_name.clone(), toks[rb].end as usize)),
                        ));
                        injected_fns.push(cand.fn_name.clone());
                    }
                }
            }
            i = rb + 1;
            continue;
        }
        i += 1;
    }

    if insertions.is_empty() {
        return Ok(TuInjectionResult {
            content: orig_src.to_string(),
            injected_fns: Vec::new(),
            fn_spans: Vec::new(),
        });
    }

    // Build preamble insertion right before `c_tu_begin` (`c_spec_lib C99.Spec` + any local preds).
    let mut preamble = String::new();
    if !orig_src.contains("c_spec_lib ") {
        preamble.push_str("c_spec_lib C99.Spec\n");
    }
    for pk in &needed_preds {
        let (pred_name, snippet) = local_pred_lean_snippet(*pk);
        if !orig_src.contains(pred_name) {
            preamble.push_str(snippet);
        }
    }
    if !preamble.is_empty() {
        if let Some(tu_begin_pos) = orig_src.find("c_tu_begin ") {
            // Insert at the start of the `c_tu_begin` line.
            let line_start = orig_src[..tu_begin_pos]
                .rfind('\n')
                .map(|p| p + 1)
                .unwrap_or(0);
            preamble.push('\n');
            insertions.push((line_start, preamble, None));
        } else {
            return Err("cannot locate `c_tu_begin` for `c_spec_lib` insertion".to_string());
        }
    }

    // Apply all insertions in ascending byte order and compute exact new 1-based line spans.
    insertions.sort_by_key(|(pos, _, _)| *pos);

    let mut out = String::with_capacity(orig_src.len() + 512);
    let mut cursor = 0usize;
    let mut delta = 0usize;
    let mut pending_spans: Vec<(usize, String, usize, usize)> = Vec::new();

    for (pos, text, meta) in &insertions {
        let start_in_orig = *pos;
        out.push_str(&orig_src[cursor..start_in_orig]);
        let new_start_byte = out.len();
        out.push_str(text);
        delta += text.len();
        cursor = start_in_orig;
        if let Some((cid, fname, orig_end_byte)) = meta {
            // Find start of the `c_fn` line just before `new_start_byte`.
            let fn_line_start = out[..new_start_byte]
                .rfind("c_fn ")
                .unwrap_or(new_start_byte);
            pending_spans.push((*cid, fname.clone(), fn_line_start, orig_end_byte + delta));
        }
    }
    out.push_str(&orig_src[cursor..]);

    let fn_spans = pending_spans
        .into_iter()
        .map(|(cid, fn_name, sb, eb)| FnLineSpan {
            canonical_id: cid,
            fn_name,
            start_line: line_of_byte_offset(&out, sb),
            end_line: line_of_byte_offset(&out, eb),
        })
        .collect();

    Ok(TuInjectionResult {
        content: out,
        injected_fns,
        fn_spans,
    })
}

// ---------------------------------------------------------------------------
// Compact `AutoHarvest.lean` Proof Module Rendering (`SepLogic.PCM.ContractBridge`)
// ---------------------------------------------------------------------------

fn bridge_helper_for_candidate(c: &HarvestCandidate) -> Option<&'static str> {
    let summary = c.spec.contract.as_ref()?;
    match unwrap_contract(summary) {
        ContractSummary::PureLeaf { ret } => match ret {
            ReturnContractKind::Void => Some("bridge_leaf_void"),
            ReturnContractKind::Scalar => Some("bridge_leaf_scalar"),
            ReturnContractKind::Bool => Some("bridge_leaf_bool"),
            ReturnContractKind::CStr => Some("bridge_leaf_cstr"),
            ReturnContractKind::OptCStr => Some("bridge_leaf_opt_cstr"),
            ReturnContractKind::NullPtr => Some("bridge_leaf_null"),
            _ => None,
        },
        ContractSummary::FreeWrapper { .. } => Some("bridge_free_wrapper"),
        _ => None,
    }
}

/// Render `lean/projects/<Name>/Proof/AutoHarvest.lean` in strict bottom-up topological wave
/// order and return exact 1-based line spans for every emitted function block so Lean compiler
/// errors map 1-to-1 back to failing functions during auto-pruning.
pub fn render_auto_harvest_lean(
    project: &str,
    candidates: &[HarvestCandidate],
    has_safety_module: bool,
) -> RenderedHarvestProof {
    let mut out = String::with_capacity(candidates.len() * 1400 + 1024);

    out.push_str("import SepLogic.PCM\n");
    if has_safety_module {
        let _ = writeln!(out, "import {}.Safety", project);
    }

    let mut modules: BTreeSet<&str> = BTreeSet::new();
    let mut namespaces: BTreeSet<&str> = BTreeSet::new();
    for c in candidates {
        if !c.lean_module.is_empty() {
            modules.insert(c.lean_module.as_str());
        }
        if !c.namespace.is_empty() {
            namespaces.insert(c.namespace.as_str());
        }
    }
    for m in &modules {
        let _ = writeln!(out, "import {}", m);
    }

    let _ = writeln!(
        out,
        "\n/-!\n# Auto-Harvested `SepLogic.PCM` Proofs for `{}`\n\n\
Generated by `oss-proof proof-driver harvest` (0 TCB additions, backed by `SepLogic.PCM.ContractBridge`).\n\
-/\n\nnamespace {}.Proof.AutoHarvest\n\n\
open Machine C99 C99.Sem C99.Proof C99.Logic C99.Spec\n\
open SepLogic.PCM SepLogic.PCM.ContractBridge",
        project, project
    );
    for ns in &namespaces {
        let _ = writeln!(out, "open {}", ns);
    }
    out.push('\n');

    let mut fn_spans: Vec<FnLineSpan> = Vec::with_capacity(candidates.len());

    // Emit in wave order (candidates are already sorted wave-ascending).
    for c in candidates {
        let start_line = out.bytes().filter(|&b| b == b'\n').count() + 1;
        let role = if c.is_public_export {
            "public export"
        } else {
            "internal Wave<k helper"
        };
        let _ = writeln!(
            out,
            "/-! ### `{}` (Wave {}, `{}`, {}) -/\n",
            c.fn_name, c.spec.wave, c.spec.pattern, role
        );
        out.push_str(&c.spec.spec_code);
        out.push_str("\n\n");
        out.push_str(&c.spec.body_code);
        out.push('\n');
        if !c.spec.fnvalid_code.is_empty() {
            out.push('\n');
            out.push_str(&c.spec.fnvalid_code);
            out.push('\n');
        }

        // Emit one-shot `ContractBridge` concrete safety/termination/frame bridge for leaf & free exports.
        if c.is_public_export && !c.spec.fnvalid_code.is_empty() {
            if let Some(bridge_fn) = bridge_helper_for_candidate(c) {
                let ident = sanitize_ident(&c.fn_name);
                let tu_sym = format!("{}_fn_{}", c.tu_name, c.fn_name);
                if bridge_fn == "bridge_leaf_scalar"
                    || bridge_fn == "bridge_leaf_void"
                    || bridge_fn == "bridge_leaf_cstr"
                    || bridge_fn == "bridge_leaf_opt_cstr"
                    || bridge_fn == "bridge_leaf_null"
                    || bridge_fn == "bridge_leaf_bool"
                {
                    let _ = writeln!(
                        out,
                        "\n/-- One-shot `ContractBridge` safety + loop-free termination bridge for `{}`. -/\n\
theorem {}_bridge_fnValid {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}\n\
    (hfn : prog.fns \"{}\" = some {}) :\n\
    ∀ n, PCMFnValid prog cfg ext n \"{}\" {} :=\n\
  fun n => {} (n := n) hfn",
                        c.fn_name,
                        ident,
                        c.fn_name,
                        tu_sym,
                        c.fn_name,
                        c.spec.spec_name,
                        c.spec.fnvalid_thm
                    );
                }
            }
        }

        let end_line = out.bytes().filter(|&b| b == b'\n').count();
        fn_spans.push(FnLineSpan {
            canonical_id: c.canonical_id,
            fn_name: c.fn_name.clone(),
            start_line,
            end_line: end_line.max(start_line),
        });
        out.push('\n');
    }

    let _ = writeln!(out, "end {}.Proof.AutoHarvest", project);

    RenderedHarvestProof {
        content: out,
        fn_spans,
    }
}

// ---------------------------------------------------------------------------
// Project Root (`<Name>.lean`) & Proof Root (`<Name>/Proof.lean`) Wiring
// ---------------------------------------------------------------------------

fn qualified_tu_ident(project: &str, namespace: &str, tu_name: &str) -> String {
    let prefix = format!("{}.", project);
    let rel_ns = namespace.strip_prefix(&prefix).unwrap_or(namespace);
    if rel_ns.is_empty() || rel_ns == project {
        tu_name.to_string()
    } else {
        format!("{}.{}", rel_ns, tu_name)
    }
}

/// Wire newly contracted TUs into `lean/projects/<Name>.lean` (`contractedFiles`, `allFiles`,
/// and `allContracts`) without duplicating entries.
pub fn wire_project_root_lean(
    orig_src: &str,
    project: &str,
    harvested_tus: &[(String, String)], // (namespace, tu_name)
) -> String {
    if harvested_tus.is_empty() {
        return orig_src.to_string();
    }
    let mut src = orig_src.to_string();
    let mut new_tu_refs: Vec<String> = Vec::new();
    let mut new_contract_refs: Vec<String> = Vec::new();

    for (ns, tu_name) in harvested_tus {
        let q = qualified_tu_ident(project, ns, tu_name);
        let c = format!("{}Contracts", q);
        if !new_tu_refs.contains(&q) {
            new_tu_refs.push(q);
        }
        if !new_contract_refs.contains(&c) {
            new_contract_refs.push(c);
        }
    }

    // 1. Add missing TU entries to `def contractedFiles : List C99.TU := [...]`
    if let Some(cf_pos) = src.find("def contractedFiles") {
        if let Some(rel_lb) = src[cf_pos..].find('[') {
            let lb = cf_pos + rel_lb;
            if let Some(rel_rb) = src[lb..].find(']') {
                let rb = lb + rel_rb;
                let existing = &src[lb + 1..rb];
                let to_add: Vec<&String> = new_tu_refs
                    .iter()
                    .filter(|r| !existing.contains(r.as_str()))
                    .collect();
                if !to_add.is_empty() {
                    let trimmed = existing.trim();
                    let sep = if trimmed.is_empty() { "" } else { ", " };
                    let addition = to_add
                        .iter()
                        .map(|s| s.as_str())
                        .collect::<Vec<_>>()
                        .join(", ");
                    src.insert_str(rb, &format!("{}{}", sep, addition));
                }
            }
        }
    }

    // 2. Remove moved TU entries from `def allFiles : List C99.TU := contractedFiles ++ [...]`
    if let Some(af_pos) = src.find("def allFiles") {
        if let Some(rel_lb) = src[af_pos..].find('[') {
            let lb = af_pos + rel_lb;
            if let Some(rel_rb) = src[lb..].find(']') {
                let rb = lb + rel_rb;
                let inner = src[lb + 1..rb].to_string();
                let kept: Vec<&str> = inner
                    .split(',')
                    .map(str::trim)
                    .filter(|item| !item.is_empty())
                    .filter(|item| !new_tu_refs.iter().any(|r| r == item))
                    .collect();
                let replacement = if kept.is_empty() {
                    String::new()
                } else {
                    format!("\n   {}", kept.join(",\n   "))
                };
                src.replace_range(lb + 1..rb, &replacement);
            }
        }
    }

    // 3. Append missing `<QualTu>Contracts` to `def allContracts : List (C99.FnContract Unit) := ...`
    if let Some(ac_pos) = src.find("def allContracts") {
        let end_pos = src[ac_pos..]
            .find(&format!("\nend {}", project))
            .map(|p| ac_pos + p)
            .unwrap_or(src.len());
        let ac_slice = &src[ac_pos..end_pos];
        let to_add: Vec<&String> = new_contract_refs
            .iter()
            .filter(|r| !ac_slice.contains(r.as_str()))
            .collect();
        if !to_add.is_empty() {
            let insert_at = ac_slice.trim_end().len() + ac_pos;
            let mut suffix = String::new();
            for r in to_add {
                let _ = write!(suffix, " ++\n  {}", r);
            }
            src.insert_str(insert_at, &suffix);
        }
    }

    src
}

/// Wire `import <Project>.Proof.AutoHarvest` into `lean/projects/<Project>/Proof.lean`.
pub fn wire_project_proof_lean(orig_src: &str, project: &str) -> String {
    let import_line = format!("import {}.Proof.AutoHarvest", project);
    if orig_src.lines().any(|l| l.trim() == import_line) {
        return orig_src.to_string();
    }
    // Insert right after the last leading `import ...` line.
    let mut last_import_end = 0usize;
    let mut offset = 0usize;
    for line in orig_src.split_inclusive('\n') {
        let trimmed = line.trim_start();
        if trimmed.starts_with("import ") {
            last_import_end = offset + line.len();
        } else if !trimmed.is_empty() && last_import_end > 0 {
            break;
        }
        offset += line.len();
    }
    let mut out = String::with_capacity(orig_src.len() + import_line.len() + 2);
    out.push_str(&orig_src[..last_import_end]);
    out.push_str(&import_line);
    out.push('\n');
    out.push_str(&orig_src[last_import_end..]);
    out
}

// ---------------------------------------------------------------------------
// Lean 4 Compiler Diagnostic Parser
// ---------------------------------------------------------------------------

/// Parse Lean 4 compiler error diagnostics from combined stdout/stderr.
///
/// Recognizes both standard Lean 4 formats:
/// - `<file>:<line>:<col>: error: <msg>` / `<file>:<line>:<col>: error(...): <msg>`
/// - `error: <file>:<line>:<col>: <msg>`
pub fn parse_lean_error_diagnostics(output: &str) -> Vec<LeanDiagnostic> {
    let mut diags = Vec::new();
    for raw_line in output.lines() {
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }
        // Form 1: `error: <path>:<line>:<col>: <msg>`
        if let Some(rest) = line.strip_prefix("error:") {
            let rest = rest.trim_start();
            if let Some((file, ln, col, msg)) = parse_file_line_col(rest) {
                diags.push(LeanDiagnostic {
                    file,
                    line: ln,
                    col,
                    message: msg,
                });
                continue;
            }
        }
        // Form 2: `<path>:<line>:<col>: error...`
        if let Some((file, ln, col, after)) = parse_file_line_col(line) {
            let after_t = after.trim_start();
            if after_t.starts_with("error:") || after_t.starts_with("error(") {
                diags.push(LeanDiagnostic {
                    file,
                    line: ln,
                    col,
                    message: after_t.to_string(),
                });
            }
        }
    }
    diags
}

fn parse_file_line_col(s: &str) -> Option<(String, usize, usize, String)> {
    // Look for `.lean:<line>:<col>:` anchor so colons elsewhere don't confuse parsing.
    let anchor = s.find(".lean:")?;
    let file_end = anchor + 5; // include ".lean"
    let file = s[..file_end].trim().to_string();
    let rest = &s[file_end + 1..];
    let c1 = rest.find(':')?;
    let line: usize = rest[..c1].parse().ok()?;
    let rest2 = &rest[c1 + 1..];
    let c2 = rest2.find(':')?;
    let col: usize = rest2[..c2].parse().ok()?;
    let msg = rest2[c2 + 1..].trim().to_string();
    Some((file, line, col, msg))
}

fn paths_match(diag_file: &str, target_path: &Path) -> bool {
    let diag_norm = diag_file.replace('\\', "/");
    let target_norm = target_path.to_string_lossy().replace('\\', "/");
    if target_norm == diag_norm
        || target_norm.ends_with(&format!("/{}", diag_norm))
        || diag_norm.ends_with(&format!("/{}", target_norm))
    {
        return true;
    }
    // Compare trailing `lean/projects/...` suffix if present on both.
    if let (Some(i1), Some(i2)) = (
        diag_norm.find("lean/projects/"),
        target_norm.find("lean/projects/"),
    ) {
        return diag_norm[i1..] == target_norm[i2..];
    }
    // Fallback to matching exact filename for `AutoHarvest.lean`.
    if diag_norm.ends_with("AutoHarvest.lean") && target_norm.ends_with("AutoHarvest.lean") {
        return true;
    }
    false
}

/// Map parsed Lean diagnostics back to failing candidate canonical IDs (plus any dependent
/// `c2_forward_pcm` callers whose callee failed).
pub fn map_diagnostics_to_failing_cids(
    diags: &[LeanDiagnostic],
    candidates: &[HarvestCandidate],
    auto_harvest_path: &Path,
    auto_harvest_spans: &[FnLineSpan],
    tu_spans: &HashMap<PathBuf, Vec<FnLineSpan>>,
) -> BTreeMap<usize, String> {
    let mut failing: BTreeMap<usize, String> = BTreeMap::new();

    for d in diags {
        if paths_match(&d.file, auto_harvest_path) {
            if let Some(sp) = auto_harvest_spans
                .iter()
                .find(|s| d.line >= s.start_line && d.line <= s.end_line)
            {
                failing
                    .entry(sp.canonical_id)
                    .or_insert_with(|| format!("AutoHarvest.lean:{}: {}", d.line, d.message));
            }
            continue;
        }
        for (tu_path, spans) in tu_spans {
            if paths_match(&d.file, tu_path) {
                if let Some(sp) = spans
                    .iter()
                    .find(|s| d.line >= s.start_line && d.line <= s.end_line)
                {
                    failing
                        .entry(sp.canonical_id)
                        .or_insert_with(|| format!("{}:{}: {}", d.file, d.line, d.message));
                } else {
                    // Error in this TU outside a specific function span (e.g. `c_tu_end` or preamble):
                    // prune all remaining candidates in this TU so the rest of the batch can succeed.
                    for c in candidates.iter().filter(|c| &c.tu_file == tu_path) {
                        failing
                            .entry(c.canonical_id)
                            .or_insert_with(|| format!("{}:{}: {}", d.file, d.line, d.message));
                    }
                }
            }
        }
    }

    // Transitive cascade: if callee `g` failed, prune any forwarder `f` calling `g`.
    let mut changed = true;
    while changed {
        changed = false;
        for c in candidates {
            if failing.contains_key(&c.canonical_id) {
                continue;
            }
            if let Some(&bad_callee) = c
                .spec
                .callee_cids
                .iter()
                .find(|cid| failing.contains_key(cid))
            {
                let callee_name = candidates
                    .iter()
                    .find(|x| x.canonical_id == bad_callee)
                    .map(|x| x.fn_name.as_str())
                    .unwrap_or("callee");
                failing.insert(
                    c.canonical_id,
                    format!("pruned because callee `{}` failed verification", callee_name),
                );
                changed = true;
            }
        }
    }

    failing
}

// ---------------------------------------------------------------------------
// End-to-End Verify-and-Auto-Prune Runner
// ---------------------------------------------------------------------------

struct FileSnapshots {
    originals: BTreeMap<PathBuf, Option<String>>,
}

impl FileSnapshots {
    fn new() -> Self {
        Self {
            originals: BTreeMap::new(),
        }
    }

    fn record(&mut self, path: &Path) -> Result<(), String> {
        if self.originals.contains_key(path) {
            return Ok(());
        }
        if path.is_file() {
            let content = fs::read_to_string(path)
                .map_err(|e| format!("failed to snapshot {}: {}", path.display(), e))?;
            self.originals.insert(path.to_path_buf(), Some(content));
        } else {
            self.originals.insert(path.to_path_buf(), None);
        }
        Ok(())
    }

    fn original_of(&self, path: &Path) -> Option<&str> {
        self.originals.get(path).and_then(|o| o.as_deref())
    }

    fn restore_all(&self) -> Result<(), String> {
        for (path, orig) in &self.originals {
            match orig {
                Some(content) => {
                    fs::write(path, content)
                        .map_err(|e| format!("failed to restore {}: {}", path.display(), e))?;
                }
                None => {
                    if path.exists() {
                        let _ = fs::remove_file(path);
                    }
                }
            }
        }
        Ok(())
    }
}

fn run_verify_command(cfg: &HarvestConfig) -> Result<(bool, String), String> {
    let output = if let Some(cmd_str) = &cfg.verify_cmd {
        Command::new("sh")
            .arg("-c")
            .arg(cmd_str)
            .current_dir(&cfg.repo_root)
            .output()
            .map_err(|e| format!("failed to spawn `--verify-cmd`: {}", e))?
    } else {
        Command::new("lake")
            .arg("build")
            .arg("--wfail")
            .arg(&cfg.project)
            .arg(format!("{}.Proof", cfg.project))
            .current_dir(&cfg.repo_root)
            .output()
            .map_err(|e| format!("failed to spawn `lake build`: {}", e))?
    };

    let mut combined = String::from_utf8_lossy(&output.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&output.stderr);
    if !stderr.is_empty() {
        if !combined.is_empty() && !combined.ends_with('\n') {
            combined.push('\n');
        }
        combined.push_str(&stderr);
    }
    Ok((output.status.success(), combined))
}

/// Run the complete `oss-proof proof-driver harvest` pipeline (including verify-and-auto-prune
/// and `tools/symbol_exclusions.json` update when `!cfg.dry_run`).
pub fn run_harvest(cfg: &HarvestConfig) -> Result<HarvestOutcome, String> {
    let t0 = Instant::now();
    let (plan, _dedup, _analyses) = build_harvest_plan(cfg)?;

    let initial_public_candidates = plan
        .candidates
        .iter()
        .filter(|c| c.is_public_export)
        .count();

    if cfg.dry_run || initial_public_candidates == 0 {
        let verified_public_fns: Vec<String> = plan
            .candidates
            .iter()
            .filter(|c| c.is_public_export)
            .map(|c| c.fn_name.clone())
            .collect();
        let verified_helper_fns: Vec<String> = plan
            .candidates
            .iter()
            .filter(|c| !c.is_public_export)
            .map(|c| c.fn_name.clone())
            .collect();
        let touched_tus: Vec<PathBuf> = plan
            .candidates
            .iter()
            .filter(|c| c.is_public_export)
            .map(|c| c.tu_file.clone())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        return Ok(HarvestOutcome {
            project: cfg.project.clone(),
            dry_run: cfg.dry_run,
            total_unique_fns: plan.total_unique_fns,
            total_synthesized: plan.total_synthesized,
            excluded_exports_count: plan.excluded_exports_count,
            rounds: 0,
            initial_public_candidates,
            verified_public_fns,
            verified_helper_fns,
            pruned_fns: Vec::new(),
            skipped_tus: plan.skipped_tus,
            touched_tus,
            auto_harvest_path: None,
            exclusions_removed: Vec::new(),
            elapsed_sec: t0.elapsed().as_secs_f64(),
        });
    }

    let proj_dir = cfg.repo_root.join("lean").join("projects");
    let project_root_lean = proj_dir.join(format!("{}.lean", cfg.project));
    let project_safety_lean = proj_dir.join(&cfg.project).join("Safety.lean");
    let project_proof_lean = proj_dir.join(&cfg.project).join("Proof.lean");
    let auto_harvest_path = proj_dir
        .join(&cfg.project)
        .join("Proof")
        .join("AutoHarvest.lean");
    let has_safety_module = project_safety_lean.is_file();

    // Snapshot every file we may touch so pruning/rollback is always exact & byte-identical.
    let mut snapshots = FileSnapshots::new();
    for c in &plan.candidates {
        snapshots.record(&c.tu_file)?;
    }
    if project_root_lean.is_file() {
        snapshots.record(&project_root_lean)?;
    }
    if project_proof_lean.is_file() {
        snapshots.record(&project_proof_lean)?;
    }
    snapshots.record(&auto_harvest_path)?;

    let mut active: Vec<HarvestCandidate> = plan.candidates.clone();
    let mut pruned_fns: Vec<(String, String)> = Vec::new();
    let max_rounds = active.len() + 2;
    let mut rounds = 0usize;

    let verified_ok = loop {
        // Drop any helper candidate no longer referenced by any active public candidate.
        let mut needed_cids: HashSet<usize> = active
            .iter()
            .filter(|c| c.is_public_export)
            .map(|c| c.canonical_id)
            .collect();
        let mut stack: Vec<usize> = needed_cids.iter().copied().collect();
        while let Some(cid) = stack.pop() {
            if let Some(c) = active.iter().find(|x| x.canonical_id == cid) {
                for &dep in &c.spec.callee_cids {
                    if needed_cids.insert(dep) {
                        stack.push(dep);
                    }
                }
            }
        }
        active.retain(|c| needed_cids.contains(&c.canonical_id));

        let active_public_count = active.iter().filter(|c| c.is_public_export).count();
        if active_public_count == 0 {
            snapshots.restore_all()?;
            break false;
        }

        rounds += 1;
        if rounds > max_rounds {
            snapshots.restore_all()?;
            return Err("harvest auto-prune exceeded maximum rounds".to_string());
        }

        // 1. Re-apply contracts cleanly from original snapshots for every candidate TU.
        let mut by_tu: BTreeMap<PathBuf, Vec<&HarvestCandidate>> = BTreeMap::new();
        for c in &active {
            if c.is_public_export {
                by_tu.entry(c.tu_file.clone()).or_default().push(c);
            }
        }

        let mut tu_spans: HashMap<PathBuf, Vec<FnLineSpan>> = HashMap::new();
        let mut harvested_tu_meta: Vec<(String, String)> = Vec::new();

        for (tu_path, orig_opt) in &snapshots.originals {
            // Only process `.c.lean` TU files in this loop.
            let is_tu = tu_path
                .file_name()
                .and_then(|s| s.to_str())
                .map(|s| s.ends_with(".c.lean"))
                .unwrap_or(false);
            if !is_tu {
                continue;
            }
            let Some(orig_src) = orig_opt.as_deref() else {
                continue;
            };
            if let Some(cands) = by_tu.get(tu_path) {
                let inj = inject_contracts_in_tu_source(orig_src, cands)?;
                fs::write(tu_path, &inj.content)
                    .map_err(|e| format!("failed to write {}: {}", tu_path.display(), e))?;
                tu_spans.insert(tu_path.clone(), inj.fn_spans);
                if let Some(first) = cands.first() {
                    harvested_tu_meta.push((first.namespace.clone(), first.tu_name.clone()));
                }
            } else {
                // All candidates in this TU were pruned — restore original TU byte-for-byte!
                fs::write(tu_path, orig_src)
                    .map_err(|e| format!("failed to restore {}: {}", tu_path.display(), e))?;
            }
        }

        // 2. Render `AutoHarvest.lean`
        if let Some(parent) = auto_harvest_path.parent() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create {}: {}", parent.display(), e))?;
        }
        let rendered = render_auto_harvest_lean(&cfg.project, &active, has_safety_module);
        fs::write(&auto_harvest_path, &rendered.content)
            .map_err(|e| format!("failed to write {}: {}", auto_harvest_path.display(), e))?;

        // 3. Wire `<Project>.lean` and `<Project>/Proof.lean` from clean snapshots.
        if let Some(orig_root) = snapshots.original_of(&project_root_lean) {
            let wired = wire_project_root_lean(orig_root, &cfg.project, &harvested_tu_meta);
            fs::write(&project_root_lean, wired)
                .map_err(|e| format!("failed to write {}: {}", project_root_lean.display(), e))?;
        }
        if let Some(orig_proof) = snapshots.original_of(&project_proof_lean) {
            let wired = wire_project_proof_lean(orig_proof, &cfg.project);
            fs::write(&project_proof_lean, wired)
                .map_err(|e| format!("failed to write {}: {}", project_proof_lean.display(), e))?;
        }

        // 4. Verify!
        let (ok, output) = run_verify_command(cfg)?;
        if ok {
            break true;
        }

        // 5. Parse Lean compiler diagnostics and prune ONLY failing functions (+ callers).
        let diags = parse_lean_error_diagnostics(&output);
        let failing = map_diagnostics_to_failing_cids(
            &diags,
            &active,
            &auto_harvest_path,
            &rendered.fn_spans,
            &tu_spans,
        );
        if failing.is_empty() {
            // Unmapped build failure (e.g. broken environment) — restore everything cleanly!
            snapshots.restore_all()?;
            let snippet: String = output.lines().take(20).collect::<Vec<_>>().join("\n");
            return Err(format!(
                "verification failed without mappable function diagnostics; restored original files:\n{}",
                snippet
            ));
        }

        for (cid, reason) in &failing {
            if let Some(c) = active.iter().find(|x| x.canonical_id == *cid) {
                pruned_fns.push((c.fn_name.clone(), reason.clone()));
            }
        }
        active.retain(|c| !failing.contains_key(&c.canonical_id));
    };

    let verified_public_fns: Vec<String> = if verified_ok {
        active
            .iter()
            .filter(|c| c.is_public_export)
            .map(|c| c.fn_name.clone())
            .collect()
    } else {
        Vec::new()
    };
    let verified_helper_fns: Vec<String> = if verified_ok {
        active
            .iter()
            .filter(|c| !c.is_public_export)
            .map(|c| c.fn_name.clone())
            .collect()
    } else {
        Vec::new()
    };
    let touched_tus: Vec<PathBuf> = if verified_ok {
        active
            .iter()
            .filter(|c| c.is_public_export)
            .map(|c| c.tu_file.clone())
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect()
    } else {
        Vec::new()
    };

    // 6. Update `tools/symbol_exclusions.json` removing ONLY cleanly verified public symbols!
    let exclusions_removed = if verified_ok && !verified_public_fns.is_empty() {
        let exclusions_path = cfg.repo_root.join("tools").join("symbol_exclusions.json");
        update_symbol_exclusions_file(&exclusions_path, &cfg.project, &verified_public_fns)?
    } else {
        Vec::new()
    };

    Ok(HarvestOutcome {
        project: cfg.project.clone(),
        dry_run: false,
        total_unique_fns: plan.total_unique_fns,
        total_synthesized: plan.total_synthesized,
        excluded_exports_count: plan.excluded_exports_count,
        rounds,
        initial_public_candidates,
        verified_public_fns,
        verified_helper_fns,
        pruned_fns,
        skipped_tus: plan.skipped_tus,
        touched_tus,
        auto_harvest_path: if verified_ok {
            Some(auto_harvest_path)
        } else {
            None
        },
        exclusions_removed,
        elapsed_sec: t0.elapsed().as_secs_f64(),
    })
}

pub fn harvest_outcome_to_json(o: &HarvestOutcome) -> JsonValue {
    JsonValue::obj([
        ("command", JsonValue::str("harvest")),
        ("project", JsonValue::str(&o.project)),
        ("dry_run", JsonValue::Bool(o.dry_run)),
        ("total_unique_fns", JsonValue::usize(o.total_unique_fns)),
        ("total_synthesized", JsonValue::usize(o.total_synthesized)),
        (
            "excluded_exports_count",
            JsonValue::usize(o.excluded_exports_count),
        ),
        ("verify_rounds", JsonValue::usize(o.rounds)),
        (
            "initial_public_candidates",
            JsonValue::usize(o.initial_public_candidates),
        ),
        (
            "verified_public_count",
            JsonValue::usize(o.verified_public_fns.len()),
        ),
        (
            "verified_helper_count",
            JsonValue::usize(o.verified_helper_fns.len()),
        ),
        ("pruned_count", JsonValue::usize(o.pruned_fns.len())),
        (
            "verified_public_fns",
            JsonValue::arr(o.verified_public_fns.iter().map(JsonValue::str)),
        ),
        (
            "verified_helper_fns",
            JsonValue::arr(o.verified_helper_fns.iter().map(JsonValue::str)),
        ),
        (
            "pruned_fns",
            JsonValue::arr(o.pruned_fns.iter().map(|(f, r)| {
                JsonValue::obj([("name", JsonValue::str(f)), ("reason", JsonValue::str(r))])
            })),
        ),
        (
            "skipped_tus",
            JsonValue::arr(o.skipped_tus.iter().map(|(p, r)| {
                JsonValue::obj([
                    ("file", JsonValue::str(p.display().to_string())),
                    ("reason", JsonValue::str(r)),
                ])
            })),
        ),
        (
            "touched_tus",
            JsonValue::arr(
                o.touched_tus
                    .iter()
                    .map(|p| JsonValue::str(p.display().to_string())),
            ),
        ),
        (
            "auto_harvest_path",
            match &o.auto_harvest_path {
                Some(p) => JsonValue::str(p.display().to_string()),
                None => JsonValue::Null,
            },
        ),
        (
            "exclusions_removed",
            JsonValue::arr(o.exclusions_removed.iter().map(JsonValue::str)),
        ),
        ("elapsed_sec", JsonValue::f64_round(o.elapsed_sec, 4)),
    ])
}
