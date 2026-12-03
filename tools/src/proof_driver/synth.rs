//! `SepLogic.PCM.AutoPCM` specification and zero-`sorry` Lean 4 proof synthesizer.
//!
//! Synthesizes standalone `SepLogic.PCM` Lean 4 proof modules for C0, C1, and C2 patterns:
//!   - `c0_leaf_pcm` / `c0_switch_pcm`       : pure scalar/const/void leaves & switches
//!   - `c0_str_leaf_pcm` / `c0_str_switch_pcm`: M8 `CStrVal` string-literal returns (incl. string `c_define_const`)
//!   - `c0_str_opt_leaf_pcm`                 : M8 nullable `por ⌜rv = .null⌝ (∃ bs, CStrVal rv full bs)` returns
//!   - `c0_static_pcm` / `c0_switch_static_pcm`: leaves with function-local static arrays/addresses
//!   - `c1_global_get_pcm` / `c1_global_set_pcm`: read-only global getters & `PointsToRW` mutable global setters
//!   - `c1_struct_get_pcm` / `c1_struct_multi_get_pcm`: M3 arbitrary-offset 1..4-field partial-struct getters
//!   - `c1_null_struct_get_pcm`              : M3+M4 null-guarded `OptStruct` struct getters
//!   - `c1_struct_set_pcm` / `c1_struct_multi_set_pcm`: M3 arbitrary-offset 1..4-field `PointsToRW`/`PointsToAny` struct setters
//!   - `c1_multi_struct_get_pcm`             : M3 arbitrary-offset 2-struct read-only comparators
//!   - `c1_scalar_ptr_get_pcm` / `c1_scalar_ptr_set_pcm`: M3 arbitrary-offset scalar `*p` accessors
//!   - `c2_free_wrapper_pcm`                 : C2 wide `free(p)` / `if (p) free(p);` wrappers (`pcmFreeSpec`, `PCMOrNullHeap`)
//!   - `c2_malloc_wrapper_pcm`               : C2 `malloc(n)` / `if (n == 0) return NULL;` wrappers (`pcmMallocSpec`, M8 `PCMHeapBlock`)
//!   - `c2_memcpy_memset_wrapper_pcm`        : C2 `memcpy`/`memset` wrappers (`pcmMemcpySpec`/`pcmMemsetSpec`, ISO C2y `n == 0`)
//!   - `c2_forward_pcm`                      : C2 bottom-up topological forwarding wrappers over Wave `< k` callees

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::thread;

use super::classify::{FnAnalysis, Tier};
use super::dedup::{CanonicalFn, DedupLibrary, LibraryDecls};
use super::json::{to_pretty_string, JsonValue};
use super::parser::{
    find_matching, join_tokens, parse_c_int_literal, tokenize, GlobalDecl, StructDecl, TokKind,
    Token,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SynthMode {
    PerFn,
    PerUnit,
}

/// High-level semantic shape of a synthesized function's return postcondition (used by `harvest`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReturnContractKind {
    Void,
    Scalar,
    Bool,
    CStr,
    OptCStr,
    NullPtr,
    SameAsParam(usize),
    ReadFieldPtr { nullable: bool },
    GlobalAddr { global_name: String, nullable: bool },
}

/// High-level wide contract summary attached to provable `GeneratedSpec`s so `proof-driver harvest`
/// can inject exact Verus-style `requires`/`modifies`/`ensures` and `ContractBridge` proofs directly.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ContractSummary {
    PureLeaf {
        ret: ReturnContractKind,
    },
    GlobalGetter {
        globals: Vec<String>,
        ret: ReturnContractKind,
    },
    GlobalSetter {
        global: String,
        write_only: bool,
    },
    StructGetter {
        ptr_param_idx: usize,
        ptr_param_name: String,
        struct_tag: String,
        is_union: bool,
        fields: Vec<(String, String)>,
        nullable: bool,
        ret: ReturnContractKind,
    },
    MultiStructGetter {
        p1_name: String,
        s1_tag: String,
        s1_fields: Vec<(String, String)>,
        p2_name: String,
        s2_tag: String,
        s2_fields: Vec<(String, String)>,
    },
    StructSetter {
        ptr_param_idx: usize,
        ptr_param_name: String,
        struct_tag: String,
        is_union: bool,
        fields: Vec<(String, String, bool)>,
    },
    ScalarPtrGetter {
        ptr_param_name: String,
        elem_cty: String,
        ret: ReturnContractKind,
    },
    ScalarPtrSetter {
        ptr_param_name: String,
        elem_cty: String,
        write_only: bool,
    },
    FreeWrapper {
        ptr_param_idx: usize,
        ptr_param_name: String,
    },
    MallocWrapper {
        size_param_idx: usize,
        size_param_name: String,
    },
    MemcpyWrapper {
        dst_param_idx: usize,
        dst_param_name: String,
        src_param_idx: usize,
        src_param_name: String,
        len_param_idx: usize,
        len_param_name: String,
        ret: ReturnContractKind,
    },
    MemsetWrapper {
        dst_param_idx: usize,
        dst_param_name: String,
        val_param_idx: Option<usize>,
        len_param_idx: usize,
        len_param_name: String,
        ret: ReturnContractKind,
    },
    ForwardWrapper {
        callee_cid: usize,
        callee_name: String,
        null_guarded: bool,
        inner: Box<ContractSummary>,
    },
}

#[derive(Debug, Clone)]
pub struct GeneratedSpec {
    pub canonical_id: usize,
    pub fn_name: String,
    pub canonical_name: String,
    pub tier: Tier,
    pub wave: usize,
    pub scc_id: usize,
    pub pattern: String,
    pub is_provable: bool,
    pub tactic_name: String,
    pub spec_name: String,
    pub body_thm: String,
    pub fnvalid_thm: String,
    pub spec_code: String,
    pub body_code: String,
    pub fnvalid_code: String,
    pub notes: Vec<String>,
    /// Earlier-wave internal callee canonical IDs referenced by `c2_forward_pcm`.
    pub callee_cids: Vec<usize>,
    /// Structured wide contract metadata for `proof-driver harvest`.
    pub contract: Option<ContractSummary>,
}

#[derive(Debug, Clone)]
pub struct SynthLibraryReport {
    pub library: String,
    pub total_unique_fns: usize,
    pub c0_to_c3_fns: usize,
    pub synthesized_total: usize,
    pub synthesized_by_tier: [usize; 6],
    pub patterns: BTreeMap<String, usize>,
    pub generated_files: Vec<String>,
    pub manifest_path: PathBuf,
}

// ---------------------------------------------------------------------------
// Identifier & C-Type -> Lean CTy Helpers
// ---------------------------------------------------------------------------

pub fn sanitize_ident(name: &str) -> String {
    let mut s = String::with_capacity(name.len() + 2);
    for ch in name.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            s.push(ch);
        } else {
            s.push('_');
        }
    }
    if s.is_empty() || s.as_bytes()[0].is_ascii_digit() {
        format!("u_{}", s)
    } else {
        s
    }
}

pub fn resolve_typedef(type_str: &str, decls: &LibraryDecls, tu_idx: usize) -> String {
    let mut cur = type_str.split_whitespace().collect::<Vec<_>>().join(" ");
    let mut expanded: BTreeSet<String> = BTreeSet::new();
    for _ in 0..8 {
        if cur.len() > 2048 {
            break;
        }
        let toks = tokenize(&cur);
        if toks.len() > 256 {
            break;
        }
        let mut changed = false;
        let mut out: Vec<String> = Vec::with_capacity(toks.len());
        let mut newly_expanded: Vec<String> = Vec::new();
        let mut prev_tag = false;
        for t in &toks {
            let txt = t.text(&cur);
            if t.kind == TokKind::Ident {
                if matches!(txt, "struct" | "union" | "enum") {
                    out.push(txt.to_string());
                    prev_tag = true;
                    continue;
                }
                if !prev_tag && !expanded.contains(txt) {
                    if let Some(target) = decls.lookup_typedef_for_tu(tu_idx, txt) {
                        if target != txt && target.len() <= 1024 {
                            out.push(target.to_string());
                            newly_expanded.push(txt.to_string());
                            changed = true;
                            prev_tag = false;
                            continue;
                        }
                    }
                }
            }
            out.push(txt.to_string());
            prev_tag = false;
        }
        for name in newly_expanded {
            expanded.insert(name);
        }
        cur = out.join(" ");
        if !changed {
            break;
        }
    }
    cur
}

fn wrap_const(cty: String, is_const: bool) -> String {
    if !is_const {
        return cty;
    }
    if cty.contains(' ') {
        format!(".const_ ({})", cty)
    } else {
        format!(".const_ {}", cty)
    }
}

/// Map a C type string to `(lean_CTy_expr, optional_ScalarKind_expr)`.
pub fn c_type_to_lean_cty(
    type_str: &str,
    decls: &LibraryDecls,
    tu_idx: usize,
) -> (String, Option<String>) {
    c_type_to_lean_cty_inner(type_str, decls, tu_idx, 0)
}

fn c_type_to_lean_cty_inner(
    type_str: &str,
    decls: &LibraryDecls,
    tu_idx: usize,
    depth: usize,
) -> (String, Option<String>) {
    if depth >= 16 || type_str.len() > 2048 {
        return (".void".to_string(), None);
    }
    let toks = tokenize(type_str);
    let filtered: Vec<&str> = toks
        .iter()
        .map(|t| t.text(type_str))
        .filter(|&w| {
            !matches!(
                w,
                "static"
                    | "extern"
                    | "inline"
                    | "register"
                    | "restrict"
                    | "volatile"
                    | "__restrict"
                    | "C2L_HIDDEN"
                    | "C2L_EXTERN_HIDDEN"
                    | "ZEXPORT"
                    | "ZLIB_INTERNAL"
                    | "FAR"
            )
        })
        .collect();
    if filtered.is_empty() {
        return (".void".to_string(), None);
    }

    // Trailing pointer: `... *` or `... * const`
    let (outer_const, star_pos) = if filtered.len() >= 2
        && filtered[filtered.len() - 1] == "const"
        && filtered[filtered.len() - 2] == "*"
    {
        (true, Some(filtered.len() - 2))
    } else if filtered[filtered.len() - 1] == "*" {
        (false, Some(filtered.len() - 1))
    } else {
        (false, None)
    };

    if let Some(sp) = star_pos {
        let base = filtered[..sp].join(" ");
        let (inner, _) = c_type_to_lean_cty_inner(&base, decls, tu_idx, depth + 1);
        let ptr_cty = if inner.contains(' ') {
            format!(".ptr ({})", inner)
        } else {
            format!(".ptr {}", inner)
        };
        return (wrap_const(ptr_cty, outer_const), Some(".ptr".to_string()));
    }

    // Peel `const`
    let is_const = filtered.contains(&"const");
    let raw_nc: String = filtered
        .iter()
        .copied()
        .filter(|&w| w != "const")
        .collect::<Vec<_>>()
        .join(" ");

    let resolved = resolve_typedef(&raw_nc, decls, tu_idx);
    if resolved.contains('*') {
        // Only recurse when typedef resolution actually exposed a trailing pointer
        // (`... *` or `... * const`). Non-trailing `*` (e.g. function-pointer
        // typedefs `void *(*)(void *, size_t)` or array pointers `int (*)[8]`)
        // cannot be peeled as a trailing `*` and would otherwise recurse infinitely.
        let rtoks = tokenize(&resolved);
        let rwords: Vec<&str> = rtoks
            .iter()
            .map(|t| t.text(&resolved))
            .filter(|&w| !matches!(w, "restrict" | "volatile" | "__restrict"))
            .collect();
        let has_trailing_star = (rwords.len() >= 2
            && rwords[rwords.len() - 1] == "const"
            && rwords[rwords.len() - 2] == "*")
            || rwords.last().copied() == Some("*");
        if has_trailing_star && resolved != raw_nc && resolved != type_str {
            let (cty, sk) = c_type_to_lean_cty_inner(&resolved, decls, tu_idx, depth + 1);
            let cty = if is_const && !cty.starts_with(".const_") {
                wrap_const(cty, true)
            } else {
                cty
            };
            return (cty, sk);
        }
        return (wrap_const(".void".to_string(), is_const), None);
    }

    let norm = resolved.split_whitespace().collect::<Vec<_>>().join(" ");
    if matches!(norm.as_str(), "_Bool" | "bool") {
        // ISO C99 LP64 `_Bool` is 1 byte (`CTy.bool`, not 4-byte `int`).
        return (wrap_const(".bool".to_string(), is_const), None);
    }
    let base_opt: Option<&str> = match norm.as_str() {
        "void" => Some(".void"),
        "char" | "signed char" | "int8_t" => Some(".int .i8"),
        "unsigned char" | "uint8_t" => Some(".int .u8"),
        "short" | "short int" | "signed short" | "signed short int" | "int16_t" => Some(".int .i16"),
        "unsigned short" | "unsigned short int" | "uint16_t" => Some(".int .u16"),
        "int" | "signed" | "signed int" | "int32_t" => Some(".int .i32"),
        "unsigned" | "unsigned int" | "uint32_t" => Some(".int .u32"),
        "long"
        | "long int"
        | "signed long"
        | "signed long int"
        | "long long"
        | "long long int"
        | "int64_t"
        | "ssize_t"
        | "ptrdiff_t"
        | "time_t"
        | "intptr_t" => Some(".int .i64"),
        "unsigned long"
        | "unsigned long int"
        | "unsigned long long"
        | "unsigned long long int"
        | "uint64_t"
        | "size_t"
        | "uintptr_t" => Some(".int .u64"),
        _ => None,
    };
    if let Some(base) = base_opt {
        let sk = if base == ".void" {
            None
        } else {
            Some(base.to_string())
        };
        return (wrap_const(base.to_string(), is_const), sk);
    }

    if let Some(tag) = norm.strip_prefix("struct ") {
        let tag = tag.trim();
        if !tag.contains(' ') {
            return (wrap_const(format!(".structTy \"{}\"", tag), is_const), None);
        }
    }
    if let Some(tag) = norm.strip_prefix("union ") {
        let tag = tag.trim();
        if !tag.contains(' ') {
            return (wrap_const(format!(".unionTy \"{}\"", tag), is_const), None);
        }
    }
    if let Some(tag) = norm.strip_prefix("enum ") {
        let tag = tag.trim();
        if !tag.contains(' ') {
            let is_u = decls.enum_types.get(tag).copied().unwrap_or(true);
            let sk = if is_u { ".int .u32" } else { ".int .i32" };
            return (
                wrap_const(
                    format!(".enumTy \"{}\" {}", tag, if is_u { "true" } else { "false" }),
                    is_const,
                ),
                Some(sk.to_string()),
            );
        }
    }
    if let Some(&is_u) = decls.enum_types.get(norm.as_str()) {
        let sk = if is_u { ".int .u32" } else { ".int .i32" };
        return (
            wrap_const(
                format!(".enumTy \"{}\" {}", norm, if is_u { "true" } else { "false" }),
                is_const,
            ),
            Some(sk.to_string()),
        );
    }
    if let Some(si) = decls.lookup_struct_for_tu(tu_idx, &norm) {
        let ctor = if si.is_union { ".unionTy" } else { ".structTy" };
        return (
            wrap_const(format!("{} \"{}\"", ctor, si.tag), is_const),
            None,
        );
    }

    (wrap_const(".void".to_string(), is_const), None)
}

fn global_lean_cty_and_sk(
    g: &GlobalDecl,
    decls: &LibraryDecls,
    tu_idx: usize,
) -> (String, Option<String>) {
    if g.is_array {
        let (el_cty, _) = c_type_to_lean_cty(&g.raw_type, decls, tu_idx);
        let len_expr = match g.array_len {
            Some(n) => format!("(some {})", n),
            None => "none".to_string(),
        };
        (format!(".array ({}) {}", el_cty, len_expr), None)
    } else {
        c_type_to_lean_cty(&g.raw_type, decls, tu_idx)
    }
}

// ---------------------------------------------------------------------------
// AST-Based Synthesis Helpers
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum StringRetKind {
    None,
    AlwaysLiteral,
    LiteralOrNull,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum PtrRetMatch {
    None,
    AlwaysMatch,
    MatchOrNull,
}

fn is_ptr_return_type(ret_type: &str, decls: &LibraryDecls, tu_idx: usize) -> bool {
    let (_cty, sk) = c_type_to_lean_cty(ret_type, decls, tu_idx);
    sk.as_deref() == Some(".ptr")
}

fn strip_outer_parens(mut slice: &[Token]) -> &[Token] {
    while slice.len() >= 2
        && slice.first().unwrap().kind == TokKind::LParen
        && find_matching(slice, 0, TokKind::LParen, TokKind::RParen) == Some(slice.len() - 1)
    {
        slice = &slice[1..slice.len() - 1];
    }
    slice
}

/// Strip outer parentheses and leading C pointer casts like `(const void *)expr`.
fn strip_parens_and_ptr_casts<'a>(mut slice: &'a [Token]) -> &'a [Token] {
    loop {
        let s = strip_outer_parens(slice);
        slice = s;
        if slice.len() >= 4 && slice[0].kind == TokKind::LParen {
            if let Some(rp) = find_matching(slice, 0, TokKind::LParen, TokKind::RParen) {
                if rp + 1 < slice.len()
                    && slice[1..rp].iter().any(|t| t.kind == TokKind::Star)
                {
                    slice = &slice[rp + 1..];
                    continue;
                }
            }
        }
        return slice;
    }
}

/// Split a top-level ternary expression `cond ? then_expr : else_expr` into `(then_expr, else_expr)`.
fn split_top_level_ternary<'a>(toks: &'a [Token]) -> Option<(&'a [Token], &'a [Token])> {
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut q_pos = None;
    for (i, t) in toks.iter().enumerate() {
        match t.kind {
            TokKind::LParen => paren += 1,
            TokKind::RParen => paren = paren.saturating_sub(1),
            TokKind::LBracket => bracket += 1,
            TokKind::RBracket => bracket = bracket.saturating_sub(1),
            TokKind::Question if paren == 0 && bracket == 0 => {
                q_pos = Some(i);
                break;
            }
            _ => {}
        }
    }
    let qp = q_pos?;
    let mut nested_q = 0usize;
    paren = 0;
    bracket = 0;
    for i in (qp + 1)..toks.len() {
        match toks[i].kind {
            TokKind::LParen => paren += 1,
            TokKind::RParen => paren = paren.saturating_sub(1),
            TokKind::LBracket => bracket += 1,
            TokKind::RBracket => bracket = bracket.saturating_sub(1),
            TokKind::Question if paren == 0 && bracket == 0 => nested_q += 1,
            TokKind::Colon if paren == 0 && bracket == 0 => {
                if nested_q == 0 {
                    return Some((&toks[qp + 1..i], &toks[i + 1..]));
                }
                nested_q -= 1;
            }
            _ => {}
        }
    }
    None
}

fn collect_return_exprs<'a>(body_src: &str, body_toks: &'a [Token]) -> Option<Vec<&'a [Token]>> {
    let mut out = Vec::new();
    let mut i = 0usize;
    while i < body_toks.len() {
        if body_toks[i].kind == TokKind::Ident && body_toks[i].text(body_src) == "return" {
            let mut j = i + 1;
            let mut paren = 0usize;
            while j < body_toks.len() {
                match body_toks[j].kind {
                    TokKind::LParen => paren += 1,
                    TokKind::RParen => paren = paren.saturating_sub(1),
                    TokKind::Semi if paren == 0 => break,
                    _ => {}
                }
                j += 1;
            }
            if j <= i + 1 {
                return None;
            }
            out.push(&body_toks[i + 1..j]);
            i = j + 1;
        } else {
            i += 1;
        }
    }
    if out.is_empty() {
        None
    } else {
        Some(out)
    }
}

fn classify_ptr_expr_rec<F>(
    src: &str,
    expr: &[Token],
    pred: &F,
    matched: &mut usize,
    nulls: &mut usize,
) -> bool
where
    F: Fn(&[Token]) -> bool,
{
    let s = strip_parens_and_ptr_casts(expr);
    if s.is_empty() {
        return false;
    }
    if let Some((t_br, e_br)) = split_top_level_ternary(s) {
        return classify_ptr_expr_rec(src, t_br, pred, matched, nulls)
            && classify_ptr_expr_rec(src, e_br, pred, matched, nulls);
    }
    if pred(s) {
        *matched += 1;
        true
    } else if is_null_expr_tokens(src, expr) || is_null_expr_tokens(src, s) {
        *nulls += 1;
        true
    } else {
        false
    }
}

fn classify_ptr_returns<F>(body_src: &str, body_toks: &[Token], pred: F) -> PtrRetMatch
where
    F: Fn(&[Token]) -> bool,
{
    let Some(exprs) = collect_return_exprs(body_src, body_toks) else {
        return PtrRetMatch::None;
    };
    let mut matched = 0usize;
    let mut nulls = 0usize;
    for e in exprs {
        if !classify_ptr_expr_rec(body_src, e, &pred, &mut matched, &mut nulls) {
            return PtrRetMatch::None;
        }
    }
    if matched == 0 {
        PtrRetMatch::None
    } else if nulls == 0 {
        PtrRetMatch::AlwaysMatch
    } else {
        PtrRetMatch::MatchOrNull
    }
}

fn all_returns_null(body_src: &str, body_toks: &[Token]) -> bool {
    let Some(exprs) = collect_return_exprs(body_src, body_toks) else {
        return false;
    };
    let mut matched = 0usize;
    let mut nulls = 0usize;
    for e in exprs {
        if !classify_ptr_expr_rec(body_src, e, &|_| false, &mut matched, &mut nulls) {
            return false;
        }
    }
    nulls > 0
}

fn is_global_addr_tokens(src: &str, expr: &[Token], g: &GlobalDecl) -> bool {
    // `&g`
    if expr.len() == 2
        && expr[0].kind == TokKind::Amp
        && expr[1].kind == TokKind::Ident
        && expr[1].text(src) == g.name
    {
        return true;
    }
    // Array decay `g` or `&g[0]`
    if g.is_array {
        if expr.len() == 1 && expr[0].kind == TokKind::Ident && expr[0].text(src) == g.name {
            return true;
        }
        if expr.len() == 5
            && expr[0].kind == TokKind::Amp
            && expr[1].kind == TokKind::Ident
            && expr[1].text(src) == g.name
            && expr[2].kind == TokKind::LBracket
            && expr[3].kind == TokKind::Number
            && expr[3].text(src) == "0"
            && expr[4].kind == TokKind::RBracket
        {
            return true;
        }
    }
    false
}

fn is_ident_tokens(src: &str, expr: &[Token], name: &str) -> bool {
    expr.len() == 1 && expr[0].kind == TokKind::Ident && expr[0].text(src) == name
}

fn is_arrow_field_tokens(src: &str, expr: &[Token], ptr_param: &str, fld: &str) -> bool {
    expr.len() == 3
        && expr[0].kind == TokKind::Ident
        && expr[0].text(src) == ptr_param
        && expr[1].kind == TokKind::Arrow
        && expr[2].kind == TokKind::Ident
        && expr[2].text(src) == fld
}

fn is_star_param_tokens(src: &str, expr: &[Token], ptr_param: &str) -> bool {
    expr.len() == 2
        && expr[0].kind == TokKind::Star
        && expr[1].kind == TokKind::Ident
        && expr[1].text(src) == ptr_param
}

fn has_control_branch(src: &str, toks: &[Token]) -> bool {
    toks.iter().any(|t| {
        t.kind == TokKind::Question
            || (t.kind == TokKind::Ident
                && matches!(t.text(src), "if" | "switch" | "while" | "for" | "do" | "goto"))
    })
}

/// True iff global `gname` is unconditionally overwritten via plain `=` and never read.
fn is_global_write_only(src: &str, toks: &[Token], gname: &str) -> bool {
    if has_control_branch(src, toks) {
        return false;
    }
    let n = toks.len();
    let mut wrote = false;
    for i in 0..n {
        if toks[i].kind != TokKind::Ident || toks[i].text(src) != gname {
            continue;
        }
        if i > 0 && matches!(toks[i - 1].kind, TokKind::Arrow | TokKind::Dot) {
            continue;
        }
        let at_stmt_start = i == 0
            || matches!(
                toks[i - 1].kind,
                TokKind::Semi | TokKind::LBrace | TokKind::RBrace
            );
        if at_stmt_start && i + 1 < n && toks[i + 1].kind == TokKind::Eq {
            wrote = true;
        } else {
            return false;
        }
    }
    wrote
}

/// True iff `ptr_param->fld` is unconditionally overwritten via plain `=` and never read.
fn is_field_write_only(src: &str, toks: &[Token], ptr_param: &str, fld: &str) -> bool {
    if has_control_branch(src, toks) {
        return false;
    }
    let n = toks.len();
    let mut wrote = false;
    for i in 0..n {
        if toks[i].kind == TokKind::Ident
            && toks[i].text(src) == ptr_param
            && i + 2 < n
            && toks[i + 1].kind == TokKind::Arrow
            && toks[i + 2].kind == TokKind::Ident
            && toks[i + 2].text(src) == fld
        {
            if i > 0 && matches!(toks[i - 1].kind, TokKind::Arrow | TokKind::Dot) {
                continue;
            }
            let at_stmt_start = i == 0
                || matches!(
                    toks[i - 1].kind,
                    TokKind::Semi | TokKind::LBrace | TokKind::RBrace
                );
            if at_stmt_start && i + 3 < n && toks[i + 3].kind == TokKind::Eq {
                wrote = true;
            } else {
                return false;
            }
        }
    }
    wrote
}

/// True iff `*ptr_param` is unconditionally overwritten via plain `=` and never read.
fn is_star_param_write_only(src: &str, toks: &[Token], ptr_param: &str) -> bool {
    if has_control_branch(src, toks) {
        return false;
    }
    let n = toks.len();
    let mut wrote = false;
    for i in 0..n {
        if toks[i].kind == TokKind::Ident && toks[i].text(src) == ptr_param {
            if i > 0 && matches!(toks[i - 1].kind, TokKind::Arrow | TokKind::Dot) {
                continue;
            }
            // Must be `*ptr_param = ...` at statement boundary
            if i > 0
                && toks[i - 1].kind == TokKind::Star
                && (i == 1
                    || matches!(
                        toks[i - 2].kind,
                        TokKind::Semi | TokKind::LBrace | TokKind::RBrace
                    ))
                && i + 1 < n
                && toks[i + 1].kind == TokKind::Eq
            {
                wrote = true;
            } else {
                return false;
            }
        }
    }
    wrote
}

fn is_char_ptr_type(ret_type: &str) -> bool {
    let toks = tokenize(ret_type);
    let words: Vec<&str> = toks.iter().map(|t| t.text(ret_type)).collect();
    matches!(
        words.as_slice(),
        ["const", "char", "*"] | ["char", "*"] | ["char", "const", "*"]
    )
}

fn is_null_expr_tokens(src: &str, toks: &[Token]) -> bool {
    // Strip outer parens
    let mut slice = toks;
    while slice.len() >= 2
        && slice.first().unwrap().kind == TokKind::LParen
        && find_matching(slice, 0, TokKind::LParen, TokKind::RParen) == Some(slice.len() - 1)
    {
        slice = &slice[1..slice.len() - 1];
    }
    if slice.len() == 1 {
        let s = slice[0].text(src);
        return s == "NULL" || s == "0";
    }
    // Cast to pointer of 0: `(void *)0`, `(const char *)0`
    if slice.len() >= 4 && slice[0].kind == TokKind::LParen {
        if let Some(rp) = find_matching(slice, 0, TokKind::LParen, TokKind::RParen) {
            if rp + 1 < slice.len() {
                let has_star = slice[1..rp].iter().any(|t| t.kind == TokKind::Star);
                if has_star && is_null_expr_tokens(src, &slice[rp + 1..]) {
                    return true;
                }
            }
        }
    }
    false
}

fn is_string_literal_expr(src: &str, toks: &[Token], decls: &LibraryDecls) -> bool {
    let mut slice = toks;
    while slice.len() >= 2
        && slice.first().unwrap().kind == TokKind::LParen
        && find_matching(slice, 0, TokKind::LParen, TokKind::RParen) == Some(slice.len() - 1)
    {
        slice = &slice[1..slice.len() - 1];
    }
    if slice.is_empty() {
        return false;
    }
    // Direct string literal (or adjacent concatenated C string literals)
    if slice.iter().all(|t| t.kind == TokKind::StringLit) {
        return true;
    }
    // `c_define_const` / `c_expr_macro` expanding to a string literal (e.g., `ZLIB_VERSION`)
    if slice.len() == 1 && slice[0].kind == TokKind::Ident {
        if let Some(dc) = decls.define_consts.get(slice[0].text(src)) {
            if dc.str_val.is_some() {
                return true;
            }
        }
    }
    false
}

fn classify_string_return(
    ret_type: &str,
    body_src: &str,
    body_toks: &[Token],
    decls: &LibraryDecls,
) -> StringRetKind {
    if !is_char_ptr_type(ret_type) {
        return StringRetKind::None;
    }
    let mut ret_count = 0usize;
    let mut str_count = 0usize;
    let mut null_count = 0usize;

    let mut i = 0usize;
    while i < body_toks.len() {
        if body_toks[i].kind == TokKind::Ident && body_toks[i].text(body_src) == "return" {
            // Find matching `;`
            let mut j = i + 1;
            let mut paren = 0usize;
            while j < body_toks.len() {
                match body_toks[j].kind {
                    TokKind::LParen => paren += 1,
                    TokKind::RParen => paren = paren.saturating_sub(1),
                    TokKind::Semi if paren == 0 => break,
                    _ => {}
                }
                j += 1;
            }
            if j > i + 1 {
                let expr = &body_toks[i + 1..j];
                ret_count += 1;
                if is_string_literal_expr(body_src, expr, decls) {
                    str_count += 1;
                } else if is_null_expr_tokens(body_src, expr) {
                    null_count += 1;
                } else {
                    return StringRetKind::None;
                }
            } else {
                return StringRetKind::None;
            }
            i = j + 1;
        } else {
            i += 1;
        }
    }

    if ret_count == 0 || str_count == 0 {
        StringRetKind::None
    } else if null_count == 0 {
        StringRetKind::AlwaysLiteral
    } else {
        StringRetKind::LiteralOrNull
    }
}

fn referenced_enum_consts(
    body_src: &str,
    body_toks: &[Token],
    decls: &LibraryDecls,
) -> Vec<(String, i64)> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    let n = body_toks.len();
    for i in 0..n {
        if body_toks[i].kind != TokKind::Ident {
            continue;
        }
        // Skip `case <ident>:` labels (resolved at C99.DSL elaboration time)
        if i > 0
            && body_toks[i - 1].kind == TokKind::Ident
            && body_toks[i - 1].text(body_src) == "case"
            && i + 1 < n
            && body_toks[i + 1].kind == TokKind::Colon
        {
            continue;
        }
        let tok = body_toks[i].text(body_src);
        if let Some(&val) = decls.enum_consts.get(tok) {
            if seen.insert(tok.to_string()) {
                out.push((tok.to_string(), val));
            }
        }
    }
    out
}

fn extract_local_statics(body_src: &str, body_toks: &[Token]) -> Vec<GlobalDecl> {
    let mut out = Vec::new();
    let n = body_toks.len();
    let mut i = 0usize;
    while i < n {
        if body_toks[i].kind == TokKind::Ident && body_toks[i].text(body_src) == "static" {
            // Find `=` or `;` at top level
            let mut j = i + 1;
            let mut eq_pos = None;
            while j < n {
                match body_toks[j].kind {
                    TokKind::Eq => {
                        eq_pos = Some(j);
                        break;
                    }
                    TokKind::Semi | TokKind::LBrace | TokKind::RBrace => break,
                    _ => j += 1,
                }
            }
            if let Some(eq) = eq_pos {
                let decl = &body_toks[i + 1..eq];
                let is_const = decl
                    .iter()
                    .any(|t| t.kind == TokKind::Ident && t.text(body_src) == "const");
                if let Some(lb) = decl.iter().position(|t| t.kind == TokKind::LBracket) {
                    if lb > 0 && decl[lb - 1].kind == TokKind::Ident {
                        let name = decl[lb - 1].text(body_src).to_string();
                        let raw_type = join_tokens(body_src, &decl[..lb - 1]);
                        let rb = find_matching(decl, lb, TokKind::LBracket, TokKind::RBracket);
                        let array_len = rb.and_then(|r| {
                            if r == lb + 2 && decl[lb + 1].kind == TokKind::Number {
                                parse_c_int_literal(decl[lb + 1].text(body_src))
                                    .and_then(|v| usize::try_from(v).ok())
                            } else {
                                None
                            }
                        });
                        out.push(GlobalDecl {
                            name,
                            raw_type,
                            is_array: true,
                            array_len,
                            is_const,
                            is_static: true,
                        });
                    }
                } else if decl.len() >= 2 && decl.last().unwrap().kind == TokKind::Ident {
                    out.push(GlobalDecl {
                        name: decl.last().unwrap().text(body_src).to_string(),
                        raw_type: join_tokens(body_src, &decl[..decl.len() - 1]),
                        is_array: false,
                        array_len: None,
                        is_const,
                        is_static: true,
                    });
                }
                i = eq + 1;
                continue;
            }
        }
        i += 1;
    }
    out
}

fn is_addr_only_use(body_src: &str, body_toks: &[Token], gname: &str) -> bool {
    let mut saw_addr = false;
    let mut saw_non_addr = false;
    for (idx, t) in body_toks.iter().enumerate() {
        if t.kind == TokKind::Ident && t.text(body_src) == gname {
            if idx > 0 && matches!(body_toks[idx - 1].kind, TokKind::Arrow | TokKind::Dot) {
                continue;
            }
            if idx > 0 && body_toks[idx - 1].kind == TokKind::Amp {
                saw_addr = true;
            } else {
                saw_non_addr = true;
            }
        }
    }
    saw_addr && !saw_non_addr
}

fn find_accessed_arrow_fields(
    body_src: &str,
    body_toks: &[Token],
    param_name: &str,
) -> (Vec<String>, bool) {
    let mut fields = Vec::new();
    let mut seen = BTreeSet::new();
    let mut has_nested_deref_or_idx = false;
    let n = body_toks.len();
    for i in 0..n {
        if body_toks[i].kind == TokKind::Ident
            && body_toks[i].text(body_src) == param_name
            && i + 2 < n
            && body_toks[i + 1].kind == TokKind::Arrow
            && body_toks[i + 2].kind == TokKind::Ident
        {
            if i > 0 && matches!(body_toks[i - 1].kind, TokKind::Arrow | TokKind::Dot) {
                continue;
            }
            let fld = body_toks[i + 2].text(body_src).to_string();
            if seen.insert(fld.clone()) {
                fields.push(fld);
            }
            if i + 3 < n && matches!(body_toks[i + 3].kind, TokKind::LBracket | TokKind::Arrow) {
                has_nested_deref_or_idx = true;
            }
        }
    }
    (fields, has_nested_deref_or_idx)
}

fn find_direct_field_param_assigns(
    body_src: &str,
    body_toks: &[Token],
    ptr_param: &str,
    param_idx_map: &HashMap<&str, usize>,
) -> HashMap<String, usize> {
    let mut map = HashMap::new();
    let n = body_toks.len();
    for i in 0..n {
        if i + 5 < n
            && body_toks[i].kind == TokKind::Ident
            && body_toks[i].text(body_src) == ptr_param
            && body_toks[i + 1].kind == TokKind::Arrow
            && body_toks[i + 2].kind == TokKind::Ident
            && body_toks[i + 3].kind == TokKind::Eq
            && body_toks[i + 4].kind == TokKind::Ident
            && body_toks[i + 5].kind == TokKind::Semi
        {
            let fld = body_toks[i + 2].text(body_src);
            let rhs = body_toks[i + 4].text(body_src);
            if let Some(&arg_i) = param_idx_map.get(rhs) {
                map.insert(fld.to_string(), arg_i);
            }
        }
    }
    map
}

fn resolve_struct_ptr<'a>(
    type_str: &str,
    decls: &'a LibraryDecls,
    tu_idx: usize,
) -> Option<&'a StructDecl> {
    if type_str.bytes().filter(|&b| b == b'*').count() != 1 {
        return None;
    }
    let toks = tokenize(type_str);
    let base: String = toks
        .iter()
        .filter(|t| t.kind != TokKind::Star && t.text(type_str) != "const")
        .map(|t| t.text(type_str))
        .collect::<Vec<_>>()
        .join(" ");
    let resolved = resolve_typedef(&base, decls, tu_idx);
    let trimmed = resolved.trim();
    let tag = trimmed
        .strip_prefix("struct ")
        .or_else(|| trimmed.strip_prefix("union "))
        .map(str::trim)
        .unwrap_or(trimmed);
    if tag.contains(' ') || tag.contains('*') {
        return None;
    }
    decls.lookup_struct_for_tu(tu_idx, tag)
}

fn struct_lean_cty(si: &StructDecl) -> String {
    if si.is_union {
        format!(".unionTy \"{}\"", si.tag)
    } else {
        format!(".structTy \"{}\"", si.tag)
    }
}

fn render_enum_hyps(fn_name: &str, enum_refs: &[(String, i64)]) -> Vec<String> {
    let mut hyps = Vec::with_capacity(enum_refs.len() * 2);
    for (ename, val) in enum_refs {
        let eid = sanitize_ident(ename);
        hyps.push(format!(
            "    (_hlook_{} : (prog.fnStatics \"{}\" ++ prog.globalEnv).lookup \"{}\" = none)",
            eid, fn_name, ename
        ));
        let val_s = if *val < 0 {
            format!("({})", val)
        } else {
            val.to_string()
        };
        hyps.push(format!(
            "    (_henum_{} : enumConst? prog.tags \"{}\" = some {})",
            eid, ename, val_s
        ));
    }
    hyps
}

fn hb_prefix(a: &FnAnalysis, body_src: &str, mult: usize) -> String {
    let needs = a.features.loc >= 6
        || a.features.switch_arms >= 8
        || body_src.contains(">>")
        || body_src.contains("<<")
        || matches!(a.tier, Tier::C2 | Tier::C3)
        || mult > 1;
    if needs {
        let budget = if a.features.switch_arms >= 20 || mult > 1 {
            2_000_000
        } else {
            1_000_000
        };
        format!("set_option maxHeartbeats {} in\n", budget)
    } else {
        String::new()
    }
}

/// Warning-free `all_goals` closer for zero-param `pemp ∗ pemp ⊢ ⌜PCMRetCanon ...⌝` and M8 `CStrVal` goals.
fn pcm_leaf_closer() -> &'static str {
    concat!(
        "  all_goals first\n",
        "    | (refine (psep_emp_left _).mp.trans (ppure_intro ?_); first | exact RetCanon.of_void rfl | (refine RetCanon.of_canon rfl rfl ?_; first | exact rfl | exact trivial | (dsimp only [ofIntCast]; exact rfl)))\n",
        "    | (refine (psep_mono_right (psep_emp_left _).mp).trans ((psep_emp_right _).mp.trans ?_); first | exact pexists_intro _ (Entails.refl _) | exact (pexists_intro _ (Entails.refl _)).trans por_inr)\n",
        "    | (refine (psep_emp_right _).mp.trans ?_; first | exact pexists_intro _ (Entails.refl _) | exact (pexists_intro _ (Entails.refl _)).trans por_inr)\n",
        "    | exact (pexists_intro _ (Entails.refl _)).trans por_inr\n",
        "    | exact (ppure_intro rfl).trans por_inl\n",
        "    | exact (psep_emp_left _).mp.trans ((ppure_intro rfl).trans por_inl)"
    )
}

fn pcm_accessor_closer() -> &'static str {
    concat!(
        "  all_goals first\n",
        "    | (refine (psep_emp_left _).mp.trans (ppure_intro ?_); first | exact RetCanon.of_void rfl | exact rfl | exact Or.inl rfl | exact Or.inr rfl | (refine RetCanon.of_canon rfl rfl ?_; first | exact rfl | exact trivial | (dsimp only [ofIntCast]; exact rfl)))\n",
        "    | (refine psep_pure_intro_left ?_ (Entails.refl _); first | exact rfl | exact Or.inl rfl | exact Or.inr rfl | exact ⟨rfl, RetCanon.of_canon rfl rfl (by first | assumption | trivial)⟩ | exact ⟨Or.inl rfl, RetCanon.of_canon rfl rfl (by first | assumption | trivial)⟩ | exact ⟨Or.inr rfl, RetCanon.of_canon rfl rfl (by first | assumption | trivial)⟩)"
    )
}

fn make_template(cf: &CanonicalFn, a: &FnAnalysis) -> GeneratedSpec {
    let fn_rec = &cf.rep;
    let sym = format!("{}_fn_{}", fn_rec.tu_name, fn_rec.name);
    let ident = sanitize_ident(&fn_rec.name);
    let spec_name = format!("{}Spec", ident);
    let body_thm = format!("{}_body", ident);
    let extra = if a.tier == Tier::C1 {
        let globs = if a.features.uses_globals.is_empty() {
            "none".to_string()
        } else {
            a.features.uses_globals.join(", ")
        };
        format!("globals: {}", globs)
    } else {
        let mut calls = a.internal_calls.clone();
        calls.extend(a.external_calls.iter().cloned());
        let cs = if calls.is_empty() {
            "none".to_string()
        } else {
            calls.join(", ")
        };
        format!("callees: {}", cs)
    };
    let spec_code = format!(
        "/- PCM TEMPLATE (`{}` [{}]: {}; {})
def {} : PCMFnSpec where
  paramTys := {}.params.map (·.ty)
  retTy := {}.retTy
  pre := fun _ _ => pemp -- TODO: supply byte-granular PCM spatial precondition
  post := fun _ _ rv => ⌜PCMRetCanon {}.retTy rv⌝

theorem {} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}} {{n : Nat}} :
    PCMBodyValid prog cfg ext n \"{}\" {} {} := by
  pcm_enter
  pcm_steps
-/",
        a.tier.full_name(),
        a.tier.short_name(),
        a.reasons.join("; "),
        extra,
        spec_name,
        sym,
        sym,
        sym,
        body_thm,
        fn_rec.name,
        sym,
        spec_name
    );
    GeneratedSpec {
        canonical_id: cf.id,
        fn_name: fn_rec.name.clone(),
        canonical_name: cf.canonical_name.clone(),
        tier: a.tier,
        wave: a.wave,
        scc_id: a.scc_id,
        pattern: "template".to_string(),
        is_provable: false,
        tactic_name: "template".to_string(),
        spec_name,
        body_thm,
        fnvalid_thm: String::new(),
        spec_code,
        body_code: String::new(),
        fnvalid_code: String::new(),
        notes: vec!["requires manual representation predicate or callee contract".to_string()],
        callee_cids: Vec::new(),
        contract: None,
    }
}

fn scalar_ret_contract_kind(ret_type: &str, decls: &LibraryDecls, tu_idx: usize) -> ReturnContractKind {
    let (cty, _) = c_type_to_lean_cty(ret_type, decls, tu_idx);
    if cty == ".void" {
        ReturnContractKind::Void
    } else if cty == ".bool" {
        ReturnContractKind::Bool
    } else {
        ReturnContractKind::Scalar
    }
}

// ---------------------------------------------------------------------------
// Core `SepLogic.PCM` Specification & Proof Synthesizer
// ---------------------------------------------------------------------------

#[allow(dead_code)]
pub fn synthesize_pcm_spec(
    cf: &CanonicalFn,
    a: &FnAnalysis,
    lib: &DedupLibrary,
) -> GeneratedSpec {
    synthesize_pcm_spec_with_callees(cf, a, lib, &HashMap::new())
}

pub fn synthesize_pcm_spec_with_callees(
    cf: &CanonicalFn,
    a: &FnAnalysis,
    lib: &DedupLibrary,
    prev_specs: &HashMap<usize, GeneratedSpec>,
) -> GeneratedSpec {
    let fn_rec = &cf.rep;
    let decls = &lib.decls;
    let sym = format!("{}_fn_{}", fn_rec.tu_name, fn_rec.name);
    let ident = sanitize_ident(&fn_rec.name);
    let spec_name = format!("{}AutoSpec", ident);
    let body_thm = format!("{}_auto_body", ident);
    let fnvalid_thm = format!("{}_auto_fnValid", ident);

    let body_toks = tokenize(&fn_rec.body_src);
    let enum_refs = referenced_enum_consts(&fn_rec.body_src, &body_toks, decls);
    let ehyps = render_enum_hyps(&fn_rec.name, &enum_refs);
    let is_ptr_ret = is_ptr_return_type(&fn_rec.ret_type, decls, cf.rep_tu_idx);

    // ------------------------------------------------------------------
    // C0: Pure leaves, switches, and M8 `CStrVal` string-literal returns
    // ------------------------------------------------------------------
    if a.tier == Tier::C0 {
        let local_statics = extract_local_statics(&fn_rec.body_src, &body_toks);
        let str_kind = classify_string_return(&fn_rec.ret_type, &fn_rec.body_src, &body_toks, decls);

        if !local_statics.is_empty() {
            let mut ghyps = Vec::new();
            let mut ok = true;
            for g in &local_statics {
                let gid = sanitize_ident(&g.name);
                if is_addr_only_use(&fn_rec.body_src, &body_toks, &g.name) {
                    ghyps.push(format!("    {{b_{} : BlockId}} {{ty_{} : CTy}}", gid, gid));
                    ghyps.push(format!(
                        "    (_hlook_{} : (prog.fnStatics \"{}\" ++ prog.globalEnv).lookup \"{}\" = some (b_{}, ty_{}))",
                        gid, fn_rec.name, g.name, gid, gid
                    ));
                } else if g.is_array {
                    let (gcty, _) = global_lean_cty_and_sk(g, decls, cf.rep_tu_idx);
                    ghyps.push(format!("    {{b_{} : BlockId}}", gid));
                    ghyps.push(format!(
                        "    (_hlook_{} : (prog.fnStatics \"{}\" ++ prog.globalEnv).lookup \"{}\" = some (b_{}, {}))",
                        gid, fn_rec.name, g.name, gid, gcty
                    ));
                } else {
                    ok = false;
                    break;
                }
            }
            if ok {
                let mut all_hyps = ehyps;
                all_hyps.extend(ghyps);
                let hyp_block = if all_hyps.is_empty() {
                    String::new()
                } else {
                    format!("\n{}", all_hyps.join("\n"))
                };

                let (spec_code, spec_app, closer) = match str_kind {
                    StringRetKind::AlwaysLiteral => (
                        format!(
                            "/-- Small-footprint PCM specification for `{}` (`CLASS_0_TRIVIAL` + static local, M8 CStrVal). -/
def {} : PCMFnSpec where
  paramTys := {}.params.map (·.ty)
  retTy := {}.retTy
  pre := fun _ _ => pemp
  post := fun _ _ rv => pexists fun bs => CStrVal rv Frac.full bs",
                            fn_rec.name, spec_name, sym, sym
                        ),
                        spec_name.clone(),
                        pcm_leaf_closer(),
                    ),
                    StringRetKind::LiteralOrNull => (
                        format!(
                            "/-- Small-footprint PCM specification for `{}` (`CLASS_0_TRIVIAL` + static local, M8 nullable CStrVal). -/
def {} : PCMFnSpec where
  paramTys := {}.params.map (·.ty)
  retTy := {}.retTy
  pre := fun _ _ => pemp
  post := fun _ _ rv => por ⌜rv = .null⌝ (pexists fun bs => CStrVal rv Frac.full bs)",
                            fn_rec.name, spec_name, sym, sym
                        ),
                        spec_name.clone(),
                        pcm_leaf_closer(),
                    ),
                    StringRetKind::None if is_ptr_ret => {
                        if local_statics.len() == 1 {
                            let g0 = &local_statics[0];
                            let gid = sanitize_ident(&g0.name);
                            match classify_ptr_returns(&fn_rec.body_src, &body_toks, |e| {
                                is_global_addr_tokens(&fn_rec.body_src, e, g0)
                            }) {
                                PtrRetMatch::AlwaysMatch => (
                                    format!(
                                        "/-- Small-footprint PCM specification for `{}` (`CLASS_0_TRIVIAL` + static local, M8 static-addr return). -/
def {} (b_{} : BlockId) : PCMFnSpec where
  paramTys := {}.params.map (·.ty)
  retTy := {}.retTy
  ghost := BlockMeta
  pre := fun bm _ => BlockInfo b_{} bm
  post := fun bm _ rv => ⌜rv = .ptr b_{} 0⌝ ∗ BlockInfo b_{} bm",
                                        fn_rec.name, spec_name, gid, sym, sym, gid, gid, gid
                                    ),
                                    format!("({} b_{})", spec_name, gid),
                                    pcm_accessor_closer(),
                                ),
                                PtrRetMatch::MatchOrNull => (
                                    format!(
                                        "/-- Small-footprint PCM specification for `{}` (`CLASS_0_TRIVIAL` + static local, M8 nullable static-addr return). -/
def {} (b_{} : BlockId) : PCMFnSpec where
  paramTys := {}.params.map (·.ty)
  retTy := {}.retTy
  ghost := BlockMeta
  pre := fun bm _ => BlockInfo b_{} bm
  post := fun bm _ rv => ⌜rv = .null ∨ rv = .ptr b_{} 0⌝ ∗ BlockInfo b_{} bm",
                                        fn_rec.name, spec_name, gid, sym, sym, gid, gid, gid
                                    ),
                                    format!("({} b_{})", spec_name, gid),
                                    pcm_accessor_closer(),
                                ),
                                PtrRetMatch::None => return make_template(cf, a),
                            }
                        } else {
                            return make_template(cf, a);
                        }
                    }
                    StringRetKind::None => (
                        format!(
                            "/-- Small-footprint PCM specification for `{}` (`CLASS_0_TRIVIAL` + static local). -/
def {} : PCMFnSpec where
  paramTys := {}.params.map (·.ty)
  retTy := {}.retTy
  pre := fun _ _ => pemp
  post := fun _ _ rv => ⌜PCMRetCanon {}.retTy rv⌝",
                            fn_rec.name, spec_name, sym, sym, sym
                        ),
                        spec_name.clone(),
                        pcm_leaf_closer(),
                    ),
                };

                let body_code = format!(
                    "{}theorem {} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}
    {{n : Nat}}{} :
    PCMBodyValid prog cfg ext n \"{}\" {} {} := by
  pcm_auto_leaf
{}",
                    hb_prefix(a, &fn_rec.body_src, 2),
                    body_thm,
                    hyp_block,
                    fn_rec.name,
                    sym,
                    spec_app,
                    closer
                );
                let pat = if a.features.has_switch {
                    "c0_switch_static_pcm"
                } else {
                    "c0_static_pcm"
                };
                return GeneratedSpec {
                    canonical_id: cf.id,
                    fn_name: fn_rec.name.clone(),
                    canonical_name: cf.canonical_name.clone(),
                    tier: a.tier,
                    wave: a.wave,
                    scc_id: a.scc_id,
                    pattern: pat.to_string(),
                    is_provable: true,
                    tactic_name: "pcm_auto_leaf".to_string(),
                    spec_name,
                    body_thm,
                    fnvalid_thm,
                    spec_code,
                    body_code,
                    fnvalid_code: String::new(),
                    notes: vec!["PCM leaf/switch with static local".to_string()],
                    callee_cids: Vec::new(),
                    contract: None,
                };
            }
            return make_template(cf, a);
        }

        let (post_expr, desc_suffix) = match str_kind {
            StringRetKind::AlwaysLiteral => (
                "pexists fun bs => CStrVal rv Frac.full bs".to_string(),
                ", M8 CStrVal",
            ),
            StringRetKind::LiteralOrNull => (
                "por ⌜rv = .null⌝ (pexists fun bs => CStrVal rv Frac.full bs)".to_string(),
                ", M8 nullable CStrVal",
            ),
            StringRetKind::None if is_ptr_ret => {
                if all_returns_null(&fn_rec.body_src, &body_toks) {
                    ("⌜rv = .null⌝".to_string(), ", M8 null return")
                } else {
                    // Do not emit a weak M8 `PCMRetCanon`-only postcondition for pointer-returning leaves.
                    return make_template(cf, a);
                }
            }
            StringRetKind::None => (format!("⌜PCMRetCanon {}.retTy rv⌝", sym), ""),
        };

        let spec_code = format!(
            "/-- Small-footprint PCM specification for `{}` (`CLASS_0_TRIVIAL`{}). -/
def {} : PCMFnSpec where
  paramTys := {}.params.map (·.ty)
  retTy := {}.retTy
  pre := fun _ _ => pemp
  post := fun _ _ rv => {}",
            fn_rec.name, desc_suffix, spec_name, sym, sym, post_expr
        );
        let hyp_block = if ehyps.is_empty() {
            String::new()
        } else {
            format!("\n{}", ehyps.join("\n"))
        };
        let body_code = format!(
            "{}theorem {} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}
    {{n : Nat}}{} :
    PCMBodyValid prog cfg ext n \"{}\" {} {} := by
  pcm_auto_leaf
{}",
            hb_prefix(a, &fn_rec.body_src, 1),
            body_thm,
            hyp_block,
            fn_rec.name,
            sym,
            spec_name,
            pcm_leaf_closer()
        );
        let fnvalid_code = if ehyps.is_empty() {
            format!(
                "theorem {} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}
    {{n : Nat}}
    (hfn : prog.fns \"{}\" = some {}) :
    PCMFnValid prog cfg ext n \"{}\" {} :=
  PCMBodyValid.to_fnValid hfn ⟨rfl, rfl, rfl⟩ (fun i => {} (n := i)) n",
                fnvalid_thm, fn_rec.name, sym, fn_rec.name, spec_name, body_thm
            )
        } else {
            String::new()
        };
        let pat = match (str_kind, a.features.has_switch) {
            (StringRetKind::AlwaysLiteral, true) => "c0_str_switch_pcm",
            (StringRetKind::AlwaysLiteral, false) => "c0_str_leaf_pcm",
            (StringRetKind::LiteralOrNull, _) => "c0_str_opt_leaf_pcm",
            (StringRetKind::None, true) => "c0_switch_pcm",
            (StringRetKind::None, false) => "c0_leaf_pcm",
        };
        let ret_kind = match str_kind {
            StringRetKind::AlwaysLiteral => ReturnContractKind::CStr,
            StringRetKind::LiteralOrNull => ReturnContractKind::OptCStr,
            StringRetKind::None if is_ptr_ret => ReturnContractKind::NullPtr,
            StringRetKind::None => scalar_ret_contract_kind(&fn_rec.ret_type, decls, cf.rep_tu_idx),
        };
        return GeneratedSpec {
            canonical_id: cf.id,
            fn_name: fn_rec.name.clone(),
            canonical_name: cf.canonical_name.clone(),
            tier: a.tier,
            wave: a.wave,
            scc_id: a.scc_id,
            pattern: pat.to_string(),
            is_provable: true,
            tactic_name: "pcm_auto_leaf".to_string(),
            spec_name,
            body_thm,
            fnvalid_thm,
            spec_code,
            body_code,
            fnvalid_code,
            notes: vec![format!("PCM empty-heap leaf{}", desc_suffix)],
            callee_cids: Vec::new(),
            contract: Some(ContractSummary::PureLeaf { ret: ret_kind }),
        };
    }

    // ------------------------------------------------------------------
    // C1: Globals (read & write), arbitrary-offset partial structs, scalar ptrs
    // ------------------------------------------------------------------
    if a.tier == Tier::C1 {
        // 1a/1b: Global getters and `PointsToRW` mutable global setters
        if !a.features.uses_globals.is_empty()
            && !a.features.has_ptr_deref
            && !a.features.has_ptr_write
            && a.internal_calls.is_empty()
            && a.external_calls.is_empty()
        {
            let mut g_infos: Vec<&GlobalDecl> = Vec::new();
            for gname in &a.features.uses_globals {
                if let Some(gd) = decls.lookup_global_for_tu(cf.rep_tu_idx, gname) {
                    g_infos.push(gd);
                }
            }
            if g_infos.len() == a.features.uses_globals.len() && !g_infos.is_empty() {
                let written: Vec<&GlobalDecl> = g_infos
                    .iter()
                    .copied()
                    .filter(|g| a.features.writes_globals.contains(&g.name))
                    .collect();

                // Mutable global setter (`void set_g(T v) { g = v; }`)
                if written.len() == 1
                    && g_infos.len() == 1
                    && fn_rec.ret_type.trim() == "void"
                    && fn_rec.params.len() == 1
                {
                    let g0 = written[0];
                    let (gcty, gsk) = global_lean_cty_and_sk(g0, decls, cf.rep_tu_idx);
                    let p0 = &fn_rec.params[0].name;
                    let is_direct_assign = !p0.is_empty()
                        && body_toks.windows(4).any(|w| {
                            w[0].kind == TokKind::Ident
                                && w[0].text(&fn_rec.body_src) == g0.name
                                && w[1].kind == TokKind::Eq
                                && w[2].kind == TokKind::Ident
                                && w[2].text(&fn_rec.body_src) == p0
                                && w[3].kind == TokKind::Semi
                        });
                    if gsk.is_some() && is_direct_assign {
                        let gid = sanitize_ident(&g0.name);
                        let write_only = is_global_write_only(&fn_rec.body_src, &body_toks, &g0.name);
                        let spec_code = if write_only {
                            format!(
                                "/-- Mutable global-setter PCM specification for `{}` (`CLASS_1_ACCESSOR`, uninit-safe `PointsToAny`). -/
def {} (tags : TypeEnv) (b_{} : BlockId) : PCMFnSpec where
  paramTys := {}.params.map (·.ty)
  retTy := {}.retTy
  pre := fun _ _ => PointsToAny tags b_{} 0 ({})
  post := fun _ args rv => ⌜rv = .void⌝ ∗ PointsToRW tags b_{} 0 ({}) (args.head?.getD .undef)",
                                fn_rec.name, spec_name, gid, sym, sym, gid, gcty, gid, gcty
                            )
                        } else {
                            format!(
                                "/-- Mutable global-setter PCM specification for `{}` (`CLASS_1_ACCESSOR`). -/
def {} (tags : TypeEnv) (b_{} : BlockId) : PCMFnSpec where
  paramTys := {}.params.map (·.ty)
  retTy := {}.retTy
  ghost := Val
  pre := fun g _ => PointsToRW tags b_{} 0 ({}) g
  post := fun _ args rv => ⌜rv = .void⌝ ∗ PointsToRW tags b_{} 0 ({}) (args.head?.getD .undef)",
                                fn_rec.name, spec_name, gid, sym, sym, gid, gcty, gid, gcty
                            )
                        };
                        let mut all_hyps = ehyps;
                        all_hyps.push(format!("    {{b_{} : BlockId}}", gid));
                        all_hyps.push(format!(
                            "    (_hlook_{} : (prog.fnStatics \"{}\" ++ prog.globalEnv).lookup \"{}\" = some (b_{}, {}))",
                            gid, fn_rec.name, g0.name, gid, gcty
                        ));
                        let body_code = format!(
                            "{}theorem {} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}
    {{n : Nat}}
{} :
    PCMBodyValid prog cfg ext n \"{}\" {} ({} prog.tags b_{}) := by
  pcm_auto_accessor",
                            hb_prefix(a, &fn_rec.body_src, 1),
                            body_thm,
                            all_hyps.join("\n"),
                            fn_rec.name,
                            sym,
                            spec_name,
                            gid
                        );
                        let note = if write_only {
                            format!("writes mutable global `{}` via `PointsToAny` -> `PointsToRW`", g0.name)
                        } else {
                            format!("writes mutable global `{}` via `PointsToRW`", g0.name)
                        };
                        return GeneratedSpec {
                            canonical_id: cf.id,
                            fn_name: fn_rec.name.clone(),
                            canonical_name: cf.canonical_name.clone(),
                            tier: a.tier,
                            wave: a.wave,
                            scc_id: a.scc_id,
                            pattern: "c1_global_set_pcm".to_string(),
                            is_provable: true,
                            tactic_name: "pcm_auto_accessor".to_string(),
                            spec_name,
                            body_thm,
                            fnvalid_thm,
                            spec_code,
                            body_code,
                            fnvalid_code: String::new(),
                            notes: vec![note],
                            callee_cids: Vec::new(),
                            contract: Some(ContractSummary::GlobalSetter {
                                global: g0.name.clone(),
                                write_only,
                            }),
                        };
                    }
                }

                // Read-only global getter (addr-only, array, or scalar `PointsTo`)
                if written.is_empty() {
                    let mut ghyps = Vec::new();
                    let mut scalar_globs: Vec<(&GlobalDecl, String)> = Vec::new();
                    let mut ok = true;
                    for g in &g_infos {
                        let gid = sanitize_ident(&g.name);
                        let (gcty, gsk) = global_lean_cty_and_sk(g, decls, cf.rep_tu_idx);
                        if is_addr_only_use(&fn_rec.body_src, &body_toks, &g.name) {
                            ghyps.push(format!("    {{b_{} : BlockId}} {{ty_{} : CTy}}", gid, gid));
                            ghyps.push(format!(
                                "    (_hlook_{} : (prog.fnStatics \"{}\" ++ prog.globalEnv).lookup \"{}\" = some (b_{}, ty_{}))",
                                gid, fn_rec.name, g.name, gid, gid
                            ));
                        } else if g.is_array {
                            ghyps.push(format!("    {{b_{} : BlockId}}", gid));
                            ghyps.push(format!(
                                "    (_hlook_{} : (prog.fnStatics \"{}\" ++ prog.globalEnv).lookup \"{}\" = some (b_{}, {}))",
                                gid, fn_rec.name, g.name, gid, gcty
                            ));
                        } else if gsk.is_some() {
                            ghyps.push(format!("    {{b_{} : BlockId}}", gid));
                            ghyps.push(format!(
                                "    (_hlook_{} : (prog.fnStatics \"{}\" ++ prog.globalEnv).lookup \"{}\" = some (b_{}, {}))",
                                gid, fn_rec.name, g.name, gid, gcty
                            ));
                            scalar_globs.push((g, gcty));
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    if ok {
                        let mut all_hyps = ehyps.clone();
                        all_hyps.extend(ghyps);
                        let spec_pair: Option<(String, String)> = if scalar_globs.is_empty() {
                            if is_ptr_ret {
                                // M8: Require a non-vacuous pointer postcondition (`rv = .ptr b 0` / nullable + `BlockInfo`).
                                if g_infos.len() == 1 {
                                    let g0 = g_infos[0];
                                    let gid = sanitize_ident(&g0.name);
                                    match classify_ptr_returns(&fn_rec.body_src, &body_toks, |e| {
                                        is_global_addr_tokens(&fn_rec.body_src, e, g0)
                                    }) {
                                        PtrRetMatch::AlwaysMatch => Some((
                                            format!(
                                                "/-- Global-address PCM specification for `{}` (`CLASS_1_ACCESSOR`, M8 non-null ptr). -/
def {} (b_{} : BlockId) : PCMFnSpec where
  paramTys := {}.params.map (·.ty)
  retTy := {}.retTy
  ghost := BlockMeta
  pre := fun bm _ => BlockInfo b_{} bm
  post := fun bm _ rv => ⌜rv = .ptr b_{} 0⌝ ∗ BlockInfo b_{} bm",
                                                fn_rec.name, spec_name, gid, sym, sym, gid, gid, gid
                                            ),
                                            format!("({} b_{})", spec_name, gid),
                                        )),
                                        PtrRetMatch::MatchOrNull => Some((
                                            format!(
                                                "/-- Global-address PCM specification for `{}` (`CLASS_1_ACCESSOR`, M8 nullable ptr). -/
def {} (b_{} : BlockId) : PCMFnSpec where
  paramTys := {}.params.map (·.ty)
  retTy := {}.retTy
  ghost := BlockMeta
  pre := fun bm _ => BlockInfo b_{} bm
  post := fun bm _ rv => ⌜rv = .null ∨ rv = .ptr b_{} 0⌝ ∗ BlockInfo b_{} bm",
                                                fn_rec.name, spec_name, gid, sym, sym, gid, gid, gid
                                            ),
                                            format!("({} b_{})", spec_name, gid),
                                        )),
                                        PtrRetMatch::None => None,
                                    }
                                } else {
                                    None
                                }
                            } else {
                                let sc = format!(
                                    "/-- Global-address PCM specification for `{}` (`CLASS_1_ACCESSOR`). -/
def {} : PCMFnSpec where
  paramTys := {}.params.map (·.ty)
  retTy := {}.retTy
  pre := fun _ _ => pemp
  post := fun _ _ rv => ⌜PCMRetCanon {}.retTy rv⌝",
                                    fn_rec.name, spec_name, sym, sym, sym
                                );
                                Some((sc, spec_name.clone()))
                            }
                        } else {
                            let ptr_post_pure = if is_ptr_ret {
                                if scalar_globs.len() == 1 {
                                    let g0 = scalar_globs[0].0;
                                    match classify_ptr_returns(&fn_rec.body_src, &body_toks, |e| {
                                        is_ident_tokens(&fn_rec.body_src, e, &g0.name)
                                    }) {
                                        PtrRetMatch::AlwaysMatch => {
                                            Some(format!("⌜rv = v0 ∧ PCMRetCanon {}.retTy rv⌝", sym))
                                        }
                                        PtrRetMatch::MatchOrNull => Some(format!(
                                            "⌜(rv = .null ∨ rv = v0) ∧ PCMRetCanon {}.retTy rv⌝",
                                            sym
                                        )),
                                        PtrRetMatch::None => None,
                                    }
                                } else {
                                    None
                                }
                            } else {
                                Some(format!("⌜PCMRetCanon {}.retTy rv⌝", sym))
                            };
                            ptr_post_pure.map(|post_pure| {
                                let b_params = scalar_globs
                                    .iter()
                                    .map(|(g, _)| format!("(b_{} : BlockId)", sanitize_ident(&g.name)))
                                    .collect::<Vec<_>>()
                                    .join(" ");
                                let b_args = scalar_globs
                                    .iter()
                                    .map(|(g, _)| format!("b_{}", sanitize_ident(&g.name)))
                                    .collect::<Vec<_>>()
                                    .join(" ");
                                let mut gnames = Vec::new();
                                let mut gtys = Vec::new();
                                let mut pts = Vec::new();
                                for (i, (g, gcty)) in scalar_globs.iter().enumerate() {
                                    gnames.push(format!("q{}", i));
                                    gnames.push(format!("v{}", i));
                                    gtys.push("Frac");
                                    gtys.push("Val");
                                    pts.push(format!(
                                        "PointsTo tags b_{} 0 q{} ({}) v{}",
                                        sanitize_ident(&g.name),
                                        i,
                                        gcty,
                                        i
                                    ));
                                }
                                let pts_s = pts.join(" ∗ ");
                                let sc = format!(
                                    "/-- Read-only global PCM specification for `{}` (`CLASS_1_ACCESSOR`). -/
def {} (tags : TypeEnv) {} : PCMFnSpec where
  paramTys := {}.params.map (·.ty)
  retTy := {}.retTy
  ghost := {}
  pre := fun g _ => let ({}) := g; {}
  post := fun g _ rv => let ({}) := g; {} ∗ {}",
                                    fn_rec.name,
                                    spec_name,
                                    b_params,
                                    sym,
                                    sym,
                                    gtys.join(" × "),
                                    gnames.join(", "),
                                    pts_s,
                                    gnames.join(", "),
                                    post_pure,
                                    pts_s
                                );
                                (sc, format!("({} prog.tags {})", spec_name, b_args))
                            })
                        };
                        if let Some((spec_code, spec_app)) = spec_pair {
                            let body_code = format!(
                                "{}theorem {} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}
    {{n : Nat}}
{} :
    PCMBodyValid prog cfg ext n \"{}\" {} {} := by
  pcm_auto_accessor
{}",
                                hb_prefix(a, &fn_rec.body_src, 1),
                                body_thm,
                                all_hyps.join("\n"),
                                fn_rec.name,
                                sym,
                                spec_app,
                                pcm_accessor_closer()
                            );
                            return GeneratedSpec {
                                canonical_id: cf.id,
                                fn_name: fn_rec.name.clone(),
                                canonical_name: cf.canonical_name.clone(),
                                tier: a.tier,
                                wave: a.wave,
                                scc_id: a.scc_id,
                                pattern: "c1_global_get_pcm".to_string(),
                                is_provable: true,
                                tactic_name: "pcm_auto_accessor".to_string(),
                                spec_name,
                                body_thm,
                                fnvalid_thm,
                                spec_code,
                                body_code,
                                fnvalid_code: String::new(),
                                notes: vec![format!(
                                    "reads/addresses global(s) via PCM: {}",
                                    g_infos.iter().map(|g| g.name.as_str()).collect::<Vec<_>>().join(", ")
                                )],
                                callee_cids: Vec::new(),
                                contract: Some(ContractSummary::GlobalGetter {
                                    globals: g_infos.iter().map(|g| g.name.clone()).collect(),
                                    ret: if is_ptr_ret && scalar_globs.is_empty() && g_infos.len() == 1 {
                                        ReturnContractKind::GlobalAddr {
                                            global_name: g_infos[0].name.clone(),
                                            nullable: matches!(
                                                classify_ptr_returns(&fn_rec.body_src, &body_toks, |e| {
                                                    is_global_addr_tokens(&fn_rec.body_src, e, g_infos[0])
                                                }),
                                                PtrRetMatch::MatchOrNull
                                            ),
                                        }
                                    } else if is_ptr_ret {
                                        ReturnContractKind::ReadFieldPtr { nullable: false }
                                    } else {
                                        scalar_ret_contract_kind(&fn_rec.ret_type, decls, cf.rep_tu_idx)
                                    },
                                }),
                            };
                        }
                    }
                }
            }
        }

        // 1c: Arbitrary-offset partial-struct/union accessor or scalar pointer deref
        if a.internal_calls.is_empty()
            && a.external_calls.is_empty()
            && a.features.uses_globals.is_empty()
            && a.features.has_ptr_deref
        {
            if let Some(res) = try_synth_pcm_struct_accessor(cf, a, lib, &body_toks, &ehyps) {
                return res;
            }
            if let Some(res) = try_synth_pcm_scalar_ptr_accessor(cf, a, lib, &body_toks, &ehyps) {
                return res;
            }
        }

        // 1d: Thin forwarding wrapper to a C0 callee (classified as Tier::C1 by classify.rs)
        if !a.internal_calls.is_empty() && a.external_calls.is_empty() {
            if let Some(res) = try_synth_pcm_c2_forward(cf, a, lib, &body_toks, &ehyps, prev_specs)
            {
                return res;
            }
        }
    }

    // ------------------------------------------------------------------
    // C2: Thin wrappers (`free`, `malloc`, `memcpy`, `memset`, bottom-up forwarders)
    // ------------------------------------------------------------------
    if a.tier == Tier::C2 {
        if let Some(res) = try_synth_pcm_c2_free_wrapper(cf, a, lib, &body_toks, &ehyps) {
            return res;
        }
        if let Some(res) = try_synth_pcm_c2_malloc_wrapper(cf, a, lib, &body_toks, &ehyps) {
            return res;
        }
        if let Some(res) = try_synth_pcm_c2_memcpy_memset_wrapper(cf, a, lib, &body_toks, &ehyps) {
            return res;
        }
        if let Some(res) = try_synth_pcm_c2_forward(cf, a, lib, &body_toks, &ehyps, prev_specs) {
            return res;
        }
    }

    make_template(cf, a)
}

fn try_synth_pcm_struct_accessor(
    cf: &CanonicalFn,
    a: &FnAnalysis,
    lib: &DedupLibrary,
    body_toks: &[Token],
    ehyps: &[String],
) -> Option<GeneratedSpec> {
    let fn_rec = &cf.rep;
    let decls = &lib.decls;
    if a.features.has_ptr_arith {
        return None;
    }

    let ptr_indices: Vec<usize> = fn_rec
        .params
        .iter()
        .enumerate()
        .filter(|(_, p)| p.is_ptr)
        .map(|(i, _)| i)
        .collect();
    if ptr_indices.is_empty() || ptr_indices.len() > 2 {
        return None;
    }

    let sym = format!("{}_fn_{}", fn_rec.tu_name, fn_rec.name);
    let ident = sanitize_ident(&fn_rec.name);
    let spec_name = format!("{}AutoSpec", ident);
    let body_thm = format!("{}_auto_body", ident);
    let fnvalid_thm = format!("{}_auto_fnValid", ident);
    let is_ptr_ret = is_ptr_return_type(&fn_rec.ret_type, decls, cf.rep_tu_idx);

    // Case A: 2-struct read-only comparator (scalar return only; no multi-field union overlap)
    if ptr_indices.len() == 2
        && fn_rec.params.len() == 2
        && !a.features.has_ptr_write
        && !a.features.has_null_guard
        && !is_ptr_ret
    {
        let p1 = &fn_rec.params[0];
        let p2 = &fn_rec.params[1];
        if p1.name.is_empty() || p2.name.is_empty() {
            return None;
        }
        let s1 = resolve_struct_ptr(&p1.type_str, decls, cf.rep_tu_idx)?;
        let s2 = resolve_struct_ptr(&p2.type_str, decls, cf.rep_tu_idx)?;
        if s1.fields.is_empty() || s2.fields.is_empty() {
            return None;
        }
        let (acc1, nest1) = find_accessed_arrow_fields(&fn_rec.body_src, body_toks, &p1.name);
        let (acc2, nest2) = find_accessed_arrow_fields(&fn_rec.body_src, body_toks, &p2.name);
        if acc1.is_empty()
            || acc2.is_empty()
            || acc1.len() > 4
            || acc2.len() > 4
            || nest1
            || nest2
            || (s1.is_union && acc1.len() > 1)
            || (s2.is_union && acc2.len() > 1)
        {
            return None;
        }
        let fm1: HashMap<&str, (String, Option<String>)> = s1
            .fields
            .iter()
            .map(|f| {
                (
                    f.name.as_str(),
                    c_type_to_lean_cty(&f.raw_type, decls, cf.rep_tu_idx),
                )
            })
            .collect();
        let fm2: HashMap<&str, (String, Option<String>)> = s2
            .fields
            .iter()
            .map(|f| {
                (
                    f.name.as_str(),
                    c_type_to_lean_cty(&f.raw_type, decls, cf.rep_tu_idx),
                )
            })
            .collect();
        if acc1.iter().any(|f| fm1.get(f.as_str()).and_then(|x| x.1.as_ref()).is_none()) {
            return None;
        }
        if acc2.iter().any(|f| fm2.get(f.as_str()).and_then(|x| x.1.as_ref()).is_none()) {
            return None;
        }

        let mut fl_decls: Vec<(String, &StructDecl, String, String)> = Vec::new();
        let mut fl_map: HashMap<(String, String), String> = HashMap::new();
        for (si, acc, fm) in [(s1, &acc1, &fm1), (s2, &acc2, &fm2)] {
            for fname in acc {
                let key = (si.tag.clone(), fname.clone());
                if !fl_map.contains_key(&key) {
                    let vname = format!("off_{}_{}", sanitize_ident(&si.tag), sanitize_ident(fname));
                    fl_map.insert(key, vname.clone());
                    let cty = fm.get(fname.as_str()).unwrap().0.clone();
                    fl_decls.push((vname, si, fname.clone(), cty));
                }
            }
        }
        let off_params = fl_decls
            .iter()
            .map(|(v, _, _, _)| format!("({} : Nat)", v))
            .collect::<Vec<_>>()
            .join(" ");
        let off_args = fl_decls
            .iter()
            .map(|(v, _, _, _)| v.as_str())
            .collect::<Vec<_>>()
            .join(" ");

        let mut ghost_names = vec!["b1".to_string(), "o1".to_string(), "q1".to_string()];
        let mut ghost_tys = vec!["BlockId", "Nat", "Frac"];
        for i in 0..acc1.len() {
            ghost_names.push(format!("v1_{}", i));
            ghost_tys.push("Val");
        }
        ghost_names.extend(["b2".to_string(), "o2".to_string(), "q2".to_string()]);
        ghost_tys.extend(["BlockId", "Nat", "Frac"]);
        for i in 0..acc2.len() {
            ghost_names.push(format!("v2_{}", i));
            ghost_tys.push("Val");
        }

        let mut lim_conj = Vec::new();
        let mut pts = Vec::new();
        for (i, fname) in acc1.iter().enumerate() {
            let ov = &fl_map[&(s1.tag.clone(), fname.clone())];
            lim_conj.push(format!("o1 + {} < ptrDiffLimit", ov));
            pts.push(format!(
                "PointsTo tags b1 (o1 + {}) q1 ({}) v1_{}",
                ov,
                fm1[fname.as_str()].0,
                i
            ));
        }
        for (i, fname) in acc2.iter().enumerate() {
            let ov = &fl_map[&(s2.tag.clone(), fname.clone())];
            lim_conj.push(format!("o2 + {} < ptrDiffLimit", ov));
            pts.push(format!(
                "PointsTo tags b2 (o2 + {}) q2 ({}) v2_{}",
                ov,
                fm2[fname.as_str()].0,
                i
            ));
        }
        let pts_str = pts.join(" ∗\n    ");
        let mut lim_pat = vec!["heq".to_string()];
        for i in 0..lim_conj.len() {
            lim_pat.push(format!("_hlim{}", i));
        }

        let spec_code = format!(
            "/-- Arbitrary-offset 2-struct PCM specification for `{}` (`CLASS_1_ACCESSOR`). -/
def {} (tags : TypeEnv) {} : PCMFnSpec where
  paramTys := {}.params.map (·.ty)
  retTy := {}.retTy
  ghost := {}
  pre := fun g args =>
    let ({}) := g
    ⌜args = [.ptr b1 (Int64.ofInt (o1 : Int)), .ptr b2 (Int64.ofInt (o2 : Int))] ∧ {}⌝ ∗
    {}
  post := fun g _ rv =>
    let ({}) := g
    ⌜PCMRetCanon {}.retTy rv⌝ ∗
    {}",
            fn_rec.name,
            spec_name,
            off_params,
            sym,
            sym,
            ghost_tys.join(" × "),
            ghost_names.join(", "),
            lim_conj.join(" ∧ "),
            pts_str,
            ghost_names.join(", "),
            sym,
            pts_str
        );
        let mut all_hyps: Vec<String> = ehyps.to_vec();
        for (v, _, _, _) in &fl_decls {
            all_hyps.push(format!("    {{{} : Nat}}", v));
        }
        for (v, si, fname, cty) in &fl_decls {
            all_hyps.push(format!(
                "    (_hfl_{} : fieldLayout? prog.tags ({}) \"{}\" = some ({}, {}))",
                v,
                struct_lean_cty(si),
                fname,
                v,
                cty
            ));
        }
        let body_code = format!(
            "{}theorem {} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}
    {{n : Nat}}
{} :
    PCMBodyValid prog cfg ext n \"{}\" {} ({} prog.tags {}) := by
  pcm_enter
  rcases _g with ⟨{}⟩
  have ⟨⟨{}⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq with ha1 htail
  injection htail with ha2 _
  subst ha1; subst ha2
  pcm_steps",
            hb_prefix(a, &fn_rec.body_src, 1),
            body_thm,
            all_hyps.join("\n"),
            fn_rec.name,
            sym,
            spec_name,
            off_args,
            ghost_names.join(", "),
            lim_pat.join(", ")
        );
        return Some(GeneratedSpec {
            canonical_id: cf.id,
            fn_name: fn_rec.name.clone(),
            canonical_name: cf.canonical_name.clone(),
            tier: a.tier,
            wave: a.wave,
            scc_id: a.scc_id,
            pattern: "c1_multi_struct_get_pcm".to_string(),
            is_provable: true,
            tactic_name: "pcm_auto_accessor".to_string(),
            spec_name,
            body_thm,
            fnvalid_thm,
            spec_code,
            body_code,
            fnvalid_code: String::new(),
            notes: vec![format!(
                "2-struct arbitrary-offset PCM comparator (`{}`, `{}`)",
                s1.tag, s2.tag
            )],
            callee_cids: Vec::new(),
            contract: Some(ContractSummary::MultiStructGetter {
                p1_name: p1.name.clone(),
                s1_tag: s1.tag.clone(),
                s1_fields: acc1
                    .iter()
                    .map(|f| (f.clone(), fm1[f.as_str()].0.clone()))
                    .collect(),
                p2_name: p2.name.clone(),
                s2_tag: s2.tag.clone(),
                s2_fields: acc2
                    .iter()
                    .map(|f| (f.clone(), fm2[f.as_str()].0.clone()))
                    .collect(),
            }),
        });
    }

    // Case B: Single-struct pointer parameter
    if ptr_indices.len() != 1 {
        return None;
    }
    let p_idx = ptr_indices[0];
    let pp = &fn_rec.params[p_idx];
    if pp.name.is_empty() {
        return None;
    }
    let si = resolve_struct_ptr(&pp.type_str, decls, cf.rep_tu_idx)?;
    if si.fields.is_empty() {
        return None;
    }
    let (accessed, has_nested) = find_accessed_arrow_fields(&fn_rec.body_src, body_toks, &pp.name);
    if accessed.is_empty() || accessed.len() > 4 || has_nested {
        return None;
    }
    // Never synthesize separating conjunctions (`PointsTo ∗ PointsTo` / `PointsToRW ∗ PointsToRW` /
    // `PointsToAny ∗ PointsToAny`) across multiple overlapping fields of a `union`!
    if si.is_union && accessed.len() > 1 {
        return None;
    }
    let field_map: HashMap<&str, (String, Option<String>)> = si
        .fields
        .iter()
        .map(|f| {
            (
                f.name.as_str(),
                c_type_to_lean_cty(&f.raw_type, decls, cf.rep_tu_idx),
            )
        })
        .collect();
    if accessed
        .iter()
        .any(|f| field_map.get(f.as_str()).and_then(|x| x.1.as_ref()).is_none())
    {
        return None;
    }

    let tag_cty = struct_lean_cty(si);
    let off_vars: Vec<String> = accessed
        .iter()
        .map(|f| format!("off_{}", sanitize_ident(f)))
        .collect();
    let off_params = off_vars
        .iter()
        .map(|v| format!("({} : Nat)", v))
        .collect::<Vec<_>>()
        .join(" ");
    let off_args = off_vars.join(" ");
    let mut fl_hyps: Vec<String> = ehyps.to_vec();
    for v in &off_vars {
        fl_hyps.push(format!("    {{{} : Nat}}", v));
    }
    for (v, fld) in off_vars.iter().zip(accessed.iter()) {
        fl_hyps.push(format!(
            "    (_hfl_{} : fieldLayout? prog.tags ({}) \"{}\" = some ({}, {}))",
            v, tag_cty, fld, v, field_map[fld.as_str()].0
        ));
    }

    // Case B1: Read-only getter
    if !a.features.has_ptr_write {
        // Null-guarded single-field getter via `OptStruct`
        if a.features.has_null_guard && fn_rec.params.len() == 1 && accessed.len() == 1 {
            let f0_name = &accessed[0];
            let f0_cty = &field_map[f0_name.as_str()].0;
            let ov0 = &off_vars[0];
            let post_pure = if is_ptr_ret {
                match classify_ptr_returns(&fn_rec.body_src, body_toks, |e| {
                    is_arrow_field_tokens(&fn_rec.body_src, e, &pp.name, f0_name)
                }) {
                    PtrRetMatch::AlwaysMatch | PtrRetMatch::MatchOrNull => format!(
                        "⌜(rv = .null ∨ rv = g.2.2) ∧ PCMRetCanon {}.retTy rv⌝",
                        sym
                    ),
                    PtrRetMatch::None => return None,
                }
            } else {
                format!("⌜PCMRetCanon {}.retTy rv⌝", sym)
            };
            let spec_code = format!(
                "/-- Null-guarded arbitrary-offset PCM struct getter for `{}` (`CLASS_1_ACCESSOR`). -/
def {} (tags : TypeEnv) ({} : Nat) : PCMFnSpec where
  paramTys := {}.params.map (·.ty)
  retTy := {}.retTy
  ghost := Val × Frac × Val
  pre := fun g args =>
    ⌜args = [g.1]⌝ ∗
    OptStruct g.1 (fun b o => ⌜o + {} < ptrDiffLimit⌝ ∗ PointsTo tags b (o + {}) g.2.1 ({}) g.2.2)
  post := fun g _ rv =>
    {} ∗
    OptStruct g.1 (fun b o => ⌜o + {} < ptrDiffLimit⌝ ∗ PointsTo tags b (o + {}) g.2.1 ({}) g.2.2)",
                fn_rec.name,
                spec_name,
                ov0,
                sym,
                sym,
                ov0,
                ov0,
                f0_cty,
                post_pure,
                ov0,
                ov0,
                f0_cty
            );
            let body_code = format!(
                "{}theorem {} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}
    {{n : Nat}}
{} :
    PCMBodyValid prog cfg ext n \"{}\" {} ({} prog.tags {}) := by
  pcm_enter
  rcases _g with ⟨pV, q, hv⟩
  dsimp only at _hSt hk
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq.symm with harg; subst harg
  pcm_steps
  obtain ⟨o, rfl, ho, _hSt⟩ := PCMSt.elim_optStruct_ptr (_hSt.conseq (by pcm_frame))
  have ⟨_hlim, _hSt⟩ := _hSt.elim_pure_left
  pcm_steps
  refine (psep_pure_intro_left _hlim (Entails.refl _)).trans (OptStruct.intro_ptr (body := fun b o => ⌜o + {} < ptrDiffLimit⌝ ∗ PointsTo prog.tags b (o + {}) q ({}) hv) ho)",
                hb_prefix(a, &fn_rec.body_src, 1),
                body_thm,
                fl_hyps.join("\n"),
                fn_rec.name,
                sym,
                spec_name,
                ov0,
                ov0,
                ov0,
                f0_cty
            );
            return Some(GeneratedSpec {
                canonical_id: cf.id,
                fn_name: fn_rec.name.clone(),
                canonical_name: cf.canonical_name.clone(),
                tier: a.tier,
                wave: a.wave,
                scc_id: a.scc_id,
                pattern: "c1_null_struct_get_pcm".to_string(),
                is_provable: true,
                tactic_name: "pcm_auto_accessor".to_string(),
                spec_name,
                body_thm,
                fnvalid_thm,
                spec_code,
                body_code,
                fnvalid_code: String::new(),
                notes: vec![format!(
                    "null-guarded arbitrary-offset PCM getter on `{}.{}`",
                    si.tag, f0_name
                )],
                callee_cids: Vec::new(),
                contract: Some(ContractSummary::StructGetter {
                    ptr_param_idx: p_idx,
                    ptr_param_name: pp.name.clone(),
                    struct_tag: si.tag.clone(),
                    is_union: si.is_union,
                    fields: vec![(f0_name.clone(), f0_cty.clone())],
                    nullable: true,
                    ret: if is_ptr_ret {
                        ReturnContractKind::ReadFieldPtr { nullable: true }
                    } else {
                        scalar_ret_contract_kind(&fn_rec.ret_type, decls, cf.rep_tu_idx)
                    },
                }),
            });
        }

        if !a.features.has_null_guard && p_idx == 0 {
            let post_pure = if is_ptr_ret {
                if accessed.len() != 1 {
                    return None;
                }
                match classify_ptr_returns(&fn_rec.body_src, body_toks, |e| {
                    is_arrow_field_tokens(&fn_rec.body_src, e, &pp.name, &accessed[0])
                }) {
                    PtrRetMatch::AlwaysMatch => {
                        format!("⌜rv = v0 ∧ PCMRetCanon {}.retTy rv⌝", sym)
                    }
                    PtrRetMatch::MatchOrNull => {
                        format!("⌜(rv = .null ∨ rv = v0) ∧ PCMRetCanon {}.retTy rv⌝", sym)
                    }
                    PtrRetMatch::None => return None,
                }
            } else {
                format!("⌜PCMRetCanon {}.retTy rv⌝", sym)
            };
            let mut ghost_names = vec!["b".to_string(), "o".to_string(), "q".to_string()];
            let mut ghost_tys = vec!["BlockId", "Nat", "Frac"];
            let mut lim_conj = Vec::new();
            let mut pts = Vec::new();
            let mut lim_names = Vec::new();
            for (i, (ov, fld)) in off_vars.iter().zip(accessed.iter()).enumerate() {
                ghost_names.push(format!("v{}", i));
                ghost_tys.push("Val");
                lim_conj.push(format!("o + {} < ptrDiffLimit", ov));
                lim_names.push(format!("_hlim{}", i));
                pts.push(format!(
                    "PointsTo tags b (o + {}) q ({}) v{}",
                    ov,
                    field_map[fld.as_str()].0,
                    i
                ));
            }
            let pts_str = pts.join(" ∗\n    ");
            let spec_code = format!(
                "/-- Arbitrary-offset partial-struct PCM getter for `{}` (`CLASS_1_ACCESSOR`). -/
def {} (tags : TypeEnv) {} : PCMFnSpec where
  paramTys := {}.params.map (·.ty)
  retTy := {}.retTy
  ghost := {}
  pre := fun g args =>
    let ({}) := g
    ⌜args.head? = some (.ptr b (Int64.ofInt (o : Int))) ∧ {}⌝ ∗
    {}
  post := fun g _ rv =>
    let ({}) := g
    {} ∗
    {}",
                fn_rec.name,
                spec_name,
                off_params,
                sym,
                sym,
                ghost_tys.join(" × "),
                ghost_names.join(", "),
                lim_conj.join(" ∧ "),
                pts_str,
                ghost_names.join(", "),
                post_pure,
                pts_str
            );
            let body_code = format!(
                "{}theorem {} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}
    {{n : Nat}}
{} :
    PCMBodyValid prog cfg ext n \"{}\" {} ({} prog.tags {}) := by
  pcm_enter
  rcases _g with ⟨{}⟩
  have ⟨⟨heq, {}⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  simp only [List.head?_cons, Option.some.injEq] at heq
  subst heq
  pcm_steps",
                hb_prefix(a, &fn_rec.body_src, 1),
                body_thm,
                fl_hyps.join("\n"),
                fn_rec.name,
                sym,
                spec_name,
                off_args,
                ghost_names.join(", "),
                lim_names.join(", ")
            );
            let pat = if accessed.len() == 1 {
                "c1_struct_get_pcm"
            } else {
                "c1_struct_multi_get_pcm"
            };
            return Some(GeneratedSpec {
                canonical_id: cf.id,
                fn_name: fn_rec.name.clone(),
                canonical_name: cf.canonical_name.clone(),
                tier: a.tier,
                wave: a.wave,
                scc_id: a.scc_id,
                pattern: pat.to_string(),
                is_provable: true,
                tactic_name: "pcm_auto_accessor".to_string(),
                spec_name,
                body_thm,
                fnvalid_thm,
                spec_code,
                body_code,
                fnvalid_code: String::new(),
                notes: vec![format!(
                    "arbitrary-offset partial-struct PCM getter on `{}` ({})",
                    si.tag,
                    accessed.join(", ")
                )],
                callee_cids: Vec::new(),
                contract: Some(ContractSummary::StructGetter {
                    ptr_param_idx: p_idx,
                    ptr_param_name: pp.name.clone(),
                    struct_tag: si.tag.clone(),
                    is_union: si.is_union,
                    fields: accessed
                        .iter()
                        .map(|f| (f.clone(), field_map[f.as_str()].0.clone()))
                        .collect(),
                    nullable: false,
                    ret: if is_ptr_ret {
                        ReturnContractKind::ReadFieldPtr { nullable: false }
                    } else {
                        scalar_ret_contract_kind(&fn_rec.ret_type, decls, cf.rep_tu_idx)
                    },
                }),
            });
        }
    }

    // Case B2: Struct setter / initializer
    if a.features.has_ptr_write
        && !a.features.has_null_guard
        && fn_rec.ret_type.trim() == "void"
        && p_idx == 0
    {
        let param_idx_map: HashMap<&str, usize> = fn_rec
            .params
            .iter()
            .enumerate()
            .filter(|(_, p)| !p.name.is_empty())
            .map(|(i, p)| (p.name.as_str(), i))
            .collect();
        let written_map =
            find_direct_field_param_assigns(&fn_rec.body_src, body_toks, &pp.name, &param_idx_map);
        if accessed.iter().all(|f| written_map.contains_key(f)) {
            let mut ghost_names = vec!["b".to_string(), "o".to_string()];
            let mut post_ghost_names = vec!["b".to_string(), "o".to_string()];
            let mut ghost_tys = vec!["BlockId", "Nat"];
            let mut lim_conj = Vec::new();
            let mut pre_pts = Vec::new();
            let mut post_pts = Vec::new();
            let mut lim_names = Vec::new();
            for (i, (ov, fld)) in off_vars.iter().zip(accessed.iter()).enumerate() {
                lim_conj.push(format!("o + {} < ptrDiffLimit", ov));
                lim_names.push(format!("_hlim{}", i));
                let cty = &field_map[fld.as_str()].0;
                if is_field_write_only(&fn_rec.body_src, body_toks, &pp.name, fld) {
                    // Field is unconditionally overwritten without being read: accept uninitialized memory!
                    pre_pts.push(format!("PointsToAny tags b (o + {}) ({})", ov, cty));
                } else {
                    ghost_names.push(format!("v{}", i));
                    post_ghost_names.push("_".to_string());
                    ghost_tys.push("Val");
                    pre_pts.push(format!("PointsToRW tags b (o + {}) ({}) v{}", ov, cty, i));
                }
                let arg_i = written_map[fld];
                post_pts.push(format!(
                    "PointsToRW tags b (o + {}) ({}) (args[{}]?.getD .undef)",
                    ov, cty, arg_i
                ));
            }
            let spec_code = format!(
                "/-- Arbitrary-offset partial-struct PCM setter for `{}` (`CLASS_1_ACCESSOR`). -/
def {} (tags : TypeEnv) {} : PCMFnSpec where
  paramTys := {}.params.map (·.ty)
  retTy := {}.retTy
  ghost := {}
  pre := fun g args =>
    let ({}) := g
    ⌜args.head? = some (.ptr b (Int64.ofInt (o : Int))) ∧ {}⌝ ∗
    {}
  post := fun g args rv =>
    let ({}) := g
    ⌜rv = .void⌝ ∗
    {}",
                fn_rec.name,
                spec_name,
                off_params,
                sym,
                sym,
                ghost_tys.join(" × "),
                ghost_names.join(", "),
                lim_conj.join(" ∧ "),
                pre_pts.join(" ∗\n    "),
                post_ghost_names.join(", "),
                post_pts.join(" ∗\n    ")
            );
            let body_code = format!(
                "{}theorem {} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}
    {{n : Nat}}
{} :
    PCMBodyValid prog cfg ext n \"{}\" {} ({} prog.tags {}) := by
  pcm_enter
  rcases _g with ⟨{}⟩
  have ⟨⟨heq, {}⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  simp only [List.head?_cons, Option.some.injEq] at heq
  subst heq
  pcm_steps",
                hb_prefix(a, &fn_rec.body_src, 1),
                body_thm,
                fl_hyps.join("\n"),
                fn_rec.name,
                sym,
                spec_name,
                off_args,
                ghost_names.join(", "),
                lim_names.join(", ")
            );
            let pat = if accessed.len() == 1 {
                "c1_struct_set_pcm"
            } else {
                "c1_struct_multi_set_pcm"
            };
            return Some(GeneratedSpec {
                canonical_id: cf.id,
                fn_name: fn_rec.name.clone(),
                canonical_name: cf.canonical_name.clone(),
                tier: a.tier,
                wave: a.wave,
                scc_id: a.scc_id,
                pattern: pat.to_string(),
                is_provable: true,
                tactic_name: "pcm_auto_accessor".to_string(),
                spec_name,
                body_thm,
                fnvalid_thm,
                spec_code,
                body_code,
                fnvalid_code: String::new(),
                notes: vec![format!(
                    "arbitrary-offset partial-struct PCM setter on `{}` ({})",
                    si.tag,
                    accessed.join(", ")
                )],
                callee_cids: Vec::new(),
                contract: Some(ContractSummary::StructSetter {
                    ptr_param_idx: p_idx,
                    ptr_param_name: pp.name.clone(),
                    struct_tag: si.tag.clone(),
                    is_union: si.is_union,
                    fields: accessed
                        .iter()
                        .map(|f| {
                            (
                                f.clone(),
                                field_map[f.as_str()].0.clone(),
                                is_field_write_only(&fn_rec.body_src, body_toks, &pp.name, f),
                            )
                        })
                        .collect(),
                }),
            });
        }
    }

    None
}

fn try_synth_pcm_scalar_ptr_accessor(
    cf: &CanonicalFn,
    a: &FnAnalysis,
    lib: &DedupLibrary,
    body_toks: &[Token],
    ehyps: &[String],
) -> Option<GeneratedSpec> {
    let fn_rec = &cf.rep;
    let decls = &lib.decls;
    let ptr_indices: Vec<usize> = fn_rec
        .params
        .iter()
        .enumerate()
        .filter(|(_, p)| p.is_ptr)
        .map(|(i, _)| i)
        .collect();
    if ptr_indices.len() != 1
        || ptr_indices[0] != 0
        || a.features.has_null_guard
        || a.features.has_ptr_arith
    {
        return None;
    }
    let pp = &fn_rec.params[0];
    if pp.name.is_empty() {
        return None;
    }
    let raw_toks = tokenize(&pp.type_str);
    let words: Vec<&str> = raw_toks.iter().map(|t| t.text(&pp.type_str)).collect();
    let star_pos = if words.len() >= 2
        && words[words.len() - 1] == "const"
        && words[words.len() - 2] == "*"
    {
        words.len() - 2
    } else if words.last().copied() == Some("*") {
        words.len() - 1
    } else {
        return None;
    };
    // Reject array indexing `p[...]` or double dereference `**p` here; require single direct `*p`
    let has_index = body_toks.windows(2).any(|w| {
        w[0].kind == TokKind::Ident
            && w[0].text(&fn_rec.body_src) == pp.name
            && w[1].kind == TokKind::LBracket
    });
    if has_index {
        return None;
    }
    let has_double_deref = body_toks.windows(3).any(|w| {
        w[0].kind == TokKind::Star
            && w[1].kind == TokKind::Star
            && w[2].kind == TokKind::Ident
            && w[2].text(&fn_rec.body_src) == pp.name
    });
    if has_double_deref {
        return None;
    }
    let has_star_p = body_toks.windows(2).any(|w| {
        w[0].kind == TokKind::Star
            && w[1].kind == TokKind::Ident
            && w[1].text(&fn_rec.body_src) == pp.name
    });
    if !has_star_p {
        return None;
    }
    let inner_words = &words[..star_pos];
    let base_ty: String = if inner_words.contains(&"*") {
        // Pointee is itself a pointer (e.g. `void **pp` -> `void *`, `const char **pp` -> `const char *`)
        if inner_words.last().copied() == Some("const") {
            inner_words[..inner_words.len() - 1].join(" ")
        } else {
            inner_words.join(" ")
        }
    } else {
        inner_words
            .iter()
            .copied()
            .filter(|&w| w != "const")
            .collect::<Vec<_>>()
            .join(" ")
    };
    let (el_cty, el_sk) = c_type_to_lean_cty(&base_ty, decls, cf.rep_tu_idx);
    el_sk?;

    let sym = format!("{}_fn_{}", fn_rec.tu_name, fn_rec.name);
    let ident = sanitize_ident(&fn_rec.name);
    let spec_name = format!("{}AutoSpec", ident);
    let body_thm = format!("{}_auto_body", ident);
    let fnvalid_thm = format!("{}_auto_fnValid", ident);
    let is_ptr_ret = is_ptr_return_type(&fn_rec.ret_type, decls, cf.rep_tu_idx);
    let hyp_block = if ehyps.is_empty() {
        String::new()
    } else {
        format!("\n{}", ehyps.join("\n"))
    };

    if !a.features.has_ptr_write {
        let post_pure = if is_ptr_ret {
            match classify_ptr_returns(&fn_rec.body_src, body_toks, |e| {
                is_star_param_tokens(&fn_rec.body_src, e, &pp.name)
            }) {
                PtrRetMatch::AlwaysMatch => format!("⌜rv = v ∧ PCMRetCanon {}.retTy rv⌝", sym),
                PtrRetMatch::MatchOrNull => {
                    format!("⌜(rv = .null ∨ rv = v) ∧ PCMRetCanon {}.retTy rv⌝", sym)
                }
                PtrRetMatch::None => return None,
            }
        } else {
            format!("⌜PCMRetCanon {}.retTy rv⌝", sym)
        };
        let spec_code = format!(
            "/-- Arbitrary-offset scalar-pointer PCM getter for `{}` (`CLASS_1_ACCESSOR`). -/
def {} (tags : TypeEnv) : PCMFnSpec where
  paramTys := {}.params.map (·.ty)
  retTy := {}.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    let (b, o, q, v) := g
    ⌜args.head? = some (.ptr b (Int64.ofInt (o : Int))) ∧ o < ptrDiffLimit⌝ ∗
    PointsTo tags b o q ({}) v
  post := fun g _ rv =>
    let (b, o, q, v) := g
    {} ∗
    PointsTo tags b o q ({}) v",
            fn_rec.name, spec_name, sym, sym, el_cty, post_pure, el_cty
        );
        let body_code = format!(
            "{}theorem {} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}
    {{n : Nat}}{} :
    PCMBodyValid prog cfg ext n \"{}\" {} ({} prog.tags) := by
  pcm_enter
  rcases _g with ⟨b, o, q, v⟩
  have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  simp only [List.head?_cons, Option.some.injEq] at heq
  subst heq
  pcm_steps",
            hb_prefix(a, &fn_rec.body_src, 1),
            body_thm,
            hyp_block,
            fn_rec.name,
            sym,
            spec_name
        );
        return Some(GeneratedSpec {
            canonical_id: cf.id,
            fn_name: fn_rec.name.clone(),
            canonical_name: cf.canonical_name.clone(),
            tier: a.tier,
            wave: a.wave,
            scc_id: a.scc_id,
            pattern: "c1_scalar_ptr_get_pcm".to_string(),
            is_provable: true,
            tactic_name: "pcm_auto_accessor".to_string(),
            spec_name,
            body_thm,
            fnvalid_thm,
            spec_code,
            body_code,
            fnvalid_code: String::new(),
            notes: vec![format!("arbitrary-offset scalar-pointer PCM getter on `*{}`", pp.name)],
            callee_cids: Vec::new(),
            contract: Some(ContractSummary::ScalarPtrGetter {
                ptr_param_name: pp.name.clone(),
                elem_cty: el_cty.clone(),
                ret: if is_ptr_ret {
                    ReturnContractKind::ReadFieldPtr { nullable: false }
                } else {
                    scalar_ret_contract_kind(&fn_rec.ret_type, decls, cf.rep_tu_idx)
                },
            }),
        });
    }

    if fn_rec.ret_type.trim() == "void" && fn_rec.params.len() == 2 {
        let val_p = &fn_rec.params[1].name;
        let is_direct_set = !val_p.is_empty()
            && body_toks.windows(5).any(|w| {
                w[0].kind == TokKind::Star
                    && w[1].kind == TokKind::Ident
                    && w[1].text(&fn_rec.body_src) == pp.name
                    && w[2].kind == TokKind::Eq
                    && w[3].kind == TokKind::Ident
                    && w[3].text(&fn_rec.body_src) == val_p
                    && w[4].kind == TokKind::Semi
            });
        if is_direct_set {
            let write_only = is_star_param_write_only(&fn_rec.body_src, body_toks, &pp.name);
            let (spec_code, rcases_pat) = if write_only {
                (
                    format!(
                        "/-- Arbitrary-offset scalar-pointer PCM setter for `{}` (`CLASS_1_ACCESSOR`, uninit-safe `PointsToAny`). -/
def {} (tags : TypeEnv) : PCMFnSpec where
  paramTys := {}.params.map (·.ty)
  retTy := {}.retTy
  ghost := BlockId × Nat
  pre := fun g args =>
    let (b, o) := g
    ⌜args.head? = some (.ptr b (Int64.ofInt (o : Int))) ∧ o < ptrDiffLimit⌝ ∗
    PointsToAny tags b o ({})
  post := fun g args rv =>
    let (b, o) := g
    ⌜rv = .void⌝ ∗
    PointsToRW tags b o ({}) (args[1]?.getD .undef)",
                        fn_rec.name, spec_name, sym, sym, el_cty, el_cty
                    ),
                    "b, o",
                )
            } else {
                (
                    format!(
                        "/-- Arbitrary-offset scalar-pointer PCM setter for `{}` (`CLASS_1_ACCESSOR`). -/
def {} (tags : TypeEnv) : PCMFnSpec where
  paramTys := {}.params.map (·.ty)
  retTy := {}.retTy
  ghost := BlockId × Nat × Val
  pre := fun g args =>
    let (b, o, v) := g
    ⌜args.head? = some (.ptr b (Int64.ofInt (o : Int))) ∧ o < ptrDiffLimit⌝ ∗
    PointsToRW tags b o ({}) v
  post := fun g args rv =>
    let (b, o, _) := g
    ⌜rv = .void⌝ ∗
    PointsToRW tags b o ({}) (args[1]?.getD .undef)",
                        fn_rec.name, spec_name, sym, sym, el_cty, el_cty
                    ),
                    "b, o, v",
                )
            };
            let body_code = format!(
                "{}theorem {} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}
    {{n : Nat}}{} :
    PCMBodyValid prog cfg ext n \"{}\" {} ({} prog.tags) := by
  pcm_enter
  rcases _g with ⟨{}⟩
  have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  simp only [List.head?_cons, Option.some.injEq] at heq
  subst heq
  pcm_steps",
                hb_prefix(a, &fn_rec.body_src, 1),
                body_thm,
                hyp_block,
                fn_rec.name,
                sym,
                spec_name,
                rcases_pat
            );
            return Some(GeneratedSpec {
                canonical_id: cf.id,
                fn_name: fn_rec.name.clone(),
                canonical_name: cf.canonical_name.clone(),
                tier: a.tier,
                wave: a.wave,
                scc_id: a.scc_id,
                pattern: "c1_scalar_ptr_set_pcm".to_string(),
                is_provable: true,
                tactic_name: "pcm_auto_accessor".to_string(),
                spec_name,
                body_thm,
                fnvalid_thm,
                spec_code,
                body_code,
                fnvalid_code: String::new(),
                notes: vec![format!("arbitrary-offset scalar-pointer PCM setter on `*{}`", pp.name)],
                callee_cids: Vec::new(),
                contract: Some(ContractSummary::ScalarPtrSetter {
                    ptr_param_name: pp.name.clone(),
                    elem_cty: el_cty.clone(),
                    write_only,
                }),
            });
        }
    }

    None
}

// ---------------------------------------------------------------------------
// C2 Wrapper Synthesis (`free`, `malloc`, `memcpy`/`memset`, Bottom-Up Forward)
// ---------------------------------------------------------------------------

fn strip_outer_braces(mut slice: &[Token]) -> &[Token] {
    while slice.len() >= 2
        && slice.first().unwrap().kind == TokKind::LBrace
        && find_matching(slice, 0, TokKind::LBrace, TokKind::RBrace) == Some(slice.len() - 1)
    {
        slice = &slice[1..slice.len() - 1];
    }
    slice
}

fn is_all_params_scalar_or_ptr(
    params: &[super::parser::ParamInfo],
    decls: &LibraryDecls,
    tu_idx: usize,
) -> bool {
    params.iter().all(|p| {
        !p.name.is_empty() && c_type_to_lean_cty(&p.type_str, decls, tu_idx).1.is_some()
    })
}

fn is_u64_param(type_str: &str, decls: &LibraryDecls, tu_idx: usize) -> bool {
    let (cty, _) = c_type_to_lean_cty(type_str, decls, tu_idx);
    cty == ".int .u64" || cty == ".const_ (.int .u64)"
}

fn is_memset_val_param(type_str: &str, decls: &LibraryDecls, tu_idx: usize) -> bool {
    let (cty, _) = c_type_to_lean_cty(type_str, decls, tu_idx);
    matches!(
        cty.as_str(),
        ".int .i32"
            | ".const_ (.int .i32)"
            | ".int .u8"
            | ".const_ (.int .u8)"
            | ".int .i8"
            | ".const_ (.int .i8)"
    )
}

#[derive(Debug, Clone)]
enum C2Stmt<'a> {
    If {
        cond: &'a [Token],
        then_body: Vec<C2Stmt<'a>>,
        else_body: Option<Vec<C2Stmt<'a>>>,
    },
    Return(Option<&'a [Token]>),
    LocalPtrInit {
        var_name: &'a str,
        init_expr: &'a [Token],
    },
    Expr(&'a [Token]),
}

fn is_void_discard_stmt(src: &str, expr: &[Token]) -> bool {
    // `(void)x` or `(void)(x)`
    if expr.len() >= 4
        && expr[0].kind == TokKind::LParen
        && expr[1].kind == TokKind::Ident
        && expr[1].text(src) == "void"
        && expr[2].kind == TokKind::RParen
    {
        let inner = strip_outer_parens(&expr[3..]);
        return inner.len() == 1 && inner[0].kind == TokKind::Ident;
    }
    false
}

fn parse_one_c2_stmt<'a>(src: &'a str, toks: &'a [Token], pos: usize) -> Option<(C2Stmt<'a>, usize)> {
    let n = toks.len();
    if pos >= n {
        return None;
    }
    if toks[pos].kind == TokKind::LBrace {
        let close = find_matching(toks, pos, TokKind::LBrace, TokKind::RBrace)?;
        let inner = parse_c2_block(src, &toks[pos + 1..close])?;
        if inner.len() == 1 {
            return Some((inner.into_iter().next().unwrap(), close + 1));
        }
        return None;
    }
    if toks[pos].kind == TokKind::Ident && toks[pos].text(src) == "if" {
        if pos + 1 >= n || toks[pos + 1].kind != TokKind::LParen {
            return None;
        }
        let rp = find_matching(toks, pos + 1, TokKind::LParen, TokKind::RParen)?;
        let cond = &toks[pos + 2..rp];
        let mut next = rp + 1;
        let then_body = if next < n && toks[next].kind == TokKind::LBrace {
            let close = find_matching(toks, next, TokKind::LBrace, TokKind::RBrace)?;
            next = close + 1;
            parse_c2_block(src, &toks[rp + 2..close])?
        } else {
            let (st, nxt) = parse_one_c2_stmt(src, toks, next)?;
            next = nxt;
            vec![st]
        };
        let else_body = if next < n && toks[next].kind == TokKind::Ident && toks[next].text(src) == "else" {
            let epos = next + 1;
            if epos < n && toks[epos].kind == TokKind::LBrace {
                let close = find_matching(toks, epos, TokKind::LBrace, TokKind::RBrace)?;
                next = close + 1;
                Some(parse_c2_block(src, &toks[epos + 1..close])?)
            } else {
                let (st, nxt) = parse_one_c2_stmt(src, toks, epos)?;
                next = nxt;
                Some(vec![st])
            }
        } else {
            None
        };
        return Some((
            C2Stmt::If {
                cond,
                then_body,
                else_body,
            },
            next,
        ));
    }
    // Statement ending at top-level `;`
    let mut j = pos;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    while j < n {
        match toks[j].kind {
            TokKind::LParen => paren += 1,
            TokKind::RParen => paren = paren.saturating_sub(1),
            TokKind::LBracket => bracket += 1,
            TokKind::RBracket => bracket = bracket.saturating_sub(1),
            TokKind::LBrace | TokKind::RBrace if paren == 0 && bracket == 0 => return None,
            TokKind::Semi if paren == 0 && bracket == 0 => break,
            _ => {}
        }
        j += 1;
    }
    if j >= n {
        return None;
    }
    let slice = &toks[pos..j];
    if slice.is_empty() {
        return Some((C2Stmt::Expr(slice), j + 1));
    }
    if slice[0].kind == TokKind::Ident && slice[0].text(src) == "return" {
        let ret_expr = if slice.len() > 1 {
            Some(&slice[1..])
        } else {
            None
        };
        return Some((C2Stmt::Return(ret_expr), j + 1));
    }
    // Check simple pointer local initialization: `T *p = expr;` (no commas, single `=`)
    if let Some(eq_idx) = slice.iter().position(|t| t.kind == TokKind::Eq) {
        let lhs = &slice[..eq_idx];
        let rhs = &slice[eq_idx + 1..];
        if lhs.len() >= 3
            && !rhs.is_empty()
            && lhs.last().unwrap().kind == TokKind::Ident
            && lhs[..lhs.len() - 1].iter().any(|t| t.kind == TokKind::Star)
            && !lhs.iter().any(|t| matches!(t.kind, TokKind::LParen | TokKind::LBracket | TokKind::Arrow | TokKind::Dot))
        {
            return Some((
                C2Stmt::LocalPtrInit {
                    var_name: lhs.last().unwrap().text(src),
                    init_expr: rhs,
                },
                j + 1,
            ));
        }
    }
    Some((C2Stmt::Expr(slice), j + 1))
}

fn parse_c2_block<'a>(src: &'a str, toks: &'a [Token]) -> Option<Vec<C2Stmt<'a>>> {
    let inner = strip_outer_braces(toks);
    let mut out = Vec::new();
    let mut pos = 0usize;
    while pos < inner.len() {
        if inner[pos].kind == TokKind::Semi {
            pos += 1;
            continue;
        }
        let (st, next) = parse_one_c2_stmt(src, inner, pos)?;
        pos = next;
        match &st {
            C2Stmt::Expr(e) if e.is_empty() || is_void_discard_stmt(src, e) => continue,
            _ => out.push(st),
        }
    }
    Some(out)
}

/// Strip outer parens and leading simple C casts (`(void *)`, `(int)`, `(size_t)`, `(const T *)`).
fn strip_parens_and_casts<'a>(src: &str, mut slice: &'a [Token]) -> &'a [Token] {
    loop {
        slice = strip_outer_parens(slice);
        if slice.len() >= 3 && slice[0].kind == TokKind::LParen {
            if let Some(rp) = find_matching(slice, 0, TokKind::LParen, TokKind::RParen) {
                if rp + 1 < slice.len() {
                    let inside = &slice[1..rp];
                    let looks_like_cast = inside.iter().any(|t| t.kind == TokKind::Star)
                        || inside.iter().all(|t| {
                            t.kind == TokKind::Ident
                                && matches!(
                                    t.text(src),
                                    "void"
                                        | "const"
                                        | "signed"
                                        | "unsigned"
                                        | "char"
                                        | "short"
                                        | "int"
                                        | "long"
                                        | "size_t"
                                        | "ssize_t"
                                        | "uint8_t"
                                        | "int8_t"
                                        | "uint16_t"
                                        | "int16_t"
                                        | "uint32_t"
                                        | "int32_t"
                                        | "uint64_t"
                                        | "int64_t"
                                        | "uintptr_t"
                                        | "intptr_t"
                                        | "ptrdiff_t"
                                        | "struct"
                                        | "enum"
                                        | "union"
                                )
                        });
                    if looks_like_cast && !matches!(slice[rp + 1].kind, TokKind::Semi | TokKind::Comma | TokKind::RParen) {
                        slice = &slice[rp + 1..];
                        continue;
                    }
                }
            }
        }
        return slice;
    }
}

/// Parse a top-level call `callee(arg0, arg1, ...)` (after stripping casts/parens).
fn parse_call_tokens<'a>(src: &'a str, expr: &'a [Token]) -> Option<(&'a str, Vec<&'a [Token]>)> {
    let s = strip_parens_and_casts(src, expr);
    if s.len() < 3 || s[0].kind != TokKind::Ident || s[1].kind != TokKind::LParen {
        return None;
    }
    let rp = find_matching(s, 1, TokKind::LParen, TokKind::RParen)?;
    if rp != s.len() - 1 {
        return None;
    }
    let callee = s[0].text(src);
    let inner = &s[2..rp];
    if inner.is_empty() {
        return Some((callee, Vec::new()));
    }
    let mut args = Vec::new();
    let mut start = 0usize;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    for i in 0..inner.len() {
        match inner[i].kind {
            TokKind::LParen => paren += 1,
            TokKind::RParen => paren = paren.saturating_sub(1),
            TokKind::LBracket => bracket += 1,
            TokKind::RBracket => bracket = bracket.saturating_sub(1),
            TokKind::Comma if paren == 0 && bracket == 0 => {
                args.push(&inner[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    args.push(&inner[start..]);
    Some((callee, args))
}

/// Returns `Some(true)` for non-null check (`p`, `p != NULL`, `NULL != p`),
/// `Some(false)` for null check (`!p`, `p == NULL`, `NULL == p`).
fn parse_null_check_cond(src: &str, cond: &[Token], param_name: &str) -> Option<bool> {
    let c = strip_outer_parens(cond);
    if is_ident_tokens(src, c, param_name) {
        return Some(true);
    }
    if c.len() >= 2 && c[0].kind == TokKind::Bang && is_ident_tokens(src, strip_outer_parens(&c[1..]), param_name) {
        return Some(false);
    }
    // Find top-level `==` or `!=`
    let mut paren = 0usize;
    for (i, t) in c.iter().enumerate() {
        match t.kind {
            TokKind::LParen => paren += 1,
            TokKind::RParen => paren = paren.saturating_sub(1),
            TokKind::EqEq | TokKind::BangEq if paren == 0 => {
                let lhs = strip_outer_parens(&c[..i]);
                let rhs = strip_outer_parens(&c[i + 1..]);
                let is_eq = t.kind == TokKind::EqEq;
                if (is_ident_tokens(src, lhs, param_name) && is_null_expr_tokens(src, rhs))
                    || (is_null_expr_tokens(src, lhs) && is_ident_tokens(src, rhs, param_name))
                {
                    return Some(!is_eq);
                }
            }
            _ => {}
        }
    }
    None
}

/// Returns `Some(true)` for non-zero / positive check (`n`, `n != 0`, `n > 0`, `0 < n`),
/// `Some(false)` for zero check (`!n`, `n == 0`, `0 == n`, `n <= 0`).
fn parse_zero_check_cond(src: &str, cond: &[Token], param_name: &str) -> Option<bool> {
    let c = strip_outer_parens(cond);
    if is_ident_tokens(src, c, param_name) {
        return Some(true);
    }
    if c.len() >= 2 && c[0].kind == TokKind::Bang && is_ident_tokens(src, strip_outer_parens(&c[1..]), param_name) {
        return Some(false);
    }
    let is_zero = |ts: &[Token]| {
        let s = strip_outer_parens(ts);
        s.len() == 1 && s[0].kind == TokKind::Number && parse_c_int_literal(s[0].text(src)) == Some(0)
    };
    let mut paren = 0usize;
    for (i, t) in c.iter().enumerate() {
        match t.kind {
            TokKind::LParen => paren += 1,
            TokKind::RParen => paren = paren.saturating_sub(1),
            TokKind::EqEq | TokKind::BangEq | TokKind::Gt | TokKind::Lt | TokKind::LtEq if paren == 0 => {
                let lhs = strip_outer_parens(&c[..i]);
                let rhs = strip_outer_parens(&c[i + 1..]);
                match t.kind {
                    TokKind::EqEq
                        if (is_ident_tokens(src, lhs, param_name) && is_zero(rhs))
                            || (is_zero(lhs) && is_ident_tokens(src, rhs, param_name)) =>
                    {
                        return Some(false);
                    }
                    TokKind::BangEq
                        if (is_ident_tokens(src, lhs, param_name) && is_zero(rhs))
                            || (is_zero(lhs) && is_ident_tokens(src, rhs, param_name)) =>
                    {
                        return Some(true);
                    }
                    TokKind::Gt if is_ident_tokens(src, lhs, param_name) && is_zero(rhs) => {
                        return Some(true);
                    }
                    TokKind::Lt if is_zero(lhs) && is_ident_tokens(src, rhs, param_name) => {
                        return Some(true);
                    }
                    TokKind::LtEq if is_ident_tokens(src, lhs, param_name) && is_zero(rhs) => {
                        return Some(false);
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }
    None
}

fn is_plain_ident_param(src: &str, expr: &[Token], param_name: &str) -> bool {
    let s = strip_parens_and_casts(src, expr);
    is_ident_tokens(src, s, param_name)
}

/// Pattern 1: C2 `free` wrapper (`free(p);`, `if (p) free(p);`, `if (!p) return; free(p);`).
fn try_synth_pcm_c2_free_wrapper(
    cf: &CanonicalFn,
    a: &FnAnalysis,
    lib: &DedupLibrary,
    body_toks: &[Token],
    ehyps: &[String],
) -> Option<GeneratedSpec> {
    let fn_rec = &cf.rep;
    let decls = &lib.decls;
    if fn_rec.ret_type.trim() != "void"
        || a.external_calls.len() != 1
        || a.external_calls[0] != "free"
        || !a.internal_calls.is_empty()
        || !a.features.uses_globals.is_empty()
        || a.features.has_ptr_deref
        || a.features.has_ptr_write
        || a.features.loop_count > 0
        || fn_rec.params.is_empty()
        || !is_all_params_scalar_or_ptr(&fn_rec.params, decls, cf.rep_tu_idx)
    {
        return None;
    }

    let mut stmts = parse_c2_block(&fn_rec.body_src, body_toks)?;
    while matches!(stmts.last(), Some(C2Stmt::Return(None))) {
        stmts.pop();
    }

    let match_free_call = |stmt: &C2Stmt| -> Option<usize> {
        if let C2Stmt::Expr(e) = stmt {
            let (callee, args) = parse_call_tokens(&fn_rec.body_src, e)?;
            if callee == "free" && args.len() == 1 {
                for (idx, p) in fn_rec.params.iter().enumerate() {
                    if p.is_ptr && is_plain_ident_param(&fn_rec.body_src, args[0], &p.name) {
                        return Some(idx);
                    }
                }
            }
        }
        None
    };

    let (ptr_idx, guarded) = match stmts.as_slice() {
        [s0] => {
            if let Some(idx) = match_free_call(s0) {
                (idx, false)
            } else if let C2Stmt::If {
                cond,
                then_body,
                else_body,
            } = s0
            {
                if then_body.len() == 1 && else_body.is_none() {
                    let idx = match_free_call(&then_body[0])?;
                    if parse_null_check_cond(&fn_rec.body_src, cond, &fn_rec.params[idx].name)
                        == Some(true)
                    {
                        (idx, true)
                    } else {
                        return None;
                    }
                } else if then_body.len() == 1
                    && matches!(then_body[0], C2Stmt::Return(None))
                    && else_body.as_ref().map(Vec::len) == Some(1)
                {
                    let eb = else_body.as_ref().unwrap();
                    let idx = match_free_call(&eb[0])?;
                    if parse_null_check_cond(&fn_rec.body_src, cond, &fn_rec.params[idx].name)
                        == Some(false)
                    {
                        (idx, true)
                    } else {
                        return None;
                    }
                } else {
                    return None;
                }
            } else {
                return None;
            }
        }
        [C2Stmt::If {
            cond,
            then_body,
            else_body: None,
        }, s1] => {
            if then_body.len() == 1 && matches!(then_body[0], C2Stmt::Return(None)) {
                let idx = match_free_call(s1)?;
                if parse_null_check_cond(&fn_rec.body_src, cond, &fn_rec.params[idx].name)
                    == Some(false)
                {
                    (idx, true)
                } else {
                    return None;
                }
            } else {
                return None;
            }
        }
        _ => return None,
    };

    let sym = format!("{}_fn_{}", fn_rec.tu_name, fn_rec.name);
    let ident = sanitize_ident(&fn_rec.name);
    let spec_name = format!("{}AutoSpec", ident);
    let body_thm = format!("{}_auto_body", ident);
    let fnvalid_thm = format!("{}_auto_fnValid", ident);
    let ptr_name = fn_rec.params[ptr_idx].name.clone();

    let (arg_eq_expr, subst_lines) = if fn_rec.params.len() == 1 {
        (
            "args = [g.1]".to_string(),
            "  injection heq.symm with harg\n  subst harg".to_string(),
        )
    } else if ptr_idx == 0 {
        (
            "args[0]? = some g.1".to_string(),
            "  simp only [List.getElem?_cons_zero, Option.some.injEq] at heq\n  subst heq".to_string(),
        )
    } else {
        (
            format!("args[{}]? = some g.1", ptr_idx),
            "  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at heq\n  subst heq".to_string(),
        )
    };

    let spec_code = format!(
        "/-- C2 `free`-wrapper PCM specification for `{}` (`CLASS_2_WRAPPER`, wide `PCMOrNullHeap`). -/
def {} : PCMFnSpec where
  paramTys := {}.params.map (·.ty)
  retTy := {}.retTy
  ghost := Val × BlockId × Nat
  pre := fun g args => ⌜{}⌝ ∗ PCMOrNullHeap g.1 g.2.1 g.2.2
  post := fun _ _ rv => ⌜rv = .void⌝",
        fn_rec.name, spec_name, sym, sym, arg_eq_expr
    );

    let mut hyps = ehyps.to_vec();
    hyps.push(format!(
        "    (_hlook_free : (prog.fnStatics \"{}\" ++ prog.globalEnv).lookup \"free\" = none)",
        fn_rec.name
    ));
    hyps.push("    (_henum_free : enumConst? prog.tags \"free\" = none)".to_string());
    hyps.push(
        "    (_hproto_free : prog.fnProtos \"free\" = some (.void, [.ptr .void], false))"
            .to_string(),
    );
    hyps.push("    (hFree : PCMFnValid prog cfg ext n \"free\" pcmFreeSpec)".to_string());

    let body_code = format!(
        "{}theorem {} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}
    {{n : Nat}}
{} :
    PCMBodyValid prog cfg ext n \"{}\" {} {} := by
  pcm_enter
  rcases _g with ⟨pV, b, sz⟩
  dsimp only at _hSt hk
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
{}
  pcm_steps
  refine WP.call_free_pcm hFree rfl (by pcm_get_st) ?_
  intro _m' _os' _hSt
  pcm_steps",
        hb_prefix(a, &fn_rec.body_src, 1),
        body_thm,
        hyps.join("\n"),
        fn_rec.name,
        sym,
        spec_name,
        subst_lines
    );

    Some(GeneratedSpec {
        canonical_id: cf.id,
        fn_name: fn_rec.name.clone(),
        canonical_name: cf.canonical_name.clone(),
        tier: a.tier,
        wave: a.wave,
        scc_id: a.scc_id,
        pattern: "c2_free_wrapper_pcm".to_string(),
        is_provable: true,
        tactic_name: "pcm_auto_wrapper".to_string(),
        spec_name,
        body_thm,
        fnvalid_thm,
        spec_code,
        body_code,
        fnvalid_code: String::new(),
        notes: vec![if guarded {
            format!("null-guarded C2 `free` wrapper on `{}` (`PCMOrNullHeap`)", ptr_name)
        } else {
            format!("direct C2 `free` wrapper on `{}` (`PCMOrNullHeap`)", ptr_name)
        }],
        callee_cids: Vec::new(),
        contract: Some(ContractSummary::FreeWrapper {
            ptr_param_idx: ptr_idx,
            ptr_param_name: ptr_name,
        }),
    })
}

/// Pattern 2: C2 `malloc` wrapper (`return malloc(n);`, `if (n == 0) return NULL; return malloc(n);`).
fn try_synth_pcm_c2_malloc_wrapper(
    cf: &CanonicalFn,
    a: &FnAnalysis,
    lib: &DedupLibrary,
    body_toks: &[Token],
    ehyps: &[String],
) -> Option<GeneratedSpec> {
    let fn_rec = &cf.rep;
    let decls = &lib.decls;
    if !is_ptr_return_type(&fn_rec.ret_type, decls, cf.rep_tu_idx)
        || a.external_calls.len() != 1
        || a.external_calls[0] != "malloc"
        || !a.internal_calls.is_empty()
        || !a.features.uses_globals.is_empty()
        || a.features.has_ptr_deref
        || a.features.has_ptr_write
        || a.features.loop_count > 0
        || fn_rec.params.is_empty()
        || !is_all_params_scalar_or_ptr(&fn_rec.params, decls, cf.rep_tu_idx)
    {
        return None;
    }

    let stmts = parse_c2_block(&fn_rec.body_src, body_toks)?;

    let match_malloc_expr = |expr: &[Token]| -> Option<usize> {
        let (callee, args) = parse_call_tokens(&fn_rec.body_src, expr)?;
        if callee == "malloc" && args.len() == 1 {
            for (idx, p) in fn_rec.params.iter().enumerate() {
                if is_u64_param(&p.type_str, decls, cf.rep_tu_idx)
                    && is_plain_ident_param(&fn_rec.body_src, args[0], &p.name)
                {
                    return Some(idx);
                }
            }
        }
        None
    };

    let match_ret_malloc = |stmt: &C2Stmt| -> Option<usize> {
        if let C2Stmt::Return(Some(e)) = stmt {
            match_malloc_expr(e)
        } else {
            None
        }
    };

    let match_ret_null = |stmt: &C2Stmt| -> bool {
        matches!(stmt, C2Stmt::Return(Some(e)) if is_null_expr_tokens(&fn_rec.body_src, e))
    };

    let (sz_idx, guarded) = match stmts.as_slice() {
        [C2Stmt::Return(Some(e))] => {
            if let Some(idx) = match_malloc_expr(e) {
                (idx, false)
            } else {
                let s = strip_parens_and_casts(&fn_rec.body_src, e);
                let (t_br, e_br) = split_top_level_ternary(s)?;
                let q_pos = s.iter().position(|t| t.kind == TokKind::Question)?;
                let cond = &s[..q_pos];
                if let Some(idx) = match_malloc_expr(t_br) {
                    if is_null_expr_tokens(&fn_rec.body_src, e_br)
                        && parse_zero_check_cond(&fn_rec.body_src, cond, &fn_rec.params[idx].name)
                            == Some(true)
                    {
                        (idx, true)
                    } else {
                        return None;
                    }
                } else if let Some(idx) = match_malloc_expr(e_br) {
                    if is_null_expr_tokens(&fn_rec.body_src, t_br)
                        && parse_zero_check_cond(&fn_rec.body_src, cond, &fn_rec.params[idx].name)
                            == Some(false)
                    {
                        (idx, true)
                    } else {
                        return None;
                    }
                } else {
                    return None;
                }
            }
        }
        [C2Stmt::LocalPtrInit { var_name, init_expr }, C2Stmt::Return(Some(ret_e))] => {
            let idx = match_malloc_expr(init_expr)?;
            if is_plain_ident_param(&fn_rec.body_src, ret_e, var_name) {
                (idx, false)
            } else {
                return None;
            }
        }
        [C2Stmt::If {
            cond,
            then_body,
            else_body: None,
        }, s1] => {
            if then_body.len() == 1 && match_ret_null(&then_body[0]) {
                let idx = match_ret_malloc(s1)?;
                if parse_zero_check_cond(&fn_rec.body_src, cond, &fn_rec.params[idx].name)
                    == Some(false)
                {
                    (idx, true)
                } else {
                    return None;
                }
            } else if then_body.len() == 1 && match_ret_null(s1) {
                let idx = match_ret_malloc(&then_body[0])?;
                if parse_zero_check_cond(&fn_rec.body_src, cond, &fn_rec.params[idx].name)
                    == Some(true)
                {
                    (idx, true)
                } else {
                    return None;
                }
            } else {
                return None;
            }
        }
        [C2Stmt::If {
            cond,
            then_body,
            else_body: Some(eb),
        }] => {
            if then_body.len() == 1 && eb.len() == 1 {
                if match_ret_null(&then_body[0]) {
                    let idx = match_ret_malloc(&eb[0])?;
                    if parse_zero_check_cond(&fn_rec.body_src, cond, &fn_rec.params[idx].name)
                        == Some(false)
                    {
                        (idx, true)
                    } else {
                        return None;
                    }
                } else if match_ret_null(&eb[0]) {
                    let idx = match_ret_malloc(&then_body[0])?;
                    if parse_zero_check_cond(&fn_rec.body_src, cond, &fn_rec.params[idx].name)
                        == Some(true)
                    {
                        (idx, true)
                    } else {
                        return None;
                    }
                } else {
                    return None;
                }
            } else {
                return None;
            }
        }
        [C2Stmt::If {
            cond,
            then_body,
            else_body: None,
        }, C2Stmt::LocalPtrInit { var_name, init_expr }, C2Stmt::Return(Some(ret_e))] => {
            if then_body.len() == 1
                && match_ret_null(&then_body[0])
                && is_plain_ident_param(&fn_rec.body_src, ret_e, var_name)
            {
                let idx = match_malloc_expr(init_expr)?;
                if parse_zero_check_cond(&fn_rec.body_src, cond, &fn_rec.params[idx].name)
                    == Some(false)
                {
                    (idx, true)
                } else {
                    return None;
                }
            } else {
                return None;
            }
        }
        _ => return None,
    };

    let sym = format!("{}_fn_{}", fn_rec.tu_name, fn_rec.name);
    let ident = sanitize_ident(&fn_rec.name);
    let spec_name = format!("{}AutoSpec", ident);
    let body_thm = format!("{}_auto_body", ident);
    let fnvalid_thm = format!("{}_auto_fnValid", ident);
    let sz_name = fn_rec.params[sz_idx].name.clone();

    let (arg_eq_expr, subst_lines) = if fn_rec.params.len() == 1 {
        (
            "args = [.int .u64 g]".to_string(),
            "  injection heq.symm with harg\n  injection harg with _ hbv\n  subst hbv".to_string(),
        )
    } else if sz_idx == 0 {
        (
            "args[0]? = some (.int .u64 g)".to_string(),
            "  simp only [List.getElem?_cons_zero, Option.some.injEq] at heq\n  injection heq with _ hbv\n  subst hbv".to_string(),
        )
    } else {
        (
            format!("args[{}]? = some (.int .u64 g)", sz_idx),
            "  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at heq\n  injection heq with _ hbv\n  subst hbv".to_string(),
        )
    };

    let spec_code = format!(
        "/-- C2 `malloc`-wrapper PCM specification for `{}` (`CLASS_2_WRAPPER`, M8 non-vacuous heap return). -/
def {} : PCMFnSpec where
  paramTys := {}.params.map (·.ty)
  retTy := {}.retTy
  ghost := BitVec 64
  pre := fun g args => ⌜{}⌝
  post := fun g _ rv =>
    por ⌜rv = .null⌝ (pexists fun (b : BlockId) => ⌜rv = .ptr b 0⌝ ∗ PCMHeapBlock b g.toNat)",
        fn_rec.name, spec_name, sym, sym, arg_eq_expr
    );

    let mut hyps = ehyps.to_vec();
    hyps.push(format!(
        "    (_hlook_malloc : (prog.fnStatics \"{}\" ++ prog.globalEnv).lookup \"malloc\" = none)",
        fn_rec.name
    ));
    hyps.push("    (_henum_malloc : enumConst? prog.tags \"malloc\" = none)".to_string());
    hyps.push(
        "    (_hproto_malloc : prog.fnProtos \"malloc\" = some (.ptr .void, [.int .u64], false))"
            .to_string(),
    );
    hyps.push("    (hMalloc : PCMFnValid prog cfg ext n \"malloc\" pcmMallocSpec)".to_string());

    let body_code = format!(
        "{}theorem {} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}
    {{n : Nat}}
{} :
    PCMBodyValid prog cfg ext n \"{}\" {} {} := by
  pcm_enter
  have ⟨heq, _hSt⟩ := (_hSt.conseq (psep_comm _ _).mp).elim_pure_left
{}
  pcm_steps
  refine WP.call_malloc_pcm hMalloc rfl (by assumption) ?_
  intro _rv _m' _os' _hcanRv _hSt
  pcm_steps",
        hb_prefix(a, &fn_rec.body_src, 1),
        body_thm,
        hyps.join("\n"),
        fn_rec.name,
        sym,
        spec_name,
        subst_lines
    );

    Some(GeneratedSpec {
        canonical_id: cf.id,
        fn_name: fn_rec.name.clone(),
        canonical_name: cf.canonical_name.clone(),
        tier: a.tier,
        wave: a.wave,
        scc_id: a.scc_id,
        pattern: "c2_malloc_wrapper_pcm".to_string(),
        is_provable: true,
        tactic_name: "pcm_auto_wrapper".to_string(),
        spec_name,
        body_thm,
        fnvalid_thm,
        spec_code,
        body_code,
        fnvalid_code: String::new(),
        notes: vec![if guarded {
            format!("zero-guarded C2 `malloc` wrapper on `{}` (M8 `PCMHeapBlock`)", sz_name)
        } else {
            format!("direct C2 `malloc` wrapper on `{}` (M8 `PCMHeapBlock`)", sz_name)
        }],
        callee_cids: Vec::new(),
        contract: Some(ContractSummary::MallocWrapper {
            size_param_idx: sz_idx,
            size_param_name: sz_name,
        }),
    })
}

/// Pattern 3: C2 `memcpy` / `memset` wrappers using `pcmMemcpySpec` / `pcmMemsetSpec`
/// (ISO C2y `n == 0` null-tolerant, arbitrary-offset disjoint slices via `OptUninitSlice`/`OptBytesSlice`).
fn try_synth_pcm_c2_memcpy_memset_wrapper(
    cf: &CanonicalFn,
    a: &FnAnalysis,
    lib: &DedupLibrary,
    body_toks: &[Token],
    ehyps: &[String],
) -> Option<GeneratedSpec> {
    let fn_rec = &cf.rep;
    let decls = &lib.decls;
    if a.external_calls.len() != 1
        || !a.internal_calls.is_empty()
        || !a.features.uses_globals.is_empty()
        || a.features.has_ptr_deref
        || a.features.has_ptr_write
        || a.features.loop_count > 0
        || !is_all_params_scalar_or_ptr(&fn_rec.params, decls, cf.rep_tu_idx)
    {
        return None;
    }

    let ext_sym = a.external_calls[0].as_str();
    let is_void = fn_rec.ret_type.trim() == "void";
    let is_ptr_ret = is_ptr_return_type(&fn_rec.ret_type, decls, cf.rep_tu_idx);
    if !is_void && !is_ptr_ret {
        return None;
    }

    let mut stmts = parse_c2_block(&fn_rec.body_src, body_toks)?;
    if is_void {
        while matches!(stmts.last(), Some(C2Stmt::Return(None))) {
            stmts.pop();
        }
    }

    let sym = format!("{}_fn_{}", fn_rec.tu_name, fn_rec.name);
    let ident = sanitize_ident(&fn_rec.name);
    let spec_name = format!("{}AutoSpec", ident);
    let body_thm = format!("{}_auto_body", ident);
    let fnvalid_thm = format!("{}_auto_fnValid", ident);

    // Subpattern 3a: `memcpy(dst, src, n)`
    if ext_sym == "memcpy" && fn_rec.params.len() == 3 {
        let match_memcpy_expr = |expr: &[Token]| -> Option<(usize, usize, usize)> {
            let (callee, args) = parse_call_tokens(&fn_rec.body_src, expr)?;
            if callee != "memcpy" || args.len() != 3 {
                return None;
            }
            let mut dst_i = None;
            let mut src_i = None;
            let mut len_i = None;
            for (idx, p) in fn_rec.params.iter().enumerate() {
                if p.is_ptr && is_plain_ident_param(&fn_rec.body_src, args[0], &p.name) {
                    dst_i = Some(idx);
                }
                if p.is_ptr && is_plain_ident_param(&fn_rec.body_src, args[1], &p.name) {
                    src_i = Some(idx);
                }
                if is_u64_param(&p.type_str, decls, cf.rep_tu_idx)
                    && is_plain_ident_param(&fn_rec.body_src, args[2], &p.name)
                {
                    len_i = Some(idx);
                }
            }
            let (di, si, li) = (dst_i?, src_i?, len_i?);
            if di != si && di != li && si != li {
                Some((di, si, li))
            } else {
                None
            }
        };

        let is_ret_dst = |stmt: &C2Stmt, dst_i: usize| -> bool {
            if is_void {
                matches!(stmt, C2Stmt::Return(None))
            } else {
                matches!(stmt, C2Stmt::Return(Some(e)) if is_plain_ident_param(&fn_rec.body_src, e, &fn_rec.params[dst_i].name))
            }
        };

        let (dst_i, src_i, len_i, guarded) = match stmts.as_slice() {
            [C2Stmt::Expr(e)] if is_void => {
                let (d, s, l) = match_memcpy_expr(e)?;
                (d, s, l, false)
            }
            [C2Stmt::Return(Some(e))] if is_ptr_ret => {
                let (d, s, l) = match_memcpy_expr(e)?;
                (d, s, l, false)
            }
            [C2Stmt::Expr(e), C2Stmt::Return(Some(re))] if is_ptr_ret => {
                let (d, s, l) = match_memcpy_expr(e)?;
                if is_plain_ident_param(&fn_rec.body_src, re, &fn_rec.params[d].name) {
                    (d, s, l, false)
                } else {
                    return None;
                }
            }
            [C2Stmt::If {
                cond,
                then_body,
                else_body: None,
            }] if is_void && then_body.len() == 1 => {
                if let C2Stmt::Expr(e) = &then_body[0] {
                    let (d, s, l) = match_memcpy_expr(e)?;
                    if parse_zero_check_cond(&fn_rec.body_src, cond, &fn_rec.params[l].name)
                        == Some(true)
                    {
                        (d, s, l, true)
                    } else {
                        return None;
                    }
                } else {
                    return None;
                }
            }
            [C2Stmt::If {
                cond,
                then_body,
                else_body: None,
            }, s1] => {
                if then_body.len() == 1 {
                    if let C2Stmt::Expr(e) = &then_body[0] {
                        let (d, s, l) = match_memcpy_expr(e)?;
                        if is_ptr_ret
                            && is_ret_dst(s1, d)
                            && parse_zero_check_cond(&fn_rec.body_src, cond, &fn_rec.params[l].name)
                                == Some(true)
                        {
                            (d, s, l, true)
                        } else {
                            return None;
                        }
                    } else if let Some((d, s, l)) = match s1 {
                        C2Stmt::Expr(e) if is_void => match_memcpy_expr(e),
                        C2Stmt::Return(Some(e)) if is_ptr_ret => match_memcpy_expr(e),
                        _ => None,
                    } {
                        if is_ret_dst(&then_body[0], d)
                            && parse_zero_check_cond(&fn_rec.body_src, cond, &fn_rec.params[l].name)
                                == Some(false)
                        {
                            (d, s, l, true)
                        } else {
                            return None;
                        }
                    } else {
                        return None;
                    }
                } else {
                    return None;
                }
            }
            _ => return None,
        };

        let mut arg_slots = vec![String::new(); 3];
        arg_slots[dst_i] = "g.1".to_string();
        arg_slots[src_i] = "g.2.1".to_string();
        arg_slots[len_i] = ".int .u64 g.2.2.2.2".to_string();

        let post_ret = if is_void { ".void" } else { "g.1" };
        let spec_code = format!(
            "/-- C2 `memcpy`-wrapper PCM specification for `{}` (`CLASS_2_WRAPPER`, ISO C2y `n = 0` null-tolerant). -/
def {} : PCMFnSpec where
  paramTys := {}.params.map (·.ty)
  retTy := {}.retTy
  ghost := Val × Val × Frac × List UInt8 × BitVec 64
  pre := fun g args =>
    ⌜args = [{}] ∧ g.2.2.2.1.length = g.2.2.2.2.toNat⌝ ∗
    OptUninitSlice g.1 g.2.2.2.2.toNat ∗
    OptBytesSlice g.2.1 g.2.2.1 g.2.2.2.1
  post := fun g _ rv =>
    ⌜rv = {}⌝ ∗
    OptBytesSliceRW g.1 g.2.2.2.1 ∗
    OptBytesSlice g.2.1 g.2.2.1 g.2.2.2.1",
            fn_rec.name,
            spec_name,
            sym,
            sym,
            arg_slots.join(", "),
            post_ret
        );

        let mut hyps = ehyps.to_vec();
        hyps.push(format!(
            "    (_hlook_memcpy : (prog.fnStatics \"{}\" ++ prog.globalEnv).lookup \"memcpy\" = none)",
            fn_rec.name
        ));
        hyps.push("    (_henum_memcpy : enumConst? prog.tags \"memcpy\" = none)".to_string());
        hyps.push(
            "    (_hproto_memcpy : prog.fnProtos \"memcpy\" = some (.ptr .void, [.ptr .void, .ptr (.const_ .void), .int .u64], false))".to_string(),
        );
        hyps.push("    (hMemcpy : PCMFnValid prog cfg ext n \"memcpy\" pcmMemcpySpec)".to_string());

        let mut subst_steps = Vec::new();
        subst_steps.push("  injection heq.symm with ha0 htail1".to_string());
        subst_steps.push("  injection htail1 with ha1 htail2".to_string());
        subst_steps.push("  injection htail2 with ha2 _".to_string());
        for i in 0..3 {
            if i == len_i {
                subst_steps.push(format!("  injection ha{} with _ hlenBv; subst hlenBv", i));
            } else {
                subst_steps.push(format!("  subst ha{}", i));
            }
        }

        let tail_proof = if guarded {
            concat!(
                "  all_goals first\n",
                "    | (refine WP.call_memcpy_pcm hMemcpy rfl hlen (by pcm_get_st) ?_\n",
                "       intro _m' _os' _hcanDst _hSt\n",
                "       pcm_steps)\n",
                "    | (have _hn0 : lenBV.toNat = 0 := by\n",
                "         by_cases _hz : lenBV.toNat = 0\n",
                "         · exact _hz\n",
                "         · exfalso\n",
                "           first\n",
                "           | exact _hz _hbr\n",
                "           | (have _hlt := lenBV.isLt\n",
                "              have _hua : Machine.IntKind.u64.usualArith Machine.IntKind.i32 = .u64 := rfl\n",
                "              simp [_hua, C99.Sem.cmpOrd, Machine.IntKind.signed, Machine.IntKind.bits, Nat.mod_eq_of_lt _hlt] at _hbr\n",
                "              first\n",
                "              | simp [_hz] at _hbr\n",
                "              | (have _hpos : 0 < lenBV.toNat := Nat.pos_of_ne_zero _hz; simp [_hpos] at _hbr))\n",
                "       exact psep_mono_left (OptUninitSlice.to_optBytesSliceRW_zero _hn0 hlen))"
            )
        } else {
            concat!(
                "  refine WP.call_memcpy_pcm hMemcpy rfl hlen (by pcm_get_st) ?_\n",
                "  intro _m' _os' _hcanDst _hSt\n",
                "  pcm_steps"
            )
        };

        let body_code = format!(
            "{}theorem {} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}
    {{n : Nat}}
{} :
    PCMBodyValid prog cfg ext n \"{}\" {} {} := by
  pcm_enter
  rcases _g with ⟨dstV, srcV, q, bs, lenBV⟩
  dsimp only at _hSt hk
  have ⟨⟨heq, hlen⟩, _hSt⟩ := _hSt.elim_pure_sep_right
{}
  pcm_steps
{}",
            hb_prefix(a, &fn_rec.body_src, 1),
            body_thm,
            hyps.join("\n"),
            fn_rec.name,
            sym,
            spec_name,
            subst_steps.join("\n"),
            tail_proof
        );

        return Some(GeneratedSpec {
            canonical_id: cf.id,
            fn_name: fn_rec.name.clone(),
            canonical_name: cf.canonical_name.clone(),
            tier: a.tier,
            wave: a.wave,
            scc_id: a.scc_id,
            pattern: "c2_memcpy_memset_wrapper_pcm".to_string(),
            is_provable: true,
            tactic_name: "pcm_auto_wrapper".to_string(),
            spec_name,
            body_thm,
            fnvalid_thm,
            spec_code,
            body_code,
            fnvalid_code: String::new(),
            notes: vec![format!(
                "C2 `memcpy` wrapper (`{}`, `{}`, `{}`) via `pcmMemcpySpec`",
                fn_rec.params[dst_i].name, fn_rec.params[src_i].name, fn_rec.params[len_i].name
            )],
            callee_cids: Vec::new(),
            contract: Some(ContractSummary::MemcpyWrapper {
                dst_param_idx: dst_i,
                dst_param_name: fn_rec.params[dst_i].name.clone(),
                src_param_idx: src_i,
                src_param_name: fn_rec.params[src_i].name.clone(),
                len_param_idx: len_i,
                len_param_name: fn_rec.params[len_i].name.clone(),
                ret: if is_void {
                    ReturnContractKind::Void
                } else {
                    ReturnContractKind::SameAsParam(dst_i)
                },
            }),
        });
    }

    // Subpattern 3b: `memset(dst, c, n)` or `memset(dst, K, n)` (2-arg zeroing/fill wrapper)
    if ext_sym == "memset" && (fn_rec.params.len() == 2 || fn_rec.params.len() == 3) {
        let match_memset_expr = |expr: &[Token]| -> Option<(usize, Option<usize>, Option<i64>, usize)> {
            let (callee, args) = parse_call_tokens(&fn_rec.body_src, expr)?;
            if callee != "memset" || args.len() != 3 {
                return None;
            }
            let mut dst_i = None;
            let mut val_i = None;
            let mut len_i = None;
            for (idx, p) in fn_rec.params.iter().enumerate() {
                if p.is_ptr && is_plain_ident_param(&fn_rec.body_src, args[0], &p.name) {
                    dst_i = Some(idx);
                }
                if is_memset_val_param(&p.type_str, decls, cf.rep_tu_idx)
                    && is_plain_ident_param(&fn_rec.body_src, args[1], &p.name)
                {
                    val_i = Some(idx);
                }
                if is_u64_param(&p.type_str, decls, cf.rep_tu_idx)
                    && is_plain_ident_param(&fn_rec.body_src, args[2], &p.name)
                {
                    len_i = Some(idx);
                }
            }
            let (di, li) = (dst_i?, len_i?);
            if di == li {
                return None;
            }
            if fn_rec.params.len() == 3 {
                let vi = val_i?;
                if vi != di && vi != li {
                    // Require `int` (`.int .i32`) param for 3-arg direct `pcmMemsetSpec` ghost
                    let (vcty, _) = c_type_to_lean_cty(&fn_rec.params[vi].type_str, decls, cf.rep_tu_idx);
                    if vcty == ".int .i32" || vcty == ".const_ (.int .i32)" {
                        return Some((di, Some(vi), None, li));
                    }
                }
                None
            } else {
                // 2-arg wrapper with constant fill byte `K` (e.g. `memset(dst, 0, n)`)
                let vtoks = strip_parens_and_casts(&fn_rec.body_src, args[1]);
                if vtoks.len() == 1 && vtoks[0].kind == TokKind::Number {
                    let k = parse_c_int_literal(vtoks[0].text(&fn_rec.body_src))?;
                    if (0..=255).contains(&k) {
                        return Some((di, None, Some(k), li));
                    }
                }
                None
            }
        };

        let is_ret_dst = |stmt: &C2Stmt, dst_i: usize| -> bool {
            if is_void {
                matches!(stmt, C2Stmt::Return(None))
            } else {
                matches!(stmt, C2Stmt::Return(Some(e)) if is_plain_ident_param(&fn_rec.body_src, e, &fn_rec.params[dst_i].name))
            }
        };

        let (dst_i, val_i, const_k, len_i, guarded) = match stmts.as_slice() {
            [C2Stmt::Expr(e)] if is_void => {
                let (d, v, k, l) = match_memset_expr(e)?;
                (d, v, k, l, false)
            }
            [C2Stmt::Return(Some(e))] if is_ptr_ret => {
                let (d, v, k, l) = match_memset_expr(e)?;
                (d, v, k, l, false)
            }
            [C2Stmt::Expr(e), C2Stmt::Return(Some(re))] if is_ptr_ret => {
                let (d, v, k, l) = match_memset_expr(e)?;
                if is_plain_ident_param(&fn_rec.body_src, re, &fn_rec.params[d].name) {
                    (d, v, k, l, false)
                } else {
                    return None;
                }
            }
            [C2Stmt::If {
                cond,
                then_body,
                else_body: None,
            }] if is_void && then_body.len() == 1 => {
                if let C2Stmt::Expr(e) = &then_body[0] {
                    let (d, v, k, l) = match_memset_expr(e)?;
                    if parse_zero_check_cond(&fn_rec.body_src, cond, &fn_rec.params[l].name)
                        == Some(true)
                    {
                        (d, v, k, l, true)
                    } else {
                        return None;
                    }
                } else {
                    return None;
                }
            }
            [C2Stmt::If {
                cond,
                then_body,
                else_body: None,
            }, s1] => {
                if then_body.len() == 1 {
                    if let C2Stmt::Expr(e) = &then_body[0] {
                        let (d, v, k, l) = match_memset_expr(e)?;
                        if is_ptr_ret
                            && is_ret_dst(s1, d)
                            && parse_zero_check_cond(&fn_rec.body_src, cond, &fn_rec.params[l].name)
                                == Some(true)
                        {
                            (d, v, k, l, true)
                        } else {
                            return None;
                        }
                    } else if let Some((d, v, k, l)) = match s1 {
                        C2Stmt::Expr(e) if is_void => match_memset_expr(e),
                        C2Stmt::Return(Some(e)) if is_ptr_ret => match_memset_expr(e),
                        _ => None,
                    } {
                        if is_ret_dst(&then_body[0], d)
                            && parse_zero_check_cond(&fn_rec.body_src, cond, &fn_rec.params[l].name)
                                == Some(false)
                        {
                            (d, v, k, l, true)
                        } else {
                            return None;
                        }
                    } else {
                        return None;
                    }
                } else {
                    return None;
                }
            }
            _ => return None,
        };

        let post_ret = if is_void { ".void" } else { "g.1" };
        let (ghost_ty, arg_eq_expr, pre_len_expr, post_byte_expr, rcases_pat, subst_lines) =
            if let Some(vi) = val_i {
                let mut slots = vec![String::new(); 3];
                slots[dst_i] = "g.1".to_string();
                slots[vi] = ".int .i32 g.2.1".to_string();
                slots[len_i] = ".int .u64 g.2.2".to_string();
                let mut ss = vec![
                    "  injection heq.symm with ha0 htail1".to_string(),
                    "  injection htail1 with ha1 htail2".to_string(),
                    "  injection htail2 with ha2 _".to_string(),
                ];
                for i in 0..3 {
                    if i == vi {
                        ss.push(format!("  injection ha{} with _ hcBv; subst hcBv", i));
                    } else if i == len_i {
                        ss.push(format!("  injection ha{} with _ hlenBv; subst hlenBv", i));
                    } else {
                        ss.push(format!("  subst ha{}", i));
                    }
                }
                (
                    "Val × BitVec 32 × BitVec 64",
                    format!("args = [{}]", slots.join(", ")),
                    "g.2.2.toNat",
                    "UInt8.ofNat g.2.1.toNat".to_string(),
                    "dstV, cBV, lenBV",
                    ss.join("\n"),
                )
            } else {
                let k = const_k.unwrap();
                let mut slots = vec![String::new(); 2];
                slots[dst_i] = "g.1".to_string();
                slots[len_i] = ".int .u64 g.2".to_string();
                let mut ss = vec![
                    "  injection heq.symm with ha0 htail1".to_string(),
                    "  injection htail1 with ha1 _".to_string(),
                ];
                for i in 0..2 {
                    if i == len_i {
                        ss.push(format!("  injection ha{} with _ hlenBv; subst hlenBv", i));
                    } else {
                        ss.push(format!("  subst ha{}", i));
                    }
                }
                (
                    "Val × BitVec 64",
                    format!("args = [{}]", slots.join(", ")),
                    "g.2.toNat",
                    format!("UInt8.ofNat (BitVec.ofInt 32 {}).toNat", k),
                    "dstV, lenBV",
                    ss.join("\n"),
                )
            };

        let spec_code = format!(
            "/-- C2 `memset`-wrapper PCM specification for `{}` (`CLASS_2_WRAPPER`, ISO C2y `n = 0` null-tolerant). -/
def {} : PCMFnSpec where
  paramTys := {}.params.map (·.ty)
  retTy := {}.retTy
  ghost := {}
  pre := fun g args =>
    ⌜{}⌝ ∗
    OptUninitSlice g.1 {}
  post := fun g _ rv =>
    ⌜rv = {}⌝ ∗
    OptBytesSliceRW g.1 (List.replicate {} ({}))",
            fn_rec.name,
            spec_name,
            sym,
            sym,
            ghost_ty,
            arg_eq_expr,
            pre_len_expr,
            post_ret,
            pre_len_expr,
            post_byte_expr
        );

        let mut hyps = ehyps.to_vec();
        hyps.push(format!(
            "    (_hlook_memset : (prog.fnStatics \"{}\" ++ prog.globalEnv).lookup \"memset\" = none)",
            fn_rec.name
        ));
        hyps.push("    (_henum_memset : enumConst? prog.tags \"memset\" = none)".to_string());
        hyps.push(
            "    (_hproto_memset : prog.fnProtos \"memset\" = some (.ptr .void, [.ptr .void, .int .i32, .int .u64], false))".to_string(),
        );
        hyps.push("    (hMemset : PCMFnValid prog cfg ext n \"memset\" pcmMemsetSpec)".to_string());

        let tail_proof = if guarded {
            concat!(
                "  all_goals first\n",
                "    | (refine WP.call_memset_pcm hMemset rfl (by pcm_cast) (by pcm_get_st) ?_\n",
                "       intro _m' _os' _hcanDst _hSt\n",
                "       pcm_steps)\n",
                "    | (have _hn0 : lenBV.toNat = 0 := by\n",
                "         by_cases _hz : lenBV.toNat = 0\n",
                "         · exact _hz\n",
                "         · exfalso\n",
                "           first\n",
                "           | exact _hz _hbr\n",
                "           | (have _hlt := lenBV.isLt\n",
                "              have _hua : Machine.IntKind.u64.usualArith Machine.IntKind.i32 = .u64 := rfl\n",
                "              simp [_hua, C99.Sem.cmpOrd, Machine.IntKind.signed, Machine.IntKind.bits, Nat.mod_eq_of_lt _hlt] at _hbr\n",
                "              first\n",
                "              | simp [_hz] at _hbr\n",
                "              | (have _hpos : 0 < lenBV.toNat := Nat.pos_of_ne_zero _hz; simp [_hpos] at _hbr))\n",
                "       exact OptUninitSlice.to_optBytesSliceRW_zero _hn0 List.length_replicate)"
            )
        } else {
            concat!(
                "  refine WP.call_memset_pcm hMemset rfl (by pcm_cast) (by pcm_get_st) ?_\n",
                "  intro _m' _os' _hcanDst _hSt\n",
                "  pcm_steps"
            )
        };

        let body_code = format!(
            "{}theorem {} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}
    {{n : Nat}}
{} :
    PCMBodyValid prog cfg ext n \"{}\" {} {} := by
  pcm_enter
  rcases _g with ⟨{}⟩
  dsimp only at _hSt hk
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
{}
  pcm_steps
{}",
            hb_prefix(a, &fn_rec.body_src, 1),
            body_thm,
            hyps.join("\n"),
            fn_rec.name,
            sym,
            spec_name,
            rcases_pat,
            subst_lines,
            tail_proof
        );

        return Some(GeneratedSpec {
            canonical_id: cf.id,
            fn_name: fn_rec.name.clone(),
            canonical_name: cf.canonical_name.clone(),
            tier: a.tier,
            wave: a.wave,
            scc_id: a.scc_id,
            pattern: "c2_memcpy_memset_wrapper_pcm".to_string(),
            is_provable: true,
            tactic_name: "pcm_auto_wrapper".to_string(),
            spec_name,
            body_thm,
            fnvalid_thm,
            spec_code,
            body_code,
            fnvalid_code: String::new(),
            notes: vec![format!(
                "C2 `memset` wrapper (`{}`, `{}`) via `pcmMemsetSpec`",
                fn_rec.params[dst_i].name, fn_rec.params[len_i].name
            )],
            callee_cids: Vec::new(),
            contract: Some(ContractSummary::MemsetWrapper {
                dst_param_idx: dst_i,
                dst_param_name: fn_rec.params[dst_i].name.clone(),
                val_param_idx: val_i,
                len_param_idx: len_i,
                len_param_name: fn_rec.params[len_i].name.clone(),
                ret: if is_void {
                    ReturnContractKind::Void
                } else {
                    ReturnContractKind::SameAsParam(dst_i)
                },
            }),
        });
    }

    None
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum FwdArg {
    Param(usize),
    IntLit(i64),
    Null,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FwdFallback {
    Void,
    ScalarConst,
    Null,
    StrLit,
}

#[derive(Debug, Clone)]
enum ForwardShape {
    Direct {
        call_args: Vec<FwdArg>,
    },
    NullGuarded {
        ptr_param_idx: usize,
        call_args: Vec<FwdArg>,
        fallback: FwdFallback,
    },
    ScalarGuarded {
        fallback: FwdFallback,
    },
}

fn is_safe_scalar_guard_cond(
    src: &str,
    cond: &[Token],
    params: &[super::parser::ParamInfo],
    decls: &LibraryDecls,
) -> bool {
    if cond.is_empty() {
        return false;
    }
    let mut has_param = false;
    for t in cond {
        match t.kind {
            TokKind::LParen
            | TokKind::RParen
            | TokKind::Bang
            | TokKind::EqEq
            | TokKind::BangEq
            | TokKind::Lt
            | TokKind::LtEq
            | TokKind::Gt
            | TokKind::GtEq
            | TokKind::AmpAmp
            | TokKind::PipePipe
            | TokKind::Amp
            | TokKind::Pipe
            | TokKind::Caret
            | TokKind::Number => {}
            TokKind::Ident => {
                let nm = t.text(src);
                if let Some(p) = params.iter().find(|p| p.name == nm) {
                    if p.is_ptr {
                        return false;
                    }
                    has_param = true;
                } else if decls.enum_consts.contains_key(nm) {
                    // safe enum constant
                } else {
                    return false;
                }
            }
            _ => return false,
        }
    }
    has_param
}

fn unwrap_inner_contract(c: &ContractSummary) -> &ContractSummary {
    match c {
        ContractSummary::ForwardWrapper { inner, .. } => unwrap_inner_contract(inner),
        other => other,
    }
}

/// Pattern 4: C2 bottom-up forwarding wrapper calling a single Wave `< k` provable callee.
fn try_synth_pcm_c2_forward(
    cf: &CanonicalFn,
    a: &FnAnalysis,
    lib: &DedupLibrary,
    body_toks: &[Token],
    ehyps: &[String],
    prev_specs: &HashMap<usize, GeneratedSpec>,
) -> Option<GeneratedSpec> {
    let fn_rec = &cf.rep;
    let decls = &lib.decls;
    if a.internal_call_ids.len() != 1
        || !a.external_calls.is_empty()
        || !a.features.uses_globals.is_empty()
        || a.features.has_ptr_deref
        || a.features.has_ptr_write
        || a.features.loop_count > 0
        || !is_all_params_scalar_or_ptr(&fn_rec.params, decls, cf.rep_tu_idx)
    {
        return None;
    }

    let callee_cid = a.internal_call_ids[0];
    let callee_spec = prev_specs.get(&callee_cid)?;
    if !callee_spec.is_provable || callee_spec.wave >= a.wave {
        return None;
    }
    let callee_contract = callee_spec.contract.as_ref()?;
    let callee_cf = &lib.canonical_fns[callee_cid];
    let callee_name = callee_cf.rep.name.as_str();
    let callee_sym = format!("{}_fn_{}", callee_cf.rep.tu_name, callee_cf.rep.name);

    let is_void = fn_rec.ret_type.trim() == "void";
    let is_ptr_ret = is_ptr_return_type(&fn_rec.ret_type, decls, cf.rep_tu_idx);

    let mut stmts = parse_c2_block(&fn_rec.body_src, body_toks)?;
    if is_void {
        while matches!(stmts.last(), Some(C2Stmt::Return(None))) {
            stmts.pop();
        }
    }

    let parse_fwd_arg = |arg_toks: &[Token]| -> Option<FwdArg> {
        if is_null_expr_tokens(&fn_rec.body_src, arg_toks) {
            return Some(FwdArg::Null);
        }
        let s = strip_parens_and_casts(&fn_rec.body_src, arg_toks);
        if s.len() == 1 && s[0].kind == TokKind::Ident {
            let nm = s[0].text(&fn_rec.body_src);
            if let Some(idx) = fn_rec.params.iter().position(|p| p.name == nm) {
                return Some(FwdArg::Param(idx));
            }
            if let Some(&v) = decls.enum_consts.get(nm) {
                return Some(FwdArg::IntLit(v));
            }
        }
        if s.len() == 1 && s[0].kind == TokKind::Number {
            return parse_c_int_literal(s[0].text(&fn_rec.body_src)).map(FwdArg::IntLit);
        }
        if s.len() == 2 && s[0].kind == TokKind::Minus && s[1].kind == TokKind::Number {
            return parse_c_int_literal(s[1].text(&fn_rec.body_src)).map(|v| FwdArg::IntLit(-v));
        }
        None
    };

    let parse_callee_call = |expr: &[Token]| -> Option<Vec<FwdArg>> {
        let (cname, args) = parse_call_tokens(&fn_rec.body_src, expr)?;
        if cname != callee_name || args.len() != callee_cf.rep.params.len() {
            return None;
        }
        let mut out = Vec::with_capacity(args.len());
        for a_toks in args {
            out.push(parse_fwd_arg(a_toks)?);
        }
        Some(out)
    };

    let parse_fallback_expr = |expr: &[Token]| -> Option<FwdFallback> {
        if is_null_expr_tokens(&fn_rec.body_src, expr) {
            return Some(FwdFallback::Null);
        }
        if is_string_literal_expr(&fn_rec.body_src, expr, decls) {
            return Some(FwdFallback::StrLit);
        }
        let s = strip_parens_and_casts(&fn_rec.body_src, expr);
        if s.len() == 1 && s[0].kind == TokKind::Number && parse_c_int_literal(s[0].text(&fn_rec.body_src)).is_some() {
            return Some(FwdFallback::ScalarConst);
        }
        if s.len() == 2 && s[0].kind == TokKind::Minus && s[1].kind == TokKind::Number && parse_c_int_literal(s[1].text(&fn_rec.body_src)).is_some() {
            return Some(FwdFallback::ScalarConst);
        }
        if s.len() == 1 && s[0].kind == TokKind::Ident && decls.enum_consts.contains_key(s[0].text(&fn_rec.body_src)) {
            return Some(FwdFallback::ScalarConst);
        }
        None
    };

    let parse_fallback_stmt = |stmt: &C2Stmt| -> Option<FwdFallback> {
        match stmt {
            C2Stmt::Return(None) if is_void => Some(FwdFallback::Void),
            C2Stmt::Return(Some(e)) if !is_void => parse_fallback_expr(e),
            _ => None,
        }
    };

    let find_null_guard_param = |cond: &[Token], expected_nonnull: bool| -> Option<usize> {
        for (idx, p) in fn_rec.params.iter().enumerate() {
            if p.is_ptr
                && parse_null_check_cond(&fn_rec.body_src, cond, &p.name) == Some(expected_nonnull)
            {
                return Some(idx);
            }
        }
        None
    };

    let shape = match stmts.as_slice() {
        [C2Stmt::Expr(e)] if is_void => ForwardShape::Direct {
            call_args: parse_callee_call(e)?,
        },
        [C2Stmt::Return(Some(e))] if !is_void => {
            if let Some(call_args) = parse_callee_call(e) {
                ForwardShape::Direct { call_args }
            } else {
                let s = strip_parens_and_casts(&fn_rec.body_src, e);
                let (t_br, e_br) = split_top_level_ternary(s)?;
                let q_pos = s.iter().position(|t| t.kind == TokKind::Question)?;
                let cond = &s[..q_pos];
                if let Some(call_args) = parse_callee_call(t_br) {
                    let fb = parse_fallback_expr(e_br)?;
                    let p_idx = find_null_guard_param(cond, true)?;
                    ForwardShape::NullGuarded {
                        ptr_param_idx: p_idx,
                        call_args,
                        fallback: fb,
                    }
                } else if let Some(call_args) = parse_callee_call(e_br) {
                    let fb = parse_fallback_expr(t_br)?;
                    let p_idx = find_null_guard_param(cond, false)?;
                    ForwardShape::NullGuarded {
                        ptr_param_idx: p_idx,
                        call_args,
                        fallback: fb,
                    }
                } else {
                    return None;
                }
            }
        }
        [C2Stmt::If {
            cond,
            then_body,
            else_body: None,
        }] if is_void && then_body.len() == 1 => {
            if let C2Stmt::Expr(e) = &then_body[0] {
                let call_args = parse_callee_call(e)?;
                let p_idx = find_null_guard_param(cond, true)?;
                ForwardShape::NullGuarded {
                    ptr_param_idx: p_idx,
                    call_args,
                    fallback: FwdFallback::Void,
                }
            } else {
                return None;
            }
        }
        [C2Stmt::If {
            cond,
            then_body,
            else_body: None,
        }, s1]
            if then_body.len() == 1 =>
        {
            if let Some(fb) = parse_fallback_stmt(&then_body[0]) {
                let call_args = match s1 {
                    C2Stmt::Expr(e) if is_void => parse_callee_call(e)?,
                    C2Stmt::Return(Some(e)) if !is_void => parse_callee_call(e)?,
                    _ => return None,
                };
                if let Some(p_idx) = find_null_guard_param(cond, false) {
                    ForwardShape::NullGuarded {
                        ptr_param_idx: p_idx,
                        call_args,
                        fallback: fb,
                    }
                } else if is_safe_scalar_guard_cond(&fn_rec.body_src, cond, &fn_rec.params, decls) {
                    let _ = call_args;
                    ForwardShape::ScalarGuarded { fallback: fb }
                } else {
                    return None;
                }
            } else if let Some(fb) = parse_fallback_stmt(s1) {
                let call_args = match &then_body[0] {
                    C2Stmt::Expr(e) if is_void => parse_callee_call(e)?,
                    C2Stmt::Return(Some(e)) if !is_void => parse_callee_call(e)?,
                    _ => return None,
                };
                if let Some(p_idx) = find_null_guard_param(cond, true) {
                    ForwardShape::NullGuarded {
                        ptr_param_idx: p_idx,
                        call_args,
                        fallback: fb,
                    }
                } else if is_safe_scalar_guard_cond(&fn_rec.body_src, cond, &fn_rec.params, decls) {
                    let _ = call_args;
                    ForwardShape::ScalarGuarded { fallback: fb }
                } else {
                    return None;
                }
            } else {
                return None;
            }
        }
        [C2Stmt::If {
            cond,
            then_body,
            else_body: Some(eb),
        }] if then_body.len() == 1 && eb.len() == 1 => {
            if let Some(fb) = parse_fallback_stmt(&then_body[0]) {
                let call_args = match &eb[0] {
                    C2Stmt::Expr(e) if is_void => parse_callee_call(e)?,
                    C2Stmt::Return(Some(e)) if !is_void => parse_callee_call(e)?,
                    _ => return None,
                };
                if let Some(p_idx) = find_null_guard_param(cond, false) {
                    ForwardShape::NullGuarded {
                        ptr_param_idx: p_idx,
                        call_args,
                        fallback: fb,
                    }
                } else if is_safe_scalar_guard_cond(&fn_rec.body_src, cond, &fn_rec.params, decls) {
                    let _ = call_args;
                    ForwardShape::ScalarGuarded { fallback: fb }
                } else {
                    return None;
                }
            } else if let Some(fb) = parse_fallback_stmt(&eb[0]) {
                let call_args = match &then_body[0] {
                    C2Stmt::Expr(e) if is_void => parse_callee_call(e)?,
                    C2Stmt::Return(Some(e)) if !is_void => parse_callee_call(e)?,
                    _ => return None,
                };
                if let Some(p_idx) = find_null_guard_param(cond, true) {
                    ForwardShape::NullGuarded {
                        ptr_param_idx: p_idx,
                        call_args,
                        fallback: fb,
                    }
                } else if is_safe_scalar_guard_cond(&fn_rec.body_src, cond, &fn_rec.params, decls) {
                    let _ = call_args;
                    ForwardShape::ScalarGuarded { fallback: fb }
                } else {
                    return None;
                }
            } else {
                return None;
            }
        }
        _ => return None,
    };

    let sym = format!("{}_fn_{}", fn_rec.tu_name, fn_rec.name);
    let ident = sanitize_ident(&fn_rec.name);
    let spec_name = format!("{}AutoSpec", ident);
    let body_thm = format!("{}_auto_body", ident);
    let fnvalid_thm = format!("{}_auto_fnValid", ident);
    let callee_id = sanitize_ident(callee_name);

    let coerce_tac = if callee_cf.rep.params.is_empty() {
        "coerceCallArgs_nil".to_string()
    } else {
        format!(
            "(by dsimp only [{}, {}, List.map, List.nil_append, List.cons_append]; repeat (apply coerceCallArgs_cons; case hcast => pcm_cast); exact coerceCallArgs_nil)",
            callee_spec.spec_name, callee_sym
        )
    };

    let base_callee = unwrap_inner_contract(callee_contract);

    // ------------------------------------------------------------------
    // Case 4A: Forwarding to a `pemp`-precondition leaf (C0 scalar/void/str/opt_str/null)
    // ------------------------------------------------------------------
    if let ContractSummary::PureLeaf { ret: callee_ret } = base_callee {
        let fallback_opt = match &shape {
            ForwardShape::Direct { .. } => None,
            ForwardShape::NullGuarded { fallback, .. }
            | ForwardShape::ScalarGuarded { fallback, .. } => Some(*fallback),
        };
        let (caller_ret, post_expr, after_call_tac) = if is_void {
            (
                ReturnContractKind::Void,
                "⌜rv = .void⌝".to_string(),
                match callee_ret {
                    ReturnContractKind::CStr => "have _hcanRv := PCMSt.cstrVal_canon _hSt\n       pcm_steps".to_string(),
                    ReturnContractKind::OptCStr => "have _hcanRv := PCMSt.optCstrVal_canon _hSt\n       pcm_steps".to_string(),
                    _ => "have ⟨_, _hSt⟩ := _hSt.elim_pure_left\n       pcm_steps".to_string(),
                },
            )
        } else if is_ptr_ret {
            // Strict M8 non-vacuous pointer return check!
            match (callee_ret, fallback_opt) {
                (ReturnContractKind::CStr, None)
                | (ReturnContractKind::CStr, Some(FwdFallback::StrLit))
                    if is_char_ptr_type(&fn_rec.ret_type) =>
                {
                    (
                        ReturnContractKind::CStr,
                        "pexists fun bs => CStrVal rv Frac.full bs".to_string(),
                        "have _hcanRv := PCMSt.cstrVal_canon _hSt\n       pcm_steps".to_string(),
                    )
                }
                (ReturnContractKind::CStr, Some(FwdFallback::Null))
                | (ReturnContractKind::OptCStr, None)
                | (ReturnContractKind::OptCStr, Some(FwdFallback::Null))
                | (ReturnContractKind::OptCStr, Some(FwdFallback::StrLit))
                    if is_char_ptr_type(&fn_rec.ret_type) =>
                {
                    let canon_line = if *callee_ret == ReturnContractKind::CStr {
                        "have _hcanRv := PCMSt.cstrVal_canon _hSt\n       have _hSt := _hSt.conseq (psep_mono_left (por_inr (P := ⌜_rv = .null⌝)))\n       pcm_steps"
                    } else {
                        "have _hcanRv := PCMSt.optCstrVal_canon _hSt\n       pcm_steps"
                    };
                    (
                        ReturnContractKind::OptCStr,
                        "por ⌜rv = .null⌝ (pexists fun bs => CStrVal rv Frac.full bs)".to_string(),
                        canon_line.to_string(),
                    )
                }
                (ReturnContractKind::NullPtr, None)
                | (ReturnContractKind::NullPtr, Some(FwdFallback::Null)) => (
                    ReturnContractKind::NullPtr,
                    "⌜rv = .null⌝".to_string(),
                    "have ⟨_hnull, _hSt⟩ := _hSt.elim_pure_left\n       subst _hnull\n       pcm_steps".to_string(),
                ),
                _ => return None,
            }
        } else {
            // Non-pointer scalar/bool return; callee must also be scalar/bool
            if !matches!(callee_ret, ReturnContractKind::Scalar | ReturnContractKind::Bool) {
                return None;
            }
            let rk = scalar_ret_contract_kind(&fn_rec.ret_type, decls, cf.rep_tu_idx);
            let extract = "have ⟨_hrc, _hSt⟩ := _hSt.elim_pure_left\n       dsimp only [SepLogic.PCM.PCMRetCanon, C99.Logic.RetCanon, C99.CTy.isVoid, C99.CTy.unqual, C99.Logic.scalarKind?] at _hrc\n       pcm_steps".to_string();
            (rk, format!("⌜PCMRetCanon {}.retTy rv⌝", sym), extract)
        };

        let spec_code = format!(
            "/-- C2 bottom-up forwarding PCM specification for `{}` -> `{}` (`CLASS_2_WRAPPER`). -/
def {} : PCMFnSpec where
  paramTys := {}.params.map (·.ty)
  retTy := {}.retTy
  pre := fun _ _ => pemp
  post := fun _ _ rv => {}",
            fn_rec.name, callee_name, spec_name, sym, sym, post_expr
        );

        let mut hyps = ehyps.to_vec();
        hyps.push(format!(
            "    (_hlook_{} : (prog.fnStatics \"{}\" ++ prog.globalEnv).lookup \"{}\" = none)",
            callee_id, fn_rec.name, callee_name
        ));
        hyps.push(format!(
            "    (_henum_{} : enumConst? prog.tags \"{}\" = none)",
            callee_id, callee_name
        ));
        hyps.push(format!(
            "    (_hproto_{} : prog.fnProtos \"{}\" = some ({}.retTy, {}.params.map (·.ty), false))",
            callee_id, callee_name, callee_sym, callee_sym
        ));
        hyps.push(format!(
            "    (hCallee : PCMFnValid prog cfg ext n \"{}\" {})",
            callee_name, callee_spec.spec_name
        ));

        let call_step_4a = if callee_cf.rep.params.is_empty() {
            format!(
                "(refine WP.call_direct_pcm () hCallee rfl\n         coerceCallArgs_nil\n         (_hSt.conseq (psep_emp_left _).mpr)\n         trivial ?_\n       intro _rv _m' _os' _hSt _hpostOS\n       dsimp only [{}, {}] at _hSt ⊢\n       {})",
                callee_spec.spec_name, callee_sym, after_call_tac
            )
        } else {
            format!(
                "(refine WP.call_args_pcm_ex () hCallee rfl ?hco\n         (fun _ => _hSt.conseq (psep_emp_left _).mpr)\n         (fun _ => trivial) ?_\n       case hco =>\n         dsimp only [{}, {}, List.map, List.nil_append, List.cons_append]\n         repeat (apply coerceCallArgs_ex_cons; case hcast => apply Exists.intro; pcm_cast)\n         exact coerceCallArgs_ex_nil\n       intro _ _rv _m' _os' _hSt _hpostOS\n       dsimp only [{}, {}] at _hSt ⊢\n       {})",
                callee_spec.spec_name, callee_sym, callee_spec.spec_name, callee_sym, after_call_tac
            )
        };

        let body_code = format!(
            "{}theorem {} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}
    {{n : Nat}}
{} :
    PCMBodyValid prog cfg ext n \"{}\" {} {} := by
  pcm_enter
  pcm_steps
  all_goals first
    | {}
    | (refine (psep_emp_left _).mp.trans (ppure_intro ?_); first | exact RetCanon.of_void rfl | (refine RetCanon.of_canon rfl rfl ?_; first | exact rfl | exact trivial | (dsimp only [ofIntCast]; exact rfl)))
    | exact (psep_emp_left _).mp.trans ((ppure_intro rfl).trans por_inl)
    | exact (ppure_intro rfl).trans por_inl
    | (refine (psep_emp_right _).mp.trans ?_; first | exact pexists_intro _ (Entails.refl _) | exact (pexists_intro _ (Entails.refl _)).trans por_inr)
    | exact (pexists_intro _ (Entails.refl _)).trans por_inr
{}",
            hb_prefix(a, &fn_rec.body_src, 1),
            body_thm,
            hyps.join("\n"),
            fn_rec.name,
            sym,
            spec_name,
            call_step_4a,
            pcm_leaf_closer()
        );

        let null_guarded = matches!(shape, ForwardShape::NullGuarded { .. });
        return Some(GeneratedSpec {
            canonical_id: cf.id,
            fn_name: fn_rec.name.clone(),
            canonical_name: cf.canonical_name.clone(),
            tier: a.tier,
            wave: a.wave,
            scc_id: a.scc_id,
            pattern: "c2_forward_pcm".to_string(),
            is_provable: true,
            tactic_name: "pcm_auto_wrapper".to_string(),
            spec_name,
            body_thm,
            fnvalid_thm,
            spec_code,
            body_code,
            fnvalid_code: String::new(),
            notes: vec![format!(
                "bottom-up C2 forwarder to Wave {} callee `{}`",
                callee_spec.wave, callee_name
            )],
            callee_cids: vec![callee_cid],
            contract: Some(ContractSummary::ForwardWrapper {
                callee_cid,
                callee_name: callee_name.to_string(),
                null_guarded,
                inner: Box::new(ContractSummary::PureLeaf { ret: caller_ret }),
            }),
        });
    }

    // ------------------------------------------------------------------
    // Case 4B: Forwarding to a 1-arg `c2_free_wrapper_pcm` (`PCMOrNullHeap`)
    // ------------------------------------------------------------------
    if let ContractSummary::FreeWrapper {
        ptr_param_idx: callee_pidx,
        ..
    } = base_callee
    {
        if !is_void || callee_cf.rep.params.len() != 1 || *callee_pidx != 0 {
            return None;
        }
        let (call_args, null_guarded) = match &shape {
            ForwardShape::Direct { call_args } => (call_args, false),
            ForwardShape::NullGuarded {
                ptr_param_idx,
                call_args,
                fallback: FwdFallback::Void,
            } => {
                if call_args.first() != Some(&FwdArg::Param(*ptr_param_idx)) {
                    return None;
                }
                (call_args, true)
            }
            _ => return None,
        };
        let FwdArg::Param(p_idx) = *call_args.first()? else {
            return None;
        };
        if !fn_rec.params[p_idx].is_ptr {
            return None;
        }
        let (arg_eq_expr, subst_lines) = if fn_rec.params.len() == 1 {
            (
                "args = [g.1]".to_string(),
                "  injection heq.symm with harg\n  subst harg".to_string(),
            )
        } else if p_idx == 0 {
            (
                "args[0]? = some g.1".to_string(),
                "  simp only [List.getElem?_cons_zero, Option.some.injEq] at heq\n  subst heq".to_string(),
            )
        } else {
            (
                format!("args[{}]? = some g.1", p_idx),
                "  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at heq\n  subst heq".to_string(),
            )
        };
        let spec_code = format!(
            "/-- C2 bottom-up `free`-forwarder PCM specification for `{}` -> `{}` (`CLASS_2_WRAPPER`). -/
def {} : PCMFnSpec where
  paramTys := {}.params.map (·.ty)
  retTy := {}.retTy
  ghost := Val × BlockId × Nat
  pre := fun g args => ⌜{}⌝ ∗ PCMOrNullHeap g.1 g.2.1 g.2.2
  post := fun _ _ rv => ⌜rv = .void⌝",
            fn_rec.name, callee_name, spec_name, sym, sym, arg_eq_expr
        );
        let mut hyps = ehyps.to_vec();
        hyps.push(format!(
            "    (_hlook_{} : (prog.fnStatics \"{}\" ++ prog.globalEnv).lookup \"{}\" = none)",
            callee_id, fn_rec.name, callee_name
        ));
        hyps.push(format!(
            "    (_henum_{} : enumConst? prog.tags \"{}\" = none)",
            callee_id, callee_name
        ));
        hyps.push(format!(
            "    (_hproto_{} : prog.fnProtos \"{}\" = some ({}.retTy, {}.params.map (·.ty), false))",
            callee_id, callee_name, callee_sym, callee_sym
        ));
        hyps.push(format!(
            "    (hCallee : PCMFnValid prog cfg ext n \"{}\" {})",
            callee_name, callee_spec.spec_name
        ));
        let body_code = format!(
            "{}theorem {} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}
    {{n : Nat}}
{} :
    PCMBodyValid prog cfg ext n \"{}\" {} {} := by
  pcm_enter
  rcases _g with ⟨pV, b, sz⟩
  dsimp only at _hSt hk
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
{}
  pcm_steps
  refine WP.call_args_pcm (_, b, sz) hCallee rfl
    {}
    ((_hSt.intro_pure_left (rfl : [_] = [_])).conseq (by dsimp only [{}]; pcm_frame))
    trivial ?_
  intro _rv _m' _os' _hSt _hpostOS
  dsimp only [{}] at _hSt
  have ⟨_, _hSt⟩ := _hSt.elim_pure_left
  pcm_steps",
            hb_prefix(a, &fn_rec.body_src, 1),
            body_thm,
            hyps.join("\n"),
            fn_rec.name,
            sym,
            spec_name,
            subst_lines,
            coerce_tac,
            callee_spec.spec_name,
            callee_spec.spec_name
        );
        return Some(GeneratedSpec {
            canonical_id: cf.id,
            fn_name: fn_rec.name.clone(),
            canonical_name: cf.canonical_name.clone(),
            tier: a.tier,
            wave: a.wave,
            scc_id: a.scc_id,
            pattern: "c2_forward_pcm".to_string(),
            is_provable: true,
            tactic_name: "pcm_auto_wrapper".to_string(),
            spec_name,
            body_thm,
            fnvalid_thm,
            spec_code,
            body_code,
            fnvalid_code: String::new(),
            notes: vec![format!(
                "bottom-up C2 `free`-forwarder to Wave {} callee `{}`",
                callee_spec.wave, callee_name
            )],
            callee_cids: vec![callee_cid],
            contract: Some(ContractSummary::ForwardWrapper {
                callee_cid,
                callee_name: callee_name.to_string(),
                null_guarded,
                inner: Box::new(ContractSummary::FreeWrapper {
                    ptr_param_idx: p_idx,
                    ptr_param_name: fn_rec.params[p_idx].name.clone(),
                }),
            }),
        });
    }

    // ------------------------------------------------------------------
    // Case 4C: Forwarding to a 1-arg single-field struct getter (`c1_struct_get_pcm` / `c1_null_struct_get_pcm`)
    // ------------------------------------------------------------------
    if let ContractSummary::StructGetter {
        ptr_param_idx: callee_pidx,
        struct_tag,
        is_union,
        fields,
        nullable: callee_nullable,
        ret: callee_ret,
        ..
    } = base_callee
    {
        if fields.len() != 1
            || *callee_pidx != 0
            || callee_cf.rep.params.len() != 1
            || fn_rec.params.len() != 1
            || is_void
        {
            return None;
        }
        let (call_args, caller_null_guarded, fallback_opt) = match &shape {
            ForwardShape::Direct { call_args } => (call_args, false, None),
            ForwardShape::NullGuarded {
                ptr_param_idx,
                call_args,
                fallback,
            } => {
                if *ptr_param_idx != 0 {
                    return None;
                }
                (call_args, true, Some(*fallback))
            }
            ForwardShape::ScalarGuarded { .. } => return None,
        };
        if call_args.as_slice() != [FwdArg::Param(0)] || !fn_rec.params[0].is_ptr {
            return None;
        }
        let (fld_name, fld_cty) = &fields[0];
        let ov = format!("off_{}", sanitize_ident(fld_name));
        let eff_nullable = *callee_nullable || caller_null_guarded;

        // M8 pointer return soundness check
        let (caller_ret, post_pure_expr) = if is_ptr_ret {
            if !matches!(callee_ret, ReturnContractKind::ReadFieldPtr { .. }) {
                return None;
            }
            if eff_nullable {
                if caller_null_guarded && fallback_opt != Some(FwdFallback::Null) {
                    return None;
                }
                (
                    ReturnContractKind::ReadFieldPtr { nullable: true },
                    format!("⌜(rv = .null ∨ rv = g.2.2) ∧ PCMRetCanon {}.retTy rv⌝", sym),
                )
            } else {
                (
                    ReturnContractKind::ReadFieldPtr { nullable: false },
                    format!("⌜rv = v0 ∧ PCMRetCanon {}.retTy rv⌝", sym),
                )
            }
        } else {
            if !matches!(callee_ret, ReturnContractKind::Scalar | ReturnContractKind::Bool) {
                return None;
            }
            (
                scalar_ret_contract_kind(&fn_rec.ret_type, decls, cf.rep_tu_idx),
                format!("⌜PCMRetCanon {}.retTy rv⌝", sym),
            )
        };

        let mut hyps = ehyps.to_vec();
        hyps.push(format!("    {{{} : Nat}}", ov));
        hyps.push(format!(
            "    (_hlook_{} : (prog.fnStatics \"{}\" ++ prog.globalEnv).lookup \"{}\" = none)",
            callee_id, fn_rec.name, callee_name
        ));
        hyps.push(format!(
            "    (_henum_{} : enumConst? prog.tags \"{}\" = none)",
            callee_id, callee_name
        ));
        hyps.push(format!(
            "    (_hproto_{} : prog.fnProtos \"{}\" = some ({}.retTy, {}.params.map (·.ty), false))",
            callee_id, callee_name, callee_sym, callee_sym
        ));
        hyps.push(format!(
            "    (hCallee : PCMFnValid prog cfg ext n \"{}\" ({} prog.tags {}))",
            callee_name, callee_spec.spec_name, ov
        ));

        let (spec_code, body_code) = if eff_nullable {
            let sc = format!(
                "/-- Null-guarded C2 forwarding PCM struct getter for `{}` -> `{}` (`CLASS_2_WRAPPER`). -/
def {} (tags : TypeEnv) ({} : Nat) : PCMFnSpec where
  paramTys := {}.params.map (·.ty)
  retTy := {}.retTy
  ghost := Val × Frac × Val
  pre := fun g args =>
    ⌜args = [g.1]⌝ ∗
    OptStruct g.1 (fun b o => ⌜o + {} < ptrDiffLimit⌝ ∗ PointsTo tags b (o + {}) g.2.1 ({}) g.2.2)
  post := fun g _ rv =>
    {} ∗
    OptStruct g.1 (fun b o => ⌜o + {} < ptrDiffLimit⌝ ∗ PointsTo tags b (o + {}) g.2.1 ({}) g.2.2)",
                fn_rec.name,
                callee_name,
                spec_name,
                ov,
                sym,
                sym,
                ov,
                ov,
                fld_cty,
                post_pure_expr,
                ov,
                ov,
                fld_cty
            );
            let bc = if *callee_nullable {
                format!(
                    "{}theorem {} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}
    {{n : Nat}}
{} :
    PCMBodyValid prog cfg ext n \"{}\" {} ({} prog.tags {}) := by
  pcm_enter
  rcases _g with ⟨pV, q, hv⟩
  dsimp only at _hSt hk
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq.symm with harg; subst harg
  pcm_steps
  refine WP.call_args_pcm (_, q, hv) hCallee rfl
    {}
    ((_hSt.intro_pure_left (rfl : [_] = [_])).conseq (by dsimp only [{}]; pcm_frame))
    trivial ?_
  intro _rv _m' _os' _hSt _hpostOS
  dsimp only [{}, {}] at _hSt ⊢
  have ⟨_hrc, _hSt⟩ := _hSt.elim_pure_left
  dsimp only [SepLogic.PCM.PCMRetCanon, C99.Logic.RetCanon, C99.CTy.isVoid, C99.CTy.unqual, C99.Logic.scalarKind?] at _hrc
  pcm_steps
{}",
                    hb_prefix(a, &fn_rec.body_src, 1),
                    body_thm,
                    hyps.join("\n"),
                    fn_rec.name,
                    sym,
                    spec_name,
                    ov,
                    coerce_tac,
                    callee_spec.spec_name,
                    callee_spec.spec_name,
                    callee_sym,
                    pcm_accessor_closer()
                )
            } else {
                // Caller adds null guard on top of non-null callee `c1_struct_get_pcm`!
                format!(
                    "{}theorem {} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}
    {{n : Nat}}
{} :
    PCMBodyValid prog cfg ext n \"{}\" {} ({} prog.tags {}) := by
  pcm_enter
  rcases _g with ⟨pV, q, hv⟩
  dsimp only at _hSt hk
  have ⟨heq, _hSt⟩ := _hSt.elim_pure_sep_right
  injection heq.symm with harg; subst harg
  pcm_steps
  obtain ⟨o, rfl, ho, _hSt⟩ := PCMSt.elim_optStruct_ptr (_hSt.conseq (by pcm_frame))
  have ⟨_hlim, _hSt⟩ := (_hSt.conseq (psep_assoc _ _ _).mp).elim_pure_left
  refine WP.call_args_pcm (_bp, o, q, hv) hCallee rfl
    {}
    ((_hSt.intro_pure_left (⟨rfl, _hlim⟩ : [Val.ptr _bp (Int64.ofInt (o : Int))].head? = some (Val.ptr _bp (Int64.ofInt (o : Int))) ∧ o + {} < ptrDiffLimit)).conseq (by dsimp only [{}]; pcm_frame))
    trivial ?_
  intro _rv _m' _os' _hSt _hpostOS
  dsimp only [{}, {}] at _hSt ⊢
  have ⟨_hrc, _hSt⟩ := (_hSt.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have ⟨_, _hSt⟩ := (_hSt.conseq ((psep_comm _ _).mp.trans (psep_assoc _ _ _).mp)).elim_pure_left
  dsimp only [SepLogic.PCM.PCMRetCanon, C99.Logic.RetCanon, C99.CTy.isVoid, C99.CTy.unqual, C99.Logic.scalarKind?] at _hrc
  pcm_steps
  refine (psep_pure_intro_left _hlim (Entails.refl _)).trans (OptStruct.intro_ptr (body := fun b o => ⌜o + {} < ptrDiffLimit⌝ ∗ PointsTo prog.tags b (o + {}) q ({}) hv) ho)",
                    hb_prefix(a, &fn_rec.body_src, 1),
                    body_thm,
                    hyps.join("\n"),
                    fn_rec.name,
                    sym,
                    spec_name,
                    ov,
                    coerce_tac,
                    ov,
                    callee_spec.spec_name,
                    callee_spec.spec_name,
                    callee_sym,
                    ov,
                    ov,
                    fld_cty
                )
            };
            (sc, bc)
        } else {
            let sc = format!(
                "/-- C2 forwarding PCM struct getter for `{}` -> `{}` (`CLASS_2_WRAPPER`). -/
def {} (tags : TypeEnv) ({} : Nat) : PCMFnSpec where
  paramTys := {}.params.map (·.ty)
  retTy := {}.retTy
  ghost := BlockId × Nat × Frac × Val
  pre := fun g args =>
    let (b, o, q, v0) := g
    ⌜args.head? = some (.ptr b (Int64.ofInt (o : Int))) ∧ o + {} < ptrDiffLimit⌝ ∗
    PointsTo tags b (o + {}) q ({}) v0
  post := fun g _ rv =>
    let (b, o, q, v0) := g
    {} ∗
    PointsTo tags b (o + {}) q ({}) v0",
                fn_rec.name,
                callee_name,
                spec_name,
                ov,
                sym,
                sym,
                ov,
                ov,
                fld_cty,
                post_pure_expr,
                ov,
                fld_cty
            );
            let bc = format!(
                "{}theorem {} {{prog : Prog}} {{cfg : PointerConfig}} {{ext : ExtHandler}}
    {{n : Nat}}
{} :
    PCMBodyValid prog cfg ext n \"{}\" {} ({} prog.tags {}) := by
  pcm_enter
  rcases _g with ⟨b, o, q, v0⟩
  have ⟨⟨heq, _hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  simp only [List.head?_cons, Option.some.injEq] at heq
  subst heq
  pcm_steps
  refine WP.call_args_pcm (b, o, q, v0) hCallee rfl
    {}
    ((_hSt.intro_pure_left (⟨rfl, _hlim⟩ : [Val.ptr b (Int64.ofInt (o : Int))].head? = some (Val.ptr b (Int64.ofInt (o : Int))) ∧ o + {} < ptrDiffLimit)).conseq (by dsimp only [{}]; pcm_frame))
    trivial ?_
  intro _rv _m' _os' _hSt _hpostOS
  dsimp only [{}, {}] at _hSt ⊢
  have ⟨_hrc, _hSt⟩ := _hSt.elim_pure_left
  dsimp only [SepLogic.PCM.PCMRetCanon, C99.Logic.RetCanon, C99.CTy.isVoid, C99.CTy.unqual, C99.Logic.scalarKind?] at _hrc
  pcm_steps
{}",
                hb_prefix(a, &fn_rec.body_src, 1),
                body_thm,
                hyps.join("\n"),
                fn_rec.name,
                sym,
                spec_name,
                ov,
                coerce_tac,
                ov,
                callee_spec.spec_name,
                callee_spec.spec_name,
                callee_sym,
                pcm_accessor_closer()
            );
            (sc, bc)
        };

        return Some(GeneratedSpec {
            canonical_id: cf.id,
            fn_name: fn_rec.name.clone(),
            canonical_name: cf.canonical_name.clone(),
            tier: a.tier,
            wave: a.wave,
            scc_id: a.scc_id,
            pattern: "c2_forward_pcm".to_string(),
            is_provable: true,
            tactic_name: "pcm_auto_wrapper".to_string(),
            spec_name,
            body_thm,
            fnvalid_thm,
            spec_code,
            body_code,
            fnvalid_code: String::new(),
            notes: vec![format!(
                "bottom-up C2 struct-getter forwarder to Wave {} callee `{}`",
                callee_spec.wave, callee_name
            )],
            callee_cids: vec![callee_cid],
            contract: Some(ContractSummary::ForwardWrapper {
                callee_cid,
                callee_name: callee_name.to_string(),
                null_guarded: caller_null_guarded,
                inner: Box::new(ContractSummary::StructGetter {
                    ptr_param_idx: 0,
                    ptr_param_name: fn_rec.params[0].name.clone(),
                    struct_tag: struct_tag.clone(),
                    is_union: *is_union,
                    fields: fields.clone(),
                    nullable: eff_nullable,
                    ret: caller_ret,
                }),
            }),
        });
    }

    None
}

// ---------------------------------------------------------------------------
// Lean 4 Module Rendering & Wave-Ordered Parallel Synthesis Driver
// ---------------------------------------------------------------------------

fn unit_stem(path: &Path) -> String {
    let fname = path.file_name().and_then(|s| s.to_str()).unwrap_or("unit");
    fname
        .strip_suffix(".c.lean")
        .or_else(|| fname.strip_suffix(".lean"))
        .unwrap_or(fname)
        .to_string()
}

pub fn render_standalone_fn_lean_with_deps(
    project: &str,
    cf: &CanonicalFn,
    g: &GeneratedSpec,
    lib_opt: Option<&DedupLibrary>,
    all_specs: &[GeneratedSpec],
) -> String {
    let stem = unit_stem(&cf.rep.file);
    let mut imports: BTreeSet<String> = BTreeSet::new();
    imports.insert(cf.rep.lean_module.clone());
    let mut namespaces: BTreeSet<String> = BTreeSet::new();
    if !cf.rep.namespace.is_empty() {
        namespaces.insert(cf.rep.namespace.clone());
    }
    let mut dep_spec_codes: Vec<String> = Vec::new();
    if let Some(lib) = lib_opt {
        for &cid in &g.callee_cids {
            if let (Some(dep_cf), Some(dep_sp)) = (lib.canonical_fns.get(cid), all_specs.get(cid)) {
                imports.insert(dep_cf.rep.lean_module.clone());
                if !dep_cf.rep.namespace.is_empty() {
                    namespaces.insert(dep_cf.rep.namespace.clone());
                }
                dep_spec_codes.push(dep_sp.spec_code.clone());
            }
        }
    }
    let ns_open = if namespaces.is_empty() {
        String::new()
    } else {
        format!(" {}", namespaces.into_iter().collect::<Vec<_>>().join(" "))
    };
    let ns_name = format!(
        "{}.Proof.AutoPCM.{}.Fn_{}",
        sanitize_ident(project),
        sanitize_ident(&stem),
        sanitize_ident(&cf.canonical_name)
    );

    let mut out = String::with_capacity(2048);
    for imp in imports {
        out.push_str(&format!("import {}\n", imp));
    }
    out.push_str("import SepLogic.PCM\n\n");
    out.push_str(&format!(
        "/-!\n# Auto-Synthesized `SepLogic.PCM` Proof for `{}`\n
- Generated by `tools/proof-driver synth --engine pcm`
- Tier: `{}` (`{}`), Wave: {}, Pattern: `{}`
- Zero `sorry`, zero custom `axiom`, `-DwarningAsError=true` clean.\n-/\n\n",
        cf.rep.name,
        g.tier.full_name(),
        g.tier.short_name(),
        g.wave,
        g.pattern
    ));
    out.push_str(&format!("namespace {}\n\n", ns_name));
    out.push_str(&format!(
        "open C99 Machine C99.Sem C99.Logic SepLogic.PCM{}\n\n",
        ns_open
    ));
    for dep_sc in dep_spec_codes {
        out.push_str(&dep_sc);
        out.push_str("\n\n");
    }
    out.push_str(&g.spec_code);
    out.push_str("\n\n");
    if !g.body_code.is_empty() {
        out.push_str(&g.body_code);
        out.push_str("\n\n");
    }
    if !g.fnvalid_code.is_empty() {
        out.push_str(&g.fnvalid_code);
        out.push_str("\n\n");
    }
    out.push_str(&format!("end {}\n", ns_name));
    out
}

fn render_unit_lean_with_deps(
    project: &str,
    lean_module: &str,
    namespace: &str,
    stem: &str,
    specs: &[&GeneratedSpec],
    extra_imports: &[String],
    extra_namespaces: &[String],
    extra_dep_spec_codes: &[String],
) -> String {
    let mut ns_set: BTreeSet<String> = BTreeSet::new();
    if !namespace.is_empty() {
        ns_set.insert(namespace.to_string());
    }
    for ns in extra_namespaces {
        if !ns.is_empty() {
            ns_set.insert(ns.clone());
        }
    }
    let ns_open = if ns_set.is_empty() {
        String::new()
    } else {
        format!(" {}", ns_set.into_iter().collect::<Vec<_>>().join(" "))
    };
    let ns_name = format!(
        "{}.Proof.AutoPCM.{}",
        sanitize_ident(project),
        sanitize_ident(stem)
    );
    let provable_cnt = specs.iter().filter(|s| s.is_provable).count();

    let mut imp_set: BTreeSet<String> = BTreeSet::new();
    imp_set.insert(lean_module.to_string());
    for imp in extra_imports {
        imp_set.insert(imp.clone());
    }

    let mut out = String::with_capacity(4096);
    for imp in imp_set {
        out.push_str(&format!("import {}\n", imp));
    }
    out.push_str("import SepLogic.PCM\n\n");
    out.push_str(&format!(
        "/-!\n# Auto-Synthesized `SepLogic.PCM` Proof Module for `{}.c`\n
- Generated by `tools/proof-driver synth --engine pcm`
- Auto-synthesized C0/C1/C2 functions: {}\n-/\n\n",
        stem, provable_cnt
    ));
    out.push_str(&format!("namespace {}\n\n", ns_name));
    out.push_str(&format!(
        "open C99 Machine C99.Sem C99.Logic SepLogic.PCM{}\n\n",
        ns_open
    ));
    for dep_sc in extra_dep_spec_codes {
        out.push_str(dep_sc);
        out.push_str("\n\n");
    }
    for g in specs {
        if g.is_provable {
            out.push_str(&g.spec_code);
            out.push_str("\n\n");
            if !g.body_code.is_empty() {
                out.push_str(&g.body_code);
                out.push_str("\n\n");
            }
            if !g.fnvalid_code.is_empty() {
                out.push_str(&g.fnvalid_code);
                out.push_str("\n\n");
            }
        }
    }
    out.push_str(&format!("end {}\n", ns_name));
    out
}

/// Synthesize all `SepLogic.PCM` specs in ascending topological wave order (`Wave 0, 1, 2, ...`),
/// parallelizing within each wave so C2 forwarders in Wave `k` see all provable Wave `< k` callees.
pub fn synthesize_all_specs(
    lib: &DedupLibrary,
    analyses: &[FnAnalysis],
    threads: usize,
) -> Vec<GeneratedSpec> {
    let total = lib.canonical_fns.len();
    if total == 0 {
        return Vec::new();
    }

    let mut by_wave: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (cid, a) in analyses.iter().enumerate() {
        by_wave.entry(a.wave).or_default().push(cid);
    }

    let mut results: Vec<Option<GeneratedSpec>> = vec![None; total];
    let mut completed: HashMap<usize, GeneratedSpec> = HashMap::new();

    for (_wave, cids) in by_wave {
        let wave_len = cids.len();
        let worker_count = threads.max(1).min(wave_len);
        let wave_specs: Vec<(usize, GeneratedSpec)> = if worker_count == 1 || wave_len < 64 {
            cids.iter()
                .map(|&cid| {
                    let sp = synthesize_pcm_spec_with_callees(
                        &lib.canonical_fns[cid],
                        &analyses[cid],
                        lib,
                        &completed,
                    );
                    (cid, sp)
                })
                .collect()
        } else {
            let next_idx = Mutex::new(0usize);
            let slots: Vec<Mutex<Option<(usize, GeneratedSpec)>>> =
                (0..wave_len).map(|_| Mutex::new(None)).collect();
            let completed_ref = &completed;
            let cids_ref = &cids;
            thread::scope(|s| {
                for _ in 0..worker_count {
                    let next_idx = &next_idx;
                    let slots = &slots;
                    s.spawn(move || loop {
                        let start = {
                            let mut g = next_idx.lock().unwrap();
                            if *g >= wave_len {
                                break;
                            }
                            let cur = *g;
                            *g = (cur + 32).min(wave_len);
                            cur
                        };
                        let end = (start + 32).min(wave_len);
                        for pos in start..end {
                            let cid = cids_ref[pos];
                            let sp = synthesize_pcm_spec_with_callees(
                                &lib.canonical_fns[cid],
                                &analyses[cid],
                                lib,
                                completed_ref,
                            );
                            *slots[pos].lock().unwrap() = Some((cid, sp));
                        }
                    });
                }
            });
            slots
                .into_iter()
                .map(|sl| sl.into_inner().unwrap().unwrap())
                .collect()
        };

        for (cid, sp) in wave_specs {
            if sp.is_provable {
                completed.insert(cid, sp.clone());
            }
            results[cid] = Some(sp);
        }
    }

    results.into_iter().map(Option::unwrap).collect()
}

/// Synthesize all supported `SepLogic.PCM` proofs for a library in wave-ordered parallel batches,
/// write `.lean` files and `manifest.json`, and return a structured report.
pub fn synthesize_library(
    lib: &DedupLibrary,
    analyses: &[FnAnalysis],
    out_dir: &Path,
    mode: SynthMode,
    threads: usize,
) -> Result<SynthLibraryReport, String> {
    fs::create_dir_all(out_dir)
        .map_err(|e| format!("failed to create synth output dir {}: {}", out_dir.display(), e))?;

    let total = lib.canonical_fns.len();
    let specs = synthesize_all_specs(lib, analyses, threads);

    // Prepare file writes
    let mut write_jobs: Vec<(PathBuf, String)> = Vec::new();
    let mut gen_file_for_cid: HashMap<usize, String> = HashMap::new();
    let mut generated_files = Vec::new();

    match mode {
        SynthMode::PerFn => {
            let mut used_filenames: BTreeSet<String> = BTreeSet::new();
            for (i, sp) in specs.iter().enumerate() {
                if !sp.is_provable {
                    continue;
                }
                let cf = &lib.canonical_fns[i];
                let stem = sanitize_ident(&unit_stem(&cf.rep.file));
                let fn_id = sanitize_ident(&cf.canonical_name);
                let mut fname = format!("AutoPCM_{}__{}.lean", stem, fn_id);
                if !used_filenames.insert(fname.clone()) {
                    fname = format!("AutoPCM_{}__{}_id{}.lean", stem, fn_id, cf.id);
                    used_filenames.insert(fname.clone());
                }
                let fpath = out_dir.join(&fname);
                let code = render_standalone_fn_lean_with_deps(
                    &lib.library,
                    cf,
                    sp,
                    Some(lib),
                    &specs,
                );
                gen_file_for_cid.insert(cf.id, fpath.display().to_string());
                generated_files.push(fpath.display().to_string());
                write_jobs.push((fpath, code));
            }
        }
        SynthMode::PerUnit => {
            let mut by_file: BTreeMap<PathBuf, Vec<usize>> = BTreeMap::new();
            for (i, sp) in specs.iter().enumerate() {
                if sp.is_provable {
                    by_file
                        .entry(lib.canonical_fns[i].rep.file.clone())
                        .or_default()
                        .push(i);
                }
            }
            let mut used_filenames: BTreeSet<String> = BTreeSet::new();
            for (src_path, mut cids) in by_file {
                cids.sort_by_key(|&id| (analyses[id].wave, analyses[id].scc_id, lib.canonical_fns[id].rep.start_line));
                let in_unit: BTreeSet<usize> = cids.iter().copied().collect();
                let mut extra_imports = Vec::new();
                let mut extra_namespaces = Vec::new();
                let mut extra_dep_specs = Vec::new();
                let mut seen_ext_deps: BTreeSet<usize> = BTreeSet::new();
                for &id in &cids {
                    for &dep_cid in &specs[id].callee_cids {
                        if !in_unit.contains(&dep_cid) && seen_ext_deps.insert(dep_cid) {
                            let dep_cf = &lib.canonical_fns[dep_cid];
                            extra_imports.push(dep_cf.rep.lean_module.clone());
                            extra_namespaces.push(dep_cf.rep.namespace.clone());
                            extra_dep_specs.push(specs[dep_cid].spec_code.clone());
                        }
                    }
                }
                let first_cf = &lib.canonical_fns[cids[0]];
                let stem = unit_stem(&src_path);
                let mut fname = format!("AutoPCM_{}.lean", sanitize_ident(&stem));
                let mut suffix = 1usize;
                while !used_filenames.insert(fname.clone()) {
                    fname = format!("AutoPCM_{}_{}.lean", sanitize_ident(&stem), suffix);
                    suffix += 1;
                }
                let fpath = out_dir.join(&fname);
                let unit_specs: Vec<&GeneratedSpec> = cids.iter().map(|&id| &specs[id]).collect();
                let code = render_unit_lean_with_deps(
                    &lib.library,
                    &first_cf.rep.lean_module,
                    &first_cf.rep.namespace,
                    &stem,
                    &unit_specs,
                    &extra_imports,
                    &extra_namespaces,
                    &extra_dep_specs,
                );
                for &id in &cids {
                    gen_file_for_cid.insert(id, fpath.display().to_string());
                }
                generated_files.push(fpath.display().to_string());
                write_jobs.push((fpath, code));
            }
        }
    }

    // Write Lean files in parallel
    if !write_jobs.is_empty() {
        let wc = threads.max(1).min(write_jobs.len()).min(8);
        if wc == 1 || write_jobs.len() < 16 {
            for (p, content) in &write_jobs {
                fs::write(p, content)
                    .map_err(|e| format!("failed to write {}: {}", p.display(), e))?;
            }
        } else {
            let next = Mutex::new(0usize);
            let err_slot: Mutex<Option<String>> = Mutex::new(None);
            thread::scope(|s| {
                for _ in 0..wc {
                    let next = &next;
                    let err_slot = &err_slot;
                    let jobs_ref = &write_jobs;
                    s.spawn(move || loop {
                        let idx = {
                            let mut g = next.lock().unwrap();
                            if *g >= jobs_ref.len() {
                                break;
                            }
                            let c = *g;
                            *g += 1;
                            c
                        };
                        let (p, content) = &jobs_ref[idx];
                        if let Err(e) = fs::write(p, content) {
                            let mut eg = err_slot.lock().unwrap();
                            if eg.is_none() {
                                *eg = Some(format!("failed to write {}: {}", p.display(), e));
                            }
                            break;
                        }
                    });
                }
            });
            if let Some(e) = err_slot.into_inner().unwrap() {
                return Err(e);
            }
        }
    }

    // Build stats & manifest
    let mut synthesized_by_tier = [0usize; 6];
    let mut patterns: BTreeMap<String, usize> = BTreeMap::new();
    let mut c0_to_c3_fns = 0usize;

    let mut ordered_cids: Vec<usize> = (0..total).collect();
    ordered_cids.sort_by(|&a, &b| {
        analyses[a]
            .wave
            .cmp(&analyses[b].wave)
            .then_with(|| analyses[a].scc_id.cmp(&analyses[b].scc_id))
            .then_with(|| lib.canonical_fns[a].canonical_name.cmp(&lib.canonical_fns[b].canonical_name))
    });

    let mut fn_entries_json = Vec::with_capacity(total);
    for cid in ordered_cids {
        let cf = &lib.canonical_fns[cid];
        let a = &analyses[cid];
        let sp = &specs[cid];
        if !a.tier.is_hard() {
            c0_to_c3_fns += 1;
            *patterns.entry(sp.pattern.clone()).or_insert(0) += 1;
        }
        if sp.is_provable {
            synthesized_by_tier[a.tier as usize] += 1;
        }
        fn_entries_json.push(JsonValue::obj([
            ("canonical_id", JsonValue::usize(sp.canonical_id)),
            ("name", JsonValue::str(&sp.fn_name)),
            ("canonical_name", JsonValue::str(&sp.canonical_name)),
            ("source_file", JsonValue::str(cf.rep.file.display().to_string())),
            ("lean_module", JsonValue::str(&cf.rep.lean_module)),
            ("wave", JsonValue::usize(sp.wave)),
            ("scc_id", JsonValue::usize(sp.scc_id)),
            ("class", JsonValue::str(sp.tier.short_name())),
            ("tier", JsonValue::str(sp.tier.full_name())),
            ("legacy_tier", JsonValue::str(sp.tier.legacy_name())),
            (
                "has_contract",
                JsonValue::Bool(
                    !cf.rep.requires.is_empty()
                        || !cf.rep.modifies.is_empty()
                        || !cf.rep.ensures.is_empty(),
                ),
            ),
            ("pattern", JsonValue::str(&sp.pattern)),
            ("tactic", JsonValue::str(&sp.tactic_name)),
            ("spec_name", JsonValue::str(&sp.spec_name)),
            ("body_thm", JsonValue::str(&sp.body_thm)),
            (
                "fnvalid_thm",
                if sp.fnvalid_thm.is_empty() {
                    JsonValue::Null
                } else {
                    JsonValue::str(&sp.fnvalid_thm)
                },
            ),
            ("is_provable", JsonValue::Bool(sp.is_provable)),
            ("notes", JsonValue::arr(sp.notes.iter().map(JsonValue::str))),
            (
                "generated_file",
                match gen_file_for_cid.get(&cid) {
                    Some(p) => JsonValue::str(p),
                    None => JsonValue::Null,
                },
            ),
        ]));
    }

    let synthesized_total: usize = synthesized_by_tier.iter().sum();
    let manifest_path = out_dir.join("manifest.json");
    let manifest_json = JsonValue::obj([
        ("project", JsonValue::str(&lib.library)),
        ("engine", JsonValue::str("pcm")),
        ("total_unique_functions", JsonValue::usize(total)),
        ("c0_to_c3_functions", JsonValue::usize(c0_to_c3_fns)),
        ("synthesized_total", JsonValue::usize(synthesized_total)),
        ("generated_file_count", JsonValue::usize(generated_files.len())),
        (
            "synthesized_by_tier",
            JsonValue::obj(
                Tier::ALL
                    .iter()
                    .map(|t| (t.short_name(), JsonValue::usize(synthesized_by_tier[*t as usize]))),
            ),
        ),
        (
            "patterns",
            JsonValue::obj(patterns.iter().map(|(k, &v)| (k.as_str(), JsonValue::usize(v)))),
        ),
        ("functions", JsonValue::Array(fn_entries_json)),
    ]);
    fs::write(&manifest_path, to_pretty_string(&manifest_json))
        .map_err(|e| format!("failed to write {}: {}", manifest_path.display(), e))?;

    Ok(SynthLibraryReport {
        library: lib.library.clone(),
        total_unique_fns: total,
        c0_to_c3_fns,
        synthesized_total,
        synthesized_by_tier,
        patterns,
        generated_files,
        manifest_path,
    })
}
