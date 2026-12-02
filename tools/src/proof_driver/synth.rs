//! `SepLogic.PCM.AutoPCM` specification and zero-`sorry` Lean 4 proof synthesizer.
//!
//! Synthesizes standalone `SepLogic.PCM` Lean 4 proof modules for C0 and C1 patterns:
//!   - `c0_leaf_pcm` / `c0_switch_pcm`       : pure scalar/const/void leaves & switches
//!   - `c0_str_leaf_pcm` / `c0_str_switch_pcm`: M8 `CStrVal` string-literal returns (incl. string `c_define_const`)
//!   - `c0_str_opt_leaf_pcm`                 : M8 nullable `por ⌜rv = .null⌝ (∃ bs, CStrVal rv full bs)` returns
//!   - `c0_static_pcm` / `c0_switch_static_pcm`: leaves with function-local static arrays/addresses
//!   - `c1_global_get_pcm` / `c1_global_set_pcm`: read-only global getters & `PointsToRW` mutable global setters
//!   - `c1_struct_get_pcm` / `c1_struct_multi_get_pcm`: M3 arbitrary-offset 1..4-field partial-struct getters
//!   - `c1_null_struct_get_pcm`              : M3+M4 null-guarded `OptStruct` struct getters
//!   - `c1_struct_set_pcm` / `c1_struct_multi_set_pcm`: M3 arbitrary-offset 1..4-field `PointsToRW` struct setters
//!   - `c1_multi_struct_get_pcm`             : M3 arbitrary-offset 2-struct read-only comparators
//!   - `c1_scalar_ptr_get_pcm` / `c1_scalar_ptr_set_pcm`: M3 arbitrary-offset scalar `*p` accessors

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
    }
}

// ---------------------------------------------------------------------------
// Core `SepLogic.PCM` Specification & Proof Synthesizer
// ---------------------------------------------------------------------------

pub fn synthesize_pcm_spec(
    cf: &CanonicalFn,
    a: &FnAnalysis,
    lib: &DedupLibrary,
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
            });
        }
    }

    None
}

// ---------------------------------------------------------------------------
// Lean 4 Module Rendering & Parallel Synthesis Driver
// ---------------------------------------------------------------------------

fn unit_stem(path: &Path) -> String {
    let fname = path.file_name().and_then(|s| s.to_str()).unwrap_or("unit");
    fname
        .strip_suffix(".c.lean")
        .or_else(|| fname.strip_suffix(".lean"))
        .unwrap_or(fname)
        .to_string()
}

pub fn render_standalone_fn_lean(
    project: &str,
    cf: &CanonicalFn,
    g: &GeneratedSpec,
) -> String {
    let stem = unit_stem(&cf.rep.file);
    let ns_open = if cf.rep.namespace.is_empty() {
        String::new()
    } else {
        format!(" {}", cf.rep.namespace)
    };
    let ns_name = format!(
        "{}.Proof.AutoPCM.{}.Fn_{}",
        sanitize_ident(project),
        sanitize_ident(&stem),
        sanitize_ident(&cf.canonical_name)
    );

    let mut out = String::with_capacity(2048);
    out.push_str(&format!("import {}\n", cf.rep.lean_module));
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

pub fn render_unit_lean(
    project: &str,
    lean_module: &str,
    namespace: &str,
    stem: &str,
    specs: &[&GeneratedSpec],
) -> String {
    let ns_open = if namespace.is_empty() {
        String::new()
    } else {
        format!(" {}", namespace)
    };
    let ns_name = format!(
        "{}.Proof.AutoPCM.{}",
        sanitize_ident(project),
        sanitize_ident(stem)
    );
    let provable_cnt = specs.iter().filter(|s| s.is_provable).count();

    let mut out = String::with_capacity(4096);
    out.push_str(&format!("import {}\n", lean_module));
    out.push_str("import SepLogic.PCM\n\n");
    out.push_str(&format!(
        "/-!\n# Auto-Synthesized `SepLogic.PCM` Proof Module for `{}.c`\n
- Generated by `tools/proof-driver synth --engine pcm`
- Auto-synthesized C0/C1 functions: {}\n-/\n\n",
        stem, provable_cnt
    ));
    out.push_str(&format!("namespace {}\n\n", ns_name));
    out.push_str(&format!(
        "open C99 Machine C99.Sem C99.Logic SepLogic.PCM{}\n\n",
        ns_open
    ));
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

/// Synthesize all supported `SepLogic.PCM` proofs for a library in parallel, write `.lean` files
/// and `manifest.json`, and return a structured report.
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
    let specs: Vec<GeneratedSpec> = if total == 0 {
        Vec::new()
    } else {
        let worker_count = threads.max(1).min(total);
        if worker_count == 1 || total < 64 {
            lib.canonical_fns
                .iter()
                .enumerate()
                .map(|(i, cf)| synthesize_pcm_spec(cf, &analyses[i], lib))
                .collect()
        } else {
            let next_idx = Mutex::new(0usize);
            let slots: Vec<Mutex<Option<GeneratedSpec>>> =
                (0..total).map(|_| Mutex::new(None)).collect();
            thread::scope(|s| {
                for _ in 0..worker_count {
                    let next_idx = &next_idx;
                    let slots = &slots;
                    s.spawn(move || loop {
                        let start = {
                            let mut g = next_idx.lock().unwrap();
                            if *g >= total {
                                break;
                            }
                            let cur = *g;
                            *g = (cur + 32).min(total);
                            cur
                        };
                        let end = (start + 32).min(total);
                        for idx in start..end {
                            let sp = synthesize_pcm_spec(
                                &lib.canonical_fns[idx],
                                &analyses[idx],
                                lib,
                            );
                            *slots[idx].lock().unwrap() = Some(sp);
                        }
                    });
                }
            });
            slots
                .into_iter()
                .map(|sl| sl.into_inner().unwrap().unwrap())
                .collect()
        }
    };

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
                let code = render_standalone_fn_lean(&lib.library, cf, sp);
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
                let code = render_unit_lean(
                    &lib.library,
                    &first_cf.rep.lean_module,
                    &first_cf.rep.namespace,
                    &stem,
                    &unit_specs,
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
