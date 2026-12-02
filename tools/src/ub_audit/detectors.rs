//! Category A–F and strict-C17 UB detectors for `oss-proof ub-audit`.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use super::parser::{
    build_var_env, classify_lvalue, collapse_ws, contains_word, extract_idents,
    find_matching_delim, find_word_positions, inside_loop, is_c_keyword, is_c_type_word,
    is_const_int, is_double_ptr_param, is_ident_cont, is_ident_start, is_valid_ident,
    is_zero_literal, line_of_offset, parse_c_int_literal, parse_c_lean_functions,
    parse_raw_c_functions, populate_type_context, preceding_window, snippet_at,
    split_top_level_commas, strip_comments_and_strings, AuditFunction, TypeContext, VarEnv,
};

pub const CATEGORIES: &[&str] = &[
    "CAT_A_SIGNED_OVERFLOW",
    "CAT_B_PTR_OOB_ARITH",
    "CAT_C_ALLOC_SIZE_OVERFLOW",
    "CAT_D_FNPTR_CAST",
    "CAT_E_BOUNDS_CHECK",
    "CAT_F_ERROR_LEAK",
];

pub const STRICT_C17_CATEGORY: &str = "CAT_STRICT_C17";

pub fn severity_rank(sev: &str) -> u8 {
    match sev {
        "HIGH" => 0,
        "MEDIUM" => 1,
        "LOW" => 2,
        _ => 9,
    }
}

const OFFSET_FIELD_NAMES: &[&str] = &[
    "pos", "offset", "off", "len", "length", "size", "cap", "capacity",
    "max", "cur", "count", "num", "total", "nexceptions", "nwildcards",
    "nsuffixes", "nlabels", "avail", "skip", "used", "allocated",
];

const IO_SYSCALL_FNS: &[&str] = &[
    "lseek", "lseek64", "LSEEK", "read", "write", "pread", "pwrite",
    "ftell", "ftello", "ftello64",
];

const ALLOC_CALL_FNS: &[&str] = &["malloc", "calloc", "realloc", "aligned_alloc", "zcalloc"];

const OWNED_ACQUIRE_FNS: &[&str] = &["malloc", "calloc", "strdup", "strndup", "fopen", "fdopen"];

const CLEANUP_FN_SUFFIXES: &[&str] = &[
    "_free", "_close", "_destroy", "_release", "_cleanup", "_del", "_unref",
    "_safefree", "_free_all", "_dealloc", "_dispose", "_delete", "safefree",
];

const CLEANUP_EXACT_FNS: &[&str] = &[
    "free", "fclose", "close", "zcfree", "munmap", "safefree", "zfree", "cfree",
];

const SIGNED_MAX_WORDS: &[&str] = &[
    "INT_MAX", "LONG_MAX", "LLONG_MAX", "SHRT_MAX", "SSIZE_MAX", "PTRDIFF_MAX",
    "OFF_MAX", "GZ_OFF_MAX", "INT32_MAX", "INT64_MAX", "MAX_INT", "MAX_OFF",
];

const SIGNED_MAX_NUMS: &[&str] = &[
    "2147483647",
    "9223372036854775807",
    "0x7fffffff",
    "0x7fffffffffffffff",
];

const ALLOC_MAX_WORDS: &[&str] = &[
    "SIZE_MAX", "INT_MAX", "LONG_MAX", "LLONG_MAX", "SSIZE_MAX", "UINT_MAX", "ULONG_MAX",
];

const ALLOC_MAX_NUMS: &[&str] = &[
    "2147483647",
    "9223372036854775807",
    "18446744073709551615",
    "0x7fffffff",
    "0xffffffff",
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Finding {
    pub severity: String,
    pub category: String,
    pub rule: String,
    pub file: String,
    pub line: usize,
    pub function: String,
    pub message: String,
    pub snippet: String,
    pub suggestion: String,
}

// ---------------------------------------------------------------------------
// Shared Pure-std Scanning Helpers
// ---------------------------------------------------------------------------

/// Scan an lvalue expression `[A-Za-z_][A-Za-z0-9_]*(?:(?:->|\.)[A-Za-z_][A-Za-z0-9_]*)*`
/// starting at `pos` (returns end byte offset).
fn scan_lvalue_chain(text: &str, start: usize) -> Option<usize> {
    let b = text.as_bytes();
    let n = b.len();
    if start >= n || !is_ident_start(b[start]) {
        return None;
    }
    if start > 0 && is_ident_cont(b[start - 1]) {
        return None;
    }
    let mut i = start + 1;
    while i < n && is_ident_cont(b[i]) {
        i += 1;
    }
    loop {
        if i + 2 < n && b[i] == b'-' && b[i + 1] == b'>' && is_ident_start(b[i + 2]) {
            i += 3;
            while i < n && is_ident_cont(b[i]) {
                i += 1;
            }
        } else if i + 1 < n && b[i] == b'.' && is_ident_start(b[i + 1]) {
            i += 2;
            while i < n && is_ident_cont(b[i]) {
                i += 1;
            }
        } else {
            break;
        }
    }
    Some(i)
}

/// Scan backwards from `end` (exclusive) to capture an lvalue chain `a->b.c` or identifier.
fn scan_lvalue_backwards(text: &str, end: usize) -> Option<(usize, &str)> {
    let b = text.as_bytes();
    let mut i = end;
    while i > 0 && b[i - 1].is_ascii_whitespace() {
        i -= 1;
    }
    let lv_end = i;
    if lv_end == 0 || !is_ident_cont(b[lv_end - 1]) {
        return None;
    }
    loop {
        let seg_end = i;
        while i > 0 && is_ident_cont(b[i - 1]) {
            i -= 1;
        }
        if i == seg_end || !is_ident_start(b[i]) {
            return None;
        }
        if i >= 2 && b[i - 2] == b'-' && b[i - 1] == b'>' {
            i -= 2;
            continue;
        }
        if i >= 1 && b[i - 1] == b'.' {
            i -= 1;
            continue;
        }
        break;
    }
    Some((i, &text[i..lv_end]))
}

/// Extract all alphanumeric/underscore word tokens (including hex/dec literals) from `s`.
fn extract_alnum_tokens(s: &str) -> Vec<&str> {
    let b = s.as_bytes();
    let n = b.len();
    let mut out = Vec::new();
    let mut i = 0;
    while i < n {
        if is_ident_cont(b[i]) {
            let st = i;
            i += 1;
            while i < n && is_ident_cont(b[i]) {
                i += 1;
            }
            out.push(&s[st..i]);
        } else {
            i += 1;
        }
    }
    out
}

fn has_signed_max_token(s: &str) -> bool {
    for tok in extract_alnum_tokens(s) {
        let up = tok.to_ascii_uppercase();
        if SIGNED_MAX_WORDS.contains(&up.as_str()) {
            return true;
        }
        let low = tok
            .to_ascii_lowercase()
            .trim_end_matches(['u', 'l'])
            .to_string();
        if SIGNED_MAX_NUMS.contains(&low.as_str()) {
            return true;
        }
    }
    false
}

fn has_alloc_max_guard(s: &str) -> bool {
    for tok in extract_alnum_tokens(s) {
        let up = tok.to_ascii_uppercase();
        if ALLOC_MAX_WORDS.contains(&up.as_str()) {
            return true;
        }
        let low = tok.to_ascii_lowercase();
        let trimmed = low.trim_end_matches(['u', 'l']);
        if ALLOC_MAX_NUMS.contains(&low.as_str()) || ALLOC_MAX_NUMS.contains(&trimmed) {
            return true;
        }
    }
    // Check `(size_t)-1` or `~(size_t)0` with arbitrary whitespace
    let compact: String = s.chars().filter(|c| !c.is_ascii_whitespace()).collect();
    let compact_l = compact.to_ascii_lowercase();
    compact_l.contains("(size_t)-1") || compact_l.contains("~(size_t)0")
}

/// Check if `text` contains `<expr> <op> ...` or `... <op> <expr>` cleanly.
fn contains_lval_cmp_op(text: &str, lval: &str, ops: &[&str], rhs_check: impl Fn(&str) -> bool) -> bool {
    let mut pos = 0;
    let b = text.as_bytes();
    while let Some(rel) = text[pos..].find(lval) {
        let idx = pos + rel;
        let left_ok = idx == 0 || !is_ident_cont(b[idx - 1]);
        let end = idx + lval.len();
        let right_ok = end == b.len() || !is_ident_cont(b[end]);
        if left_ok && right_ok {
            let after = text[end..].trim_start();
            for &op in ops {
                if let Some(rest) = after.strip_prefix(op) {
                    // Ensure `<` doesn't match `<=` or `<<` unless allowed
                    if (op == "<" && (rest.starts_with('=') || rest.starts_with('<')))
                        || (op == ">" && (rest.starts_with('=') || rest.starts_with('>')))
                        || (op == "=" && rest.starts_with('='))
                    {
                        continue;
                    }
                    if rhs_check(rest.trim_start()) {
                        return true;
                    }
                }
            }
        }
        pos = idx + 1;
    }
    false
}

fn contains_lhs_cmp_lval(
    text: &str,
    lhs_check: impl Fn(&str) -> bool,
    ops: &[&str],
    lval: &str,
) -> bool {
    let mut pos = 0;
    let b = text.as_bytes();
    while let Some(rel) = text[pos..].find(lval) {
        let idx = pos + rel;
        let left_ok = idx == 0 || !is_ident_cont(b[idx - 1]);
        let end = idx + lval.len();
        let right_ok = end == b.len() || !is_ident_cont(b[end]);
        if left_ok && right_ok {
            let before = text[..idx].trim_end();
            for &op in ops {
                if let Some(lhs_raw) = before.strip_suffix(op) {
                    if (op == "<" && lhs_raw.ends_with('<'))
                        || (op == ">" && lhs_raw.ends_with('>'))
                        || (op == "=" && lhs_raw.ends_with(['=', '!', '<', '>']))
                    {
                        continue;
                    }
                    if lhs_check(lhs_raw.trim_end()) {
                        return true;
                    }
                }
            }
        }
        pos = idx + 1;
    }
    false
}

fn starts_with_word(s: &str, word: &str) -> bool {
    if let Some(rest) = s.strip_prefix(word) {
        rest.as_bytes()
            .first()
            .map(|&c| !is_ident_cont(c))
            .unwrap_or(true)
    } else {
        false
    }
}

fn ends_with_word(s: &str, word: &str) -> bool {
    if let Some(rest) = s.strip_suffix(word) {
        rest.as_bytes()
            .last()
            .map(|&c| !is_ident_cont(c))
            .unwrap_or(true)
    } else {
        false
    }
}

fn ends_with_upper_max(s: &str) -> bool {
    let b = s.as_bytes();
    let mut i = b.len();
    while i > 0 && (b[i - 1].is_ascii_uppercase() || b[i - 1].is_ascii_digit() || b[i - 1] == b'_')
    {
        i -= 1;
    }
    let tok = &s[i..];
    tok.len() >= 4
        && tok.as_bytes()[0].is_ascii_uppercase()
        && tok.ends_with("MAX")
        && (i == 0 || !is_ident_cont(b[i - 1]))
}

fn starts_with_max_or_big(s: &str) -> bool {
    let b = s.as_bytes();
    let mut i = 0;
    while i < b.len() && is_ident_cont(b[i]) {
        i += 1;
    }
    let tok = &s[..i];
    if tok == "2147483647" || tok == "9223372036854775807" {
        return true;
    }
    tok.len() >= 4
        && tok.as_bytes()[0].is_ascii_uppercase()
        && tok
            .bytes()
            .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == b'_')
        && tok.ends_with("MAX")
}

fn has_signed_guard(window: &str, lval: &str, rhs: &str) -> bool {
    if has_signed_max_token(window) {
        let short = lval
            .rsplit("->")
            .next()
            .unwrap_or(lval)
            .rsplit('.')
            .next()
            .unwrap_or(lval)
            .trim();
        if window.contains(lval.trim())
            || (!short.is_empty() && contains_word(window, short))
        {
            return true;
        }
        let rtrim = rhs.trim();
        if !rtrim.is_empty() && is_valid_ident(rtrim) && contains_word(window, rtrim) {
            return true;
        }
    }
    for helper in [
        "gz_room",
        "safe_add",
        "ckd_add",
        "__builtin_add_overflow",
        "__builtin_mul_overflow",
        "__builtin_sub_overflow",
    ] {
        if contains_word(window, helper) {
            return true;
        }
    }
    // `MAX - lval`
    if contains_lhs_cmp_lval(window, ends_with_upper_max, &["-"], lval.trim()) {
        return true;
    }
    // `lval <op> MAX`
    if contains_lval_cmp_op(
        window,
        lval.trim(),
        &["<=", ">=", "==", "<", ">"],
        starts_with_max_or_big,
    ) {
        return true;
    }
    false
}

fn has_lval_lt_num(window: &str, lval: &str) -> bool {
    contains_lval_cmp_op(window, lval, &["<=", "<"], |r| {
        r.as_bytes().first().map(|&c| c.is_ascii_digit()).unwrap_or(false)
    })
}

fn has_lval_lt_ident_or_num(window: &str, lval: &str) -> bool {
    contains_lval_cmp_op(window, lval, &["<"], |r| {
        r.as_bytes()
            .first()
            .map(|&c| c.is_ascii_alphanumeric() || c == b'_')
            .unwrap_or(false)
    })
}

// ---------------------------------------------------------------------------
// Category A: Signed Integer Overflow & Signed Left-Shift UB
// ---------------------------------------------------------------------------

pub fn check_cat_a_signed_overflow(
    fn_item: &AuditFunction,
    env: &VarEnv,
    ctx: &TypeContext,
) -> Vec<Finding> {
    let mut findings = Vec::new();
    let body = &fn_item.stripped_body;
    let b = body.as_bytes();
    let n = b.len();

    // A1: Signed multiplicative growth (`x *= expr`, `x <<= expr`)
    for op in ["*=", "<<="] {
        let mut pos = 0;
        while let Some(rel) = body[pos..].find(op) {
            let op_pos = pos + rel;
            pos = op_pos + op.len();
            let Some((lv_start, lval)) = scan_lvalue_backwards(body, op_pos) else {
                continue;
            };
            let rhs_start = op_pos + op.len();
            let rhs_end = body[rhs_start..]
                .find([';', ')', ','])
                .map(|r| rhs_start + r)
                .unwrap_or(n);
            let rhs = body[rhs_start..rhs_end].trim();
            if rhs.is_empty() {
                continue;
            }
            if classify_lvalue(lval, env, ctx) != "signed" {
                continue;
            }
            let cval = is_const_int(rhs);
            if matches!(cval, Some(0) | Some(1)) {
                continue;
            }
            let win = preceding_window(body, lv_start, 16);
            if has_signed_guard(win, lval, rhs) {
                continue;
            }
            let (in_loop, _) = inside_loop(body, lv_start);
            let is_field = lval.contains("->") || lval.contains('.');
            if !in_loop && !is_field {
                if let Some(cv) = cval {
                    if cv.abs() <= 16 && has_lval_lt_num(win, lval) {
                        continue;
                    }
                }
            }
            findings.push(Finding {
                severity: "HIGH".into(),
                category: "CAT_A_SIGNED_OVERFLOW".into(),
                rule: "signed_mul_growth".into(),
                file: fn_item.file.clone(),
                line: line_of_offset(fn_item, lv_start),
                function: fn_item.name.clone(),
                message: format!(
                    "Unguarded signed multiplicative growth `{lval} {op} {rhs}` may overflow signed integer type."
                ),
                snippet: snippet_at(fn_item, lv_start),
                suggestion: format!(
                    "Guard before scaling, e.g., `if ({lval} > INT_MAX / {rhs}) return -1;` (or use unsigned `size_t`)."
                ),
            });
        }
    }

    // A2: `MAX_CONST - signed_var` without non-negative guard on `signed_var`
    for &max_tok in &[
        "INT_MAX",
        "LONG_MAX",
        "LLONG_MAX",
        "SSIZE_MAX",
        "PTRDIFF_MAX",
        "OFF_MAX",
        "GZ_OFF_MAX",
        "INT32_MAX",
        "INT64_MAX",
    ] {
        for tok_pos in find_word_positions(body, max_tok) {
            let mut j = tok_pos + max_tok.len();
            while j < n && b[j].is_ascii_whitespace() {
                j += 1;
            }
            if j >= n || b[j] != b'-' || (j + 1 < n && matches!(b[j + 1], b'-' | b'=' | b'>')) {
                continue;
            }
            j += 1;
            while j < n && b[j].is_ascii_whitespace() {
                j += 1;
            }
            let Some(var_end) = scan_lvalue_chain(body, j) else {
                continue;
            };
            let var = &body[j..var_end];
            if classify_lvalue(var, env, ctx) != "signed" {
                continue;
            }
            let line_start = body[..tok_pos].rfind('\n').map(|x| x + 1).unwrap_or(0);
            let same_line_before = &body[line_start..tok_pos];
            let win = preceding_window(body, tok_pos, 10);

            let has_nonneg_same = contains_lval_cmp_op(same_line_before, var, &[">=", ">"], |r| {
                starts_with_word(r, "0")
            }) || contains_lhs_cmp_lval(
                same_line_before,
                |l| ends_with_word(l, "0"),
                &["<=", "<"],
                var,
            );
            let has_nonneg_win = has_if_guard_on_var(win, var);
            if has_nonneg_same || has_nonneg_win {
                continue;
            }
            findings.push(Finding {
                severity: "HIGH".into(),
                category: "CAT_A_SIGNED_OVERFLOW".into(),
                rule: "signed_max_minus_unchecked".into(),
                file: fn_item.file.clone(),
                line: line_of_offset(fn_item, tok_pos),
                function: fn_item.name.clone(),
                message: format!(
                    "`{max_tok} - {var}` overflows signed integer if `{var}` can be negative."
                ),
                snippet: snippet_at(fn_item, tok_pos),
                suggestion: format!(
                    "Guard non-negativity before subtracting from `{max_tok}`: `if ({var} > 0 && ... {max_tok} - {var})`."
                ),
            });
        }
    }

    // A3: Unguarded signed `+=` / `-=` on offsets, positions, capacities, or inside loops
    let has_off_type = ["z_off64_t", "off_t", "off64_t"]
        .iter()
        .any(|t| body.contains(t));
    let has_64bit_signed = ["z_off64_t", "off64_t", "off_t", "int64_t", "long"]
        .iter()
        .any(|t| contains_word(body, t));

    for op in ["+=", "-="] {
        let mut pos = 0;
        while let Some(rel) = body[pos..].find(op) {
            let op_pos = pos + rel;
            pos = op_pos + op.len();
            let Some((lv_start, lval)) = scan_lvalue_backwards(body, op_pos) else {
                continue;
            };
            let rhs_start = op_pos + op.len();
            let Some(rel_semi) = body[rhs_start..].find(';') else {
                continue;
            };
            let rhs = collapse_ws(&body[rhs_start..rhs_start + rel_semi]);
            if rhs.is_empty() {
                continue;
            }
            if classify_lvalue(lval, env, ctx) != "signed" {
                continue;
            }
            let (in_loop, loop_hdr) = inside_loop(body, lv_start);
            let cval = is_const_int(&rhs);
            if cval == Some(0) {
                continue;
            }
            let field_leaf = lval
                .rsplit("->")
                .next()
                .unwrap_or(lval)
                .rsplit('.')
                .next()
                .unwrap_or(lval);
            let is_offset_like = OFFSET_FIELD_NAMES.contains(&field_leaf)
                || OFFSET_FIELD_NAMES.contains(&lval)
                || (has_off_type && matches!(lval, "pos" | "offset" | "off"));
            if loop_hdr.starts_with("for")
                && contains_lval_cmp_op(&loop_hdr, lval, &["<"], |_| true)
                && cval.map(|v| v <= 8).unwrap_or(false)
            {
                continue;
            }
            if !is_offset_like && !(in_loop && cval.is_none()) {
                continue;
            }
            let win = preceding_window(body, lv_start, 16);
            if has_signed_guard(win, lval, &rhs) {
                continue;
            }
            if op == "-=" {
                let bounded_by_lval = contains_lval_cmp_op(win, &rhs, &["<=", "<"], |r| {
                    starts_with_word(r, lval)
                }) || contains_lval_cmp_op(win, lval, &[">=", ">"], |r| {
                    starts_with_word(r, &rhs)
                });
                if bounded_by_lval {
                    continue;
                }
                if has_if_lt_zero(win, lval)
                    && classify_lvalue(&rhs, env, ctx) == "unsigned"
                    && has_64bit_signed
                {
                    continue;
                }
            }
            if op == "+=" && has_signed_max_token(win) {
                continue;
            }
            let sev = if lval.contains("->") || lval.contains('.') || is_offset_like {
                "HIGH"
            } else {
                "MEDIUM"
            };
            findings.push(Finding {
                severity: sev.into(),
                category: "CAT_A_SIGNED_OVERFLOW".into(),
                rule: "signed_add_sub_overflow".into(),
                file: fn_item.file.clone(),
                line: line_of_offset(fn_item, lv_start),
                function: fn_item.name.clone(),
                message: format!(
                    "Unguarded signed `{lval} {op} {rhs}` may overflow signed integer bounds."
                ),
                snippet: snippet_at(fn_item, lv_start),
                suggestion: format!(
                    "Check remaining headroom before updating `{lval}` (e.g., `if (MAX - {lval} < {rhs}) return -1;`)."
                ),
            });
        }
    }

    // A4: Unguarded signed `++` on struct/counter fields or unbounded-loop counters
    {
        let mut pos = 0;
        while let Some(rel) = body[pos..].find("++") {
            let pp_pos = pos + rel;
            pos = pp_pos + 2;

            // Prefix `++lval` or postfix `lval++`
            let mut after = pp_pos + 2;
            while after < n && b[after].is_ascii_whitespace() {
                after += 1;
            }
            let (match_start, match_end, lval) =
                if let Some(lv_end) = scan_lvalue_chain(body, after) {
                    (pp_pos, lv_end, &body[after..lv_end])
                } else if let Some((lv_start, lv)) = scan_lvalue_backwards(body, pp_pos) {
                    (lv_start, pp_pos + 2, lv)
                } else {
                    continue;
                };

            if classify_lvalue(lval, env, ctx) != "signed" {
                continue;
            }
            let (in_loop, loop_hdr) = inside_loop(body, match_start);
            let field_leaf = lval
                .rsplit("->")
                .next()
                .unwrap_or(lval)
                .rsplit('.')
                .next()
                .unwrap_or(lval);
            let is_struct_counter = (lval.contains("->") || lval.contains('.'))
                && (OFFSET_FIELD_NAMES.contains(&field_leaf) || field_leaf.starts_with('n'));

            let line_start = body[..match_start].rfind('\n').map(|x| x + 1).unwrap_or(0);
            let line_end = body[match_end..]
                .find('\n')
                .map(|r| match_end + r)
                .unwrap_or(n);
            let line_str = &body[line_start..line_end];

            // Skip `for (...; lval < ...; lval++)`
            if is_for_line_bounding(line_str, lval) {
                continue;
            }
            if loop_hdr.starts_with("for") && contains_lval_cmp_op(&loop_hdr, lval, &["<"], |_| true)
            {
                continue;
            }
            if !is_struct_counter {
                if !in_loop {
                    continue;
                }
                // Check `++lval > ...` / `lval++ == ...` directly after the match
                let after_inc = body[match_end..line_end].trim_start();
                if after_inc.starts_with(">")
                    || after_inc.starts_with("<")
                    || after_inc.starts_with("==")
                {
                    continue;
                }
                if contains_lval_cmp_op(
                    &loop_hdr,
                    lval,
                    &["<=", ">=", "==", "<", ">"],
                    |r| r.as_bytes().first().map(|&c| c.is_ascii_digit()).unwrap_or(false),
                ) {
                    continue;
                }
                if !OFFSET_FIELD_NAMES.contains(&field_leaf)
                    && !matches!(
                        field_leaf,
                        "count" | "cnt" | "num" | "total" | "entries" | "lines"
                    )
                {
                    continue;
                }
            }
            let win = preceding_window(body, match_start, 16);
            if has_signed_guard(win, lval, "") {
                continue;
            }
            if field_leaf == "cur" {
                let wide_win = preceding_window(body, match_start, 24);
                if (wide_win.contains("->cur") && wide_win.contains("->max"))
                    && has_signed_max_token(wide_win)
                {
                    continue;
                }
            }
            if has_lval_lt_ident_or_num(win, lval) {
                continue;
            }
            let sev = if is_struct_counter { "HIGH" } else { "MEDIUM" };
            findings.push(Finding {
                severity: sev.into(),
                category: "CAT_A_SIGNED_OVERFLOW".into(),
                rule: "signed_inc_overflow".into(),
                file: fn_item.file.clone(),
                line: line_of_offset(fn_item, match_start),
                function: fn_item.name.clone(),
                message: format!(
                    "Unguarded signed increment on `{lval}` can overflow `INT_MAX`/`OFF_MAX` on unbounded input."
                ),
                snippet: snippet_at(fn_item, match_start),
                suggestion: format!(
                    "Check `{lval} == INT_MAX` (or `< GZ_OFF_MAX`) before incrementing."
                ),
            });
        }
    }

    // A5: Signed left shift `lhs << rhs`
    {
        let mut pos = 0;
        while let Some(rel) = body[pos..].find("<<") {
            let sh_pos = pos + rel;
            pos = sh_pos + 2;
            // Skip `<<=`
            if sh_pos + 2 < n && b[sh_pos + 2] == b'=' {
                continue;
            }
            // Extract RHS: lvalue chain or integer literal (hex/bin/oct/dec)
            let mut r_start = sh_pos + 2;
            while r_start < n && b[r_start].is_ascii_whitespace() {
                r_start += 1;
            }
            let rhs_raw = if let Some(r_end) = scan_lvalue_chain(body, r_start) {
                &body[r_start..r_end]
            } else if r_start < n && b[r_start].is_ascii_digit() {
                let mut r_end = r_start;
                while r_end < n && is_ident_cont(b[r_end]) {
                    r_end += 1;
                }
                &body[r_start..r_end]
            } else {
                continue;
            };

            // Extract LHS immediately before `<<`: `(...)` or lvalue chain or `(-?)int_literal`
            let mut l_end = sh_pos;
            while l_end > 0 && b[l_end - 1].is_ascii_whitespace() {
                l_end -= 1;
            }
            if l_end == 0 {
                continue;
            }
            let (lhs_start, lhs_raw) = if b[l_end - 1] == b')' {
                // Find matching `(` on same line
                let mut depth = 0usize;
                let mut k = l_end;
                let mut found = None;
                while k > 0 {
                    k -= 1;
                    if b[k] == b'\n' {
                        break;
                    }
                    if b[k] == b')' {
                        depth += 1;
                    } else if b[k] == b'(' {
                        depth -= 1;
                        if depth == 0 {
                            found = Some(k);
                            break;
                        }
                    }
                }
                let Some(op) = found else { continue };
                (op, &body[op..l_end])
            } else if let Some((st, lv)) = scan_lvalue_backwards(body, l_end) {
                (st, lv)
            } else if b[l_end - 1].is_ascii_alphanumeric() {
                let mut st = l_end;
                while st > 0 && is_ident_cont(b[st - 1]) {
                    st -= 1;
                }
                if st > 0 && b[st - 1] == b'-' {
                    // Check unary minus (preceded by non-ident/non-`)`)
                    let prev_non_ws = body[..st - 1].trim_end();
                    let unary = prev_non_ws
                        .as_bytes()
                        .last()
                        .map(|&c| !is_ident_cont(c) && c != b')' && c != b']')
                        .unwrap_or(true);
                    if unary {
                        st -= 1;
                    }
                }
                (st, &body[st..l_end])
            } else {
                continue;
            };

            let lhs_raw = lhs_raw.trim();
            let rhs_raw = rhs_raw.trim();

            // Check unsigned cast immediately before `lhs`
            let pre_start = lhs_start.saturating_sub(36);
            let mut ps = pre_start;
            while ps < lhs_start && !body.is_char_boundary(ps) {
                ps += 1;
            }
            let pre_cast = body[ps..lhs_start].trim_end();
            if ends_with_unsigned_cast(pre_cast) {
                continue;
            }
            // Check unsigned literal (`1U`, `1UL`, `1ULL`) or unsigned cast inside `lhs_raw`
            if is_unsigned_int_literal(lhs_raw) || contains_unsigned_cast(lhs_raw) {
                continue;
            }

            let shift_const = is_const_int(rhs_raw);
            let lhs_const = is_const_int(lhs_raw);
            if let Some(lc) = lhs_const {
                if lc < 0 {
                    findings.push(Finding {
                        severity: "HIGH".into(),
                        category: "CAT_A_SIGNED_OVERFLOW".into(),
                        rule: "signed_left_shift".into(),
                        file: fn_item.file.clone(),
                        line: line_of_offset(fn_item, lhs_start),
                        function: fn_item.name.clone(),
                        message: format!(
                            "Left shift of negative signed constant `{lhs_raw} << {rhs_raw}` is C99/C2y UB."
                        ),
                        snippet: snippet_at(fn_item, lhs_start),
                        suggestion: format!(
                            "Cast LHS to unsigned before shifting: `(unsigned)({lhs_raw}) << {rhs_raw}`."
                        ),
                    });
                } else if let Some(sc) = shift_const {
                    let is_64 = lhs_raw.ends_with('l') || lhs_raw.ends_with('L');
                    let max_shift: i128 = if is_64 { 63 } else { 31 };
                    let max_val: i128 = (1i128 << max_shift) - 1;
                    let overflows = sc < 0
                        || sc >= max_shift + 1
                        || (sc < 126 && (lc << sc) > max_val);
                    if overflows {
                        findings.push(Finding {
                            severity: "HIGH".into(),
                            category: "CAT_A_SIGNED_OVERFLOW".into(),
                            rule: "signed_left_shift".into(),
                            file: fn_item.file.clone(),
                            line: line_of_offset(fn_item, lhs_start),
                            function: fn_item.name.clone(),
                            message: format!(
                                "Signed left shift `{lhs_raw} << {rhs_raw}` overflows signed integer (sign bit / width >= {max_shift})."
                            ),
                            snippet: snippet_at(fn_item, lhs_start),
                            suggestion: format!(
                                "Use unsigned constant `{lhs_raw}U << {rhs_raw}` (or `1ULL << {rhs_raw}`)."
                            ),
                        });
                    }
                } else {
                    let win = preceding_window(body, lhs_start, 8);
                    let bounded_small = contains_lval_cmp_op(win, rhs_raw, &["<"], |r| {
                        parse_leading_int(r).map(|v| v <= 31).unwrap_or(false)
                    }) || contains_lval_cmp_op(win, rhs_raw, &["<="], |r| {
                        parse_leading_int(r).map(|v| v <= 30).unwrap_or(false)
                    });
                    if !bounded_small {
                        findings.push(Finding {
                            severity: "MEDIUM".into(),
                            category: "CAT_A_SIGNED_OVERFLOW".into(),
                            rule: "signed_left_shift".into(),
                            file: fn_item.file.clone(),
                            line: line_of_offset(fn_item, lhs_start),
                            function: fn_item.name.clone(),
                            message: format!(
                                "Signed constant left-shifted by variable `{lhs_raw} << {rhs_raw}` overflows if `{rhs_raw} >= 31`."
                            ),
                            snippet: snippet_at(fn_item, lhs_start),
                            suggestion: format!(
                                "Use `{lhs_raw}U << {rhs_raw}` and ensure `0 <= {rhs_raw} < 32`."
                            ),
                        });
                    }
                }
                continue;
            }

            // Masked safe byte shifts: `(x & 0x1F) << 16`, `(x & 0377) << 010`
            if let Some(sc) = shift_const {
                if let Some(mask_val) = extract_bitand_const(lhs_raw) {
                    if (0..31).contains(&sc) && (mask_val << sc) <= 0x7FFF_FFFF {
                        continue;
                    }
                }
                if (0..=22).contains(&sc) {
                    if has_const_array_index(lhs_raw) || has_uchar_cast(lhs_raw) {
                        continue;
                    }
                }
            }

            if classify_lvalue(lhs_raw, env, ctx) == "signed" {
                let sev = if shift_const.map(|sc| sc >= 24).unwrap_or(true) {
                    "HIGH"
                } else {
                    "MEDIUM"
                };
                findings.push(Finding {
                    severity: sev.into(),
                    category: "CAT_A_SIGNED_OVERFLOW".into(),
                    rule: "signed_left_shift".into(),
                    file: fn_item.file.clone(),
                    line: line_of_offset(fn_item, lhs_start),
                    function: fn_item.name.clone(),
                    message: format!(
                        "Signed left shift `{lhs_raw} << {rhs_raw}` is UB if `{lhs_raw} < 0` or overflows sign bit."
                    ),
                    snippet: snippet_at(fn_item, lhs_start),
                    suggestion: format!(
                        "Cast to unsigned before shifting: `(unsigned)({lhs_raw}) << {rhs_raw}`."
                    ),
                });
            }
        }
    }

    findings
}

fn has_if_guard_on_var(win: &str, var: &str) -> bool {
    for if_pos in find_word_positions(win, "if") {
        let after = &win[if_pos + 2..];
        let trimmed = after.trim_start();
        if !trimmed.starts_with('(') {
            continue;
        }
        let op = if_pos + 2 + (after.len() - trimmed.len());
        let Some(cp) = find_matching_delim(win, op, b'(', b')') else {
            continue;
        };
        let cond = &win[op + 1..cp];
        if contains_lval_cmp_op(cond, var, &[">=", ">"], |r| starts_with_word(r, "0")) {
            return true;
        }
        if contains_lval_cmp_op(cond, var, &["<=", "<"], |r| starts_with_word(r, "0")) {
            let tail = win[cp + 1..].trim_start();
            if starts_with_word(tail, "return") || starts_with_word(tail, "goto") {
                return true;
            }
        }
    }
    false
}

fn has_if_lt_zero(win: &str, var: &str) -> bool {
    for if_pos in find_word_positions(win, "if") {
        let after = &win[if_pos + 2..];
        let trimmed = after.trim_start();
        if !trimmed.starts_with('(') {
            continue;
        }
        let op = if_pos + 2 + (after.len() - trimmed.len());
        let Some(cp) = find_matching_delim(win, op, b'(', b')') else {
            continue;
        };
        let cond = &win[op + 1..cp];
        if contains_lval_cmp_op(cond, var, &["<"], |r| starts_with_word(r, "0")) {
            return true;
        }
    }
    false
}

fn is_for_line_bounding(line: &str, lval: &str) -> bool {
    for fp in find_word_positions(line, "for") {
        let after = &line[fp + 3..];
        let trimmed = after.trim_start();
        if !trimmed.starts_with('(') {
            continue;
        }
        let op = fp + 3 + (after.len() - trimmed.len());
        let Some(cp) = find_matching_delim(line, op, b'(', b')') else {
            continue;
        };
        let hdr = &line[op + 1..cp];
        let parts: Vec<&str> = hdr.split(';').collect();
        if parts.len() == 3 && contains_lval_cmp_op(parts[1], lval, &["<"], |_| true) {
            return true;
        }
    }
    false
}

fn is_unsigned_type_token(tok: &str) -> bool {
    matches!(
        tok,
        "unsigned" | "size_t" | "uLong" | "uInt" | "z_size_t" | "uintptr_t" | "U32" | "U64"
    ) || (tok.starts_with("uint") && tok.ends_with("_t"))
}

fn ends_with_unsigned_cast(pre: &str) -> bool {
    let t = pre.trim_end();
    if !t.ends_with(')') {
        return false;
    }
    let Some(op) = t.rfind('(') else {
        return false;
    };
    let inner = collapse_ws(&t[op + 1..t.len() - 1]);
    let parts: Vec<&str> = inner.split_whitespace().collect();
    if parts.is_empty() {
        return false;
    }
    if parts[0] == "unsigned" {
        return parts[1..]
            .iter()
            .all(|p| matches!(*p, "char" | "short" | "int" | "long"));
    }
    parts.len() == 1 && is_unsigned_type_token(parts[0])
}

fn contains_unsigned_cast(s: &str) -> bool {
    let b = s.as_bytes();
    for i in 0..b.len() {
        if b[i] == b'(' {
            let rest = s[i + 1..].trim_start();
            let ident = rest
                .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                .next()
                .unwrap_or("");
            if is_unsigned_type_token(ident) {
                return true;
            }
        }
    }
    false
}

fn is_unsigned_int_literal(s: &str) -> bool {
    let b = s.as_bytes();
    let mut i = 0;
    while i < b.len() && b[i].is_ascii_digit() {
        i += 1;
    }
    if i == 0 || i >= b.len() {
        return false;
    }
    matches!(b[i], b'u' | b'U')
        && b[i + 1..].iter().all(|&c| matches!(c, b'l' | b'L'))
}

fn parse_leading_int(s: &str) -> Option<i128> {
    let b = s.as_bytes();
    let mut i = 0;
    while i < b.len() && is_ident_cont(b[i]) {
        i += 1;
    }
    if i == 0 {
        return None;
    }
    parse_c_int_literal(&s[..i])
}

fn extract_bitand_const(s: &str) -> Option<i128> {
    let b = s.as_bytes();
    for i in 0..b.len() {
        if b[i] == b'&'
            && (i == 0 || b[i - 1] != b'&')
            && (i + 1 >= b.len() || b[i + 1] != b'&')
        {
            let rest = s[i + 1..].trim_start();
            if let Some(val) = parse_leading_int(rest) {
                return Some(val);
            }
        }
    }
    None
}

fn has_const_array_index(s: &str) -> bool {
    let mut pos = 0;
    while let Some(rel) = s[pos..].find('[') {
        let lb = pos + rel;
        if let Some(rb_rel) = s[lb + 1..].find(']') {
            let inner = s[lb + 1..lb + 1 + rb_rel].trim();
            if !inner.is_empty() && inner.bytes().all(|c| c.is_ascii_digit()) {
                return true;
            }
        }
        pos = lb + 1;
    }
    false
}

fn has_uchar_cast(s: &str) -> bool {
    let mut pos = 0;
    while let Some(rel) = s[pos..].find('(') {
        let lp = pos + rel;
        if let Some(rp_rel) = s[lp + 1..].find(')') {
            let inner = collapse_ws(&s[lp + 1..lp + 1 + rp_rel]);
            if inner == "unsigned char" || inner == "const unsigned char" {
                return true;
            }
        }
        pos = lp + 1;
    }
    false
}

// ---------------------------------------------------------------------------
// Category B: Genuine OOB / One-Before-Start / Pre-Null-Check Pointer Arith
// ---------------------------------------------------------------------------

pub fn check_cat_b_ptr_oob_arith(
    fn_item: &AuditFunction,
    env: &VarEnv,
    ctx: &TypeContext,
) -> Vec<Finding> {
    let mut findings = Vec::new();
    let body = &fn_item.stripped_body;
    let b = body.as_bytes();
    let n = b.len();

    // B1: Backward pointer loop forming one-before-start (`p = base + ... - 1; p >= base; p--`)
    for fp in find_word_positions(body, "for") {
        let after = &body[fp + 3..];
        let trimmed = after.trim_start();
        if !trimmed.starts_with('(') {
            continue;
        }
        let open_p = fp + 3 + (after.len() - trimmed.len());
        let Some(close_p) = find_matching_delim(body, open_p, b'(', b')') else {
            continue;
        };
        let hdr = &body[open_p + 1..close_p];
        let parts: Vec<&str> = hdr.split(';').collect();
        if parts.len() != 3 {
            continue;
        }
        let (_init_s, cond_s, step_s) = (parts[0].trim(), parts[1].trim(), parts[2].trim());
        let pair = find_ident_cmp_pair(cond_s, ">=").or_else(|| {
            find_ident_cmp_pair(cond_s, "<=").map(|(a, b)| (b, a))
        });
        let Some((pvar, base)) = pair else { continue };
        if !env.ptr_vars.contains(pvar) && !env.ptr_vars.contains(base) {
            continue;
        }
        if !has_decrement_of(step_s, pvar) {
            continue;
        }
        findings.push(Finding {
            severity: "HIGH".into(),
            category: "CAT_B_PTR_OOB_ARITH".into(),
            rule: "backward_ptr_loop".into(),
            file: fn_item.file.clone(),
            line: line_of_offset(fn_item, fp),
            function: fn_item.name.clone(),
            message: format!(
                "Backward pointer loop `{cond_s}; {step_s}` forms one-before-start pointer `{base} - 1` (UB)."
            ),
            snippet: snippet_at(fn_item, fp),
            suggestion: format!(
                "Rewrite to iterate `{pvar} = {base} + len; {pvar} > {base}; {pvar}--` and access `{pvar}[-1]`."
            ),
        });
    }

    // B2: Pointer addition `p + len` (non-zero / symbolic `len`) preceding a null check `if (!p)`
    let mut null_check_pos: BTreeMap<String, usize> = BTreeMap::new();
    for pvar in &env.ptr_vars {
        if let Some(nc) = find_earliest_null_check(body, pvar) {
            null_check_pos.insert(pvar.clone(), nc);
        }
    }
    for (pvar, nc_pos) in &null_check_pos {
        let prefix = &body[..*nc_pos];
        for p_pos in find_word_positions(prefix, pvar) {
            let mut j = p_pos + pvar.len();
            let pb = prefix.as_bytes();
            while j < pb.len() && pb[j].is_ascii_whitespace() {
                j += 1;
            }
            if j >= pb.len() || !matches!(pb[j], b'+' | b'-') {
                continue;
            }
            let op = pb[j] as char;
            // Exclude `++`, `--`, `+=`, `-=`, `->`
            if j + 1 < pb.len()
                && ((op == '+' && matches!(pb[j + 1], b'+' | b'='))
                    || (op == '-' && matches!(pb[j + 1], b'-' | b'=' | b'>')))
            {
                continue;
            }
            j += 1;
            while j < pb.len() && pb[j].is_ascii_whitespace() {
                j += 1;
            }
            let rhs = extract_arith_rhs(prefix, j);
            if rhs.is_empty() || is_zero_literal(rhs) {
                continue;
            }
            if op == '-' && env.ptr_vars.contains(rhs) {
                continue;
            }
            let before_start = p_pos.saturating_sub(12);
            let mut bs = before_start;
            while bs < p_pos && !prefix.is_char_boundary(bs) {
                bs += 1;
            }
            let before_match = prefix[bs..p_pos].trim_end();
            if before_match.ends_with('(') {
                let before_lp = before_match[..before_match.len() - 1].trim_end();
                if ends_with_word(before_lp, "sizeof") {
                    continue;
                }
            }
            findings.push(Finding {
                severity: "HIGH".into(),
                category: "CAT_B_PTR_OOB_ARITH".into(),
                rule: "ptr_arith_before_null_check".into(),
                file: fn_item.file.clone(),
                line: line_of_offset(fn_item, p_pos),
                function: fn_item.name.clone(),
                message: format!(
                    "Pointer arithmetic `{pvar} {op} {rhs}` (non-zero/symbolic offset) executes before null check on `{pvar}`."
                ),
                snippet: snippet_at(fn_item, p_pos),
                suggestion: format!(
                    "Move `if (!{pvar}) return ...;` BEFORE computing `{pvar} {op} {rhs}`."
                ),
            });
            break;
        }
    }

    // B3 Pattern 1: `CHECK_LT/LE/GT/GE(*pos + 2, end)`
    for &macro_name in &["CHECK_LT", "CHECK_LE", "CHECK_GT", "CHECK_GE"] {
        for mpos in find_word_positions(body, macro_name) {
            let after = &body[mpos + macro_name.len()..];
            let trimmed = after.trim_start();
            if !trimmed.starts_with('(') {
                continue;
            }
            let op = mpos + macro_name.len() + (after.len() - trimmed.len());
            let Some(cp) = find_matching_delim(body, op, b'(', b')') else {
                continue;
            };
            let args = split_top_level_commas(&body[op + 1..cp]);
            if args.len() != 2 {
                continue;
            }
            let Some((pexpr_raw, off_raw)) = args[0].split_once('+') else {
                continue;
            };
            let pexpr = pexpr_raw.trim();
            let offset_expr = off_raw.trim();
            let end_expr = args[1].trim();
            if offset_expr.is_empty() || is_zero_literal(offset_expr) {
                continue;
            }
            let pbase = pexpr.trim_start_matches(['*', ' ']).trim();
            let ebase = end_expr.trim_start_matches(['*', ' ']).trim();
            if !is_valid_ident(pbase) {
                continue;
            }
            if env.ptr_vars.contains(pbase) || env.ptr_vars.contains(ebase) {
                findings.push(Finding {
                    severity: "HIGH".into(),
                    category: "CAT_B_PTR_OOB_ARITH".into(),
                    rule: "ptr_add_in_bounds_check".into(),
                    file: fn_item.file.clone(),
                    line: line_of_offset(fn_item, mpos),
                    function: fn_item.name.clone(),
                    message: format!(
                        "Bounds check `{macro_name}({pexpr} + {offset_expr}, {end_expr})` computes potentially OOB pointer `{pexpr} + {offset_expr}` before validating range."
                    ),
                    snippet: snippet_at(fn_item, mpos),
                    suggestion: format!(
                        "Replace with pointer-difference check: `if ((size_t)({end_expr} - {pexpr}) < ...) return 0;`."
                    ),
                });
            }
        }
    }

    // B3 Pattern 2: `p + expr <op> end` where both `p` and `end` are pointers
    {
        let mut pos = 0;
        while let Some(rel) = body[pos..].find('+') {
            let plus_pos = pos + rel;
            pos = plus_pos + 1;
            if plus_pos > 0 && b[plus_pos - 1] == b'+' {
                continue;
            }
            if plus_pos + 1 < n && matches!(b[plus_pos + 1], b'+' | b'=') {
                continue;
            }
            // Extract `pexpr` before `+` (`*? ident`)
            let Some((mut p_start, pbase)) = scan_ident_backwards(body, plus_pos) else {
                continue;
            };
            // Include optional leading `*`
            let before_p = body[..p_start].trim_end();
            if before_p.ends_with('*') {
                p_start = before_p.len() - 1;
            }
            let pexpr = body[p_start..plus_pos].trim();
            if !env.ptr_vars.contains(pbase) {
                continue;
            }
            // Extract `off_e` after `+` (`[A-Za-z_0-9]+`)
            let mut j = plus_pos + 1;
            while j < n && b[j].is_ascii_whitespace() {
                j += 1;
            }
            let off_start = j;
            while j < n && is_ident_cont(b[j]) {
                j += 1;
            }
            if j == off_start {
                continue;
            }
            let off_e = &body[off_start..j];
            if is_zero_literal(off_e) {
                continue;
            }
            // Match `<`, `<=`, `>`, `>=`
            while j < n && b[j].is_ascii_whitespace() {
                j += 1;
            }
            let cmp_op = if j + 1 < n && matches!(&body[j..j + 2], "<=" | ">=") {
                let op = &body[j..j + 2];
                j += 2;
                op
            } else if j < n && matches!(b[j], b'<' | b'>') && (j + 1 >= n || b[j + 1] != b[j]) {
                let op = &body[j..j + 1];
                j += 1;
                op
            } else {
                continue;
            };
            while j < n && b[j].is_ascii_whitespace() {
                j += 1;
            }
            let end_start = j;
            if j < n && b[j] == b'*' {
                j += 1;
                while j < n && b[j].is_ascii_whitespace() {
                    j += 1;
                }
            }
            let eb_start = j;
            if j >= n || !is_ident_start(b[j]) {
                continue;
            }
            j += 1;
            while j < n && is_ident_cont(b[j]) {
                j += 1;
            }
            let ebase = &body[eb_start..j];
            let end_e = body[end_start..j].trim();
            if env.ptr_vars.contains(ebase) {
                findings.push(Finding {
                    severity: "HIGH".into(),
                    category: "CAT_B_PTR_OOB_ARITH".into(),
                    rule: "ptr_add_in_bounds_check".into(),
                    file: fn_item.file.clone(),
                    line: line_of_offset(fn_item, p_start),
                    function: fn_item.name.clone(),
                    message: format!(
                        "Pointer comparison `{pexpr} + {off_e} {cmp_op} {end_e}` forms potentially OOB pointer before checking remaining space."
                    ),
                    snippet: snippet_at(fn_item, p_start),
                    suggestion: format!(
                        "Compare via subtraction: `(size_t)({end_e} - {pexpr}) ... {off_e}`."
                    ),
                });
            }
        }
    }

    // B4: Unguarded `p += step` / `*p += step` before checking `step <= end - p`
    {
        let mut pos = 0;
        while let Some(rel) = body[pos..].find("+=") {
            let op_pos = pos + rel;
            pos = op_pos + 2;
            let Some((mut p_start, lv)) = scan_lvalue_backwards(body, op_pos) else {
                continue;
            };
            let before_lv = body[..p_start].trim_end();
            let has_star = before_lv.ends_with('*');
            if has_star {
                p_start = before_lv.len() - 1;
            }
            let pexpr = body[p_start..op_pos].trim();

            // Extract balanced RHS up to `;`, `\n`, `{`, `}`, or unmatched `)`
            let rhs_start = op_pos + 2;
            let mut pdepth = 0usize;
            let mut k = rhs_start;
            while k < n {
                match b[k] {
                    b'(' => pdepth += 1,
                    b')' => {
                        if pdepth == 0 {
                            break;
                        }
                        pdepth -= 1;
                    }
                    b';' | b'{' | b'}' | b'\n' if pdepth == 0 => break,
                    _ => {}
                }
                k += 1;
            }
            let rhs = collapse_ws(&body[rhs_start..k]);
            if rhs.is_empty() || is_zero_literal(&rhs) {
                continue;
            }
            let pbase = lv.trim();
            let is_ptr = if has_star {
                is_double_ptr_param(pbase, fn_item)
            } else {
                classify_lvalue(pexpr, env, ctx) == "ptr"
            };
            if !is_ptr {
                continue;
            }
            let cval = is_const_int(&rhs);
            if cval == Some(1) || is_strlen_of(&rhs, pexpr) {
                continue;
            }
            let win = preceding_window(body, p_start, 16);
            let wide_win = preceding_window(body, p_start, 32);
            let rhs_tokens: Vec<&str> = extract_idents(&rhs)
                .into_iter()
                .filter(|t| !is_c_keyword(t) && !is_c_type_word(t))
                .collect();

            let has_end_diff_guard = has_minus_expr(wide_win, pexpr)
                && (rhs_tokens.iter().any(|t| contains_word(wide_win, t)) || cval.is_some());
            if has_end_diff_guard {
                continue;
            }
            if let Some(cv) = cval {
                if (2..=64).contains(&cv) && has_small_const_len_guard(win, cv) {
                    continue;
                }
            }
            if !rhs_tokens.is_empty() && rhs_tokens.iter().any(|t| is_rhs_token_bounded(win, t)) {
                continue;
            }
            if !rhs_tokens.is_empty() && rhs_tokens.iter().any(|t| has_array_index(win, pbase, t)) {
                continue;
            }
            if has_end_minus_expr(wide_win, pexpr) {
                continue;
            }
            let sev = if rhs.contains("<<")
                || rhs.contains('&')
                || rhs.contains('|')
                || rhs.contains('[')
            {
                "HIGH"
            } else {
                "MEDIUM"
            };
            findings.push(Finding {
                severity: sev.into(),
                category: "CAT_B_PTR_OOB_ARITH".into(),
                rule: "ptr_add_assign_unguarded".into(),
                file: fn_item.file.clone(),
                line: line_of_offset(fn_item, p_start),
                function: fn_item.name.clone(),
                message: format!(
                    "Pointer advance `{pexpr} += {rhs}` lacks a preceding bounds check against remaining buffer length (`end - {pexpr}`)."
                ),
                snippet: snippet_at(fn_item, p_start),
                suggestion: format!(
                    "Compute `size_t step = {rhs}; if (step > (size_t)(end - {pexpr})) return ...; {pexpr} += step;`."
                ),
            });
        }
    }

    findings
}

fn find_ident_cmp_pair<'a>(s: &'a str, op: &str) -> Option<(&'a str, &'a str)> {
    let mut pos = 0;
    while let Some(rel) = s[pos..].find(op) {
        let idx = pos + rel;
        pos = idx + op.len();
        let Some((_, lhs)) = scan_ident_backwards(s, idx) else {
            continue;
        };
        let rest = s[idx + op.len()..].trim_start();
        let b = rest.as_bytes();
        if b.is_empty() || !is_ident_start(b[0]) {
            continue;
        }
        let mut j = 1;
        while j < b.len() && is_ident_cont(b[j]) {
            j += 1;
        }
        return Some((lhs, &rest[..j]));
    }
    None
}

fn scan_ident_backwards(text: &str, end: usize) -> Option<(usize, &str)> {
    let b = text.as_bytes();
    let mut i = end;
    while i > 0 && b[i - 1].is_ascii_whitespace() {
        i -= 1;
    }
    let id_end = i;
    while i > 0 && is_ident_cont(b[i - 1]) {
        i -= 1;
    }
    if i == id_end || !is_ident_start(b[i]) {
        return None;
    }
    Some((i, &text[i..id_end]))
}

fn has_decrement_of(step: &str, var: &str) -> bool {
    for pos in find_word_positions(step, var) {
        let before = step[..pos].trim_end();
        if before.ends_with("--") {
            return true;
        }
        let after = step[pos + var.len()..].trim_start();
        if after.starts_with("--") || after.starts_with("-=") {
            return true;
        }
    }
    false
}

fn find_earliest_null_check(body: &str, pvar: &str) -> Option<usize> {
    for if_pos in find_word_positions(body, "if") {
        let after = &body[if_pos + 2..];
        let trimmed = after.trim_start();
        if !trimmed.starts_with('(') {
            continue;
        }
        let op = if_pos + 2 + (after.len() - trimmed.len());
        let Some(cp) = find_matching_delim(body, op, b'(', b')') else {
            continue;
        };
        let cond = &body[op + 1..cp];
        if cond_tests_ptr_null(cond, pvar) {
            return Some(if_pos);
        }
    }
    None
}

fn cond_tests_ptr_null(cond: &str, pvar: &str) -> bool {
    for pos in find_word_positions(cond, pvar) {
        let before = cond[..pos].trim_end();
        if before.ends_with('!') && !before.ends_with("!=") {
            return true;
        }
        let after = cond[pos + pvar.len()..].trim_start();
        for op in ["==", "!="] {
            if let Some(rhs) = after.strip_prefix(op) {
                let r = rhs.trim_start();
                if starts_with_word(r, "NULL") || starts_with_word(r, "0") || starts_with_void_zero(r) {
                    return true;
                }
            }
            if let Some(lhs) = before.strip_suffix(op) {
                let l = lhs.trim_end();
                if ends_with_word(l, "NULL") || ends_with_word(l, "0") {
                    return true;
                }
            }
        }
    }
    false
}

fn starts_with_void_zero(s: &str) -> bool {
    let compact: String = s.chars().filter(|c| !c.is_ascii_whitespace()).collect();
    compact.starts_with("(void*)0") || compact.starts_with("((void*)0)")
}

fn extract_arith_rhs(text: &str, start: usize) -> &str {
    let b = text.as_bytes();
    let n = b.len();
    if start >= n {
        return "";
    }
    if b[start] == b'(' {
        if let Some(cp) = find_matching_delim(text, start, b'(', b')') {
            let inner = &text[start..=cp];
            if !inner.contains(';') {
                return inner;
            }
        }
        return "";
    }
    if is_ident_start(b[start]) || b[start].is_ascii_digit() {
        let mut i = start + 1;
        while i < n && is_ident_cont(b[i]) {
            i += 1;
        }
        return &text[start..i];
    }
    ""
}

fn is_strlen_of(rhs: &str, pexpr: &str) -> bool {
    let Some(rest) = rhs.strip_prefix("strlen") else {
        return false;
    };
    let rest = rest.trim_start();
    if let Some(inner) = rest.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
        return inner.trim() == pexpr;
    }
    false
}

fn has_minus_expr(text: &str, expr: &str) -> bool {
    let mut pos = 0;
    let b = text.as_bytes();
    while let Some(rel) = text[pos..].find(expr) {
        let idx = pos + rel;
        pos = idx + 1;
        let end = idx + expr.len();
        let right_ok = end == b.len() || !is_ident_cont(b[end]);
        if !right_ok {
            continue;
        }
        let before = text[..idx].trim_end();
        if before.ends_with('-') && !before.ends_with("--") {
            return true;
        }
    }
    false
}

fn has_end_minus_expr(text: &str, expr: &str) -> bool {
    let mut pos = 0;
    let b = text.as_bytes();
    while let Some(rel) = text[pos..].find(expr) {
        let idx = pos + rel;
        pos = idx + 1;
        let end = idx + expr.len();
        let right_ok = end == b.len() || !is_ident_cont(b[end]);
        if !right_ok {
            continue;
        }
        let before = text[..idx].trim_end();
        if let Some(before_minus) = before.strip_suffix('-') {
            if ends_with_word(before_minus.trim_end(), "end") {
                return true;
            }
        }
    }
    false
}

fn has_small_const_len_guard(win: &str, cv: i128) -> bool {
    let s_cv = cv.to_string();
    let s_prev = (cv - 1).to_string();
    let mut pos = 0;
    while pos < win.len() {
        let rest = &win[pos..];
        if let Some(r) = rest.strip_prefix(">=") {
            if starts_with_word(r.trim_start(), &s_cv) {
                return true;
            }
        } else if let Some(r) = rest.strip_prefix('>') {
            let rt = r.trim_start();
            if !r.starts_with('>')
                && (starts_with_word(rt, &s_cv) || starts_with_word(rt, &s_prev))
            {
                return true;
            }
        } else if let Some(r) = rest.strip_prefix('<') {
            if !r.starts_with('<') && !r.starts_with('=') && starts_with_word(r.trim_start(), &s_cv)
            {
                return true;
            }
        }
        pos += 1;
        while pos < win.len() && !win.is_char_boundary(pos) {
            pos += 1;
        }
    }
    false
}

fn is_rhs_token_bounded(win: &str, tok: &str) -> bool {
    if contains_lval_cmp_op(win, tok, &["<=", ">=", "<", ">"], |r| {
        r.as_bytes().first().map(|&c| is_ident_start(c)).unwrap_or(false)
    }) {
        return true;
    }
    if contains_lhs_cmp_lval(
        win,
        |l| {
            l.as_bytes()
                .last()
                .map(|&c| is_ident_cont(c))
                .unwrap_or(false)
        },
        &["<=", ">=", "<", ">"],
        tok,
    ) {
        return true;
    }
    // `tok = ... ? ...` or `tok = min(...)` / `gz_room` / `fread` / `read`
    for pos in find_word_positions(win, tok) {
        let after = win[pos + tok.len()..].trim_start();
        if let Some(rhs_start) = after.strip_prefix('=') {
            if rhs_start.starts_with('=') {
                continue;
            }
            let stmt_end = rhs_start.find(';').unwrap_or(rhs_start.len());
            let rhs = rhs_start[..stmt_end].trim_start();
            if rhs.contains('?')
                || starts_with_word(rhs, "min")
                || starts_with_word(rhs, "gz_room")
                || starts_with_word(rhs, "fread")
                || starts_with_word(rhs, "read")
            {
                return true;
            }
        }
    }
    false
}

fn has_array_index(win: &str, arr: &str, idx_tok: &str) -> bool {
    for pos in find_word_positions(win, arr) {
        let after = win[pos + arr.len()..].trim_start();
        if let Some(rest) = after.strip_prefix('[') {
            if let Some(rb) = rest.find(']') {
                if rest[..rb].trim() == idx_tok {
                    return true;
                }
            }
        }
    }
    false
}

// ---------------------------------------------------------------------------
// Category C: Allocator Size Overflow / Wraparound
// ---------------------------------------------------------------------------

fn replace_sizeof_calls(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut pos = 0;
    let b = s.as_bytes();
    let n = b.len();
    while pos < n {
        if s[pos..].starts_with("sizeof")
            && (pos == 0 || !is_ident_cont(b[pos - 1]))
            && (pos + 6 >= n || !is_ident_cont(b[pos + 6]))
        {
            let mut j = pos + 6;
            while j < n && b[j].is_ascii_whitespace() {
                j += 1;
            }
            if j < n && b[j] == b'(' {
                if let Some(cp) = find_matching_delim(s, j, b'(', b')') {
                    out.push_str("SIZEOF_CONST");
                    pos = cp + 1;
                    continue;
                }
            }
        }
        out.push(b[pos] as char);
        pos += 1;
    }
    out
}

pub fn check_cat_c_alloc_overflow(
    fn_item: &AuditFunction,
    _env: &VarEnv,
    _ctx: &TypeContext,
) -> Vec<Finding> {
    let mut findings = Vec::new();
    let body = &fn_item.stripped_body;

    for &alloc_fn in ALLOC_CALL_FNS {
        for pos in find_word_positions(body, alloc_fn) {
            let after = &body[pos + alloc_fn.len()..];
            let trimmed = after.trim_start();
            if !trimmed.starts_with('(') {
                continue;
            }
            let open_p = pos + alloc_fn.len() + (after.len() - trimmed.len());
            let Some(close_p) = find_matching_delim(body, open_p, b'(', b')') else {
                continue;
            };
            let args = split_top_level_commas(&body[open_p + 1..close_p]);
            let size_args: Vec<&str> = match alloc_fn {
                "malloc" if !args.is_empty() => vec![args[0].as_str()],
                "realloc" | "aligned_alloc" if args.len() >= 2 => vec![args[1].as_str()],
                "calloc" | "zcalloc" if args.len() >= 2 => vec![args[0].as_str(), args[1].as_str()],
                _ => Vec::new(),
            };

            let line_start = body[..pos].rfind('\n').map(|x| x + 1).unwrap_or(0);
            let same_line_prefix = &body[line_start..pos];
            let win = format!("{}\n{same_line_prefix}", preceding_window(body, pos, 16));

            for sarg in size_args {
                let sarg_clean = collapse_ws(sarg);
                if sarg_clean.is_empty() {
                    continue;
                }
                let sarg_no_sizeof = replace_sizeof_calls(&sarg_clean);

                // C1: In-place scaling inside alloc arg (`size *= 2`, `size <<= 1`)
                let mut found_inplace = false;
                for op in ["*=", "<<="] {
                    if let Some(op_idx) = sarg_no_sizeof.find(op) {
                        if let Some((_, var)) = scan_lvalue_backwards(&sarg_no_sizeof, op_idx) {
                            found_inplace = true;
                            if !(has_alloc_max_guard(&win) && contains_word(&win, var)) {
                                findings.push(Finding {
                                    severity: "HIGH".into(),
                                    category: "CAT_C_ALLOC_SIZE_OVERFLOW".into(),
                                    rule: "alloc_inplace_mul".into(),
                                    file: fn_item.file.clone(),
                                    line: line_of_offset(fn_item, pos),
                                    function: fn_item.name.clone(),
                                    message: format!(
                                        "Allocator `{alloc_fn}` scales size in place (`{sarg_clean}`) without a `SIZE_MAX / 2` overflow guard."
                                    ),
                                    snippet: snippet_at(fn_item, pos),
                                    suggestion: format!(
                                        "Guard before resizing: `if ({var} > (size_t)-1 / 2) goto fail;`."
                                    ),
                                });
                            }
                            break;
                        }
                    }
                }
                if found_inplace {
                    continue;
                }

                // C2: Multiplication `*` or left shift `<<` with variable operand
                if sarg_no_sizeof.contains('*') || sarg_no_sizeof.contains("<<") {
                    let non_const_vars: Vec<&str> = extract_idents(&sarg_no_sizeof)
                        .into_iter()
                        .filter(|t| {
                            *t != "SIZEOF_CONST"
                                && !is_c_type_word(t)
                                && !t.chars().all(|c| !c.is_ascii_lowercase())
                        })
                        .collect();
                    if !non_const_vars.is_empty() {
                        let guarded = has_alloc_max_guard(&win)
                            && non_const_vars.iter().any(|v| contains_word(&win, v));
                        if !guarded {
                            findings.push(Finding {
                                severity: "HIGH".into(),
                                category: "CAT_C_ALLOC_SIZE_OVERFLOW".into(),
                                rule: "alloc_mul_shift_overflow".into(),
                                file: fn_item.file.clone(),
                                line: line_of_offset(fn_item, pos),
                                function: fn_item.name.clone(),
                                message: format!(
                                    "Allocator `{alloc_fn}` size expression `{sarg_clean}` contains unguarded multiplication/shift that can wrap `size_t`."
                                ),
                                snippet: snippet_at(fn_item, pos),
                                suggestion: "Use `calloc(n, sizeof(T))` or guard `if (n > SIZE_MAX / sizeof(T)) return NULL;`.".into(),
                            });
                        }
                        continue;
                    }
                }

                // C3: Variable + variable addition in alloc size
                if sarg_no_sizeof.contains('+') {
                    let var_parts: Vec<&str> = sarg_no_sizeof
                        .split('+')
                        .map(str::trim)
                        .filter(|p| is_const_int(p).is_none() && *p != "SIZEOF_CONST")
                        .collect();
                    if var_parts.len() >= 2
                        && !has_alloc_max_guard(&win)
                        && !contains_word(&win, "__builtin_add_overflow")
                    {
                        findings.push(Finding {
                            severity: "MEDIUM".into(),
                            category: "CAT_C_ALLOC_SIZE_OVERFLOW".into(),
                            rule: "alloc_add_overflow".into(),
                            file: fn_item.file.clone(),
                            line: line_of_offset(fn_item, pos),
                            function: fn_item.name.clone(),
                            message: format!(
                                "Allocator `{alloc_fn}` size expression `{sarg_clean}` adds multiple non-constant lengths without an overflow guard."
                            ),
                            snippet: snippet_at(fn_item, pos),
                            suggestion: "Check `if (a > SIZE_MAX - b) return NULL;` before allocating.".into(),
                        });
                    }
                }
            }
        }
    }

    findings
}

// ---------------------------------------------------------------------------
// Category D: Incompatible Function-Pointer Casts (C99 §6.3.2.3/8)
// ---------------------------------------------------------------------------

pub fn check_cat_d_fnptr_cast(
    fn_item: &AuditFunction,
    _env: &VarEnv,
    _ctx: &TypeContext,
) -> Vec<Finding> {
    let mut findings = Vec::new();
    let body = &fn_item.stripped_body;
    let b = body.as_bytes();
    let n = b.len();

    let mut i = 0;
    while i < n {
        if b[i] != b'(' {
            i += 1;
            continue;
        }
        let Some(cp) = find_matching_delim(body, i, b'(', b')') else {
            i += 1;
            continue;
        };
        let inside = &body[i + 1..cp];
        if is_fnptr_cast_type(inside) {
            let mut j = cp + 1;
            while j < n && b[j].is_ascii_whitespace() {
                j += 1;
            }
            if j < n && (is_ident_cont(b[j]) || b[j] == b'(') {
                let mut rhs_end = j;
                while rhs_end < n && !matches!(b[rhs_end], b',' | b';' | b')' | b'\n') {
                    rhs_end += 1;
                }
                let rhs = body[j..rhs_end].trim();
                let is_null_rhs = starts_with_word(rhs, "NULL")
                    || starts_with_word(rhs, "0")
                    || starts_with_void_zero(rhs);
                if !is_null_rhs && !rhs.is_empty() {
                    let preview: String = rhs.chars().take(50).collect();
                    findings.push(Finding {
                        severity: "HIGH".into(),
                        category: "CAT_D_FNPTR_CAST".into(),
                        rule: "fnptr_cast".into(),
                        file: fn_item.file.clone(),
                        line: line_of_offset(fn_item, i),
                        function: fn_item.name.clone(),
                        message: format!(
                            "Explicit function-pointer cast on `{preview}` violates C99 §6.3.2.3/8 if invoked through an incompatible type."
                        ),
                        snippet: snippet_at(fn_item, i),
                        suggestion: "Give the callback/comparator the exact signature expected by the callee (e.g., `const void *` for `qsort`) and remove the cast.".into(),
                    });
                }
                i = cp + 1;
                continue;
            }
        }
        i += 1;
    }

    findings
}

/// Match `(const|volatile)* <ret_type> (*) (<params>)` inside outer cast parens.
fn is_fnptr_cast_type(inside: &str) -> bool {
    let s = inside.trim();
    if s.is_empty() || !is_ident_start(s.as_bytes()[0]) {
        return false;
    }
    let Some(lp1) = s.find('(') else {
        return false;
    };
    let ret_part = s[..lp1].trim();
    if ret_part.is_empty()
        || !ret_part
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'_' | b'*' | b' ' | b'\t' | b'\n' | b'\r'))
    {
        return false;
    }
    let Some(rp1) = find_matching_delim(s, lp1, b'(', b')') else {
        return false;
    };
    if s[lp1 + 1..rp1].trim() != "*" {
        return false;
    }
    let after1 = s[rp1 + 1..].trim_start();
    if !after1.starts_with('(') {
        return false;
    }
    let lp2 = rp1 + 1 + (s[rp1 + 1..].len() - after1.len());
    let Some(rp2) = find_matching_delim(s, lp2, b'(', b')') else {
        return false;
    };
    if s[lp2 + 1..rp2].contains(')') {
        return false;
    }
    s[rp2 + 1..].trim().is_empty()
}

// ---------------------------------------------------------------------------
// Category E: Bounds Checks & Error-Return Checks
// ---------------------------------------------------------------------------

pub fn check_cat_e_bounds_check(
    fn_item: &AuditFunction,
    env: &VarEnv,
    _ctx: &TypeContext,
) -> Vec<Finding> {
    let mut findings = Vec::new();
    let body = &fn_item.stripped_body;
    let b = body.as_bytes();
    let n = b.len();

    // E1: Syscall/I/O return checked `== -1` instead of `< 0`
    let mut io_vars: BTreeMap<String, (&str, usize)> = BTreeMap::new();
    for &callee in IO_SYSCALL_FNS {
        for pos in find_word_positions(body, callee) {
            let after = &body[pos + callee.len()..];
            if !after.trim_start().starts_with('(') {
                continue;
            }
            let before = body[..pos].trim_end();
            let Some(before_eq) = before.strip_suffix('=') else {
                continue;
            };
            if before_eq.ends_with(['=', '!', '<', '>']) {
                continue;
            }
            let Some((_, var)) = scan_ident_backwards(before_eq, before_eq.len()) else {
                continue;
            };
            io_vars.insert(var.to_string(), (callee, pos + callee.len()));
        }
    }

    for (var, (callee, call_pos)) in &io_vars {
        let after = &body[*call_pos..];
        let mut eq_match: Option<(usize, usize)> = None;
        for if_pos in find_word_positions(after, "if") {
            let t = after[if_pos + 2..].trim_start();
            if !t.starts_with('(') {
                continue;
            }
            let op = if_pos + 2 + (after[if_pos + 2..].len() - t.len());
            let Some(cp) = find_matching_delim(after, op, b'(', b')') else {
                continue;
            };
            let cond = &after[op + 1..cp];
            if contains_lval_cmp_op(cond, var, &["=="], |r| {
                r.strip_prefix('-')
                    .map(|x| starts_with_word(x.trim_start(), "1"))
                    .unwrap_or(false)
            }) {
                eq_match = Some((if_pos, cp + 1));
                break;
            }
        }
        let Some((eq_start, eq_end)) = eq_match else {
            continue;
        };
        let check_end = (eq_end + 120).min(after.len());
        let mut ce = check_end;
        while ce < after.len() && !after.is_char_boundary(ce) {
            ce += 1;
        }
        if contains_lval_cmp_op(&after[..ce], var, &["<"], |r| starts_with_word(r, "0")) {
            continue;
        }
        let rest_end = (eq_end + 300).min(after.len());
        let mut re_end = rest_end;
        while re_end < after.len() && !after.is_char_boundary(re_end) {
            re_end += 1;
        }
        let rest = &after[eq_end..re_end];
        let used_in_arith = has_var_arith_or_return(rest, var);
        if !used_in_arith {
            continue;
        }
        findings.push(Finding {
            severity: "HIGH".into(),
            category: "CAT_E_BOUNDS_CHECK".into(),
            rule: "syscall_eq_neg1".into(),
            file: fn_item.file.clone(),
            line: line_of_offset(fn_item, call_pos + eq_start),
            function: fn_item.name.clone(),
            message: format!(
                "`{callee}` result `{var}` checked with `== -1` instead of `< 0` before arithmetic/return."
            ),
            snippet: snippet_at(fn_item, call_pos + eq_start),
            suggestion: format!(
                "Check `if ({var} < 0) return -1;` to reject all negative error/invalid offsets."
            ),
        });
    }

    // E2: Unbounded `for (i = 0; ; i++)` with `continue;` bypassing `if (i == K)` exit
    for fp in find_word_positions(body, "for") {
        let after = &body[fp + 3..];
        let trimmed = after.trim_start();
        if !trimmed.starts_with('(') {
            continue;
        }
        let open_p = fp + 3 + (after.len() - trimmed.len());
        let Some(close_p) = find_matching_delim(body, open_p, b'(', b')') else {
            continue;
        };
        let hdr = &body[open_p + 1..close_p];
        let parts: Vec<&str> = hdr.split(';').collect();
        if parts.len() != 3 || !parts[1].trim().is_empty() {
            continue;
        }
        let Some((ivar_raw, init_rhs)) = parts[0].split_once('=') else {
            continue;
        };
        let ivar = ivar_raw.trim();
        if !is_valid_ident(ivar) || init_rhs.trim() != "0" {
            continue;
        }
        let step_t = parts[2].trim();
        let valid_inc = step_t == format!("{ivar}++")
            || step_t == format!("++{ivar}")
            || (step_t.starts_with("++") && step_t[2..].trim() == ivar)
            || (step_t.ends_with("++") && step_t[..step_t.len() - 2].trim() == ivar);
        if !valid_inc {
            continue;
        }
        let after_p = &body[close_p + 1..];
        let t2 = after_p.trim_start();
        if !t2.starts_with('{') {
            continue;
        }
        let open_b = close_p + 1 + (after_p.len() - t2.len());
        let Some(close_b) = find_matching_delim(body, open_b, b'{', b'}') else {
            continue;
        };
        let lbody = &body[open_b + 1..close_b];
        let Some((eq_pos, bound_k)) = find_if_eq_const_exit(lbody, ivar) else {
            continue;
        };
        for cpos in find_word_positions(&lbody[..eq_pos], "continue") {
            if !lbody[cpos + 8..].trim_start().starts_with(';') {
                continue;
            }
            let before_cont = &lbody[..cpos];
            let guarded = contains_lval_cmp_op(before_cont, ivar, &["==", ">="], |r| {
                starts_with_word(r, &bound_k)
            });
            if !guarded {
                findings.push(Finding {
                    severity: "HIGH".into(),
                    category: "CAT_E_BOUNDS_CHECK".into(),
                    rule: "unbounded_loop_continue_bypass".into(),
                    file: fn_item.file.clone(),
                    line: line_of_offset(fn_item, open_b + 1 + cpos),
                    function: fn_item.name.clone(),
                    message: format!(
                        "`continue;` in unbounded `for ({ivar} = 0; ; {ivar}++)` can bypass equality exit `if ({ivar} == {bound_k})` when `{ivar} == {bound_k}`."
                    ),
                    snippet: snippet_at(fn_item, open_b + 1 + cpos),
                    suggestion: format!(
                        "Add `if ({ivar} == {bound_k}) return 0;` before `continue;` (or bound the loop condition `{ivar} <= {bound_k}`)."
                    ),
                });
            }
        }
    }

    // E3: Fixed-size local array indexed by incremented variable without bound check in loop
    for (arr_name, &arr_size) in &env.array_sizes {
        for pos in find_word_positions(body, arr_name) {
            let after = &body[pos + arr_name.len()..];
            let t = after.trim_start();
            if !t.starts_with('[') {
                continue;
            }
            let lb = pos + arr_name.len() + (after.len() - t.len());
            let Some(rb_rel) = body[lb + 1..].find(']') else {
                continue;
            };
            let rb = lb + 1 + rb_rel;
            let after_rb = body[rb + 1..].trim_start();
            if !after_rb.starts_with('=') || after_rb.starts_with("==") {
                continue;
            }
            let inner = body[lb + 1..rb].trim();
            let (idx_var, has_inline_inc) = if let Some(v) = inner.strip_suffix("++") {
                (v.trim(), true)
            } else {
                (inner, false)
            };
            if !is_valid_ident(idx_var) {
                continue;
            }
            let (in_loop, loop_hdr) = inside_loop(body, pos);
            if !in_loop {
                continue;
            }
            let mut near_start = pos.saturating_sub(200);
            while near_start < pos && !body.is_char_boundary(near_start) {
                near_start += 1;
            }
            let mut near_end = (rb + 200).min(n);
            while near_end < n && !body.is_char_boundary(near_end) {
                near_end += 1;
            }
            let nearby = &body[near_start..near_end];
            if !has_inline_inc && !has_increment_of(nearby, idx_var) {
                continue;
            }
            let win = format!("{}\n{loop_hdr}", preceding_window(body, pos, 16));
            let bounded = has_sizeof_arr(&win, arr_name)
                || has_index_bound(&win, idx_var, arr_size);
            if bounded {
                continue;
            }
            findings.push(Finding {
                severity: "HIGH".into(),
                category: "CAT_E_BOUNDS_CHECK".into(),
                rule: "fixed_array_unchecked_inc".into(),
                file: fn_item.file.clone(),
                line: line_of_offset(fn_item, pos),
                function: fn_item.name.clone(),
                message: format!(
                    "Write to fixed-size array `{arr_name}[{arr_size}]` using loop-incremented index `{idx_var}` without a visible `< {arr_size}` / `sizeof({arr_name})` bound check."
                ),
                snippet: snippet_at(fn_item, pos),
                suggestion: format!(
                    "Guard index before writing: `if ({idx_var} >= {arr_size}) return -1;` (or check `< sizeof({arr_name})`)."
                ),
            });
            break;
        }
    }

    findings
}

fn has_var_arith_or_return(rest: &str, var: &str) -> bool {
    for pos in find_word_positions(rest, var) {
        let after = rest[pos + var.len()..].trim_start();
        if after.starts_with("+=")
            || after.starts_with("-=")
            || after.starts_with('+')
            || (after.starts_with('-') && !after.starts_with("->"))
        {
            return true;
        }
        let before = rest[..pos].trim_end();
        if ends_with_word(before, "return") {
            return true;
        }
    }
    false
}

fn find_if_eq_const_exit(lbody: &str, ivar: &str) -> Option<(usize, String)> {
    for if_pos in find_word_positions(lbody, "if") {
        let after = &lbody[if_pos + 2..];
        let trimmed = after.trim_start();
        if !trimmed.starts_with('(') {
            continue;
        }
        let op = if_pos + 2 + (after.len() - trimmed.len());
        let Some(cp) = find_matching_delim(lbody, op, b'(', b')') else {
            continue;
        };
        let cond = lbody[op + 1..cp].trim();
        let Some((lhs, rhs)) = cond.split_once("==") else {
            continue;
        };
        if lhs.trim() != ivar {
            continue;
        }
        let k = rhs.trim();
        if k.is_empty() || !k.bytes().all(|c| c.is_ascii_digit()) {
            continue;
        }
        let tail = lbody[cp + 1..].trim_start();
        if starts_with_word(tail, "return") || starts_with_word(tail, "break") {
            return Some((if_pos, k.to_string()));
        }
    }
    None
}

fn has_increment_of(text: &str, var: &str) -> bool {
    for pos in find_word_positions(text, var) {
        if text[..pos].trim_end().ends_with("++") {
            return true;
        }
        let after = text[pos + var.len()..].trim_start();
        if after.starts_with("++") || after.starts_with("+=") {
            return true;
        }
    }
    false
}

fn has_sizeof_arr(win: &str, arr_name: &str) -> bool {
    for pos in find_word_positions(win, "sizeof") {
        let after = win[pos + 6..].trim_start();
        if let Some(rest) = after.strip_prefix('(') {
            if let Some(cp) = rest.find(')') {
                let inner = rest[..cp].trim().trim_matches(['(', ')']).trim();
                if inner == arr_name {
                    return true;
                }
            }
        }
    }
    false
}

fn has_index_bound(win: &str, idx_var: &str, arr_size: usize) -> bool {
    let s_sz = arr_size.to_string();
    let s_prev = arr_size.saturating_sub(1).to_string();
    if contains_lval_cmp_op(win, idx_var, &["<=", ">=", "==", "<", ">"], |r| {
        starts_with_word(r, &s_sz) || starts_with_word(r, &s_prev)
    }) {
        return true;
    }
    contains_lval_cmp_op(win, idx_var, &["<"], |r| {
        parse_leading_int(r)
            .map(|cval| cval >= 0 && (cval as usize) <= arr_size)
            .unwrap_or(false)
    })
}

// ---------------------------------------------------------------------------
// Category F: Error-Path Memory / Handle Leaks (`NoHeapLeak`)
// ---------------------------------------------------------------------------

fn is_resource_acquire_fn(callee: &str) -> bool {
    OWNED_ACQUIRE_FNS.contains(&callee)
        || callee.ends_with("_open")
        || callee.ends_with("_alloc")
        || callee.ends_with("_new")
        || callee.ends_with("_create")
}

fn is_cleanup_fn_name(name: &str) -> bool {
    let fl = name.to_ascii_lowercase();
    CLEANUP_EXACT_FNS.contains(&fl.as_str())
        || CLEANUP_FN_SUFFIXES.iter().any(|suf| fl.ends_with(suf))
}

fn has_cleanup_of(text: &str, var: &str) -> bool {
    let b = text.as_bytes();
    let n = b.len();
    let mut i = 0;
    while i < n {
        if is_ident_start(b[i]) {
            let st = i;
            i += 1;
            while i < n && is_ident_cont(b[i]) {
                i += 1;
            }
            let callee = &text[st..i];
            if is_cleanup_fn_name(callee) {
                let mut j = i;
                while j < n && b[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j < n && b[j] == b'(' {
                    if let Some(cp) = find_matching_delim(text, j, b'(', b')') {
                        if contains_word(&text[j + 1..cp], var) {
                            return true;
                        }
                    }
                }
            }
        } else {
            i += 1;
        }
    }
    false
}

fn is_deref_lhs(body: &str, match_start: usize) -> bool {
    let b = body.as_bytes();
    if match_start == 0 {
        return false;
    }
    let mut i = match_start;
    while i > 0 && b[i - 1].is_ascii_whitespace() {
        i -= 1;
    }
    if i == 0 {
        return false;
    }
    let last = i - 1;
    if b[last] == b'.' || (last >= 1 && b[last - 1] == b'-' && b[last] == b'>') {
        return true;
    }
    if b[last] != b'*' {
        return false;
    }
    let mut j = last;
    while j > 0 && (b[j - 1] == b'*' || b[j - 1].is_ascii_whitespace()) {
        j -= 1;
    }
    if j == 0 {
        return true;
    }
    let prev = j - 1;
    if is_ident_cont(b[prev]) {
        let mut k = prev;
        while k > 0 && is_ident_cont(b[k - 1]) {
            k -= 1;
        }
        let prev_word = &body[k..=prev];
        return matches!(prev_word, "else" | "do" | "return" | "case");
    }
    true
}

fn cond_guards_var_null(cond: &str, var: &str) -> bool {
    if cond.contains("||") {
        return false;
    }
    for pos in find_word_positions(cond, var) {
        let before = cond[..pos].trim_end();
        // `!var` or `!(var` or `!(var = ...)`
        let before_no_lp = before.trim_end_matches(['(', ' ', '\t']);
        if before_no_lp.ends_with('!') && !before_no_lp.ends_with("!=") {
            return true;
        }
        // `var == NULL|0|(void*)0`
        let after = cond[pos + var.len()..].trim_start();
        if let Some(rhs) = after.strip_prefix("==") {
            let r = rhs.trim_start();
            if starts_with_word(r, "NULL") || starts_with_word(r, "0") || starts_with_void_zero(r) {
                return true;
            }
        }
        // `NULL|0 == var`
        if let Some(lhs) = before.strip_suffix("==") {
            let l = lhs.trim_end();
            if ends_with_word(l, "NULL") || ends_with_word(l, "0") {
                return true;
            }
        }
        // `(var = ...) == NULL|0`
        if before.ends_with('(') && after.starts_with('=') && !after.starts_with("==") {
            if let Some(rp_rel) = after.find(')') {
                let tail = after[rp_rel + 1..].trim_start();
                if let Some(rhs) = tail.strip_prefix("==") {
                    let r = rhs.trim_start();
                    if starts_with_word(r, "NULL") || starts_with_word(r, "0") {
                        return true;
                    }
                }
            }
        }
    }
    false
}

fn is_null_guard_for(body: &str, pos: usize, var: &str) -> bool {
    let stmt_start = body[..pos]
        .rfind([';', '{', '}'])
        .map(|x| x + 1)
        .unwrap_or(0);
    let stmt_before = &body[stmt_start..pos];
    for if_pos in find_word_positions(stmt_before, "if") {
        let after = &stmt_before[if_pos + 2..];
        let t = after.trim_start();
        if !t.starts_with('(') {
            continue;
        }
        let op = if_pos + 2 + (after.len() - t.len());
        if let Some(cp) = find_matching_delim(stmt_before, op, b'(', b')') {
            if cond_guards_var_null(&stmt_before[op + 1..cp], var) {
                return true;
            }
        }
    }

    let b = body.as_bytes();
    let mut stack = Vec::new();
    for (i, &ch) in b.iter().enumerate().take(pos) {
        if ch == b'{' {
            stack.push(i);
        } else if ch == b'}' {
            stack.pop();
        }
    }
    for &open_b in stack.iter().rev() {
        let mut s_idx = open_b.saturating_sub(240);
        while s_idx < open_b && !body.is_char_boundary(s_idx) {
            s_idx += 1;
        }
        let prefix = &body[s_idx..open_b];
        let pr = prefix.trim_end();
        if !pr.ends_with(')') {
            continue;
        }
        let close_p = pr.len() - 1;
        let pb = pr.as_bytes();
        let mut depth = 0usize;
        let mut open_p = None;
        for k in (0..=close_p).rev() {
            if pb[k] == b')' {
                depth += 1;
            } else if pb[k] == b'(' {
                depth -= 1;
                if depth == 0 {
                    open_p = Some(k);
                    break;
                }
            }
        }
        if let Some(op) = open_p {
            if ends_with_word(pr[..op].trim_end(), "if")
                && cond_guards_var_null(&pr[op + 1..close_p], var)
            {
                return true;
            }
        }
    }
    false
}

fn ends_with_nonnull_if(prefix: &str, var: &str) -> bool {
    let pr = prefix.trim_end();
    if !pr.ends_with(')') {
        return false;
    }
    let Some(lp) = pr.rfind('(') else {
        return false;
    };
    if !ends_with_word(pr[..lp].trim_end(), "if") {
        return false;
    }
    let cond = collapse_ws(&pr[lp + 1..pr.len() - 1]);
    cond == var
        || cond == format!("{var} != NULL")
        || cond == format!("{var}!=NULL")
        || cond == format!("{var} != 0")
        || cond == format!("{var}!=0")
        || cond == format!("NULL != {var}")
        || cond == format!("0 != {var}")
}

fn find_unconditional_cleanup(after: &str, var: &str) -> Option<usize> {
    let b = after.as_bytes();
    let n = b.len();
    let mut depth: isize = 0;
    let mut prev_idx = 0usize;
    let mut i = 0usize;

    while i < n {
        if is_ident_start(b[i]) {
            let st = i;
            i += 1;
            while i < n && is_ident_cont(b[i]) {
                i += 1;
            }
            let callee = &after[st..i];
            if !is_cleanup_fn_name(callee) {
                continue;
            }
            let mut j = i;
            while j < n && b[j].is_ascii_whitespace() {
                j += 1;
            }
            if j >= n || b[j] != b'(' {
                continue;
            }
            let Some(cp) = find_matching_delim(after, j, b'(', b')') else {
                continue;
            };
            if !contains_word(&after[j + 1..cp], var) {
                continue;
            }
            for &ch in &b[prev_idx..st] {
                if ch == b'{' {
                    depth += 1;
                } else if ch == b'}' {
                    depth -= 1;
                }
            }
            prev_idx = st;
            if depth > 0 {
                continue;
            }
            let stmt_start = after[..st]
                .rfind([';', '{', '}'])
                .map(|x| x + 1)
                .unwrap_or(0);
            let stmt_prefix = &after[stmt_start..st];
            let has_ctrl = ["if", "else", "while", "for"]
                .iter()
                .any(|kw| contains_word(stmt_prefix, kw));
            if has_ctrl && !ends_with_nonnull_if(stmt_prefix, var) {
                continue;
            }
            return Some(st);
        } else {
            i += 1;
        }
    }
    None
}

fn has_same_block_cleanup(slice_before: &str, var: &str) -> bool {
    let b = slice_before.as_bytes();
    let mut stack = Vec::new();
    for (i, &ch) in b.iter().enumerate() {
        if ch == b'{' {
            stack.push(i);
        } else if ch == b'}' {
            stack.pop();
        }
    }
    let block_start = stack.last().map(|x| x + 1).unwrap_or(0);
    let block_text = &slice_before[block_start..];
    let bb = block_text.as_bytes();
    let n = bb.len();
    let mut out = String::with_capacity(n);
    let mut i = 0;
    while i < n {
        if bb[i] == b'{' {
            if let Some(close_b) = find_matching_delim(block_text, i, b'{', b'}') {
                let mut ps = i.saturating_sub(80);
                while ps < i && !block_text.is_char_boundary(ps) {
                    ps += 1;
                }
                if ends_with_nonnull_if(&block_text[ps..i], var) {
                    out.push_str(&block_text[i + 1..close_b]);
                } else {
                    out.push(' ');
                }
                i = close_b + 1;
                continue;
            }
        }
        out.push(bb[i] as char);
        i += 1;
    }
    has_cleanup_of(&out, var)
}

fn find_ownership_transfer(after: &str, var: &str) -> Option<usize> {
    let mut earliest: Option<usize> = None;
    for pos in find_word_positions(after, var) {
        // Must end in `;`
        if !after[pos + var.len()..].trim_start().starts_with(';') {
            continue;
        }
        // Walk backwards across optional casts `(...)` to find `=`
        let mut j = pos;
        let ab = after.as_bytes();
        loop {
            while j > 0 && ab[j - 1].is_ascii_whitespace() {
                j -= 1;
            }
            if j > 0 && ab[j - 1] == b')' {
                let mut depth = 0usize;
                let mut k = j;
                let mut matched = None;
                while k > 0 {
                    k -= 1;
                    if matches!(ab[k], b';' | b'=') {
                        break;
                    }
                    if ab[k] == b')' {
                        depth += 1;
                    } else if ab[k] == b'(' {
                        depth -= 1;
                        if depth == 0 {
                            matched = Some(k);
                            break;
                        }
                    }
                }
                if let Some(lp) = matched {
                    j = lp;
                    continue;
                }
            }
            break;
        }
        if j == 0 || ab[j - 1] != b'=' || (j >= 2 && matches!(ab[j - 2], b'=' | b'!' | b'<' | b'>')) {
            continue;
        }
        let eq_pos = j - 1;
        let lhs = after[..eq_pos].trim_end();
        let stmt_start = lhs.rfind([';', '{', '}', '\n']).map(|x| x + 1).unwrap_or(0);
        let lhs_expr = lhs[stmt_start..].trim();
        let is_transfer = lhs_expr.contains("->")
            || lhs_expr.contains('.')
            || (lhs_expr.ends_with(']') && lhs_expr.contains('['))
            || is_star_out_param_lhs(lhs_expr);
        if is_transfer {
            earliest = Some(earliest.map_or(stmt_start, |e: usize| e.min(stmt_start)));
        }
    }
    earliest
}

fn is_star_out_param_lhs(lhs: &str) -> bool {
    let s = lhs.trim().trim_matches(['(', ')']).trim();
    if let Some(rest) = s.strip_prefix('*') {
        return is_valid_ident(rest.trim());
    }
    false
}

fn find_container_store(after: &str, var: &str) -> Option<usize> {
    let b = after.as_bytes();
    let n = b.len();
    let mut i = 0;
    while i < n {
        if is_ident_start(b[i]) {
            let st = i;
            i += 1;
            while i < n && is_ident_cont(b[i]) {
                i += 1;
            }
            let callee_low = after[st..i].to_ascii_lowercase();
            let is_container = [
                "add", "push", "insert", "append", "put", "store", "register",
            ]
            .iter()
            .any(|suf| callee_low.ends_with(suf));
            if is_container {
                let mut j = i;
                while j < n && b[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j < n && b[j] == b'(' {
                    if let Some(cp) = find_matching_delim(after, j, b'(', b')') {
                        let args = &after[j + 1..cp];
                        if !args.contains(';') && contains_word(args, var) {
                            return Some(st);
                        }
                    }
                }
            }
        } else {
            i += 1;
        }
    }
    None
}

fn is_error_return_expr(ret_expr: &str, ret_is_ptr: bool) -> bool {
    if matches!(
        ret_expr,
        "NULL" | "((void *)0)" | "(void *)0" | "((void*)0)" | "(void*)0" | "Z_NULL"
    ) {
        return true;
    }
    if ret_is_ptr && ret_expr == "0" {
        return true;
    }
    if let Some(rest) = ret_expr.strip_prefix('-') {
        let digits = rest.trim_start();
        if !digits.is_empty() && digits.bytes().all(|c| c.is_ascii_digit()) {
            return true;
        }
    }
    if (ret_expr.ends_with("_ERR") || ret_expr.ends_with("_ERROR"))
        && ret_expr
            .bytes()
            .all(|c| c.is_ascii_uppercase() || c == b'_')
    {
        return true;
    }
    false
}

pub fn check_cat_f_error_leak(
    fn_item: &AuditFunction,
    env: &VarEnv,
    ctx: &TypeContext,
) -> Vec<Finding> {
    let mut findings = Vec::new();
    let body = &fn_item.stripped_body;
    let b = body.as_bytes();
    let n = b.len();
    let ret_is_ptr = matches!(ctx.classify_type(&fn_item.ret_type), "ptr" | "fnptr");

    // Map every label `foo:` to its end offset
    let mut label_positions: BTreeMap<String, usize> = BTreeMap::new();
    let mut line_start = 0usize;
    for chunk in body.split_inclusive('\n') {
        let trimmed = chunk.trim_start_matches([' ', '\t']);
        let lead = chunk.len() - trimmed.len();
        let tb = trimmed.as_bytes();
        if !tb.is_empty() && is_ident_start(tb[0]) {
            let mut k = 1;
            while k < tb.len() && is_ident_cont(tb[k]) {
                k += 1;
            }
            let lname = &trimmed[..k];
            let rest = &trimmed[k..];
            let r_trim = rest.trim_start();
            if r_trim.starts_with(':') && !r_trim.starts_with("::") {
                if !matches!(lname, "default" | "case") {
                    let colon_off = line_start + lead + k + (rest.len() - r_trim.len()) + 1;
                    label_positions.insert(lname.to_string(), colon_off);
                }
            }
        }
        line_start += chunk.len();
    }

    // Find local resource acquisitions: `var = acquire_fn(...)`
    let mut acquired: Vec<(String, String, usize, usize)> = Vec::new();
    let mut seen_vars: BTreeSet<String> = BTreeSet::new();
    let mut i = 0;
    while i < n {
        if is_ident_start(b[i]) && (i == 0 || !is_ident_cont(b[i - 1])) {
            let var_start = i;
            i += 1;
            while i < n && is_ident_cont(b[i]) {
                i += 1;
            }
            let var = &body[var_start..i];
            if var_start > 0 && matches!(b[var_start - 1], b'>' | b'.') {
                continue;
            }
            let mut j = i;
            while j < n && b[j].is_ascii_whitespace() {
                j += 1;
            }
            if j >= n || b[j] != b'=' || (j + 1 < n && b[j + 1] == b'=') {
                continue;
            }
            j += 1;
            while j < n && b[j].is_ascii_whitespace() {
                j += 1;
            }
            let c_start = j;
            if j >= n || !is_ident_start(b[j]) {
                continue;
            }
            j += 1;
            while j < n && is_ident_cont(b[j]) {
                j += 1;
            }
            let callee = &body[c_start..j];
            let mut k = j;
            while k < n && b[k].is_ascii_whitespace() {
                k += 1;
            }
            if k >= n || b[k] != b'(' {
                continue;
            }
            let acq_end = k + 1;
            if !is_resource_acquire_fn(callee) {
                continue;
            }
            if is_deref_lhs(body, var_start) {
                continue;
            }
            if !OWNED_ACQUIRE_FNS.contains(&callee) && !env.ptr_vars.contains(var) {
                continue;
            }
            if seen_vars.insert(var.to_string()) {
                acquired.push((var.to_string(), callee.to_string(), var_start, acq_end));
            }
        } else {
            i += 1;
        }
    }

    for (var, callee, _acq_start, acq_pos) in &acquired {
        let after = &body[*acq_pos..];
        let mut live_end = after.len();

        if let Some(tpos) = find_ownership_transfer(after, var) {
            live_end = live_end.min(tpos);
        }
        if let Some(cpos) = find_container_store(after, var) {
            live_end = live_end.min(cpos);
        }
        if let Some(upos) = find_unconditional_cleanup(after, var) {
            live_end = live_end.min(upos);
        }
        if let Some(first_lbl) = label_positions
            .values()
            .filter(|&&p| p > *acq_pos)
            .map(|&p| p - *acq_pos)
            .min()
        {
            live_end = live_end.min(first_lbl);
        }

        let live_slice = &after[..live_end];

        // Check `goto <label>;` in `live_slice`
        let mut reported_for_var = false;
        for gpos in find_word_positions(live_slice, "goto") {
            let rest = live_slice[gpos + 4..].trim_start();
            let rb = rest.as_bytes();
            if rb.is_empty() || !is_ident_start(rb[0]) {
                continue;
            }
            let mut k = 1;
            while k < rb.len() && is_ident_cont(rb[k]) {
                k += 1;
            }
            let target = &rest[..k];
            if !rest[k..].trim_start().starts_with(';') {
                continue;
            }
            let Some(&label_pos) = label_positions.get(target) else {
                continue;
            };
            let abs_goto = *acq_pos + gpos;
            if is_null_guard_for(body, abs_goto, var) {
                continue;
            }
            if has_same_block_cleanup(&live_slice[..gpos], var) {
                continue;
            }
            if has_cleanup_of(&body[label_pos..], var) {
                continue;
            }
            findings.push(Finding {
                severity: "HIGH".into(),
                category: "CAT_F_ERROR_LEAK".into(),
                rule: "goto_leak".into(),
                file: fn_item.file.clone(),
                line: line_of_offset(fn_item, abs_goto),
                function: fn_item.name.clone(),
                message: format!(
                    "`goto {target};` leaks resource `{var}` (acquired via `{callee}`) — `{target}:` does not release `{var}`."
                ),
                snippet: snippet_at(fn_item, abs_goto),
                suggestion: format!(
                    "Add a cleanup label releasing `{var}` before `{target}:` (e.g., `fail_{var}: ...;`) and jump there."
                ),
            });
            reported_for_var = true;
            break;
        }
        if reported_for_var {
            continue;
        }

        // Check early error returns
        for rpos in find_word_positions(live_slice, "return") {
            let after_ret = &live_slice[rpos + 6..];
            if !after_ret.starts_with(|c: char| c.is_ascii_whitespace()) {
                continue;
            }
            let Some(semi) = after_ret.find(';') else {
                continue;
            };
            let ret_expr = collapse_ws(&after_ret[..semi]);
            if ret_expr.is_empty() || ret_expr == *var {
                continue;
            }
            if !is_error_return_expr(&ret_expr, ret_is_ptr) {
                continue;
            }
            let abs_ret = *acq_pos + rpos;
            if is_null_guard_for(body, abs_ret, var) {
                continue;
            }
            if has_same_block_cleanup(&live_slice[..rpos], var) {
                continue;
            }
            let sev = if OWNED_ACQUIRE_FNS.contains(&callee.as_str()) {
                "HIGH"
            } else {
                "MEDIUM"
            };
            findings.push(Finding {
                severity: sev.into(),
                category: "CAT_F_ERROR_LEAK".into(),
                rule: "early_return_leak".into(),
                file: fn_item.file.clone(),
                line: line_of_offset(fn_item, abs_ret),
                function: fn_item.name.clone(),
                message: format!(
                    "Early error `return {ret_expr};` leaks resource `{var}` acquired via `{callee}`."
                ),
                snippet: snippet_at(fn_item, abs_ret),
                suggestion: format!(
                    "Release `{var}` before returning (or route through a unified cleanup label)."
                ),
            });
            break;
        }
    }

    findings
}

// ---------------------------------------------------------------------------
// Strict-C17 Comparison Rules (ONLY enabled under `--dialect strict-c17`)
// ---------------------------------------------------------------------------

pub fn check_strict_c17_patterns(
    fn_item: &AuditFunction,
    env: &VarEnv,
    _ctx: &TypeContext,
) -> Vec<Finding> {
    let mut findings = Vec::new();
    let body = &fn_item.stripped_body;
    let b = body.as_bytes();
    let n = b.len();

    // 1a. `NULL + 0`, `NULL - 0`, `NULL - NULL`
    for pos in find_word_positions(body, "NULL") {
        let after = body[pos + 4..].trim_start();
        let matched = if let Some(r) = after.strip_prefix('+') {
            starts_with_word(r.trim_start(), "0")
        } else if let Some(r) = after.strip_prefix('-') {
            let rt = r.trim_start();
            starts_with_word(rt, "0") || starts_with_word(rt, "NULL") || starts_with_void_zero(rt)
        } else {
            false
        };
        if matched {
            findings.push(Finding {
                severity: "LOW".into(),
                category: STRICT_C17_CATEGORY.into(),
                rule: "strict_c17_null_zero_arith".into(),
                file: fn_item.file.clone(),
                line: line_of_offset(fn_item, pos),
                function: fn_item.name.clone(),
                message: "Zero-offset pointer arithmetic or `NULL - NULL` (UB in strict C17, explicitly allowed in ISO C2y N3322 / pragmatic-c2y).".into(),
                snippet: snippet_at(fn_item, pos),
                suggestion: "No patch needed under `--dialect pragmatic-c2y` (WG14 N3322).".into(),
            });
        }
    }

    // 1b. `((void *)0) + 0` / `((void *)0) - 0` / `((void *)0) - NULL`
    for i in 0..n {
        if b[i] == b'(' {
            if let Some(cp) = find_matching_delim(body, i, b'(', b')') {
                let compact: String = body[i..=cp]
                    .chars()
                    .filter(|c| !c.is_ascii_whitespace())
                    .collect();
                if compact == "((void*)0)" {
                    let after = body[cp + 1..].trim_start();
                    let matched = if let Some(r) = after.strip_prefix('+') {
                        starts_with_word(r.trim_start(), "0")
                    } else if let Some(r) = after.strip_prefix('-') {
                        let rt = r.trim_start();
                        starts_with_word(rt, "0")
                            || starts_with_word(rt, "NULL")
                            || starts_with_void_zero(rt)
                    } else {
                        false
                    };
                    if matched {
                        findings.push(Finding {
                            severity: "LOW".into(),
                            category: STRICT_C17_CATEGORY.into(),
                            rule: "strict_c17_null_zero_arith".into(),
                            file: fn_item.file.clone(),
                            line: line_of_offset(fn_item, i),
                            function: fn_item.name.clone(),
                            message: "Zero-offset pointer arithmetic or `NULL - NULL` (UB in strict C17, explicitly allowed in ISO C2y N3322 / pragmatic-c2y).".into(),
                            snippet: snippet_at(fn_item, i),
                            suggestion: "No patch needed under `--dialect pragmatic-c2y` (WG14 N3322).".into(),
                        });
                    }
                }
            }
        }
    }

    // 1c. `p += 0` where `p` is a pointer
    {
        let mut pos = 0;
        while let Some(rel) = body[pos..].find("+=") {
            let op_pos = pos + rel;
            pos = op_pos + 2;
            if let Some((v_start, var)) = scan_ident_backwards(body, op_pos) {
                if env.ptr_vars.contains(var)
                    && starts_with_word(body[op_pos + 2..].trim_start(), "0")
                {
                    findings.push(Finding {
                        severity: "LOW".into(),
                        category: STRICT_C17_CATEGORY.into(),
                        rule: "strict_c17_null_zero_arith".into(),
                        file: fn_item.file.clone(),
                        line: line_of_offset(fn_item, v_start),
                        function: fn_item.name.clone(),
                        message: "Zero-offset pointer arithmetic or `NULL - NULL` (UB in strict C17, explicitly allowed in ISO C2y N3322 / pragmatic-c2y).".into(),
                        snippet: snippet_at(fn_item, v_start),
                        suggestion: "No patch needed under `--dialect pragmatic-c2y` (WG14 N3322).".into(),
                    });
                }
            }
        }
    }

    // 2. Zero-length `memcpy`/`memmove`/`memset`
    for &memfn in &["memcpy", "memmove", "memset"] {
        for pos in find_word_positions(body, memfn) {
            let after = &body[pos + memfn.len()..];
            let trimmed = after.trim_start();
            if !trimmed.starts_with('(') {
                continue;
            }
            let op = pos + memfn.len() + (after.len() - trimmed.len());
            let Some(cp) = find_matching_delim(body, op, b'(', b')') else {
                continue;
            };
            let args = split_top_level_commas(&body[op + 1..cp]);
            if args.len() == 3 && is_zero_literal(&args[2]) {
                findings.push(Finding {
                    severity: "LOW".into(),
                    category: STRICT_C17_CATEGORY.into(),
                    rule: "strict_c17_zero_len_memop".into(),
                    file: fn_item.file.clone(),
                    line: line_of_offset(fn_item, pos),
                    function: fn_item.name.clone(),
                    message: format!(
                        "Zero-length `{memfn}(..., 0)` (UB on NULL in strict C17, explicitly allowed in ISO C2y N3322 / pragmatic-c2y)."
                    ),
                    snippet: snippet_at(fn_item, pos),
                    suggestion: "No patch needed under `--dialect pragmatic-c2y` (WG14 N3322).".into(),
                });
            }
        }
    }

    // 3. Arithmetic right shift `signed_var >> k`
    {
        let mut pos = 0;
        while let Some(rel) = body[pos..].find(">>") {
            let sh_pos = pos + rel;
            pos = sh_pos + 2;
            if sh_pos + 2 < n && b[sh_pos + 2] == b'=' {
                continue;
            }
            let Some((v_start, var)) = scan_ident_backwards(body, sh_pos) else {
                continue;
            };
            if !env.signed_vars.contains(var) {
                continue;
            }
            let rest = body[sh_pos + 2..].trim_start();
            let rhs_len = rest.bytes().take_while(|&c| is_ident_cont(c)).count();
            if rhs_len == 0 {
                continue;
            }
            let rhs = &rest[..rhs_len];
            findings.push(Finding {
                severity: "LOW".into(),
                category: STRICT_C17_CATEGORY.into(),
                rule: "strict_c17_signed_rshift".into(),
                file: fn_item.file.clone(),
                line: line_of_offset(fn_item, v_start),
                function: fn_item.name.clone(),
                message: format!(
                    "Signed right shift `{var} >> {rhs}` (implementation-defined in C17, defined two's-complement in pragmatic-c2y)."
                ),
                snippet: snippet_at(fn_item, v_start),
                suggestion: "No patch needed under `--dialect pragmatic-c2y`.".into(),
            });
        }
    }

    // 4. Object-pointer type-punning casts like `(uint32_t *)buf`
    for i in 0..n {
        if b[i] != b'(' {
            continue;
        }
        let Some(cp) = find_matching_delim(body, i, b'(', b')') else {
            continue;
        };
        let inside = body[i + 1..cp].trim();
        if !is_object_ptr_cast_type(inside) {
            continue;
        }
        let after = &body[cp + 1..];
        let trimmed = after.trim_start();
        let tb = trimmed.as_bytes();
        if tb.is_empty() || !is_ident_start(tb[0]) {
            continue;
        }
        let mut k = 1;
        while k < tb.len() && is_ident_cont(tb[k]) {
            k += 1;
        }
        let expr_end = cp + 1 + (after.len() - trimmed.len()) + k;
        let full = &body[i..expr_end];
        findings.push(Finding {
            severity: "LOW".into(),
            category: STRICT_C17_CATEGORY.into(),
            rule: "strict_c17_ptr_type_pun".into(),
            file: fn_item.file.clone(),
            line: line_of_offset(fn_item, i),
            function: fn_item.name.clone(),
            message: format!(
                "Object-pointer cast `{full}` (strict-aliasing concern in strict C17, allowed under `-fno-strict-aliasing` / pragmatic-c2y)."
            ),
            snippet: snippet_at(fn_item, i),
            suggestion: "No patch needed under `--dialect pragmatic-c2y` (`-fno-strict-aliasing`).".into(),
        });
    }

    findings
}

fn is_object_ptr_cast_type(inside: &str) -> bool {
    let Some(before_star) = inside.strip_suffix('*') else {
        return false;
    };
    let words: Vec<&str> = before_star.split_whitespace().collect();
    let mut idx = 0;
    if words.get(idx) == Some(&"const") {
        idx += 1;
    }
    if words.get(idx) == Some(&"unsigned") {
        idx += 1;
    }
    if idx + 1 != words.len() {
        return false;
    }
    let ty = words[idx];
    matches!(ty, "int" | "short" | "long")
        || ((ty.starts_with("uint") || ty.starts_with("int"))
            && ty.ends_with("_t")
            && ty.len() > 5
            && ty[if ty.starts_with("uint") { 4 } else { 3 }..ty.len() - 2]
                .bytes()
                .all(|c| c.is_ascii_digit()))
}

// ---------------------------------------------------------------------------
// Function & Snippet Drivers
// ---------------------------------------------------------------------------

pub fn audit_function(fn_item: &AuditFunction, ctx: &TypeContext, dialect: &str) -> Vec<Finding> {
    let env = build_var_env(fn_item, ctx);
    let mut findings = Vec::new();
    findings.extend(check_cat_a_signed_overflow(fn_item, &env, ctx));
    findings.extend(check_cat_b_ptr_oob_arith(fn_item, &env, ctx));
    findings.extend(check_cat_c_alloc_overflow(fn_item, &env, ctx));
    findings.extend(check_cat_d_fnptr_cast(fn_item, &env, ctx));
    findings.extend(check_cat_e_bounds_check(fn_item, &env, ctx));
    findings.extend(check_cat_f_error_leak(fn_item, &env, ctx));
    if dialect == "strict-c17" {
        findings.extend(check_strict_c17_patterns(fn_item, &env, ctx));
    }
    findings
}

pub fn sort_findings(findings: &mut [Finding]) {
    findings.sort_by(|a, b| {
        severity_rank(&a.severity)
            .cmp(&severity_rank(&b.severity))
            .then_with(|| a.file.cmp(&b.file))
            .then_with(|| a.line.cmp(&b.line))
            .then_with(|| a.category.cmp(&b.category))
            .then_with(|| a.rule.cmp(&b.rule))
    });
}

pub fn audit_source_snippet(
    code: &str,
    filename: &str,
    is_lean: bool,
    dialect: &str,
) -> Vec<Finding> {
    let stripped = strip_comments_and_strings(code, false);
    let ctx = populate_type_context([stripped.as_str()], is_lean);
    let fpath = Path::new(filename);
    let fns = if is_lean {
        parse_c_lean_functions(fpath, code, &stripped, None)
    } else {
        parse_raw_c_functions(fpath, code, &stripped, None)
    };
    let mut findings = Vec::new();
    for fn_item in &fns {
        findings.extend(audit_function(fn_item, &ctx, dialect));
    }
    sort_findings(&mut findings);
    findings
}
