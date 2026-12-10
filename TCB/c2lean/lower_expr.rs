//! Expression, lvalue, and C literal lowering into ANF `Core.IR`.

use std::collections::{HashMap, HashSet};

use super::ctype::{
    alignof_ctype, compute_offsetof, fn_sig_from_type, int_kind_of, parse_ctype_with,
    sizeof_ctype, type_from_field, type_from_node,
};
use super::ir::{
    builtin_callee_name, int_kind_bounds, is_const_ty, is_unsigned_int_ty, CTy, Expr, FnProto,
    GlobalDef, GlobalInit, RecordLayout, Stmt,
};
use super::json::JsonValue;
use super::lower_init::{check_user_ident, FnLowerCtx};
use super::lower_tu::{collect_tags_in_ty, eval_const_expr, expr_can_trap, init_list_elems};

/// Fold manual C `offsetof` idiom `(size_t)&(((struct T *)0)->f1.f2...)` into its byte offset.
pub(super) fn fold_null_field_offset(
    e: &Expr,
    layouts: &HashMap<String, RecordLayout>,
    seen_field: bool,
) -> Option<u64> {
    match e {
        Expr::NullPtr(_) => if seen_field { Some(0) } else { None },
        Expr::Cast(_, inner) => fold_null_field_offset(inner, layouts, seen_field),
        Expr::FieldAddr(base, tag, fld) => {
            let base_off = fold_null_field_offset(base, layouts, true)?;
            let rec = layouts.get(tag)?;
            let fl = rec.fields.iter().find(|f| f.name == *fld)?;
            Some(base_off + fl.offset as u64)
        }
        _ => None,
    }
}

/// The value of an integer constant as Clang's AST dump prints it (decimal; C spellings with a
/// base prefix or a suffix are accepted too). Text that is not an integer is an error, never 0.
pub(super) fn parse_c_int_literal(s: &str) -> Result<i128, String> {
    let trimmed = s.trim_end_matches(|c| matches!(c, 'u' | 'U' | 'l' | 'L'));
    let parsed = if let Some(hex) = trimmed.strip_prefix("0x").or_else(|| trimmed.strip_prefix("0X")) {
        i128::from_str_radix(hex, 16).or_else(|_| u128::from_str_radix(hex, 16).map(|u| u as i128))
    } else if trimmed.len() > 1 && trimmed.starts_with('0') {
        i128::from_str_radix(&trimmed[1..], 8)
            .or_else(|_| u128::from_str_radix(&trimmed[1..], 8).map(|u| u as i128))
    } else {
        trimmed.parse::<i128>().or_else(|_| trimmed.parse::<u128>().map(|u| u as i128))
    };
    parsed.map_err(|_| format!("integer constant `{s}` is not a number"))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum StrPrefix {
    Narrow,
    Utf8,
    Wide,
    Utf16,
    Utf32,
}

fn split_string_literal_prefix(raw: &str) -> (StrPrefix, &str) {
    if let Some(rest) = raw.strip_prefix("u8\"") {
        (StrPrefix::Utf8, rest)
    } else if let Some(rest) = raw.strip_prefix("L\"") {
        (StrPrefix::Wide, rest)
    } else if let Some(rest) = raw.strip_prefix("u\"") {
        (StrPrefix::Utf16, rest)
    } else if let Some(rest) = raw.strip_prefix("U\"") {
        (StrPrefix::Utf32, rest)
    } else if let Some(rest) = raw.strip_prefix('"') {
        (StrPrefix::Narrow, rest)
    } else {
        (StrPrefix::Narrow, raw)
    }
}

fn is_wide_string_literal(raw: &str) -> bool {
    matches!(
        split_string_literal_prefix(raw).0,
        StrPrefix::Wide | StrPrefix::Utf16 | StrPrefix::Utf32
    )
}

fn hex_digit_val(b: u8) -> Option<u32> {
    match b {
        b'0'..=b'9' => Some((b - b'0') as u32),
        b'a'..=b'f' => Some((b - b'a' + 10) as u32),
        b'A'..=b'F' => Some((b - b'A' + 10) as u32),
        _ => None,
    }
}

fn skip_adjacent_quote(bytes: &[u8], i: usize) -> Option<usize> {
    let mut j = i + 1;
    while j < bytes.len() && bytes[j].is_ascii_whitespace() {
        j += 1;
    }
    if j < bytes.len() && bytes[j] == b'"' {
        Some(j + 1)
    } else {
        None
    }
}

fn push_unicode_code_units(prefix: StrPrefix, cp: u32, out: &mut Vec<u32>) {
    match prefix {
        StrPrefix::Utf16 => {
            if cp <= 0xFFFF {
                out.push(cp);
            } else if cp <= 0x10FFFF {
                let u = cp - 0x10000;
                out.push(0xD800 + (u >> 10));
                out.push(0xDC00 + (u & 0x3FF));
            } else {
                out.push(cp & 0xFFFF);
            }
        }
        _ => out.push(cp),
    }
}

pub(super) fn unescape_c_string(s: &str) -> Vec<u8> {
    let (_, rest) = split_string_literal_prefix(s);
    let mut out = Vec::new();
    let bytes = rest.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'"' {
            if let Some(next_i) = skip_adjacent_quote(bytes, i) {
                i = next_i;
                continue;
            }
            break;
        }
        if bytes[i] == b'\\' && i + 1 < bytes.len() {
            i += 1;
            match bytes[i] {
                b'a' => out.push(0x07),
                b'b' => out.push(0x08),
                b'f' => out.push(0x0c),
                b'n' => out.push(b'\n'),
                b'r' => out.push(b'\r'),
                b't' => out.push(b'\t'),
                b'v' => out.push(0x0b),
                b'\\' => out.push(b'\\'),
                b'"' => out.push(b'"'),
                b'\'' => out.push(b'\''),
                b'?' => out.push(b'?'),
                b'0'..=b'7' => {
                    let mut v = bytes[i] - b'0';
                    let mut cnt = 1;
                    while i + 1 < bytes.len() && cnt < 3 {
                        let c = bytes[i + 1];
                        if (b'0'..=b'7').contains(&c) {
                            v = v.wrapping_mul(8).wrapping_add(c - b'0');
                            i += 1;
                            cnt += 1;
                        } else {
                            break;
                        }
                    }
                    out.push(v);
                }
                b'x' => {
                    let mut v = 0u8;
                    while i + 1 < bytes.len() {
                        if let Some(dv) = hex_digit_val(bytes[i + 1]) {
                            v = v.wrapping_mul(16).wrapping_add(dv as u8);
                            i += 1;
                        } else {
                            break;
                        }
                    }
                    out.push(v);
                }
                b'u' | b'U' => {
                    let want = if bytes[i] == b'u' { 4 } else { 8 };
                    let mut cp = 0u32;
                    let mut cnt = 0;
                    while i + 1 < bytes.len() && cnt < want {
                        if let Some(dv) = hex_digit_val(bytes[i + 1]) {
                            cp = (cp << 4) | dv;
                            i += 1;
                            cnt += 1;
                        } else {
                            break;
                        }
                    }
                    if let Some(ch) = char::from_u32(cp) {
                        let mut buf = [0u8; 4];
                        out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                    }
                }
                other => out.push(other),
            }
        } else {
            out.push(bytes[i]);
        }
        i += 1;
    }
    out
}

pub(super) fn unescape_wide_c_string(s: &str) -> Vec<u32> {
    let (prefix, rest) = split_string_literal_prefix(s);
    let mut out = Vec::new();
    let bytes = rest.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' {
            if let Some(next_i) = skip_adjacent_quote(bytes, i) {
                i = next_i;
                continue;
            }
            break;
        }
        if b == b'\\' && i + 1 < bytes.len() {
            i += 1;
            match bytes[i] {
                b'a' => out.push(0x07),
                b'b' => out.push(0x08),
                b'f' => out.push(0x0c),
                b'n' => out.push(b'\n' as u32),
                b'r' => out.push(b'\r' as u32),
                b't' => out.push(b'\t' as u32),
                b'v' => out.push(0x0b),
                b'\\' => out.push(b'\\' as u32),
                b'"' => out.push(b'"' as u32),
                b'\'' => out.push(b'\'' as u32),
                b'?' => out.push(b'?' as u32),
                b'0'..=b'7' => {
                    let mut v = (bytes[i] - b'0') as u32;
                    let mut cnt = 1;
                    while i + 1 < bytes.len() && cnt < 3 {
                        let c = bytes[i + 1];
                        if (b'0'..=b'7').contains(&c) {
                            v = v.wrapping_mul(8).wrapping_add((c - b'0') as u32);
                            i += 1;
                            cnt += 1;
                        } else {
                            break;
                        }
                    }
                    out.push(v);
                }
                b'x' => {
                    let mut v = 0u32;
                    while i + 1 < bytes.len() {
                        if let Some(dv) = hex_digit_val(bytes[i + 1]) {
                            v = v.wrapping_mul(16).wrapping_add(dv);
                            i += 1;
                        } else {
                            break;
                        }
                    }
                    if prefix == StrPrefix::Utf16 {
                        out.push(v & 0xFFFF);
                    } else {
                        out.push(v);
                    }
                }
                b'u' | b'U' => {
                    let want = if bytes[i] == b'u' { 4 } else { 8 };
                    let mut cp = 0u32;
                    let mut cnt = 0;
                    while i + 1 < bytes.len() && cnt < want {
                        if let Some(dv) = hex_digit_val(bytes[i + 1]) {
                            cp = (cp << 4) | dv;
                            i += 1;
                            cnt += 1;
                        } else {
                            break;
                        }
                    }
                    push_unicode_code_units(prefix, cp, &mut out);
                }
                _ => {
                    if let Some(ch) = rest[i..].chars().next() {
                        push_unicode_code_units(prefix, ch as u32, &mut out);
                        i += ch.len_utf8();
                        continue;
                    }
                }
            }
            i += 1;
        } else if let Some(ch) = rest[i..].chars().next() {
            push_unicode_code_units(prefix, ch as u32, &mut out);
            i += ch.len_utf8();
        } else {
            break;
        }
    }
    out
}

fn parse_c_hex_float_bits(s: &str, is_f32: bool) -> Option<u64> {
    let (neg, rest) = if let Some(r) = s.strip_prefix('-') {
        (true, r)
    } else if let Some(r) = s.strip_prefix('+') {
        (false, r)
    } else {
        (false, s)
    };
    let rest = rest.strip_prefix("0x").or_else(|| rest.strip_prefix("0X"))?;
    let p_idx = rest.find(['p', 'P'])?;
    let (mant_str, exp_str) = (&rest[..p_idx], &rest[p_idx + 1..]);
    let dec_exp: i64 = exp_str.parse().ok()?;
    let (int_hex, frac_hex) = match mant_str.split_once('.') {
        Some((a, b)) => (a, b),
        None => (mant_str, ""),
    };
    let mut sig: u128 = 0;
    let mut exp2: i64 = 0;
    let mut sticky = false;
    let mut any_digit = false;
    for (is_frac, part) in [(false, int_hex), (true, frac_hex)] {
        for b in part.bytes() {
            let d = match b {
                b'0'..=b'9' => (b - b'0') as u128,
                b'a'..=b'f' => (b - b'a' + 10) as u128,
                b'A'..=b'F' => (b - b'A' + 10) as u128,
                _ => return None,
            };
            any_digit = true;
            if sig == 0 {
                if d != 0 {
                    sig = d;
                }
                if is_frac {
                    exp2 = exp2.saturating_sub(4);
                }
            } else if sig < (1u128 << 60) {
                sig = (sig << 4) | d;
                if is_frac {
                    exp2 = exp2.saturating_sub(4);
                }
            } else {
                if d != 0 {
                    sticky = true;
                }
                if !is_frac {
                    exp2 = exp2.saturating_add(4);
                }
            }
        }
    }
    if !any_digit {
        return None;
    }
    let (prec, bias, max_e, min_e, exp_mask, sign_bit): (i64, i64, i64, i64, u64, u64) = if is_f32 {
        (24, 127, 127, -126, 0xff, if neg { 1u64 << 31 } else { 0 })
    } else {
        (53, 1023, 1023, -1022, 0x7ff, if neg { 1u64 << 63 } else { 0 })
    };
    if sig == 0 {
        return Some(sign_bit);
    }
    let msb = 127 - sig.leading_zeros() as i64;
    let mut e = msb.saturating_add(exp2).saturating_add(dec_exp);
    let rshift = if e >= min_e {
        msb - (prec - 1)
    } else {
        (min_e - e).saturating_add(msb - (prec - 1))
    };
    let mut mant: u128 = if rshift <= 0 {
        sig << ((-rshift) as u32)
    } else if rshift >= 128 {
        0
    } else {
        let rs = rshift as u32;
        let q = sig >> rs;
        let guard = (sig >> (rs - 1)) & 1;
        let low_mask = if rs >= 2 { (1u128 << (rs - 1)) - 1 } else { 0 };
        let rem = (sig & low_mask) != 0 || sticky;
        if guard == 1 && (rem || (q & 1) == 1) {
            q + 1
        } else {
            q
        }
    };
    let frac_mask = (1u64 << ((prec - 1) as u32)) - 1;
    if e >= min_e {
        if mant == (1u128 << (prec as u32)) {
            mant >>= 1;
            e += 1;
        }
        if e > max_e {
            Some(sign_bit | (exp_mask << ((prec - 1) as u32)))
        } else {
            Some(sign_bit | (((e + bias) as u64) << ((prec - 1) as u32)) | ((mant as u64) & frac_mask))
        }
    } else if mant == (1u128 << ((prec - 1) as u32)) {
        Some(sign_bit | (1u64 << ((prec - 1) as u32)))
    } else {
        Some(sign_bit | (mant as u64))
    }
}

/// The bits of a floating constant as Clang's AST dump prints it: a decimal or hexadecimal
/// number, or `+Inf` for a constant beyond the range of its type (C17 6.4.4.2p3 lets the
/// implementation choose the largest value or the next one up; Clang chooses infinity).
/// Text that is neither is an error, never 0.
pub(super) fn parse_c_float_bits(raw: &str, ty: &CTy) -> Result<(&'static str, u64), String> {
    let is_f32 = matches!(ty.unqual(), CTy::Flt("f32"));
    let inf = match raw.trim() {
        "+Inf" | "Inf" => Some(false),
        "-Inf" => Some(true),
        _ => None,
    };
    if let Some(neg) = inf {
        return Ok(if is_f32 {
            ("f32", (if neg { f32::NEG_INFINITY } else { f32::INFINITY }).to_bits() as u64)
        } else {
            ("f64", (if neg { f64::NEG_INFINITY } else { f64::INFINITY }).to_bits())
        });
    }
    let trimmed = raw.trim().trim_end_matches(|c| matches!(c, 'f' | 'F' | 'l' | 'L'));
    if !trimmed.bytes().any(|b| b.is_ascii_digit()) {
        return Err(format!("floating constant `{raw}` is not a number"));
    }
    let bad = |_| format!("floating constant `{raw}` is not a number");
    let is_hex = trimmed.starts_with("0x")
        || trimmed.starts_with("0X")
        || trimmed.starts_with("+0x")
        || trimmed.starts_with("+0X")
        || trimmed.starts_with("-0x")
        || trimmed.starts_with("-0X");
    match ty.unqual() {
        CTy::Flt("f32") => {
            if is_hex {
                return parse_c_hex_float_bits(trimmed, true)
                    .map(|bits| ("f32", bits))
                    .ok_or_else(|| format!("hexadecimal floating constant `{raw}` is not a number"));
            }
            let v: f32 = trimmed.parse().map_err(bad)?;
            Ok(("f32", v.to_bits() as u64))
        }
        _ => {
            if is_hex {
                return parse_c_hex_float_bits(trimmed, false)
                    .map(|bits| ("f64", bits))
                    .ok_or_else(|| format!("hexadecimal floating constant `{raw}` is not a number"));
            }
            let v: f64 = trimmed.parse().map_err(bad)?;
            Ok(("f64", v.to_bits()))
        }
    }
}

fn promote_inc_ty(elem_ty: &CTy, bit_width: Option<usize>) -> CTy {
    if let Some(bw) = bit_width {
        if bw < 32 {
            return CTy::Int("i32");
        }
        return elem_ty.unqual().clone();
    }
    match elem_ty.unqual() {
        CTy::Bool | CTy::Int("i8" | "u8" | "i16" | "u16") => CTy::Int("i32"),
        other => other.clone(),
    }
}

fn build_compound_binop(
    bop: &'static str,
    cur_expr: Expr,
    elem_ty: &CTy,
    re: Expr,
    comp_lhs_ty: Option<&CTy>,
    comp_res_ty: Option<&CTy>,
) -> Expr {
    let eu = elem_ty.unqual();
    let lhs_ty = comp_lhs_ty.map(|t| t.unqual()).unwrap_or(eu);
    let res_ty = comp_res_ty.map(|t| t.unqual()).unwrap_or(lhs_ty);
    let lhs_e = if lhs_ty == eu {
        cur_expr
    } else {
        Expr::Cast(lhs_ty.clone(), Box::new(cur_expr))
    };
    let raw = Expr::Binary(bop, Box::new(lhs_e), Box::new(re), res_ty.clone());
    if res_ty == eu {
        raw
    } else {
        Expr::Cast(eu.clone(), Box::new(raw))
    }
}

pub(super) fn one_expr_for_type(ty: &CTy) -> Expr {
    match ty.unqual() {
        CTy::Flt("f32") => Expr::FltLit("f32", 1.0_f32.to_bits() as u64),
        CTy::Flt("f64") => Expr::FltLit("f64", 1.0_f64.to_bits()),
        _ => Expr::IntLit(int_kind_of(ty), 1),
    }
}

pub(super) fn normalize_int_for_kind(v: i128, k: &str) -> i128 {
    match k {
        "i8" => v as i8 as i128,
        "u8" => v as u8 as i128,
        "i16" => v as i16 as i128,
        "u16" => v as u16 as i128,
        "i32" => v as i32 as i128,
        "u32" => v as u32 as i128,
        "i64" => v as i64 as i128,
        "u64" => v as u64 as i128,
        _ => v,
    }
}

pub(super) fn zero_expr_for_type(ty: &CTy) -> Expr {
    match ty.unqual() {
        CTy::Bool => Expr::Cast(CTy::Bool, Box::new(Expr::IntLit("i32", 0))),
        CTy::Int(k) => Expr::IntLit(k, 0),
        CTy::Flt(k) => Expr::FltLit(k, 0),
        CTy::Ptr(p) => Expr::NullPtr((**p).clone()),
        CTy::FnPtr { .. } => Expr::Cast(ty.unqual().clone(), Box::new(Expr::IntLit("i32", 0))),
        _ => Expr::IntLit("i32", 0),
    }
}


fn lvalue_reaches_temp(node: &JsonValue) -> bool {
    match node.get_str("kind").unwrap_or("") {
        "MaterializeTemporaryExpr" => true,
        "ParenExpr" | "ExprWithCleanups" => node
            .get_array("inner")
            .and_then(|v| v.first())
            .map(lvalue_reaches_temp)
            .unwrap_or(false),
        "MemberExpr" if !node.get_bool("isArrow").unwrap_or(false) => node
            .get_array("inner")
            .and_then(|v| v.first())
            .map(lvalue_reaches_temp)
            .unwrap_or(false),
        "ArraySubscriptExpr" => node
            .get_array("inner")
            .map(|cs| cs.iter().any(is_temp_array_decay))
            .unwrap_or(false),
        _ => false,
    }
}

fn is_temp_array_decay(node: &JsonValue) -> bool {
    match node.get_str("kind").unwrap_or("") {
        "ParenExpr" | "ExprWithCleanups" => node
            .get_array("inner")
            .and_then(|v| v.first())
            .map(is_temp_array_decay)
            .unwrap_or(false),
        "ImplicitCastExpr" if node.get_str("castKind") == Some("ArrayToPointerDecay") => node
            .get_array("inner")
            .and_then(|v| v.first())
            .map(lvalue_reaches_temp)
            .unwrap_or(false),
        _ => false,
    }
}

impl<'a> FnLowerCtx<'a> {
    fn is_wide_str_node(&self, raw: &str, ty: &CTy) -> bool {
        is_wide_string_literal(raw)
            || matches!(
                ty.unqual(),
                CTy::Array(elem, _) if !matches!(elem.unqual(), CTy::Int("i8" | "u8"))
            )
    }

    fn hoist_wide_string_literal(&mut self, raw: &str, ty: &CTy) -> Expr {
        let (prefix, _) = split_string_literal_prefix(raw);
        let units = unescape_wide_c_string(raw);
        let (elem_ty, arr_len) = match ty.unqual() {
            CTy::Array(elem, n) => {
                let len = if *n > 0 { *n } else { units.len() + 1 };
                ((**elem).unqual().clone(), len)
            }
            _ => {
                let elem = match prefix {
                    StrPrefix::Utf16 => CTy::Int("u16"),
                    StrPrefix::Utf32 => CTy::Int("u32"),
                    _ => CTy::Int("i32"),
                };
                (elem, units.len() + 1)
            }
        };
        let ek = int_kind_of(&elem_ty);
        let mut init_elems = Vec::with_capacity(arr_len.min(units.len() + 1));
        for &u in units.iter().take(arr_len) {
            init_elems.push(GlobalInit::Expr(Expr::IntLit(
                ek,
                normalize_int_for_kind(u as i128, ek),
            )));
        }
        if init_elems.len() < arr_len {
            init_elems.push(GlobalInit::Expr(Expr::IntLit(ek, 0)));
        }
        let global_ty = CTy::Array(Box::new(CTy::Const(Box::new(elem_ty))), arr_len);
        let idx = self.hoisted_globals.len();
        let gname = format!("__wstr_{}_{}", self.cur_fn_name, idx);
        self.hoisted_globals.push(GlobalDef {
            is_static: true,
            name: gname.clone(),
            ty: global_ty.clone(),
            is_const: true,
            init: Some(GlobalInit::List(init_elems)),
        });
        Expr::AddrOfGlobal(Some(self.tu_id.to_string()), gname, global_ty)
    }

    /// One walk over a function body, in source order, before it is lowered:
    /// - the name of every local that must live in a stack block: its address is taken (`&x`,
    ///   `x.m`) or it is a struct, union or array. The decision is per name for the whole function,
    ///   so two locals of one name in different blocks are both stack objects if either must be;
    /// - a name for every label, by declaration id. Labels of one function have one name space
    ///   (C17 6.2.3), but GNU `__label__` declares block-local labels, so two labels can share a
    ///   spelling: the second and later ones are renamed `<name>__<n>`.
    pub(super) fn collect_addr_taken(&mut self, root: &JsonValue) {
        let mut stack = vec![root];
        let mut label_count: HashMap<String, usize> = HashMap::new();
        while let Some(node) = stack.pop() {
            if node.get_str("kind") == Some("LabelStmt") {
                if let (Some(did), Some(lname)) = (node.get_str("declId"), node.get_str("name")) {
                    if !self.label_names.contains_key(did) {
                        let n = label_count.entry(lname.to_string()).or_insert(0);
                        let unique = if *n == 0 { lname.to_string() } else { format!("{lname}__{n}") };
                        *n += 1;
                        self.label_names.insert(did.to_string(), unique);
                    }
                }
            }
            if node.get_str("kind") == Some("VarDecl") {
                if let (Some(name), Ok(ty)) = (node.get_str("name"), type_from_node(node, self.typedefs)) {
                    if matches!(ty.unqual(), CTy::Struct(_) | CTy::Union(_) | CTy::Array(_, _)) {
                        self.addr_taken.insert(name.to_string());
                    }
                }
            }
            if node.get_str("kind") == Some("UnaryOperator") && node.get_str("opcode") == Some("&") {
                if let Some(child) = node.get_array("inner").and_then(|v| v.first()) {
                    let mut cur = child;
                    while cur.get_str("kind") == Some("ParenExpr") {
                        if let Some(c) = cur.get_array("inner").and_then(|v| v.first()) {
                            cur = c;
                        } else {
                            break;
                        }
                    }
                    if cur.get_str("kind") == Some("DeclRefExpr") {
                        if let Some(name) = cur.get("referencedDecl").and_then(|d| d.get_str("name")) {
                            self.addr_taken.insert(name.to_string());
                        }
                    }
                }
            }
            if node.get_str("kind") == Some("MemberExpr") && !node.get_bool("isArrow").unwrap_or(false) {
                if let Some(child) = node.get_array("inner").and_then(|v| v.first()) {
                    if child.get_str("kind") == Some("DeclRefExpr") {
                        if let Some(name) = child.get("referencedDecl").and_then(|d| d.get_str("name")) {
                            self.addr_taken.insert(name.to_string());
                        }
                    }
                }
            }
            if let Some(children) = node.get_array("inner") {
                for c in children.iter().rev() {
                    stack.push(c);
                }
            }
        }
    }

    /// The name `collect_addr_taken` gave the label a `LabelStmt` (by `declId`) or a `GotoStmt`
    /// (by `targetLabelDeclId`) refers to.
    pub(super) fn label_name(&self, node: &JsonValue, id_key: &str) -> Result<String, String> {
        let id = node
            .get_str(id_key)
            .ok_or_else(|| format!("{} without `{id_key}`", node.get_str("kind").unwrap_or("statement")))?;
        self.label_names
            .get(id)
            .cloned()
            .ok_or_else(|| format!("label `{id}` is not defined in function `{}`", self.cur_fn_name))
    }

    /// Lower an lvalue expression to its pointer address `(pre_stmts, addr_expr, elem_ty)`.

    pub(super) fn lower_lvalue(&mut self, node: &JsonValue) -> Result<(Vec<Stmt>, Expr, CTy), String> {
        let kind = node.get_str("kind").unwrap_or("");
        let ty = type_from_node(node, self.typedefs)?;
        match kind {
            "ParenExpr" | "PredefinedExpr" | "ExprWithCleanups" => {
                let inner = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .ok_or("empty ParenExpr/PredefinedExpr/ExprWithCleanups")?;
                self.lower_lvalue(inner)
            }
            // A cast that leaves an lvalue an lvalue only changes qualifiers.
            "ImplicitCastExpr" | "CStyleCastExpr" => {
                let cast_kind = node.get_str("castKind").unwrap_or("");
                if !matches!(cast_kind, "NoOp" | "AtomicToNonAtomic" | "NonAtomicToAtomic") {
                    return Err(format!("cast kind `{cast_kind}` of an lvalue is not supported"));
                }
                let inner = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .ok_or("empty lvalue cast")?;
                self.lower_lvalue(inner)
            }

            "GenericSelectionExpr" => {
                let children = node.get_array("inner").ok_or("GenericSelectionExpr empty")?;
                let sel = children
                    .iter()
                    .find(|c| c.get_bool("selected") == Some(true))
                    .ok_or("GenericSelectionExpr missing selected association")?;
                let expr = sel
                    .get_array("inner")
                    .and_then(|v| v.last())
                    .ok_or("GenericSelectionExpr selected association empty")?;
                self.lower_lvalue(expr)
            }
            "DeclRefExpr" => {
                let ref_decl = node.get("referencedDecl");
                let name = ref_decl
                    .and_then(|d| d.get_str("name"))
                    .ok_or("DeclRefExpr missing name")?
                    .to_string();
                if ref_decl.and_then(|d| d.get_str("kind")) == Some("FunctionDecl") {
                    let (ret, params, variadic) = match self.fn_sigs.get(&name).cloned() {
                        Some(sig) => sig,
                        None => fn_sig_from_type(node, self.typedefs)?,
                    };
                    let tu = if self.static_fns.contains(&name) {
                        Some(self.tu_id.to_string())
                    } else {
                        None
                    };
                    let fty = CTy::FnPtr {
                        ret: Box::new(ret.clone()),
                        params: params.clone(),
                        variadic,
                    };
                    return Ok((
                        vec![],
                        Expr::AddrOfFn {
                            tu,
                            name,
                            ret,
                            params,
                            variadic,
                        },
                        fty,
                    ));
                }
                if let Some(mapped) = self.local_static_map.get(&name).cloned() {
                    Ok((vec![], Expr::AddrOfGlobal(Some(self.tu_id.to_string()), mapped, ty.clone()), ty))
                } else if self.local_set.contains(&name) {
                    self.addr_taken.insert(name.clone());
                    Ok((vec![], Expr::AddrOfLocal(name, ty.clone()), ty))
                } else {
                    let tu = if self.static_globals.contains(&name) {
                        Some(self.tu_id.to_string())
                    } else {
                        None
                    };
                    Ok((vec![], Expr::AddrOfGlobal(tu, name, ty.clone()), ty))
                }
            }
            "StringLiteral" => {
                let raw = node.get_str("value").unwrap_or("\"\"");
                if self.is_wide_str_node(raw, &ty) {
                    let expr = self.hoist_wide_string_literal(raw, &ty);
                    Ok((vec![], expr, ty))
                } else {
                    Ok((vec![], Expr::StrLit(unescape_c_string(raw)), ty))
                }
            }
            "CompoundLiteralExpr" => {
                let child = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .ok_or("CompoundLiteralExpr empty")?;
                collect_tags_in_ty(&ty, self.used_tags);
                let tmp = self.fresh_addr_tmp_qual(ty.clone());
                let addr = Expr::AddrOfLocal(tmp.clone(), ty.clone());
                let mut pre = self.lower_init_into_lvalue(addr.clone(), &ty, child, false)?;
                if self.ty_needs_seal(&ty) {
                    pre.push(Stmt::SealLocal(tmp));
                }
                Ok((pre, addr, ty))
            }
            "MaterializeTemporaryExpr" => {
                let child = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .ok_or("MaterializeTemporaryExpr empty")?;
                collect_tags_in_ty(&ty, self.used_tags);
                let tmp = self.fresh_temp_obj(ty.clone());
                let addr = Expr::AddrOfLocal(tmp.clone(), ty.clone());
                let mut pre = self.lower_init_into_lvalue(addr.clone(), &ty, child, false)?;
                pre.push(Stmt::SealLocal(tmp));
                let ret_ty = if is_const_ty(&ty) {
                    ty
                } else {
                    CTy::Const(Box::new(ty))
                };
                Ok((pre, addr, ret_ty))
            }
            "UnaryOperator" if node.get_str("opcode") == Some("__extension__") => {
                let inner = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .ok_or("empty __extension__ lvalue")?;
                self.lower_lvalue(inner)
            }
            "UnaryOperator" if node.get_str("opcode") == Some("*") => {
                let inner = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .ok_or("empty deref")?;
                let (pre, ptr_expr) = self.lower_expr(inner)?;
                Ok((pre, ptr_expr, ty))
            }
            "MemberExpr" => {
                let field = node.get_str("name").ok_or("MemberExpr missing name")?.to_string();
                let is_arrow = node.get_bool("isArrow").unwrap_or(false);
                let base_node = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .ok_or("MemberExpr missing base")?;
                // Anonymous struct/union hop (`field == ""`): layout flattens inner fields directly
                // onto the enclosing named record, so pass the base pointer & enclosing tag through.
                if field.is_empty() {
                    return if is_arrow {
                        let base_ty = type_from_node(base_node, self.typedefs)?;
                        let (pre, base_expr) = self.lower_expr(base_node)?;
                        let rec_ty = match base_ty.unqual() {
                            CTy::Ptr(inner) => inner.as_ref().clone(),
                            other => other.clone(),
                        };
                        Ok((pre, base_expr, rec_ty))
                    } else {
                        self.lower_lvalue(base_node)
                    };
                }
                let (pre, base_ptr, tag, base_const) = if is_arrow {
                    let base_ty = type_from_node(base_node, self.typedefs)?;
                    let tag = base_ty
                        .record_tag()
                        .ok_or_else(|| format!("MemberExpr arrow on non-record type: {base_ty:?}"))?;
                    let (pre, base_expr) = self.lower_expr(base_node)?;
                    (pre, base_expr, tag, false)
                } else {
                    let (pre, addr_expr, base_ty) = self.lower_lvalue(base_node)?;
                    let base_const = is_const_ty(&base_ty);
                    let tag = base_ty
                        .record_tag()
                        .ok_or_else(|| format!("MemberExpr dot on non-record type: {base_ty:?}"))?;
                    (pre, addr_expr, tag, base_const)
                };
                self.used_tags.insert(tag.clone());
                let out_ty = if base_const && !is_const_ty(&ty) {
                    CTy::Const(Box::new(ty))
                } else {
                    ty
                };
                Ok((pre, Expr::FieldAddr(Box::new(base_ptr), tag, field), out_ty))
            }
            "ArraySubscriptExpr" => {
                let children = node.get_array("inner").ok_or("ArraySubscriptExpr empty")?;
                if children.len() < 2 {
                    return Err("ArraySubscriptExpr < 2 children".to_string());
                }
                let t0 = type_from_node(&children[0], self.typedefs)?;
                let (ptr_n, idx_n) = if t0.is_ptr_like() {
                    (&children[0], &children[1])
                } else {
                    (&children[1], &children[0])
                };
                let elem_is_temp = is_temp_array_decay(ptr_n);
                let (mut pre1, pe) = self.lower_expr(ptr_n)?;
                let (pre2, ie) = self.lower_expr(idx_n)?;
                pre1.extend(pre2);
                let out_ty = if elem_is_temp && !is_const_ty(&ty) {
                    CTy::Const(Box::new(ty.clone()))
                } else {
                    ty.clone()
                };
                Ok((pre1, Expr::PtrAdd(Box::new(pe), ty, Box::new(ie)), out_ty))
            }
            other => Err(format!("unsupported lvalue AST node: {other}")),
        }
    }

    fn is_direct_local_var(&self, node: &JsonValue) -> Option<String> {
        let mut cur = node;
        while cur.get_str("kind") == Some("ParenExpr") {
            cur = cur.get_array("inner")?.first()?;
        }
        if cur.get_str("kind") == Some("DeclRefExpr") {
            let name = cur.get("referencedDecl")?.get_str("name")?;
            if !self.local_static_map.contains_key(name)
                && self.local_set.contains(name)
                && !self.addr_taken.contains(name)
            {
                return Some(name.to_string());
            }
        }
        None
    }

    /// Lower the struct/union assignment `lhs = rhs` to its effect. Returns the statements with
    /// the address and type of the left operand.
    fn lower_struct_assign(
        &mut self,
        lhs_n: &JsonValue,
        rhs_n: &JsonValue,
    ) -> Result<(Vec<Stmt>, Expr, CTy), String> {
        let (mut stmts, addr, elem_ty) = self.lower_lvalue(lhs_n)?;
        collect_tags_in_ty(&elem_ty, self.used_tags);
        stmts.extend(self.lower_init_into_lvalue(addr.clone(), &elem_ty, rhs_n, false)?);
        Ok((stmts, addr, elem_ty))
    }

    /// Lower an expression evaluated only for its effects: an expression statement, an operand
    /// of a cast to `void`, the left operand of a comma. A scalar that can trap is still
    /// computed. A struct/union assignment is performed without reading its value back.
    pub(super) fn lower_discarded(&mut self, node: &JsonValue) -> Result<Vec<Stmt>, String> {
        let ty = type_from_node(node, self.typedefs)?;
        let is_agg = matches!(ty.unqual(), CTy::Struct(_) | CTy::Union(_));
        let inner = self.unwrap_parens(node);
        if is_agg
            && inner.get_str("kind") == Some("BinaryOperator")
            && inner.get_str("opcode") == Some("=")
        {
            if let Some([lhs_n, rhs_n]) = inner.get_array("inner") {
                return Ok(self.lower_struct_assign(lhs_n, rhs_n)?.0);
            }
        }
        let (mut pre, e) = self.lower_expr(node)?;
        if !ty.is_void()
            && !is_agg
            && !matches!(ty.unqual(), CTy::Array(_, _))
            && expr_can_trap(&e, &self.gen_temps)
        {
            let tmp = self.fresh_tmp(ty);
            pre.push(Stmt::SetLocal(tmp, e));
        }
        Ok(pre)
    }

    /// Lower any expression into `(hoisted_stmts, pure_expr)`.
    pub(super) fn lower_expr(&mut self, node: &JsonValue) -> Result<(Vec<Stmt>, Expr), String> {
        let kind = node.get_str("kind").unwrap_or("");
        let ty = type_from_node(node, self.typedefs)?;
        match kind {
            "ParenExpr" | "PredefinedExpr" => {
                let inner = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .ok_or("empty ParenExpr/PredefinedExpr")?;
                self.lower_expr(inner)
            }
            "ExprWithCleanups" => {
                let inner = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .ok_or("empty ExprWithCleanups")?;
                self.temp_scopes.push(Vec::new());
                let res = self.lower_expr(inner);
                let temps = self.temp_scopes.pop().unwrap_or_default();
                let (mut pre, e) = res?;
                if temps.is_empty() {
                    return Ok((pre, e));
                }
                if !ty.is_void() && !matches!(ty.unqual(), CTy::Array(_, _)) {
                    let res_tmp = self.fresh_tmp(ty.clone());
                    pre.push(Stmt::SetLocal(res_tmp.clone(), e));
                    let scoped = Stmt::Scope(temps, Box::new(Stmt::seq_all(pre)));
                    Ok((vec![scoped], Expr::Var(res_tmp, ty)))
                } else {
                    let scoped = Stmt::Scope(temps, Box::new(Stmt::seq_all(pre)));
                    Ok((vec![scoped], e))
                }
            }
            "ConstantExpr" => {
                let inner = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .ok_or("empty ConstantExpr")?;
                if matches!(ty.unqual(), CTy::Int(_) | CTy::Bool) {
                    if let Some(val) = node.get_str("value") {
                        if inner.get_str("kind") == Some("OffsetOfExpr")
                            || inner.get_str("kind") == Some("GenericSelectionExpr")
                        {
                            return Ok((vec![], Expr::IntLit(int_kind_of(&ty), parse_c_int_literal(val)?)));
                        }
                    }
                }
                match self.lower_expr(inner) {
                    Ok(res) => Ok(res),
                    Err(e) => {
                        if let Some(val) = node.get_str("value") {
                            if matches!(ty.unqual(), CTy::Int(_) | CTy::Bool) {
                                return Ok((vec![], Expr::IntLit(int_kind_of(&ty), parse_c_int_literal(val)?)));
                            }
                        }
                        Err(e)
                    }
                }
            }
            "OpaqueValueExpr" => {
                if let Some(e) = self.opaque_vals.last() {
                    Ok((vec![], e.clone()))
                } else if let Some(inner) = node.get_array("inner").and_then(|v| v.first()) {
                    self.lower_expr(inner)
                } else {
                    Err("OpaqueValueExpr with no active binding".to_string())
                }
            }
            "IntegerLiteral" => {
                let raw = node.get_str("value").ok_or("IntegerLiteral without a value")?;
                let v = parse_c_int_literal(raw)?;
                Ok((vec![], Expr::IntLit(int_kind_of(&ty), v)))
            }
            "FloatingLiteral" => {
                let raw = node.get_str("value").ok_or("FloatingLiteral without a value")?;
                let (fk, bits) = parse_c_float_bits(raw, &ty)?;
                Ok((vec![], Expr::FltLit(fk, bits)))
            }
            "ImplicitValueInitExpr" => Ok((vec![], zero_expr_for_type(&ty))),
            "CharacterLiteral" => {
                let ek = int_kind_of(&ty);
                let raw = node.get_i64("value").ok_or("CharacterLiteral without a value")?;
                let v = normalize_int_for_kind(raw as i128, ek);
                Ok((vec![], Expr::IntLit(ek, v)))
            }
            "StringLiteral" => {
                let raw = node.get_str("value").unwrap_or("\"\"");
                if self.is_wide_str_node(raw, &ty) {
                    Ok((vec![], self.hoist_wide_string_literal(raw, &ty)))
                } else {
                    Ok((vec![], Expr::StrLit(unescape_c_string(raw))))
                }
            }
            "GenericSelectionExpr" => {
                let children = node.get_array("inner").ok_or("GenericSelectionExpr empty")?;
                let sel = children
                    .iter()
                    .find(|c| c.get_bool("selected") == Some(true))
                    .ok_or("GenericSelectionExpr missing selected association")?;
                let expr = sel
                    .get_array("inner")
                    .and_then(|v| v.last())
                    .ok_or("GenericSelectionExpr selected association empty")?;
                self.lower_expr(expr)
            }
            "VAArgExpr" => {
                let child = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .ok_or("VAArgExpr empty")?;
                let (mut pre, ap) = self.lower_expr(child)?;
                let tmp = self.fresh_tmp(ty.clone());
                pre.push(Stmt::SetLocal(tmp.clone(), Expr::VaArg(Box::new(ap), ty.clone())));
                Ok((pre, Expr::Var(tmp, ty)))
            }
            "OffsetOfExpr" => {
                let id = node.get_str("id").unwrap_or("");
                let (type_text, member_path) = self
                    .offsetofs
                    .get(id)
                    .ok_or_else(|| format!("OffsetOfExpr missing source metadata for id `{id}`"))?;
                let root_ty = parse_ctype_with(type_text, self.typedefs)?;
                if let Some(tag) = root_ty.record_tag() {
                    self.used_tags.insert(tag);
                }
                let off = compute_offsetof(&root_ty, member_path, self.layouts, self.typedefs)
                    .ok_or_else(|| {
                        format!("cannot compute offsetof({type_text}, {member_path})")
                    })?;
                self.const_asserts.insert(
                    format!("__builtin_offsetof({type_text}, {member_path})"),
                    off as i128,
                );
                Ok((vec![], Expr::IntLit("u64", off as i128)))
            }
            "AtomicExpr" => {
                let name = node.get_str("name").ok_or("AtomicExpr missing name")?.to_string();
                let children = node.get_array("inner").ok_or("AtomicExpr empty")?;
                let mut stmts = Vec::new();
                let mut raw_args = Vec::new();
                let mut raw_tys = Vec::new();
                for c in children {
                    let (pre, e) = self.lower_expr(c)?;
                    stmts.extend(pre);
                    raw_args.push(e);
                    raw_tys.push(type_from_node(c, self.typedefs)?);
                }
                // Clang AST stores 3-arg atomic ops as [ptr, order, val], while C source takes (ptr, val, order)!
                let (args, ptys) = if raw_args.len() == 3
                    && matches!(
                        name.as_str(),
                        "__c11_atomic_fetch_add"
                            | "__c11_atomic_fetch_sub"
                            | "__c11_atomic_fetch_and"
                            | "__c11_atomic_fetch_or"
                            | "__c11_atomic_fetch_xor"
                            | "__c11_atomic_store"
                            | "__c11_atomic_exchange"
                    ) {
                    (
                        vec![raw_args[0].clone(), raw_args[2].clone(), raw_args[1].clone()],
                        vec![raw_tys[0].clone(), raw_tys[2].clone(), raw_tys[1].clone()],
                    )
                } else {
                    (raw_args, raw_tys)
                };
                let callee = Expr::AddrOfFn {
                    tu: None,
                    name,
                    ret: ty.clone(),
                    params: ptys,
                    variadic: false,
                };
                if ty.is_void() {
                    stmts.push(Stmt::Call(None, callee, args));
                    Ok((stmts, Expr::IntLit("i32", 0)))
                } else {
                    let tmp = self.fresh_tmp(ty.clone());
                    stmts.push(Stmt::Call(Some(tmp.clone()), callee, args));
                    Ok((stmts, Expr::Var(tmp, ty)))
                }
            }
            "CompoundLiteralExpr" => {
                let child = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .ok_or("CompoundLiteralExpr empty")?;
                collect_tags_in_ty(&ty, self.used_tags);
                let tmp = self.fresh_addr_tmp(ty.clone());
                let addr = Expr::AddrOfLocal(tmp.clone(), ty.clone());
                let mut pre = self.lower_init_into_lvalue(addr.clone(), &ty, child, false)?;
                if !matches!(ty.unqual(), CTy::Array(_, _)) {
                    let val_tmp = self.fresh_tmp(ty.clone());
                    pre.push(Stmt::Load(val_tmp.clone(), addr, ty.clone()));
                    Ok((pre, Expr::Var(val_tmp, ty)))
                } else {
                    Ok((pre, Expr::Var(tmp, ty)))
                }
            }
            "InitListExpr" => {
                if !matches!(ty.unqual(), CTy::Struct(_) | CTy::Union(_) | CTy::Array(_, _)) {
                    let elems = init_list_elems(node);
                    if let Some(first) = elems.first() {
                        return self.lower_expr(first);
                    }
                    return Ok((vec![], zero_expr_for_type(&ty)));
                }
                collect_tags_in_ty(&ty, self.used_tags);
                let tmp = self.fresh_addr_tmp(ty.clone());
                let addr = Expr::AddrOfLocal(tmp.clone(), ty.clone());
                let mut pre = self.lower_init_into_lvalue(addr.clone(), &ty, node, false)?;
                if matches!(ty.unqual(), CTy::Array(_, _)) {
                    return Ok((pre, Expr::Var(tmp, ty)));
                }
                let val_tmp = self.fresh_tmp(ty.clone());
                pre.push(Stmt::Load(val_tmp.clone(), addr, ty.clone()));
                Ok((pre, Expr::Var(val_tmp, ty)))
            }
            "ImplicitCastExpr" | "CStyleCastExpr" => {
                let cast_kind = node.get_str("castKind").unwrap_or("");
                let child = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .ok_or("empty cast")?;
                match cast_kind {
                    "FunctionToPointerDecay" | "BuiltinFnToFnPtr" => self.lower_expr(child),
                    "ArrayToPointerDecay" => {
                        if child.get_str("kind") == Some("StringLiteral") {
                            self.lower_expr(child)
                        } else {
                            let (pre, addr, _) = self.lower_lvalue(child)?;
                            Ok((pre, addr))
                        }
                    }
                    "LValueToRValue" => {
                        if self.is_bitfield_member(child) {
                            let (mut pre, base_ptr, tag, field, elem_ty) =
                                self.lower_member_base(child)?;
                            let tmp = self.fresh_tmp(elem_ty.clone());
                            pre.push(Stmt::LoadBitfield(tmp.clone(), base_ptr, tag, field));
                            Ok((pre, Expr::Var(tmp, elem_ty)))
                        } else if let Some(loc_name) = self.is_direct_local_var(child) {
                            Ok((vec![], Expr::Var(loc_name, ty)))
                        } else {
                            let (mut pre, addr, elem_ty) = self.lower_lvalue(child)?;
                            let tmp = self.fresh_tmp(elem_ty.clone());
                            pre.push(Stmt::Load(tmp.clone(), addr, elem_ty.clone()));
                            Ok((pre, Expr::Var(tmp, elem_ty)))
                        }
                    }
                    "NullToPointer" => {
                        let inner = match ty.unqual() {
                            CTy::Ptr(p) => (**p).clone(),
                            _ => CTy::Void,
                        };
                        Ok((vec![], Expr::NullPtr(inner)))
                    }
                    "NoOp" => self.lower_expr(child),
                    "ToVoid" => Ok((self.lower_discarded(child)?, Expr::IntLit("i32", 0))),
                    "IntegralToBoolean" | "FloatingToBoolean" | "PointerToBoolean" => {
                        let (pre, ce) = self.lower_expr(child)?;
                        Ok((pre, Expr::Cast(CTy::Bool, Box::new(ce))))
                    }
                    // Conversions between scalar types (C17 6.3.1, 6.3.2.3), by `Eval`'s cast.
                    "IntegralCast" | "BitCast" | "IntegralToPointer" | "PointerToIntegral"
                    | "IntegralToFloating" | "FloatingToIntegral" | "FloatingCast" => {
                        let (pre, ce) = self.lower_expr(child)?;
                        Ok((pre, Expr::Cast(ty, Box::new(ce))))
                    }
                    // `_Atomic T` and `T` have one representation here (the qualifier is dropped
                    // by the type parser), so the value passes unchanged.
                    "AtomicToNonAtomic" | "NonAtomicToAtomic" => self.lower_expr(child),
                    // Every other kind (GNU cast to union, vector and complex conversions, ...)
                    // is rejected: a cast is never passed through unseen.
                    other => Err(format!("cast kind `{other}` is not supported")),
                }
            }
            "DeclRefExpr" => {
                let ref_decl = node.get("referencedDecl").ok_or("DeclRefExpr missing referencedDecl")?;
                let rkind = ref_decl.get_str("kind").unwrap_or("");
                let name = ref_decl.get_str("name").ok_or("DeclRefExpr missing name")?.to_string();
                if rkind == "EnumConstantDecl" {
                    let v = ref_decl
                        .get_str("id")
                        .and_then(|id| self.enum_consts.get(&format!("__id:{id}")))
                        .or_else(|| self.enum_consts.get(&name))
                        .copied()
                        .ok_or_else(|| format!("enumeration constant `{name}` has no known value"))?;
                    self.const_asserts.insert(name, v);
                    Ok((vec![], Expr::IntLit(int_kind_of(&ty), v)))
                } else if rkind == "FunctionDecl" {
                    let (ret, params, variadic) = match self.fn_sigs.get(&name).cloned() {
                        Some(sig) => sig,
                        None => fn_sig_from_type(ref_decl, self.typedefs)?,
                    };
                    let tu = if self.static_fns.contains(&name) {
                        Some(self.tu_id.to_string())
                    } else {
                        self.ext_protos.entry(name.clone()).or_insert_with(|| FnProto {
                            name: name.clone(),
                            ret_ty: ret.clone(),
                            params: params.clone(),
                            variadic,
                        });
                        None
                    };
                    Ok((
                        vec![],
                        Expr::AddrOfFn {
                            tu,
                            name,
                            ret,
                            params,
                            variadic,
                        },
                    ))
                } else if !self.local_static_map.contains_key(&name)
                    && self.local_set.contains(&name)
                    && !self.addr_taken.contains(&name)
                {
                    Ok((vec![], Expr::Var(name, ty)))
                } else {
                    let (mut pre, addr, elem_ty) = self.lower_lvalue(node)?;
                    let tmp = self.fresh_tmp(elem_ty.clone());
                    pre.push(Stmt::Load(tmp.clone(), addr, elem_ty.clone()));
                    Ok((pre, Expr::Var(tmp, elem_ty)))
                }
            }
            "UnaryExprOrTypeTraitExpr" => {
                let op = node.get_str("name").unwrap_or("sizeof");
                let arg_ty = if let Some(q) = node
                    .get("argType")
                    .and_then(|t| t.get_str("desugaredQualType").or_else(|| t.get_str("qualType")))
                {
                    parse_ctype_with(q, self.typedefs)?
                } else if let Some(c) = node.get_array("inner").and_then(|v| v.first()) {
                    type_from_node(c, self.typedefs)?
                } else {
                    return Err(format!("UnaryExprOrTypeTraitExpr `{op}` missing type/argument"));
                };
                collect_tags_in_ty(&arg_ty, self.used_tags);
                let sz = match op {
                    "sizeof" => sizeof_ctype(&arg_ty, self.layouts)
                        .ok_or_else(|| format!("cannot determine sizeof for type {arg_ty:?}"))?,
                    // `_Alignof (type-name)` (C17 6.5.3.4p3). GNU `__alignof__ expr` is the alignment
                    // of the designated object, which an `aligned` attribute or `_Alignas` on its
                    // declaration can raise above that of its type: not derivable from the type.
                    "alignof" | "__alignof" if node.get("argType").is_some() => {
                        alignof_ctype(&arg_ty, self.layouts)
                            .ok_or_else(|| format!("cannot determine alignment of type {arg_ty:?}"))?
                    }
                    "alignof" | "__alignof" => {
                        return Err("`__alignof__` applied to an expression is not supported".to_string());
                    }
                    other => return Err(format!("unsupported type trait operator `{other}`")),
                };
                if let Some(raw_qt) = node.get("argType").and_then(|t| t.get_str("qualType")) {
                    self.const_asserts
                        .insert(format!("{op}({raw_qt})"), sz as i128);
                }
                Ok((vec![], Expr::IntLit("u64", sz as i128)))
            }
            "UnaryOperator" => {
                let op = node.get_str("opcode").unwrap_or("");
                let is_postfix = node.get_bool("isPostfix").unwrap_or(false);
                let child = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .ok_or("UnaryOperator empty")?;
                match op {
                    "&" => {
                        let (pre, addr, _) = self.lower_lvalue(child)?;
                        Ok((pre, addr))
                    }
                    "*" => {
                        if matches!(ty.unqual(), CTy::FnPtr { .. }) {
                            return self.lower_expr(child);
                        }
                        if ty.is_void() {
                            return Ok((self.lower_discarded(child)?, Expr::IntLit("i32", 0)));
                        }
                        let (mut pre, ptr) = self.lower_expr(child)?;
                        let tmp = self.fresh_tmp(ty.clone());
                        pre.push(Stmt::Load(tmp.clone(), ptr, ty.clone()));
                        Ok((pre, Expr::Var(tmp, ty)))
                    }
                    "+" | "__extension__" => self.lower_expr(child),
                    "-" => {
                        let (pre, e) = self.lower_expr(child)?;
                        Ok((pre, Expr::Unary("neg", Box::new(e), ty)))
                    }
                    "~" => {
                        let (pre, e) = self.lower_expr(child)?;
                        Ok((pre, Expr::Unary("bitNot", Box::new(e), ty)))
                    }
                    "!" => {
                        let (pre, e) = self.lower_expr(child)?;
                        Ok((pre, Expr::Unary("logNot", Box::new(e), ty)))
                    }
                    "++" | "--" => {
                        let delta: i128 = if op == "++" { 1 } else { -1 };
                        let mut stmts = Vec::new();
                        let old_tmp = self.fresh_tmp(ty.clone());
                        if self.is_bitfield_member(child) {
                            let (pre, base_ptr, tag, field, elem_ty) =
                                self.lower_member_base(child)?;
                            stmts.extend(pre);
                            stmts.push(Stmt::LoadBitfield(
                                old_tmp.clone(),
                                base_ptr.clone(),
                                tag.clone(),
                                field.clone(),
                            ));
                            let bw = self
                                .layouts
                                .get(&tag)
                                .and_then(|l| l.fields.iter().find(|f| f.name == field))
                                .and_then(|f| f.bit_offset.map(|(_, w)| w));
                            let prom_ty = promote_inc_ty(&elem_ty, bw);
                            let cur_op = if prom_ty == *elem_ty.unqual() {
                                Expr::Var(old_tmp.clone(), elem_ty.clone())
                            } else {
                                Expr::Cast(
                                    prom_ty.clone(),
                                    Box::new(Expr::Var(old_tmp.clone(), elem_ty.clone())),
                                )
                            };
                            let raw_next = Expr::Binary(
                                if delta > 0 { "add" } else { "sub" },
                                Box::new(cur_op),
                                Box::new(one_expr_for_type(&prom_ty)),
                                prom_ty.clone(),
                            );
                            let next_e = if prom_ty == *elem_ty.unqual() {
                                raw_next
                            } else {
                                Expr::Cast(elem_ty.unqual().clone(), Box::new(raw_next))
                            };
                            let next_tmp = self.fresh_tmp(elem_ty.clone());
                            stmts.push(Stmt::SetLocal(next_tmp.clone(), next_e));
                            stmts.push(Stmt::StoreBitfield(
                                base_ptr.clone(),
                                tag.clone(),
                                field.clone(),
                                Expr::Var(next_tmp.clone(), elem_ty.clone()),
                            ));
                            let res = if is_postfix {
                                Expr::Var(old_tmp, elem_ty)
                            } else {
                                let rd_tmp = self.fresh_tmp(elem_ty.clone());
                                stmts.push(Stmt::LoadBitfield(rd_tmp.clone(), base_ptr, tag, field));
                                Expr::Var(rd_tmp, elem_ty)
                            };
                            Ok((stmts, res))
                        } else if let Some(loc_name) = self.is_direct_local_var(child) {
                            stmts.push(Stmt::SetLocal(
                                old_tmp.clone(),
                                Expr::Var(loc_name.clone(), ty.clone()),
                            ));
                            let next_e = if let Some(elem) = ty.ptr_elem() {
                                Expr::PtrAdd(
                                    Box::new(Expr::Var(old_tmp.clone(), ty.clone())),
                                    elem.clone(),
                                    Box::new(Expr::IntLit("i64", delta)),
                                )
                            } else {
                                let prom_ty = promote_inc_ty(&ty, None);
                                let cur_op = if prom_ty == *ty.unqual() {
                                    Expr::Var(old_tmp.clone(), ty.clone())
                                } else {
                                    Expr::Cast(
                                        prom_ty.clone(),
                                        Box::new(Expr::Var(old_tmp.clone(), ty.clone())),
                                    )
                                };
                                let raw_next = Expr::Binary(
                                    if delta > 0 { "add" } else { "sub" },
                                    Box::new(cur_op),
                                    Box::new(one_expr_for_type(&prom_ty)),
                                    prom_ty.clone(),
                                );
                                if prom_ty == *ty.unqual() {
                                    raw_next
                                } else {
                                    Expr::Cast(ty.unqual().clone(), Box::new(raw_next))
                                }
                            };
                            stmts.push(Stmt::SetLocal(loc_name.clone(), next_e));
                            let res = if is_postfix {
                                Expr::Var(old_tmp, ty)
                            } else {
                                Expr::Var(loc_name, ty)
                            };
                            Ok((stmts, res))
                        } else {
                            let (pre, addr, elem_ty) = self.lower_lvalue(child)?;
                            stmts.extend(pre);
                            stmts.push(Stmt::Load(old_tmp.clone(), addr.clone(), elem_ty.clone()));
                            let next_tmp = self.fresh_tmp(elem_ty.clone());
                            let next_e = if let Some(elem) = elem_ty.ptr_elem() {
                                Expr::PtrAdd(
                                    Box::new(Expr::Var(old_tmp.clone(), elem_ty.clone())),
                                    elem.clone(),
                                    Box::new(Expr::IntLit("i64", delta)),
                                )
                            } else {
                                let prom_ty = promote_inc_ty(&elem_ty, None);
                                let cur_op = if prom_ty == *elem_ty.unqual() {
                                    Expr::Var(old_tmp.clone(), elem_ty.clone())
                                } else {
                                    Expr::Cast(
                                        prom_ty.clone(),
                                        Box::new(Expr::Var(old_tmp.clone(), elem_ty.clone())),
                                    )
                                };
                                let raw_next = Expr::Binary(
                                    if delta > 0 { "add" } else { "sub" },
                                    Box::new(cur_op),
                                    Box::new(one_expr_for_type(&prom_ty)),
                                    prom_ty.clone(),
                                );
                                if prom_ty == *elem_ty.unqual() {
                                    raw_next
                                } else {
                                    Expr::Cast(elem_ty.unqual().clone(), Box::new(raw_next))
                                }
                            };
                            stmts.push(Stmt::SetLocal(next_tmp.clone(), next_e));
                            stmts.push(Stmt::Store(
                                addr,
                                elem_ty.clone(),
                                Expr::Var(next_tmp.clone(), elem_ty.clone()),
                            ));
                            let res = if is_postfix {
                                Expr::Var(old_tmp, elem_ty)
                            } else {
                                Expr::Var(next_tmp, elem_ty)
                            };
                            Ok((stmts, res))
                        }
                    }
                    other => Err(format!("unsupported UnaryOperator `{other}`")),
                }
            }
            "BinaryOperator" => {
                let op = node.get_str("opcode").unwrap_or("");
                let children = node.get_array("inner").ok_or("BinaryOperator empty")?;
                if children.len() < 2 {
                    return Err("BinaryOperator < 2 children".to_string());
                }
                let (lhs_n, rhs_n) = (&children[0], &children[1]);
                match op {
                    "=" => {
                        if matches!(ty.unqual(), CTy::Struct(_) | CTy::Union(_)) {
                            // The value of the assignment: the left operand, read back.
                            let (mut stmts, addr, elem_ty) = self.lower_struct_assign(lhs_n, rhs_n)?;
                            let tmp = self.fresh_tmp(elem_ty.clone());
                            stmts.push(Stmt::Load(tmp.clone(), addr, elem_ty.clone()));
                            return Ok((stmts, Expr::Var(tmp, elem_ty)));
                        }
                        let (mut stmts, rhs_e) = self.lower_expr(rhs_n)?;
                        if self.is_bitfield_member(lhs_n) {
                            let (pre_l, base_ptr, tag, field, elem_ty) =
                                self.lower_member_base(lhs_n)?;
                            stmts.extend(pre_l);
                            let tmp = self.fresh_tmp(elem_ty.clone());
                            stmts.push(Stmt::SetLocal(tmp.clone(), rhs_e));
                            stmts.push(Stmt::StoreBitfield(
                                base_ptr.clone(),
                                tag.clone(),
                                field.clone(),
                                Expr::Var(tmp, elem_ty.clone()),
                            ));
                            let rd_tmp = self.fresh_tmp(elem_ty.clone());
                            stmts.push(Stmt::LoadBitfield(rd_tmp.clone(), base_ptr, tag, field));
                            Ok((stmts, Expr::Var(rd_tmp, elem_ty)))
                        } else if let Some(loc_name) = self.is_direct_local_var(lhs_n) {
                            stmts.push(Stmt::SetLocal(loc_name.clone(), rhs_e));
                            Ok((stmts, Expr::Var(loc_name, ty)))
                        } else {
                            let (pre_l, addr, elem_ty) = self.lower_lvalue(lhs_n)?;
                            stmts.extend(pre_l);
                            let tmp = self.fresh_tmp(elem_ty.clone());
                            stmts.push(Stmt::SetLocal(tmp.clone(), rhs_e));
                            stmts.push(Stmt::Store(
                                addr,
                                elem_ty.clone(),
                                Expr::Var(tmp.clone(), elem_ty.clone()),
                            ));
                            Ok((stmts, Expr::Var(tmp, elem_ty)))
                        }
                    }
                    "&&" => {
                        let mut terms = Vec::new();
                        let mut stack = vec![node];
                        while let Some(cur) = stack.pop() {
                            let u = self.unwrap_parens(cur);
                            if u.get_str("kind") == Some("BinaryOperator")
                                && u.get_str("opcode") == Some("&&")
                            {
                                if let Some(cs) = u.get_array("inner") {
                                    if cs.len() >= 2 {
                                        stack.push(&cs[1]);
                                        stack.push(&cs[0]);
                                        continue;
                                    }
                                }
                            }
                            terms.push(cur);
                        }
                        // `0 && e` never evaluates `e` (C17 6.5.13p4), so `e` is not lowered.
                        // `e` may hold what only an evaluated context can lower: the anonymous
                        // record of a `0 && sizeof(struct { int a : N; })` static assertion
                        // has no layout in Clang's record-layout dump.
                        let first = self.unwrap_parens(terms[0]);
                        if first.get_str("kind") == Some("IntegerLiteral")
                            && first.get_str("value").map(parse_c_int_literal) == Some(Ok(0))
                        {
                            return Ok((vec![], Expr::IntLit("i32", 0)));
                        }
                        let tmp = self.fresh_tmp(CTy::Int("i32"));
                        if terms.len() == 2 {
                            let (mut stmts, le) = self.lower_expr(terms[0])?;
                            let (mut r_stmts, re) = self.lower_expr(terms[1])?;
                            r_stmts.push(Stmt::SetLocal(
                                tmp.clone(),
                                Expr::Unary(
                                    "logNot",
                                    Box::new(Expr::Unary("logNot", Box::new(re), CTy::Int("i32"))),
                                    CTy::Int("i32"),
                                ),
                            ));
                            stmts.push(Stmt::IfElse(
                                le,
                                Box::new(Stmt::seq_all(r_stmts)),
                                Box::new(Stmt::SetLocal(tmp.clone(), Expr::IntLit("i32", 0))),
                            ));
                            Ok((stmts, Expr::Var(tmp, CTy::Int("i32"))))
                        } else {
                            let mut stmts = vec![Stmt::SetLocal(tmp.clone(), Expr::IntLit("i32", 1))];
                            for term in terms {
                                let (mut t_pre, te) = self.lower_expr(term)?;
                                t_pre.push(Stmt::IfElse(
                                    Expr::Unary("logNot", Box::new(te), CTy::Int("i32")),
                                    Box::new(Stmt::SetLocal(tmp.clone(), Expr::IntLit("i32", 0))),
                                    Box::new(Stmt::Skip),
                                ));
                                stmts.push(Stmt::IfElse(
                                    Expr::Var(tmp.clone(), CTy::Int("i32")),
                                    Box::new(Stmt::seq_all(t_pre)),
                                    Box::new(Stmt::Skip),
                                ));
                            }
                            Ok((stmts, Expr::Var(tmp, CTy::Int("i32"))))
                        }
                    }
                    "||" => {
                        let mut terms = Vec::new();
                        let mut stack = vec![node];
                        while let Some(cur) = stack.pop() {
                            let u = self.unwrap_parens(cur);
                            if u.get_str("kind") == Some("BinaryOperator")
                                && u.get_str("opcode") == Some("||")
                            {
                                if let Some(cs) = u.get_array("inner") {
                                    if cs.len() >= 2 {
                                        stack.push(&cs[1]);
                                        stack.push(&cs[0]);
                                        continue;
                                    }
                                }
                            }
                            terms.push(cur);
                        }
                        let tmp = self.fresh_tmp(CTy::Int("i32"));
                        if terms.len() == 2 {
                            let (mut stmts, le) = self.lower_expr(terms[0])?;
                            let (mut r_stmts, re) = self.lower_expr(terms[1])?;
                            r_stmts.push(Stmt::SetLocal(
                                tmp.clone(),
                                Expr::Unary(
                                    "logNot",
                                    Box::new(Expr::Unary("logNot", Box::new(re), CTy::Int("i32"))),
                                    CTy::Int("i32"),
                                ),
                            ));
                            stmts.push(Stmt::IfElse(
                                le,
                                Box::new(Stmt::SetLocal(tmp.clone(), Expr::IntLit("i32", 1))),
                                Box::new(Stmt::seq_all(r_stmts)),
                            ));
                            Ok((stmts, Expr::Var(tmp, CTy::Int("i32"))))
                        } else {
                            let mut stmts = vec![Stmt::SetLocal(tmp.clone(), Expr::IntLit("i32", 0))];
                            for term in terms {
                                let (mut t_pre, te) = self.lower_expr(term)?;
                                t_pre.push(Stmt::IfElse(
                                    te,
                                    Box::new(Stmt::SetLocal(tmp.clone(), Expr::IntLit("i32", 1))),
                                    Box::new(Stmt::Skip),
                                ));
                                stmts.push(Stmt::IfElse(
                                    Expr::Unary(
                                        "logNot",
                                        Box::new(Expr::Var(tmp.clone(), CTy::Int("i32"))),
                                        CTy::Int("i32"),
                                    ),
                                    Box::new(Stmt::seq_all(t_pre)),
                                    Box::new(Stmt::Skip),
                                ));
                            }
                            Ok((stmts, Expr::Var(tmp, CTy::Int("i32"))))
                        }
                    }
                    "," => {
                        let mut pre1 = self.lower_discarded(lhs_n)?;
                        let (pre2, re) = self.lower_expr(rhs_n)?;
                        pre1.extend(pre2);
                        Ok((pre1, re))
                    }
                    _ => {
                        let lt = type_from_node(lhs_n, self.typedefs)?;
                        let rt = type_from_node(rhs_n, self.typedefs)?;
                        let (mut pre1, le) = self.lower_expr(lhs_n)?;
                        let (pre2, re) = self.lower_expr(rhs_n)?;
                        pre1.extend(pre2);
                        if op == "+" && lt.is_ptr_like() {
                            let elem = lt.ptr_elem().cloned().unwrap_or(CTy::Int("i8"));
                            collect_tags_in_ty(&elem, self.used_tags);
                            return Ok((pre1, Expr::PtrAdd(Box::new(le), elem, Box::new(re))));
                        }
                        if op == "+" && rt.is_ptr_like() {
                            let elem = rt.ptr_elem().cloned().unwrap_or(CTy::Int("i8"));
                            collect_tags_in_ty(&elem, self.used_tags);
                            return Ok((pre1, Expr::PtrAdd(Box::new(re), elem, Box::new(le))));
                        }
                        if op == "-" && lt.is_ptr_like() && rt.is_ptr_like() {
                            let elem = lt.ptr_elem().cloned().unwrap_or(CTy::Int("i8"));
                            collect_tags_in_ty(&elem, self.used_tags);
                            return Ok((pre1, Expr::PtrDiff(Box::new(le), Box::new(re), elem)));
                        }
                        if op == "-" && lt.is_ptr_like() {
                            let elem = lt.ptr_elem().cloned().unwrap_or(CTy::Int("i8"));
                            collect_tags_in_ty(&elem, self.used_tags);
                            let neg_r = Expr::Unary(
                                "neg",
                                Box::new(Expr::Cast(CTy::Int("i64"), Box::new(re))),
                                CTy::Int("i64"),
                            );
                            return Ok((pre1, Expr::PtrAdd(Box::new(le), elem, Box::new(neg_r))));
                        }
                        let bop = match op {
                            "+" => "add",
                            "-" => "sub",
                            "*" => "mul",
                            "/" => "div",
                            "%" => "mod",
                            "&" => "bitAnd",
                            "|" => "bitOr",
                            "^" => "bitXor",
                            "<<" => "shl",
                            ">>" => "shr",
                            "==" => "eq",
                            "!=" => "ne",
                            "<" => "lt",
                            "<=" => "le",
                            ">" => "gt",
                            ">=" => "ge",
                            other => return Err(format!("unsupported BinaryOperator `{other}`")),
                        };
                        Ok((pre1, Expr::Binary(bop, Box::new(le), Box::new(re), ty)))
                    }
                }
            }
            "CompoundAssignOperator" => {
                let op = node.get_str("opcode").unwrap_or("");
                let children = node.get_array("inner").ok_or("CompoundAssignOperator empty")?;
                if children.len() < 2 {
                    return Err("CompoundAssignOperator < 2 children".to_string());
                }
                let (lhs_n, rhs_n) = (&children[0], &children[1]);
                let bop = match op {
                    "+=" => "add",
                    "-=" => "sub",
                    "*=" => "mul",
                    "/=" => "div",
                    "%=" => "mod",
                    "&=" => "bitAnd",
                    "|=" => "bitOr",
                    "^=" => "bitXor",
                    "<<=" => "shl",
                    ">>=" => "shr",
                    other => return Err(format!("unsupported CompoundAssignOperator `{other}`")),
                };
                let comp_lhs_ty = type_from_field(node, "computeLHSType", self.typedefs);
                let comp_res_ty = type_from_field(node, "computeResultType", self.typedefs);
                let (mut stmts, re) = self.lower_expr(rhs_n)?;
                if self.is_bitfield_member(lhs_n) {
                    let (pre_l, base_ptr, tag, field, elem_ty) = self.lower_member_base(lhs_n)?;
                    stmts.extend(pre_l);
                    let cur_tmp = self.fresh_tmp(elem_ty.clone());
                    stmts.push(Stmt::LoadBitfield(
                        cur_tmp.clone(),
                        base_ptr.clone(),
                        tag.clone(),
                        field.clone(),
                    ));
                    let res_tmp = self.fresh_tmp(elem_ty.clone());
                    let new_e = build_compound_binop(
                        bop,
                        Expr::Var(cur_tmp, elem_ty.clone()),
                        &elem_ty,
                        re,
                        comp_lhs_ty.as_ref(),
                        comp_res_ty.as_ref(),
                    );
                    stmts.push(Stmt::SetLocal(res_tmp.clone(), new_e));
                    stmts.push(Stmt::StoreBitfield(
                        base_ptr.clone(),
                        tag.clone(),
                        field.clone(),
                        Expr::Var(res_tmp, elem_ty.clone()),
                    ));
                    let rd_tmp = self.fresh_tmp(elem_ty.clone());
                    stmts.push(Stmt::LoadBitfield(rd_tmp.clone(), base_ptr, tag, field));
                    Ok((stmts, Expr::Var(rd_tmp, elem_ty)))
                } else if let Some(loc_name) = self.is_direct_local_var(lhs_n) {
                    let cur = Expr::Var(loc_name.clone(), ty.clone());
                    let new_e = if let Some(elem) = ty.ptr_elem() {
                        let idx = if bop == "sub" {
                            Expr::Unary(
                                "neg",
                                Box::new(Expr::Cast(CTy::Int("i64"), Box::new(re))),
                                CTy::Int("i64"),
                            )
                        } else {
                            re
                        };
                        Expr::PtrAdd(Box::new(cur), elem.clone(), Box::new(idx))
                    } else {
                        build_compound_binop(
                            bop,
                            cur,
                            &ty,
                            re,
                            comp_lhs_ty.as_ref(),
                            comp_res_ty.as_ref(),
                        )
                    };
                    stmts.push(Stmt::SetLocal(loc_name.clone(), new_e));
                    Ok((stmts, Expr::Var(loc_name, ty)))
                } else {
                    let (pre_l, addr, elem_ty) = self.lower_lvalue(lhs_n)?;
                    stmts.extend(pre_l);
                    let cur_tmp = self.fresh_tmp(elem_ty.clone());
                    stmts.push(Stmt::Load(cur_tmp.clone(), addr.clone(), elem_ty.clone()));
                    let res_tmp = self.fresh_tmp(elem_ty.clone());
                    let new_e = if let Some(elem) = elem_ty.ptr_elem() {
                        let idx = if bop == "sub" {
                            Expr::Unary(
                                "neg",
                                Box::new(Expr::Cast(CTy::Int("i64"), Box::new(re))),
                                CTy::Int("i64"),
                            )
                        } else {
                            re
                        };
                        Expr::PtrAdd(
                            Box::new(Expr::Var(cur_tmp, elem_ty.clone())),
                            elem.clone(),
                            Box::new(idx),
                        )
                    } else {
                        build_compound_binop(
                            bop,
                            Expr::Var(cur_tmp, elem_ty.clone()),
                            &elem_ty,
                            re,
                            comp_lhs_ty.as_ref(),
                            comp_res_ty.as_ref(),
                        )
                    };
                    stmts.push(Stmt::SetLocal(res_tmp.clone(), new_e));
                    stmts.push(Stmt::Store(
                        addr,
                        elem_ty.clone(),
                        Expr::Var(res_tmp.clone(), elem_ty.clone()),
                    ));
                    Ok((stmts, Expr::Var(res_tmp, elem_ty)))
                }
            }
            "BinaryConditionalOperator" => {
                let children = node.get_array("inner").ok_or("BinaryConditionalOperator empty")?;
                if children.len() < 4 {
                    return Err("BinaryConditionalOperator < 4 children".to_string());
                }
                let common_ty = type_from_node(&children[0], self.typedefs)?;
                let (mut stmts, common_e) = self.lower_expr(&children[0])?;
                let ctmp = self.fresh_tmp(common_ty.clone());
                stmts.push(Stmt::SetLocal(ctmp.clone(), common_e));
                self.opaque_vals.push(Expr::Var(ctmp, common_ty));
                let (c_pre, ce) = self.lower_expr(&children[1])?;
                let (mut ts, te) = self.lower_expr(&children[2])?;
                self.opaque_vals.pop();
                stmts.extend(c_pre);
                let (mut es, ee) = self.lower_expr(&children[3])?;
                if ty.is_void() {
                    stmts.push(Stmt::IfElse(
                        ce,
                        Box::new(Stmt::seq_all(ts)),
                        Box::new(Stmt::seq_all(es)),
                    ));
                    Ok((stmts, Expr::IntLit("i32", 0)))
                } else {
                    let tmp = self.fresh_tmp(ty.clone());
                    ts.push(Stmt::SetLocal(tmp.clone(), te));
                    es.push(Stmt::SetLocal(tmp.clone(), ee));
                    stmts.push(Stmt::IfElse(
                        ce,
                        Box::new(Stmt::seq_all(ts)),
                        Box::new(Stmt::seq_all(es)),
                    ));
                    Ok((stmts, Expr::Var(tmp, ty)))
                }
            }
            "ConditionalOperator" => {
                let children = node.get_array("inner").ok_or("ConditionalOperator empty")?;
                if children.len() < 3 {
                    return Err("ConditionalOperator < 3 children".to_string());
                }
                let (mut stmts, ce) = self.lower_expr(&children[0])?;
                let (mut ts, te) = self.lower_expr(&children[1])?;
                let (mut es, ee) = self.lower_expr(&children[2])?;
                if ty.is_void() {
                    stmts.push(Stmt::IfElse(
                        ce,
                        Box::new(Stmt::seq_all(ts)),
                        Box::new(Stmt::seq_all(es)),
                    ));
                    Ok((stmts, Expr::IntLit("i32", 0)))
                } else {
                    let tmp = self.fresh_tmp(ty.clone());
                    ts.push(Stmt::SetLocal(tmp.clone(), te));
                    es.push(Stmt::SetLocal(tmp.clone(), ee));
                    stmts.push(Stmt::IfElse(
                        ce,
                        Box::new(Stmt::seq_all(ts)),
                        Box::new(Stmt::seq_all(es)),
                    ));
                    Ok((stmts, Expr::Var(tmp, ty)))
                }
            }
            "CallExpr" => {
                let children = node.get_array("inner").ok_or("CallExpr empty")?;
                if children.is_empty() {
                    return Err("CallExpr has no callee".to_string());
                }
                if let Some(bname) = builtin_callee_name(&children[0]) {
                    if bname == "__builtin_expect" && children.len() == 3 {
                        let (mut stmts, e1) = self.lower_expr(&children[1])?;
                        let (s2, e2) = self.lower_expr(&children[2])?;
                        stmts.extend(s2);
                        if expr_can_trap(&e2, &self.gen_temps) {
                            let t2 = self.fresh_tmp(type_from_node(&children[2], self.typedefs)?);
                            stmts.push(Stmt::SetLocal(t2, e2));
                        }
                        return Ok((stmts, Expr::Cast(ty, Box::new(e1))));
                    }
                    if matches!(
                        bname,
                        "__builtin_isnan"
                            | "__builtin_isinf"
                            | "__builtin_isinf_sign"
                            | "__builtin_signbit"
                    ) && children.len() == 2
                    {
                        let (mut stmts, ex) = self.lower_expr(&children[1])?;
                        let target_fn = match bname {
                            "__builtin_isnan" => "isnan",
                            "__builtin_signbit" => "__signbit",
                            _ => "isinf",
                        };
                        let f64_ty = CTy::Flt("f64");
                        let i32_ty = CTy::Int("i32");
                        let arg = Expr::Cast(f64_ty.clone(), Box::new(ex));
                        self.ext_protos.entry(target_fn.to_string()).or_insert_with(|| FnProto {
                            name: target_fn.to_string(),
                            ret_ty: i32_ty.clone(),
                            params: vec![f64_ty.clone()],
                            variadic: false,
                        });
                        let tmp = self.fresh_tmp(i32_ty.clone());
                        stmts.push(Stmt::Call(
                            Some(tmp.clone()),
                            Expr::AddrOfFn {
                                tu: None,
                                name: target_fn.to_string(),
                                ret: i32_ty.clone(),
                                params: vec![f64_ty],
                                variadic: false,
                            },
                            vec![arg],
                        ));
                        let res = Expr::Var(tmp, i32_ty);
                        return Ok((stmts, if ty == CTy::Int("i32") { res } else { Expr::Cast(ty, Box::new(res)) }));
                    }
                    if matches!(
                        bname,
                        "__builtin_add_overflow"
                            | "__builtin_sub_overflow"
                            | "__builtin_mul_overflow"
                    ) && children.len() == 4
                    {
                        let out_ptr_ty = type_from_node(&children[3], self.typedefs)?;
                        if let CTy::Ptr(inner) = out_ptr_ty.unqual() {
                            if let CTy::Int(out_k) = inner.unqual() {
                                if let Some((omin, omax)) = int_kind_bounds(out_k) {
                                    let a_ty = type_from_node(&children[1], self.typedefs)?;
                                    let b_ty = type_from_node(&children[2], self.typedefs)?;
                                    let a_ok = matches!(a_ty.unqual(), CTy::Int(k) if *k != "i128" && *k != "u128")
                                        || matches!(a_ty.unqual(), CTy::Bool);
                                    let b_ok = matches!(b_ty.unqual(), CTy::Int(k) if *k != "i128" && *k != "u128")
                                        || matches!(b_ty.unqual(), CTy::Bool);
                                    if a_ok && b_ok {
                                        let (mut stmts, ea) = self.lower_expr(&children[1])?;
                                        let (sb, eb) = self.lower_expr(&children[2])?;
                                        stmts.extend(sb);
                                        let (sp, ep) = self.lower_expr(&children[3])?;
                                        stmts.extend(sp);
                                        let both_unsigned = is_unsigned_int_ty(a_ty.unqual())
                                            && is_unsigned_int_ty(b_ty.unqual());
                                        let use_u128 =
                                            bname == "__builtin_mul_overflow" && both_unsigned;
                                        let wk = if use_u128 { "u128" } else { "i128" };
                                        let wty = CTy::Int(wk);
                                        let bop = match bname {
                                            "__builtin_add_overflow" => "add",
                                            "__builtin_sub_overflow" => "sub",
                                            _ => "mul",
                                        };
                                        let wtmp = self.fresh_tmp(wty.clone());
                                        stmts.push(Stmt::SetLocal(
                                            wtmp.clone(),
                                            Expr::Binary(
                                                bop,
                                                Box::new(Expr::Cast(wty.clone(), Box::new(ea))),
                                                Box::new(Expr::Cast(wty.clone(), Box::new(eb))),
                                                wty.clone(),
                                            ),
                                        ));
                                        let out_elem_ty = CTy::Int(out_k);
                                        stmts.push(Stmt::Store(
                                            ep,
                                            out_elem_ty.clone(),
                                            Expr::Cast(
                                                out_elem_ty,
                                                Box::new(Expr::Var(wtmp.clone(), wty.clone())),
                                            ),
                                        ));
                                        let ov_i32 = if use_u128 {
                                            Expr::Binary(
                                                "gt",
                                                Box::new(Expr::Var(wtmp, wty)),
                                                Box::new(Expr::IntLit("u128", omax)),
                                                CTy::Int("i32"),
                                            )
                                        } else {
                                            let lo = Expr::Binary(
                                                "lt",
                                                Box::new(Expr::Var(wtmp.clone(), wty.clone())),
                                                Box::new(Expr::IntLit("i128", omin)),
                                                CTy::Int("i32"),
                                            );
                                            let hi = Expr::Binary(
                                                "gt",
                                                Box::new(Expr::Var(wtmp, wty)),
                                                Box::new(Expr::IntLit("i128", omax)),
                                                CTy::Int("i32"),
                                            );
                                            Expr::Binary(
                                                "bitOr",
                                                Box::new(lo),
                                                Box::new(hi),
                                                CTy::Int("i32"),
                                            )
                                        };
                                        return Ok((stmts, Expr::Cast(ty, Box::new(ov_i32))));
                                    }
                                }
                            }
                        }
                    }
                }
                // A builtin is lowered by the rule `builtin_rule` gives it; one without a rule
                // is an error here, not a call of an unknown function at run time.
                let mut library_name = None;
                if let Some(bname) = builtin_callee_name(&children[0]).filter(|n| n.starts_with("__builtin_")) {
                    match builtin_rule(bname) {
                        BuiltinRule::Modelled => {}
                        BuiltinRule::Library(lib) => library_name = Some(lib),
                        BuiltinRule::ConstantP => {
                            // The operand is not evaluated (GCC manual, "Other Builtins"). 1 for
                            // an integer constant expression or a literal; otherwise 0, which
                            // only says the value is not known to be constant.
                            let arg = children.get(1).ok_or("`__builtin_constant_p` without an operand")?;
                            let known = operand_is_literal(arg)
                                || eval_const_expr(arg, self.enum_consts, self.typedefs, self.layouts, self.offsetofs)
                                    .is_some();
                            return Ok((vec![], Expr::IntLit("i32", known as i128)));
                        }
                        BuiltinRule::Assume => {
                            // `__builtin_assume(c)`: undefined behaviour if `c` is false. An
                            // operand with side effects is not evaluated (Clang), so nothing is
                            // checked then. Otherwise a false `c` reaches `__builtin_unreachable`.
                            let arg = children.get(1).ok_or("`__builtin_assume` without an operand")?;
                            let (mut stmts, ce) = self.lower_expr(arg)?;
                            if stmts.iter().any(|s| stmt_has_side_effect(s, &self.gen_temps)) {
                                return Ok((vec![], Expr::IntLit("i32", 0)));
                            }
                            let name = "__builtin_unreachable".to_string();
                            self.ext_protos.entry(name.clone()).or_insert_with(|| FnProto {
                                name: name.clone(),
                                ret_ty: CTy::Void,
                                params: vec![],
                                variadic: false,
                            });
                            let trap = Stmt::Call(
                                None,
                                Expr::AddrOfFn { tu: None, name, ret: CTy::Void, params: vec![], variadic: false },
                                vec![],
                            );
                            stmts.push(Stmt::IfElse(ce, Box::new(Stmt::Skip), Box::new(trap)));
                            return Ok((stmts, Expr::IntLit("i32", 0)));
                        }
                        BuiltinRule::Float { nan } => {
                            // `__builtin_inf()`, `__builtin_huge_val()`: +infinity;
                            // `__builtin_nan("")`: the quiet NaN with a zero payload.
                            let empty_tag = children.get(1).is_some_and(|a| {
                                let mut a = a;
                                while let Some("ImplicitCastExpr" | "ParenExpr") = a.get_str("kind") {
                                    match a.get_array("inner").and_then(|v| v.first()) {
                                        Some(inner) => a = inner,
                                        None => break,
                                    }
                                }
                                a.get_str("kind") == Some("StringLiteral") && a.get_str("value") == Some("\"\"")
                            });
                            if nan != empty_tag || (!nan && children.len() != 1) {
                                return Err(format!("builtin `{bname}` with this operand has no rule in the model"));
                            }
                            let lit = match (ty.unqual(), nan) {
                                (CTy::Flt("f32"), false) => Expr::FltLit("f32", 0x7F80_0000),
                                (CTy::Flt("f32"), true) => Expr::FltLit("f32", 0x7FC0_0000),
                                (CTy::Flt("f64"), false) => Expr::FltLit("f64", 0x7FF0_0000_0000_0000),
                                (CTy::Flt("f64"), true) => Expr::FltLit("f64", 0x7FF8_0000_0000_0000),
                                _ => return Err(format!("builtin `{bname}` of type {ty:?} has no rule in the model")),
                            };
                            return Ok((vec![], lit));
                        }
                        BuiltinRule::NoOp => return Ok((vec![], Expr::IntLit("i32", 0))),
                        BuiltinRule::Unsupported => {
                            return Err(format!("builtin `{bname}` has no rule in the model"));
                        }
                    }
                }
                let (mut stmts, mut callee_e) = self.lower_expr(&children[0])?;
                let mut arg_exprs = Vec::new();
                let mut arg_tys = Vec::new();
                for arg in &children[1..] {
                    arg_tys.push(type_from_node(arg, self.typedefs)?);
                    let (apre, ae) = self.lower_expr(arg)?;
                    stmts.extend(apre);
                    arg_exprs.push(ae);
                }
                if let Expr::AddrOfFn { name, params, variadic, .. } = &mut callee_e {
                    if name.starts_with("__builtin_") && params.is_empty() && !*variadic && !arg_tys.is_empty() {
                        *params = arg_tys;
                    }
                }
                // `__builtin_strlen` is `strlen`: call the library function under its own name.
                if let (Some(lib), Expr::AddrOfFn { name, ret, params, variadic, .. }) =
                    (library_name, &mut callee_e)
                {
                    self.ext_protos.remove(name.as_str());
                    *name = lib.to_string();
                    if !self.static_fns.contains(lib) {
                        self.ext_protos.entry(lib.to_string()).or_insert_with(|| FnProto {
                            name: lib.to_string(),
                            ret_ty: ret.clone(),
                            params: params.clone(),
                            variadic: *variadic,
                        });
                    }
                }
                if ty.is_void() {
                    stmts.push(Stmt::Call(None, callee_e, arg_exprs));
                    Ok((stmts, Expr::IntLit("i32", 0)))
                } else {
                    let tmp = self.fresh_tmp(ty.clone());
                    stmts.push(Stmt::Call(Some(tmp.clone()), callee_e, arg_exprs));
                    Ok((stmts, Expr::Var(tmp, ty)))
                }
            }
            "MemberExpr" | "ArraySubscriptExpr" => {
                if self.is_bitfield_member(node) {
                    let (mut pre, base_ptr, tag, field, elem_ty) = self.lower_member_base(node)?;
                    let tmp = self.fresh_tmp(elem_ty.clone());
                    pre.push(Stmt::LoadBitfield(tmp.clone(), base_ptr, tag, field));
                    Ok((pre, Expr::Var(tmp, elem_ty)))
                } else {
                    let (mut pre, addr, elem_ty) = self.lower_lvalue(node)?;
                    let tmp = self.fresh_tmp(elem_ty.clone());
                    pre.push(Stmt::Load(tmp.clone(), addr, elem_ty.clone()));
                    Ok((pre, Expr::Var(tmp, elem_ty)))
                }
            }
            // `__builtin_types_compatible_p(T, U)`: Clang's AST dump carries neither the trait nor
            // its value. Inside an integer constant expression the enclosing `ConstantExpr` has the
            // value and is used instead; anywhere else the node is rejected, never read as 0.
            "TypeTraitExpr" => Err(
                "type trait (`__builtin_types_compatible_p`) outside an integer constant expression: \
                 Clang's AST dump does not carry its value"
                    .to_string(),
            ),

            "StmtExpr" => {
                let comp = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .ok_or("StmtExpr empty")?;
                let items = comp.get_array("inner").unwrap_or(&[]);
                if items.is_empty() {
                    return Ok((vec![], Expr::IntLit("i32", 0)));
                }
                // A statement expression is a compound statement: its declarations have block
                // scope and its objects die when it ends. The value of the last expression leaves
                // the block in a temporary, so a local of the block is never read after the block
                // (two uses of one macro declare two locals of one name).
                if ty.is_void() {
                    let body = self.lower_scoped(|this| {
                        let mut stmts = Vec::new();
                        for s in items {
                            stmts.push(this.lower_stmt(s)?);
                        }
                        Ok(Stmt::seq_all(stmts))
                    })?;
                    Ok((vec![body], Expr::IntLit("i32", 0)))
                } else {
                    let mut value = None;
                    let body = self.lower_scoped(|this| {
                        let mut stmts = Vec::new();
                        for s in &items[..items.len() - 1] {
                            stmts.push(this.lower_stmt(s)?);
                        }
                        // The value is the last expression statement, which may carry labels
                        // (`({ …; out: r; })`): the labels mark the point before it.
                        let mut last = &items[items.len() - 1];
                        while last.get_str("kind") == Some("LabelStmt") {
                            let lbl = this.label_name(last, "declId")?;
                            check_user_ident(&lbl, "label")?;
                            stmts.push(Stmt::Label(lbl, Box::new(Stmt::Skip)));
                            last = last
                                .get_array("inner")
                                .and_then(|v| v.iter().find(|c| !c.get_str("kind").unwrap_or("").ends_with("Attr")))
                                .ok_or("label without a statement at the end of a statement expression")?;
                        }
                        let (last_pre, last_e) = this.lower_expr(last)?;
                        stmts.extend(last_pre);
                        if expr_can_trap(&last_e, &this.gen_temps) {
                            let tmp = this.fresh_tmp(ty.clone());
                            stmts.push(Stmt::SetLocal(tmp.clone(), last_e));
                            value = Some(Expr::Var(tmp, ty.clone()));
                        } else {
                            value = Some(last_e);
                        }
                        Ok(Stmt::seq_all(stmts))
                    })?;
                    Ok((vec![body], value.ok_or("StmtExpr without a value")?))
                }

            }
            other => Err(format!("unsupported expression AST node: {other}")),
        }
    }

}

/// How a call of a `__builtin_` function is lowered.
enum BuiltinRule {
    /// `Semantics.step` or `Libc.call` has a rule under the builtin's own name, or the lowering
    /// of calls above handles it; `__builtin_unreachable` is here too: reaching it is undefined,
    /// and a call of a function without a definition or rule is undefined in the model.
    Modelled,
    /// The builtin is the library function of this name (GCC manual, "Other Builtins": the
    /// ISO C library functions have builtin equivalents with the same meaning).
    Library(&'static str),
    ConstantP,
    Assume,
    /// A floating constant: +infinity (`__builtin_inf`, `__builtin_huge_val` and their `f`/`l`
    /// forms) or, with `nan`, the quiet NaN of `__builtin_nan("")`.
    Float { nan: bool },
    /// No effect on the execution: `__builtin_ia32_pause` (a spin-wait hint).
    NoOp,
    /// No rule: `__builtin_object_size` (its value depends on the optimiser),
    /// `__builtin_return_address`, `__builtin_alloca`, `__builtin_trap`, … and every builtin
    /// not listed.
    Unsupported,
}

fn builtin_rule(name: &str) -> BuiltinRule {
    const MODELLED: &[&str] = &[
        "memcpy", "memmove", "memset", "ctz", "ctzl", "ctzll", "clz", "clzl", "clzll", "popcount",
        "popcountl", "popcountll", "bswap16", "bswap32", "bswap64", "add_overflow", "sub_overflow",
        "mul_overflow", "expect", "prefetch", "va_start", "va_copy", "va_end", "isnan", "isinf",
        "isinf_sign", "signbit", "unreachable",
    ];
    const LIBRARY: &[&str] = &[
        "strlen", "strcpy", "strncpy", "strcat", "strncat", "strcmp", "strncmp", "strchr", "strrchr",
        "strstr", "strpbrk", "strspn", "strcspn", "memcmp", "memchr", "abort", "malloc", "calloc",
        "realloc", "free", "printf", "fprintf", "sprintf", "snprintf", "abs", "labs", "llabs",
        "fabs", "fabsf", "sqrt", "sqrtf", "floor", "floorf", "ceil",
        "ceilf", "trunc", "truncf", "round", "roundf", "fmod", "fmodf", "copysign", "copysignf",
        "fmin", "fminf", "fmax", "fmaxf", "pow", "exp", "log", "sin", "cos",
    ];
    let base = name.strip_prefix("__builtin_").unwrap_or(name);
    if MODELLED.contains(&base) {
        BuiltinRule::Modelled
    } else if let Some(lib) = LIBRARY.iter().find(|l| **l == base) {
        BuiltinRule::Library(lib)
    } else {
        match base {
            "constant_p" => BuiltinRule::ConstantP,
            "inf" | "inff" | "infl" | "huge_val" | "huge_valf" | "huge_vall" => BuiltinRule::Float { nan: false },
            "nan" | "nanf" | "nanl" => BuiltinRule::Float { nan: true },
            "assume" => BuiltinRule::Assume,
            "ia32_pause" => BuiltinRule::NoOp,
            _ => BuiltinRule::Unsupported,
        }
    }
}

/// Whether `node` is a literal, looking through parentheses and implicit conversions.
fn operand_is_literal(mut node: &JsonValue) -> bool {
    loop {
        match node.get_str("kind") {
            Some("ParenExpr" | "ImplicitCastExpr" | "ConstantExpr") => {
                match node.get_array("inner").and_then(|v| v.first()) {
                    Some(inner) => node = inner,
                    None => return false,
                }
            }
            Some("IntegerLiteral" | "FloatingLiteral" | "CharacterLiteral" | "StringLiteral") => return true,
            _ => return false,
        }
    }
}

/// Whether a lowered statement can change anything but the generated temporaries `temps`: a
/// store, a call, a jump, or an assignment to a local of the program, at any depth.
fn stmt_has_side_effect(s: &Stmt, temps: &HashSet<String>) -> bool {
    match s {
        Stmt::Store(..) | Stmt::StoreBitfield(..) | Stmt::Call(..) | Stmt::SealLocal(_) => true,
        Stmt::Seq(a, b) | Stmt::IfElse(_, a, b) | Stmt::SwitchCase(_, a, b) => {
            stmt_has_side_effect(a, temps) || stmt_has_side_effect(b, temps)
        }
        Stmt::Scope(_, b) | Stmt::Label(_, b) | Stmt::SwitchStmt(_, b) | Stmt::WhileLoop(_, b) => {
            stmt_has_side_effect(b, temps)
        }
        Stmt::Goto(_) | Stmt::Return(_) | Stmt::Break | Stmt::Continue => true,
        Stmt::SetLocal(n, _) | Stmt::Load(n, _, _) | Stmt::LoadBitfield(n, _, _, _) => !temps.contains(n),
        Stmt::Skip => false,
    }
}
