//! C type parser, size/alignment computation, and `offsetof` resolution.

use std::collections::HashMap;

use super::ir::{CTy, RecordLayout};
use super::json::JsonValue;
use super::layout::sanitize_record_tag;

/// Whether a type attribute (the text between `__attribute__((` and `))`) leaves the
/// representation of the type and the meaning of its values unchanged. `vector_size`,
/// `address_space`, calling conventions with another `va_list` and every attribute not listed
/// do not, or are not known to.
fn type_attr_is_neutral(text: &str) -> bool {
    let name = text.split(['(', ',', ' ']).next().unwrap_or("").trim();
    let name = name.strip_prefix("__").and_then(|n| n.strip_suffix("__")).unwrap_or(name);
    matches!(
        name,
        "noreturn" | "cdecl" | "sysv_abi" | "nothrow" | "const" | "pure" | "unused" | "deprecated"
            | "warn_unused_result" | "format" | "may_alias" | "noescape" | "counted_by"
    )
}

/// Remove C qualifiers ignored by Core-IR (`restrict`, `__restrict`, `volatile`)
/// strictly at identifier token boundaries so `*restrict` is stripped while `struct restrict_t` stays intact.
/// Note: `_Atomic` is intentionally NOT stripped since it can change size/alignment/semantics.
/// A type attribute is removed only if `type_attr_is_neutral`; any other is an error.
fn strip_c_qualifiers(raw: &str) -> Result<String, String> {
    let bytes = raw.as_bytes();
    let mut out = String::with_capacity(raw.len());
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let tok = &raw[start..i];
            if matches!(
                tok,
                "__attribute__" | "__attribute"
            ) {
                while i < bytes.len() && bytes[i].is_ascii_whitespace() {
                    i += 1;
                }
                if i < bytes.len() && bytes[i] == b'(' {
                    let attr_start = i;
                    let mut depth = 0usize;
                    while i < bytes.len() {
                        match bytes[i] {
                            b'(' => depth += 1,
                            b')' => {
                                depth = depth.saturating_sub(1);
                                if depth == 0 {
                                    i += 1;
                                    break;
                                }
                            }
                            _ => {}
                        }
                        i += 1;
                    }
                    let whole = &raw[attr_start..i];
                    let text = whole
                        .strip_prefix("((")
                        .and_then(|t| t.strip_suffix("))"))
                        .unwrap_or(whole);
                    if !type_attr_is_neutral(text) {
                        return Err(format!("type attribute `{text}` in `{raw}` is not supported"));
                    }
                }
                continue;
            }
            if matches!(
                tok,
                "restrict"
                    | "__restrict"
                    | "__restrict__"
                    | "volatile"
                    | "__volatile"
                    | "__volatile__"
            ) {
                continue;
            }
            out.push_str(tok);
        } else {
            let ch = raw[i..].chars().next().unwrap();
            if ch == ' ' && out.ends_with(' ') {
                // collapse adjacent spaces left after qualifier removal
            } else {
                out.push(ch);
            }
            i += ch.len_utf8();
        }
    }
    Ok(out.trim().to_string())
}

/// Parse a Clang C `qualType` string into `Core.CTy`, resolving typedefs when known.
/// Returns `Err` on any unrecognized or unsupported C type (never silently falls back to `i32`).
pub fn parse_ctype_with(raw: &str, typedefs: &HashMap<String, CTy>) -> Result<CTy, String> {
    let stripped = strip_c_qualifiers(raw)?;

    let s = stripped.as_str();

    // `_Atomic(T)` wrapper
    if let Some(rest) = s.strip_prefix("_Atomic(") {
        if let Some(inner) = rest.strip_suffix(')') {
            if find_top_open_paren(s) == Some(7) {
                return parse_ctype_with(inner, typedefs);
            }
        }
    }
    if let Some(rest) = s.strip_prefix("_Atomic ") {
        return parse_ctype_with(rest, typedefs);
    }

    // Function pointer `RET (*)(PARAMS)` / `RET (*const)(PARAMS)` / array of fn pointers `RET (*[N])(PARAMS)`
    // or pointer to array `ELEM (*)[N]...` — ONLY match `(*` at top-level paren depth 0 so a
    // function type taking a fn-pointer param like `void (int, void (*)(void *))` is NOT misparsed!
    if let Some(idx) = find_top_paren_star(s) {
        if let Some(end_paren) = find_matching_close_paren(s, idx) {
            let mid = s[idx + 2..end_paren].trim();
            let ret_str = s[..idx].trim();
            let rest = s[end_paren + 1..].trim();
            let rest_single_paren = rest.starts_with('(')
                && rest.ends_with(')')
                && find_top_open_paren(rest) == Some(0);
            if mid.is_empty() || mid == "const" {
                let is_const = mid == "const";
                if rest_single_paren {
                    let inner = &rest[1..rest.len() - 1];
                    let (params, variadic) = parse_param_list(inner, typedefs)?;
                    let fp = CTy::FnPtr {
                        ret: Box::new(parse_ctype_with(ret_str, typedefs)?),
                        params,
                        variadic,
                    };
                    return Ok(if is_const { CTy::Const(Box::new(fp)) } else { fp });
                } else if rest.starts_with('[') && rest.ends_with(']') {
                    let arr = parse_ctype_with(&format!("{ret_str} {rest}"), typedefs)?;
                    let p = CTy::Ptr(Box::new(arr));
                    return Ok(if is_const { CTy::Const(Box::new(p)) } else { p });
                }
            } else if matches!(mid, "*" | "* const" | "*const" | "const *" | "const * const" | "const *const") {
                let outer_const = mid.ends_with("const");
                let inner_const = mid.starts_with("const");
                if rest_single_paren {
                    let inner = &rest[1..rest.len() - 1];
                    let (params, variadic) = parse_param_list(inner, typedefs)?;
                    let fp = CTy::FnPtr {
                        ret: Box::new(parse_ctype_with(ret_str, typedefs)?),
                        params,
                        variadic,
                    };
                    let inner_ty = if inner_const { CTy::Const(Box::new(fp)) } else { fp };
                    let p = CTy::Ptr(Box::new(inner_ty));
                    return Ok(if outer_const { CTy::Const(Box::new(p)) } else { p });
                }
            } else if mid.starts_with('(')
                && mid.ends_with(')')
                && find_matching_close_paren(mid, 0) == Some(mid.len() - 1)
                && rest_single_paren
            {
                // Function returning a function pointer: `RET (*(OUTER_PARAMS))(INNER_PARAMS)`
                let outer_inner = &mid[1..mid.len() - 1];
                let (outer_params, outer_va) = parse_param_list(outer_inner, typedefs)?;
                let inner_inner = &rest[1..rest.len() - 1];
                let (inner_params, inner_va) = parse_param_list(inner_inner, typedefs)?;
                let ret_fn = CTy::FnPtr {
                    ret: Box::new(parse_ctype_with(ret_str, typedefs)?),
                    params: inner_params,
                    variadic: inner_va,
                };
                return Ok(CTy::FnPtr {
                    ret: Box::new(ret_fn),
                    params: outer_params,
                    variadic: outer_va,
                });
            } else if (mid.starts_with("(*)") || mid.starts_with("(*const)"))
                && mid.ends_with(')')
                && rest_single_paren
            {
                // Pointer to function returning a function pointer: `RET (*(*)(OUTER_PARAMS))(INNER_PARAMS)`
                let after_star = if let Some(r) = mid.strip_prefix("(*)") {
                    r.trim()
                } else {
                    mid.strip_prefix("(*const)").unwrap_or("").trim()
                };
                if after_star.starts_with('(')
                    && after_star.ends_with(')')
                    && find_matching_close_paren(after_star, 0) == Some(after_star.len() - 1)
                {
                    let (outer_params, outer_va) =
                        parse_param_list(&after_star[1..after_star.len() - 1], typedefs)?;
                    let (inner_params, inner_va) =
                        parse_param_list(&rest[1..rest.len() - 1], typedefs)?;
                    let ret_fn = CTy::FnPtr {
                        ret: Box::new(parse_ctype_with(ret_str, typedefs)?),
                        params: inner_params,
                        variadic: inner_va,
                    };
                    return Ok(CTy::FnPtr {
                        ret: Box::new(ret_fn),
                        params: outer_params,
                        variadic: outer_va,
                    });
                }
            } else {
                let (arr_const, mid_arr) = if let Some(r) = mid.strip_prefix("const") {
                    (true, r.trim())
                } else {
                    (false, mid)
                };
                if mid_arr.starts_with('[')
                    && mid_arr.ends_with(']')
                    && rest_single_paren
                {
                    let inner_sz = mid_arr[1..mid_arr.len() - 1].trim();
                    let n_opt = if inner_sz.is_empty() {
                        Some(0usize)
                    } else {
                        inner_sz.parse::<usize>().ok()
                    };
                    if let Some(n) = n_opt {
                        let inner = &rest[1..rest.len() - 1];
                        let (params, variadic) = parse_param_list(inner, typedefs)?;
                        let fp = CTy::FnPtr {
                            ret: Box::new(parse_ctype_with(ret_str, typedefs)?),
                            params,
                            variadic,
                        };
                        let elem = if arr_const { CTy::Const(Box::new(fp)) } else { fp };
                        return Ok(CTy::Array(Box::new(elem), n));
                    }
                }
            }
        }
    }

    // Function type `RET (PARAMS)` — skip anonymous record tags `(unnamed at ...)` / `(anonymous at ...)`,
    // and unwrap redundant Clang parenthesized fn-ptr declarators such as `void ((*)(int))` or
    // `void (*(*)(size_t, void **))`.
    if s.ends_with(')') {
        if let Some(pidx) = find_top_open_paren(s) {
            let ret_str = s[..pidx].trim();
            let inner = s[pidx + 1..s.len() - 1].trim();
            let is_anon_rec = inner.starts_with("unnamed ") || inner.starts_with("anonymous ");
            if !ret_str.is_empty() && !is_anon_rec && ret_str != "_Atomic" {
                let inner_no_stars = inner.trim_start_matches(['*', ' ']);
                let is_wrapped_paren = inner_no_stars.starts_with('(')
                    && inner_no_stars.ends_with(')')
                    && find_matching_close_paren(inner_no_stars, 0) == Some(inner_no_stars.len() - 1);
                let is_wrapped_ptr = inner.starts_with('*')
                    && inner
                        .split_whitespace()
                        .all(|tok| matches!(tok.trim_start_matches('*'), "" | "const"));
                if inner_no_stars.starts_with("(*")
                    || inner.starts_with("const (*")
                    || is_wrapped_paren
                    || is_wrapped_ptr
                {
                    return parse_ctype_with(&format!("{ret_str} {inner}"), typedefs);
                }
                let (params, variadic) = parse_param_list(inner, typedefs)?;
                return Ok(CTy::FnPtr {
                    ret: Box::new(parse_ctype_with(ret_str, typedefs)?),
                    params,
                    variadic,
                });
            }
        }
    }

    // Array suffix `[N]` or incomplete/flexible array `[]`
    // (peel outermost/leftmost `[N]` so `int [3][4]` => `Array(Array(i32, 4), 3)`)
    if s.ends_with(']') {
        if let Some(open) = s.find('[') {
            if let Some(rel_close) = s[open..].find(']') {
                let close = open + rel_close;
                let inside = s[open + 1..close].trim();
                let n_opt = if inside.is_empty() {
                    Some(0usize)
                } else {
                    inside.parse::<usize>().ok()
                };
                if let Some(n) = n_opt {
                    let elem_str = format!("{}{}", s[..open].trim_end(), &s[close + 1..]);
                    let elem = parse_ctype_with(&elem_str, typedefs)?;
                    return Ok(CTy::Array(Box::new(elem), n));
                }
            }
        }
    }

    // Trailing `const` on pointer: `T * const` or `T *const`
    if let Some(base) = s.strip_suffix(" const") {
        if base.trim_end().ends_with('*') {
            return Ok(CTy::Const(Box::new(parse_ctype_with(base, typedefs)?)));
        }
    }
    if let Some(base) = s.strip_suffix("*const") {
        if let Some(fn_ty) = typedefs.get(&format!("__bare_fn:{}", base.trim())) {
            return Ok(CTy::Const(Box::new(fn_ty.clone())));
        }
        return Ok(CTy::Const(Box::new(CTy::Ptr(Box::new(parse_ctype_with(base, typedefs)?)))));
    }

    // Pointer suffix `*`
    if let Some(base) = s.strip_suffix('*') {
        if let Some(fn_ty) = typedefs.get(&format!("__bare_fn:{}", base.trim())) {
            return Ok(fn_ty.clone());
        }
        return Ok(CTy::Ptr(Box::new(parse_ctype_with(base, typedefs)?)));
    }

    // Leading/trailing `const`
    if let Some(inner) = s.strip_prefix("const ") {
        return Ok(CTy::Const(Box::new(parse_ctype_with(inner, typedefs)?)));
    }
    if let Some(inner) = s.strip_suffix(" const") {
        return Ok(CTy::Const(Box::new(parse_ctype_with(inner, typedefs)?)));
    }

    if let Some(tag) = s.strip_prefix("struct ") {
        return Ok(CTy::Struct(sanitize_record_tag(tag)));
    }
    if let Some(tag) = s.strip_prefix("union ") {
        return Ok(CTy::Union(sanitize_record_tag(tag)));
    }
    if s.starts_with("enum ") {
        // An untagged enumeration is named by where it is declared: `enum (unnamed at f.c:3:5)`,
        // inside a record `enum S::(unnamed at f.c:3:5)`.
        let anon_pos = ["(unnamed at ", "(anonymous at ", "(unnamed enum at "]
            .iter()
            .find_map(|m| s.find(m).map(|i| &s[i + m.len()..]))
            .and_then(|rest| rest.strip_suffix(')'))
            .and_then(|loc| {
                let mut it = loc.rsplitn(3, ':');
                let col = it.next()?.parse::<u64>().ok()?;
                let line = it.next()?.parse::<u64>().ok()?;
                Some(format!("__enum_at:{line}:{col}"))
            });
        let is_anon = s.contains(" at ") && s.ends_with(')');
        let key = match (&anon_pos, is_anon) {
            (Some(k), _) => k.clone(),
            (None, true) => return Err(format!("cannot tell which enumeration `{s}` names")),
            (None, false) => s.to_string(),
        };
        if typedefs.contains_key(&format!("__enum_conflict:{key}")) {
            return Err(format!(
                "enumeration type `{s}` names two enumerations with different underlying types"
            ));
        }
        if let Some(resolved) = typedefs.get(&key) {
            return Ok(resolved.clone());
        }
        if is_anon {
            return Err(format!("enumeration type `{s}` has no definition in this translation unit"));
        }
        // A tag that is only declared (`enum E;`, a GNU extension): no object of the type can
        // exist, only pointers to it, and all enumeration pointers have one representation.
        return Ok(CTy::Int("u32"));
    }


    if let Some(resolved) = typedefs.get(s) {
        return Ok(resolved.clone());
    }

    match s {
        "void" => Ok(CTy::Void),
        "_Bool" | "bool" => Ok(CTy::Bool),
        "char" | "signed char" => Ok(CTy::Int("i8")),
        "unsigned char" => Ok(CTy::Int("u8")),
        "short" | "signed short" | "short int" | "signed short int" => Ok(CTy::Int("i16")),
        "unsigned short" | "unsigned short int" => Ok(CTy::Int("u16")),
        "int" | "signed" | "signed int" => Ok(CTy::Int("i32")),
        "unsigned" | "unsigned int" => Ok(CTy::Int("u32")),
        "long"
        | "signed long"
        | "long int"
        | "signed long int"
        | "long long"
        | "signed long long"
        | "long long int"
        | "signed long long int" => Ok(CTy::Int("i64")),
        "unsigned long" | "unsigned long int" | "unsigned long long" | "unsigned long long int" => {
            Ok(CTy::Int("u64"))
        }
        "__int128" | "signed __int128" | "__int128_t" => Ok(CTy::Int("i128")),
        "unsigned __int128" | "__uint128_t" => Ok(CTy::Int("u128")),
        // Clang >= 22 predefined sugar types: the type of `sizeof`/`strlen` results and of
        // pointer subtraction is printed under these names instead of the LP64 base type.
        "__size_t" => Ok(CTy::Int("u64")),
        "__signed_size_t" | "__ptrdiff_t" => Ok(CTy::Int("i64")),
        "float" => Ok(CTy::Flt("f32")),
        "double" | "long double" => Ok(CTy::Flt("f64")),
        // Clang AST type string for compiler builtins (e.g. `__builtin_va_start`, `__builtin_expect`).
        "<builtin fn type>" => Ok(CTy::FnPtr {
            ret: Box::new(CTy::Void),
            params: Vec::new(),
            variadic: true,
        }),
        _ => Err(format!("unsupported or unresolved C type: `{raw}`")),
    }
}

#[cfg(test)]
pub fn parse_ctype(raw: &str) -> CTy {
    parse_ctype_with(raw, &HashMap::new()).unwrap_or_else(|e| panic!("parse_ctype({raw:?}) failed: {e}"))
}

fn find_top_paren_star(s: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    let mut depth = 0usize;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'(' => {
                if depth == 0 && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
                    return Some(i);
                }
                depth += 1;
            }
            b')' => {
                depth = depth.saturating_sub(1);
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn find_matching_close_paren(s: &str, open_idx: usize) -> Option<usize> {
    let bytes = s.as_bytes();
    let mut depth = 0usize;
    for (i, &b) in bytes.iter().enumerate().skip(open_idx) {
        match b {
            b'(' => depth += 1,
            b')' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

fn find_top_open_paren(s: &str) -> Option<usize> {
    let mut depth = 0usize;
    let bytes = s.as_bytes();
    for i in (0..bytes.len()).rev() {
        match bytes[i] {
            b')' => depth += 1,
            b'(' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

fn parse_param_list(inner: &str, typedefs: &HashMap<String, CTy>) -> Result<(Vec<CTy>, bool), String> {
    let trimmed = inner.trim();
    if trimmed.is_empty() || trimmed == "void" {
        return Ok((Vec::new(), false));
    }
    let mut parts = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (i, ch) in trimmed.char_indices() {
        match ch {
            '(' | '[' => depth += 1,
            ')' | ']' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                parts.push(trimmed[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
    }
    parts.push(trimmed[start..].trim());
    let mut variadic = false;
    let mut params = Vec::new();
    for p in parts {
        if p == "..." {
            variadic = true;
        } else if !p.is_empty() {
            // The type of a function takes each parameter unqualified (C17 6.7.6.3p15):
            // `int (*)(const int)` is `int (*)(int)`. Clang prints the type as written.
            params.push(parse_ctype_with(p, typedefs)?.unqual().clone());
        }
    }
    Ok((params, variadic))
}

pub(super) fn type_from_field(
    node: &JsonValue,
    field: &str,
    typedefs: &HashMap<String, CTy>,
) -> Option<CTy> {
    let ty = node.get(field)?;
    let qt = ty
        .get_str("desugaredQualType")
        .or_else(|| ty.get_str("qualType"))?;
    parse_ctype_with(qt, typedefs).ok()
}

pub(super) fn type_from_node(node: &JsonValue, typedefs: &HashMap<String, CTy>) -> Result<CTy, String> {
    if let Some(ty) = node.get("type") {
        if let Some(desug) = ty.get_str("desugaredQualType") {
            return parse_ctype_with(desug, typedefs);
        }
        if let Some(qt) = ty.get_str("qualType") {
            return parse_ctype_with(qt, typedefs);
        }
    }
    Err(format!(
        "AST node `{}` missing `type` qualType",
        node.get_str("kind").unwrap_or("?")
    ))
}

pub(super) fn fn_sig_from_type(
    node: &JsonValue,
    typedefs: &HashMap<String, CTy>,
) -> Result<(CTy, Vec<CTy>, bool), String> {
    let qt = node
        .get("type")
        .and_then(|t| t.get_str("desugaredQualType").or_else(|| t.get_str("qualType")))
        .ok_or_else(|| {
            format!(
                "function AST node `{}` missing `type` qualType",
                node.get_str("name").unwrap_or("?")
            )
        })?;
    match parse_ctype_with(qt, typedefs)? {
        CTy::FnPtr {
            ret,
            params,
            variadic,
        } => Ok((*ret, params, variadic)),
        other => Ok((other, Vec::new(), false)),
    }
}

pub(super) fn int_kind_of(ty: &CTy) -> &'static str {
    match ty.unqual() {
        CTy::Int(k) => k,
        CTy::Bool => "i32",
        _ => "i32",
    }
}

pub(super) fn sizeof_ctype(ty: &CTy, layouts: &HashMap<String, RecordLayout>) -> Option<usize> {
    match ty.unqual() {
        CTy::Void => Some(1),
        CTy::Bool => Some(1),
        CTy::Int("i8" | "u8") => Some(1),
        CTy::Int("i16" | "u16") => Some(2),
        CTy::Int("i32" | "u32") | CTy::Flt("f32") => Some(4),
        CTy::Int("i64" | "u64") | CTy::Flt("f64") | CTy::Ptr(_) | CTy::FnPtr { .. } => Some(8),
        CTy::Int("i128" | "u128") => Some(16),
        CTy::Array(elem, n) => sizeof_ctype(elem, layouts).map(|e| e * n),
        CTy::Struct(tag) | CTy::Union(tag) => layouts.get(tag).map(|l| l.size),
        _ => None,
    }
}

pub(super) fn compute_offsetof(
    root_ty: &CTy,
    member_path: &str,
    layouts: &HashMap<String, RecordLayout>,
    typedefs: &HashMap<String, CTy>,
) -> Option<usize> {
    let mut cur_ty = root_ty.unqual().clone();
    let mut total = 0usize;
    for part in member_path.split('.') {
        let part = part.trim();
        let (fname, arr_idx) = if let Some(b) = part.find('[') {
            let idx = part[b + 1..].trim_end_matches(']').trim().parse::<usize>().ok()?;
            (part[..b].trim(), Some(idx))
        } else {
            (part, None)
        };
        let tag = cur_ty.record_tag()?;
        let lay = layouts.get(&tag)?;
        let fld = lay.fields.iter().find(|f| f.name == fname)?;
        total += fld.offset;
        cur_ty = parse_ctype_with(&fld.raw_ty, typedefs).ok()?.unqual().clone();
        if let Some(idx) = arr_idx {
            if let CTy::Array(elem, _) = cur_ty {
                total += idx * sizeof_ctype(&elem, layouts)?;
                cur_ty = (*elem).unqual().clone();
            } else {
                return None;
            }
        }
    }
    Some(total)
}


pub(super) fn alignof_ctype(ty: &CTy, layouts: &HashMap<String, RecordLayout>) -> Option<usize> {
    match ty.unqual() {
        CTy::Void | CTy::Bool | CTy::Int("i8" | "u8") => Some(1),
        CTy::Int("i16" | "u16") => Some(2),
        CTy::Int("i32" | "u32") | CTy::Flt("f32") => Some(4),
        CTy::Int("i64" | "u64") | CTy::Flt("f64") | CTy::Ptr(_) | CTy::FnPtr { .. } => Some(8),
        CTy::Int("i128" | "u128") => Some(16),
        CTy::Array(elem, _) => alignof_ctype(elem, layouts),
        CTy::Struct(tag) | CTy::Union(tag) => layouts.get(tag).map(|l| l.align),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_parse_ctype_clang_predefined_sugar_types() {
        let td = HashMap::new();
        assert_eq!(parse_ctype_with("__size_t", &td).unwrap(), CTy::Int("u64"));
        assert_eq!(parse_ctype_with("__signed_size_t", &td).unwrap(), CTy::Int("i64"));
        assert_eq!(parse_ctype_with("__ptrdiff_t", &td).unwrap(), CTy::Int("i64"));
        assert!(matches!(
            parse_ctype_with("__size_t (*)(const char *)", &td).unwrap(),
            CTy::FnPtr { .. }
        ));
    }

    #[test]
    fn test_parse_ctype_rejects_unknown_and_unsupported_types() {
        let td = HashMap::new();
        assert!(parse_ctype_with("unknown_custom_type", &td).is_err());
        assert!(parse_ctype_with("_Complex double", &td).is_err());
        assert!(parse_ctype_with("_Float128", &td).is_err());
        assert!(parse_ctype_with("__m128i", &td).is_err());
        assert_eq!(
            parse_ctype_with("char []", &td).unwrap(),
            CTy::Array(Box::new(CTy::Int("i8")), 0)
        );
        assert_eq!(
            parse_ctype_with("signed long long", &td).unwrap(),
            CTy::Int("i64")
        );
        assert!(matches!(
            parse_ctype_with("void ((*)(void *, void **))", &td).unwrap(),
            CTy::FnPtr { .. }
        ));
        assert!(matches!(
            parse_ctype_with("void (*(*)(unsigned long, void **))", &td).unwrap(),
            CTy::FnPtr { .. }
        ));
        assert!(matches!(
            parse_ctype_with("int (*(int))(char *, int)", &td).unwrap(),
            CTy::FnPtr { .. }
        ));
        assert!(matches!(
            parse_ctype_with("void (*(unsigned long, void **))", &td).unwrap(),
            CTy::FnPtr { .. }
        ));
        assert!(matches!(
            parse_ctype_with("void ((void *, void **))", &td).unwrap(),
            CTy::FnPtr { .. }
        ));
        assert_eq!(
            parse_ctype_with("void (*)", &td).unwrap(),
            CTy::Ptr(Box::new(CTy::Void))
        );
        assert_eq!(
            parse_ctype_with("void (*const)", &td).unwrap(),
            CTy::Const(Box::new(CTy::Ptr(Box::new(CTy::Void))))
        );
    }
}

