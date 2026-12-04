//! C and `.c.lean` lexer/comment stripper, type/struct context collector,
//! function extractor, and local variable environment builder for `ub-audit`.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

pub const C_KEYWORDS: &[&str] = &[
    "auto", "break", "case", "char", "const", "continue", "default", "do",
    "double", "else", "enum", "extern", "float", "for", "goto", "if",
    "inline", "int", "long", "register", "restrict", "return", "short",
    "signed", "sizeof", "static", "struct", "switch", "typedef", "union",
    "unsigned", "void", "volatile", "while", "_Bool", "_Complex", "_Imaginary",
    "_Alignof", "_Alignas", "_Atomic", "_Generic", "_Noreturn", "_Static_assert",
    "typeof", "__typeof__", "__alignof__", "__extension__", "__attribute__",
    "NULL", "true", "false",
];

pub const C_TYPE_WORDS: &[&str] = &[
    "void", "char", "short", "int", "long", "float", "double", "signed",
    "unsigned", "const", "volatile", "restrict", "struct", "union", "enum",
    "static", "extern", "inline", "register", "_Bool", "_Atomic", "size_t",
    "ssize_t", "ptrdiff_t", "intptr_t", "uintptr_t", "int8_t", "uint8_t",
    "int16_t", "uint16_t", "int32_t", "uint32_t", "int64_t", "uint64_t",
    "bool", "va_list",
];

pub const CONTROL_KEYWORDS: &[&str] = &[
    "if", "else", "for", "while", "do", "switch", "case", "default",
    "return", "break", "continue", "goto", "sizeof", "typeof", "__typeof__",
    "_Alignof", "_Static_assert", "struct", "union", "enum", "typedef", "extern",
];

pub const DEFAULT_UNSIGNED_TYPES: &[&str] = &[
    "unsigned", "size_t", "uint8_t", "uint16_t", "uint32_t", "uint64_t",
    "uintptr_t", "uintmax_t", "uInt", "uLong", "uLongf", "Byte", "Bytef",
    "z_size_t", "z_crc_t", "bool", "_Bool", "U8", "U16", "U32", "U64",
    "BYTE", "u_char", "u_short", "u_int", "u_long", "uchar", "uint", "ulong",
    "__uint8_t", "__uint16_t", "__uint32_t", "__uint64_t", "uint_fast8_t",
    "uint_fast16_t", "uint_fast32_t", "uint_fast64_t", "uint_least8_t",
    "uint_least16_t", "uint_least32_t", "uint_least64_t",
];

pub const DEFAULT_SIGNED_TYPES: &[&str] = &[
    "signed", "int", "short", "long", "int8_t", "int16_t", "int32_t", "int64_t",
    "ssize_t", "ptrdiff_t", "intptr_t", "intmax_t", "off_t", "off64_t",
    "z_off_t", "z_off64_t", "S8", "S16", "S32", "S64",
    "__int8_t", "__int16_t", "__int32_t", "__int64_t", "__off_t", "__off64_t",
    "__ssize_t",
];

#[inline]
pub fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

#[inline]
pub fn is_ident_cont(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

pub fn is_c_keyword(w: &str) -> bool {
    C_KEYWORDS.contains(&w)
}

pub fn is_c_type_word(w: &str) -> bool {
    C_TYPE_WORDS.contains(&w)
}

pub fn is_control_keyword(w: &str) -> bool {
    CONTROL_KEYWORDS.contains(&w)
}

pub fn collapse_ws(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut in_ws = true;
    for ch in s.chars() {
        if ch.is_ascii_whitespace() {
            if !in_ws {
                out.push(' ');
                in_ws = true;
            }
        } else {
            out.push(ch);
            in_ws = false;
        }
    }
    if out.ends_with(' ') {
        out.pop();
    }
    out
}

pub fn extract_idents(s: &str) -> Vec<&str> {
    let b = s.as_bytes();
    let n = b.len();
    let mut out = Vec::new();
    let mut i = 0;
    while i < n {
        if is_ident_start(b[i]) {
            let start = i;
            i += 1;
            while i < n && is_ident_cont(b[i]) {
                i += 1;
            }
            out.push(&s[start..i]);
        } else {
            i += 1;
        }
    }
    out
}

/// Find every whole-word occurrence of `word` (where word chars are ASCII `[A-Za-z0-9_]`) in `text`.
pub fn find_word_positions(text: &str, word: &str) -> Vec<usize> {
    if word.is_empty() || word.len() > text.len() {
        return Vec::new();
    }
    let b = text.as_bytes();
    let wb = word.as_bytes();
    let wlen = wb.len();
    let mut out = Vec::new();
    let mut pos = 0;
    while pos + wlen <= b.len() {
        if let Some(rel) = text[pos..].find(word) {
            let idx = pos + rel;
            let left_ok = idx == 0 || !is_ident_cont(b[idx - 1]);
            let right_ok = idx + wlen == b.len() || !is_ident_cont(b[idx + wlen]);
            if left_ok && right_ok {
                out.push(idx);
            }
            pos = idx + 1;
        } else {
            break;
        }
    }
    out
}

pub fn contains_word(text: &str, word: &str) -> bool {
    !find_word_positions(text, word).is_empty()
}

pub fn is_valid_ident(s: &str) -> bool {
    let b = s.as_bytes();
    !b.is_empty() && is_ident_start(b[0]) && b[1..].iter().all(|&c| is_ident_cont(c))
}

/// Strip Lean (`/- ... -/`, `-- ...`) and C (`/* ... */`, `// ...`) comments, and optionally
/// string/char literals, replacing every stripped byte (except `\n`) with ASCII space so exact
/// byte offsets and line numbers remain identical to `text`.
pub fn strip_comments_and_strings(text: &str, keep_strings: bool) -> String {
    let b = text.as_bytes();
    let n = b.len();
    let mut out = Vec::with_capacity(n);
    let mut i = 0;

    while i < n {
        // Lean nested block comment `/- ... -/`
        if b[i] == b'/' && i + 1 < n && b[i + 1] == b'-' {
            let mut depth = 1usize;
            out.extend_from_slice(b"  ");
            i += 2;
            while i < n && depth > 0 {
                if b[i] == b'/' && i + 1 < n && b[i + 1] == b'-' {
                    depth += 1;
                    out.extend_from_slice(b"  ");
                    i += 2;
                } else if b[i] == b'-' && i + 1 < n && b[i + 1] == b'/' {
                    depth -= 1;
                    out.extend_from_slice(b"  ");
                    i += 2;
                } else {
                    out.push(if b[i] == b'\n' { b'\n' } else { b' ' });
                    i += 1;
                }
            }
            continue;
        }
        // C block comment `/* ... */`
        if b[i] == b'/' && i + 1 < n && b[i + 1] == b'*' {
            out.extend_from_slice(b"  ");
            i += 2;
            while i < n {
                if b[i] == b'*' && i + 1 < n && b[i + 1] == b'/' {
                    out.extend_from_slice(b"  ");
                    i += 2;
                    break;
                }
                out.push(if b[i] == b'\n' { b'\n' } else { b' ' });
                i += 1;
            }
            continue;
        }
        // C line comment `// ...`
        if b[i] == b'/' && i + 1 < n && b[i + 1] == b'/' {
            while i < n && b[i] != b'\n' {
                out.push(b' ');
                i += 1;
            }
            continue;
        }
        // Lean line comment `(?<=[ \t\n\r])--(?=[ \t\n\r-])[^\n]*`
        if b[i] == b'-'
            && i + 1 < n
            && b[i + 1] == b'-'
            && i > 0
            && matches!(b[i - 1], b' ' | b'\t' | b'\n' | b'\r')
            && i + 2 < n
            && matches!(b[i + 2], b' ' | b'\t' | b'\n' | b'\r' | b'-')
        {
            while i < n && b[i] != b'\n' {
                out.push(b' ');
                i += 1;
            }
            continue;
        }
        // Double-quoted string literal `"..."`
        if b[i] == b'"' {
            let start = i;
            let mut j = i + 1;
            let mut closed = false;
            while j < n && b[j] != b'\n' {
                if b[j] == b'\\' && j + 1 < n {
                    j += 2;
                    continue;
                }
                if b[j] == b'"' {
                    j += 1;
                    closed = true;
                    break;
                }
                j += 1;
            }
            if closed {
                if keep_strings {
                    out.extend_from_slice(&b[start..j]);
                } else {
                    for &c in &b[start..j] {
                        out.push(if c == b'\n' { b'\n' } else { b' ' });
                    }
                }
                i = j;
                continue;
            }
        }
        // Single-quoted char literal `(?<![A-Za-z0-9_'])'(?:\\.|[^'\\\n]){1,8}'`
        if b[i] == b'\'' {
            let prev_ok = i == 0 || (!is_ident_cont(b[i - 1]) && b[i - 1] != b'\'');
            if prev_ok {
                let start = i;
                let mut j = i + 1;
                let mut units = 0usize;
                let mut closed = false;
                while j < n && b[j] != b'\n' && units <= 8 {
                    if b[j] == b'\'' && units >= 1 {
                        j += 1;
                        closed = true;
                        break;
                    }
                    if b[j] == b'\\' && j + 1 < n && b[j + 1] != b'\n' {
                        j += 2;
                        units += 1;
                        continue;
                    }
                    if b[j] == b'\\' || b[j] == b'\'' {
                        break;
                    }
                    j += 1;
                    units += 1;
                }
                if closed {
                    if keep_strings {
                        out.extend_from_slice(&b[start..j]);
                    } else {
                        for _ in start..j {
                            out.push(b' ');
                        }
                    }
                    i = j;
                    continue;
                }
            }
        }
        out.push(b[i]);
        i += 1;
    }

    String::from_utf8(out).expect("strip_comments_and_strings preserves UTF-8")
}

pub fn find_matching_delim(text: &str, open_idx: usize, open_ch: u8, close_ch: u8) -> Option<usize> {
    let b = text.as_bytes();
    let mut depth = 0usize;
    for (i, &c) in b.iter().enumerate().skip(open_idx) {
        if c == open_ch {
            depth += 1;
        } else if c == close_ch {
            depth -= 1;
            if depth == 0 {
                return Some(i);
            }
        }
    }
    None
}

pub fn split_top_level_commas(text: &str) -> Vec<String> {
    let mut parts = Vec::new();
    let mut cur = String::new();
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    for ch in text.chars() {
        match ch {
            '(' => paren += 1,
            ')' => paren = paren.saturating_sub(1),
            '[' => bracket += 1,
            ']' => bracket = bracket.saturating_sub(1),
            '{' => brace += 1,
            '}' => brace = brace.saturating_sub(1),
            ',' if paren == 0 && bracket == 0 && brace == 0 => {
                parts.push(cur.trim().to_string());
                cur.clear();
                continue;
            }
            _ => {}
        }
        cur.push(ch);
    }
    let tail = cur.trim();
    if !tail.is_empty() {
        parts.push(tail.to_string());
    }
    parts
}

/// Parse a C integer literal (hex `0x...`, binary `0b...`, octal `0...`, or decimal).
pub fn parse_c_int_literal(tok: &str) -> Option<i128> {
    let s = tok
        .trim()
        .trim_end_matches(|c: char| matches!(c, 'u' | 'U' | 'l' | 'L'));
    if s.is_empty() {
        return None;
    }
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        if hex.is_empty() || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
            return None;
        }
        return i128::from_str_radix(hex, 16).ok();
    }
    if let Some(bin) = s.strip_prefix("0b").or_else(|| s.strip_prefix("0B")) {
        if bin.is_empty() || !bin.bytes().all(|b| b == b'0' || b == b'1') {
            return None;
        }
        return i128::from_str_radix(bin, 2).ok();
    }
    if s.len() > 1 && s.starts_with('0') {
        if s.bytes().all(|b| (b'0'..=b'7').contains(&b)) {
            return i128::from_str_radix(s, 8).ok();
        }
        return None;
    }
    if s.bytes().all(|b| b.is_ascii_digit()) {
        return s.parse::<i128>().ok();
    }
    None
}

pub fn strip_outer_parens(expr: &str) -> &str {
    let mut s = expr.trim();
    while s.starts_with('(') && s.ends_with(')') {
        if find_matching_delim(s, 0, b'(', b')') == Some(s.len() - 1) {
            s = s[1..s.len() - 1].trim();
        } else {
            break;
        }
    }
    s
}

pub fn is_const_int(expr: &str) -> Option<i128> {
    let s = strip_outer_parens(expr);
    let (neg, body) = if let Some(rest) = s.strip_prefix('-') {
        (true, rest)
    } else {
        (false, s)
    };
    let val = parse_c_int_literal(body)?;
    Some(if neg { -val } else { val })
}

pub fn is_zero_literal(expr: &str) -> bool {
    let s = strip_outer_parens(expr);
    let core = s.trim_end_matches(|c: char| matches!(c, 'u' | 'U' | 'l' | 'L'));
    if core.is_empty() {
        return false;
    }
    if let Some(hex) = core.strip_prefix("0x").or_else(|| core.strip_prefix("0X")) {
        !hex.is_empty() && hex.bytes().all(|b| b == b'0')
    } else {
        core.bytes().all(|b| b == b'0')
    }
}

#[derive(Debug, Clone)]
pub struct TypeContext {
    pub ptr_typedefs: BTreeSet<String>,
    pub signed_typedefs: BTreeSet<String>,
    pub unsigned_typedefs: BTreeSet<String>,
    pub fnptr_typedefs: BTreeSet<String>,
    pub struct_fields: BTreeMap<String, BTreeMap<String, String>>,
    pub field_kinds: BTreeMap<String, BTreeSet<String>>,
    pub typedef_to_struct: BTreeMap<String, String>,
    pub macros: BTreeMap<String, String>,
}

impl Default for TypeContext {
    fn default() -> Self {
        Self {
            ptr_typedefs: BTreeSet::new(),
            signed_typedefs: DEFAULT_SIGNED_TYPES.iter().map(|s| s.to_string()).collect(),
            unsigned_typedefs: DEFAULT_UNSIGNED_TYPES.iter().map(|s| s.to_string()).collect(),
            fnptr_typedefs: BTreeSet::new(),
            struct_fields: BTreeMap::new(),
            field_kinds: BTreeMap::new(),
            typedef_to_struct: BTreeMap::new(),
            macros: BTreeMap::new(),
        }
    }
}

pub fn has_fnptr_star(s: &str) -> bool {
    let b = s.as_bytes();
    for i in 0..b.len() {
        if b[i] == b'(' {
            let mut j = i + 1;
            while j < b.len() && b[j].is_ascii_whitespace() {
                j += 1;
            }
            if j < b.len() && b[j] == b'*' {
                return true;
            }
        }
    }
    false
}

/// Extract the name from `(*name)(` or `(*)(` function-pointer declarator.
/// Returns `Some(name)` (possibly empty string if anonymous `(*)(`) if found.
pub fn find_fnptr_decl_name(s: &str, require_trailing_lparen: bool) -> Option<String> {
    let b = s.as_bytes();
    let n = b.len();
    for i in 0..n {
        if b[i] != b'(' {
            continue;
        }
        let mut j = i + 1;
        while j < n && b[j].is_ascii_whitespace() {
            j += 1;
        }
        if j >= n || b[j] != b'*' {
            continue;
        }
        j += 1;
        while j < n && b[j].is_ascii_whitespace() {
            j += 1;
        }
        let name_start = j;
        if j < n && is_ident_start(b[j]) {
            j += 1;
            while j < n && is_ident_cont(b[j]) {
                j += 1;
            }
        }
        let name_end = j;
        while j < n && b[j].is_ascii_whitespace() {
            j += 1;
        }
        if j >= n || b[j] != b')' {
            continue;
        }
        j += 1;
        if require_trailing_lparen {
            while j < n && b[j].is_ascii_whitespace() {
                j += 1;
            }
            if j >= n || b[j] != b'(' {
                continue;
            }
        }
        return Some(s[name_start..name_end].to_string());
    }
    None
}

impl TypeContext {
    pub fn classify_type(&self, type_str: &str) -> &'static str {
        let s = collapse_ws(type_str);
        if s.is_empty() {
            return "unknown";
        }
        if has_fnptr_star(&s) {
            return "fnptr";
        }
        if s.contains('*') {
            return "ptr";
        }
        let toks: BTreeSet<&str> = extract_idents(&s).into_iter().collect();
        if toks.iter().any(|t| self.fnptr_typedefs.contains(*t)) {
            return "fnptr";
        }
        if toks.iter().any(|t| self.ptr_typedefs.contains(*t)) {
            return "ptr";
        }
        if toks.contains("unsigned") {
            return "unsigned";
        }
        if toks.contains("signed") {
            return "signed";
        }
        if toks.contains("float") || toks.contains("double") {
            return "other";
        }
        if toks.iter().any(|t| self.unsigned_typedefs.contains(*t)) {
            return "unsigned";
        }
        if toks.iter().any(|t| self.signed_typedefs.contains(*t)) {
            return "signed";
        }
        if toks.contains("char") {
            // Plain `char` is signed on LP64 x86_64 Linux (default target).
            return "signed";
        }
        "unknown"
    }

    pub fn struct_of_type(&self, type_str: &str) -> Option<String> {
        let toks = extract_idents(type_str);
        for w in toks.windows(2) {
            if matches!(w[0], "struct" | "union") {
                return Some(w[1].to_string());
            }
        }
        for tok in toks {
            if let Some(target) = self.typedef_to_struct.get(tok) {
                return Some(target.clone());
            }
            if self.struct_fields.contains_key(tok) {
                return Some(tok.to_string());
            }
        }
        None
    }

    pub fn field_kind(&self, base_struct: Option<&str>, field_name: &str) -> &'static str {
        if let Some(bs) = base_struct {
            if let Some(fields) = self.struct_fields.get(bs) {
                if let Some(k) = fields.get(field_name) {
                    return intern_kind(k);
                }
            }
        }
        if let Some(ks) = self.field_kinds.get(field_name) {
            if ks.len() == 1 {
                if let Some(k) = ks.iter().next() {
                    return intern_kind(k);
                }
            }
        }
        "unknown"
    }
}

pub fn intern_kind(s: &str) -> &'static str {
    match s {
        "signed" => "signed",
        "unsigned" => "unsigned",
        "ptr" => "ptr",
        "fnptr" => "fnptr",
        "other" => "other",
        "ptr_deref" => "ptr_deref",
        _ => "unknown",
    }
}

#[derive(Debug, Clone)]
pub struct AuditFunction {
    pub name: String,
    pub file: String,
    #[allow(dead_code)]
    pub start_line: usize,
    pub body_start_line: usize,
    #[allow(dead_code)]
    pub end_line: usize,
    pub ret_type: String,
    pub params: Vec<(String, String)>,
    pub raw_body: String,
    pub stripped_body: String,
    #[allow(dead_code)]
    pub source_kind: &'static str,
}

#[derive(Debug, Default, Clone)]
pub struct VarEnv {
    pub kinds: BTreeMap<String, &'static str>,
    pub structs: BTreeMap<String, String>,
    pub array_sizes: BTreeMap<String, usize>,
    pub ptr_vars: BTreeSet<String>,
    pub signed_vars: BTreeSet<String>,
    pub unsigned_vars: BTreeSet<String>,
}

pub fn strip_c_preprocessor(stripped: &str) -> String {
    let mut out = String::with_capacity(stripped.len());
    let mut in_pp = false;
    for chunk in stripped.split_inclusive('\n') {
        let (body, nl) = if let Some(b) = chunk.strip_suffix('\n') {
            (b, "\n")
        } else {
            (chunk, "")
        };
        let is_hash = body.trim_start_matches([' ', '\t']).starts_with('#');
        if in_pp || is_hash {
            for _ in 0..body.len() {
                out.push(' ');
            }
            out.push_str(nl);
            in_pp = body.trim_end().ends_with('\\');
        } else {
            out.push_str(chunk);
        }
    }
    out
}

fn strip_brackets(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut in_b = false;
    for ch in s.chars() {
        if ch == '[' {
            in_b = true;
        } else if ch == ']' {
            in_b = false;
        } else if !in_b {
            out.push(ch);
        }
    }
    out.trim().to_string()
}

fn split_trailing_ident(s: &str) -> Option<(&str, &str)> {
    let trimmed = s.trim_end();
    let b = trimmed.as_bytes();
    if b.is_empty() {
        return None;
    }
    let mut end = b.len();
    while end > 0 && is_ident_cont(b[end - 1]) {
        end -= 1;
    }
    if end == b.len() || !is_ident_start(b[end]) {
        return None;
    }
    Some((&trimmed[..end], &trimmed[end..]))
}

fn parse_struct_body_into_ctx(struct_name: &str, body: &str, ctx: &mut TypeContext) {
    let mut cleaned = String::with_capacity(body.len());
    let b = body.as_bytes();
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'{' {
            let Some(j) = find_matching_delim(body, i, b'{', b'}') else {
                break;
            };
            parse_struct_body_into_ctx(struct_name, &body[i + 1..j], ctx);
            cleaned.push(' ');
            i = j + 1;
        } else {
            cleaned.push(b[i] as char);
            i += 1;
        }
    }

    for raw_stmt in cleaned.split(';') {
        let stmt = collapse_ws(raw_stmt);
        if stmt.is_empty() || stmt.starts_with('#') {
            continue;
        }
        if let Some(fname) = find_fnptr_decl_name(&stmt, true) {
            if !fname.is_empty() {
                ctx.struct_fields
                    .entry(struct_name.to_string())
                    .or_default()
                    .insert(fname.clone(), "fnptr".to_string());
                ctx.field_kinds
                    .entry(fname)
                    .or_default()
                    .insert("fnptr".to_string());
                continue;
            }
        }
        let parts = split_top_level_commas(&stmt);
        if parts.is_empty() {
            continue;
        }
        let first_no_bit = parts[0].split(':').next().unwrap_or("").trim();
        let first_clean = strip_brackets(first_no_bit);
        let Some((prefix, fname0)) = split_trailing_ident(&first_clean) else {
            continue;
        };
        let base_type = prefix.trim();
        if base_type.is_empty() {
            continue;
        }
        let base_no_star = base_type.trim_end_matches(['*', ' ']).trim();
        let kind0 = ctx.classify_type(base_type);
        if kind0 != "unknown" {
            ctx.struct_fields
                .entry(struct_name.to_string())
                .or_default()
                .insert(fname0.to_string(), kind0.to_string());
            ctx.field_kinds
                .entry(fname0.to_string())
                .or_default()
                .insert(kind0.to_string());
        }
        for extra in &parts[1..] {
            let ec_no_bit = extra.split(':').next().unwrap_or("").trim();
            let ec = strip_brackets(ec_no_bit);
            let stars_end = ec.bytes().take_while(|&c| c == b'*').count();
            let stars = &ec[..stars_end];
            let rest = ec[stars_end..].trim();
            if is_valid_ident(rest) {
                let ty = format!("{base_no_star} {stars}");
                let ekind = ctx.classify_type(&ty);
                if ekind != "unknown" {
                    ctx.struct_fields
                        .entry(struct_name.to_string())
                        .or_default()
                        .insert(rest.to_string(), ekind.to_string());
                    ctx.field_kinds
                        .entry(rest.to_string())
                        .or_default()
                        .insert(ekind.to_string());
                }
            }
        }
    }
}

fn parse_leading_ident_then_semicolon(tail: &str) -> Option<String> {
    let t = tail.trim_start();
    let b = t.as_bytes();
    if b.is_empty() || !is_ident_start(b[0]) {
        return None;
    }
    let mut i = 1;
    while i < b.len() && is_ident_cont(b[i]) {
        i += 1;
    }
    let name = &t[..i];
    if t[i..].trim_start().starts_with(';') {
        Some(name.to_string())
    } else {
        None
    }
}

pub fn populate_type_context<'a>(
    texts: impl IntoIterator<Item = &'a str>,
    is_lean: bool,
) -> TypeContext {
    let mut ctx = TypeContext::default();
    let mut typedef_decls: Vec<(String, String)> = Vec::new();

    for stripped in texts {
        // 1. Macros
        for line in stripped.lines() {
            let t = line.trim_start();
            if is_lean {
                for kw in ["c_stmt_macro", "c_expr_macro", "c_macro", "c_define"] {
                    if let Some(rest) = t.strip_prefix(kw) {
                        if rest.starts_with(|c: char| c.is_ascii_whitespace()) {
                            let rest = rest.trim_start();
                            if let Some((lhs, rhs)) = rest.split_once(":=") {
                                let name = lhs.split('(').next().unwrap_or("").trim();
                                if is_valid_ident(name) {
                                    ctx.macros.insert(name.to_string(), rhs.trim().to_string());
                                }
                            }
                        }
                        break;
                    }
                }
            } else if let Some(after_hash) = t.strip_prefix('#') {
                let after_hash = after_hash.trim_start();
                if let Some(rest) = after_hash.strip_prefix("define") {
                    if rest.starts_with(|c: char| c.is_ascii_whitespace()) {
                        let rest = rest.trim_start();
                        let b = rest.as_bytes();
                        let mut i = 0;
                        if i < b.len() && is_ident_start(b[i]) {
                            i += 1;
                            while i < b.len() && is_ident_cont(b[i]) {
                                i += 1;
                            }
                            let name = &rest[..i];
                            let mut j = i;
                            if j < b.len() && b[j] == b'(' {
                                if let Some(cp) = find_matching_delim(rest, j, b'(', b')') {
                                    j = cp + 1;
                                }
                            }
                            if j < b.len() && b[j].is_ascii_whitespace() {
                                let body = rest[j..].trim();
                                if !body.is_empty() {
                                    ctx.macros.insert(name.to_string(), body.to_string());
                                }
                            }
                        }
                    }
                }
            }
        }

        // 2. Struct definitions (`struct Foo { ... }` and `typedef struct ... { ... } Foo;`)
        for kw in ["c_struct", "struct"] {
            for pos in find_word_positions(stripped, kw) {
                let after = &stripped[pos + kw.len()..];
                let mut i = 0;
                let ab = after.as_bytes();
                while i < ab.len() && ab[i].is_ascii_whitespace() {
                    i += 1;
                }
                let tag_start = i;
                if i < ab.len() && is_ident_start(ab[i]) {
                    i += 1;
                    while i < ab.len() && is_ident_cont(ab[i]) {
                        i += 1;
                    }
                }
                let tag_name = &after[tag_start..i];
                while i < ab.len() && ab[i].is_ascii_whitespace() {
                    i += 1;
                }
                if i >= ab.len() || ab[i] != b'{' {
                    continue;
                }
                let open_b = pos + kw.len() + i;
                let Some(close_b) = find_matching_delim(stripped, open_b, b'{', b'}') else {
                    continue;
                };
                let tail_end = (close_b + 1 + 120).min(stripped.len());
                let alias_name =
                    parse_leading_ident_then_semicolon(&stripped[close_b + 1..tail_end])
                        .unwrap_or_default();
                let sname = if !tag_name.is_empty() {
                    tag_name.to_string()
                } else {
                    alias_name.clone()
                };
                if !sname.is_empty() {
                    parse_struct_body_into_ctx(&sname, &stripped[open_b + 1..close_b], &mut ctx);
                    if !alias_name.is_empty() {
                        ctx.typedef_to_struct
                            .insert(alias_name.clone(), sname.clone());
                        if alias_name != sname {
                            if let Some(fields) = ctx.struct_fields.get(&sname).cloned() {
                                ctx.struct_fields.insert(alias_name, fields);
                            }
                        }
                    }
                }
            }
        }

        // 2b. Enum typedefs (`typedef enum ... { ... } Foo;` -> signed integer type)
        for pos in find_word_positions(stripped, "enum") {
            // Confirm preceded by `typedef` or `c_typedef`
            let before = stripped[..pos].trim_end();
            if !(before.ends_with("typedef") || before.ends_with("c_typedef")) {
                continue;
            }
            let after = &stripped[pos + 4..];
            let ab = after.as_bytes();
            let mut i = 0;
            while i < ab.len() && ab[i].is_ascii_whitespace() {
                i += 1;
            }
            if i < ab.len() && is_ident_start(ab[i]) {
                i += 1;
                while i < ab.len() && is_ident_cont(ab[i]) {
                    i += 1;
                }
                while i < ab.len() && ab[i].is_ascii_whitespace() {
                    i += 1;
                }
            }
            if i >= ab.len() || ab[i] != b'{' {
                continue;
            }
            let open_b = pos + 4 + i;
            let Some(close_b) = find_matching_delim(stripped, open_b, b'{', b'}') else {
                continue;
            };
            let tail_end = (close_b + 1 + 120).min(stripped.len());
            if let Some(alias) =
                parse_leading_ident_then_semicolon(&stripped[close_b + 1..tail_end])
            {
                ctx.signed_typedefs.insert(alias);
            }
        }

        // 3. Single-statement typedefs (`c_typedef ...;` or `typedef ...;` without `{`)
        let td_kw = if is_lean { "c_typedef" } else { "typedef" };
        let mut line_start = 0usize;
        for chunk in stripped.split_inclusive('\n') {
            let trimmed = chunk.trim_start_matches([' ', '\t']);
            if let Some(rest_in_line) = trimmed.strip_prefix(td_kw) {
                if rest_in_line.starts_with(|c: char| c.is_ascii_whitespace()) {
                    let kw_offset = line_start + (chunk.len() - trimmed.len()) + td_kw.len();
                    let tail = &stripped[kw_offset..];
                    // Scan up to `;` or `{`
                    if let Some(end_idx) = tail.find([';', '{']) {
                        if tail.as_bytes()[end_idx] == b';' {
                            let decl = collapse_ws(&tail[..end_idx]);
                            if let Some(fn_name) = find_fnptr_decl_name(&decl, false) {
                                if !fn_name.is_empty() {
                                    ctx.fnptr_typedefs.insert(fn_name.clone());
                                    ctx.ptr_typedefs.insert(fn_name);
                                }
                            } else {
                                let clean = strip_brackets(&decl);
                                if let Some((lhs_raw, tname)) = split_trailing_ident(&clean) {
                                    let lhs = lhs_raw.trim().to_string();
                                    let tname = tname.to_string();
                                    if lhs.contains('*') {
                                        ctx.ptr_typedefs.insert(tname.clone());
                                        let lhs_idents = extract_idents(&lhs);
                                        if let Some(w) =
                                            lhs_idents.windows(2).find(|w| w[0] == "struct")
                                        {
                                            ctx.typedef_to_struct
                                                .insert(tname.clone(), w[1].to_string());
                                        } else {
                                            let filtered: Vec<&str> = lhs_idents
                                                .into_iter()
                                                .filter(|t| {
                                                    !matches!(*t, "const" | "volatile" | "restrict")
                                                })
                                                .collect();
                                            if let Some(&last) = filtered.last() {
                                                ctx.typedef_to_struct
                                                    .insert(tname.clone(), last.to_string());
                                            }
                                        }
                                    }
                                    typedef_decls.push((tname, lhs));
                                }
                            }
                        }
                    }
                }
            }
            line_start += chunk.len();
        }
    }

    // Transitive closure for pointer, signed, and unsigned typedefs
    let mut changed = true;
    while changed {
        changed = false;
        for (tname, lhs) in &typedef_decls {
            let toks: BTreeSet<&str> = extract_idents(lhs).into_iter().collect();
            if !ctx.ptr_typedefs.contains(tname)
                && (lhs.contains('*') || toks.iter().any(|t| ctx.ptr_typedefs.contains(*t)))
            {
                ctx.ptr_typedefs.insert(tname.clone());
                changed = true;
            }
            if !ctx.ptr_typedefs.contains(tname) {
                if !ctx.unsigned_typedefs.contains(tname)
                    && (toks.contains("unsigned")
                        || toks.iter().any(|t| ctx.unsigned_typedefs.contains(*t)))
                {
                    ctx.unsigned_typedefs.insert(tname.clone());
                    changed = true;
                } else if !ctx.signed_typedefs.contains(tname)
                    && !ctx.unsigned_typedefs.contains(tname)
                    && toks.iter().any(|t| ctx.signed_typedefs.contains(*t))
                {
                    ctx.signed_typedefs.insert(tname.clone());
                    changed = true;
                }
            }
            if !ctx.typedef_to_struct.contains_key(tname) {
                for tok in &toks {
                    if let Some(target) = ctx.typedef_to_struct.get(*tok).cloned() {
                        ctx.typedef_to_struct.insert(tname.clone(), target);
                        changed = true;
                        break;
                    }
                    if ctx.struct_fields.contains_key(*tok) {
                        ctx.typedef_to_struct
                            .insert(tname.clone(), (*tok).to_string());
                        changed = true;
                        break;
                    }
                }
            }
        }
    }

    ctx
}

pub fn count_newlines(s: &str) -> usize {
    s.bytes().filter(|&b| b == b'\n').count()
}

/// Map byte offsets in the original file to one-based source lines.
fn source_line_lookup(source: &str) -> impl Fn(usize) -> usize {
    let line_breaks: Vec<_> = source.match_indices('\n').map(|(offset, _)| offset).collect();
    move |offset| 1 + line_breaks.partition_point(|&line_break| line_break < offset)
}

pub fn parse_params_simple(params_raw: &str) -> Vec<(String, String)> {
    let trimmed = params_raw.trim();
    if trimmed.is_empty() || trimmed == "void" {
        return Vec::new();
    }
    let mut res = Vec::new();
    for raw_p in split_top_level_commas(trimmed) {
        let s = collapse_ws(&raw_p);
        if s.is_empty() || s == "void" || s == "..." {
            continue;
        }
        if let Some(fn_name) = find_fnptr_decl_name(&s, true) {
            res.push((s, fn_name));
            continue;
        }
        if s.ends_with(']') {
            if let Some(lb) = s.rfind('[') {
                let before = s[..lb].trim_end();
                if let Some((ty_part, name)) = split_trailing_ident(before) {
                    res.push((format!("{} *", ty_part.trim()), name.to_string()));
                    continue;
                }
            }
        }
        if let Some((ty_part, name)) = split_trailing_ident(&s) {
            let ty = ty_part.trim();
            if !ty.is_empty() {
                res.push((ty.to_string(), name.to_string()));
            }
        }
    }
    res
}

fn rel_display(file_path: &Path, root: Option<&Path>) -> String {
    if let Some(r) = root {
        if let Ok(rel) = file_path.strip_prefix(r) {
            return rel.to_string_lossy().into_owned();
        }
    }
    file_path.to_string_lossy().into_owned()
}

pub fn parse_c_lean_functions(
    file_path: &Path,
    raw: &str,
    stripped: &str,
    root: Option<&Path>,
) -> Vec<AuditFunction> {
    let rel = rel_display(file_path, root);
    let source_line = source_line_lookup(raw);
    let mut out = Vec::new();
    let mut line_start = 0usize;

    for chunk in stripped.split_inclusive('\n') {
        let trimmed = chunk.trim_start_matches([' ', '\t']);
        if let Some(after_kw) = trimmed.strip_prefix("c_fn") {
            let boundary_ok = after_kw
                .as_bytes()
                .first()
                .map(|&b| !is_ident_cont(b))
                .unwrap_or(true);
            if boundary_ok {
                let kw_start = line_start + (chunk.len() - trimmed.len());
                let start_pos = kw_start + 4;
                let start_line = source_line(kw_start);
                if let Some(rel_open_p) = stripped[start_pos..].find('(') {
                    let open_paren = start_pos + rel_open_p;
                    if let Some(close_paren) = find_matching_delim(stripped, open_paren, b'(', b')')
                    {
                        let header = collapse_ws(&stripped[start_pos..open_paren]);
                        if let Some((ret_part, fn_name)) = split_trailing_ident(&header) {
                            let ret_type = ret_part.trim().to_string();
                            if let Some(rel_open_b) = stripped[close_paren + 1..].find('{') {
                                let open_brace = close_paren + 1 + rel_open_b;
                                if let Some(close_brace) =
                                    find_matching_delim(stripped, open_brace, b'{', b'}')
                                {
                                    let body_start_line = source_line(open_brace);
                                    let end_line = source_line(close_brace);
                                    let params =
                                        parse_params_simple(&stripped[open_paren + 1..close_paren]);
                                    out.push(AuditFunction {
                                        name: fn_name.to_string(),
                                        file: rel.clone(),
                                        start_line,
                                        body_start_line,
                                        end_line,
                                        ret_type,
                                        params,
                                        raw_body: raw[open_brace + 1..close_brace].to_string(),
                                        stripped_body: stripped[open_brace + 1..close_brace]
                                            .to_string(),
                                        source_kind: "c.lean",
                                    });
                                }
                            }
                        }
                    }
                }
            }
        }
        line_start += chunk.len();
    }

    out
}

/// Neutralize `extern "C" { ... }` linkage wrappers while preserving offsets and line numbers.
pub fn strip_extern_c_wrappers(code: &str, raw: &str) -> String {
    if !code.contains("extern") {
        return code.to_string();
    }
    let mut bytes = code.as_bytes().to_vec();
    let mut changed = false;

    for pos in find_word_positions(code, "extern") {
        let mut j = pos + 6;
        let cb = code.as_bytes();
        while j < cb.len() && matches!(cb[j], b' ' | b'\t' | b'\r' | b'\n') {
            j += 1;
        }
        if j >= cb.len() || cb[j] != b'{' {
            continue;
        }
        // Confirm linkage string literal in `raw[pos..=j]`
        let raw_span = &raw[pos..=j];
        if !is_extern_string_brace(raw_span) {
            continue;
        }
        let open_b = j;
        let close_b = find_matching_delim(code, open_b, b'{', b'}');
        for byte in &mut bytes[pos..open_b] {
            if *byte != b'\n' {
                *byte = b' ';
            }
        }
        bytes[open_b] = b';';
        if let Some(cb_idx) = close_b {
            bytes[cb_idx] = b';';
        }
        changed = true;
    }

    if changed {
        String::from_utf8(bytes).expect("extern C neutralization preserves UTF-8")
    } else {
        code.to_string()
    }
}

fn is_extern_string_brace(raw_span: &str) -> bool {
    let Some(rest) = raw_span.strip_prefix("extern") else {
        return false;
    };
    let b = rest.as_bytes();
    let n = b.len();
    let mut i = 0;
    let skip_ws_comments = |mut k: usize| -> usize {
        while k < n {
            if b[k].is_ascii_whitespace() {
                k += 1;
            } else if b[k] == b'/' && k + 1 < n && b[k + 1] == b'*' {
                k += 2;
                while k + 1 < n && !(b[k] == b'*' && b[k + 1] == b'/') {
                    k += 1;
                }
                k = (k + 2).min(n);
            } else if b[k] == b'/' && k + 1 < n && b[k + 1] == b'/' {
                k += 2;
                while k < n && b[k] != b'\n' {
                    k += 1;
                }
            } else {
                break;
            }
        }
        k
    };
    i = skip_ws_comments(i);
    if i >= n || b[i] != b'"' {
        return false;
    }
    i += 1;
    while i < n && b[i] != b'"' {
        i += 1;
    }
    if i >= n || b[i] != b'"' {
        return false;
    }
    i += 1;
    i = skip_ws_comments(i);
    i + 1 == n && b[i] == b'{'
}

pub fn parse_raw_c_functions(
    file_path: &Path,
    raw: &str,
    stripped: &str,
    root: Option<&Path>,
) -> Vec<AuditFunction> {
    let rel = rel_display(file_path, root);
    let source_line = source_line_lookup(raw);
    let code = strip_extern_c_wrappers(&strip_c_preprocessor(stripped), raw);
    let b = code.as_bytes();
    let n = b.len();
    let mut out = Vec::new();
    let mut i = 0usize;
    let mut brace_depth = 0usize;

    while i < n {
        match b[i] {
            b'{' => {
                brace_depth += 1;
                i += 1;
            }
            b'}' => {
                brace_depth = brace_depth.saturating_sub(1);
                i += 1;
            }
            b'(' if brace_depth == 0 => {
                let Some(close_p) = find_matching_delim(&code, i, b'(', b')') else {
                    break;
                };
                let mut j = close_p + 1;
                while j < n && matches!(b[j], b' ' | b'\t' | b'\r' | b'\n') {
                    j += 1;
                }
                while j + 13 <= n && &code[j..j + 13] == "__attribute__" {
                    let Some(rel_ap) = code[j..].find('(') else {
                        break;
                    };
                    let ap = j + rel_ap;
                    let Some(ac) = find_matching_delim(&code, ap, b'(', b')') else {
                        break;
                    };
                    j = ac + 1;
                    while j < n && matches!(b[j], b' ' | b'\t' | b'\r' | b'\n') {
                        j += 1;
                    }
                }
                if j < n && b[j] == b'{' {
                    let Some(close_b) = find_matching_delim(&code, j, b'{', b'}') else {
                        break;
                    };
                    let semi = code[..i].rfind(';').map(|x| x + 1).unwrap_or(0);
                    let rbr = code[..i].rfind('}').map(|x| x + 1).unwrap_or(0);
                    let h_start = semi.max(rbr);
                    let header_raw = &code[h_start..i];
                    let header = collapse_ws(header_raw);
                    if !header.contains('=') && !header.is_empty() {
                        if let Some((ret_part, fn_name)) = split_trailing_ident(&header) {
                            let ret_type = ret_part.trim();
                            if !is_control_keyword(fn_name)
                                && !ret_type.is_empty()
                                && !ret_type.ends_with("typedef")
                            {
                                let leading_ws = header_raw.len() - header_raw.trim_start().len();
                                let start_line = source_line(h_start + leading_ws);
                                let body_start_line = source_line(j);
                                let end_line = source_line(close_b);
                                let params = parse_params_simple(&code[i + 1..close_p]);
                                out.push(AuditFunction {
                                    name: fn_name.to_string(),
                                    file: rel.clone(),
                                    start_line,
                                    body_start_line,
                                    end_line,
                                    ret_type: ret_type.to_string(),
                                    params,
                                    raw_body: raw[j + 1..close_b].to_string(),
                                    stripped_body: stripped[j + 1..close_b].to_string(),
                                    source_kind: "c",
                                });
                            }
                        }
                    }
                    i = close_b + 1;
                } else {
                    i = close_p + 1;
                }
            }
            _ => i += 1,
        }
    }

    out
}

const PREFIX_QUALS: &[&str] = &[
    "static", "const", "volatile", "register", "restrict", "signed", "unsigned", "short", "long",
    "struct", "union", "enum",
];

const POSTFIX_QUALS: &[&str] = &[
    "signed", "unsigned", "short", "long", "int", "char", "const", "volatile", "restrict",
];

fn looks_like_type_word(first_word: &str, ctx: &TypeContext) -> bool {
    is_c_type_word(first_word)
        || ctx.signed_typedefs.contains(first_word)
        || ctx.unsigned_typedefs.contains(first_word)
        || ctx.ptr_typedefs.contains(first_word)
        || ctx.struct_fields.contains_key(first_word)
        || ctx.typedef_to_struct.contains_key(first_word)
        || first_word.ends_with("_t")
}

pub fn build_var_env(fn_item: &AuditFunction, ctx: &TypeContext) -> VarEnv {
    let mut env = VarEnv::default();

    let register = |env: &mut VarEnv, type_str: &str, name: &str, array_len: Option<usize>| {
        if name.is_empty() || is_control_keyword(name) || is_c_keyword(name) {
            return;
        }
        if let Some(len) = array_len {
            env.kinds.insert(name.to_string(), "ptr");
            env.ptr_vars.insert(name.to_string());
            env.array_sizes.insert(name.to_string(), len);
            return;
        }
        let kind = ctx.classify_type(type_str);
        env.kinds.insert(name.to_string(), kind);
        match kind {
            "ptr" | "fnptr" => {
                env.ptr_vars.insert(name.to_string());
            }
            "signed" => {
                env.signed_vars.insert(name.to_string());
            }
            "unsigned" => {
                env.unsigned_vars.insert(name.to_string());
            }
            _ => {}
        }
        if let Some(sname) = ctx.struct_of_type(type_str) {
            env.structs.insert(name.to_string(), sname);
        }
    };

    for (pty, pname) in &fn_item.params {
        register(&mut env, pty, pname, None);
    }

    // Scan each line of the function body for local declarations:
    // 1. Uninitialized / multi-declarator statements: `<type> a, *b, c[32];`
    // 2. Initialized declarations: `<type> [*]name = ...`
    for line in fn_item.stripped_body.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        // Check initialized declaration `<type_prefix> <var> = ...` (only before `;` or end of line)
        parse_line_decl(trimmed, ctx, &mut env, &register);
    }

    env
}

fn parse_line_decl<F>(line: &str, ctx: &TypeContext, env: &mut VarEnv, register: &F)
where
    F: Fn(&mut VarEnv, &str, &str, Option<usize>),
{
    // Parse leading type tokens: optional prefix qualifiers + base ident + optional postfix quals/stars
    let b = line.as_bytes();
    let n = b.len();
    let mut i = 0;

    // Collect whitespace-separated words and `*` tokens at start of line
    let mut words: Vec<(&str, usize, usize)> = Vec::new();
    while i < n {
        while i < n && matches!(b[i], b' ' | b'\t') {
            i += 1;
        }
        if i >= n {
            break;
        }
        if b[i] == b'*' {
            let s = i;
            while i < n && b[i] == b'*' {
                i += 1;
            }
            words.push((&line[s..i], s, i));
        } else if is_ident_start(b[i]) {
            let s = i;
            i += 1;
            while i < n && is_ident_cont(b[i]) {
                i += 1;
            }
            words.push((&line[s..i], s, i));
        } else {
            break;
        }
    }

    if words.len() < 2 {
        return;
    }

    let first_word = words[0].0;
    if (is_control_keyword(first_word) && !matches!(first_word, "struct" | "union" | "enum"))
        || matches!(first_word, "return" | "goto" | "case")
    {
        return;
    }

    // Case A: Initialized declaration `<type_prefix> <vname> = ...` (only when single `=` follows)
    let last_w = words[words.len() - 1];
    if is_valid_ident(last_w.0) {
        let rest_after_v = line[last_w.2..].trim_start();
        if rest_after_v.starts_with('=') && !rest_after_v.starts_with("==") {
            let prefix_words = &words[..words.len() - 1];
            let valid_type_shape = prefix_words.iter().all(|(tok, _, _)| {
                tok.starts_with('*') || is_valid_ident(tok)
            });
            if valid_type_shape {
                let ty_end = prefix_words[prefix_words.len() - 1].2;
                let ty = collapse_ws(&line[..ty_end]);
                let fw = ty.split_whitespace().next().unwrap_or("");
                if !(is_control_keyword(fw) && !matches!(fw, "struct" | "union" | "enum"))
                    && (ty.contains('*') || looks_like_type_word(fw, ctx))
                {
                    register(env, &ty, last_w.0, None);
                }
            }
        }
    }

    // Case B: Statement ending in `;` without `{`, `}`, `(` or `)` before `;`
    // (matches `int i, j, brk = -1;` or `char dst[32];` or `const unsigned char *end, *p;`)
    if let Some(semi) = line.find(';') {
        let stmt = &line[..semi];
        // Consume prefix quals, base type ident, and postfix quals, always leaving at least the
        // first declarator identifier (and any `*` belonging to it).
        let mut type_end_idx = 0usize;
        while type_end_idx + 1 < words.len() && PREFIX_QUALS.contains(&words[type_end_idx].0) {
            type_end_idx += 1;
        }
        // Only consume an additional base ident if `type_end_idx == 0` OR previous was a non-type
        // qualifier (`static`, `const`, `volatile`, `register`, `restrict`, `struct`, `union`,
        // `enum`, `signed`, `unsigned`, `short`, `long`) AND there is still another word left
        // after it.
        if type_end_idx + 1 < words.len() && is_valid_ident(words[type_end_idx].0) {
            let prev_is_standalone_type = type_end_idx > 0
                && matches!(
                    words[type_end_idx - 1].0,
                    "signed" | "unsigned" | "short" | "long"
                );
            let cur = words[type_end_idx].0;
            if !prev_is_standalone_type || POSTFIX_QUALS.contains(&cur) || is_c_type_word(cur) {
                type_end_idx += 1;
            }
        }
        while type_end_idx + 1 < words.len() && POSTFIX_QUALS.contains(&words[type_end_idx].0) {
            type_end_idx += 1;
        }
        if type_end_idx == 0 {
            return;
        }
        let prefix_end = words[type_end_idx - 1].2;
        if prefix_end >= stmt.len() {
            return;
        }
        let full_prefix = stmt[..prefix_end].trim();
        let decl_tail = &stmt[prefix_end..];
        if decl_tail.contains('{') || decl_tail.contains('}') || decl_tail.contains('(') || decl_tail.contains(')') {
            return;
        }
        let decl_lstrip = decl_tail.trim_start();
        let starts_ptr_decl = decl_lstrip.starts_with('*')
            && decl_lstrip
                .trim_start_matches('*')
                .trim_start()
                .as_bytes()
                .first()
                .map(|&c| is_ident_start(c))
                .unwrap_or(false);
        let fw = full_prefix.split_whitespace().next().unwrap_or("");
        if !full_prefix.contains('*') && !starts_ptr_decl && !looks_like_type_word(fw, ctx) {
            return;
        }
        let base_no_star = full_prefix.trim_end_matches(['*', ' ']).trim();
        for (d_idx, raw_d) in split_top_level_commas(decl_tail).into_iter().enumerate() {
            let d = raw_d.split('=').next().unwrap_or("").trim();
            if d.is_empty() {
                continue;
            }
            let stars_end = d.bytes().take_while(|&c| c == b'*').count();
            let stars = &d[..stars_end];
            let after_stars = d[stars_end..].trim();
            // Fixed-size array declarator: `dst[32]` or `buf[0100]`
            if let Some(lb) = after_stars.find('[') {
                if let Some(rb) = after_stars.rfind(']') {
                    if rb + 1 == after_stars.len() {
                        let vname = after_stars[..lb].trim();
                        let size_tok = after_stars[lb + 1..rb].trim();
                        if is_valid_ident(vname) {
                            if let Some(arr_len) = parse_c_int_literal(size_tok) {
                                if arr_len >= 0 {
                                    let ty = format!("{base_no_star} {stars}");
                                    register(env, &ty, vname, Some(arr_len as usize));
                                    continue;
                                }
                            }
                        }
                    }
                }
            }
            if is_valid_ident(after_stars) {
                let ty = if d_idx == 0 {
                    format!("{full_prefix} {stars}")
                } else {
                    format!("{base_no_star} {stars}")
                };
                register(env, &ty, after_stars, None);
            }
        }
    }
}

pub fn classify_lvalue(lval: &str, env: &VarEnv, ctx: &TypeContext) -> &'static str {
    let s = collapse_ws(lval);
    let s = s.trim_matches(['(', ')']);
    if s.is_empty() {
        return "unknown";
    }
    if let Some(inner_raw) = s.strip_prefix('*') {
        let inner = inner_raw.trim_matches(['(', ')', ' ']);
        if env.ptr_vars.contains(inner) {
            return "ptr_deref";
        }
        return "unknown";
    }
    if s.contains("->") || s.contains('.') {
        let parts: Vec<&str> = s
            .split("->")
            .flat_map(|p| p.split('.'))
            .collect();
        if parts.is_empty() {
            return "unknown";
        }
        let base = parts[0].trim_matches(['*', '(', ')', ' ']);
        let last = parts[parts.len() - 1].trim();
        let field_name = last.split('[').next().unwrap_or(last).trim();
        let base_struct = env.structs.get(base).map(String::as_str);
        let k = ctx.field_kind(base_struct, field_name);
        if k != "unknown" {
            return k;
        }
        if parts.len() >= 3 {
            let k2 = ctx.field_kind(None, field_name);
            if k2 != "unknown" {
                return k2;
            }
        }
        return "unknown";
    }
    if is_valid_ident(s) {
        return env.kinds.get(s).copied().unwrap_or("unknown");
    }
    "unknown"
}

pub fn is_double_ptr_param(name: &str, fn_item: &AuditFunction) -> bool {
    fn_item
        .params
        .iter()
        .any(|(pty, pname)| pname == name && pty.bytes().filter(|&b| b == b'*').count() >= 2)
}

pub fn line_of_offset(fn_item: &AuditFunction, offset: usize) -> usize {
    fn_item.body_start_line + count_newlines(&fn_item.stripped_body[..offset])
}

pub fn snippet_at(fn_item: &AuditFunction, offset: usize) -> String {
    let idx = count_newlines(&fn_item.stripped_body[..offset]);
    fn_item
        .raw_body
        .lines()
        .nth(idx)
        .map(|l| l.trim().chars().take(140).collect())
        .unwrap_or_default()
}

pub fn preceding_window(body: &str, pos: usize, max_lines: usize) -> &str {
    let b = body.as_bytes();
    let mut start = pos;
    let mut nl_count = 0usize;
    while start > 0 && nl_count < max_lines {
        start -= 1;
        if b[start] == b'\n' {
            nl_count += 1;
        }
    }
    &body[start..pos]
}

pub fn inside_loop(body: &str, pos: usize) -> (bool, String) {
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
        let win_start = open_b.saturating_sub(220);
        // Align win_start to a UTF-8 char boundary
        let mut s_idx = win_start;
        while s_idx < open_b && !body.is_char_boundary(s_idx) {
            s_idx += 1;
        }
        let prefix = &body[s_idx..open_b];
        let pr = prefix.trim_end();
        if pr.ends_with("do")
            && (pr.len() == 2 || !is_ident_cont(pr.as_bytes()[pr.len() - 3]))
        {
            return (true, "do".to_string());
        }
        if pr.ends_with(')') {
            let close_p = pr.len() - 1;
            let pb = pr.as_bytes();
            let mut depth = 0usize;
            let mut open_p: Option<usize> = None;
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
                let before_p = pr[..op].trim_end();
                for kw in ["for", "while"] {
                    if before_p.ends_with(kw)
                        && (before_p.len() == kw.len()
                            || !is_ident_cont(before_p.as_bytes()[before_p.len() - kw.len() - 1]))
                    {
                        let kw_start = before_p.len() - kw.len();
                        return (true, pr[kw_start..=close_p].to_string());
                    }
                }
            }
        }
    }
    (false, String::new())
}
