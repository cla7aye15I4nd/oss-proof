//! C type string cleaning, splitting, declarator formatting, and generated typedef tracking.
//!
//! Pure `std` Rust equivalent of the type/declarator machinery in `c2lean.py`.

use std::collections::{HashMap, HashSet};

#[inline]
pub fn is_word_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

#[inline]
pub fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

pub fn collapse_ws(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut first = true;
    for part in s.split_whitespace() {
        if !first {
            out.push(' ');
        }
        first = false;
        out.push_str(part);
    }
    out
}

pub fn has_word(s: &str, word: &str) -> bool {
    let bytes = s.as_bytes();
    let wb = word.as_bytes();
    if wb.is_empty() || bytes.len() < wb.len() {
        return false;
    }
    let mut i = 0;
    while i + wb.len() <= bytes.len() {
        if &bytes[i..i + wb.len()] == wb {
            let left_ok = i == 0 || !is_word_byte(bytes[i - 1]);
            let right_ok = i + wb.len() == bytes.len() || !is_word_byte(bytes[i + wb.len()]);
            if left_ok && right_ok {
                return true;
            }
        }
        i += 1;
    }
    false
}

/// Replace any occurrence of whole words in `words` with `replacement`.
pub fn replace_words(s: &str, words: &[&str], replacement: &str) -> String {
    let bytes = s.as_bytes();
    let mut out = String::with_capacity(s.len());
    let mut i = 0;
    while i < bytes.len() {
        if is_word_byte(bytes[i]) {
            let start = i;
            while i < bytes.len() && is_word_byte(bytes[i]) {
                i += 1;
            }
            let tok = &s[start..i];
            if words.contains(&tok) {
                out.push_str(replacement);
            } else {
                out.push_str(tok);
            }
        } else {
            let ch = s[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

/// Replace `\bstruct __va_list_tag \*` with `replacement`.
pub fn replace_va_list_tag_ptr(s: &str, replacement: &str) -> String {
    let needle = "struct __va_list_tag *";
    let bytes = s.as_bytes();
    let mut out = String::with_capacity(s.len());
    let mut i = 0;
    while i < bytes.len() {
        if s[i..].starts_with(needle) && (i == 0 || !is_word_byte(bytes[i - 1])) {
            out.push_str(replacement);
            i += needle.len();
        } else {
            let ch = s[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

/// Replace `\b(?:struct|union)\s+(\w+)` with `\1` when `\1` is in `names`.
pub fn replace_anon_typedef_tags(s: &str, names: &HashSet<String>) -> String {
    if names.is_empty() {
        return s.to_string();
    }
    let bytes = s.as_bytes();
    let mut out = String::with_capacity(s.len());
    let mut i = 0;
    while i < bytes.len() {
        let tag_len = if s[i..].starts_with("struct")
            && (i == 0 || !is_word_byte(bytes[i - 1]))
            && i + 6 < bytes.len()
            && bytes[i + 6].is_ascii_whitespace()
        {
            Some(6)
        } else if s[i..].starts_with("union")
            && (i == 0 || !is_word_byte(bytes[i - 1]))
            && i + 5 < bytes.len()
            && bytes[i + 5].is_ascii_whitespace()
        {
            Some(5)
        } else {
            None
        };
        if let Some(tlen) = tag_len {
            let mut j = i + tlen;
            while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            let name_start = j;
            while j < bytes.len() && is_word_byte(bytes[j]) {
                j += 1;
            }
            if j > name_start {
                let name = &s[name_start..j];
                if names.contains(name) {
                    out.push_str(name);
                    i = j;
                    continue;
                }
            }
        }
        let ch = s[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

/// Replace `\benum \((?:unnamed|anonymous) enum at [^)]*\)` with `unsigned int`.
pub fn replace_anon_enum_types(s: &str) -> String {
    if !s.contains("enum at ") {
        return s.to_string();
    }
    let bytes = s.as_bytes();
    let mut out = String::with_capacity(s.len());
    let mut i = 0;
    while i < bytes.len() {
        if s[i..].starts_with("enum (") && (i == 0 || !is_word_byte(bytes[i - 1])) {
            let rest = &s[i + 6..];
            if rest.starts_with("unnamed enum at ") || rest.starts_with("anonymous enum at ") {
                if let Some(close) = rest.find(')') {
                    out.push_str("unsigned int");
                    i += 6 + close + 1;
                    continue;
                }
            }
        }
        let ch = s[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

/// Strip `\s*__attribute__\(\(.*?\)\)` occurrences.
pub fn strip_attribute_parens(s: &str) -> String {
    if !s.contains("__attribute__((") {
        return s.to_string();
    }
    let bytes = s.as_bytes();
    let mut out = String::with_capacity(s.len());
    let mut i = 0;
    while i < bytes.len() {
        let mut j = i;
        while j < bytes.len() && bytes[j].is_ascii_whitespace() {
            j += 1;
        }
        if s[j..].starts_with("__attribute__((") {
            if let Some(end_rel) = s[j + 15..].find("))") {
                i = j + 15 + end_rel + 2;
                continue;
            }
        }
        let ch = s[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

/// Match `_ANON_RECORD_TYPE`:
/// `\b(struct|union) \((?:unnamed|anonymous)(?: (?:struct|union))? at ([^()]+:\d+:\d+)\)`
/// Returns `(start, end, tag, loc)` for every non-overlapping match.
pub fn find_anon_record_types(s: &str) -> Vec<(usize, usize, &str, &str)> {
    let mut out = Vec::new();
    if !s.contains(" at ") {
        return out;
    }
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let tag_info = if s[i..].starts_with("struct (") && (i == 0 || !is_word_byte(bytes[i - 1]))
        {
            Some(("struct", 8usize))
        } else if s[i..].starts_with("union (") && (i == 0 || !is_word_byte(bytes[i - 1])) {
            Some(("union", 7usize))
        } else {
            None
        };
        if let Some((tag, prefix_len)) = tag_info {
            let mut p = i + prefix_len;
            let matched_kind = if s[p..].starts_with("unnamed") {
                p += 7;
                true
            } else if s[p..].starts_with("anonymous") {
                p += 9;
                true
            } else {
                false
            };
            if matched_kind {
                if s[p..].starts_with(" struct") {
                    p += 7;
                } else if s[p..].starts_with(" union") {
                    p += 6;
                }
                if s[p..].starts_with(" at ") {
                    p += 4;
                    let loc_start = p;
                    while p < bytes.len() && bytes[p] != b'(' && bytes[p] != b')' {
                        p += 1;
                    }
                    if p < bytes.len() && bytes[p] == b')' {
                        let loc = &s[loc_start..p];
                        if ends_with_line_col(loc) {
                            out.push((i, p + 1, tag, loc));
                            i = p + 1;
                            continue;
                        }
                    }
                }
            }
        }
        i += 1;
    }
    out
}

fn ends_with_line_col(loc: &str) -> bool {
    let mut parts = loc.rsplitn(3, ':');
    let col = match parts.next() {
        Some(c) if !c.is_empty() && c.bytes().all(|b| b.is_ascii_digit()) => c,
        _ => return false,
    };
    let line = match parts.next() {
        Some(l) if !l.is_empty() && l.bytes().all(|b| b.is_ascii_digit()) => l,
        _ => return false,
    };
    let path = match parts.next() {
        Some(p) if !p.is_empty() => p,
        _ => return false,
    };
    let _ = (col, line, path);
    true
}

/// Matches `re.sub(r"(struct|union) \(unnamed (?:struct|union) at ([^)]*)\)", f, q)`.
pub fn replace_unnamed_record_in_cast<F>(q: &str, mut f: F) -> Result<String, String>
where
    F: FnMut(&str, &str) -> Result<String, String>,
{
    let mut out = String::with_capacity(q.len());
    let mut i = 0;
    while i < q.len() {
        let tag_info = if q[i..].starts_with("struct (unnamed ") {
            Some(("struct", "struct (unnamed ".len()))
        } else if q[i..].starts_with("union (unnamed ") {
            Some(("union", "union (unnamed ".len()))
        } else {
            None
        };
        if let Some((tag, pfx)) = tag_info {
            let mut p = i + pfx;
            let matched = if q[p..].starts_with("struct at ") {
                p += "struct at ".len();
                true
            } else if q[p..].starts_with("union at ") {
                p += "union at ".len();
                true
            } else {
                false
            };
            if matched {
                if let Some(close) = q[p..].find(')') {
                    let key = &q[p..p + close];
                    let rep = f(tag, key)?;
                    out.push_str(&rep);
                    i = p + close + 1;
                    continue;
                }
            }
        }
        let ch = q[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    Ok(out)
}

/// `RET (PARAMS)` — a function type (not a pointer to one) as `(ret, params)`, else `None`.
pub fn fn_type_parts(qtype: &str) -> Option<(&str, &str)> {
    let q = qtype.trim();
    if !q.ends_with(')') || q.starts_with("_Atomic(") {
        return None;
    }
    let bytes = q.as_bytes();
    let mut depth: i32 = 0;
    for i in (0..bytes.len()).rev() {
        match bytes[i] {
            b')' => depth += 1,
            b'(' => {
                depth -= 1;
                if depth == 0 {
                    let head = q[..i].trim();
                    if !head.is_empty() && !head.contains('(') && !head.contains(')') {
                        return Some((head, &q[i + 1..bytes.len() - 1]));
                    }
                    return None;
                }
            }
            _ => {}
        }
    }
    None
}

/// Split `s` at top-level commas outside parentheses.
pub fn split_top_commas(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut depth: i32 = 0;
    let mut cur = String::new();
    for ch in s.chars() {
        if ch == '(' {
            depth += 1;
        } else if ch == ')' {
            depth -= 1;
        }
        if ch == ',' && depth == 0 {
            out.push(cur.trim().to_string());
            cur.clear();
        } else {
            cur.push(ch);
        }
    }
    if !cur.trim().is_empty() {
        out.push(cur.trim().to_string());
    }
    out
}

/// Strip trailing `(\*+)` -> `\1` (e.g. `T (*)` -> `T *`).
pub fn strip_trailing_paren_stars(q: &str) -> String {
    let q = q.trim();
    if !q.ends_with(')') {
        return q.to_string();
    }
    let bytes = q.as_bytes();
    let mut i = bytes.len() - 1;
    let mut stars = 0usize;
    while i > 0 && bytes[i - 1] == b'*' {
        i -= 1;
        stars += 1;
    }
    if stars > 0 && i > 0 && bytes[i - 1] == b'(' {
        let mut out = String::with_capacity(q.len());
        out.push_str(&q[..i - 1]);
        out.push_str(&q[i..bytes.len() - 1]);
        return out;
    }
    q.to_string()
}

/// Match `(?:\[\d*\])*` starting at `bytes[p..]`, returning new index.
fn consume_opt_array_brackets(bytes: &[u8], mut p: usize) -> usize {
    while p < bytes.len() && bytes[p] == b'[' {
        let mut j = p + 1;
        while j < bytes.len() && bytes[j].is_ascii_digit() {
            j += 1;
        }
        if j < bytes.len() && bytes[j] == b']' {
            p = j + 1;
        } else {
            break;
        }
    }
    p
}

/// Match `(?:\[\d+\])+` covering the exact slice `bytes[p..]`.
fn is_sized_array_brackets(bytes: &[u8], mut p: usize) -> bool {
    let mut count = 0usize;
    while p < bytes.len() && bytes[p] == b'[' {
        let d_start = p + 1;
        let mut j = d_start;
        while j < bytes.len() && bytes[j].is_ascii_digit() {
            j += 1;
        }
        if j > d_start && j < bytes.len() && bytes[j] == b']' {
            p = j + 1;
            count += 1;
        } else {
            return false;
        }
    }
    count > 0 && p == bytes.len()
}

/// Match `\s*const` optionally at `bytes[p..]`.
fn consume_opt_const(bytes: &[u8], p: usize) -> usize {
    let mut j = p;
    while j < bytes.len() && bytes[j].is_ascii_whitespace() {
        j += 1;
    }
    if bytes[j..].starts_with(b"const") {
        let after = j + 5;
        if after == bytes.len() || !is_word_byte(bytes[after]) {
            return after;
        }
    }
    p
}

/// Strip redundant declarator parens: `void (*(*)(int))` -> `void *(*)(int)`.
/// Matches `^(.*?)\(\s*(\**)\s*(\(\*+(?:\s*const)?\)(?:\[\d*\])*\(.*\))\)$`.
pub fn strip_redundant_fn_ptr_parens(mut q: String) -> String {
    loop {
        if !q.ends_with(')') {
            break;
        }
        let bytes = q.as_bytes();
        let inner_end = bytes.len() - 1;
        let mut matched: Option<String> = None;
        for i in 0..inner_end {
            if bytes[i] != b'(' {
                continue;
            }
            let mut p = i + 1;
            while p < inner_end && bytes[p].is_ascii_whitespace() {
                p += 1;
            }
            let star_start = p;
            while p < inner_end && bytes[p] == b'*' {
                p += 1;
            }
            let star_end = p;
            while p < inner_end && bytes[p].is_ascii_whitespace() {
                p += 1;
            }
            let inner_start = p;
            if inner_start >= inner_end || bytes[inner_start] != b'(' {
                continue;
            }
            let mut k = inner_start + 1;
            let k_star = k;
            while k < inner_end && bytes[k] == b'*' {
                k += 1;
            }
            if k == k_star {
                continue;
            }
            k = consume_opt_const(&bytes[..inner_end], k);
            if k >= inner_end || bytes[k] != b')' {
                continue;
            }
            k += 1;
            k = consume_opt_array_brackets(&bytes[..inner_end], k);
            if k < inner_end && bytes[k] == b'(' && bytes[inner_end - 1] == b')' {
                let prefix = q[..i].trim_end();
                let stars = &q[star_start..star_end];
                let rest = &q[inner_start..inner_end];
                matched = Some(format!("{prefix} {stars}{rest}"));
                break;
            }
        }
        if let Some(next) = matched {
            q = next;
        } else {
            break;
        }
    }
    q
}

/// Return `(base_spec, ptr_stars, arr_suffix)` from a Clang qualType like `'const unsigned char **'`.
pub fn split_ptr_type(qtype: &str) -> (String, String, String) {
    let mut q = collapse_ws(qtype);
    let mut arr = String::new();
    while q.ends_with(']') {
        let Some(idx) = q.rfind('[') else {
            break;
        };
        let suffix = q[idx..].to_string();
        arr = suffix + &arr;
        q = q[..idx].trim().to_string();
    }
    let mut ptrs: Vec<String> = Vec::new();
    loop {
        if let Some(star_pos) = find_trailing_ptr_group(&q) {
            ptrs.push(q[star_pos..].trim().to_string());
            q = q[..star_pos].trim().to_string();
        } else {
            break;
        }
    }
    ptrs.reverse();
    let ptr_str = ptrs.join(" ");
    (q, ptr_str, arr)
}

/// Match `\*\s*(?:(?:const|volatile|restrict)\s*)*$` at the end of `q`, returning the index of `*`.
fn find_trailing_ptr_group(q: &str) -> Option<usize> {
    let trimmed = q.trim_end();
    if trimmed.is_empty() {
        return None;
    }
    // Walk backwards over qualifier words until we hit `*`.
    let mut end = trimmed.len();
    loop {
        let slice = trimmed[..end].trim_end();
        if slice.is_empty() {
            return None;
        }
        if let Some(pos) = slice.len().checked_sub(1) {
            if slice.as_bytes()[pos] == b'*' {
                return Some(pos);
            }
        }
        // Check if slice ends with a word `const`, `volatile`, or `restrict`.
        let bytes = slice.as_bytes();
        let mut start = slice.len();
        while start > 0 && is_word_byte(bytes[start - 1]) {
            start -= 1;
        }
        let word = &slice[start..];
        if matches!(word, "const" | "volatile" | "restrict") {
            end = start;
        } else {
            return None;
        }
    }
}

/// Match `^(.*?)\((\*+)\)((?:\[\d+\])+)$` -> `(base, stars, arr)`.
pub fn match_ptr_to_array(q: &str) -> Option<(&str, &str, &str)> {
    let bytes = q.as_bytes();
    for i in 0..bytes.len() {
        if bytes[i] != b'(' {
            continue;
        }
        let star_start = i + 1;
        let mut p = star_start;
        while p < bytes.len() && bytes[p] == b'*' {
            p += 1;
        }
        if p == star_start || p >= bytes.len() || bytes[p] != b')' {
            continue;
        }
        let star_end = p;
        let arr_start = p + 1;
        if is_sized_array_brackets(bytes, arr_start) {
            return Some((&q[..i], &q[star_start..star_end], &q[arr_start..]));
        }
    }
    None
}

/// Match `\*\s*((?:const\s+|volatile\s+)*)(?:__restrict|restrict)((?:\s+const|\s+volatile)*)\s*$`
/// at the end of `qtype`. Returns `Some(stripped_qtype)` where `restrict` is removed from the
/// outermost pointer (so caller can prefix `"restrict "` on the declarator name).
pub fn strip_outer_restrict(qtype: &str) -> Option<String> {
    let star_pos = qtype.rfind('*')?;
    let after = &qtype[star_pos + 1..];
    let tokens: Vec<&str> = after.split_whitespace().collect();
    let restrict_idx = tokens
        .iter()
        .position(|&t| t == "restrict" || t == "__restrict")?;
    for (idx, &tok) in tokens.iter().enumerate() {
        if idx != restrict_idx && tok != "const" && tok != "volatile" {
            return None;
        }
    }
    let mut out = String::with_capacity(qtype.len());
    out.push_str(&qtype[..star_pos]);
    out.push('*');
    for (idx, &tok) in tokens.iter().enumerate() {
        if idx < restrict_idx {
            out.push_str(tok);
            out.push(' ');
        } else if idx > restrict_idx {
            out.push(' ');
            out.push_str(tok);
        }
    }
    Some(out)
}

/// State used during type formatting (replaces module-level globals in `c2lean.py`).
#[derive(Default)]
pub struct TypeState {
    pub fn_ptr_alias: HashMap<String, String>,
    pub anon_typedef_names: HashSet<String>,
    pub source_names: HashSet<String>,
    pub fp_aliases: HashMap<String, String>,
    pub new_typedefs: Vec<String>,
}

impl TypeState {
    pub fn generated_name(&self, role: &str, number: usize) -> String {
        let mut name = format!("c2lean_{role}_{number}");
        while self.source_names.contains(&name) {
            name.push('_');
        }
        name
    }
}

#[cfg(test)]
impl TypeState {
    pub fn clean_qual<F>(&self, qtype: &str, mut anon_hook: Option<F>) -> Result<String, String>
    where
        F: FnMut(&str) -> Result<String, String>,
    {
        let mut q = replace_words(
            qtype,
            &["__restrict", "restrict", "_Nullable", "_Nonnull"],
            " ",
        );
        q = replace_words(&q, &["bool"], "_Bool");
        q = replace_words(&q, &["__int128_t"], "__int128");
        q = replace_words(&q, &["__uint128_t"], "unsigned __int128");
        q = strip_trailing_paren_stars(&q);
        if !self.anon_typedef_names.is_empty() {
            q = replace_anon_typedef_tags(&q, &self.anon_typedef_names);
        }
        if let Some(ref mut hook) = anon_hook {
            if q.contains("(unnamed struct at") || q.contains("(unnamed union at") {
                q = hook(&q)?;
            }
        }
        q = replace_va_list_tag_ptr(&q, "va_list ");
        for (name, alias) in &self.fn_ptr_alias {
            q = replace_ident_star(&q, name, alias);
        }
        q = replace_anon_enum_types(&q);
        Ok(collapse_ws(&q))
    }

    /// `RET (*)(PARAMS)` (optionally an array of them) -> `(ret, stars, arr, params)`.
    #[allow(dead_code)]
    pub fn split_fn_ptr<F>(
        &self,
        qtype: &str,
        anon_hook: Option<F>,
    ) -> Result<Option<(String, String, String, Vec<String>)>, String>
    where
        F: FnMut(&str) -> Result<String, String>,
    {
        let cleaned = self.clean_qual(qtype, anon_hook)?;
        Ok(split_fn_ptr_from_clean(cleaned))
    }

    pub fn fp_alias<F>(
        &mut self,
        ret: &str,
        params: &[String],
        anon_hook: &mut Option<F>,
    ) -> Result<String, String>
    where
        F: FnMut(&str) -> Result<String, String>,
    {
        let mut p_rendered = Vec::with_capacity(params.len());
        for p in params {
            p_rendered.push(self.nested(p, anon_hook)?);
        }
        let p_str = if p_rendered.is_empty() {
            "void".to_string()
        } else {
            p_rendered.join(", ")
        };
        let ret_fmt = self.fmt_type(ret, anon_hook)?;
        let text = format!("{ret_fmt} (*)({p_str})");
        if let Some(existing) = self.fp_aliases.get(&text) {
            return Ok(existing.clone());
        }
        let name = self.generated_name("fp", self.fp_aliases.len() + 1);
        let decl = text.replacen("(*)", &format!("(*{name})"), 1);
        self.fp_aliases.insert(text, name.clone());
        self.new_typedefs.push(format!("c_typedef {decl};"));
        self.new_typedefs.push(String::new());
        Ok(name)
    }

    pub fn ptr_to_array<F>(
        &mut self,
        q: &str,
        anon_hook: &mut Option<F>,
    ) -> Result<Option<String>, String>
    where
        F: FnMut(&str) -> Result<String, String>,
    {
        let Some((base, stars, arr)) = match_ptr_to_array(q) else {
            return Ok(None);
        };
        let base_s = base.to_string();
        let stars_s = stars.to_string();
        let arr_s = arr.to_string();
        let base_fmt = self.fmt_type(&base_s, anon_hook)?;
        let text = format!("{base_fmt} {arr_s}");
        let alias = if let Some(existing) = self.fp_aliases.get(&text) {
            existing.clone()
        } else {
            let name = self.generated_name("arr", self.fp_aliases.len() + 1);
            let base_fmt2 = self.fmt_type(&base_s, anon_hook)?;
            self.fp_aliases.insert(text, name.clone());
            self.new_typedefs
                .push(format!("c_typedef {base_fmt2} {name}{arr_s};"));
            self.new_typedefs.push(String::new());
            name
        };
        Ok(Some(format!("{alias} {stars_s}")))
    }

    pub fn nested<F>(&mut self, qtype: &str, anon_hook: &mut Option<F>) -> Result<String, String>
    where
        F: FnMut(&str) -> Result<String, String>,
    {
        if let Some((ret, stars, arr, params)) = self.split_fn_ptr(qtype, anon_hook.as_mut())? {
            let alias = self.fp_alias(&ret, &params, anon_hook)?;
            let extra_stars = "*".repeat(stars.len().saturating_sub(1));
            let arr_part = if arr.is_empty() {
                String::new()
            } else {
                format!(" {arr}")
            };
            return Ok(format!("{alias} {extra_stars}{arr_part}").trim().to_string());
        }
        self.fmt_type(qtype, anon_hook)
    }

    #[allow(dead_code)]
    pub fn fmt_param_type<F>(
        &mut self,
        qtype: &str,
        anon_hook: &mut Option<F>,
    ) -> Result<String, String>
    where
        F: FnMut(&str) -> Result<String, String>,
    {
        if let Some((ret, stars, arr, params)) = self.split_fn_ptr(qtype, anon_hook.as_mut())? {
            if stars != "*" || !arr.is_empty() {
                return self.nested(qtype, anon_hook);
            }
            let mut p_rendered = Vec::with_capacity(params.len());
            for p in &params {
                p_rendered.push(self.nested(p, anon_hook)?);
            }
            let p_str = if p_rendered.is_empty() {
                "void".to_string()
            } else {
                p_rendered.join(", ")
            };
            let ret_fmt = self.fmt_type(&ret, anon_hook)?;
            return Ok(format!("{ret_fmt} (*)({p_str})"));
        }
        self.fmt_type(qtype, anon_hook)
    }

    pub fn fmt_type<F>(&mut self, qtype: &str, anon_hook: &mut Option<F>) -> Result<String, String>
    where
        F: FnMut(&str) -> Result<String, String>,
    {
        let qtype = self.clean_qual(qtype, anon_hook.as_mut())?;
        if let Some((_ret, stars, arr, params)) = self.split_fn_ptr(&qtype, anon_hook.as_mut())? {
            let mut has_fn_param = false;
            for p in &params {
                if self.split_fn_ptr(p, anon_hook.as_mut())?.is_some() {
                    has_fn_param = true;
                    break;
                }
            }
            if stars != "*" || !arr.is_empty() || has_fn_param {
                return self.nested(&qtype, anon_hook);
            }
        }
        if let Some(pa) = self.ptr_to_array(&qtype, anon_hook)? {
            return Ok(pa);
        }
        let (base, ptrs, arr) = split_ptr_type(&qtype);
        let mut out = base;
        if !ptrs.is_empty() {
            out.push(' ');
            out.push_str(&ptrs);
        }
        if !arr.is_empty() {
            out.push(' ');
            out.push_str(&arr);
        }
        Ok(out)
    }

    pub fn fmt_decl<F>(
        &mut self,
        qtype: &str,
        name: &str,
        anon_hook: &mut Option<F>,
    ) -> Result<String, String>
    where
        F: FnMut(&str) -> Result<String, String>,
    {
        let qtype = self.clean_qual(qtype, anon_hook.as_mut())?;
        if let Some((ret, stars, arr, params)) = self.split_fn_ptr(&qtype, anon_hook.as_mut())? {
            if stars != "*" || !arr.is_empty() {
                let alias = self.fp_alias(&ret, &params, anon_hook)?;
                let extra_stars = "*".repeat(stars.len().saturating_sub(1));
                return Ok(format!("{alias} {extra_stars}{name}{arr}"));
            }
            let mut p_rendered = Vec::with_capacity(params.len());
            for p in &params {
                p_rendered.push(self.nested(p, anon_hook)?);
            }
            let p_str = if p_rendered.is_empty() {
                "void".to_string()
            } else {
                p_rendered.join(", ")
            };
            let ret_fmt = self.fmt_type(&ret, anon_hook)?;
            return Ok(format!("{ret_fmt} (*{name})({p_str})"));
        }
        if let Some(pa) = self.ptr_to_array(&qtype, anon_hook)? {
            return Ok(format!("{pa}{name}"));
        }
        let (base, ptrs, arr) = split_ptr_type(&qtype);
        if !ptrs.is_empty() {
            Ok(format!("{base} {ptrs} {name}{arr}"))
        } else {
            Ok(format!("{base} {name}{arr}"))
        }
    }

    #[allow(dead_code)]
    pub fn fmt_decl_r<F>(
        &mut self,
        qtype: &str,
        name: &str,
        anon_hook: &mut Option<F>,
    ) -> Result<String, String>
    where
        F: FnMut(&str) -> Result<String, String>,
    {
        if let Some(stripped) = strip_outer_restrict(qtype) {
            self.fmt_decl(&stripped, &format!("restrict {name}"), anon_hook)
        } else {
            self.fmt_decl(qtype, name, anon_hook)
        }
    }
}

/// Parse a cleaned qualType as `RET (*)(PARAMS)` (optionally an array of them).
pub fn split_fn_ptr_from_clean(cleaned: String) -> Option<(String, String, String, Vec<String>)> {
    let q = strip_redundant_fn_ptr_parens(cleaned);
    if !q.ends_with(')') {
        return None;
    }
    let bytes = q.as_bytes();
    let end = bytes.len();
    for i in 0..end {
        if bytes[i] != b'(' {
            continue;
        }
        let star_start = i + 1;
        let mut p = star_start;
        while p < end && bytes[p] == b'*' {
            p += 1;
        }
        if p == star_start {
            continue;
        }
        let star_end = p;
        p = consume_opt_const(bytes, p);
        let arr1_start = p;
        p = consume_opt_array_brackets(bytes, p);
        let arr1_end = p;
        if p >= end || bytes[p] != b')' {
            continue;
        }
        p += 1;
        let arr2_start = p;
        p = consume_opt_array_brackets(bytes, p);
        let arr2_end = p;
        if p >= end || bytes[p] != b'(' {
            continue;
        }
        let params_str = &q[p + 1..end - 1];
        let ret = q[..i].trim().to_string();
        let stars = q[star_start..star_end].to_string();
        let mut arr = String::new();
        arr.push_str(&q[arr1_start..arr1_end]);
        arr.push_str(&q[arr2_start..arr2_end]);
        return Some((ret, stars, arr, split_top_commas(params_str)));
    }
    None
}

pub fn replace_ident_star(s: &str, ident: &str, alias: &str) -> String {
    let bytes = s.as_bytes();
    let ib = ident.as_bytes();
    let mut out = String::with_capacity(s.len());
    let mut i = 0;
    while i < bytes.len() {
        if i + ib.len() <= bytes.len()
            && &bytes[i..i + ib.len()] == ib
            && (i == 0 || !is_word_byte(bytes[i - 1]))
        {
            let mut j = i + ib.len();
            let word_end = j == bytes.len() || !is_word_byte(bytes[j]);
            if word_end {
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j < bytes.len() && bytes[j] == b'*' {
                    out.push_str(alias);
                    out.push(' ');
                    i = j + 1;
                    continue;
                }
            }
        }
        let ch = s[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}
