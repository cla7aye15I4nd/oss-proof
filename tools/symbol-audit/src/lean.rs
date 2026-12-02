//! Static analysis of Lean 4 C99 DSL projects, contracts, `Machine/Libc.lean`, and `lakefile.toml`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

const C_KEYWORDS: &[&str] = &[
    "if", "else", "for", "while", "do", "switch", "case", "default",
    "return", "sizeof", "va_start", "va_end", "va_arg", "typeof",
    "break", "continue", "goto", "struct", "union", "enum", "const",
    "volatile", "static", "extern", "inline", "void", "char", "short",
    "int", "long", "unsigned", "signed", "float", "double", "typedef",
    "register", "restrict", "auto", "_Static_assert", "__attribute__",
];

fn is_c_keyword(s: &str) -> bool {
    C_KEYWORDS.contains(&s)
}

fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

fn is_ident_cont(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn is_lean_ident_cont(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'\''
}

/// Strip Lean line (`--`) and nested block (`/- ... -/`) comments while
/// preserving string literals (`"..."`) and newlines.
pub fn strip_lean_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let n = bytes.len();
    let mut out = Vec::with_capacity(n);
    let mut i = 0;
    let mut in_str = false;
    let mut block_depth: usize = 0;

    while i < n {
        if in_str {
            let b = bytes[i];
            out.push(b);
            if b == b'\\' && i + 1 < n {
                out.push(bytes[i + 1]);
                i += 2;
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }

        if block_depth > 0 {
            if i + 1 < n && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                block_depth += 1;
                out.push(b' ');
                out.push(b' ');
                i += 2;
            } else if i + 1 < n && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                block_depth -= 1;
                out.push(b' ');
                out.push(b' ');
                i += 2;
            } else {
                out.push(if bytes[i] == b'\n' { b'\n' } else { b' ' });
                i += 1;
            }
            continue;
        }

        if bytes[i] == b'"' {
            in_str = true;
            out.push(b'"');
            i += 1;
        } else if i + 1 < n && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            block_depth = 1;
            out.push(b' ');
            out.push(b' ');
            i += 2;
        } else if i + 1 < n && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            while i < n && bytes[i] != b'\n' {
                out.push(b' ');
                i += 1;
            }
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }

    String::from_utf8(out).expect("UTF-8 invariant preserved by comment stripper")
}

/// Extract a double-quoted string literal starting at `quote_pos` (`bytes[quote_pos] == b'"'`).
/// Returns `(decoded_string, index_after_closing_quote)`.
fn read_quoted_string(s: &str, quote_pos: usize) -> Option<(String, usize)> {
    let bytes = s.as_bytes();
    if bytes.get(quote_pos) != Some(&b'"') {
        return None;
    }
    let mut i = quote_pos + 1;
    let mut out = Vec::new();
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\\' && i + 1 < bytes.len() {
            let next = bytes[i + 1];
            match next {
                b'"' => out.push(b'"'),
                b'\\' => out.push(b'\\'),
                b'n' => out.push(b'\n'),
                b'r' => out.push(b'\r'),
                b't' => out.push(b'\t'),
                other => {
                    out.push(b'\\');
                    out.push(other);
                }
            }
            i += 2;
            continue;
        }
        if b == b'"' {
            return String::from_utf8(out).ok().map(|v| (v, i + 1));
        }
        out.push(b);
        i += 1;
    }
    None
}

fn extract_all_quoted_strings(s: &str) -> Vec<String> {
    let bytes = s.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'"' {
            if let Some((val, next)) = read_quoted_string(s, i) {
                out.push(val);
                i = next;
                continue;
            }
        }
        i += 1;
    }
    out
}

fn extract_identifiers(s: &str) -> Vec<&str> {
    let bytes = s.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        if is_ident_start(bytes[i]) {
            let start = i;
            i += 1;
            while i < bytes.len() && is_ident_cont(bytes[i]) {
                i += 1;
            }
            out.push(&s[start..i]);
        } else {
            i += 1;
        }
    }
    out
}

fn contains_word(haystack: &str, word: &str) -> bool {
    let bytes = haystack.as_bytes();
    let wbytes = word.as_bytes();
    if wbytes.is_empty() || bytes.len() < wbytes.len() {
        return false;
    }
    let mut pos = 0;
    while let Some(rel) = haystack[pos..].find(word) {
        let start = pos + rel;
        let end = start + wbytes.len();
        let left_ok = start == 0 || !is_ident_cont(bytes[start - 1]);
        let right_ok = end == bytes.len() || !is_ident_cont(bytes[end]);
        if left_ok && right_ok {
            return true;
        }
        pos = start + 1;
    }
    false
}

/// Parse the canonical set of modeled external libc/OS function names from
/// `lean/framework/Machine/Libc.lean` (`inductive ExtOk`).
pub fn parse_libc_model(libc_path: &Path) -> Result<BTreeSet<String>, String> {
    let raw = fs::read_to_string(libc_path)
        .map_err(|e| format!("failed to read {}: {}", libc_path.display(), e))?;
    let text = strip_lean_comments(&raw);

    // Find `inductive ExtOk ... where`
    let mut ext_start = None;
    let mut offset = 0;
    for line in text.split_inclusive('\n') {
        let trimmed = line.trim_start();
        if trimmed.starts_with("inductive ")
            && trimmed
                .split_whitespace()
                .nth(1)
                .is_some_and(|w| w == "ExtOk" || w.starts_with("ExtOk:"))
        {
            if let Some(wpos) = text[offset..].find("where") {
                ext_start = Some(offset + wpos + "where".len());
                break;
            }
        }
        offset += line.len();
    }
    let start = ext_start.ok_or_else(|| {
        format!(
            "could not locate `inductive ExtOk ... where` in {}",
            libc_path.display()
        )
    })?;

    // Find end of inductive block (next top-level declaration at column 0)
    let rest = &text[start..];
    let mut end = rest.len();
    let mut rel_off = 0;
    let top_keywords = [
        "def ", "theorem ", "lemma ", "inductive ", "structure ", "abbrev ", "end ",
        "end\n", "end\r", "namespace ", "private ", "protected ",
    ];
    for line in rest.split_inclusive('\n') {
        if top_keywords.iter().any(|kw| line.starts_with(kw)) || line.trim() == "end" {
            end = rel_off;
            break;
        }
        rel_off += line.len();
    }
    let block = &rest[..end];

    // Split into constructor clauses starting with leading `|`
    let mut clauses: Vec<String> = Vec::new();
    let mut cur = String::new();
    let mut in_clause = false;
    for line in block.lines() {
        let trimmed = line.trim_start();
        if let Some(after_bar) = trimmed.strip_prefix('|') {
            if in_clause {
                clauses.push(std::mem::take(&mut cur));
            }
            in_clause = true;
            cur.push_str(after_bar);
            cur.push('\n');
        } else if in_clause {
            cur.push_str(line);
            cur.push('\n');
        }
    }
    if in_clause {
        clauses.push(cur);
    }

    let mut symbols = BTreeSet::new();
    for clause in &clauses {
        extract_extok_symbols_from_clause(clause, &mut symbols);
    }
    Ok(symbols)
}

fn extract_extok_symbols_from_clause(clause: &str, out: &mut BTreeSet<String>) {
    let bytes = clause.as_bytes();
    let mut search = 0;
    let mut param_vars = BTreeSet::new();

    while let Some(rel) = clause[search..].find("ExtOk") {
        let pos = search + rel;
        let end = pos + "ExtOk".len();
        let left_ok = pos == 0 || !is_lean_ident_cont(bytes[pos - 1]);
        let right_ok = end < bytes.len() && bytes[end].is_ascii_whitespace();
        search = end;
        if !(left_ok && right_ok) {
            continue;
        }
        let mut p = end;
        while p < bytes.len() && bytes[p].is_ascii_whitespace() {
            p += 1;
        }
        if p >= bytes.len() {
            continue;
        }
        if bytes[p] == b'"' {
            if let Some((lit, _)) = read_quoted_string(clause, p) {
                out.insert(lit);
            }
        } else if is_ident_start(bytes[p]) {
            let vstart = p;
            p += 1;
            while p < bytes.len() && is_lean_ident_cont(bytes[p]) {
                p += 1;
            }
            param_vars.insert(&clause[vstart..p]);
        }
    }

    // For parameterized constructors like `(fn : String) (hfn : fn = "lseek" ∨ fn = "lseek64")`,
    // resolve string literals bound to `var` via `=`, `==`, or `∈ [...]`.
    for var in param_vars {
        let mut pos = 0;
        while let Some(rel) = clause[pos..].find(var) {
            let vstart = pos + rel;
            let vend = vstart + var.len();
            pos = vend;
            let left_ok = vstart == 0 || !is_lean_ident_cont(bytes[vstart - 1]);
            let right_ok = vend == bytes.len() || !is_lean_ident_cont(bytes[vend]);
            if !(left_ok && right_ok) {
                continue;
            }

            // Forward check: `var = "foo"` or `var == "foo"` or `var ∈ ["foo", ...]`
            let after = clause[vend..].trim_start();
            if let Some(after_eq) = after.strip_prefix("==").or_else(|| after.strip_prefix('=')) {
                let rhs = after_eq.trim_start();
                if rhs.starts_with('"') {
                    if let Some((lit, _)) = read_quoted_string(rhs, 0) {
                        out.insert(lit);
                    }
                }
            } else if let Some(after_in) = after.strip_prefix('∈') {
                let rhs = after_in.trim_start();
                if let Some(close) = rhs.find(']') {
                    if rhs.starts_with('[') {
                        for lit in extract_all_quoted_strings(&rhs[..=close]) {
                            out.insert(lit);
                        }
                    }
                }
            }

            // Backward check: `"foo" = var` or `"foo" == var`
            let before = clause[..vstart].trim_end();
            if let Some(before_eq) = before.strip_suffix("==").or_else(|| before.strip_suffix('=')) {
                let lhs = before_eq.trim_end();
                if lhs.ends_with('"') {
                    if let Some(lit) = extract_all_quoted_strings(lhs).into_iter().last() {
                        out.insert(lit);
                    }
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Minimal lakefile.toml parser (only [upstream.<p>].files and [translation.<p>].archives)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Default)]
pub struct LakefileConfig {
    /// Map from lowercase project name -> `Some(files)` when `[upstream.<p>].files` is specified.
    pub upstream_files: BTreeMap<String, Vec<String>>,
    /// Map from lowercase project name -> `[translation.<p>].archives`.
    pub translation_archives: BTreeMap<String, Vec<String>>,
}

fn strip_toml_comment(line: &str) -> &str {
    let bytes = line.as_bytes();
    let mut in_str = false;
    let mut i = 0;
    while i < bytes.len() {
        if in_str {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if bytes[i] == b'"' {
                in_str = false;
            }
        } else if bytes[i] == b'"' {
            in_str = true;
        } else if bytes[i] == b'#' {
            return &line[..i];
        }
        i += 1;
    }
    line
}

pub fn parse_lakefile(path: &Path) -> Result<LakefileConfig, String> {
    if !path.is_file() {
        return Ok(LakefileConfig::default());
    }
    let raw = fs::read_to_string(path)
        .map_err(|e| format!("failed to read {}: {}", path.display(), e))?;

    let mut cfg = LakefileConfig::default();
    let mut section = String::new();
    let mut pending_key: Option<String> = None;
    let mut pending_buf = String::new();

    for raw_line in raw.lines() {
        let line = strip_toml_comment(raw_line).trim();
        if line.is_empty() {
            continue;
        }
        if let Some(key) = pending_key.clone() {
            pending_buf.push(' ');
            pending_buf.push_str(line);
            if line.contains(']') {
                record_toml_array(&mut cfg, &section, &key, &pending_buf);
                pending_key = None;
                pending_buf.clear();
            }
            continue;
        }
        if line.starts_with('[') && line.ends_with(']') {
            section = line.trim_matches(|c| c == '[' || c == ']').trim().to_string();
            continue;
        }
        if let Some((k, v)) = line.split_once('=') {
            let key = k.trim();
            let val = v.trim();
            if val.starts_with('[') {
                if val.contains(']') {
                    record_toml_array(&mut cfg, &section, key, val);
                } else {
                    pending_key = Some(key.to_string());
                    pending_buf = val.to_string();
                }
            }
        }
    }

    Ok(cfg)
}

fn record_toml_array(cfg: &mut LakefileConfig, section: &str, key: &str, raw_array: &str) {
    if key == "files" {
        if let Some(proj) = section.strip_prefix("upstream.") {
            if !proj.contains('.') {
                cfg.upstream_files
                    .insert(proj.to_lowercase(), extract_all_quoted_strings(raw_array));
            }
        }
    } else if key == "archives" {
        if let Some(proj) = section.strip_prefix("translation.") {
            if !proj.contains('.') {
                cfg.translation_archives
                    .insert(proj.to_lowercase(), extract_all_quoted_strings(raw_array));
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Lean project, Code/**/*.lean, and contract analysis
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Linkage {
    Export,
    Hidden,
    Static,
}

#[derive(Debug, Clone)]
pub struct LeanFnInfo {
    pub name: String,
    pub linkage: Linkage,
    pub has_spec: bool,
}

#[derive(Debug, Clone)]
pub struct LeanObjInfo {
    pub name: String,
    pub linkage: Linkage,
}

#[derive(Debug, Clone)]
pub struct LeanProjectInfo {
    /// `"proved"` if `Proof.lean` exists (matching Makefile's `PROVED`), else `"partial"`.
    pub proof_status: String,
    /// `"subset"` if `[upstream.<p>].files` is set in `lakefile.toml`, else `"full"`.
    pub library_scope: String,
    pub funcs: BTreeMap<String, LeanFnInfo>,
    pub objects: BTreeMap<String, LeanObjInfo>,
    pub tu_contracted: BTreeMap<String, Vec<String>>,
    pub contracted_public: BTreeSet<String>,
    pub contracted_internal: BTreeSet<String>,
    pub static_external_calls: BTreeSet<String>,
    pub project_external_modeled: BTreeSet<String>,
}

impl LeanProjectInfo {
    pub fn exported_funcs(&self) -> BTreeSet<String> {
        self.funcs
            .values()
            .filter(|f| f.linkage == Linkage::Export)
            .map(|f| f.name.clone())
            .collect()
    }

    pub fn exported_objects(&self) -> BTreeSet<String> {
        self.objects
            .values()
            .filter(|o| o.linkage == Linkage::Export)
            .map(|o| o.name.clone())
            .collect()
    }

    pub fn hidden_symbols(&self) -> BTreeSet<String> {
        let mut out: BTreeSet<String> = self
            .funcs
            .values()
            .filter(|f| f.linkage == Linkage::Hidden)
            .map(|f| f.name.clone())
            .collect();
        out.extend(
            self.objects
                .values()
                .filter(|o| o.linkage == Linkage::Hidden)
                .map(|o| o.name.clone()),
        );
        out
    }

    pub fn translated_funcs(&self) -> BTreeSet<String> {
        self.funcs.keys().cloned().collect()
    }
}

fn collect_lean_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    if !dir.is_dir() {
        return Ok(());
    }
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .map_err(|e| format!("failed to read {}: {}", dir.display(), e))?
        .filter_map(|e| e.ok().map(|de| de.path()))
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            collect_lean_files(&path, out)?;
        } else if path.extension().and_then(|s| s.to_str()) == Some("lean") {
            out.push(path);
        }
    }
    Ok(())
}

fn find_matching_delim(s: &str, open_pos: usize, open_b: u8, close_b: u8) -> Option<usize> {
    let bytes = s.as_bytes();
    let mut depth: usize = 0;
    let mut i = open_pos;
    let mut in_str = false;
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            if b == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
        } else if b == b'"' {
            in_str = true;
        } else if b == open_b {
            depth += 1;
        } else if b == close_b {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                return Some(i);
            }
        }
        i += 1;
    }
    None
}

fn find_top_level_byte(s: &str, start: usize, target: u8) -> Option<usize> {
    let bytes = s.as_bytes();
    let mut p_depth: usize = 0;
    let mut b_depth: usize = 0;
    let mut i = start;
    let mut in_str = false;
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            if b == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
        } else if b == b'"' {
            in_str = true;
        } else if b == target && p_depth == 0 && b_depth == 0 {
            return Some(i);
        } else if b == b'(' {
            p_depth += 1;
        } else if b == b')' {
            p_depth = p_depth.saturating_sub(1);
        } else if b == b'{' {
            b_depth += 1;
        } else if b == b'}' {
            b_depth = b_depth.saturating_sub(1);
        }
        i += 1;
    }
    None
}

fn strip_brackets(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut depth: usize = 0;
    for ch in s.chars() {
        match ch {
            '[' => depth += 1,
            ']' => depth = depth.saturating_sub(1),
            _ if depth == 0 => out.push(ch),
            _ => {}
        }
    }
    out
}

fn strip_string_literals(s: &str) -> String {
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'"' {
            out.push(b'"');
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    out.push(b'"');
                    i += 1;
                    break;
                }
                i += 1;
            }
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    String::from_utf8(out).unwrap_or_default()
}

fn extract_call_targets(code: &str) -> BTreeSet<String> {
    let clean = strip_string_literals(code);
    let bytes = clean.as_bytes();
    let mut calls = BTreeSet::new();
    let mut i = 0;
    while i < bytes.len() {
        if is_ident_start(bytes[i]) {
            let start = i;
            i += 1;
            while i < bytes.len() && is_ident_cont(bytes[i]) {
                i += 1;
            }
            let end = i;
            // Skip whitespace to check for `(`
            let mut p = end;
            while p < bytes.len() && bytes[p].is_ascii_whitespace() {
                p += 1;
            }
            if p < bytes.len() && bytes[p] == b'(' {
                // Skip member accesses `foo.bar(` and `foo->bar(`
                let mut prev = start;
                while prev > 0 && bytes[prev - 1].is_ascii_whitespace() {
                    prev -= 1;
                }
                let is_member = (prev >= 1 && bytes[prev - 1] == b'.')
                    || (prev >= 2 && bytes[prev - 2] == b'-' && bytes[prev - 1] == b'>');
                if !is_member {
                    let ident = &clean[start..end];
                    if !is_c_keyword(ident) {
                        calls.insert(ident.to_string());
                    }
                }
            }
        } else {
            i += 1;
        }
    }
    calls
}

fn extract_param_names(param_str: &str) -> BTreeSet<String> {
    let mut params = BTreeSet::new();
    let mut parts = Vec::new();
    let mut depth: usize = 0;
    let mut cur = String::new();
    for ch in param_str.chars() {
        match ch {
            '(' => {
                depth += 1;
                cur.push(ch);
            }
            ')' => {
                depth = depth.saturating_sub(1);
                cur.push(ch);
            }
            ',' if depth == 0 => {
                parts.push(std::mem::take(&mut cur));
            }
            _ => cur.push(ch),
        }
    }
    if !cur.is_empty() {
        parts.push(cur);
    }

    for part in parts {
        let p = part.trim();
        if p.is_empty() || p == "void" || p == "..." {
            continue;
        }
        // Function pointer parameter: `int (*cmp)(const void *, const void *)`
        if let Some(fp_name) = extract_fn_ptr_ident(p) {
            params.insert(fp_name);
            continue;
        }
        let no_arr = strip_brackets(p);
        if let Some(last) = extract_identifiers(&no_arr).into_iter().last() {
            params.insert(last.to_string());
        }
    }
    params
}

fn extract_fn_ptr_ident(s: &str) -> Option<String> {
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'(' {
            let mut p = i + 1;
            while p < bytes.len() && bytes[p].is_ascii_whitespace() {
                p += 1;
            }
            if p < bytes.len() && bytes[p] == b'*' {
                p += 1;
                while p < bytes.len() && bytes[p].is_ascii_whitespace() {
                    p += 1;
                }
                if p < bytes.len() && is_ident_start(bytes[p]) {
                    let start = p;
                    p += 1;
                    while p < bytes.len() && is_ident_cont(bytes[p]) {
                        p += 1;
                    }
                    let end = p;
                    while p < bytes.len() && bytes[p].is_ascii_whitespace() {
                        p += 1;
                    }
                    if p < bytes.len() && bytes[p] == b')' {
                        return Some(s[start..end].to_string());
                    }
                }
            }
        }
        i += 1;
    }
    None
}

fn extract_local_fn_ptr_vars(body: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for line in body.lines() {
        if let Some(name) = extract_fn_ptr_ident(line) {
            out.insert(name);
        }
    }
    out
}

/// Extract explicit `fnName := "<sym>"` struct assignments and `@[contract]` declarations.
fn extract_explicit_contracts(text: &str) -> BTreeSet<String> {
    let mut found = BTreeSet::new();

    // 1. `fnName := "sym"`
    let bytes = text.as_bytes();
    let mut search = 0;
    while let Some(rel) = text[search..].find("fnName") {
        let pos = search + rel;
        let end = pos + "fnName".len();
        search = end;
        let left_ok = pos == 0 || !is_lean_ident_cont(bytes[pos - 1]);
        let right_ok = end == bytes.len() || !is_lean_ident_cont(bytes[end]);
        if !(left_ok && right_ok) {
            continue;
        }
        let after = text[end..].trim_start();
        if let Some(after_assign) = after.strip_prefix(":=") {
            let rhs = after_assign.trim_start();
            if rhs.starts_with('"') {
                if let Some((lit, _)) = read_quoted_string(rhs, 0) {
                    found.insert(lit);
                }
            }
        }
    }

    // 2. `@[contract] def <name>` (or `@[contract ...] theorem <name>`)
    search = 0;
    while let Some(rel) = text[search..].find("@[") {
        let pos = search + rel;
        search = pos + 2;
        let Some(close) = text[pos + 2..].find(']') else {
            break;
        };
        let attr = text[pos + 2..pos + 2 + close].trim();
        if attr == "contract" || attr.starts_with("contract ") || attr.starts_with("contract,") {
            let after = text[pos + 2 + close + 1..].trim_start();
            let mut toks = after.split_whitespace();
            while let Some(tok) = toks.next() {
                if matches!(tok, "private" | "protected" | "noncomputable") {
                    continue;
                }
                if matches!(tok, "def" | "theorem") {
                    if let Some(decl) = toks.next() {
                        let name = decl.trim_end_matches(|c: char| !c.is_ascii_alphanumeric() && c != '_');
                        if !name.is_empty() {
                            let sym = name.strip_suffix("_contract").unwrap_or(name);
                            found.insert(sym.to_string());
                        }
                    }
                }
                break;
            }
        }
    }

    found
}

fn parse_top_level_defs(text: &str) -> BTreeMap<String, String> {
    let mut defs = BTreeMap::new();
    let mut line_starts: Vec<(usize, &str)> = Vec::new();
    let mut off = 0;
    for line in text.split_inclusive('\n') {
        line_starts.push((off, line));
        off += line.len();
    }

    let is_top_decl = |line: &str| -> bool {
        let s = line
            .strip_prefix("private ")
            .or_else(|| line.strip_prefix("protected "))
            .unwrap_or(line);
        s.starts_with("def ")
            || s.starts_with("theorem ")
            || s.starts_with("lemma ")
            || s.starts_with("structure ")
            || s.starts_with("inductive ")
            || s.starts_with("abbrev ")
            || s.starts_with("namespace ")
            || s.starts_with("end ")
            || s.trim() == "end"
    };

    for (idx, &(start, line)) in line_starts.iter().enumerate() {
        let stripped = line
            .strip_prefix("private ")
            .or_else(|| line.strip_prefix("protected "))
            .unwrap_or(line);
        let Some(after_def) = stripped.strip_prefix("def ") else {
            continue;
        };
        let Some(raw_name) = after_def.split_whitespace().next() else {
            continue;
        };
        let name = raw_name.trim_end_matches(':').to_string();
        if name.is_empty() {
            continue;
        }
        let end = line_starts[idx + 1..]
            .iter()
            .find(|&&(_, l)| is_top_decl(l))
            .map(|&(o, _)| o)
            .unwrap_or(text.len());
        let snippet = &text[start..end];
        if let Some(assign) = snippet.find(":=") {
            defs.insert(name, snippet[assign + 2..].to_string());
        }
    }

    defs
}

fn parse_project_external_models(proj_dir: &Path) -> Result<BTreeSet<String>, String> {
    let ext_dir = proj_dir.join("External");
    if !ext_dir.is_dir() {
        return Ok(BTreeSet::new());
    }
    let mut files = Vec::new();
    collect_lean_files(&ext_dir, &mut files)?;

    let mut modeled = BTreeSet::new();
    let mut aliases: Vec<(String, String)> = Vec::new();

    for f in files {
        let raw = fs::read_to_string(&f)
            .map_err(|e| format!("failed to read {}: {}", f.display(), e))?;
        let txt = strip_lean_comments(&raw);
        let defs = parse_top_level_defs(&txt);
        if let Some(body) = defs.get("coveredSymbols") {
            modeled.extend(extract_all_quoted_strings(body));
        }
        if let Some(body) = defs.get("nativeAliases") {
            let strs = extract_all_quoted_strings(body);
            for pair in strs.chunks_exact(2) {
                aliases.push((pair[0].clone(), pair[1].clone()));
            }
        }
    }

    for (src_sym, alias_sym) in aliases {
        if modeled.contains(&src_sym) {
            modeled.insert(alias_sym);
        }
    }
    // Glibc headers inline `atoi` to `strtol` on x86-64 Linux (documented in docs/SAFETY.md).
    if modeled.contains("atoi") {
        modeled.insert("strtol".to_string());
    }
    Ok(modeled)
}

fn resolve_linkage(
    mods: &[&str],
    link_aliases: &BTreeMap<String, String>,
    pragma_hidden: bool,
) -> Linkage {
    for &m in mods {
        if m == "static" || link_aliases.get(m).map(String::as_str) == Some("static") {
            return Linkage::Static;
        }
        if link_aliases.get(m).map(String::as_str) == Some("hidden") {
            return Linkage::Hidden;
        }
    }
    if pragma_hidden {
        Linkage::Hidden
    } else {
        Linkage::Export
    }
}

fn expand_callee(
    callee: &str,
    defines_map: &BTreeMap<String, String>,
    macro_rhs_calls: &BTreeMap<String, BTreeSet<String>>,
    macros: &BTreeSet<String>,
    pp_aliases: &BTreeMap<String, String>,
    defined_names: &BTreeSet<String>,
    typedefs: &BTreeSet<String>,
    seen: &mut BTreeSet<String>,
) -> BTreeSet<String> {
    if !seen.insert(callee.to_string()) {
        return BTreeSet::new();
    }
    if let Some(target) = defines_map.get(callee) {
        return expand_callee(
            target,
            defines_map,
            macro_rhs_calls,
            macros,
            pp_aliases,
            defined_names,
            typedefs,
            seen,
        );
    }
    if let Some(sub_calls) = macro_rhs_calls.get(callee) {
        let mut out = BTreeSet::new();
        for sub in sub_calls {
            out.extend(expand_callee(
                sub,
                defines_map,
                macro_rhs_calls,
                macros,
                pp_aliases,
                defined_names,
                typedefs,
                seen,
            ));
        }
        return out;
    }
    if macros.contains(callee) {
        return BTreeSet::new();
    }
    if let Some(target) = pp_aliases.get(callee) {
        return expand_callee(
            target,
            defines_map,
            macro_rhs_calls,
            macros,
            pp_aliases,
            defined_names,
            typedefs,
            seen,
        );
    }
    if is_c_keyword(callee)
        || defined_names.contains(callee)
        || typedefs.contains(callee)
        || callee.starts_with("__builtin_")
    {
        return BTreeSet::new();
    }
    let mut one = BTreeSet::new();
    one.insert(callee.to_string());
    one
}

pub fn analyze_lean_project(
    root: &Path,
    project: &str,
    lake_cfg: &LakefileConfig,
) -> Result<LeanProjectInfo, String> {
    let proj_dir = root.join("lean").join("projects").join(project);
    if !proj_dir.is_dir() {
        return Err(format!("project directory not found: {}", proj_dir.display()));
    }

    let has_proof = proj_dir.join("Proof.lean").is_file();
    let proof_status = if has_proof { "proved" } else { "partial" }.to_string();
    let library_scope = if lake_cfg.upstream_files.contains_key(&project.to_lowercase()) {
        "subset"
    } else {
        "full"
    }
    .to_string();

    let mut info = LeanProjectInfo {
        proof_status,
        library_scope,
        funcs: BTreeMap::new(),
        objects: BTreeMap::new(),
        tu_contracted: BTreeMap::new(),
        contracted_public: BTreeSet::new(),
        contracted_internal: BTreeSet::new(),
        static_external_calls: BTreeSet::new(),
        project_external_modeled: BTreeSet::new(),
    };

    let code_dir = proj_dir.join("Code");
    let mut code_files = Vec::new();
    collect_lean_files(&code_dir, &mut code_files)?;

    // Pass 1: collect project-wide linkage aliases, macros, typedefs, pp defines, prototypes
    let mut link_aliases: BTreeMap<String, String> = BTreeMap::new();
    let mut macros: BTreeSet<String> = BTreeSet::new();
    let mut macro_rhs_calls: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut defines_map: BTreeMap<String, String> = BTreeMap::new();
    let mut typedefs: BTreeSet<String> = BTreeSet::new();
    let mut pp_aliases: BTreeMap<String, String> = BTreeMap::new();
    let mut protos: BTreeSet<String> = BTreeSet::new();
    let mut stripped_files: Vec<(PathBuf, String)> = Vec::with_capacity(code_files.len());

    for path in code_files {
        let raw = fs::read_to_string(&path)
            .map_err(|e| format!("failed to read {}: {}", path.display(), e))?;
        let txt = strip_lean_comments(&raw);

        for line in txt.lines() {
            if let Some(rest) = line.strip_prefix("c_link_alias ") {
                if let Some((lhs, rhs)) = rest.split_once(":=") {
                    if let (Some(a), Some(t)) = (
                        lhs.split_whitespace().next(),
                        rhs.split_whitespace().next(),
                    ) {
                        link_aliases.insert(a.to_string(), t.to_string());
                    }
                }
            } else if let Some(rest) = line
                .strip_prefix("c_define_const ")
                .or_else(|| line.strip_prefix("c_define_field "))
            {
                if let Some(name) = rest.split_whitespace().next() {
                    macros.insert(name.to_string());
                }
            } else if let Some(rest) = line.strip_prefix("c_define ") {
                if let Some((lhs, rhs)) = rest.split_once(":=") {
                    if let Some(name) = lhs.split_whitespace().next() {
                        macros.insert(name.to_string());
                        let rtoks = extract_identifiers(rhs);
                        if rtoks.len() == 1 && rhs.trim() == rtoks[0] {
                            defines_map.insert(name.to_string(), rtoks[0].to_string());
                        }
                    }
                }
            } else if let Some(rest) = line
                .strip_prefix("c_macro ")
                .or_else(|| line.strip_prefix("c_stmt_macro "))
            {
                if let Some((lhs, rhs)) = rest.split_once(":=") {
                    if let Some(name) = extract_identifiers(lhs.split('(').next().unwrap_or(""))
                        .into_iter()
                        .next()
                    {
                        macros.insert(name.to_string());
                        let mut callees = extract_call_targets(rhs);
                        callees.remove(name);
                        if !callees.is_empty() {
                            macro_rhs_calls.insert(name.to_string(), callees);
                        }
                    }
                }
            } else if let Some(rest) = line.strip_prefix("c_pp ") {
                if let Some(s) = extract_all_quoted_strings(rest).into_iter().next() {
                    let st = s.trim();
                    if let Some(after_hash) = st.strip_prefix('#') {
                        let after_hash = after_hash.trim_start();
                        if let Some(after_def) = after_hash.strip_prefix("define") {
                            if after_def.starts_with(char::is_whitespace) {
                                let parts: Vec<&str> = after_def.split_whitespace().collect();
                                if parts.len() >= 2
                                    && parts[0].bytes().all(is_ident_cont)
                                    && parts[1].bytes().all(is_ident_cont)
                                {
                                    pp_aliases
                                        .entry(parts[0].to_string())
                                        .or_insert_with(|| parts[1].to_string());
                                }
                            }
                        }
                    }
                }
            } else if let Some(rest) = line.strip_prefix("c_proto ") {
                if let Some(before_semi) = rest.split(';').next() {
                    let before_paren = before_semi.split('(').next().unwrap_or("");
                    if let Some(name) = extract_identifiers(before_paren).into_iter().last() {
                        protos.insert(name.to_string());
                    }
                }
            }
        }

        // Collect `c_typedef ... <name>;` (can span multiple lines for structs/enums)
        let mut off = 0;
        for line in txt.split_inclusive('\n') {
            if line.starts_with("c_typedef ") {
                if let Some(semi) = find_top_level_byte(&txt, off + "c_typedef ".len(), b';') {
                    let decl = &txt[off + "c_typedef ".len()..semi];
                    let no_arr = strip_brackets(decl);
                    if let Some(name) = extract_identifiers(&no_arr).into_iter().last() {
                        typedefs.insert(name.to_string());
                    }
                }
            }
            off += line.len();
        }

        stripped_files.push((path, txt));
    }

    // Pass 2: extract `c_fn`, `defC`, `c_global`, TU scopes, visibility pragmas, and bodies
    let mut fn_bodies: Vec<(String, BTreeSet<String>)> = Vec::new();
    let mut explicit_code_contracts: BTreeSet<String> = BTreeSet::new();

    for (_path, txt) in &stripped_files {
        explicit_code_contracts.extend(extract_explicit_contracts(txt));

        // Build TU and `#pragma GCC visibility` event tables by byte offset
        let mut tu_events: Vec<(usize, String)> = Vec::new();
        let mut pragma_events: Vec<(usize, i32)> = Vec::new();
        let mut off = 0;
        for line in txt.split_inclusive('\n') {
            if let Some(rest) = line
                .strip_prefix("c_tu_begin ")
                .or_else(|| line.strip_prefix("c_header_begin "))
            {
                if let Some(name) = rest.split_whitespace().next() {
                    tu_events.push((off, name.to_string()));
                }
            } else if line.starts_with("c_tu_end") || line.starts_with("c_header_end") {
                tu_events.push((off, String::new()));
            } else if let Some(rest) = line.strip_prefix("c_pp ") {
                if let Some(s) = extract_all_quoted_strings(rest).into_iter().next() {
                    if s.contains("visibility push(hidden)") {
                        pragma_events.push((off, 1));
                    } else if s.contains("visibility pop") {
                        pragma_events.push((off, -1));
                    }
                }
            }
            off += line.len();
        }

        let active_tu = |pos: usize| -> String {
            let mut cur = String::new();
            for (epos, name) in &tu_events {
                if *epos <= pos {
                    cur = name.clone();
                } else {
                    break;
                }
            }
            cur
        };

        let is_pragma_hidden = |pos: usize| -> bool {
            let mut depth = 0i32;
            for (ppos, delta) in &pragma_events {
                if *ppos < pos {
                    depth += *delta;
                } else {
                    break;
                }
            }
            depth > 0
        };

        // Scan top-level commands
        let mut off = 0;
        for line in txt.split_inclusive('\n') {
            if line.starts_with("c_fn ") || line.starts_with("c_fn\t") || line.trim() == "c_fn" {
                let after_kw = off + "c_fn".len();
                if let Some(rel_open) = txt[after_kw..].find('(') {
                    let open_paren = after_kw + rel_open;
                    if let Some(close_paren) = find_matching_delim(txt, open_paren, b'(', b')') {
                        if let Some(body_open) = find_top_level_byte(txt, close_paren + 1, b'{') {
                            if let Some(body_close) =
                                find_matching_delim(txt, body_open, b'{', b'}')
                            {
                                let prefix = &txt[after_kw..open_paren];
                                let toks = extract_identifiers(prefix);
                                if let Some(&fn_name) = toks.last() {
                                    let mods = &toks[..toks.len() - 1];
                                    let linkage = resolve_linkage(
                                        mods,
                                        &link_aliases,
                                        is_pragma_hidden(off),
                                    );
                                    let spec_region = &txt[close_paren + 1..body_open];
                                    let has_spec = contains_word(spec_region, "requires")
                                        || contains_word(spec_region, "modifies")
                                        || contains_word(spec_region, "ensures");
                                    let tu_name = active_tu(off);

                                    info.funcs.insert(
                                        fn_name.to_string(),
                                        LeanFnInfo {
                                            name: fn_name.to_string(),
                                            linkage,
                                            has_spec,
                                        },
                                    );
                                    if has_spec {
                                        info.tu_contracted
                                            .entry(tu_name)
                                            .or_default()
                                            .push(fn_name.to_string());
                                    }

                                    let mut ignored =
                                        extract_param_names(&txt[open_paren + 1..close_paren]);
                                    let body_text = &txt[body_open + 1..body_close];
                                    ignored.extend(extract_local_fn_ptr_vars(body_text));
                                    fn_bodies.push((body_text.to_string(), ignored));
                                }
                            }
                        }
                    }
                }
            } else if let Some(rest) = line.strip_prefix("defC ") {
                if let Some(fn_name) = extract_all_quoted_strings(rest).into_iter().next() {
                    info.funcs.entry(fn_name.clone()).or_insert_with(|| LeanFnInfo {
                        name: fn_name,
                        linkage: Linkage::Export,
                        has_spec: false,
                    });
                }
            } else if line.starts_with("c_global ") || line.starts_with("c_global\t") {
                let after_kw = off + "c_global".len();
                if let Some(semi) = find_top_level_byte(txt, after_kw, b';') {
                    let stmt = &txt[after_kw..semi];
                    let decl_part = match find_top_level_byte(stmt, 0, b'=') {
                        Some(eq) => &stmt[..eq],
                        None => stmt,
                    };
                    if !contains_word(decl_part, "extern") {
                        let no_arr = strip_brackets(decl_part);
                        let fnptr_name = no_arr.find("(*").and_then(|start| {
                            let rest = &no_arr[start + 2..];
                            let end = rest.find(')')?;
                            extract_identifiers(&rest[..end]).last().copied()
                        });
                        let toks = extract_identifiers(&no_arr);
                        let parsed_name = fnptr_name.or_else(|| toks.last().copied());
                        if let Some(obj_name) = parsed_name {
                            let mods = &toks[..toks.len().saturating_sub(1)];
                            let linkage =
                                resolve_linkage(mods, &link_aliases, is_pragma_hidden(off));
                            info.objects.insert(
                                obj_name.to_string(),
                                LeanObjInfo {
                                    name: obj_name.to_string(),
                                    linkage,
                                },
                            );
                        }
                    }
                }
            }
            off += line.len();
        }
    }

    // Static external call computation (graceful fallback when no ELF archive is built)
    let mut defined_names: BTreeSet<String> = info.funcs.keys().cloned().collect();
    defined_names.extend(info.objects.keys().cloned());
    let mut static_calls = BTreeSet::new();
    for (body_text, ignored) in &fn_bodies {
        for callee in extract_call_targets(body_text) {
            if ignored.contains(&callee) {
                continue;
            }
            let mut seen = BTreeSet::new();
            static_calls.extend(expand_callee(
                &callee,
                &defines_map,
                &macro_rhs_calls,
                &macros,
                &pp_aliases,
                &defined_names,
                &typedefs,
                &mut seen,
            ));
        }
    }
    info.static_external_calls = protos
        .union(&static_calls)
        .filter(|sym| !defined_names.contains(*sym))
        .cloned()
        .collect();

    // Pass 3: collect contracted symbols from `<Project>.lean`, `Contract.lean`, `Safety.lean`
    let mut contracted_all = explicit_code_contracts;
    for extra in [
        "Contract.lean",
        "Safety.lean",
        "SequentialSafety.lean",
        "ConcurrentSafety.lean",
    ] {
        let p = proj_dir.join(extra);
        if p.is_file() {
            let raw = fs::read_to_string(&p)
                .map_err(|e| format!("failed to read {}: {}", p.display(), e))?;
            contracted_all.extend(extract_explicit_contracts(&strip_lean_comments(&raw)));
        }
    }

    let proj_root_lean = root.join("lean").join("projects").join(format!("{}.lean", project));
    let mut used_all_contracts_def = false;
    if proj_root_lean.is_file() {
        let raw = fs::read_to_string(&proj_root_lean)
            .map_err(|e| format!("failed to read {}: {}", proj_root_lean.display(), e))?;
        let root_txt = strip_lean_comments(&raw);
        contracted_all.extend(extract_explicit_contracts(&root_txt));
        let defs = parse_top_level_defs(&root_txt);

        if let Some(root_expr) = defs.get("allContracts") {
            used_all_contracts_def = true;
            let mut visited = BTreeSet::new();
            visited.insert("allContracts".to_string());
            resolve_contracts_expr(
                root_expr,
                &defs,
                &info.tu_contracted,
                &mut visited,
                &mut contracted_all,
            );
        }
    }

    if !used_all_contracts_def {
        for f in info.funcs.values() {
            if f.has_spec {
                contracted_all.insert(f.name.clone());
            }
        }
    }

    for sym in contracted_all {
        if info
            .funcs
            .get(&sym)
            .is_some_and(|f| f.linkage == Linkage::Static)
        {
            info.contracted_internal.insert(sym);
        } else {
            info.contracted_public.insert(sym);
        }
    }

    info.project_external_modeled = parse_project_external_models(&proj_dir)?;
    Ok(info)
}

fn resolve_contracts_expr(
    expr: &str,
    defs: &BTreeMap<String, String>,
    tu_contracted: &BTreeMap<String, Vec<String>>,
    visited: &mut BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    out.extend(extract_explicit_contracts(expr));

    for tok in extract_identifiers(expr) {
        if let Some(tu_name) = tok.strip_suffix("Contracts") {
            if let Some(fns) = tu_contracted.get(tu_name) {
                out.extend(fns.iter().cloned());
                continue;
            }
        }
        if let Some(fn_name) = tok.strip_suffix("_contract") {
            if !fn_name.is_empty() {
                out.insert(fn_name.to_string());
                continue;
            }
        }
        if tok != "allContracts" && defs.contains_key(tok) && visited.insert(tok.to_string()) {
            if let Some(sub_expr) = defs.get(tok) {
                resolve_contracts_expr(sub_expr, defs, tu_contracted, visited, out);
            }
        }
    }
}
