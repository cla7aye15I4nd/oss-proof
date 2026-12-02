//! Clang preprocessing header context: system-header markers and
//! `-Wreserved-identifier` diagnostic pragma scopes.

use std::collections::{HashMap, HashSet};
use std::fs;
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use crate::json::{quote_json_string, JsonValue};
use crate::types::is_word_byte;

pub fn canonicalize_cached(cache: &mut HashMap<String, String>, path: &str) -> String {
    if let Some(existing) = cache.get(path) {
        return existing.clone();
    }
    let resolved = realpath_string(path);
    cache.insert(path.to_string(), resolved.clone());
    resolved
}

pub fn realpath_string(path: &str) -> String {
    if path.is_empty() {
        return String::new();
    }
    match fs::canonicalize(path) {
        Ok(p) => p.to_string_lossy().into_owned(),
        Err(_) => normalize_fallback(Path::new(path)),
    }
}

fn normalize_fallback(path: &Path) -> String {
    let abs = if path.is_absolute() {
        path.to_path_buf()
    } else if let Ok(cwd) = std::env::current_dir() {
        cwd.join(path)
    } else {
        path.to_path_buf()
    };
    let mut out = PathBuf::new();
    for comp in abs.components() {
        use std::path::Component;
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            other => out.push(other.as_os_str()),
        }
    }
    out.to_string_lossy().into_owned()
}

/// Unescape a C preprocessor line-marker filename literal (the text between `"` and `"`).
pub fn unescape_c_string_inner(raw: &str) -> String {
    let bytes = raw.as_bytes();
    let mut out: Vec<u8> = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] != b'\\' {
            out.push(bytes[i]);
            i += 1;
            continue;
        }
        i += 1;
        if i >= bytes.len() {
            out.push(b'\\');
            break;
        }
        match bytes[i] {
            b'n' => {
                out.push(b'\n');
                i += 1;
            }
            b't' => {
                out.push(b'\t');
                i += 1;
            }
            b'r' => {
                out.push(b'\r');
                i += 1;
            }
            b'a' => {
                out.push(7);
                i += 1;
            }
            b'b' => {
                out.push(8);
                i += 1;
            }
            b'f' => {
                out.push(12);
                i += 1;
            }
            b'v' => {
                out.push(11);
                i += 1;
            }
            b'\\' => {
                out.push(b'\\');
                i += 1;
            }
            b'"' => {
                out.push(b'"');
                i += 1;
            }
            b'\'' => {
                out.push(b'\'');
                i += 1;
            }
            b'?' => {
                out.push(b'?');
                i += 1;
            }
            b'x' => {
                i += 1;
                let start = i;
                while i < bytes.len() && bytes[i].is_ascii_hexdigit() {
                    i += 1;
                }
                if i > start {
                    let hex_str = std::str::from_utf8(&bytes[start..i]).unwrap_or("0");
                    let val = u32::from_str_radix(hex_str, 16).unwrap_or(0);
                    out.push((val & 0xFF) as u8);
                }
            }
            b'0'..=b'7' => {
                let start = i;
                let end = (i + 3).min(bytes.len());
                while i < end && (b'0'..=b'7').contains(&bytes[i]) {
                    i += 1;
                }
                let oct_str = std::str::from_utf8(&bytes[start..i]).unwrap_or("0");
                let val = u32::from_str_radix(oct_str, 8).unwrap_or(0);
                out.push((val & 0xFF) as u8);
            }
            other => {
                out.push(other);
                i += 1;
            }
        }
    }
    String::from_utf8_lossy(&out).into_owned()
}

/// Parse `^# (\d+) "((?:[^"\\]|\\.)*)"([ 0-9]*)$`.
pub fn parse_line_marker(text: &str) -> Option<(usize, String, &str)> {
    let rest = text.strip_prefix("# ")?;
    let bytes = rest.as_bytes();
    let mut i = 0;
    while i < bytes.len() && bytes[i].is_ascii_digit() {
        i += 1;
    }
    if i == 0 || rest.as_bytes().get(i) != Some(&b' ') || rest.as_bytes().get(i + 1) != Some(&b'"') {
        return None;
    }
    let line_num: usize = rest[..i].parse().ok()?;
    let str_start = i + 2;
    let mut j = str_start;
    while j < bytes.len() {
        if bytes[j] == b'\\' {
            j += 2;
            continue;
        }
        if bytes[j] == b'"' {
            break;
        }
        j += 1;
    }
    if j >= bytes.len() || bytes[j] != b'"' {
        return None;
    }
    let flags = &rest[j + 1..];
    if !flags.bytes().all(|b| b == b' ' || b.is_ascii_digit()) {
        return None;
    }
    let file = unescape_c_string_inner(&rest[str_start..j]);
    Some((line_num, file, flags))
}

/// Parse `^\s*#\s*pragma\s+(?:clang|GCC)\s+diagnostic\s+(push|pop|ignored|warning|error|fatal)\b(.*)`.
pub fn parse_diagnostic_pragma(text: &str) -> Option<(&str, &str)> {
    let s = text.trim_start();
    let s = s.strip_prefix('#')?.trim_start();
    let s = strip_kw_ws(s, "pragma")?;
    let s = strip_kw_ws(s, "clang").or_else(|| strip_kw_ws(s, "GCC"))?;
    let s = strip_kw_ws(s, "diagnostic")?;
    for action in ["push", "pop", "ignored", "warning", "error", "fatal"] {
        if let Some(rest) = s.strip_prefix(action) {
            if rest.is_empty() || !is_word_byte(rest.as_bytes()[0]) {
                return Some((action, rest));
            }
        }
    }
    None
}

fn strip_kw_ws<'a>(s: &'a str, kw: &str) -> Option<&'a str> {
    let rest = s.strip_prefix(kw)?;
    let bytes = rest.as_bytes();
    if bytes.is_empty() || !bytes[0].is_ascii_whitespace() {
        return None;
    }
    Some(rest.trim_start())
}

pub struct HeaderContext {
    pub system: HashSet<String>,
    pub ignored: HashMap<String, HashSet<usize>>,
    source_path_cache: HashMap<String, String>,
    newlines_cache: HashMap<String, Vec<usize>>,
}

impl HeaderContext {
    pub fn from_clang<F>(
        clang: &str,
        extra: &[String],
        c_file: &str,
        project_path: F,
    ) -> Result<Self, String>
    where
        F: FnMut(&str) -> Option<String>,
    {
        let mut child = Command::new(clang)
            .arg("-E")
            .args(extra)
            .arg(c_file)
            .stdout(Stdio::piped())
            .spawn()
            .map_err(|e| format!("failed to run clang -E: {e}"))?;
        let stdout = child
            .stdout
            .take()
            .ok_or_else(|| "failed to capture clang -E stdout".to_string())?;
        let reader = BufReader::new(stdout);
        let ctx = Self::from_reader(reader, project_path)?;
        let status = child
            .wait()
            .map_err(|e| format!("failed to wait for clang -E: {e}"))?;
        if !status.success() {
            return Err("Clang could not report the preprocessing context".to_string());
        }
        Ok(ctx)
    }

    pub fn from_reader<R: BufRead, F>(mut reader: R, mut project_path: F) -> Result<Self, String>
    where
        F: FnMut(&str) -> Option<String>,
    {
        let mut system: HashSet<String> = HashSet::new();
        let mut ordinary: HashSet<String> = HashSet::new();
        let mut observations: HashMap<String, HashMap<usize, bool>> = HashMap::new();
        let mut source = String::new();
        let mut line: usize = 0;
        let mut ignored = false;
        let mut stack: Vec<bool> = Vec::new();
        let mut source_path_cache: HashMap<String, String> = HashMap::new();

        let mut buf = Vec::new();
        loop {
            buf.clear();
            let n = reader
                .read_until(b'\n', &mut buf)
                .map_err(|e| format!("error reading clang -E output: {e}"))?;
            if n == 0 {
                break;
            }
            if buf.ends_with(b"\n") {
                buf.pop();
            }
            let text = String::from_utf8_lossy(&buf);
            if text.starts_with('#') {
                if let Some((ln, file, flags)) = parse_line_marker(&text) {
                    source = if !file.is_empty() && !file.starts_with('<') {
                        canonicalize_cached(&mut source_path_cache, &file)
                    } else {
                        String::new()
                    };
                    line = ln;
                    if !source.is_empty() {
                        if flags.split_whitespace().any(|f| f == "3") {
                            system.insert(source.clone());
                        } else {
                            ordinary.insert(source.clone());
                        }
                    }
                    continue;
                }
            }
            if text.contains('#') {
                if let Some((action, rest)) = parse_diagnostic_pragma(&text) {
                    match action {
                        "push" => stack.push(ignored),
                        "pop" => ignored = stack.pop().unwrap_or(false),
                        _ if rest.trim() == "\"-Wreserved-identifier\"" => {
                            ignored = action == "ignored";
                        }
                        _ => {}
                    }
                }
            }
            if !source.is_empty() && project_path(&source).is_some() {
                let seen = observations.entry(source.clone()).or_default();
                let prev = seen.get(&line).copied().unwrap_or(true);
                seen.insert(line, ignored && prev);
            }
            line += 1;
        }

        for ord in &ordinary {
            system.remove(ord);
        }
        let ignored_map: HashMap<String, HashSet<usize>> = observations
            .into_iter()
            .map(|(file, seen)| {
                let active: HashSet<usize> = seen
                    .into_iter()
                    .filter_map(|(ln, act)| if act { Some(ln) } else { None })
                    .collect();
                (file, active)
            })
            .collect();

        Ok(HeaderContext {
            system,
            ignored: ignored_map,
            source_path_cache,
            newlines_cache: HashMap::new(),
        })
    }

    fn newlines(&mut self, path: &str) -> &[usize] {
        if !self.newlines_cache.contains_key(path) {
            let bytes = fs::read(path).unwrap_or_default();
            let offs: Vec<usize> = bytes
                .iter()
                .enumerate()
                .filter_map(|(i, &b)| if b == b'\n' { Some(i) } else { None })
                .collect();
            self.newlines_cache.insert(path.to_string(), offs);
        }
        self.newlines_cache.get(path).map(|v| v.as_slice()).unwrap_or(&[])
    }

    pub fn wrappers<F>(
        &mut self,
        file: Option<&str>,
        decl: &JsonValue,
        mut project_path: F,
    ) -> (Vec<String>, Vec<String>)
    where
        F: FnMut(&str) -> Option<String>,
    {
        let Some(file) = file else {
            return (Vec::new(), Vec::new());
        };
        if file.is_empty() {
            return (Vec::new(), Vec::new());
        }
        let path = canonicalize_cached(&mut self.source_path_cache, file);
        if self.system.contains(&path) && project_path(&path).is_none() {
            return (
                vec!["c_pp \"/* c2lean:system-begin */\"".to_string()],
                vec!["c_pp \"/* c2lean:system-end */\"".to_string()],
            );
        }
        let has_lines = self.ignored.get(&path).is_some_and(|s| !s.is_empty());
        if !has_lines {
            return (Vec::new(), Vec::new());
        }
        let mut ends: [usize; 2] = [0, 0];
        let range = decl.get("range");
        for (idx, edge) in ["begin", "end"].iter().enumerate() {
            let Some(mut pos) = range.and_then(|r| r.get(edge)) else {
                return (Vec::new(), Vec::new());
            };
            if let Some(exp) = pos.get("expansionLoc") {
                pos = exp;
            }
            let Some(offset) = pos.get_usize("offset") else {
                return (Vec::new(), Vec::new());
            };
            if let Some(f) = pos.get_str("file") {
                if !f.is_empty() && realpath_string(f) != path {
                    return (Vec::new(), Vec::new());
                }
            }
            let nls = self.newlines(&path);
            ends[idx] = nls.partition_point(|&n| n <= offset) + 1;
        }
        let lines = self.ignored.get(&path).unwrap();
        if ends[0] <= ends[1] && (ends[0]..=ends[1]).all(|n| lines.contains(&n)) {
            return (
                vec![
                    "c_pp \"#pragma clang diagnostic push\"".to_string(),
                    format!(
                        "c_pp {}",
                        quote_json_string(
                            "#pragma clang diagnostic ignored \"-Wreserved-identifier\""
                        )
                    ),
                ],
                vec!["c_pp \"#pragma clang diagnostic pop\"".to_string()],
            );
        }
        (Vec::new(), Vec::new())
    }
}
