//! Pure-`std` TOML 1.0 subset parser covering all constructs used in `lakefile.toml`
//! (tables, arrays of tables, dotted keys, inline tables, multi-line arrays, strings,
//! booleans, integers, and comments).

use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq)]
pub enum TomlValue {
    Str(String),
    Int(i64),
    Bool(bool),
    Array(Vec<TomlValue>),
    Table(BTreeMap<String, TomlValue>),
}

#[allow(dead_code)]
impl TomlValue {
    pub fn as_table(&self) -> Option<&BTreeMap<String, TomlValue>> {
        match self {
            TomlValue::Table(m) => Some(m),
            _ => None,
        }
    }

    pub fn as_table_mut(&mut self) -> Option<&mut BTreeMap<String, TomlValue>> {
        match self {
            TomlValue::Table(m) => Some(m),
            _ => None,
        }
    }

    pub fn as_array(&self) -> Option<&[TomlValue]> {
        match self {
            TomlValue::Array(a) => Some(a),
            _ => None,
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            TomlValue::Str(s) => Some(s),
            _ => None,
        }
    }

    pub fn as_i64(&self) -> Option<i64> {
        match self {
            TomlValue::Int(n) => Some(*n),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            TomlValue::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn get(&self, key: &str) -> Option<&TomlValue> {
        self.as_table().and_then(|m| m.get(key))
    }

    pub fn get_table(&self, key: &str) -> Option<&BTreeMap<String, TomlValue>> {
        self.get(key).and_then(TomlValue::as_table)
    }

    pub fn get_array(&self, key: &str) -> Option<&[TomlValue]> {
        self.get(key).and_then(TomlValue::as_array)
    }

    pub fn get_str(&self, key: &str) -> Option<&str> {
        self.get(key).and_then(TomlValue::as_str)
    }

    pub fn get_i64(&self, key: &str) -> Option<i64> {
        self.get(key).and_then(TomlValue::as_i64)
    }

    pub fn get_bool(&self, key: &str) -> Option<bool> {
        self.get(key).and_then(TomlValue::as_bool)
    }

    pub fn get_str_list(&self, key: &str) -> Option<Vec<String>> {
        let arr = self.get_array(key)?;
        let mut out = Vec::with_capacity(arr.len());
        for v in arr {
            out.push(v.as_str()?.to_string());
        }
        Some(out)
    }
}

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
    line: usize,
}

impl<'a> Parser<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            bytes: src.as_bytes(),
            pos: 0,
            line: 1,
        }
    }

    fn err(&self, msg: impl Into<String>) -> String {
        format!("TOML parse error at line {}: {}", self.line, msg.into())
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn peek2(&self) -> Option<u8> {
        self.bytes.get(self.pos + 1).copied()
    }

    fn bump(&mut self) -> Option<u8> {
        let b = self.peek()?;
        self.pos += 1;
        if b == b'\n' {
            self.line += 1;
        }
        Some(b)
    }

    fn skip_ws(&mut self) {
        while let Some(b) = self.peek() {
            if b == b' ' || b == b'\t' {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn skip_ws_and_comments(&mut self) {
        loop {
            while let Some(b) = self.peek() {
                if b == b' ' || b == b'\t' || b == b'\r' || b == b'\n' {
                    self.bump();
                } else {
                    break;
                }
            }
            if self.peek() == Some(b'#') {
                while let Some(b) = self.bump() {
                    if b == b'\n' {
                        break;
                    }
                }
            } else {
                break;
            }
        }
    }

    fn expect_eol_or_eof(&mut self) -> Result<(), String> {
        self.skip_ws();
        if self.peek() == Some(b'#') {
            while let Some(b) = self.bump() {
                if b == b'\n' {
                    return Ok(());
                }
            }
            return Ok(());
        }
        match self.peek() {
            None => Ok(()),
            Some(b'\n') => {
                self.bump();
                Ok(())
            }
            Some(b'\r') => {
                self.bump();
                if self.peek() == Some(b'\n') {
                    self.bump();
                }
                Ok(())
            }
            Some(b) => Err(self.err(format!("unexpected trailing byte `{}`", b as char))),
        }
    }

    fn is_bare_key_byte(b: u8) -> bool {
        b.is_ascii_alphanumeric() || b == b'_' || b == b'-'
    }

    fn parse_basic_string(&mut self) -> Result<String, String> {
        if self.bump() != Some(b'"') {
            return Err(self.err("expected '\"'"));
        }
        // Handle multiline """
        if self.peek() == Some(b'"') && self.peek2() == Some(b'"') {
            self.bump();
            self.bump();
            if self.peek() == Some(b'\r') && self.peek2() == Some(b'\n') {
                self.bump();
                self.bump();
            } else if self.peek() == Some(b'\n') {
                self.bump();
            }
            let mut out = String::new();
            while self.pos < self.bytes.len() {
                if self.bytes[self.pos..].starts_with(b"\"\"\"") {
                    self.pos += 3;
                    return Ok(out);
                }
                let b = self.bump().unwrap();
                if b == b'\\' {
                    out.push(self.parse_escape()?);
                } else {
                    out.push(b as char);
                }
            }
            return Err(self.err("unterminated multiline basic string"));
        }
        let mut out = Vec::new();
        while let Some(b) = self.bump() {
            match b {
                b'"' => {
                    return String::from_utf8(out)
                        .map_err(|e| self.err(format!("invalid UTF-8 in string: {e}")));
                }
                b'\\' => {
                    let ch = self.parse_escape()?;
                    let mut buf = [0u8; 4];
                    out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                }
                b'\n' | b'\r' => return Err(self.err("newline inside single-line string")),
                other => out.push(other),
            }
        }
        Err(self.err("unterminated basic string"))
    }

    fn parse_escape(&mut self) -> Result<char, String> {
        let esc = self.bump().ok_or_else(|| self.err("unterminated escape"))?;
        match esc {
            b'"' => Ok('"'),
            b'\\' => Ok('\\'),
            b'n' => Ok('\n'),
            b'r' => Ok('\r'),
            b't' => Ok('\t'),
            b'b' => Ok('\x08'),
            b'f' => Ok('\x0c'),
            b'u' => self.parse_unicode_hex(4),
            b'U' => self.parse_unicode_hex(8),
            other => Err(self.err(format!("invalid escape `\\{}`", other as char))),
        }
    }

    fn parse_unicode_hex(&mut self, len: usize) -> Result<char, String> {
        if self.pos + len > self.bytes.len() {
            return Err(self.err("truncated unicode escape"));
        }
        let s = std::str::from_utf8(&self.bytes[self.pos..self.pos + len])
            .map_err(|_| self.err("invalid unicode escape"))?;
        self.pos += len;
        let code = u32::from_str_radix(s, 16)
            .map_err(|_| self.err(format!("invalid hex escape `{s}`")))?;
        char::from_u32(code).ok_or_else(|| self.err(format!("invalid unicode scalar `{s}`")))
    }

    fn parse_literal_string(&mut self) -> Result<String, String> {
        if self.bump() != Some(b'\'') {
            return Err(self.err("expected '\''"));
        }
        let start = self.pos;
        while let Some(b) = self.bump() {
            if b == b'\'' {
                return std::str::from_utf8(&self.bytes[start..self.pos - 1])
                    .map(|s| s.to_string())
                    .map_err(|e| self.err(format!("invalid UTF-8: {e}")));
            }
            if b == b'\n' || b == b'\r' {
                return Err(self.err("newline in literal string"));
            }
        }
        Err(self.err("unterminated literal string"))
    }

    fn parse_key_part(&mut self) -> Result<String, String> {
        self.skip_ws();
        match self.peek() {
            Some(b'"') => self.parse_basic_string(),
            Some(b'\'') => self.parse_literal_string(),
            Some(b) if Self::is_bare_key_byte(b) => {
                let start = self.pos;
                while let Some(c) = self.peek() {
                    if Self::is_bare_key_byte(c) {
                        self.pos += 1;
                    } else {
                        break;
                    }
                }
                Ok(String::from_utf8_lossy(&self.bytes[start..self.pos]).into_owned())
            }
            other => Err(self.err(format!("expected key, found {:?}", other.map(|b| b as char)))),
        }
    }

    fn parse_dotted_key(&mut self) -> Result<Vec<String>, String> {
        let mut parts = vec![self.parse_key_part()?];
        loop {
            self.skip_ws();
            if self.peek() == Some(b'.') {
                self.bump();
                parts.push(self.parse_key_part()?);
            } else {
                break;
            }
        }
        Ok(parts)
    }

    fn parse_value(&mut self) -> Result<TomlValue, String> {
        self.skip_ws();
        match self.peek() {
            Some(b'"') => Ok(TomlValue::Str(self.parse_basic_string()?)),
            Some(b'\'') => Ok(TomlValue::Str(self.parse_literal_string()?)),
            Some(b'[') => self.parse_array(),
            Some(b'{') => self.parse_inline_table(),
            Some(b't') if self.bytes[self.pos..].starts_with(b"true") => {
                self.pos += 4;
                Ok(TomlValue::Bool(true))
            }
            Some(b'f') if self.bytes[self.pos..].starts_with(b"false") => {
                self.pos += 5;
                Ok(TomlValue::Bool(false))
            }
            Some(b) if b.is_ascii_digit() || b == b'-' || b == b'+' => self.parse_int(),
            other => Err(self.err(format!(
                "unexpected value start {:?}",
                other.map(|b| b as char)
            ))),
        }
    }

    fn parse_int(&mut self) -> Result<TomlValue, String> {
        let start = self.pos;
        if matches!(self.peek(), Some(b'-' | b'+')) {
            self.pos += 1;
        }
        while let Some(b) = self.peek() {
            if b.is_ascii_hexdigit() || b == b'_' || b == b'x' || b == b'X' {
                self.pos += 1;
            } else {
                break;
            }
        }
        let raw = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| self.err("invalid integer"))?;
        let cleaned = raw.replace('_', "");
        let val = if let Some(hex) = cleaned.strip_prefix("0x").or_else(|| cleaned.strip_prefix("0X"))
        {
            i64::from_str_radix(hex, 16)
        } else {
            cleaned.parse::<i64>()
        }
        .map_err(|_| self.err(format!("invalid integer `{raw}`")))?;
        Ok(TomlValue::Int(val))
    }

    fn parse_array(&mut self) -> Result<TomlValue, String> {
        self.bump(); // '['
        let mut items = Vec::new();
        loop {
            self.skip_ws_and_comments();
            if self.peek() == Some(b']') {
                self.bump();
                return Ok(TomlValue::Array(items));
            }
            items.push(self.parse_value()?);
            self.skip_ws_and_comments();
            match self.peek() {
                Some(b',') => {
                    self.bump();
                }
                Some(b']') => {
                    self.bump();
                    return Ok(TomlValue::Array(items));
                }
                other => {
                    return Err(self.err(format!(
                        "expected ',' or ']' in array, found {:?}",
                        other.map(|b| b as char)
                    )));
                }
            }
        }
    }

    fn parse_inline_table(&mut self) -> Result<TomlValue, String> {
        self.bump(); // '{'
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.bump();
            return Ok(TomlValue::Table(map));
        }
        loop {
            self.skip_ws();
            let keys = self.parse_dotted_key()?;
            self.skip_ws();
            if self.bump() != Some(b'=') {
                return Err(self.err("expected '=' in inline table"));
            }
            let val = self.parse_value()?;
            insert_dotted(&mut map, &keys, val)?;
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.bump();
                    self.skip_ws();
                    if self.peek() == Some(b'}') {
                        self.bump();
                        return Ok(TomlValue::Table(map));
                    }
                }
                Some(b'}') => {
                    self.bump();
                    return Ok(TomlValue::Table(map));
                }
                other => {
                    return Err(self.err(format!(
                        "expected ',' or '}}' in inline table, found {:?}",
                        other.map(|b| b as char)
                    )));
                }
            }
        }
    }
}

fn insert_dotted(
    table: &mut BTreeMap<String, TomlValue>,
    keys: &[String],
    val: TomlValue,
) -> Result<(), String> {
    if keys.is_empty() {
        return Err("empty key path".to_string());
    }
    if keys.len() == 1 {
        if table.insert(keys[0].clone(), val).is_some() {
            return Err(format!("duplicate TOML key `{}`", keys[0]));
        }
        return Ok(());
    }
    let entry = table
        .entry(keys[0].clone())
        .or_insert_with(|| TomlValue::Table(BTreeMap::new()));
    let sub = entry
        .as_table_mut()
        .ok_or_else(|| format!("key `{}` is not a table", keys[0]))?;
    insert_dotted(sub, &keys[1..], val)
}

fn descend_table_mut<'a>(
    root: &'a mut BTreeMap<String, TomlValue>,
    path: &[String],
) -> Result<&'a mut BTreeMap<String, TomlValue>, String> {
    let mut cur = root;
    for seg in path {
        let entry = cur
            .entry(seg.clone())
            .or_insert_with(|| TomlValue::Table(BTreeMap::new()));
        match entry {
            TomlValue::Table(t) => cur = t,
            TomlValue::Array(arr) => {
                let last = arr
                    .last_mut()
                    .and_then(TomlValue::as_table_mut)
                    .ok_or_else(|| format!("array `{seg}` does not contain a table"))?;
                cur = last;
            }
            _ => return Err(format!("TOML path segment `{seg}` is not a table")),
        }
    }
    Ok(cur)
}

fn push_array_table(
    root: &mut BTreeMap<String, TomlValue>,
    path: &[String],
) -> Result<(), String> {
    if path.is_empty() {
        return Err("empty array-of-tables header".to_string());
    }
    let parent = descend_table_mut(root, &path[..path.len() - 1])?;
    let last_seg = &path[path.len() - 1];
    let entry = parent
        .entry(last_seg.clone())
        .or_insert_with(|| TomlValue::Array(Vec::new()));
    match entry {
        TomlValue::Array(arr) => {
            arr.push(TomlValue::Table(BTreeMap::new()));
            Ok(())
        }
        _ => Err(format!("TOML key `{last_seg}` is not an array of tables")),
    }
}

pub fn parse_toml(src: &str) -> Result<TomlValue, String> {
    let mut p = Parser::new(src);
    let mut root: BTreeMap<String, TomlValue> = BTreeMap::new();
    let mut current_path: Vec<String> = Vec::new();

    loop {
        p.skip_ws_and_comments();
        match p.peek() {
            None => break,
            Some(b'[') => {
                p.bump();
                let is_array = p.peek() == Some(b'[');
                if is_array {
                    p.bump();
                }
                let keys = p.parse_dotted_key()?;
                p.skip_ws();
                if p.bump() != Some(b']') {
                    return Err(p.err("expected ']' in table header"));
                }
                if is_array && p.bump() != Some(b']') {
                    return Err(p.err("expected ']]' in array-of-tables header"));
                }
                p.expect_eol_or_eof()?;
                if is_array {
                    push_array_table(&mut root, &keys)?;
                } else {
                    descend_table_mut(&mut root, &keys)?;
                }
                current_path = keys;
            }
            Some(_) => {
                let keys = p.parse_dotted_key()?;
                p.skip_ws();
                if p.bump() != Some(b'=') {
                    return Err(p.err("expected '=' after key"));
                }
                let val = p.parse_value()?;
                p.expect_eol_or_eof()?;
                let target = descend_table_mut(&mut root, &current_path)?;
                insert_dotted(target, &keys, val)?;
            }
        }
    }

    Ok(TomlValue::Table(root))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::common::detect_repo_root;

    #[test]
    fn test_parse_real_lakefile_toml() {
        let root = detect_repo_root(None).expect("repo root");
        let text = std::fs::read_to_string(root.join("lakefile.toml")).expect("read lakefile.toml");
        let doc = parse_toml(&text).expect("parse lakefile.toml");

        assert_eq!(doc.get_str("name"), Some("oss-proof"));
        let pins = doc.get_table("pins").expect("[pins]");
        assert_eq!(
            pins.get("clang-target").and_then(TomlValue::as_str),
            Some("x86_64-unknown-linux-gnu")
        );

        let upstream = doc.get_table("upstream").expect("[upstream]");
        assert_eq!(upstream.len(), 15);
        assert_eq!(
            upstream["zlib"].get_str("revision-policy"),
            Some("proved-pin")
        );

        let translation = doc.get_table("translation").expect("[translation]");
        assert_eq!(translation.len(), 15);
        assert_eq!(translation["openssl"].get_i64("shards"), Some(8));
        assert_eq!(translation["zlib"].get_bool("require-complete"), Some(true));

        // Inline table check
        let zlib_env = translation["zlib"]
            .get_table("environment")
            .expect("zlib environment inline table");
        assert_eq!(
            zlib_env.get("AR").and_then(TomlValue::as_str),
            Some("llvm-ar-18")
        );

        // Array of tables check
        let boots = translation["libunistring"]
            .get_array("bootstrap-checkouts")
            .expect("bootstrap-checkouts");
        assert_eq!(boots.len(), 1);
        assert_eq!(boots[0].get_str("directory"), Some("gnulib"));
        assert_eq!(boots[0].get_str("revision-policy"), Some("default-branch"));
    }
}
