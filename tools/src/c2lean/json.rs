//! Iterative RFC 8259 JSON parser and compact serializer using only Rust `std`.
//!
//! Object fields are stored in insertion order (`Vec<(String, JsonValue)>`) so that
//! Clang's `-ast-dump=json` field order (which determines stateful file tracking in
//! source locations) is preserved exactly.

use std::fmt::Write as _;

#[derive(Debug, Clone, PartialEq)]
pub enum JsonValue {
    Null,
    Bool(bool),
    Int(i64),
    UInt(u64),
    Float(f64),
    Str(String),
    Array(Vec<JsonValue>),
    Object(Vec<(String, JsonValue)>),
}

impl JsonValue {
    pub fn empty_object() -> Self {
        JsonValue::Object(Vec::new())
    }

    /// Matches Python truthiness for JSON AST nodes (`{}` / `[]` / `null` / `false` / `""` are falsy).
    pub fn is_truthy(&self) -> bool {
        match self {
            JsonValue::Null => false,
            JsonValue::Bool(b) => *b,
            JsonValue::Int(i) => *i != 0,
            JsonValue::UInt(u) => *u != 0,
            JsonValue::Float(f) => *f != 0.0,
            JsonValue::Str(s) => !s.is_empty(),
            JsonValue::Array(a) => !a.is_empty(),
            JsonValue::Object(o) => !o.is_empty(),
        }
    }

    pub fn as_str(&self) -> Option<&str> {
        match self {
            JsonValue::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            JsonValue::Bool(b) => Some(*b),
            _ => None,
        }
    }

    pub fn as_i64(&self) -> Option<i64> {
        match self {
            JsonValue::Int(i) => Some(*i),
            JsonValue::UInt(u) => i64::try_from(*u).ok(),
            _ => None,
        }
    }

    pub fn as_usize(&self) -> Option<usize> {
        match self {
            JsonValue::Int(i) if *i >= 0 => usize::try_from(*i).ok(),
            JsonValue::UInt(u) => usize::try_from(*u).ok(),
            _ => None,
        }
    }

    pub fn as_array(&self) -> Option<&[JsonValue]> {
        match self {
            JsonValue::Array(a) => Some(a.as_slice()),
            _ => None,
        }
    }

    pub fn as_array_mut(&mut self) -> Option<&mut Vec<JsonValue>> {
        match self {
            JsonValue::Array(a) => Some(a),
            _ => None,
        }
    }

    pub fn as_object(&self) -> Option<&[(String, JsonValue)]> {
        match self {
            JsonValue::Object(o) => Some(o.as_slice()),
            _ => None,
        }
    }

    pub fn get(&self, key: &str) -> Option<&JsonValue> {
        let entries = self.as_object()?;
        // In RFC 8259 duplicate keys last-wins; Clang AST never duplicates keys,
        // and scanning backwards matches Python dict semantics if duplicates ever occur.
        for (k, v) in entries.iter().rev() {
            if k == key {
                return Some(v);
            }
        }
        None
    }

    pub fn get_str(&self, key: &str) -> Option<&str> {
        self.get(key)?.as_str()
    }

    pub fn get_bool(&self, key: &str) -> Option<bool> {
        self.get(key)?.as_bool()
    }

    pub fn get_i64(&self, key: &str) -> Option<i64> {
        self.get(key)?.as_i64()
    }

    pub fn get_usize(&self, key: &str) -> Option<usize> {
        self.get(key)?.as_usize()
    }

    pub fn get_array(&self, key: &str) -> Option<&[JsonValue]> {
        self.get(key)?.as_array()
    }

    pub fn set_field(&mut self, key: &str, value: JsonValue) {
        if let JsonValue::Object(entries) = self {
            for (k, v) in entries.iter_mut() {
                if k == key {
                    *v = value;
                    return;
                }
            }
            entries.push((key.to_string(), value));
        }
    }

    pub fn to_compact_string(&self) -> String {
        let mut out = String::new();
        write_compact(self, &mut out);
        out
    }
}

pub fn quote_json_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    write_json_string(s, &mut out);
    out
}

pub fn write_json_string(s: &str, out: &mut String) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\x08' => out.push_str("\\b"),
            '\x0c' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn write_compact(val: &JsonValue, out: &mut String) {
    match val {
        JsonValue::Null => out.push_str("null"),
        JsonValue::Bool(true) => out.push_str("true"),
        JsonValue::Bool(false) => out.push_str("false"),
        JsonValue::Int(i) => {
            let _ = write!(out, "{i}");
        }
        JsonValue::UInt(u) => {
            let _ = write!(out, "{u}");
        }
        JsonValue::Float(f) => {
            if f.is_finite() {
                let _ = write!(out, "{f}");
            } else {
                out.push_str("null");
            }
        }
        JsonValue::Str(s) => write_json_string(s, out),
        JsonValue::Array(items) => {
            out.push('[');
            for (i, item) in items.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                write_compact(item, out);
            }
            out.push(']');
        }
        JsonValue::Object(entries) => {
            out.push('{');
            for (i, (k, v)) in entries.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                write_json_string(k, out);
                out.push_str(": ");
                write_compact(v, out);
            }
            out.push('}');
        }
    }
}

enum Container {
    Array(Vec<JsonValue>),
    Object {
        entries: Vec<(String, JsonValue)>,
        pending_key: Option<String>,
    },
}

pub fn parse_bytes(bytes: &[u8]) -> Result<JsonValue, String> {
    let mut pos: usize = 0;
    let mut stack: Vec<Container> = Vec::new();
    let mut expect_value = true;
    let mut root: Option<JsonValue> = None;

    loop {
        skip_ws(bytes, &mut pos);
        if expect_value {
            let b = *bytes
                .get(pos)
                .ok_or_else(|| format!("JSON unexpected EOF at byte {pos}"))?;
            match b {
                b'{' => {
                    pos += 1;
                    skip_ws(bytes, &mut pos);
                    if bytes.get(pos) == Some(&b'}') {
                        pos += 1;
                        let val = JsonValue::Object(Vec::new());
                        if finish_value(val, &mut stack, &mut root, &mut expect_value)? {
                            break;
                        }
                    } else {
                        let key = parse_string(bytes, &mut pos)?;
                        skip_ws(bytes, &mut pos);
                        if bytes.get(pos) != Some(&b':') {
                            return Err(format!("JSON expected ':' after key at byte {pos}"));
                        }
                        pos += 1;
                        stack.push(Container::Object {
                            entries: Vec::new(),
                            pending_key: Some(key),
                        });
                        expect_value = true;
                    }
                }
                b'[' => {
                    pos += 1;
                    skip_ws(bytes, &mut pos);
                    if bytes.get(pos) == Some(&b']') {
                        pos += 1;
                        let val = JsonValue::Array(Vec::new());
                        if finish_value(val, &mut stack, &mut root, &mut expect_value)? {
                            break;
                        }
                    } else {
                        stack.push(Container::Array(Vec::new()));
                        expect_value = true;
                    }
                }
                b'"' => {
                    let s = parse_string(bytes, &mut pos)?;
                    if finish_value(JsonValue::Str(s), &mut stack, &mut root, &mut expect_value)? {
                        break;
                    }
                }
                b't' => {
                    expect_literal(bytes, &mut pos, b"true")?;
                    if finish_value(JsonValue::Bool(true), &mut stack, &mut root, &mut expect_value)?
                    {
                        break;
                    }
                }
                b'f' => {
                    expect_literal(bytes, &mut pos, b"false")?;
                    if finish_value(
                        JsonValue::Bool(false),
                        &mut stack,
                        &mut root,
                        &mut expect_value,
                    )? {
                        break;
                    }
                }
                b'n' => {
                    expect_literal(bytes, &mut pos, b"null")?;
                    if finish_value(JsonValue::Null, &mut stack, &mut root, &mut expect_value)? {
                        break;
                    }
                }
                b'-' | b'0'..=b'9' => {
                    let num = parse_number(bytes, &mut pos)?;
                    if finish_value(num, &mut stack, &mut root, &mut expect_value)? {
                        break;
                    }
                }
                c => {
                    return Err(format!(
                        "JSON unexpected character '{}' (0x{:02x}) at byte {pos}",
                        c as char, c
                    ));
                }
            }
        } else {
            let top = stack
                .last_mut()
                .ok_or_else(|| format!("JSON internal parser state error at byte {pos}"))?;
            let b = *bytes
                .get(pos)
                .ok_or_else(|| format!("JSON unexpected EOF inside container at byte {pos}"))?;
            match top {
                Container::Array(_) => match b {
                    b',' => {
                        pos += 1;
                        expect_value = true;
                    }
                    b']' => {
                        pos += 1;
                        let val = match stack.pop() {
                            Some(Container::Array(v)) => JsonValue::Array(v),
                            _ => unreachable!(),
                        };
                        if finish_value(val, &mut stack, &mut root, &mut expect_value)? {
                            break;
                        }
                    }
                    c => {
                        return Err(format!(
                            "JSON expected ',' or ']' in array, found '{}' at byte {pos}",
                            c as char
                        ));
                    }
                },
                Container::Object { pending_key, .. } => match b {
                    b',' => {
                        pos += 1;
                        skip_ws(bytes, &mut pos);
                        let key = parse_string(bytes, &mut pos)?;
                        skip_ws(bytes, &mut pos);
                        if bytes.get(pos) != Some(&b':') {
                            return Err(format!("JSON expected ':' after key at byte {pos}"));
                        }
                        pos += 1;
                        *pending_key = Some(key);
                        expect_value = true;
                    }
                    b'}' => {
                        pos += 1;
                        let val = match stack.pop() {
                            Some(Container::Object { entries, .. }) => JsonValue::Object(entries),
                            _ => unreachable!(),
                        };
                        if finish_value(val, &mut stack, &mut root, &mut expect_value)? {
                            break;
                        }
                    }
                    c => {
                        return Err(format!(
                            "JSON expected ',' or '}}' in object, found '{}' at byte {pos}",
                            c as char
                        ));
                    }
                },
            }
        }
    }

    skip_ws(bytes, &mut pos);
    if pos < bytes.len() {
        return Err(format!("JSON trailing data at byte {pos}"));
    }
    root.ok_or_else(|| "JSON empty input".to_string())
}

#[allow(dead_code)]
pub fn parse_str(input: &str) -> Result<JsonValue, String> {
    parse_bytes(input.as_bytes())
}

fn finish_value(
    val: JsonValue,
    stack: &mut Vec<Container>,
    root: &mut Option<JsonValue>,
    expect_value: &mut bool,
) -> Result<bool, String> {
    match stack.last_mut() {
        None => {
            *root = Some(val);
            Ok(true)
        }
        Some(Container::Array(items)) => {
            items.push(val);
            *expect_value = false;
            Ok(false)
        }
        Some(Container::Object {
            entries,
            pending_key,
        }) => {
            let key = pending_key
                .take()
                .ok_or_else(|| "JSON missing object key".to_string())?;
            entries.push((key, val));
            *expect_value = false;
            Ok(false)
        }
    }
}

#[inline]
fn skip_ws(bytes: &[u8], pos: &mut usize) {
    while let Some(&b) = bytes.get(*pos) {
        if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
            *pos += 1;
        } else {
            break;
        }
    }
}

fn expect_literal(bytes: &[u8], pos: &mut usize, lit: &[u8]) -> Result<(), String> {
    if bytes[*pos..].starts_with(lit) {
        *pos += lit.len();
        Ok(())
    } else {
        Err(format!("JSON invalid literal at byte {}", *pos))
    }
}

fn parse_string(bytes: &[u8], pos: &mut usize) -> Result<String, String> {
    if bytes.get(*pos) != Some(&b'"') {
        return Err(format!("JSON expected '\"' at byte {}", *pos));
    }
    *pos += 1;
    let start = *pos;
    // Fast path: scan until '"' or '\\' or control byte.
    while let Some(&b) = bytes.get(*pos) {
        if b == b'"' {
            let s = std::str::from_utf8(&bytes[start..*pos])
                .map_err(|e| format!("JSON invalid UTF-8 string: {e}"))?
                .to_string();
            *pos += 1;
            return Ok(s);
        }
        if b == b'\\' || b < 0x20 {
            break;
        }
        *pos += 1;
    }

    // Slow path: string contains escape sequences.
    let mut out = String::new();
    let prefix = std::str::from_utf8(&bytes[start..*pos])
        .map_err(|e| format!("JSON invalid UTF-8 string: {e}"))?;
    out.push_str(prefix);

    loop {
        let b = *bytes
            .get(*pos)
            .ok_or_else(|| format!("JSON unterminated string at byte {}", *pos))?;
        match b {
            b'"' => {
                *pos += 1;
                return Ok(out);
            }
            b'\\' => {
                *pos += 1;
                let esc = *bytes
                    .get(*pos)
                    .ok_or_else(|| format!("JSON unterminated escape at byte {}", *pos))?;
                *pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\x08'),
                    b'f' => out.push('\x0c'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let code = parse_hex4(bytes, pos)?;
                        if (0xD800..=0xDBFF).contains(&code) {
                            if bytes.get(*pos..*pos + 2) == Some(b"\\u") {
                                *pos += 2;
                                let low = parse_hex4(bytes, pos)?;
                                if (0xDC00..=0xDFFF).contains(&low) {
                                    let cp = 0x10000
                                        + (((code as u32 - 0xD800) << 10)
                                            | (low as u32 - 0xDC00));
                                    if let Some(ch) = char::from_u32(cp) {
                                        out.push(ch);
                                        continue;
                                    }
                                }
                            }
                            return Err(format!("JSON invalid UTF-16 surrogate at byte {}", *pos));
                        }
                        let ch = char::from_u32(code as u32).ok_or_else(|| {
                            format!("JSON invalid unicode escape \\u{code:04x}")
                        })?;
                        out.push(ch);
                    }
                    other => {
                        return Err(format!(
                            "JSON invalid escape '\\{}' at byte {}",
                            other as char, *pos
                        ));
                    }
                }
            }
            c if c < 0x20 => {
                return Err(format!(
                    "JSON unescaped control byte 0x{c:02x} at byte {}",
                    *pos
                ));
            }
            _ => {
                let seg_start = *pos;
                *pos += 1;
                while let Some(&nb) = bytes.get(*pos) {
                    if nb == b'"' || nb == b'\\' || nb < 0x20 {
                        break;
                    }
                    *pos += 1;
                }
                let seg = std::str::from_utf8(&bytes[seg_start..*pos])
                    .map_err(|e| format!("JSON invalid UTF-8 string: {e}"))?;
                out.push_str(seg);
            }
        }
    }
}

fn parse_hex4(bytes: &[u8], pos: &mut usize) -> Result<u16, String> {
    if *pos + 4 > bytes.len() {
        return Err(format!("JSON truncated \\u escape at byte {}", *pos));
    }
    let mut val: u16 = 0;
    for _ in 0..4 {
        let b = bytes[*pos];
        *pos += 1;
        let digit = match b {
            b'0'..=b'9' => (b - b'0') as u16,
            b'a'..=b'f' => (b - b'a' + 10) as u16,
            b'A'..=b'F' => (b - b'A' + 10) as u16,
            _ => {
                return Err(format!(
                    "JSON invalid hex digit '{}' at byte {}",
                    b as char, *pos
                ));
            }
        };
        val = (val << 4) | digit;
    }
    Ok(val)
}

fn parse_number(bytes: &[u8], pos: &mut usize) -> Result<JsonValue, String> {
    let start = *pos;
    let neg = bytes.get(*pos) == Some(&b'-');
    if neg {
        *pos += 1;
    }
    match bytes.get(*pos) {
        Some(b'0') => *pos += 1,
        Some(b'1'..=b'9') => {
            *pos += 1;
            while matches!(bytes.get(*pos), Some(b'0'..=b'9')) {
                *pos += 1;
            }
        }
        _ => return Err(format!("JSON invalid number at byte {}", *pos)),
    }
    let mut is_float = false;
    if bytes.get(*pos) == Some(&b'.') {
        is_float = true;
        *pos += 1;
        if !matches!(bytes.get(*pos), Some(b'0'..=b'9')) {
            return Err(format!("JSON invalid fractional number at byte {}", *pos));
        }
        while matches!(bytes.get(*pos), Some(b'0'..=b'9')) {
            *pos += 1;
        }
    }
    if matches!(bytes.get(*pos), Some(b'e' | b'E')) {
        is_float = true;
        *pos += 1;
        if matches!(bytes.get(*pos), Some(b'+' | b'-')) {
            *pos += 1;
        }
        if !matches!(bytes.get(*pos), Some(b'0'..=b'9')) {
            return Err(format!("JSON invalid exponent at byte {}", *pos));
        }
        while matches!(bytes.get(*pos), Some(b'0'..=b'9')) {
            *pos += 1;
        }
    }
    let text = std::str::from_utf8(&bytes[start..*pos]).map_err(|e| e.to_string())?;
    if is_float {
        let f: f64 = text
            .parse()
            .map_err(|e| format!("JSON invalid float '{text}': {e}"))?;
        Ok(JsonValue::Float(f))
    } else if !neg {
        if let Ok(i) = text.parse::<i64>() {
            Ok(JsonValue::Int(i))
        } else if let Ok(u) = text.parse::<u64>() {
            Ok(JsonValue::UInt(u))
        } else {
            let f: f64 = text
                .parse()
                .map_err(|e| format!("JSON invalid number '{text}': {e}"))?;
            Ok(JsonValue::Float(f))
        }
    } else if let Ok(i) = text.parse::<i64>() {
        Ok(JsonValue::Int(i))
    } else {
        let f: f64 = text
            .parse()
            .map_err(|e| format!("JSON invalid number '{text}': {e}"))?;
        Ok(JsonValue::Float(f))
    }
}
