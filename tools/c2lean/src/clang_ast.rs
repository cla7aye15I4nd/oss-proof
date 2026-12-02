//! Clang AST invocation, streaming JSON loader, constant initializer folding,
//! text-dump metadata extraction, source spellings, and `offsetof` recovery.

use std::collections::{HashMap, HashSet};
use std::fs;
use std::io::{BufRead, BufReader};
use std::process::{Command, Stdio};

use crate::json::{self, JsonValue};
use crate::types::{collapse_ws, is_word_byte};

pub const BIG_DECL_BYTES: usize = 32 * 1024 * 1024;

/// Replay Clang's stateful file tracking in dump order.
pub fn track_files(node: &JsonValue, state: &mut Option<String>) {
    match node {
        JsonValue::Array(items) => {
            for c in items {
                track_files(c, state);
            }
        }
        JsonValue::Object(entries) => {
            for (k, v) in entries {
                match k.as_str() {
                    "spellingLoc" | "expansionLoc" | "begin" | "end" | "loc" | "range" => {
                        track_files(v, state);
                    }
                    "file" => {
                        if let Some(s) = v.as_str() {
                            *state = Some(s.to_string());
                        }
                    }
                    "includedFrom" => {}
                    _ => {
                        if matches!(v, JsonValue::Object(_) | JsonValue::Array(_)) {
                            track_files(v, state);
                        }
                    }
                }
            }
        }
        _ => {}
    }
}

/// Pair top-level declarations with the file at their declaration location.
pub fn declarations_with_sources(ast: &JsonValue) -> Vec<(&JsonValue, Option<String>)> {
    let mut state: Option<String> = None;
    let mut out = Vec::new();
    let Some(inner) = ast.get_array("inner") else {
        return out;
    };
    for decl in inner {
        if let Some(loc) = decl.get("loc") {
            track_files(loc, &mut state);
        }
        let source = state.clone();
        if let Some(entries) = decl.as_object() {
            for (k, v) in entries {
                if k == "loc" {
                    continue;
                }
                match k.as_str() {
                    "spellingLoc" | "expansionLoc" | "begin" | "end" | "range" => {
                        track_files(v, &mut state);
                    }
                    "file" => {
                        if let Some(s) = v.as_str() {
                            state = Some(s.to_string());
                        }
                    }
                    "includedFrom" => {}
                    _ => {
                        if matches!(v, JsonValue::Object(_) | JsonValue::Array(_)) {
                            track_files(v, &mut state);
                        }
                    }
                }
            }
        }
        out.push((decl, source));
    }
    out
}

fn int_type_info(node: &JsonValue) -> Option<(u32, bool)> {
    let ty = node.get("type")?;
    let q = ty
        .get_str("desugaredQualType")
        .filter(|s| !s.is_empty())
        .or_else(|| ty.get_str("qualType"))
        .unwrap_or("");
    let cleaned: String = q
        .split_whitespace()
        .filter(|&w| w != "const" && w != "volatile")
        .collect::<Vec<_>>()
        .join(" ");
    match cleaned.as_str() {
        "char" | "signed char" => Some((8, true)),
        "unsigned char" => Some((8, false)),
        "short" => Some((16, true)),
        "unsigned short" => Some((16, false)),
        "int" => Some((32, true)),
        "unsigned int" => Some((32, false)),
        "long" | "long long" => Some((64, true)),
        "unsigned long" | "unsigned long long" => Some((64, false)),
        _ => None,
    }
}

#[inline]
fn wrap_int(v: i128, bits: u32, signed: bool) -> i128 {
    let mask: u128 = (1u128 << bits) - 1;
    let u = (v as u128) & mask;
    if signed && ((u >> (bits - 1)) & 1) != 0 {
        (u as i128) - (1i128 << bits)
    } else {
        u as i128
    }
}

fn parse_node_int_value(val: &JsonValue) -> Option<i128> {
    match val {
        JsonValue::Int(i) => Some(*i as i128),
        JsonValue::UInt(u) => Some(*u as i128),
        JsonValue::Str(s) => s.trim().parse::<i128>().ok(),
        _ => None,
    }
}

/// Evaluate an integer constant expression in which Clang made every conversion explicit,
/// or `None` when it uses something outside plain integer arithmetic.
pub fn const_int(node: &JsonValue) -> Option<i128> {
    let (bits, signed) = int_type_info(node)?;
    let k = node.get_str("kind").unwrap_or("");
    let inner = node.get_array("inner").unwrap_or(&[]);

    if matches!(k, "IntegerLiteral" | "CharacterLiteral")
        || (k == "ConstantExpr" && node.get("value").is_some())
    {
        let raw = parse_node_int_value(node.get("value")?)?;
        return Some(wrap_int(raw, bits, signed));
    }
    if matches!(k, "ParenExpr" | "ConstantExpr") && inner.len() == 1 {
        return const_int(&inner[0]);
    }
    if matches!(k, "ImplicitCastExpr" | "CStyleCastExpr")
        && inner.len() == 1
        && matches!(node.get_str("castKind"), Some("IntegralCast" | "NoOp"))
    {
        let v = const_int(&inner[0])?;
        return Some(wrap_int(v, bits, signed));
    }
    if k == "UnaryOperator" && inner.len() == 1 {
        let op = node.get_str("opcode").unwrap_or("");
        if matches!(op, "-" | "~" | "+" | "!") {
            let v = const_int(&inner[0])?;
            let res = match op {
                "-" => -v,
                "~" => !v,
                "+" => v,
                "!" => i128::from(v == 0),
                _ => unreachable!(),
            };
            return Some(wrap_int(res, bits, signed));
        }
    }
    if k == "BinaryOperator" && inner.len() == 2 {
        let x = const_int(&inner[0])?;
        let y = const_int(&inner[1])?;
        let op = node.get_str("opcode").unwrap_or("");
        if matches!(op, "/" | "%") {
            if y == 0 {
                return None;
            }
            // Rust integer division truncates toward zero, matching C99.
            let q = x / y;
            let res = if op == "/" { q } else { x - q * y };
            return Some(wrap_int(res, bits, signed));
        }
        if matches!(op, "<<" | ">>") && !(0 <= y && y < bits as i128) {
            return None;
        }
        let res = match op {
            "+" => x.wrapping_add(y),
            "-" => x.wrapping_sub(y),
            "*" => x.wrapping_mul(y),
            "&" => x & y,
            "|" => x | y,
            "^" => x ^ y,
            "<<" => ((x as u128).wrapping_shl(y as u32)) as i128,
            ">>" => x >> (y as u32),
            "==" => i128::from(x == y),
            "!=" => i128::from(x != y),
            "<" => i128::from(x < y),
            ">" => i128::from(x > y),
            "<=" => i128::from(x <= y),
            ">=" => i128::from(x >= y),
            "&&" => i128::from(x != 0 && y != 0),
            "||" => i128::from(x != 0 || y != 0),
            _ => return None,
        };
        return Some(wrap_int(res, bits, signed));
    }
    if k == "ConditionalOperator" && inner.len() == 3 {
        let c = const_int(&inner[0])?;
        let t = const_int(&inner[1])?;
        let e = const_int(&inner[2])?;
        return Some(wrap_int(if c != 0 { t } else { e }, bits, signed));
    }
    None
}

fn node_count(node: &JsonValue, cap: usize) -> usize {
    let mut n = 1;
    if let Some(inner) = node.get_array("inner") {
        for c in inner {
            if n >= cap {
                break;
            }
            n += node_count(c, cap - n);
        }
    }
    n
}

/// Replace long integer constant scalar initializers inside `InitListExpr` with their values.
pub fn fold_initialisers(node: &mut JsonValue, notes: &mut usize) {
    match node {
        JsonValue::Array(items) => {
            for c in items {
                fold_initialisers(c, notes);
            }
        }
        JsonValue::Object(entries) => {
            let is_init_list = entries
                .iter()
                .any(|(k, v)| k == "kind" && v.as_str() == Some("InitListExpr"));
            if is_init_list {
                for (k, v) in entries.iter_mut() {
                    if k == "inner" || k == "array_filler" {
                        if let Some(items) = v.as_array_mut() {
                            for item in items.iter_mut() {
                                let ck = item.get_str("kind").unwrap_or("");
                                if ck != "InitListExpr"
                                    && ck != "ImplicitValueInitExpr"
                                    && node_count(item, 17) > 16
                                {
                                    if let Some(val) = const_int(item) {
                                        let id_val = item
                                            .get("id")
                                            .cloned()
                                            .unwrap_or(JsonValue::Null);
                                        let qt = item
                                            .get("type")
                                            .and_then(|t| {
                                                t.get_str("desugaredQualType")
                                                    .filter(|s| !s.is_empty())
                                                    .or_else(|| t.get_str("qualType"))
                                            })
                                            .map(|s| JsonValue::Str(s.to_string()))
                                            .unwrap_or(JsonValue::Null);
                                        *item = JsonValue::Object(vec![
                                            ("id".to_string(), id_val),
                                            (
                                                "kind".to_string(),
                                                JsonValue::Str("IntegerLiteral".to_string()),
                                            ),
                                            (
                                                "valueCategory".to_string(),
                                                JsonValue::Str("prvalue".to_string()),
                                            ),
                                            (
                                                "type".to_string(),
                                                JsonValue::Object(vec![("qualType".to_string(), qt)]),
                                            ),
                                            ("value".to_string(), JsonValue::Str(val.to_string())),
                                        ]);
                                        *notes += 1;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            for (_, v) in entries.iter_mut() {
                if matches!(v, JsonValue::Object(_) | JsonValue::Array(_)) {
                    fold_initialisers(v, notes);
                }
            }
        }
        _ => {}
    }
}

/// Stream Clang's `-ast-dump=json` one top-level declaration at a time.
pub fn load_ast(clang: &str, extra: &[String], c_file: &str) -> Result<JsonValue, String> {
    let mut child = Command::new(clang)
        .args(["-Xclang", "-ast-dump=json", "-fsyntax-only"])
        .args(extra)
        .args(["-fno-color-diagnostics", c_file])
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()
        .map_err(|e| format!("failed to launch clang for JSON AST dump: {e}"))?;

    let stdout = child
        .stdout
        .take()
        .ok_or_else(|| "failed to capture clang JSON AST stdout".to_string())?;
    let mut reader = BufReader::with_capacity(256 * 1024, stdout);
    let ast_res = load_ast_from_reader(&mut reader);
    let status = child
        .wait()
        .map_err(|e| format!("failed to wait for clang JSON AST dump: {e}"))?;
    if !status.success() {
        return Err(format!(
            "clang -ast-dump=json failed with exit status {}",
            status.code().unwrap_or(1)
        ));
    }
    ast_res
}

pub fn load_ast_from_reader<R: BufRead>(reader: &mut R) -> Result<JsonValue, String> {
    let mut head: Vec<u8> = Vec::new();
    let mut decls: Vec<JsonValue> = Vec::new();
    let mut cur: Option<Vec<u8>> = None;
    let mut cur_lines: usize = 0;
    let mut cur_size: usize = 0;
    let mut in_inner = false;
    let mut skip_indent: Option<usize> = None;
    let mut skip_file: Option<Vec<u8>> = None;
    let mut folded: usize = 0;
    let mut is_var = false;

    let mut line = Vec::new();
    loop {
        line.clear();
        let n = reader
            .read_until(b'\n', &mut line)
            .map_err(|e| format!("error reading clang JSON AST: {e}"))?;
        if n == 0 {
            break;
        }
        let body = if line.ends_with(b"\n") {
            &line[..line.len() - 1]
        } else {
            &line[..]
        };

        if cur.is_none() {
            if !in_inner {
                head.extend_from_slice(&line);
                if body == b"  \"inner\": [" {
                    in_inner = true;
                }
            } else if body == b"    {" {
                let mut v = Vec::with_capacity(4096);
                v.extend_from_slice(&line);
                cur = Some(v);
                cur_lines = 1;
                cur_size = line.len();
                is_var = false;
            }
            continue;
        }

        if let Some(si) = skip_indent {
            let trimmed = trim_start_bytes(body);
            if let Some(after) = trimmed.strip_prefix(b"\"file\": ") {
                let f = after.strip_suffix(b",").unwrap_or(after);
                skip_file = Some(f.to_vec());
            }
            let indent = body.len() - trimmed.len();
            if indent == si && (trimmed == b"}" || trimmed == b"},") {
                let buf = cur.as_mut().unwrap();
                for _ in 0..si {
                    buf.push(b' ');
                }
                buf.extend_from_slice(b"\"range\": ");
                if let Some(ref sf) = skip_file {
                    buf.extend_from_slice(b"{\"begin\": {\"file\": ");
                    buf.extend_from_slice(sf);
                    buf.extend_from_slice(b"}}");
                } else {
                    buf.extend_from_slice(b"{}");
                }
                buf.extend_from_slice(&trimmed[1..]);
                buf.push(b'\n');
                skip_indent = None;
            }
            continue;
        }

        cur_size += line.len();
        cur_lines += 1;
        if cur_lines == 2 {
            is_var = trim_bytes(body) == b"\"kind\": \"VarDecl\",";
        }
        if cur_size > BIG_DECL_BYTES && is_var {
            let trimmed = trim_start_bytes(body);
            if trimmed == b"\"range\": {" || trimmed == b"\"loc\": {" {
                skip_indent = Some(body.len() - trimmed.len());
                skip_file = None;
                continue;
            }
        }
        cur.as_mut().unwrap().extend_from_slice(&line);
        if body == b"    }" || body == b"    }," {
            let raw = cur.take().unwrap();
            let trimmed = trim_end_bytes(&raw);
            let trimmed = trimmed.strip_suffix(b",").unwrap_or(trimmed);
            let mut d = json::parse_bytes(trimmed)?;
            if cur_size > BIG_DECL_BYTES && is_var {
                fold_initialisers(&mut d, &mut folded);
            }
            decls.push(d);
        }
    }

    if in_inner {
        head.extend_from_slice(b"]}");
    }
    let mut ast = json::parse_bytes(&head)?;
    ast.set_field("inner", JsonValue::Array(decls));
    if folded > 0 {
        eprintln!("note: {folded} constant initialisers written as their values");
    }
    Ok(ast)
}

fn trim_start_bytes(b: &[u8]) -> &[u8] {
    let mut i = 0;
    while i < b.len() && b[i].is_ascii_whitespace() {
        i += 1;
    }
    &b[i..]
}

fn trim_end_bytes(b: &[u8]) -> &[u8] {
    let mut end = b.len();
    while end > 0 && b[end - 1].is_ascii_whitespace() {
        end -= 1;
    }
    &b[..end]
}

fn trim_bytes(b: &[u8]) -> &[u8] {
    trim_end_bytes(trim_start_bytes(b))
}

#[derive(Default)]
pub struct TextAstMetadata {
    pub visibility: HashMap<String, String>,
    pub attr_args: HashMap<String, String>,
    pub atomic_ops: HashMap<String, String>,
}

/// Stream Clang's text `-ast-dump` line-by-line to recover visibility values,
/// attribute arguments, and atomic builtin op names without loading the entire text dump into RAM.
pub fn extract_text_ast_metadata(
    clang: &str,
    extra: &[String],
    c_file: &str,
    ast: &JsonValue,
) -> Result<TextAstMetadata, String> {
    let mut child = Command::new(clang)
        .args(["-Xclang", "-ast-dump", "-fsyntax-only"])
        .args(extra)
        .args(["-fno-color-diagnostics", c_file])
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .map_err(|e| format!("failed to launch clang for text AST dump: {e}"))?;
    let stdout = child
        .stdout
        .take()
        .ok_or_else(|| "failed to capture clang text AST stdout".to_string())?;
    let mut reader = BufReader::with_capacity(256 * 1024, stdout);
    let meta = parse_text_ast_from_reader(&mut reader, ast)?;
    let _ = child.wait();
    Ok(meta)
}

pub fn parse_text_ast_from_reader<R: BufRead>(
    reader: &mut R,
    ast: &JsonValue,
) -> Result<TextAstMetadata, String> {
    let mut vis_vals: Vec<String> = Vec::new();
    let mut txt_attrs: HashMap<String, Vec<String>> = HashMap::new();
    let mut atomic_names: Vec<String> = Vec::new();

    let mut line_buf = Vec::new();
    loop {
        line_buf.clear();
        let n = reader
            .read_until(b'\n', &mut line_buf)
            .map_err(|e| format!("error reading text AST dump: {e}"))?;
        if n == 0 {
            break;
        }
        if line_buf.ends_with(b"\n") {
            line_buf.pop();
        }
        if line_buf.ends_with(b"\r") {
            line_buf.pop();
        }
        let line = String::from_utf8_lossy(&line_buf);

        if line.contains("VisibilityAttr") {
            extract_visibility_on_line(&line, &mut vis_vals);
        }
        if line.contains("Attr 0x") {
            extract_attr_args_on_line(&line, &mut txt_attrs);
        }
        if line.contains("AtomicExpr 0x") {
            extract_atomic_on_line(&line, &mut atomic_names);
        }
    }

    let mut vis_ids: Vec<String> = Vec::new();
    collect_visibility_ids(ast, &mut vis_ids);
    if vis_ids.len() != vis_vals.len() {
        return Err(format!(
            "visibility attributes: {} in the JSON dump, {} in the text dump",
            vis_ids.len(),
            vis_vals.len()
        ));
    }
    let visibility: HashMap<String, String> = vis_ids.into_iter().zip(vis_vals).collect();

    let mut json_attrs: HashMap<String, Vec<String>> = HashMap::new();
    collect_attr_ids(ast, &mut json_attrs);
    let mut attr_args: HashMap<String, String> = HashMap::new();
    for (k, idl) in json_attrs {
        if let Some(tl) = txt_attrs.get(&k) {
            if tl.len() == idl.len() {
                for (id, arg) in idl.into_iter().zip(tl.iter()) {
                    attr_args.insert(id, arg.clone());
                }
            }
        }
    }

    let mut atomic_ids: Vec<String> = Vec::new();
    collect_atomic_ids(ast, &mut atomic_ids);
    let atomic_ops: HashMap<String, String> = if atomic_ids.len() == atomic_names.len() {
        atomic_ids.into_iter().zip(atomic_names).collect()
    } else {
        HashMap::new()
    };

    Ok(TextAstMetadata {
        visibility,
        attr_args,
        atomic_ops,
    })
}

fn skip_hex_addr(bytes: &[u8], pos: usize) -> Option<usize> {
    if !bytes[pos..].starts_with(b"0x") {
        return None;
    }
    let mut p = pos + 2;
    let start = p;
    while p < bytes.len() && matches!(bytes[p], b'0'..=b'9' | b'a'..=b'f') {
        p += 1;
    }
    if p > start {
        Some(p)
    } else {
        None
    }
}

/// Match `\bVisibilityAttr 0x[0-9a-f]+ .*?(Hidden|Default|Protected)\b` on a single line.
fn extract_visibility_on_line(line: &str, out: &mut Vec<String>) {
    let bytes = line.as_bytes();
    let needle = b"VisibilityAttr ";
    let mut i = 0;
    while i + needle.len() <= bytes.len() {
        if &bytes[i..i + needle.len()] == needle && (i == 0 || !is_word_byte(bytes[i - 1])) {
            if let Some(after_hex) = skip_hex_addr(bytes, i + needle.len()) {
                if bytes.get(after_hex) == Some(&b' ') {
                    let rest = &line[after_hex + 1..];
                    if let Some((end_off, val)) = find_first_visibility_word(rest) {
                        out.push(val.to_string());
                        i = after_hex + 1 + end_off;
                        continue;
                    }
                }
            }
        }
        i += 1;
    }
}

fn find_first_visibility_word(s: &str) -> Option<(usize, &str)> {
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if is_word_byte(bytes[i]) {
            let start = i;
            while i < bytes.len() && is_word_byte(bytes[i]) {
                i += 1;
            }
            let word = &s[start..i];
            if matches!(word, "Hidden" | "Default" | "Protected") {
                return Some((i, word));
            }
        } else {
            i += 1;
        }
    }
    None
}

/// Match `(\w+Attr) 0x[0-9a-f]+ <.*>(.*)$` on a single line.
fn extract_attr_args_on_line(line: &str, out: &mut HashMap<String, Vec<String>>) {
    let bytes = line.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if is_word_byte(bytes[i]) {
            let start = i;
            while i < bytes.len() && is_word_byte(bytes[i]) {
                i += 1;
            }
            let word = &line[start..i];
            if word.ends_with("Attr") && word.len() > 4 && bytes.get(i) == Some(&b' ') {
                if let Some(after_hex) = skip_hex_addr(bytes, i + 1) {
                    if bytes[after_hex..].starts_with(b" <") {
                        // Greedy `<.*>` matches up to the last `>` on the line.
                        if let Some(last_gt) = line[after_hex + 2..].rfind('>') {
                            let arg_start = after_hex + 2 + last_gt + 1;
                            let arg = line[arg_start..].trim().to_string();
                            out.entry(word.to_string()).or_default().push(arg);
                            return;
                        }
                    }
                }
            }
        } else {
            i += 1;
        }
    }
}

/// Match `AtomicExpr 0x[0-9a-f]+ <[^>]*> '[^']*'(?::'[^']*')? (\w+)` on a single line.
fn extract_atomic_on_line(line: &str, out: &mut Vec<String>) {
    let bytes = line.as_bytes();
    let needle = b"AtomicExpr ";
    let mut i = 0;
    while i + needle.len() <= bytes.len() {
        if &bytes[i..i + needle.len()] == needle {
            if let Some(mut p) = skip_hex_addr(bytes, i + needle.len()) {
                if bytes[p..].starts_with(b" <") {
                    p += 2;
                    while p < bytes.len() && bytes[p] != b'>' {
                        p += 1;
                    }
                    if p < bytes.len() && bytes[p..].starts_with(b"> '") {
                        p += 3;
                        while p < bytes.len() && bytes[p] != b'\'' {
                            p += 1;
                        }
                        if p < bytes.len() && bytes[p] == b'\'' {
                            p += 1;
                            if bytes[p..].starts_with(b":'") {
                                p += 2;
                                while p < bytes.len() && bytes[p] != b'\'' {
                                    p += 1;
                                }
                                if p < bytes.len() && bytes[p] == b'\'' {
                                    p += 1;
                                } else {
                                    i += 1;
                                    continue;
                                }
                            }
                            if bytes.get(p) == Some(&b' ') {
                                p += 1;
                                let wstart = p;
                                while p < bytes.len() && is_word_byte(bytes[p]) {
                                    p += 1;
                                }
                                if p > wstart {
                                    out.push(line[wstart..p].to_string());
                                    i = p;
                                    continue;
                                }
                            }
                        }
                    }
                }
            }
        }
        i += 1;
    }
}

fn collect_visibility_ids(node: &JsonValue, out: &mut Vec<String>) {
    if node.as_object().is_some() {
        if node.get_str("kind") == Some("VisibilityAttr") {
            out.push(node.get_str("id").unwrap_or("").to_string());
        }
        if let Some(inner) = node.get_array("inner") {
            for c in inner {
                collect_visibility_ids(c, out);
            }
        }
    }
}

fn collect_attr_ids(node: &JsonValue, out: &mut HashMap<String, Vec<String>>) {
    if node.as_object().is_some() {
        let k = node.get_str("kind").unwrap_or("");
        if k.ends_with("Attr") {
            out.entry(k.to_string())
                .or_default()
                .push(node.get_str("id").unwrap_or("").to_string());
        }
        if let Some(inner) = node.get_array("inner") {
            for c in inner {
                collect_attr_ids(c, out);
            }
        }
    }
}

fn collect_atomic_ids(node: &JsonValue, out: &mut Vec<String>) {
    if node.as_object().is_some() {
        if node.get_str("kind") == Some("AtomicExpr") {
            out.push(node.get_str("id").unwrap_or("").to_string());
        }
        for key in ["inner", "array_filler"] {
            if let Some(items) = node.get_array(key) {
                for c in items {
                    collect_atomic_ids(c, out);
                }
            }
        }
    }
}

pub struct SourceSpellings {
    pub assembly: HashMap<String, String>,
    pub atomic: HashMap<String, String>,
    pub source_names: HashSet<String>,
}

/// Recover inline-assembly source text, atomic builtin tokens at spelling locations,
/// and existing `c2lean_*` identifier names.
pub fn source_spellings(ast: &JsonValue) -> SourceSpellings {
    let mut assembly: HashMap<String, String> = HashMap::new();
    let mut atomic: HashMap<String, String> = HashMap::new();
    let mut source_names: HashSet<String> = HashSet::new();
    let mut cur: Option<String> = None;
    let mut cache: HashMap<String, Vec<u8>> = HashMap::new();

    fn get_bytes<'a>(cache: &'a mut HashMap<String, Vec<u8>>, path: &str) -> &'a [u8] {
        if !cache.contains_key(path) {
            let data = fs::read(path).unwrap_or_default();
            cache.insert(path.to_string(), data);
        }
        cache.get(path).map(|v| v.as_slice()).unwrap_or(&[])
    }

    fn loc(
        d: &JsonValue,
        cur: &mut Option<String>,
    ) -> (Option<String>, Option<usize>, usize) {
        let mut spelled: Option<(Option<String>, Option<usize>, usize)> = None;
        for key in ["spellingLoc", "expansionLoc"] {
            if let Some(sub) = d.get(key) {
                let r = loc(sub, cur);
                if key == "spellingLoc" {
                    spelled = Some(r);
                }
            }
        }
        if let Some(f) = d.get_str("file") {
            *cur = Some(f.to_string());
        }
        spelled.unwrap_or_else(|| {
            (
                cur.clone(),
                d.get_usize("offset"),
                d.get_usize("tokLen").unwrap_or(0),
            )
        })
    }

    fn walk(
        n: &JsonValue,
        cur: &mut Option<String>,
        cache: &mut HashMap<String, Vec<u8>>,
        assembly: &mut HashMap<String, String>,
        atomic: &mut HashMap<String, String>,
        source_names: &mut HashSet<String>,
    ) {
        match n {
            JsonValue::Array(items) => {
                for c in items {
                    walk(c, cur, cache, assembly, atomic, source_names);
                }
            }
            JsonValue::Object(entries) => {
                if let Some(name) = n.get_str("name") {
                    if name.starts_with("c2lean_") {
                        source_names.insert(name.to_string());
                    }
                }
                if let Some(l) = n.get("loc") {
                    let _ = loc(l, cur);
                }
                if let Some(r) = n.get("range") {
                    let empty = JsonValue::empty_object();
                    let b = loc(r.get("begin").unwrap_or(&empty), cur);
                    let e = loc(r.get("end").unwrap_or(&empty), cur);
                    let kind = n.get_str("kind").unwrap_or("");
                    if kind == "GCCAsmStmt" {
                        if let (Some(bf), Some(ef), Some(bo), Some(eo)) = (&b.0, &e.0, b.1, e.1) {
                            if !bf.is_empty() && bf == ef {
                                let data = get_bytes(cache, bf);
                                let end = (eo + e.2).min(data.len());
                                if bo <= end {
                                    let text =
                                        String::from_utf8_lossy(&data[bo..end]).into_owned();
                                    if let Some(id) = n.get_str("id") {
                                        assembly.insert(id.to_string(), text);
                                    }
                                }
                            }
                        }
                    } else if kind == "AtomicExpr" {
                        if let (Some(bf), Some(bo)) = (&b.0, b.1) {
                            if !bf.is_empty() && !bf.starts_with('<') {
                                let data = get_bytes(cache, bf);
                                let end = (bo + b.2).min(data.len());
                                if bo <= end {
                                    let tok = &data[bo..end];
                                    if is_atomic_spelling(tok) {
                                        if let (Ok(s), Some(id)) =
                                            (std::str::from_utf8(tok), n.get_str("id"))
                                        {
                                            atomic.insert(id.to_string(), s.to_string());
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                for (k, v) in entries {
                    if k != "loc"
                        && k != "range"
                        && k != "includedFrom"
                        && matches!(v, JsonValue::Object(_) | JsonValue::Array(_))
                    {
                        walk(v, cur, cache, assembly, atomic, source_names);
                    }
                }
            }
            _ => {}
        }
    }

    walk(
        ast,
        &mut cur,
        &mut cache,
        &mut assembly,
        &mut atomic,
        &mut source_names,
    );
    SourceSpellings {
        assembly,
        atomic,
        source_names,
    }
}

fn is_atomic_spelling(tok: &[u8]) -> bool {
    let rest = if let Some(r) = tok.strip_prefix(b"__c11_atomic_") {
        r
    } else if let Some(r) = tok.strip_prefix(b"__atomic_") {
        r
    } else {
        return false;
    };
    !rest.is_empty() && rest.iter().all(|&b| is_word_byte(b))
}

/// Split `text` at `sep` outside string literals and brackets `()`, `[]`, `{}`.
pub fn split_top(text: &str, sep: char) -> Vec<String> {
    let bytes = text.as_bytes();
    let mut parts = Vec::new();
    let mut depth: i32 = 0;
    let mut i = 0;
    let mut start = 0;
    while i < bytes.len() {
        let ch = bytes[i];
        if ch == b'"' {
            i += 1;
            while i < bytes.len() && bytes[i] != b'"' {
                i += if bytes[i] == b'\\' { 2 } else { 1 };
            }
        } else if matches!(ch, b'(' | b'[' | b'{') {
            depth += 1;
        } else if matches!(ch, b')' | b']' | b'}') {
            depth -= 1;
        } else if ch as char == sep && depth == 0 {
            parts.push(text[start..i].to_string());
            start = i + 1;
        }
        i += 1;
    }
    parts.push(text[start..].to_string());
    parts
}

/// Recover `{node_id: (type_text, member)}` for every `OffsetOfExpr` from preprocessed C.
pub fn offsetof_args(
    clang: &str,
    extra: &[String],
    c_file: &str,
    ast: &JsonValue,
) -> HashMap<String, (String, String)> {
    let mut ids: Vec<String> = Vec::new();
    collect_offsetof_ids(ast, &mut ids);
    if ids.is_empty() {
        return HashMap::new();
    }
    let output = Command::new(clang)
        .args(["-E", "-P"])
        .args(extra)
        .arg(c_file)
        .output();
    let Ok(output) = output else {
        return HashMap::new();
    };
    let pre = String::from_utf8_lossy(&output.stdout);
    parse_offsetof_from_preprocessed(&pre, &ids)
}

fn collect_offsetof_ids(node: &JsonValue, out: &mut Vec<String>) {
    if node.as_object().is_some() {
        if node.get_str("kind") == Some("OffsetOfExpr") {
            out.push(node.get_str("id").unwrap_or("").to_string());
        }
        for key in ["inner", "array_filler"] {
            if let Some(items) = node.get_array(key) {
                for c in items {
                    collect_offsetof_ids(c, out);
                }
            }
        }
    }
}

pub fn parse_offsetof_from_preprocessed(
    pre: &str,
    ids: &[String],
) -> HashMap<String, (String, String)> {
    let bytes = pre.as_bytes();
    let needle = b"__builtin_offsetof";
    let mut found: Vec<Option<(String, String)>> = Vec::new();
    let mut search = 0;
    while search + needle.len() <= bytes.len() {
        let Some(rel) = pre[search..].find("__builtin_offsetof") else {
            break;
        };
        let pos = search + rel;
        let mut p = pos + needle.len();
        while p < bytes.len() && bytes[p].is_ascii_whitespace() {
            p += 1;
        }
        if bytes.get(p) != Some(&b'(') {
            search = pos + needle.len();
            continue;
        }
        let arg_start = p + 1;
        let mut i = arg_start;
        let mut depth: i32 = 1;
        let mut comma: Option<usize> = None;
        while i < bytes.len() && depth > 0 {
            match bytes[i] {
                b'(' | b'[' | b'{' => depth += 1,
                b')' | b']' | b'}' => depth -= 1,
                b',' if depth == 1 && comma.is_none() => comma = Some(i),
                _ => {}
            }
            i += 1;
        }
        let Some(cpos) = comma else {
            return HashMap::new();
        };
        let ty = collapse_ws(&pre[arg_start..cpos]);
        let mut member: String = pre[cpos + 1..i - 1]
            .split_whitespace()
            .collect::<String>();
        if let Some(stripped) = member.strip_suffix("[0]") {
            member = stripped.to_string();
        }
        if is_field_path(&member) {
            found.push(Some((ty, member)));
        } else {
            found.push(None);
        }
        search = arg_start;
    }

    if found.len() != ids.len() {
        return HashMap::new();
    }
    let mut out = HashMap::new();
    for (id, entry) in ids.iter().zip(found.into_iter()) {
        if let Some(pair) = entry {
            out.insert(id.clone(), pair);
        }
    }
    out
}

fn is_field_path(s: &str) -> bool {
    if s.is_empty() {
        return false;
    }
    for seg in s.split('.') {
        if seg.is_empty() || !seg.bytes().all(is_word_byte) {
            return false;
        }
    }
    true
}
