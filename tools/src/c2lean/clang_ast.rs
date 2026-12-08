//! Clang AST invocation, streaming JSON loader, constant initializer folding,
//! path canonicalization, and `offsetof` recovery.

use std::collections::HashMap;
use std::fs;
use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use super::json::{self, JsonValue};

pub const BIG_DECL_BYTES: usize = 32 * 1024 * 1024;

#[inline]
pub fn is_word_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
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
