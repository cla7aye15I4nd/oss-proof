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
///
/// A variable length array is made an error (`-Werror=vla`, after the caller's flags so that
/// none of them switches it off; `-w` would, and `check_data_model_flags` rejects it). The
/// translator has no rule for one, and the AST dump does not show the bound of an array
/// parameter (`int f(int n, int a[n++])` is dumped as `int *a`): the bound's evaluation,
/// its side effects and the undefined behaviour of a bound that is not positive (C17
/// 6.7.6.2p5) would be dropped unseen.
pub fn load_ast(clang: &str, extra: &[String], c_file: &str) -> Result<JsonValue, String> {
    let mut child = Command::new(clang)
        .args(["-Xclang", "-ast-dump=json", "-fsyntax-only"])
        .args(extra)
        .args(["-Werror=vla", "-fno-color-diagnostics", c_file])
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
            "clang -ast-dump=json failed with exit status {} (Clang's diagnostics are above; \
             a variable length array is an error, the translator has no rule for one)",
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

/// Source position of one AST node of a tracked kind (`OffsetOfExpr`, `GCCAsmStmt`).
struct OffsetOfLoc {
    id: String,
    file: String,
    line: u64,
    col: u64,
    byte_off: u64,
    /// Inside an `InitListExpr`: Clang dumps the semantic form of an initialiser list, whose
    /// elements are in member order, not in the order the designators were written.
    in_init_list: bool,
}

fn track_ast_loc(
    node: &JsonValue,
    kind: &str,
    cur_file: &mut Option<String>,
    cur_line: &mut Option<u64>,
    init_depth: &mut usize,
    out: &mut Vec<OffsetOfLoc>,
) {
    match node {
        JsonValue::Array(items) => {
            for c in items {
                track_ast_loc(c, kind, cur_file, cur_line, init_depth, out);
            }
        }
        JsonValue::Object(entries) => {
            if node.get_str("kind") == Some("InitListExpr") {
                *init_depth += 1;
                track_ast_fields(entries, kind, cur_file, cur_line, init_depth, out);
                *init_depth -= 1;
                return;
            }
            let is_offsetof = node.get_str("kind") == Some(kind);
            if is_offsetof {
                let id = node.get_str("id").unwrap_or("").to_string();
                let mut begin_file = cur_file.clone();
                let mut begin_line = *cur_line;
                let mut col: u64 = 0;
                let mut byte_off: u64 = 0;
                for (k, v) in entries {
                    if k == "includedFrom" {
                        continue;
                    }
                    if k == "range" {
                        if let Some(rentries) = v.as_object() {
                            for (rk, rv) in rentries {
                                track_ast_loc(rv, kind, cur_file, cur_line, init_depth, out);
                                if rk == "begin" {
                                    begin_file = cur_file.clone();
                                    begin_line = *cur_line;
                                    let loc_obj = rv.get("expansionLoc").unwrap_or(rv);
                                    col = loc_obj.get_i64("col").unwrap_or(0) as u64;
                                    byte_off = loc_obj.get_i64("offset").unwrap_or(0) as u64;
                                }
                            }
                        }
                    } else if k == "file" {
                        if let Some(s) = v.as_str() {
                            *cur_file = Some(s.to_string());
                        }
                    } else if k == "line" {
                        if let Some(l) = v.as_i64() {
                            *cur_line = Some(l as u64);
                        }
                    } else if matches!(v, JsonValue::Object(_) | JsonValue::Array(_)) {
                        track_ast_loc(v, kind, cur_file, cur_line, init_depth, out);
                    }
                }
                out.push(OffsetOfLoc {
                    id,
                    file: begin_file.as_deref().map(realpath_string).unwrap_or_default(),
                    line: begin_line.unwrap_or(0),
                    col,
                    byte_off,
                    in_init_list: *init_depth > 0,
                });
                return;
            }
            track_ast_fields(entries, kind, cur_file, cur_line, init_depth, out);
        }
        _ => {}
    }
}

/// The fields of one AST object that is not itself of the tracked kind: follow the current file
/// and line, and descend.
fn track_ast_fields(
    entries: &[(String, JsonValue)],
    kind: &str,
    cur_file: &mut Option<String>,
    cur_line: &mut Option<u64>,
    init_depth: &mut usize,
    out: &mut Vec<OffsetOfLoc>,
) {
    for (k, v) in entries {
        if k == "includedFrom" {
            continue;
        }
        if k == "file" {
            if let Some(s) = v.as_str() {
                *cur_file = Some(s.to_string());
            }
        } else if k == "line" {
            if let Some(l) = v.as_i64() {
                *cur_line = Some(l as u64);
            }
        } else if matches!(v, JsonValue::Object(_) | JsonValue::Array(_)) {
            track_ast_loc(v, kind, cur_file, cur_line, init_depth, out);
        }
    }
}

/// Line and column where each AST node of `kind` begins, by node id. Clang prints a line only
/// when it differs from the previous location it printed, so the whole tree is walked in order.
pub fn node_positions(ast: &JsonValue, kind: &str) -> HashMap<String, (u64, u64)> {
    let mut locs = Vec::new();
    track_ast_loc(ast, kind, &mut None, &mut None, &mut 0, &mut locs);
    locs.into_iter().map(|l| (l.id, (l.line, l.col))).collect()
}

fn parse_line_marker(line: &str) -> Option<(u64, String)> {

    let rest = line.strip_prefix("# ")?;
    let mut parts = rest.splitn(2, ' ');
    let num: u64 = parts.next()?.parse().ok()?;
    let after = parts.next()?.trim_start();
    let after = after.strip_prefix('"')?;
    let end_q = after.find('"')?;
    Some((num, realpath_string(&after[..end_q])))
}

/// Per-line `(start_byte, file, line_num)` table of preprocessed C, built from its
/// `# <line> "<file>"` markers.
fn preprocessed_line_table(pre: &str) -> Vec<(usize, String, u64)> {
    let mut line_starts: Vec<(usize, String, u64)> = Vec::new();
    let mut cur_file = String::new();
    let mut cur_line: u64 = 1;
    let mut pos: usize = 0;
    for raw in pre.split_inclusive('\n') {
        let trimmed = raw.trim_end_matches(['\r', '\n']);
        if let Some((num, file)) = parse_line_marker(trimmed) {
            cur_file = file;
            cur_line = num;
        } else {
            line_starts.push((pos, cur_file.clone(), cur_line));
            cur_line += 1;
        }
        pos += raw.len();
    }
    line_starts
}

fn loc_in_line_table(line_starts: &[(usize, String, u64)], byte_pos: usize) -> (String, u64) {
    match line_starts.binary_search_by_key(&byte_pos, |x| x.0) {
        Ok(i) => (line_starts[i].1.clone(), line_starts[i].2),
        Err(0) => (String::new(), 0),
        Err(i) => (line_starts[i - 1].1.clone(), line_starts[i - 1].2),
    }
}

/// Find every `asm` / `__asm__` construct of preprocessed C and report `(file, line, no_op)`.
/// `no_op` holds when the template is the empty string and there is no output operand: the
/// compiler emits no instruction for it and nothing is written (`asm("" : : "r"(p) : "memory")`,
/// the barrier libraries put after a `memset` they do not want optimised away).
pub fn scan_preprocessed_asm(pre: &str) -> Vec<(String, u64, bool)> {
    let line_starts = preprocessed_line_table(pre);
    let bytes = pre.as_bytes();
    let skip_ws = |mut p: usize| {
        while p < bytes.len() && bytes[p].is_ascii_whitespace() {
            p += 1;
        }
        p
    };
    let mut found = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' || b == b'\'' {
            // Skip string and character literals.
            i += 1;
            while i < bytes.len() && bytes[i] != b {
                i += if bytes[i] == b'\\' { 2 } else { 1 };
            }
            i += 1;
            continue;
        }
        if !is_word_byte(b) {
            i += 1;
            continue;
        }
        let start = i;
        while i < bytes.len() && is_word_byte(bytes[i]) {
            i += 1;
        }
        if !matches!(&pre[start..i], "asm" | "__asm__" | "__asm") {
            continue;
        }
        // Qualifiers, then `(`.
        let mut p = skip_ws(i);
        loop {
            let q = p;
            while p < bytes.len() && is_word_byte(bytes[p]) {
                p += 1;
            }
            if p == q {
                break;
            }
            p = skip_ws(p);
        }
        if bytes.get(p) != Some(&b'(') {
            continue;
        }
        // The template: adjacent string literals.
        p = skip_ws(p + 1);
        let mut template_empty = true;
        let mut saw_literal = false;
        while bytes.get(p) == Some(&b'"') {
            saw_literal = true;
            p += 1;
            while p < bytes.len() && bytes[p] != b'"' {
                template_empty = false;
                p += if bytes[p] == b'\\' { 2 } else { 1 };
            }
            p = skip_ws(p + 1);
        }
        // Output operands: the text between the first `:` and the next `:` or `)`.
        let mut no_outputs = true;
        if bytes.get(p) == Some(&b':') {
            p += 1;
            while p < bytes.len() && bytes[p] != b':' && bytes[p] != b')' {
                if !bytes[p].is_ascii_whitespace() {
                    no_outputs = false;
                }
                p += 1;
            }
        }
        let (file, line) = loc_in_line_table(&line_starts, start);
        found.push((file, line, saw_literal && template_empty && no_outputs));
        i = p;
    }
    found
}

/// Replace by a `NullStmt` every `GCCAsmStmt` with operands that the source shows to be a
/// no-op (`scan_preprocessed_asm`): all `asm` constructs of its source line have an empty
/// template and no output operand. Any other asm statement with operands is left in place
/// and rejected by the lowering.
pub fn erase_noop_asm(clang: &str, extra: &[String], c_file: &str, ast: &mut JsonValue) {
    let mut locs: Vec<OffsetOfLoc> = Vec::new();
    let mut cur_file: Option<String> = None;
    let mut cur_line: Option<u64> = None;
    track_ast_loc(ast, "GCCAsmStmt", &mut cur_file, &mut cur_line, &mut 0, &mut locs);
    if locs.is_empty() {
        return;
    }
    let Ok(output) = Command::new(clang).args(["-E"]).args(extra).arg(c_file).output() else {
        return;
    };
    let pre = String::from_utf8_lossy(&output.stdout);
    let mut by_line: HashMap<(String, u64), bool> = HashMap::new();
    for (file, line, no_op) in scan_preprocessed_asm(&pre) {
        let e = by_line.entry((file, line)).or_insert(true);
        *e = *e && no_op;
    }
    let ids: Vec<String> = locs
        .into_iter()
        .filter(|l| by_line.get(&(l.file.clone(), l.line)) == Some(&true))
        .map(|l| l.id)
        .collect();
    if !ids.is_empty() {
        null_out_stmts(ast, &ids);
    }
}

fn null_out_stmts(node: &mut JsonValue, ids: &[String]) {
    match node {
        JsonValue::Array(items) => {
            for c in items {
                null_out_stmts(c, ids);
            }
        }
        JsonValue::Object(entries) => {
            let hit = node_is(entries, "kind", "GCCAsmStmt")
                && entries
                    .iter()
                    .any(|(k, v)| k == "id" && v.as_str().is_some_and(|s| ids.iter().any(|i| i == s)));
            if hit {
                entries.retain(|(k, _)| k != "inner");
                for (k, v) in entries.iter_mut() {
                    if k == "kind" {
                        *v = JsonValue::Str("NullStmt".into());
                    }
                }
                return;
            }
            for (_, v) in entries.iter_mut() {
                if matches!(v, JsonValue::Object(_) | JsonValue::Array(_)) {
                    null_out_stmts(v, ids);
                }
            }
        }
        _ => {}
    }
}

fn node_is(entries: &[(String, JsonValue)], key: &str, val: &str) -> bool {
    entries.iter().any(|(k, v)| k == key && v.as_str() == Some(val))
}

/// Recover `{node_id: (type_text, member)}` for every `OffsetOfExpr` from preprocessed C,
/// matching by `(canonical_file, line, col)` so AST reordering inside designated initializers
/// (`InitListExpr`) never scrambles `offsetof` entries.
pub fn offsetof_args(
    clang: &str,
    extra: &[String],
    c_file: &str,
    ast: &JsonValue,
) -> HashMap<String, (String, String)> {
    let mut locs: Vec<OffsetOfLoc> = Vec::new();
    let mut cur_file: Option<String> = None;
    let mut cur_line: Option<u64> = None;
    track_ast_loc(ast, "OffsetOfExpr", &mut cur_file, &mut cur_line, &mut 0, &mut locs);
    if locs.is_empty() {
        return HashMap::new();
    }
    let output = Command::new(clang)
        .args(["-E"])
        .args(extra)
        .arg(c_file)
        .output();
    let Ok(output) = output else {
        return HashMap::new();
    };
    let pre = String::from_utf8_lossy(&output.stdout);
    let parsed = scan_preprocessed_offsetofs_with_locs(&pre);

    let positions: Vec<AstOffsetOf> = locs
        .into_iter()
        .map(|l| AstOffsetOf {
            id: l.id,
            file: l.file,
            line: l.line,
            pos: (l.col, l.byte_off),
            in_init_list: l.in_init_list,
        })
        .collect();
    match_offsetofs(&positions, &parsed)
}

/// One `OffsetOfExpr` of the AST: where it begins (for one that comes from a macro, where the
/// outermost macro is used) and whether it is an element of an initialiser list.
pub struct AstOffsetOf {
    pub id: String,
    pub file: String,
    pub line: u64,
    pub pos: (u64, u64),
    pub in_init_list: bool,
}

/// Pair every `OffsetOfExpr` with the `(type, member)` text of a `__builtin_offsetof` in the
/// preprocessed source. Both sides are grouped by `(file, line)`; a group pairs only if both have
/// the same number of entries, AST side ordered by position. Several `offsetof`s that one macro
/// use expands to share a position: the AST lists them in evaluation order, which is the text
/// order except inside an initialiser list (dumped in member order, C17 6.7.9p19 designators).
/// There they pair only if their texts are all the same. An `OffsetOfExpr` that cannot be paired
/// for certain is left out, and lowering it is an error: it is never given a guessed member.
pub fn match_offsetofs(
    ast: &[AstOffsetOf],
    text: &[(String, u64, Option<(String, String)>)],
) -> HashMap<String, (String, String)> {
    let mut ast_groups: HashMap<(&str, u64), Vec<&AstOffsetOf>> = HashMap::new();
    for a in ast {
        ast_groups.entry((a.file.as_str(), a.line)).or_default().push(a);
    }
    let mut pre_groups: HashMap<(&str, u64), Vec<&Option<(String, String)>>> = HashMap::new();
    for (file, line, entry) in text {
        pre_groups.entry((file.as_str(), *line)).or_default().push(entry);
    }
    let mut out: HashMap<String, (String, String)> = HashMap::new();
    for (key, mut nodes) in ast_groups {
        nodes.sort_by_key(|a| a.pos);
        let Some(entries) = pre_groups.get(&key).filter(|e| e.len() == nodes.len()) else {
            continue;
        };
        let mut start = 0;
        while start < nodes.len() {
            let mut end = start + 1;
            while end < nodes.len() && nodes[end].pos == nodes[start].pos {
                end += 1;
            }
            let same_text = entries[start..end].iter().all(|e| *e == entries[start]);
            let text_order = nodes[start..end].iter().all(|a| !a.in_init_list);
            if same_text || text_order {
                for (a, ent) in nodes[start..end].iter().zip(&entries[start..end]) {
                    if let Some(pair) = ent {
                        out.insert(a.id.clone(), pair.clone());
                    }
                }
            }
            start = end;
        }
    }
    out
}

pub fn scan_preprocessed_offsetofs_with_locs(
    pre: &str,
) -> Vec<(String, u64, Option<(String, String)>)> {
    let line_starts = preprocessed_line_table(pre);
    let loc_at = |byte_pos: usize| loc_in_line_table(&line_starts, byte_pos);

    let bytes = pre.as_bytes();
    let needle = b"__builtin_offsetof";
    let mut found = Vec::new();
    let mut search = 0;
    while search + needle.len() <= bytes.len() {
        let Some(rel) = pre[search..].find("__builtin_offsetof") else {
            break;
        };
        let mpos = search + rel;
        let mut p = mpos + needle.len();
        while p < bytes.len() && bytes[p].is_ascii_whitespace() {
            p += 1;
        }
        if bytes.get(p) != Some(&b'(') {
            search = mpos + needle.len();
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
            break;
        };
        let (file, line) = loc_at(mpos);
        let ty = collapse_ws(&pre[arg_start..cpos]);
        let mut member: String = pre[cpos + 1..i - 1]
            .split_whitespace()
            .collect::<String>();
        if let Some(stripped) = member.strip_suffix("[0]") {
            member = stripped.to_string();
        }
        let entry = if is_field_path(&member) {
            Some((ty, member))
        } else {
            None
        };
        found.push((file, line, entry));
        search = arg_start;
    }
    found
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
