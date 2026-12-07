//! Mechanical Clang JSON AST -> Lean 4 `Core.TranslationUnit` (Core-IR) translator.
//!
//! Lowers full C ASTs via A-normal form (ANF) into our tiny 13-constructor `Core.Stmt`
//! and side-effect-free `Core.Expr`:
//! - Active `#include` directives extracted via `clang -E -dI`
//! - Exact LP64 record layouts extracted via `clang -Xclang -fdump-record-layouts`
//!   (causing `Core.EmitC` to emit `_Static_assert` checks for `sizeof`, `_Alignof`, `offsetof`)
//! - Side-effecting loop conditions lowered to `while (1) { <cond>; if (!__t) break; body }`
//!   (empirically verified 100% byte-for-byte ELF `.o` equal under Clang `-O3`)
//! - Short-circuit `&&` / `||`, ternary `?:`, compound assignments, `++`/`--`,
//!   `for` / `do-while` / `switch`, and nested calls lowered cleanly to `Core.Stmt`.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::path::Path;
use std::process::Command;

use super::clang_ast::declarations_with_sources;
use super::headers::realpath_string;
use super::json::JsonValue;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CTy {
    Void,
    Bool,
    Int(&'static str), // i8, u8, i16, u16, i32, u32, i64, u64
    Flt(&'static str), // f32, f64
    Ptr(Box<CTy>),
    FnPtr {
        ret: Box<CTy>,
        params: Vec<CTy>,
        variadic: bool,
    },
    Array(Box<CTy>, usize),
    Struct(String),
    Union(String),
    Const(Box<CTy>),
}

impl CTy {
    fn unqual(&self) -> &CTy {
        match self {
            CTy::Const(inner) => inner.unqual(),
            other => other,
        }
    }

    fn is_void(&self) -> bool {
        matches!(self.unqual(), CTy::Void)
    }

    fn is_ptr_like(&self) -> bool {
        matches!(self.unqual(), CTy::Ptr(_) | CTy::Array(_, _))
    }

    fn ptr_elem(&self) -> Option<&CTy> {
        match self.unqual() {
            CTy::Ptr(inner) | CTy::Array(inner, _) => Some(inner),
            _ => None,
        }
    }

    fn record_tag(&self) -> Option<String> {
        match self.unqual() {
            CTy::Struct(t) | CTy::Union(t) => Some(t.clone()),
            CTy::Ptr(inner) => inner.record_tag(),
            _ => None,
        }
    }

    fn to_lean(&self) -> String {
        match self {
            CTy::Void => "Core.CTy.void".to_string(),
            CTy::Bool => "Core.CTy.bool".to_string(),
            CTy::Int(k) => format!("(Core.CTy.int Core.IntKind.{k})"),
            CTy::Flt(k) => format!("(Core.CTy.flt Core.FloatKind.{k})"),
            CTy::Ptr(t) => format!("(Core.CTy.ptr {})", t.to_lean()),
            CTy::FnPtr {
                ret,
                params,
                variadic,
            } => {
                let ps: Vec<String> = params.iter().map(|p| p.to_lean()).collect();
                format!(
                    "(Core.CTy.fnPtr {} [{}] {})",
                    ret.to_lean(),
                    ps.join(", "),
                    if *variadic { "true" } else { "false" }
                )
            }
            CTy::Array(t, n) => format!("(Core.CTy.array {} {n})", t.to_lean()),
            CTy::Struct(s) => format!("(Core.CTy.structTy {})", lean_str(s)),
            CTy::Union(s) => format!("(Core.CTy.unionTy {})", lean_str(s)),
            CTy::Const(t) => format!("(Core.CTy.const_ {})", t.to_lean()),
        }
    }
}

#[derive(Debug, Clone)]
pub struct RecordField {
    pub name: String,
    pub offset: usize,
    pub raw_ty: String,
    pub bit_offset: Option<(usize, usize)>,
}

#[derive(Debug, Clone)]
pub struct RecordLayout {
    pub tag: String,
    pub is_union: bool,
    pub size: usize,
    pub align: usize,
    pub fields: Vec<RecordField>,
}

#[derive(Debug, Clone)]
enum Expr {
    IntLit(&'static str, i128),
    NullPtr(CTy),
    Var(String, CTy),
    AddrOfLocal(String, CTy),
    AddrOfGlobal(Option<String>, String, CTy),
    AddrOfFn {
        tu: Option<String>,
        name: String,
        ret: CTy,
        params: Vec<CTy>,
        variadic: bool,
    },
    StrLit(Vec<u8>),
    Unary(&'static str, Box<Expr>, CTy),
    Binary(&'static str, Box<Expr>, Box<Expr>, CTy),
    PtrAdd(Box<Expr>, CTy, Box<Expr>),
    PtrDiff(Box<Expr>, Box<Expr>, CTy),
    FieldAddr(Box<Expr>, String, String),
    Cast(CTy, Box<Expr>),
}

impl Expr {
    fn to_lean(&self) -> String {
        match self {
            Expr::IntLit(k, v) => format!("(Core.Expr.intLit Core.IntKind.{k} ({v} : Int))"),
            Expr::NullPtr(t) => format!("(Core.Expr.nullPtr {})", t.to_lean()),
            Expr::Var(n, t) => format!("(Core.Expr.var {} {})", lean_str(n), t.to_lean()),
            Expr::AddrOfLocal(n, t) => {
                format!("(Core.Expr.addrOfLocal {} {})", lean_str(n), t.to_lean())
            }
            Expr::AddrOfGlobal(tu, n, t) => {
                format!(
                    "(Core.Expr.addrOfGlobal {} {})",
                    lean_sym(tu.as_deref(), n),
                    t.to_lean()
                )
            }
            Expr::AddrOfFn {
                tu,
                name,
                ret,
                params,
                variadic,
            } => {
                let ps: Vec<String> = params.iter().map(|p| p.to_lean()).collect();
                format!(
                    "(Core.Expr.addrOfFn {} {} [{}] {})",
                    lean_sym(tu.as_deref(), name),
                    ret.to_lean(),
                    ps.join(", "),
                    if *variadic { "true" } else { "false" }
                )
            }
            Expr::StrLit(bs) => {
                let items: Vec<String> = bs.iter().map(|b| format!("({b} : UInt8)")).collect();
                format!("(Core.Expr.strLit [{}])", items.join(", "))
            }
            Expr::Unary(op, a, t) => {
                format!("(Core.Expr.unary Core.UnOp.{op} {} {})", a.to_lean(), t.to_lean())
            }
            Expr::Binary(op, l, r, t) => format!(
                "(Core.Expr.binary Core.BinOp.{op} {} {} {})",
                l.to_lean(),
                r.to_lean(),
                t.to_lean()
            ),
            Expr::PtrAdd(b, et, i) => format!(
                "(Core.Expr.ptrAdd {} {} {})",
                b.to_lean(),
                et.to_lean(),
                i.to_lean()
            ),
            Expr::PtrDiff(l, r, et) => format!(
                "(Core.Expr.ptrDiff {} {} {})",
                l.to_lean(),
                r.to_lean(),
                et.to_lean()
            ),
            Expr::FieldAddr(b, tag, fld) => format!(
                "(Core.Expr.fieldAddr {} {} {})",
                b.to_lean(),
                lean_str(tag),
                lean_str(fld)
            ),
            Expr::Cast(t, a) => format!("(Core.Expr.cast {} {})", t.to_lean(), a.to_lean()),
        }
    }
}

#[derive(Debug, Clone)]
enum Stmt {
    Skip,
    Seq(Box<Stmt>, Box<Stmt>),
    Scope(Vec<LocalDecl>, Box<Stmt>),
    SetLocal(String, Expr),
    Load(String, Expr, CTy),
    Store(Expr, CTy, Expr),
    Call(Option<String>, Expr, Vec<Expr>),
    IfElse(Expr, Box<Stmt>, Box<Stmt>),
    WhileLoop(Expr, Box<Stmt>),
    Break,
    Continue,
    Goto(String),
    Label(String, Box<Stmt>),
    Return(Option<Expr>),
}

impl Stmt {
    fn seq_all(mut stmts: Vec<Stmt>) -> Stmt {
        stmts.retain(|s| !matches!(s, Stmt::Skip));
        let mut iter = stmts.into_iter().rev();
        let Some(mut acc) = iter.next() else {
            return Stmt::Skip;
        };
        for s in iter {
            acc = Stmt::Seq(Box::new(s), Box::new(acc));
        }
        acc
    }

    fn to_lean(&self, indent: usize) -> String {
        let pad = " ".repeat(indent);
        match self {
            Stmt::Skip => "Core.Stmt.skip".to_string(),
            Stmt::Seq(s1, s2) => format!(
                "(Core.Stmt.seq\n{pad}  {}\n{pad}  {})",
                s1.to_lean(indent + 2),
                s2.to_lean(indent + 2)
            ),
            Stmt::Scope(decls, body) => {
                let ds: Vec<String> = decls
                    .iter()
                    .map(|l| {
                        format!(
                            "{{ name := {}, ty := {}, isAddressTaken := {} }}",
                            lean_str(&l.name),
                            l.ty.to_lean(),
                            if l.is_address_taken { "true" } else { "false" }
                        )
                    })
                    .collect();
                format!(
                    "(Core.Stmt.scope [{}]\n{pad}  {})",
                    ds.join(", "),
                    body.to_lean(indent + 2)
                )
            }
            Stmt::SetLocal(n, e) => format!("(Core.Stmt.setLocal {} {})", lean_str(n), e.to_lean()),
            Stmt::Load(d, a, t) => {
                format!(
                    "(Core.Stmt.load {} {} {})",
                    lean_str(d),
                    a.to_lean(),
                    t.to_lean()
                )
            }
            Stmt::Store(a, t, v) => {
                format!("(Core.Stmt.store {} {} {})", a.to_lean(), t.to_lean(), v.to_lean())
            }
            Stmt::Call(dst, cal, args) => {
                let d = match dst {
                    None => "none".to_string(),
                    Some(s) => format!("(some {})", lean_str(s)),
                };
                let a: Vec<String> = args.iter().map(|e| e.to_lean()).collect();
                format!("(Core.Stmt.call {d} {} [{}])", cal.to_lean(), a.join(", "))
            }
            Stmt::IfElse(c, t, e) => format!(
                "(Core.Stmt.ifElse {}\n{pad}  {}\n{pad}  {})",
                c.to_lean(),
                t.to_lean(indent + 2),
                e.to_lean(indent + 2)
            ),
            Stmt::WhileLoop(c, b) => format!(
                "(Core.Stmt.whileLoop {}\n{pad}  {})",
                c.to_lean(),
                b.to_lean(indent + 2)
            ),
            Stmt::Break => "Core.Stmt.breakStmt".to_string(),
            Stmt::Continue => "Core.Stmt.continueStmt".to_string(),
            Stmt::Goto(l) => format!("(Core.Stmt.gotoStmt {})", lean_str(l)),
            Stmt::Label(l, b) => format!(
                "(Core.Stmt.labelStmt {} {})",
                lean_str(l),
                b.to_lean(indent + 2)
            ),
            Stmt::Return(None) => "(Core.Stmt.returnStmt none)".to_string(),
            Stmt::Return(Some(e)) => format!("(Core.Stmt.returnStmt (some {}))", e.to_lean()),
        }
    }
}

#[derive(Debug, Clone)]
struct LocalDecl {
    name: String,
    ty: CTy,
    is_address_taken: bool,
}

#[derive(Debug, Clone)]
struct FnDef {
    is_static: bool,
    name: String,
    ret_ty: CTy,
    params: Vec<(String, CTy)>,
    variadic: bool,
    locals: Vec<LocalDecl>,
    body: Stmt,
}

#[derive(Debug, Clone)]
struct GlobalDef {
    is_static: bool,
    name: String,
    ty: CTy,
    is_const: bool,
}

#[derive(Debug, Clone)]
struct FnProto {
    name: String,
    ret_ty: CTy,
    params: Vec<CTy>,
    variadic: bool,
}

fn lean_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn lean_sym(tu: Option<&str>, name: &str) -> String {
    match tu {
        None => format!("⟨none, {}⟩", lean_str(name)),
        Some(t) => format!("⟨some {}, {}⟩", lean_str(t), lean_str(name)),
    }
}

/// Extract top-level active `#include` directives from `c_file` using `clang -E -dI`.
pub fn extract_active_includes(
    clang: &str,
    extra: &[String],
    c_file: &str,
) -> Result<Vec<String>, String> {
    let out = Command::new(clang)
        .args(extra)
        .args(["-E", "-dI", c_file])
        .output()
        .map_err(|e| format!("failed to run clang -E -dI: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "clang -E -dI failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let c_base = Path::new(c_file)
        .file_name()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_else(|| c_file.to_string());
    let text = String::from_utf8_lossy(&out.stdout);
    let mut in_main = false;
    let mut includes = Vec::new();
    for line in text.lines() {
        if line.starts_with("# ") && line.contains('"') {
            in_main = line.contains(&format!("/{c_base}\"")) || line.contains(&format!("\"{c_base}\""));
        } else if in_main {
            if let Some(rest) = line.strip_prefix("#include ") {
                let hdr = rest
                    .split("/*")
                    .next()
                    .unwrap_or(rest)
                    .trim()
                    .to_string();
                if !hdr.is_empty() && !includes.contains(&hdr) {
                    includes.push(hdr);
                }
            }
        }
    }
    Ok(includes)
}

/// Extract exact LP64 record layouts via `clang -Xclang -fdump-record-layouts -fsyntax-only`.
pub fn extract_record_layouts(
    clang: &str,
    extra: &[String],
    c_file: &str,
) -> HashMap<String, RecordLayout> {
    let Ok(out) = Command::new(clang)
        .args(extra)
        .args(["-Xclang", "-fdump-record-layouts", "-c", c_file, "-o", "/dev/null"])
        .output()
    else {
        return HashMap::new();
    };
    let text = String::from_utf8_lossy(&out.stdout);
    parse_record_layouts(&text)
}

pub fn parse_record_layouts(dump: &str) -> HashMap<String, RecordLayout> {
    let mut map = HashMap::new();
    let lines: Vec<&str> = dump.lines().collect();
    let mut i = 0;
    while i < lines.len() {
        if !lines[i].starts_with("*** Dumping AST Record Layout") {
            i += 1;
            continue;
        }
        i += 1;
        if i >= lines.len() {
            break;
        }
        let header = lines[i];
        let Some((_, rhs)) = header.split_once('|') else {
            continue;
        };
        let hdr_trim = rhs.trim();
        let (is_union, tag) = if let Some(t) = hdr_trim.strip_prefix("struct ") {
            (false, t.trim().to_string())
        } else if let Some(t) = hdr_trim.strip_prefix("union ") {
            (true, t.trim().to_string())
        } else {
            i += 1;
            continue;
        };
        // Skip unnamed / nested anonymous records
        if tag.contains('(') || tag.contains(':') || tag.contains(' ') {
            i += 1;
            continue;
        }
        let mut fields = Vec::new();
        let mut size = 0usize;
        let mut align = 1usize;
        i += 1;
        while i < lines.len() && !lines[i].trim().is_empty() && !lines[i].starts_with("*** ") {
            let line = lines[i];
            if let Some((lhs, rhs)) = line.split_once('|') {
                let rhs_trim = rhs.trim();
                if rhs_trim.starts_with("[sizeof=") {
                    if let Some(s) = rhs_trim
                        .strip_prefix("[sizeof=")
                        .and_then(|r| r.split(',').next())
                    {
                        size = s.trim().parse().unwrap_or(0);
                    }
                    if let Some(a) = rhs_trim.split("align=").nth(1) {
                        align = a.trim_end_matches(']').trim().parse().unwrap_or(1);
                    }
                } else if rhs.starts_with("   ") && !rhs.starts_with("     ") {
                    // Direct top-level field (exactly 2 spaces after "| ")
                    let lhs_trim = lhs.trim();
                    let (off_str, bit_offset) = if let Some((o, bits)) = lhs_trim.split_once(':') {
                        let bits = bits.trim();
                        let bo = if let Some((s, e)) = bits.split_once('-') {
                            let (Ok(start), Ok(end)) = (s.trim().parse::<usize>(), e.trim().parse::<usize>()) else {
                                i += 1;
                                continue;
                            };
                            if end < start {
                                i += 1;
                                continue;
                            }
                            Some((start, end - start + 1))
                        } else {
                            let Ok(start) = bits.parse::<usize>() else {
                                i += 1;
                                continue;
                            };
                            Some((start, 1))
                        };
                        (o.trim(), bo)
                    } else {
                        (lhs_trim, None)
                    };
                    if let Ok(offset) = off_str.parse::<usize>() {
                        if let Some((ty_str, fname)) = split_field_decl(rhs_trim) {
                            if !fname.is_empty() && !fname.contains('(') {
                                fields.push(RecordField {
                                    name: fname,
                                    offset,
                                    raw_ty: ty_str,
                                    bit_offset,
                                });
                            }
                        }
                    }
                }
            }
            i += 1;
        }
        if size > 0 {
            map.insert(
                tag.clone(),
                RecordLayout {
                    tag,
                    is_union,
                    size,
                    align,
                    fields,
                },
            );
        }
    }
    map
}

fn split_field_decl(s: &str) -> Option<(String, String)> {
    // Handles `struct curl_slist * first`, `char data[16]`, `unsigned short ws_col`
    let s = s.trim();
    if s.contains("(*") {
        // Function pointer field: extract identifier inside `(*name)`
        let start = s.find("(*")? + 2;
        let end = s[start..].find(')')? + start;
        let name = s[start..end].trim().to_string();
        let ty = format!("{}(*){}", &s[..start - 2], &s[end + 1..]);
        return Some((ty, name));
    }
    let last_space = s.rfind(' ')?;
    let (left, right) = (&s[..last_space], &s[last_space + 1..]);
    if let Some(bracket) = right.find('[') {
        let name = right[..bracket].to_string();
        let dims = &right[bracket..];
        Some((format!("{left} {dims}"), name))
    } else {
        Some((left.trim().to_string(), right.trim().to_string()))
    }
}

/// Remove C qualifiers ignored by Core-IR (`restrict`, `__restrict`, `volatile`)
/// strictly at identifier token boundaries so `*restrict` is stripped while `struct restrict_t` stays intact.
/// Note: `_Atomic` is intentionally NOT stripped since it can change size/alignment/semantics.
fn strip_c_qualifiers(raw: &str) -> String {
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
    out.trim().to_string()
}

/// Parse a Clang C `qualType` string into `Core.CTy`, resolving typedefs when known.
pub fn parse_ctype_with(raw: &str, typedefs: &HashMap<String, CTy>) -> CTy {
    let stripped = strip_c_qualifiers(raw);
    let s = stripped.as_str();

    // Function pointer `RET (*)(PARAMS)`
    if let Some(idx) = s.find("(*)") {
        let ret_str = s[..idx].trim();
        let rest = s[idx + 3..].trim();
        if rest.starts_with('(') && rest.ends_with(')') {
            let inner = &rest[1..rest.len() - 1];
            let (params, variadic) = parse_param_list(inner, typedefs);
            return CTy::FnPtr {
                ret: Box::new(parse_ctype_with(ret_str, typedefs)),
                params,
                variadic,
            };
        }
    }

    // Function type `RET (PARAMS)` (must come BEFORE `struct ` / `const ` / `*`!)
    if s.ends_with(')') {
        if let Some(pidx) = find_top_open_paren(s) {
            let ret_str = s[..pidx].trim();
            let inner = &s[pidx + 1..s.len() - 1];
            if !ret_str.is_empty() {
                let (params, variadic) = parse_param_list(inner, typedefs);
                return CTy::FnPtr {
                    ret: Box::new(parse_ctype_with(ret_str, typedefs)),
                    params,
                    variadic,
                };
            }
        }
    }

    // Array suffix `[N]`
    if let Some(open) = s.rfind('[') {
        if s.ends_with(']') {
            let inside = s[open + 1..s.len() - 1].trim();
            if let Ok(n) = inside.parse::<usize>() {
                let elem = parse_ctype_with(&s[..open], typedefs);
                return CTy::Array(Box::new(elem), n);
            }
        }
    }

    // Trailing `const` on pointer: `T * const` or `T *const`
    if let Some(base) = s.strip_suffix(" const") {
        if base.trim_end().ends_with('*') {
            return CTy::Const(Box::new(parse_ctype_with(base, typedefs)));
        }
    }
    if let Some(base) = s.strip_suffix("*const") {
        return CTy::Const(Box::new(CTy::Ptr(Box::new(parse_ctype_with(base, typedefs)))));
    }

    // Pointer suffix `*`
    if let Some(base) = s.strip_suffix('*') {
        return CTy::Ptr(Box::new(parse_ctype_with(base, typedefs)));
    }

    // Leading `const `
    if let Some(inner) = s.strip_prefix("const ") {
        return CTy::Const(Box::new(parse_ctype_with(inner, typedefs)));
    }
    if let Some(inner) = s.strip_suffix(" const") {
        return CTy::Const(Box::new(parse_ctype_with(inner, typedefs)));
    }

    if let Some(tag) = s.strip_prefix("struct ") {
        return CTy::Struct(tag.trim().to_string());
    }
    if let Some(tag) = s.strip_prefix("union ") {
        return CTy::Union(tag.trim().to_string());
    }
    if s.starts_with("enum ") {
        return CTy::Int("u32");
    }

    if let Some(resolved) = typedefs.get(s) {
        return resolved.clone();
    }

    match s {
        "void" => CTy::Void,
        "_Bool" | "bool" => CTy::Bool,
        "char" | "signed char" => CTy::Int("i8"),
        "unsigned char" => CTy::Int("u8"),
        "short" | "signed short" | "short int" | "signed short int" => CTy::Int("i16"),
        "unsigned short" | "unsigned short int" => CTy::Int("u16"),
        "int" | "signed" | "signed int" => CTy::Int("i32"),
        "unsigned" | "unsigned int" => CTy::Int("u32"),
        "long" | "signed long" | "long int" | "signed long int" | "long long" | "long long int" => {
            CTy::Int("i64")
        }
        "unsigned long" | "unsigned long int" | "unsigned long long" | "unsigned long long int" => {
            CTy::Int("u64")
        }
        "float" => CTy::Flt("f32"),
        "double" | "long double" => CTy::Flt("f64"),
        _ => CTy::Int("i32"),
    }
}

#[cfg(test)]
pub fn parse_ctype(raw: &str) -> CTy {
    parse_ctype_with(raw, &HashMap::new())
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

fn parse_param_list(inner: &str, typedefs: &HashMap<String, CTy>) -> (Vec<CTy>, bool) {
    let trimmed = inner.trim();
    if trimmed.is_empty() || trimmed == "void" {
        return (Vec::new(), false);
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
            params.push(parse_ctype_with(p, typedefs));
        }
    }
    (params, variadic)
}

fn type_from_node(node: &JsonValue, typedefs: &HashMap<String, CTy>) -> CTy {
    if let Some(ty) = node.get("type") {
        if let Some(desug) = ty.get_str("desugaredQualType") {
            return parse_ctype_with(desug, typedefs);
        }
        if let Some(qt) = ty.get_str("qualType") {
            return parse_ctype_with(qt, typedefs);
        }
    }
    CTy::Int("i32")
}

fn fn_sig_from_type(node: &JsonValue, typedefs: &HashMap<String, CTy>) -> (CTy, Vec<CTy>, bool) {
    let qt = node
        .get("type")
        .and_then(|t| t.get_str("desugaredQualType").or_else(|| t.get_str("qualType")))
        .unwrap_or("int (void)");
    match parse_ctype_with(qt, typedefs) {
        CTy::FnPtr {
            ret,
            params,
            variadic,
        } => (*ret, params, variadic),
        other => (other, Vec::new(), false),
    }
}

fn int_kind_of(ty: &CTy) -> &'static str {
    match ty.unqual() {
        CTy::Int(k) => k,
        CTy::Bool => "i32",
        _ => "i32",
    }
}

fn sizeof_ctype(ty: &CTy, layouts: &HashMap<String, RecordLayout>) -> Option<usize> {
    match ty.unqual() {
        CTy::Void => Some(1),
        CTy::Bool => Some(1),
        CTy::Int("i8" | "u8") => Some(1),
        CTy::Int("i16" | "u16") => Some(2),
        CTy::Int("i32" | "u32") | CTy::Flt("f32") => Some(4),
        CTy::Int("i64" | "u64") | CTy::Flt("f64") | CTy::Ptr(_) | CTy::FnPtr { .. } => Some(8),
        CTy::Array(elem, n) => sizeof_ctype(elem, layouts).map(|e| e * n),
        CTy::Struct(tag) | CTy::Union(tag) => layouts.get(tag).map(|l| l.size),
        _ => None,
    }
}

fn parse_c_int_literal(s: &str) -> i128 {
    let trimmed = s.trim_end_matches(|c| matches!(c, 'u' | 'U' | 'l' | 'L'));
    if let Some(hex) = trimmed.strip_prefix("0x").or_else(|| trimmed.strip_prefix("0X")) {
        i128::from_str_radix(hex, 16).unwrap_or(0)
    } else if trimmed.len() > 1 && trimmed.starts_with('0') {
        i128::from_str_radix(&trimmed[1..], 8).unwrap_or(0)
    } else {
        trimmed.parse::<i128>().unwrap_or(0)
    }
}

fn unescape_c_string(s: &str) -> Vec<u8> {
    let inner = s
        .strip_prefix('"')
        .and_then(|r| r.strip_suffix('"'))
        .unwrap_or(s);
    let mut out = Vec::new();
    let bytes = inner.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'\\' && i + 1 < bytes.len() {
            i += 1;
            match bytes[i] {
                b'n' => out.push(b'\n'),
                b'r' => out.push(b'\r'),
                b't' => out.push(b'\t'),
                b'\\' => out.push(b'\\'),
                b'"' => out.push(b'"'),
                b'\'' => out.push(b'\''),
                b'0' => out.push(0),
                b'x' => {
                    let mut v = 0u8;
                    let mut cnt = 0;
                    while i + 1 < bytes.len() && cnt < 2 {
                        let c = bytes[i + 1];
                        let d = match c {
                            b'0'..=b'9' => Some(c - b'0'),
                            b'a'..=b'f' => Some(c - b'a' + 10),
                            b'A'..=b'F' => Some(c - b'A' + 10),
                            _ => None,
                        };
                        if let Some(dv) = d {
                            v = v.wrapping_mul(16).wrapping_add(dv);
                            i += 1;
                            cnt += 1;
                        } else {
                            break;
                        }
                    }
                    out.push(v);
                }
                other => out.push(other),
            }
        } else {
            out.push(bytes[i]);
        }
        i += 1;
    }
    out
}

pub struct CoreConfig {
    pub source_name: String,
    pub namespace: String,
    pub tu_name: String,
    pub c_name: String,
    pub includes: Vec<String>,
    pub layouts: HashMap<String, RecordLayout>,
}

struct FnLowerCtx<'a> {
    tu_id: &'a str,
    static_fns: &'a HashSet<String>,
    static_globals: &'a HashSet<String>,
    enum_consts: &'a HashMap<String, i128>,
    typedefs: &'a HashMap<String, CTy>,
    fn_sigs: &'a HashMap<String, (CTy, Vec<CTy>, bool)>,
    layouts: &'a HashMap<String, RecordLayout>,
    used_tags: &'a mut BTreeSet<String>,
    const_asserts: &'a mut BTreeMap<String, i128>,
    ext_protos: &'a mut BTreeMap<String, FnProto>,
    local_set: HashSet<String>,
    addr_taken: HashSet<String>,
    locals: Vec<LocalDecl>,
    tmp_idx: usize,
}

impl<'a> FnLowerCtx<'a> {
    fn fresh_tmp(&mut self, ty: CTy) -> String {
        let name = format!("__t{}", self.tmp_idx);
        self.tmp_idx += 1;
        self.local_set.insert(name.clone());
        self.locals.push(LocalDecl {
            name: name.clone(),
            ty: ty.unqual().clone(),
            is_address_taken: false,
        });
        name
    }

    fn collect_addr_taken(&mut self, node: &JsonValue) {
        if node.get_str("kind") == Some("UnaryOperator") && node.get_str("opcode") == Some("&") {
            if let Some(child) = node.get_array("inner").and_then(|v| v.first()) {
                let mut cur = child;
                while cur.get_str("kind") == Some("ParenExpr") {
                    if let Some(c) = cur.get_array("inner").and_then(|v| v.first()) {
                        cur = c;
                    } else {
                        break;
                    }
                }
                if cur.get_str("kind") == Some("DeclRefExpr") {
                    if let Some(name) = cur.get("referencedDecl").and_then(|d| d.get_str("name")) {
                        self.addr_taken.insert(name.to_string());
                    }
                }
            }
        }
        // Also any local of struct/union/array type accessed via `.` or subscript needs address-taken!
        if node.get_str("kind") == Some("MemberExpr") && !node.get_bool("isArrow").unwrap_or(false) {
            if let Some(child) = node.get_array("inner").and_then(|v| v.first()) {
                if child.get_str("kind") == Some("DeclRefExpr") {
                    if let Some(name) = child.get("referencedDecl").and_then(|d| d.get_str("name")) {
                        self.addr_taken.insert(name.to_string());
                    }
                }
            }
        }
        if let Some(children) = node.get_array("inner") {
            for c in children {
                self.collect_addr_taken(c);
            }
        }
    }

    /// Lower an lvalue expression to its pointer address `(pre_stmts, addr_expr, elem_ty)`.
    fn lower_lvalue(&mut self, node: &JsonValue) -> Result<(Vec<Stmt>, Expr, CTy), String> {
        let kind = node.get_str("kind").unwrap_or("");
        let ty = type_from_node(node, self.typedefs);
        match kind {
            "ParenExpr" => {
                let inner = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .ok_or("empty ParenExpr")?;
                self.lower_lvalue(inner)
            }
            "DeclRefExpr" => {
                let ref_decl = node.get("referencedDecl");
                let name = ref_decl
                    .and_then(|d| d.get_str("name"))
                    .ok_or("DeclRefExpr missing name")?
                    .to_string();
                if self.local_set.contains(&name) {
                    self.addr_taken.insert(name.clone());
                    Ok((vec![], Expr::AddrOfLocal(name, ty.clone()), ty))
                } else {
                    let tu = if self.static_globals.contains(&name) {
                        Some(self.tu_id.to_string())
                    } else {
                        None
                    };
                    Ok((vec![], Expr::AddrOfGlobal(tu, name, ty.clone()), ty))
                }
            }
            "UnaryOperator" if node.get_str("opcode") == Some("*") => {
                let inner = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .ok_or("empty deref")?;
                let (pre, ptr_expr) = self.lower_expr(inner)?;
                Ok((pre, ptr_expr, ty))
            }
            "MemberExpr" => {
                let field = node.get_str("name").ok_or("MemberExpr missing name")?.to_string();
                let is_arrow = node.get_bool("isArrow").unwrap_or(false);
                let base_node = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .ok_or("MemberExpr missing base")?;
                let (pre, base_ptr, tag) = if is_arrow {
                    let base_ty = type_from_node(base_node, self.typedefs);
                    let tag = base_ty
                        .record_tag()
                        .ok_or_else(|| format!("MemberExpr arrow on non-record type: {base_ty:?}"))?;
                    let (pre, base_expr) = self.lower_expr(base_node)?;
                    (pre, base_expr, tag)
                } else {
                    let (pre, addr_expr, base_ty) = self.lower_lvalue(base_node)?;
                    let tag = base_ty
                        .record_tag()
                        .ok_or_else(|| format!("MemberExpr dot on non-record type: {base_ty:?}"))?;
                    (pre, addr_expr, tag)
                };
                self.used_tags.insert(tag.clone());
                Ok((pre, Expr::FieldAddr(Box::new(base_ptr), tag, field), ty))
            }
            "ArraySubscriptExpr" => {
                let children = node.get_array("inner").ok_or("ArraySubscriptExpr empty")?;
                if children.len() < 2 {
                    return Err("ArraySubscriptExpr < 2 children".to_string());
                }
                let t0 = type_from_node(&children[0], self.typedefs);
                let (ptr_n, idx_n) = if t0.is_ptr_like() {
                    (&children[0], &children[1])
                } else {
                    (&children[1], &children[0])
                };
                let (mut pre1, pe) = self.lower_expr(ptr_n)?;
                let (pre2, ie) = self.lower_expr(idx_n)?;
                pre1.extend(pre2);
                Ok((pre1, Expr::PtrAdd(Box::new(pe), ty.clone(), Box::new(ie)), ty))
            }
            other => Err(format!("unsupported lvalue AST node: {other}")),
        }
    }

    fn is_direct_local_var(&self, node: &JsonValue) -> Option<String> {
        let mut cur = node;
        while cur.get_str("kind") == Some("ParenExpr") {
            cur = cur.get_array("inner")?.first()?;
        }
        if cur.get_str("kind") == Some("DeclRefExpr") {
            let name = cur.get("referencedDecl")?.get_str("name")?;
            if self.local_set.contains(name) && !self.addr_taken.contains(name) {
                return Some(name.to_string());
            }
        }
        None
    }

    /// Lower any expression into `(hoisted_stmts, pure_expr)`.
    fn lower_expr(&mut self, node: &JsonValue) -> Result<(Vec<Stmt>, Expr), String> {
        let kind = node.get_str("kind").unwrap_or("");
        let ty = type_from_node(node, self.typedefs);
        match kind {
            "ParenExpr" | "ConstantExpr" => {
                let inner = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .ok_or("empty ParenExpr/ConstantExpr")?;
                self.lower_expr(inner)
            }
            "IntegerLiteral" => {
                let raw = node.get_str("value").unwrap_or("0");
                let v = parse_c_int_literal(raw);
                Ok((vec![], Expr::IntLit(int_kind_of(&ty), v)))
            }
            "CharacterLiteral" => {
                let v = node.get_i64("value").unwrap_or(0) as i128;
                Ok((vec![], Expr::IntLit(int_kind_of(&ty), v)))
            }
            "StringLiteral" => {
                let raw = node.get_str("value").unwrap_or("\"\"");
                Ok((vec![], Expr::StrLit(unescape_c_string(raw))))
            }
            "ImplicitCastExpr" | "CStyleCastExpr" => {
                let cast_kind = node.get_str("castKind").unwrap_or("");
                let child = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .ok_or("empty cast")?;
                match cast_kind {
                    "FunctionToPointerDecay" => self.lower_expr(child),
                    "ArrayToPointerDecay" => {
                        if child.get_str("kind") == Some("StringLiteral") {
                            self.lower_expr(child)
                        } else {
                            let (pre, addr, _) = self.lower_lvalue(child)?;
                            Ok((pre, addr))
                        }
                    }
                    "LValueToRValue" => {
                        if let Some(loc_name) = self.is_direct_local_var(child) {
                            Ok((vec![], Expr::Var(loc_name, ty)))
                        } else {
                            let (mut pre, addr, elem_ty) = self.lower_lvalue(child)?;
                            let tmp = self.fresh_tmp(elem_ty.clone());
                            pre.push(Stmt::Load(tmp.clone(), addr, elem_ty.clone()));
                            Ok((pre, Expr::Var(tmp, elem_ty)))
                        }
                    }
                    "NullToPointer" => {
                        let inner = match ty.unqual() {
                            CTy::Ptr(p) => (**p).clone(),
                            _ => CTy::Void,
                        };
                        Ok((vec![], Expr::NullPtr(inner)))
                    }
                    "NoOp" => self.lower_expr(child),
                    "ToVoid" => {
                        let (pre, _) = self.lower_expr(child)?;
                        Ok((pre, Expr::IntLit("i32", 0)))
                    }
                    _ => {
                        let (pre, ce) = self.lower_expr(child)?;
                        if kind == "CStyleCastExpr" || cast_kind == "IntegralCast" || cast_kind == "BitCast" || cast_kind == "IntegralToPointer" || cast_kind == "PointerToIntegral" {
                            Ok((pre, Expr::Cast(ty, Box::new(ce))))
                        } else {
                            Ok((pre, ce))
                        }
                    }
                }
            }
            "DeclRefExpr" => {
                let ref_decl = node.get("referencedDecl").ok_or("DeclRefExpr missing referencedDecl")?;
                let rkind = ref_decl.get_str("kind").unwrap_or("");
                let name = ref_decl.get_str("name").ok_or("DeclRefExpr missing name")?.to_string();
                if rkind == "EnumConstantDecl" {
                    let v = self.enum_consts.get(&name).copied().unwrap_or(0);
                    self.const_asserts.insert(name, v);
                    Ok((vec![], Expr::IntLit(int_kind_of(&ty), v)))
                } else if rkind == "FunctionDecl" {
                    let (ret, params, variadic) = self
                        .fn_sigs
                        .get(&name)
                        .cloned()
                        .unwrap_or_else(|| fn_sig_from_type(ref_decl, self.typedefs));
                    let tu = if self.static_fns.contains(&name) {
                        Some(self.tu_id.to_string())
                    } else {
                        self.ext_protos.entry(name.clone()).or_insert_with(|| FnProto {
                            name: name.clone(),
                            ret_ty: ret.clone(),
                            params: params.clone(),
                            variadic,
                        });
                        None
                    };
                    Ok((
                        vec![],
                        Expr::AddrOfFn {
                            tu,
                            name,
                            ret,
                            params,
                            variadic,
                        },
                    ))
                } else if self.local_set.contains(&name) && !self.addr_taken.contains(&name) {
                    Ok((vec![], Expr::Var(name, ty)))
                } else {
                    let (mut pre, addr, elem_ty) = self.lower_lvalue(node)?;
                    let tmp = self.fresh_tmp(elem_ty.clone());
                    pre.push(Stmt::Load(tmp.clone(), addr, elem_ty.clone()));
                    Ok((pre, Expr::Var(tmp, elem_ty)))
                }
            }
            "UnaryExprOrTypeTraitExpr" => {
                let op = node.get_str("name").unwrap_or("sizeof");
                let arg_ty = node
                    .get("argType")
                    .and_then(|t| t.get_str("desugaredQualType").or_else(|| t.get_str("qualType")))
                    .map(|q| parse_ctype_with(q, self.typedefs))
                    .or_else(|| {
                        node.get_array("inner")
                            .and_then(|v| v.first())
                            .map(|c| type_from_node(c, self.typedefs))
                    })
                    .unwrap_or(CTy::Int("i32"));
                if let Some(tag) = arg_ty.record_tag() {
                    self.used_tags.insert(tag);
                }
                let sz = if op == "sizeof" {
                    sizeof_ctype(&arg_ty, self.layouts).ok_or_else(|| {
                        format!("cannot determine sizeof for type {arg_ty:?}")
                    })?
                } else {
                    8
                };
                if let Some(raw_qt) = node.get("argType").and_then(|t| t.get_str("qualType")) {
                    self.const_asserts
                        .insert(format!("{op}({raw_qt})"), sz as i128);
                }
                Ok((vec![], Expr::IntLit("u64", sz as i128)))
            }
            "UnaryOperator" => {
                let op = node.get_str("opcode").unwrap_or("");
                let is_postfix = node.get_bool("isPostfix").unwrap_or(false);
                let child = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .ok_or("UnaryOperator empty")?;
                match op {
                    "&" => {
                        let (pre, addr, _) = self.lower_lvalue(child)?;
                        Ok((pre, addr))
                    }
                    "*" => {
                        let (mut pre, ptr) = self.lower_expr(child)?;
                        let tmp = self.fresh_tmp(ty.clone());
                        pre.push(Stmt::Load(tmp.clone(), ptr, ty.clone()));
                        Ok((pre, Expr::Var(tmp, ty)))
                    }
                    "+" | "__extension__" => self.lower_expr(child),
                    "-" => {
                        let (pre, e) = self.lower_expr(child)?;
                        Ok((pre, Expr::Unary("neg", Box::new(e), ty)))
                    }
                    "~" => {
                        let (pre, e) = self.lower_expr(child)?;
                        Ok((pre, Expr::Unary("bitNot", Box::new(e), ty)))
                    }
                    "!" => {
                        let (pre, e) = self.lower_expr(child)?;
                        Ok((pre, Expr::Unary("logNot", Box::new(e), ty)))
                    }
                    "++" | "--" => {
                        let delta: i128 = if op == "++" { 1 } else { -1 };
                        let mut stmts = Vec::new();
                        let old_tmp = self.fresh_tmp(ty.clone());
                        if let Some(loc_name) = self.is_direct_local_var(child) {
                            stmts.push(Stmt::SetLocal(
                                old_tmp.clone(),
                                Expr::Var(loc_name.clone(), ty.clone()),
                            ));
                            let next_e = if let Some(elem) = ty.ptr_elem() {
                                Expr::PtrAdd(
                                    Box::new(Expr::Var(old_tmp.clone(), ty.clone())),
                                    elem.clone(),
                                    Box::new(Expr::IntLit("i64", delta)),
                                )
                            } else {
                                Expr::Binary(
                                    if delta > 0 { "add" } else { "sub" },
                                    Box::new(Expr::Var(old_tmp.clone(), ty.clone())),
                                    Box::new(Expr::IntLit(int_kind_of(&ty), 1)),
                                    ty.clone(),
                                )
                            };
                            stmts.push(Stmt::SetLocal(loc_name.clone(), next_e));
                            let res = if is_postfix {
                                Expr::Var(old_tmp, ty)
                            } else {
                                Expr::Var(loc_name, ty)
                            };
                            Ok((stmts, res))
                        } else {
                            let (pre, addr, elem_ty) = self.lower_lvalue(child)?;
                            stmts.extend(pre);
                            stmts.push(Stmt::Load(old_tmp.clone(), addr.clone(), elem_ty.clone()));
                            let next_tmp = self.fresh_tmp(elem_ty.clone());
                            let next_e = if let Some(elem) = elem_ty.ptr_elem() {
                                Expr::PtrAdd(
                                    Box::new(Expr::Var(old_tmp.clone(), elem_ty.clone())),
                                    elem.clone(),
                                    Box::new(Expr::IntLit("i64", delta)),
                                )
                            } else {
                                Expr::Binary(
                                    if delta > 0 { "add" } else { "sub" },
                                    Box::new(Expr::Var(old_tmp.clone(), elem_ty.clone())),
                                    Box::new(Expr::IntLit(int_kind_of(&elem_ty), 1)),
                                    elem_ty.clone(),
                                )
                            };
                            stmts.push(Stmt::SetLocal(next_tmp.clone(), next_e));
                            stmts.push(Stmt::Store(
                                addr,
                                elem_ty.clone(),
                                Expr::Var(next_tmp.clone(), elem_ty.clone()),
                            ));
                            let res = if is_postfix {
                                Expr::Var(old_tmp, elem_ty)
                            } else {
                                Expr::Var(next_tmp, elem_ty)
                            };
                            Ok((stmts, res))
                        }
                    }
                    other => Err(format!("unsupported UnaryOperator `{other}`")),
                }
            }
            "BinaryOperator" => {
                let op = node.get_str("opcode").unwrap_or("");
                let children = node.get_array("inner").ok_or("BinaryOperator empty")?;
                if children.len() < 2 {
                    return Err("BinaryOperator < 2 children".to_string());
                }
                let (lhs_n, rhs_n) = (&children[0], &children[1]);
                match op {
                    "=" => {
                        let (mut stmts, rhs_e) = self.lower_expr(rhs_n)?;
                        if let Some(loc_name) = self.is_direct_local_var(lhs_n) {
                            stmts.push(Stmt::SetLocal(loc_name.clone(), rhs_e));
                            Ok((stmts, Expr::Var(loc_name, ty)))
                        } else {
                            let (pre_l, addr, elem_ty) = self.lower_lvalue(lhs_n)?;
                            stmts.extend(pre_l);
                            let tmp = self.fresh_tmp(elem_ty.clone());
                            stmts.push(Stmt::SetLocal(tmp.clone(), rhs_e));
                            stmts.push(Stmt::Store(
                                addr,
                                elem_ty.clone(),
                                Expr::Var(tmp.clone(), elem_ty.clone()),
                            ));
                            Ok((stmts, Expr::Var(tmp, elem_ty)))
                        }
                    }
                    "&&" => {
                        let tmp = self.fresh_tmp(CTy::Int("i32"));
                        let (mut stmts, le) = self.lower_expr(lhs_n)?;
                        let (mut r_stmts, re) = self.lower_expr(rhs_n)?;
                        r_stmts.push(Stmt::SetLocal(
                            tmp.clone(),
                            Expr::Unary(
                                "logNot",
                                Box::new(Expr::Unary("logNot", Box::new(re), CTy::Int("i32"))),
                                CTy::Int("i32"),
                            ),
                        ));
                        stmts.push(Stmt::IfElse(
                            le,
                            Box::new(Stmt::seq_all(r_stmts)),
                            Box::new(Stmt::SetLocal(tmp.clone(), Expr::IntLit("i32", 0))),
                        ));
                        Ok((stmts, Expr::Var(tmp, CTy::Int("i32"))))
                    }
                    "||" => {
                        let tmp = self.fresh_tmp(CTy::Int("i32"));
                        let (mut stmts, le) = self.lower_expr(lhs_n)?;
                        let (mut r_stmts, re) = self.lower_expr(rhs_n)?;
                        r_stmts.push(Stmt::SetLocal(
                            tmp.clone(),
                            Expr::Unary(
                                "logNot",
                                Box::new(Expr::Unary("logNot", Box::new(re), CTy::Int("i32"))),
                                CTy::Int("i32"),
                            ),
                        ));
                        stmts.push(Stmt::IfElse(
                            le,
                            Box::new(Stmt::SetLocal(tmp.clone(), Expr::IntLit("i32", 1))),
                            Box::new(Stmt::seq_all(r_stmts)),
                        ));
                        Ok((stmts, Expr::Var(tmp, CTy::Int("i32"))))
                    }
                    "," => {
                        let (mut pre1, _) = self.lower_expr(lhs_n)?;
                        let (pre2, re) = self.lower_expr(rhs_n)?;
                        pre1.extend(pre2);
                        Ok((pre1, re))
                    }
                    _ => {
                        let lt = type_from_node(lhs_n, self.typedefs);
                        let rt = type_from_node(rhs_n, self.typedefs);
                        let (mut pre1, le) = self.lower_expr(lhs_n)?;
                        let (pre2, re) = self.lower_expr(rhs_n)?;
                        pre1.extend(pre2);
                        if op == "+" && lt.is_ptr_like() {
                            let elem = lt.ptr_elem().cloned().unwrap_or(CTy::Int("i8"));
                            return Ok((pre1, Expr::PtrAdd(Box::new(le), elem, Box::new(re))));
                        }
                        if op == "+" && rt.is_ptr_like() {
                            let elem = rt.ptr_elem().cloned().unwrap_or(CTy::Int("i8"));
                            return Ok((pre1, Expr::PtrAdd(Box::new(re), elem, Box::new(le))));
                        }
                        if op == "-" && lt.is_ptr_like() && rt.is_ptr_like() {
                            let elem = lt.ptr_elem().cloned().unwrap_or(CTy::Int("i8"));
                            return Ok((pre1, Expr::PtrDiff(Box::new(le), Box::new(re), elem)));
                        }
                        if op == "-" && lt.is_ptr_like() {
                            let elem = lt.ptr_elem().cloned().unwrap_or(CTy::Int("i8"));
                            let neg_r = Expr::Unary("neg", Box::new(re), rt);
                            return Ok((pre1, Expr::PtrAdd(Box::new(le), elem, Box::new(neg_r))));
                        }
                        let bop = match op {
                            "+" => "add",
                            "-" => "sub",
                            "*" => "mul",
                            "/" => "div",
                            "%" => "mod",
                            "&" => "bitAnd",
                            "|" => "bitOr",
                            "^" => "bitXor",
                            "<<" => "shl",
                            ">>" => "shr",
                            "==" => "eq",
                            "!=" => "ne",
                            "<" => "lt",
                            "<=" => "le",
                            ">" => "gt",
                            ">=" => "ge",
                            other => return Err(format!("unsupported BinaryOperator `{other}`")),
                        };
                        Ok((pre1, Expr::Binary(bop, Box::new(le), Box::new(re), ty)))
                    }
                }
            }
            "CompoundAssignOperator" => {
                let op = node.get_str("opcode").unwrap_or("");
                let children = node.get_array("inner").ok_or("CompoundAssignOperator empty")?;
                if children.len() < 2 {
                    return Err("CompoundAssignOperator < 2 children".to_string());
                }
                let (lhs_n, rhs_n) = (&children[0], &children[1]);
                let bop = match op {
                    "+=" => "add",
                    "-=" => "sub",
                    "*=" => "mul",
                    "/=" => "div",
                    "%=" => "mod",
                    "&=" => "bitAnd",
                    "|=" => "bitOr",
                    "^=" => "bitXor",
                    "<<=" => "shl",
                    ">>=" => "shr",
                    other => return Err(format!("unsupported CompoundAssignOperator `{other}`")),
                };
                let (mut stmts, re) = self.lower_expr(rhs_n)?;
                if let Some(loc_name) = self.is_direct_local_var(lhs_n) {
                    let cur = Expr::Var(loc_name.clone(), ty.clone());
                    let new_e = if let Some(elem) = ty.ptr_elem() {
                        let idx = if bop == "sub" {
                            Expr::Unary("neg", Box::new(re), CTy::Int("i64"))
                        } else {
                            re
                        };
                        Expr::PtrAdd(Box::new(cur), elem.clone(), Box::new(idx))
                    } else {
                        Expr::Binary(bop, Box::new(cur), Box::new(re), ty.clone())
                    };
                    stmts.push(Stmt::SetLocal(loc_name.clone(), new_e));
                    Ok((stmts, Expr::Var(loc_name, ty)))
                } else {
                    let (pre_l, addr, elem_ty) = self.lower_lvalue(lhs_n)?;
                    stmts.extend(pre_l);
                    let cur_tmp = self.fresh_tmp(elem_ty.clone());
                    stmts.push(Stmt::Load(cur_tmp.clone(), addr.clone(), elem_ty.clone()));
                    let res_tmp = self.fresh_tmp(elem_ty.clone());
                    let new_e = Expr::Binary(
                        bop,
                        Box::new(Expr::Var(cur_tmp, elem_ty.clone())),
                        Box::new(re),
                        elem_ty.clone(),
                    );
                    stmts.push(Stmt::SetLocal(res_tmp.clone(), new_e));
                    stmts.push(Stmt::Store(
                        addr,
                        elem_ty.clone(),
                        Expr::Var(res_tmp.clone(), elem_ty.clone()),
                    ));
                    Ok((stmts, Expr::Var(res_tmp, elem_ty)))
                }
            }
            "ConditionalOperator" => {
                let children = node.get_array("inner").ok_or("ConditionalOperator empty")?;
                if children.len() < 3 {
                    return Err("ConditionalOperator < 3 children".to_string());
                }
                let (mut stmts, ce) = self.lower_expr(&children[0])?;
                let (mut ts, te) = self.lower_expr(&children[1])?;
                let (mut es, ee) = self.lower_expr(&children[2])?;
                if ty.is_void() {
                    stmts.push(Stmt::IfElse(
                        ce,
                        Box::new(Stmt::seq_all(ts)),
                        Box::new(Stmt::seq_all(es)),
                    ));
                    Ok((stmts, Expr::IntLit("i32", 0)))
                } else {
                    let tmp = self.fresh_tmp(ty.clone());
                    ts.push(Stmt::SetLocal(tmp.clone(), te));
                    es.push(Stmt::SetLocal(tmp.clone(), ee));
                    stmts.push(Stmt::IfElse(
                        ce,
                        Box::new(Stmt::seq_all(ts)),
                        Box::new(Stmt::seq_all(es)),
                    ));
                    Ok((stmts, Expr::Var(tmp, ty)))
                }
            }
            "CallExpr" => {
                let children = node.get_array("inner").ok_or("CallExpr empty")?;
                if children.is_empty() {
                    return Err("CallExpr has no callee".to_string());
                }
                let (mut stmts, callee_e) = self.lower_expr(&children[0])?;
                let mut arg_exprs = Vec::new();
                for arg in &children[1..] {
                    let (apre, ae) = self.lower_expr(arg)?;
                    stmts.extend(apre);
                    arg_exprs.push(ae);
                }
                if ty.is_void() {
                    stmts.push(Stmt::Call(None, callee_e, arg_exprs));
                    Ok((stmts, Expr::IntLit("i32", 0)))
                } else {
                    let tmp = self.fresh_tmp(ty.clone());
                    stmts.push(Stmt::Call(Some(tmp.clone()), callee_e, arg_exprs));
                    Ok((stmts, Expr::Var(tmp, ty)))
                }
            }
            "MemberExpr" | "ArraySubscriptExpr" => {
                let (mut pre, addr, elem_ty) = self.lower_lvalue(node)?;
                let tmp = self.fresh_tmp(elem_ty.clone());
                pre.push(Stmt::Load(tmp.clone(), addr, elem_ty.clone()));
                Ok((pre, Expr::Var(tmp, elem_ty)))
            }
            "TypeTraitExpr" => {
                let v = if node.get_bool("value").unwrap_or(false) { 1 } else { 0 };
                Ok((vec![], Expr::IntLit("i32", v)))
            }
            "StmtExpr" => {
                let comp = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .ok_or("StmtExpr empty")?;
                let items = comp.get_array("inner").unwrap_or(&[]);
                if items.is_empty() {
                    return Ok((vec![], Expr::IntLit("i32", 0)));
                }
                let mut stmts = Vec::new();
                for s in &items[..items.len() - 1] {
                    stmts.push(self.lower_stmt(s)?);
                }
                let (last_pre, last_e) = self.lower_expr(&items[items.len() - 1])?;
                stmts.extend(last_pre);
                Ok((stmts, last_e))
            }
            other => Err(format!("unsupported expression AST node: {other}")),
        }
    }

    fn lower_compound(&mut self, node: &JsonValue, is_root: bool) -> Result<Stmt, String> {
        let saved_locals_len = self.locals.len();
        let saved_local_set = self.local_set.clone();
        let mut out = Vec::new();
        for c in node.get_array("inner").unwrap_or(&[]) {
            out.push(self.lower_stmt(c)?);
        }
        let body = Stmt::seq_all(out);
        if is_root || self.locals.len() == saved_locals_len {
            Ok(body)
        } else {
            let mut block_locals = self.locals.split_off(saved_locals_len);
            for loc in &mut block_locals {
                if self.addr_taken.contains(&loc.name) {
                    loc.is_address_taken = true;
                }
            }
            self.local_set = saved_local_set;
            Ok(Stmt::Scope(block_locals, Box::new(body)))
        }
    }

    fn lower_stmt(&mut self, node: &JsonValue) -> Result<Stmt, String> {
        let kind = node.get_str("kind").unwrap_or("");
        match kind {
            "NullStmt" => Ok(Stmt::Skip),
            "CompoundStmt" => self.lower_compound(node, false),
            "DeclStmt" => {
                let mut out = Vec::new();
                for d in node.get_array("inner").unwrap_or(&[]) {
                    if d.get_str("kind") != Some("VarDecl") {
                        continue;
                    }
                    let name = d.get_str("name").ok_or("VarDecl missing name")?.to_string();
                    let ty = type_from_node(d, self.typedefs);
                    if let Some(tag) = ty.record_tag() {
                        self.used_tags.insert(tag);
                    }
                    let is_at = self.addr_taken.contains(&name)
                        || matches!(ty.unqual(), CTy::Struct(_) | CTy::Union(_) | CTy::Array(_, _));
                    if is_at {
                        self.addr_taken.insert(name.clone());
                    }
                    if !self.local_set.contains(&name) {
                        self.local_set.insert(name.clone());
                        self.locals.push(LocalDecl {
                            name: name.clone(),
                            ty: ty.clone(),
                            is_address_taken: is_at,
                        });
                    }
                    if let Some(init) = d.get_array("inner").and_then(|v| v.first()) {
                        let (mut pre, ie) = self.lower_expr(init)?;
                        if is_at {
                            pre.push(Stmt::Store(
                                Expr::AddrOfLocal(name, ty.clone()),
                                ty,
                                ie,
                            ));
                        } else {
                            pre.push(Stmt::SetLocal(name, ie));
                        }
                        out.extend(pre);
                    }
                }
                Ok(Stmt::seq_all(out))
            }
            "IfStmt" => {
                let children = node.get_array("inner").ok_or("IfStmt empty")?;
                if children.len() < 2 {
                    return Err("IfStmt < 2 children".to_string());
                }
                let (mut stmts, ce) = self.lower_expr(&children[0])?;
                let then_s = self.lower_stmt(&children[1])?;
                let else_s = if children.len() >= 3 {
                    self.lower_stmt(&children[2])?
                } else {
                    Stmt::Skip
                };
                stmts.push(Stmt::IfElse(ce, Box::new(then_s), Box::new(else_s)));
                Ok(Stmt::seq_all(stmts))
            }
            "WhileStmt" => {
                let children = node.get_array("inner").ok_or("WhileStmt empty")?;
                if children.len() < 2 {
                    return Err("WhileStmt < 2 children".to_string());
                }
                let (c_pre, ce) = self.lower_expr(&children[0])?;
                let body = self.lower_stmt(&children[1])?;
                if c_pre.is_empty() {
                    Ok(Stmt::WhileLoop(ce, Box::new(body)))
                } else {
                    let mut loop_stmts = c_pre;
                    loop_stmts.push(Stmt::IfElse(
                        Expr::Unary("logNot", Box::new(ce), CTy::Int("i32")),
                        Box::new(Stmt::Break),
                        Box::new(Stmt::Skip),
                    ));
                    loop_stmts.push(body);
                    Ok(Stmt::WhileLoop(
                        Expr::IntLit("i32", 1),
                        Box::new(Stmt::seq_all(loop_stmts)),
                    ))
                }
            }
            "DoStmt" => {
                let children = node.get_array("inner").ok_or("DoStmt empty")?;
                if children.len() < 2 {
                    return Err("DoStmt < 2 children".to_string());
                }
                let body = self.lower_stmt(&children[0])?;
                let (c_pre, ce) = self.lower_expr(&children[1])?;
                let mut loop_stmts = vec![body];
                loop_stmts.extend(c_pre);
                loop_stmts.push(Stmt::IfElse(
                    Expr::Unary("logNot", Box::new(ce), CTy::Int("i32")),
                    Box::new(Stmt::Break),
                    Box::new(Stmt::Skip),
                ));
                Ok(Stmt::WhileLoop(
                    Expr::IntLit("i32", 1),
                    Box::new(Stmt::seq_all(loop_stmts)),
                ))
            }
            "ForStmt" => {
                let children = node.get_array("inner").ok_or("ForStmt empty")?;
                if children.len() < 5 {
                    return Err("ForStmt < 5 children".to_string());
                }
                let mut out = Vec::new();
                if children[0].get_str("kind").is_some() {
                    out.push(self.lower_stmt(&children[0])?);
                }
                let (c_pre, ce) = if children[2].get_str("kind").is_some() {
                    self.lower_expr(&children[2])?
                } else {
                    (vec![], Expr::IntLit("i32", 1))
                };
                let inc_s = if children[3].get_str("kind").is_some() {
                    self.lower_stmt(&children[3])?
                } else {
                    Stmt::Skip
                };
                let body = self.lower_stmt(&children[4])?;
                let mut loop_body = Vec::new();
                if !c_pre.is_empty() {
                    loop_body.extend(c_pre);
                    loop_body.push(Stmt::IfElse(
                        Expr::Unary("logNot", Box::new(ce.clone()), CTy::Int("i32")),
                        Box::new(Stmt::Break),
                        Box::new(Stmt::Skip),
                    ));
                    loop_body.push(body);
                    loop_body.push(inc_s);
                    out.push(Stmt::WhileLoop(
                        Expr::IntLit("i32", 1),
                        Box::new(Stmt::seq_all(loop_body)),
                    ));
                } else {
                    loop_body.push(body);
                    loop_body.push(inc_s);
                    out.push(Stmt::WhileLoop(ce, Box::new(Stmt::seq_all(loop_body))));
                }
                Ok(Stmt::seq_all(out))
            }
            "BreakStmt" => Ok(Stmt::Break),
            "ContinueStmt" => Ok(Stmt::Continue),
            "GotoStmt" => {
                let lbl = node
                    .get_str("name")
                    .or_else(|| node.get_str("targetLabelDeclId"))
                    .unwrap_or("L_unknown")
                    .to_string();
                Ok(Stmt::Goto(lbl))
            }
            "LabelStmt" => {
                let lbl = node.get_str("name").unwrap_or("L_unknown").to_string();
                let child = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .map(|c| self.lower_stmt(c))
                    .transpose()?
                    .unwrap_or(Stmt::Skip);
                Ok(Stmt::Label(lbl, Box::new(child)))
            }
            "ReturnStmt" => {
                if let Some(expr_n) = node.get_array("inner").and_then(|v| v.first()) {
                    let (mut pre, e) = self.lower_expr(expr_n)?;
                    pre.push(Stmt::Return(Some(e)));
                    Ok(Stmt::seq_all(pre))
                } else {
                    Ok(Stmt::Return(None))
                }
            }
            _ => {
                // Expression statement
                let (pre, _) = self.lower_expr(node)?;
                Ok(Stmt::seq_all(pre))
            }
        }
    }
}

/// Translate a Clang JSON AST directly into a Lean 4 `Core.TranslationUnit` file.
pub fn translate_to_core_lean(ast: &JsonValue, cfg: &CoreConfig) -> Result<String, String> {
    let source_real = realpath_string(&cfg.source_name);
    let mut enum_consts: HashMap<String, i128> = HashMap::new();
    let mut typedefs: HashMap<String, CTy> = HashMap::new();
    let mut fn_sigs: HashMap<String, (CTy, Vec<CTy>, bool)> = HashMap::new();
    let mut static_fns: HashSet<String> = HashSet::new();
    let mut static_globals: HashSet<String> = HashSet::new();

    // Pass 1: collect typedefs, enum constants, and function signatures across TU + headers
    for (decl, origin) in declarations_with_sources(ast) {
        let kind = decl.get_str("kind").unwrap_or("");
        match kind {
            "TypedefDecl" => {
                if let Some(name) = decl.get_str("name") {
                    let is_enum = decl
                        .get_array("inner")
                        .and_then(|v| v.first())
                        .map(|c| {
                            c.get_str("kind") == Some("EnumType")
                                || c.get_array("inner")
                                    .and_then(|v| v.first())
                                    .and_then(|g| g.get_str("kind"))
                                    == Some("EnumType")
                        })
                        .unwrap_or(false);
                    let resolved = if is_enum {
                        CTy::Int("u32")
                    } else {
                        type_from_node(decl, &typedefs)
                    };
                    typedefs.insert(name.to_string(), resolved);
                }
            }
            "EnumDecl" => {
                let mut next_val: i128 = 0;
                for c in decl.get_array("inner").unwrap_or(&[]) {
                    if c.get_str("kind") == Some("EnumConstantDecl") {
                        if let Some(cname) = c.get_str("name") {
                            if let Some(init) = c.get_array("inner").and_then(|v| v.first()) {
                                if let Some(v) = eval_const_expr(init, &enum_consts) {
                                    next_val = v;
                                }
                            }
                            enum_consts.insert(cname.to_string(), next_val);
                            next_val += 1;
                        }
                    }
                }
            }
            "FunctionDecl" => {
                if let Some(name) = decl.get_str("name") {
                    let sig = fn_sig_from_type(decl, &typedefs);
                    fn_sigs.insert(name.to_string(), sig);
                    if origin.as_deref().map(realpath_string).as_deref() == Some(source_real.as_str())
                        && decl.get_str("storageClass") == Some("static")
                    {
                        static_fns.insert(name.to_string());
                    }
                }
            }
            "VarDecl" => {
                if origin.as_deref().map(realpath_string).as_deref() == Some(source_real.as_str())
                    && decl.get_str("storageClass") == Some("static")
                {
                    if let Some(name) = decl.get_str("name") {
                        static_globals.insert(name.to_string());
                    }
                }
            }
            _ => {}
        }
    }

    // Pass 2: lower definitions originating in `source_real`
    let mut globals: Vec<GlobalDef> = Vec::new();
    let mut fns: Vec<FnDef> = Vec::new();
    let mut used_tags: BTreeSet<String> = BTreeSet::new();
    let mut const_asserts: BTreeMap<String, i128> = BTreeMap::new();
    let mut ext_protos: BTreeMap<String, FnProto> = BTreeMap::new();

    for (decl, origin) in declarations_with_sources(ast) {
        if origin.as_deref().map(realpath_string).as_deref() != Some(source_real.as_str()) {
            continue;
        }
        let kind = decl.get_str("kind").unwrap_or("");
        match kind {
            "VarDecl" => {
                if decl.get_str("storageClass") == Some("extern") {
                    continue;
                }
                let name = decl.get_str("name").ok_or("global VarDecl missing name")?.to_string();
                if decl.get_str("init").is_some() {
                    return Err(format!(
                        "unsupported non-zero/explicit global initializer on `{name}` in Core-IR mode"
                    ));
                }
                let ty = type_from_node(decl, &typedefs);
                let is_static = decl.get_str("storageClass") == Some("static");
                let is_const = matches!(ty, CTy::Const(_));
                if let Some(tag) = ty.record_tag() {
                    used_tags.insert(tag);
                }
                globals.push(GlobalDef {
                    is_static,
                    name,
                    ty,
                    is_const,
                });
            }
            "FunctionDecl" => {
                let children = decl.get_array("inner").unwrap_or(&[]);
                let Some(body_node) = children.iter().find(|c| c.get_str("kind") == Some("CompoundStmt")) else {
                    continue;
                };
                let name = decl.get_str("name").ok_or("FunctionDecl missing name")?.to_string();
                let is_static = decl.get_str("storageClass") == Some("static");
                let (ret_ty, _, variadic) = fn_sig_from_type(decl, &typedefs);
                let mut params = Vec::new();
                let mut local_set = HashSet::new();
                for c in children {
                    if c.get_str("kind") == Some("ParmVarDecl") {
                        let pname = c.get_str("name").unwrap_or("_arg").to_string();
                        let pty = type_from_node(c, &typedefs);
                        if let Some(tag) = pty.record_tag() {
                            used_tags.insert(tag);
                        }
                        local_set.insert(pname.clone());
                        params.push((pname, pty));
                    }
                }
                let mut ctx = FnLowerCtx {
                    tu_id: &cfg.c_name,
                    static_fns: &static_fns,
                    static_globals: &static_globals,
                    enum_consts: &enum_consts,
                    typedefs: &typedefs,
                    fn_sigs: &fn_sigs,
                    layouts: &cfg.layouts,
                    used_tags: &mut used_tags,
                    const_asserts: &mut const_asserts,
                    ext_protos: &mut ext_protos,
                    local_set,
                    addr_taken: HashSet::new(),
                    locals: Vec::new(),
                    tmp_idx: 0,
                };
                ctx.collect_addr_taken(body_node);
                let body = ctx.lower_compound(body_node, true)?;
                // Update is_address_taken flags on locals discovered during lowering
                for loc in &mut ctx.locals {
                    if ctx.addr_taken.contains(&loc.name) {
                        loc.is_address_taken = true;
                    }
                }
                fns.push(FnDef {
                    is_static,
                    name,
                    ret_ty,
                    params,
                    variadic,
                    locals: ctx.locals,
                    body,
                });
            }
            _ => {}
        }
    }

    // Emit clean Lean 4 module importing ONLY `Core`
    let mut out = String::new();
    writeln!(out, "import Core\n").unwrap();
    writeln!(out, "/-!").unwrap();
    writeln!(out, "# Auto-translated Core-IR unit: `{}` (`{}`)", cfg.c_name, cfg.namespace).unwrap();
    writeln!(out, "Generated mechanically by `oss-proof c2lean --core`.").unwrap();
    writeln!(out, "Enforced by `check-arch`: NEVER imports `Semantics` or `Logic.Soundness`.").unwrap();
    writeln!(out, "-/\n").unwrap();
    writeln!(out, "namespace {}\n", cfg.namespace).unwrap();
    writeln!(out, "open Core\n").unwrap();
    writeln!(out, "def {} : Core.TranslationUnit where", cfg.tu_name).unwrap();
    writeln!(out, "  tuId := {}", lean_str(&cfg.c_name)).unwrap();
    writeln!(out, "  cFile := {}", lean_str(&cfg.c_name)).unwrap();

    // includes
    let inc_items: Vec<String> = cfg.includes.iter().map(|h| lean_str(h)).collect();
    writeln!(out, "  includes := [{}]", inc_items.join(", ")).unwrap();

    // tags (RecordLayouts for _Static_assert checks)
    let mut tag_entries = Vec::new();
    for tag in &used_tags {
        if tag == "__va_list_tag" {
            continue;
        }
        if let Some(lay) = cfg.layouts.get(tag) {
            let f_strs: Vec<String> = lay
                .fields
                .iter()
                .map(|f| {
                    let bo = match f.bit_offset {
                        Some((start, width)) => format!("some ({start}, {width})"),
                        None => "none".to_string(),
                    };
                    format!(
                        "{{ name := {}, offset := {}, ty := {}, bitOffset? := {} }}",
                        lean_str(&f.name),
                        f.offset,
                        parse_ctype_with(&f.raw_ty, &typedefs).to_lean(),
                        bo
                    )
                })
                .collect();
            tag_entries.push(format!(
                "    {{ tag := {}, isUnion := {}, size := {}, align := {}, fields := [{}] }}",
                lean_str(&lay.tag),
                if lay.is_union { "true" } else { "false" },
                lay.size,
                lay.align,
                f_strs.join(", ")
            ));
        }
    }
    if tag_entries.is_empty() {
        writeln!(out, "  tags := []").unwrap();
    } else {
        writeln!(out, "  tags := [\n{}\n  ]", tag_entries.join(",\n")).unwrap();
    }

    // globals
    if globals.is_empty() {
        writeln!(out, "  globals := []").unwrap();
    } else {
        writeln!(out, "  globals := [").unwrap();
        for (idx, g) in globals.iter().enumerate() {
            let comma = if idx + 1 < globals.len() { "," } else { "" };
            let tu = if g.is_static { Some(cfg.c_name.as_str()) } else { None };
            writeln!(
                out,
                "    {{ sym := {}, ty := {}, isConst := {} }}{comma}",
                lean_sym(tu, &g.name),
                g.ty.to_lean(),
                if g.is_const { "true" } else { "false" }
            )
            .unwrap();
        }
        writeln!(out, "  ]").unwrap();
    }

    // extProtos
    if ext_protos.is_empty() {
        writeln!(out, "  extProtos := []").unwrap();
    } else {
        writeln!(out, "  extProtos := [").unwrap();
        let len = ext_protos.len();
        for (idx, p) in ext_protos.values().enumerate() {
            let comma = if idx + 1 < len { "," } else { "" };
            let ps: Vec<String> = p.params.iter().map(|t| t.to_lean()).collect();
            writeln!(
                out,
                "    {{ sym := {}, retTy := {}, params := [{}], variadic := {} }}{comma}",
                lean_sym(None, &p.name),
                p.ret_ty.to_lean(),
                ps.join(", "),
                if p.variadic { "true" } else { "false" }
            )
            .unwrap();
        }
        writeln!(out, "  ]").unwrap();
    }

    // constAsserts
    if const_asserts.is_empty() {
        writeln!(out, "  constAsserts := []").unwrap();
    } else {
        let items: Vec<String> = const_asserts
            .iter()
            .map(|(k, v)| format!("({}, ({v} : Int))", lean_str(k)))
            .collect();
        writeln!(out, "  constAsserts := [{}]", items.join(", ")).unwrap();
    }

    // fns
    if fns.is_empty() {
        writeln!(out, "  fns := []").unwrap();
    } else {
        writeln!(out, "  fns := [").unwrap();
        for (idx, f) in fns.iter().enumerate() {
            let comma = if idx + 1 < fns.len() { "," } else { "" };
            let tu = if f.is_static { Some(cfg.c_name.as_str()) } else { None };
            let ps: Vec<String> = f
                .params
                .iter()
                .map(|(n, t)| format!("({}, {})", lean_str(n), t.to_lean()))
                .collect();
            let ls: Vec<String> = f
                .locals
                .iter()
                .map(|l| {
                    format!(
                        "{{ name := {}, ty := {}, isAddressTaken := {} }}",
                        lean_str(&l.name),
                        l.ty.to_lean(),
                        if l.is_address_taken { "true" } else { "false" }
                    )
                })
                .collect();
            writeln!(out, "    {{").unwrap();
            writeln!(out, "      sym := {}", lean_sym(tu, &f.name)).unwrap();
            writeln!(out, "      retTy := {}", f.ret_ty.to_lean()).unwrap();
            writeln!(out, "      params := [{}]", ps.join(", ")).unwrap();
            writeln!(out, "      variadic := {}", if f.variadic { "true" } else { "false" }).unwrap();
            writeln!(out, "      locals := [{}]", ls.join(", ")).unwrap();
            writeln!(out, "      body := {}", f.body.to_lean(8)).unwrap();
            writeln!(out, "    }}{comma}").unwrap();
        }
        writeln!(out, "  ]").unwrap();
    }

    writeln!(out, "  contracts := []").unwrap();
    writeln!(out, "\nend {}", cfg.namespace).unwrap();
    Ok(out)
}

fn eval_const_expr(node: &JsonValue, enums: &HashMap<String, i128>) -> Option<i128> {
    let kind = node.get_str("kind")?;
    match kind {
        "ConstantExpr" | "ParenExpr" | "ImplicitCastExpr" | "CStyleCastExpr" => {
            if let Some(val) = node.get_str("value") {
                return Some(parse_c_int_literal(val));
            }
            eval_const_expr(node.get_array("inner")?.first()?, enums)
        }
        "IntegerLiteral" => Some(parse_c_int_literal(node.get_str("value")?)),
        "CharacterLiteral" => Some(node.get_i64("value")? as i128),
        "DeclRefExpr" => {
            let name = node.get("referencedDecl")?.get_str("name")?;
            enums.get(name).copied()
        }
        "UnaryOperator" => {
            let v = eval_const_expr(node.get_array("inner")?.first()?, enums)?;
            match node.get_str("opcode")? {
                "-" => Some(-v),
                "+" => Some(v),
                "~" => Some(!v),
                _ => None,
            }
        }
        "BinaryOperator" => {
            let cs = node.get_array("inner")?;
            let l = eval_const_expr(cs.first()?, enums)?;
            let r = eval_const_expr(cs.get(1)?, enums)?;
            match node.get_str("opcode")? {
                "+" => Some(l + r),
                "-" => Some(l - r),
                "*" => Some(l * r),
                "|" => Some(l | r),
                "&" => Some(l & r),
                "<<" => Some(l << (r as u32)),
                ">>" => Some(l >> (r as u32)),
                _ => None,
            }
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_parse_ctype_fn_struct_and_const_ptr() {
        let ty = parse_ctype("struct slist_wc *(struct slist_wc *, const char *)");
        assert!(matches!(ty, CTy::FnPtr { .. }));
        if let CTy::FnPtr { ret, params, variadic } = ty {
            assert_eq!(*ret, CTy::Ptr(Box::new(CTy::Struct("slist_wc".into()))));
            assert_eq!(params.len(), 2);
            assert!(!variadic);
        }
        let ptr_const_ptr = parse_ctype("char *const *");
        assert_eq!(
            ptr_const_ptr,
            CTy::Ptr(Box::new(CTy::Const(Box::new(CTy::Ptr(Box::new(CTy::Int("i8")))))))
        );
        assert_eq!(
            parse_ctype("const char *restrict"),
            CTy::Ptr(Box::new(CTy::Const(Box::new(CTy::Int("i8")))))
        );
        assert_eq!(
            parse_ctype("struct _IO_FILE *__restrict"),
            CTy::Ptr(Box::new(CTy::Struct("_IO_FILE".into())))
        );
        assert_eq!(
            parse_ctype("struct timeval *restrict"),
            CTy::Ptr(Box::new(CTy::Struct("timeval".into())))
        );
        assert_eq!(
            parse_ctype("void *restrict"),
            CTy::Ptr(Box::new(CTy::Void))
        );
        assert_eq!(
            parse_ctype("char *const restrict"),
            CTy::Const(Box::new(CTy::Ptr(Box::new(CTy::Int("i8")))))
        );
        assert_eq!(
            parse_ctype("struct restrict_info *"),
            CTy::Ptr(Box::new(CTy::Struct("restrict_info".into())))
        );
    }

    #[test]
    fn test_parse_record_layouts_basic() {
        let dump = "\
*** Dumping AST Record Layout
         0 | struct slist_wc
         0 |   struct curl_slist * first
         8 |   struct curl_slist * last
     16:0-0 |   unsigned int flag0
     16:1-1 |   unsigned int flag1
     16:2-25 |   int flags24
           | [sizeof=24, align=8]
";
        let map = parse_record_layouts(dump);
        let lay = map.get("slist_wc").expect("slist_wc layout");
        assert_eq!(lay.size, 24);
        assert_eq!(lay.align, 8);
        assert_eq!(lay.fields.len(), 5);
        assert_eq!(lay.fields[0].name, "first");
        assert_eq!(lay.fields[0].offset, 0);
        assert_eq!(lay.fields[0].bit_offset, None);
        assert_eq!(lay.fields[1].name, "last");
        assert_eq!(lay.fields[1].offset, 8);
        assert_eq!(lay.fields[2].bit_offset, Some((0, 1)));
        assert_eq!(lay.fields[3].bit_offset, Some((1, 1)));
        assert_eq!(lay.fields[4].bit_offset, Some((2, 24)));
    }
}
