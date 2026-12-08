//! Mechanical Clang JSON AST -> Lean 4 `Core.TranslationUnit` (Core-IR) translator.
//!
//! Lowers full C ASTs via A-normal form (ANF) into explicit `Core.Stmt`
//! and side-effect-free `Core.Expr` (emitted as Lean via `--core` or compact JSON via `--core-json`):
//! - Active `#include` directives extracted via `clang -E -dI`
//! - Exact LP64 record layouts extracted via `clang -Xclang -fdump-record-layouts`
//! - Side-effecting loop conditions lowered to `while (1) { <cond>; if (!__t) break; body }`
//!   (validated end-to-end against Clang ASan/UBSan and `-O2` via `make diff-test`)
//! - Short-circuit `&&` / `||`, ternary `?:`, compound assignments, `++`/`--`,
//!   `for` / `do-while` / `switch`, and nested calls lowered cleanly to `Core.Stmt`.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::path::Path;
use std::process::Command;

use super::clang_ast::{declarations_with_sources, realpath_string};
use super::json::JsonValue;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CTy {
    Void,
    Bool,
    Int(&'static str), // i8, u8, i16, u16, i32, u32, i64, u64, i128, u128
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
pub enum InitSlot {
    Field(usize),
    AnonRecord {
        is_union: bool,
        slots: Vec<InitSlot>,
    },
}

#[derive(Debug, Clone)]
pub struct RecordLayout {
    pub tag: String,
    pub is_union: bool,
    pub size: usize,
    pub align: usize,
    pub fields: Vec<RecordField>,
    pub init_tree: Vec<InitSlot>,
}

#[derive(Debug, Clone)]
enum Expr {
    IntLit(&'static str, i128),
    FltLit(&'static str, u64),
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
    VaArg(Box<Expr>, CTy),
}

impl Expr {
    fn to_lean(&self) -> String {
        match self {
            Expr::IntLit(k, v) => {
                if *k == "u128" {
                    format!("(Core.Expr.intLit Core.IntKind.u128 ({} : Int))", *v as u128)
                } else {
                    format!("(Core.Expr.intLit Core.IntKind.{k} ({v} : Int))")
                }
            }
            Expr::FltLit(k, bits) => {
                format!("(Core.Expr.fltLit Core.FloatKind.{k} ({bits} : UInt64))")
            }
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
            Expr::VaArg(ap, t) => format!("(Core.Expr.vaArg {} {})", ap.to_lean(), t.to_lean()),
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
    LoadBitfield(String, Expr, String, String),
    StoreBitfield(Expr, String, String, Expr),
    Call(Option<String>, Expr, Vec<Expr>),
    IfElse(Expr, Box<Stmt>, Box<Stmt>),
    SwitchStmt(Expr, Box<Stmt>),
    SwitchCase(Option<String>, Box<Stmt>, Box<Stmt>),
    WhileLoop(Expr, Box<Stmt>),
    Break,
    Continue,
    Goto(String),
    Label(String, Box<Stmt>),
    Return(Option<Expr>),
}

impl Drop for Stmt {
    fn drop(&mut self) {
        let mut stack: Vec<Stmt> = Vec::new();
        let take_children = |s: &mut Stmt, stack: &mut Vec<Stmt>| match s {
            Stmt::Seq(a, b) | Stmt::IfElse(_, a, b) | Stmt::SwitchCase(_, a, b) => {
                stack.push(std::mem::replace(a.as_mut(), Stmt::Skip));
                stack.push(std::mem::replace(b.as_mut(), Stmt::Skip));
            }
            Stmt::Scope(_, b)
            | Stmt::SwitchStmt(_, b)
            | Stmt::WhileLoop(_, b)
            | Stmt::Label(_, b) => {
                stack.push(std::mem::replace(b.as_mut(), Stmt::Skip));
            }
            _ => {}
        };
        take_children(self, &mut stack);
        while let Some(mut cur) = stack.pop() {
            take_children(&mut cur, &mut stack);
        }
    }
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
        enum Task<'a> {
            Lit(&'static str),
            Owned(String),
            Node(&'a Stmt, usize),
        }
        let mut out = String::new();
        let mut stack: Vec<Task<'_>> = vec![Task::Node(self, indent)];
        while let Some(task) = stack.pop() {
            match task {
                Task::Lit(s) => out.push_str(s),
                Task::Owned(s) => out.push_str(&s),
                Task::Node(stmt, ind) => {
                    let pad = " ".repeat(ind);
                    match stmt {
                        Stmt::Skip => out.push_str("Core.Stmt.skip"),
                        Stmt::Seq(s1, s2) => {
                            out.push_str("(Core.Stmt.seq\n");
                            out.push_str(&pad);
                            out.push_str("  ");
                            stack.push(Task::Lit(")"));
                            stack.push(Task::Node(s2, ind + 2));
                            stack.push(Task::Owned(format!("\n{pad}  ")));
                            stack.push(Task::Node(s1, ind + 2));
                        }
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
                            let _ = write!(out, "(Core.Stmt.scope [{}]\n{pad}  ", ds.join(", "));
                            stack.push(Task::Lit(")"));
                            stack.push(Task::Node(body, ind + 2));
                        }
                        Stmt::SetLocal(n, e) => {
                            let _ = write!(out, "(Core.Stmt.setLocal {} {})", lean_str(n), e.to_lean());
                        }
                        Stmt::Load(d, a, t) => {
                            let _ = write!(out, "(Core.Stmt.load {} {} {})", lean_str(d), a.to_lean(), t.to_lean());
                        }
                        Stmt::Store(a, t, v) => {
                            let _ = write!(out, "(Core.Stmt.store {} {} {})", a.to_lean(), t.to_lean(), v.to_lean());
                        }
                        Stmt::LoadBitfield(d, b, tag, fld) => {
                            let _ = write!(
                                out,
                                "(Core.Stmt.loadBitfield {} {} {} {})",
                                lean_str(d),
                                b.to_lean(),
                                lean_str(tag),
                                lean_str(fld)
                            );
                        }
                        Stmt::StoreBitfield(b, tag, fld, v) => {
                            let _ = write!(
                                out,
                                "(Core.Stmt.storeBitfield {} {} {} {})",
                                b.to_lean(),
                                lean_str(tag),
                                lean_str(fld),
                                v.to_lean()
                            );
                        }
                        Stmt::Call(dst, cal, args) => {
                            let d = match dst {
                                None => "none".to_string(),
                                Some(s) => format!("(some {})", lean_str(s)),
                            };
                            let a: Vec<String> = args.iter().map(|e| e.to_lean()).collect();
                            let _ = write!(out, "(Core.Stmt.call {d} {} [{}])", cal.to_lean(), a.join(", "));
                        }
                        Stmt::IfElse(c, t, e) => {
                            let _ = write!(out, "(Core.Stmt.ifElse {}\n{pad}  ", c.to_lean());
                            stack.push(Task::Lit(")"));
                            stack.push(Task::Node(e, ind + 2));
                            stack.push(Task::Owned(format!("\n{pad}  ")));
                            stack.push(Task::Node(t, ind + 2));
                        }
                        Stmt::SwitchStmt(c, cs) => {
                            let _ = write!(out, "(Core.Stmt.switchStmt {}\n{pad}  ", c.to_lean());
                            stack.push(Task::Lit(")"));
                            stack.push(Task::Node(cs, ind + 2));
                        }
                        Stmt::SwitchCase(k, b, next) => {
                            let ks = match k {
                                Some(v) => format!("(some ({v} : Int))"),
                                None => "none".to_string(),
                            };
                            let _ = write!(out, "(Core.Stmt.switchCase {ks}\n{pad}  ");
                            stack.push(Task::Lit(")"));
                            stack.push(Task::Node(next, ind + 2));
                            stack.push(Task::Owned(format!("\n{pad}  ")));
                            stack.push(Task::Node(b, ind + 2));
                        }
                        Stmt::WhileLoop(c, b) => {
                            let _ = write!(out, "(Core.Stmt.whileLoop {}\n{pad}  ", c.to_lean());
                            stack.push(Task::Lit(")"));
                            stack.push(Task::Node(b, ind + 2));
                        }
                        Stmt::Break => out.push_str("Core.Stmt.breakStmt"),
                        Stmt::Continue => out.push_str("Core.Stmt.continueStmt"),
                        Stmt::Goto(l) => {
                            let _ = write!(out, "(Core.Stmt.gotoStmt {})", lean_str(l));
                        }
                        Stmt::Label(l, b) => {
                            let _ = write!(out, "(Core.Stmt.labelStmt {} ", lean_str(l));
                            stack.push(Task::Lit(")"));
                            stack.push(Task::Node(b, ind + 2));
                        }
                        Stmt::Return(None) => out.push_str("(Core.Stmt.returnStmt none)"),
                        Stmt::Return(Some(e)) => {
                            let _ = write!(out, "(Core.Stmt.returnStmt (some {}))", e.to_lean());
                        }
                    }
                }
            }
        }
        out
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
enum GlobalInit {
    Zero,
    Expr(Expr),
    List(Vec<GlobalInit>),
    UnionField(String, Box<GlobalInit>),
}

impl GlobalInit {
    fn to_lean(&self) -> String {
        match self {
            GlobalInit::Zero => "Core.GlobalInit.zero".to_string(),
            GlobalInit::Expr(e) => format!("(Core.GlobalInit.expr {})", e.to_lean()),
            GlobalInit::List(es) => {
                let mut acc = "Core.GlobalInit.nil".to_string();
                for e in es.iter().rev() {
                    acc = format!("(Core.GlobalInit.cons {} {acc})", e.to_lean());
                }
                acc
            }
            GlobalInit::UnionField(f, v) => {
                format!("(Core.GlobalInit.unionField {} {})", lean_str(f), v.to_lean())
            }
        }
    }

    fn max_depth(&self) -> usize {
        match self {
            GlobalInit::Zero | GlobalInit::Expr(_) => 1,
            GlobalInit::List(es) => es.len() + es.iter().map(|e| e.max_depth()).max().unwrap_or(0),
            GlobalInit::UnionField(_, v) => 1 + v.max_depth(),
        }
    }
}

fn is_system_header(path: &str) -> bool {
    path.starts_with("/usr/include/")
        || path.starts_with("/usr/lib/")
        || path.starts_with("/usr/local/include/")
        || path.starts_with("/opt/homebrew/")
        || path.starts_with("/nix/store/")
        || path.starts_with("/Library/")
}

fn collect_decl_refs(root: &JsonValue, out: &mut Vec<String>) {
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        match node {
            JsonValue::Object(entries) => {
                if node.get_str("kind") == Some("DeclRefExpr") {
                    if let Some(name) = node.get("referencedDecl").and_then(|d| d.get_str("name")) {
                        out.push(name.to_string());
                    }
                }
                for (_, v) in entries {
                    stack.push(v);
                }
            }
            JsonValue::Array(items) => {
                for it in items {
                    stack.push(it);
                }
            }
            _ => {}
        }
    }
}

fn is_const_ty(ty: &CTy) -> bool {
    match ty {
        CTy::Const(_) => true,
        CTy::Array(inner, _) => is_const_ty(inner),
        _ => false,
    }
}

fn builtin_callee_name(mut node: &JsonValue) -> Option<&str> {
    loop {
        match node.get_str("kind") {
            Some("ImplicitCastExpr") | Some("ParenExpr") => {
                node = node.get_array("inner")?.first()?;
            }
            Some("DeclRefExpr") => {
                return node.get("referencedDecl")?.get_str("name");
            }
            _ => return None,
        }
    }
}

fn is_unsigned_int_ty(ty: &CTy) -> bool {
    matches!(ty, CTy::Int("u8" | "u16" | "u32" | "u64") | CTy::Bool)
}

fn int_kind_bounds(k: &str) -> Option<(i128, i128)> {
    match k {
        "i8" => Some((i8::MIN as i128, i8::MAX as i128)),
        "u8" => Some((0, u8::MAX as i128)),
        "i16" => Some((i16::MIN as i128, i16::MAX as i128)),
        "u16" => Some((0, u16::MAX as i128)),
        "i32" => Some((i32::MIN as i128, i32::MAX as i128)),
        "u32" => Some((0, u32::MAX as i128)),
        "i64" => Some((i64::MIN as i128, i64::MAX as i128)),
        "u64" => Some((0, u64::MAX as i128)),
        _ => None,
    }
}

#[derive(Debug, Clone)]
struct GlobalDef {
    is_static: bool,
    name: String,
    ty: CTy,
    is_const: bool,
    init: Option<GlobalInit>,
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

/// Sanitize Clang anonymous/unnamed record tags into deterministic Lean-safe identifiers.
/// Example: `SingleRequest::(unnamed at build/upstream/curl/lib/request.h:105:3)` -> `SingleRequest__anon_105_3`.
pub fn sanitize_record_tag(raw: &str) -> String {
    let trimmed = raw.trim();
    if !trimmed.contains('(') && !trimmed.contains(':') && !trimmed.contains(' ') {
        return trimmed.to_string();
    }
    let prefix = if let Some((p, _)) = trimmed.split_once("::(") {
        p.chars()
            .filter(|c| c.is_ascii_alphanumeric() || *c == '_')
            .collect::<String>()
    } else {
        String::new()
    };
    // Extract trailing `:LINE:COL)` numbers
    let inside = trimmed
        .rsplit_once('(')
        .map(|(_, r)| r.trim_end_matches(')'))
        .unwrap_or(trimmed);
    let mut parts = inside.rsplit(':');
    let col = parts.next().and_then(|s| s.trim().parse::<usize>().ok());
    let line = parts.next().and_then(|s| s.trim().parse::<usize>().ok());
    match (prefix.is_empty(), line, col) {
        (false, Some(l), Some(c)) => format!("{prefix}__anon_{l}_{c}"),
        (true, Some(l), Some(c)) => format!("__anon_{l}_{c}"),
        _ => {
            let clean: String = trimmed
                .chars()
                .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
                .collect();
            format!("__anon_{clean}")
        }
    }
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
        let (is_union, raw_tag) = if let Some(t) = hdr_trim.strip_prefix("struct ") {
            (false, t.trim())
        } else if let Some(t) = hdr_trim.strip_prefix("union ") {
            (true, t.trim())
        } else if !hdr_trim.is_empty() && !hdr_trim.contains(' ') && !hdr_trim.starts_with('[') {
            (false, hdr_trim)
        } else {
            i += 1;
            continue;
        };
        let tag = sanitize_record_tag(raw_tag);
        let mut fields = Vec::new();
        let mut size = 0usize;
        let mut align = 1usize;
        let mut anon_stack: Vec<(usize, bool, Vec<InitSlot>)> = Vec::new();
        let mut root_slots: Vec<InitSlot> = Vec::new();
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
                } else {
                    let indent = rhs.len() - rhs.trim_start_matches(' ').len();
                    while anon_stack.last().is_some_and(|(p, _, _)| indent <= *p) {
                        let (_, iu, sl) = anon_stack.pop().unwrap();
                        let node = InitSlot::AnonRecord {
                            is_union: iu,
                            slots: sl,
                        };
                        if let Some((_, _, parent)) = anon_stack.last_mut() {
                            parent.push(node);
                        } else {
                            root_slots.push(node);
                        }
                    }
                    let is_visible = indent == 3
                        || anon_stack.last().is_some_and(|(p, _, _)| indent == p + 2);
                    if is_visible {
                        let is_anon = rhs_trim.ends_with(')')
                            && (rhs_trim.contains("(unnamed at ")
                                || rhs_trim.contains("(anonymous at "));
                        if is_anon {
                            let anon_is_union = rhs_trim.starts_with("union ");
                            anon_stack.push((indent, anon_is_union, Vec::new()));
                        } else {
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
                            if bit_offset.is_some() && rhs.ends_with(' ') {
                                i += 1;
                                continue;
                            }
                            if let Ok(offset) = off_str.parse::<usize>() {
                                if let Some((ty_str, fname)) = split_field_decl(rhs_trim) {
                                    if !fname.is_empty()
                                        && !fname.contains('(')
                                        && !fname.contains(')')
                                        && !fname.contains(':')
                                    {
                                        let fidx = fields.len();
                                        fields.push(RecordField {
                                            name: fname,
                                            offset,
                                            raw_ty: ty_str,
                                            bit_offset,
                                        });
                                        if let Some((_, _, parent)) = anon_stack.last_mut() {
                                            parent.push(InitSlot::Field(fidx));
                                        } else {
                                            root_slots.push(InitSlot::Field(fidx));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            i += 1;
        }
        while let Some((_, iu, sl)) = anon_stack.pop() {
            let node = InitSlot::AnonRecord {
                is_union: iu,
                slots: sl,
            };
            if let Some((_, _, parent)) = anon_stack.last_mut() {
                parent.push(node);
            } else {
                root_slots.push(node);
            }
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
                    init_tree: root_slots,
                },
            );
        }
    }
    map
}

fn split_field_decl(s: &str) -> Option<(String, String)> {
    // Handles `struct curl_slist * first`, `char data[16]`, `unsigned short ws_col`,
    // `int (*fn)(int)`, and Clang's layout dump format `int (*)(int) fn`.
    let s = s.trim();
    if let Some(pidx) = s.find("(*") {
        let start = pidx + 2;
        let end = s[start..].find(')')? + start;
        let inside = s[start..end].trim();
        if !inside.is_empty() && inside != "const" {
            let name = inside.to_string();
            let ty = format!("{}(*){}", &s[..pidx], &s[end + 1..]);
            return Some((ty, name));
        }
        // Clang record layout prints `int (*)(int) fn` with field name after trailing space
        let last_space = s.rfind(' ')?;
        let left = s[..last_space].trim();
        let right = s[last_space + 1..].trim();
        if !right.is_empty() && !right.contains(')') {
            return Some((left.to_string(), right.to_string()));
        }
    }
    let last_space = s.rfind(' ')?;
    let (left, right) = (&s[..last_space], &s[last_space + 1..]);
    if let Some(bracket) = right.find('[') {
        let name = right[..bracket].to_string();
        let dims = &right[bracket..];
        Some((format!("{left} {dims}"), name))
    } else {
        let fname = right.trim();
        if matches!(
            fname,
            "int" | "char" | "short" | "long" | "signed" | "unsigned" | "_Bool" | "bool" | "void" | "float" | "double"
        ) {
            return None;
        }
        Some((left.trim().to_string(), fname.to_string()))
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
                "__attribute__" | "__attribute"
            ) {
                while i < bytes.len() && bytes[i].is_ascii_whitespace() {
                    i += 1;
                }
                if i < bytes.len() && bytes[i] == b'(' {
                    let mut depth = 0usize;
                    while i < bytes.len() {
                        match bytes[i] {
                            b'(' => depth += 1,
                            b')' => {
                                depth = depth.saturating_sub(1);
                                if depth == 0 {
                                    i += 1;
                                    break;
                                }
                            }
                            _ => {}
                        }
                        i += 1;
                    }
                }
                continue;
            }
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

    // `_Atomic(T)` wrapper
    if let Some(rest) = s.strip_prefix("_Atomic(") {
        if let Some(inner) = rest.strip_suffix(')') {
            if find_top_open_paren(s) == Some(7) {
                return parse_ctype_with(inner, typedefs);
            }
        }
    }
    if let Some(rest) = s.strip_prefix("_Atomic ") {
        return parse_ctype_with(rest, typedefs);
    }

    // Function pointer `RET (*)(PARAMS)` / `RET (*const)(PARAMS)` / array of fn pointers `RET (*[N])(PARAMS)`
    // or pointer to array `ELEM (*)[N]...` — ONLY match `(*` at top-level paren depth 0 so a
    // function type taking a fn-pointer param like `void (int, void (*)(void *))` is NOT misparsed!
    if let Some(idx) = find_top_paren_star(s) {
        if let Some(end_paren) = find_matching_close_paren(s, idx) {
            let mid = s[idx + 2..end_paren].trim();
            let ret_str = s[..idx].trim();
            let rest = s[end_paren + 1..].trim();
            let rest_single_paren = rest.starts_with('(')
                && rest.ends_with(')')
                && find_top_open_paren(rest) == Some(0);
            if mid.is_empty() || mid == "const" {
                let is_const = mid == "const";
                if rest_single_paren {
                    let inner = &rest[1..rest.len() - 1];
                    let (params, variadic) = parse_param_list(inner, typedefs);
                    let fp = CTy::FnPtr {
                        ret: Box::new(parse_ctype_with(ret_str, typedefs)),
                        params,
                        variadic,
                    };
                    return if is_const { CTy::Const(Box::new(fp)) } else { fp };
                } else if rest.starts_with('[') && rest.ends_with(']') {
                    let arr = parse_ctype_with(&format!("{ret_str} {rest}"), typedefs);
                    let p = CTy::Ptr(Box::new(arr));
                    return if is_const { CTy::Const(Box::new(p)) } else { p };
                }
            } else if matches!(mid, "*" | "* const" | "*const" | "const *" | "const * const" | "const *const") {
                let outer_const = mid.ends_with("const");
                let inner_const = mid.starts_with("const");
                if rest_single_paren {
                    let inner = &rest[1..rest.len() - 1];
                    let (params, variadic) = parse_param_list(inner, typedefs);
                    let fp = CTy::FnPtr {
                        ret: Box::new(parse_ctype_with(ret_str, typedefs)),
                        params,
                        variadic,
                    };
                    let inner_ty = if inner_const { CTy::Const(Box::new(fp)) } else { fp };
                    let p = CTy::Ptr(Box::new(inner_ty));
                    return if outer_const { CTy::Const(Box::new(p)) } else { p };
                }
            } else {
                let (arr_const, mid_arr) = if let Some(r) = mid.strip_prefix("const") {
                    (true, r.trim())
                } else {
                    (false, mid)
                };
                if mid_arr.starts_with('[')
                    && mid_arr.ends_with(']')
                    && rest_single_paren
                {
                    if let Ok(n) = mid_arr[1..mid_arr.len() - 1].trim().parse::<usize>() {
                        let inner = &rest[1..rest.len() - 1];
                        let (params, variadic) = parse_param_list(inner, typedefs);
                        let fp = CTy::FnPtr {
                            ret: Box::new(parse_ctype_with(ret_str, typedefs)),
                            params,
                            variadic,
                        };
                        let elem = if arr_const { CTy::Const(Box::new(fp)) } else { fp };
                        return CTy::Array(Box::new(elem), n);
                    }
                }
            }
        }
    }

    // Function type `RET (PARAMS)` — skip anonymous record tags `(unnamed at ...)` / `(anonymous at ...)`!
    if s.ends_with(')') {
        if let Some(pidx) = find_top_open_paren(s) {
            let ret_str = s[..pidx].trim();
            let inner = &s[pidx + 1..s.len() - 1];
            let is_anon_rec = inner.starts_with("unnamed ") || inner.starts_with("anonymous ");
            if !ret_str.is_empty() && !is_anon_rec && ret_str != "_Atomic" {
                let (params, variadic) = parse_param_list(inner, typedefs);
                return CTy::FnPtr {
                    ret: Box::new(parse_ctype_with(ret_str, typedefs)),
                    params,
                    variadic,
                };
            }
        }
    }

    // Array suffix `[N]` (peel outermost/leftmost `[N]` so `int [3][4]` => `Array(Array(i32, 4), 3)`)
    if s.ends_with(']') {
        if let Some(open) = s.find('[') {
            if let Some(rel_close) = s[open..].find(']') {
                let close = open + rel_close;
                let inside = s[open + 1..close].trim();
                if let Ok(n) = inside.parse::<usize>() {
                    let elem_str = format!("{}{}", s[..open].trim_end(), &s[close + 1..]);
                    let elem = parse_ctype_with(&elem_str, typedefs);
                    return CTy::Array(Box::new(elem), n);
                }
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
        if let Some(fn_ty) = typedefs.get(&format!("__bare_fn:{}", base.trim())) {
            return CTy::Const(Box::new(fn_ty.clone()));
        }
        return CTy::Const(Box::new(CTy::Ptr(Box::new(parse_ctype_with(base, typedefs)))));
    }

    // Pointer suffix `*`
    if let Some(base) = s.strip_suffix('*') {
        if let Some(fn_ty) = typedefs.get(&format!("__bare_fn:{}", base.trim())) {
            return fn_ty.clone();
        }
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
        return CTy::Struct(sanitize_record_tag(tag));
    }
    if let Some(tag) = s.strip_prefix("union ") {
        return CTy::Union(sanitize_record_tag(tag));
    }
    if s.starts_with("enum ") {
        if let Some(resolved) = typedefs.get(s) {
            return resolved.clone();
        }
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
        "__int128" | "signed __int128" | "__int128_t" => CTy::Int("i128"),
        "unsigned __int128" | "__uint128_t" => CTy::Int("u128"),
        "float" => CTy::Flt("f32"),
        "double" | "long double" => CTy::Flt("f64"),
        _ => CTy::Int("i32"),
    }
}

#[cfg(test)]
pub fn parse_ctype(raw: &str) -> CTy {
    parse_ctype_with(raw, &HashMap::new())
}

fn find_top_paren_star(s: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    let mut depth = 0usize;
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'(' => {
                if depth == 0 && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
                    return Some(i);
                }
                depth += 1;
            }
            b')' => {
                depth = depth.saturating_sub(1);
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn find_matching_close_paren(s: &str, open_idx: usize) -> Option<usize> {
    let bytes = s.as_bytes();
    let mut depth = 0usize;
    for (i, &b) in bytes.iter().enumerate().skip(open_idx) {
        match b {
            b'(' => depth += 1,
            b')' => {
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
        CTy::Int("i128" | "u128") => Some(16),
        CTy::Array(elem, n) => sizeof_ctype(elem, layouts).map(|e| e * n),
        CTy::Struct(tag) | CTy::Union(tag) => layouts.get(tag).map(|l| l.size),
        _ => None,
    }
}

fn parse_c_int_literal(s: &str) -> i128 {
    let trimmed = s.trim_end_matches(|c| matches!(c, 'u' | 'U' | 'l' | 'L'));
    if let Some(hex) = trimmed.strip_prefix("0x").or_else(|| trimmed.strip_prefix("0X")) {
        i128::from_str_radix(hex, 16)
            .or_else(|_| u128::from_str_radix(hex, 16).map(|u| u as i128))
            .unwrap_or(0)
    } else if trimmed.len() > 1 && trimmed.starts_with('0') {
        i128::from_str_radix(&trimmed[1..], 8)
            .or_else(|_| u128::from_str_radix(&trimmed[1..], 8).map(|u| u as i128))
            .unwrap_or(0)
    } else {
        trimmed
            .parse::<i128>()
            .or_else(|_| trimmed.parse::<u128>().map(|u| u as i128))
            .unwrap_or(0)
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
                b'0'..=b'7' => {
                    let mut v = (bytes[i] - b'0') as u8;
                    let mut cnt = 1;
                    while i + 1 < bytes.len() && cnt < 3 {
                        let c = bytes[i + 1];
                        if (b'0'..=b'7').contains(&c) {
                            v = v.wrapping_mul(8).wrapping_add(c - b'0');
                            i += 1;
                            cnt += 1;
                        } else {
                            break;
                        }
                    }
                    out.push(v);
                }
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

fn parse_c_float_bits(raw: &str, ty: &CTy) -> (&'static str, u64) {
    let trimmed = raw.trim().trim_end_matches(|c| matches!(c, 'f' | 'F' | 'l' | 'L'));
    match ty.unqual() {
        CTy::Flt("f32") => {
            let v: f32 = trimmed.parse().unwrap_or(0.0);
            ("f32", v.to_bits() as u64)
        }
        _ => {
            let v: f64 = trimmed.parse().unwrap_or(0.0);
            ("f64", v.to_bits())
        }
    }
}

fn one_expr_for_type(ty: &CTy) -> Expr {
    match ty.unqual() {
        CTy::Flt("f32") => Expr::FltLit("f32", 1.0_f32.to_bits() as u64),
        CTy::Flt("f64") => Expr::FltLit("f64", 1.0_f64.to_bits()),
        _ => Expr::IntLit(int_kind_of(ty), 1),
    }
}

fn normalize_int_for_kind(v: i128, k: &str) -> i128 {
    match k {
        "i8" => v as i8 as i128,
        "u8" => v as u8 as i128,
        "i16" => v as i16 as i128,
        "u16" => v as u16 as i128,
        "i32" => v as i32 as i128,
        "u32" => v as u32 as i128,
        "i64" => v as i64 as i128,
        "u64" => v as u64 as i128,
        _ => v,
    }
}

fn zero_expr_for_type(ty: &CTy) -> Expr {
    match ty.unqual() {
        CTy::Bool => Expr::Cast(CTy::Bool, Box::new(Expr::IntLit("i32", 0))),
        CTy::Int(k) => Expr::IntLit(k, 0),
        CTy::Flt(k) => Expr::FltLit(k, 0),
        CTy::Ptr(p) => Expr::NullPtr((**p).clone()),
        CTy::FnPtr { .. } => Expr::Cast(ty.unqual().clone(), Box::new(Expr::IntLit("i32", 0))),
        _ => Expr::IntLit("i32", 0),
    }
}

fn compute_offsetof(
    root_ty: &CTy,
    member_path: &str,
    layouts: &HashMap<String, RecordLayout>,
    typedefs: &HashMap<String, CTy>,
) -> Option<usize> {
    let mut cur_ty = root_ty.unqual().clone();
    let mut total = 0usize;
    for part in member_path.split('.') {
        let part = part.trim();
        let (fname, arr_idx) = if let Some(b) = part.find('[') {
            let idx = part[b + 1..].trim_end_matches(']').trim().parse::<usize>().ok()?;
            (part[..b].trim(), Some(idx))
        } else {
            (part, None)
        };
        let tag = cur_ty.record_tag()?;
        let lay = layouts.get(&tag)?;
        let fld = lay.fields.iter().find(|f| f.name == fname)?;
        total += fld.offset;
        cur_ty = parse_ctype_with(&fld.raw_ty, typedefs).unqual().clone();
        if let Some(idx) = arr_idx {
            if let CTy::Array(elem, _) = cur_ty {
                total += idx * sizeof_ctype(&elem, layouts)?;
                cur_ty = (*elem).unqual().clone();
            } else {
                return None;
            }
        }
    }
    Some(total)
}

fn stmt_has_top_continue(node: &JsonValue) -> bool {
    match node.get_str("kind").unwrap_or("") {
        "ContinueStmt" => true,
        "WhileStmt" | "DoStmt" | "ForStmt" => false,
        _ => node
            .get_array("inner")
            .map(|cs| cs.iter().any(stmt_has_top_continue))
            .unwrap_or(false),
    }
}

fn stmt_contains_label(node: &JsonValue) -> bool {
    match node.get_str("kind").unwrap_or("") {
        "LabelStmt" => true,
        _ => node
            .get_array("inner")
            .map(|cs| cs.iter().any(stmt_contains_label))
            .unwrap_or(false),
    }
}

fn collect_bitfield_and_enum_ids(
    root: &JsonValue,
    bitfields: &mut HashSet<String>,
    enum_consts: &mut HashMap<String, i128>,
) {
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        match node.get_str("kind").unwrap_or("") {
            "FieldDecl" => {
                if node.get_bool("isBitfield").unwrap_or(false) {
                    if let Some(id) = node.get_str("id") {
                        bitfields.insert(id.to_string());
                    }
                }
            }
            "EnumDecl" => {
                let mut next_val: i128 = 0;
                for c in node.get_array("inner").unwrap_or(&[]) {
                    if c.get_str("kind") == Some("EnumConstantDecl") {
                        if let Some(cname) = c.get_str("name") {
                            if let Some(init) = find_var_init(c) {
                                let empty_td = HashMap::new();
                                let empty_lay = HashMap::new();
                                if let Some(v) = eval_const_expr(init, enum_consts, &empty_td, &empty_lay) {
                                    next_val = v;
                                }
                            }
                            if let Some(cid) = c.get_str("id") {
                                enum_consts.insert(format!("__id:{cid}"), next_val);
                            }
                            enum_consts.insert(cname.to_string(), next_val);
                            next_val += 1;
                        }
                    }
                }
            }
            _ => {}
        }
        if let Some(cs) = node.get_array("inner") {
            for c in cs.iter().rev() {
                stack.push(c);
            }
        }
    }
}

pub struct CoreConfig {
    pub source_name: String,
    pub namespace: String,
    pub tu_name: String,
    pub c_name: String,
    pub includes: Vec<String>,
    pub layouts: HashMap<String, RecordLayout>,
    pub offsetofs: HashMap<String, (String, String)>,
    pub emit_json: bool,
}

struct FnLowerCtx<'a> {
    tu_id: &'a str,
    cur_fn_name: &'a str,
    static_fns: &'a HashSet<String>,
    static_globals: &'a HashSet<String>,
    enum_consts: &'a HashMap<String, i128>,
    typedefs: &'a HashMap<String, CTy>,
    fn_sigs: &'a HashMap<String, (CTy, Vec<CTy>, bool)>,
    layouts: &'a HashMap<String, RecordLayout>,
    bitfield_ids: &'a HashSet<String>,
    offsetofs: &'a HashMap<String, (String, String)>,
    used_tags: &'a mut BTreeSet<String>,
    const_asserts: &'a mut BTreeMap<String, i128>,
    ext_protos: &'a mut BTreeMap<String, FnProto>,
    hoisted_globals: &'a mut Vec<GlobalDef>,
    local_static_map: HashMap<String, String>,
    label_names: HashMap<String, String>,
    local_set: HashSet<String>,
    block_decls: HashSet<String>,
    addr_taken: HashSet<String>,
    locals: Vec<LocalDecl>,
    tmp_idx: usize,
    opaque_vals: Vec<Expr>,
}

impl<'a> FnLowerCtx<'a> {
    fn fresh_tmp(&mut self, ty: CTy) -> String {
        let name = format!("__t{}", self.tmp_idx);
        self.tmp_idx += 1;
        self.local_set.insert(name.clone());
        self.block_decls.insert(name.clone());
        self.locals.push(LocalDecl {
            name: name.clone(),
            ty: ty.unqual().clone(),
            is_address_taken: false,
        });
        name
    }

    fn fresh_addr_tmp(&mut self, ty: CTy) -> String {
        let name = format!("__t{}", self.tmp_idx);
        self.tmp_idx += 1;
        self.local_set.insert(name.clone());
        self.block_decls.insert(name.clone());
        self.addr_taken.insert(name.clone());
        self.locals.push(LocalDecl {
            name: name.clone(),
            ty: ty.unqual().clone(),
            is_address_taken: true,
        });
        name
    }

    fn unwrap_parens<'b>(&self, mut node: &'b JsonValue) -> &'b JsonValue {
        while node.get_str("kind") == Some("ParenExpr") {
            if let Some(c) = node.get_array("inner").and_then(|v| v.first()) {
                node = c;
            } else {
                break;
            }
        }
        node
    }

    fn is_bitfield_member(&self, node: &JsonValue) -> bool {
        let n = self.unwrap_parens(node);
        if n.get_str("kind") != Some("MemberExpr") {
            return false;
        }
        if let Some(mid) = n.get_str("referencedMemberDecl") {
            if self.bitfield_ids.contains(mid) {
                return true;
            }
        }
        if let (Some(fname), Some(base_n)) = (
            n.get_str("name"),
            n.get_array("inner").and_then(|v| v.first()),
        ) {
            let base_ty = type_from_node(base_n, self.typedefs);
            if let Some(tag) = base_ty.record_tag() {
                if let Some(lay) = self.layouts.get(&tag) {
                    if let Some(fl) = lay.fields.iter().find(|f| f.name == fname) {
                        return fl.bit_offset.is_some();
                    }
                }
            }
        }
        false
    }

    fn lower_member_base(
        &mut self,
        node: &JsonValue,
    ) -> Result<(Vec<Stmt>, Expr, String, String, CTy), String> {
        let n = self.unwrap_parens(node);
        let ty = type_from_node(n, self.typedefs);
        let field = n.get_str("name").ok_or("MemberExpr missing name")?.to_string();
        let is_arrow = n.get_bool("isArrow").unwrap_or(false);
        let base_node = n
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
        Ok((pre, base_ptr, tag, field, ty))
    }

    fn emit_memset_zero(&mut self, addr: Expr, sz: usize) -> Stmt {
        let memset_params = vec![
            CTy::Ptr(Box::new(CTy::Void)),
            CTy::Int("i32"),
            CTy::Int("u64"),
        ];
        self.ext_protos
            .entry("memset".to_string())
            .or_insert_with(|| FnProto {
                name: "memset".to_string(),
                ret_ty: CTy::Ptr(Box::new(CTy::Void)),
                params: memset_params.clone(),
                variadic: false,
            });
        Stmt::Call(
            None,
            Expr::AddrOfFn {
                tu: None,
                name: "memset".to_string(),
                ret: CTy::Ptr(Box::new(CTy::Void)),
                params: memset_params,
                variadic: false,
            },
            vec![
                Expr::Cast(CTy::Ptr(Box::new(CTy::Void)), Box::new(addr)),
                Expr::IntLit("i32", 0),
                Expr::IntLit("u64", sz as i128),
            ],
        )
    }

    fn is_zero_init_node(node: &JsonValue) -> bool {
        match node.get_str("kind").unwrap_or("") {
            "ImplicitValueInitExpr" => true,
            "IntegerLiteral" => parse_c_int_literal(node.get_str("value").unwrap_or("0")) == 0,
            "CharacterLiteral" => node.get_i64("value").unwrap_or(0) == 0,
            "FloatingLiteral" => {
                node.get_str("value")
                    .and_then(|s| s.trim_end_matches(|c| matches!(c, 'f' | 'F' | 'l' | 'L')).parse::<f64>().ok())
                    .map(|v| v == 0.0 && !v.is_sign_negative())
                    .unwrap_or(false)
            }
            "ImplicitCastExpr" | "CStyleCastExpr" | "ParenExpr" | "ConstantExpr" => {
                if node.get_str("castKind") == Some("NullToPointer") {
                    return true;
                }
                node.get_array("inner")
                    .and_then(|v| v.first())
                    .map(Self::is_zero_init_node)
                    .unwrap_or(false)
            }
            "InitListExpr" => node
                .get_array("inner")
                .map(|v| v.iter().all(Self::is_zero_init_node))
                .unwrap_or(true),
            _ => false,
        }
    }

    fn lower_init_into_lvalue(
        &mut self,
        addr: Expr,
        ty: &CTy,
        init: &JsonValue,
        already_zeroed: bool,
    ) -> Result<Vec<Stmt>, String> {
        let mut stmts = Vec::new();
        let ikind = init.get_str("kind").unwrap_or("");
        if ikind == "ImplicitValueInitExpr" {
            if !already_zeroed {
                match ty.unqual() {
                    CTy::Struct(_) | CTy::Union(_) | CTy::Array(_, _) => {
                        if let Some(sz) = sizeof_ctype(ty, self.layouts) {
                            stmts.push(self.emit_memset_zero(addr, sz));
                        }
                    }
                    _ => {
                        stmts.push(Stmt::Store(addr, ty.unqual().clone(), zero_expr_for_type(ty)));
                    }
                }
            }
            return Ok(stmts);
        }
        if ikind == "StringLiteral" {
            if let CTy::Array(elem, n) = ty.unqual() {
                if matches!(elem.unqual(), CTy::Int("i8" | "u8")) {
                    let bytes = unescape_c_string(init.get_str("value").unwrap_or("\"\""));
                    if !already_zeroed {
                        stmts.push(self.emit_memset_zero(addr.clone(), *n));
                    }
                    let ek = match elem.unqual() {
                        CTy::Int(k) => *k,
                        _ => "i8",
                    };
                    for (idx, b) in bytes.iter().take(*n).enumerate() {
                        if *b != 0 {
                            let elem_addr = Expr::PtrAdd(
                                Box::new(addr.clone()),
                                (**elem).clone(),
                                Box::new(Expr::IntLit("i64", idx as i128)),
                            );
                            stmts.push(Stmt::Store(
                                elem_addr,
                                (**elem).unqual().clone(),
                                Expr::IntLit(ek, *b as i128),
                            ));
                        }
                    }
                    return Ok(stmts);
                }
            }
        }
        if ikind == "InitListExpr" {
            let elems = init_list_elems(init);
            match ty.unqual() {
                CTy::Array(elem_ty, n) => {
                    let needs_zero = !already_zeroed
                        && (elems.len() < *n
                            || elems.iter().any(Self::is_zero_init_node)
                            || init.get("array_filler").is_some());
                    if needs_zero {
                        if let Some(sz) = sizeof_ctype(ty, self.layouts) {
                            stmts.push(self.emit_memset_zero(addr.clone(), sz));
                        }
                    }
                    let z = already_zeroed || needs_zero;
                    for (idx, el) in elems.iter().enumerate() {
                        if z && Self::is_zero_init_node(el) {
                            continue;
                        }
                        let elem_addr = Expr::PtrAdd(
                            Box::new(addr.clone()),
                            (**elem_ty).clone(),
                            Box::new(Expr::IntLit("i64", idx as i128)),
                        );
                        stmts.extend(self.lower_init_into_lvalue(elem_addr, elem_ty, el, z)?);
                    }
                    return Ok(stmts);
                }
                CTy::Struct(tag) => {
                    self.used_tags.insert(tag.clone());
                    let lay = self.layouts.get(tag).cloned();
                    let needs_zero = !already_zeroed;
                    if needs_zero {
                        if let Some(ref l) = lay {
                            stmts.push(self.emit_memset_zero(addr.clone(), l.size));
                        }
                    }
                    if let Some(l) = lay {
                        stmts.extend(self.lower_init_slots(&addr, tag, &l.fields, &l.init_tree, elems)?);
                    }
                    return Ok(stmts);
                }
                CTy::Union(tag) => {
                    self.used_tags.insert(tag.clone());
                    let lay = self.layouts.get(tag).cloned();
                    if !already_zeroed {
                        if let Some(ref l) = lay {
                            stmts.push(self.emit_memset_zero(addr.clone(), l.size));
                        }
                    }
                    let fname_opt = init
                        .get("field")
                        .and_then(|f| f.get_str("name"))
                        .map(|s| s.to_string())
                        .or_else(|| {
                            lay.as_ref()
                                .and_then(|l| l.fields.first())
                                .map(|f| f.name.clone())
                        });
                    if let (Some(fname), Some(el)) = (fname_opt, elems.first()) {
                        if !Self::is_zero_init_node(el) {
                            let fty = lay
                                .as_ref()
                                .and_then(|l| l.fields.iter().find(|f| f.name == fname))
                                .map(|f| parse_ctype_with(&f.raw_ty, self.typedefs))
                                .unwrap_or_else(|| type_from_node(el, self.typedefs));
                            let faddr = Expr::FieldAddr(Box::new(addr), tag.clone(), fname);
                            stmts.extend(self.lower_init_into_lvalue(faddr, &fty, el, true)?);
                        }
                    }
                    return Ok(stmts);
                }
                _ => {
                    if let Some(first) = elems.first() {
                        return self.lower_init_into_lvalue(addr, ty, first, already_zeroed);
                    }
                    if !already_zeroed {
                        stmts.push(Stmt::Store(addr, ty.unqual().clone(), zero_expr_for_type(ty)));
                    }
                    return Ok(stmts);
                }
            }
        }
        // Struct/union copy:
        // - If `init` is a ternary `c ? a : b`, branch directly into `addr` without aggregate rvalues.
        // - If `init` is an lvalue or compound literal, use `memcpy(&dst, &src, sz)` directly without
        //   emitting an illegal scalar `Stmt::Load` of an aggregate type.
        if matches!(ty.unqual(), CTy::Struct(_) | CTy::Union(_)) {
            if let Some(sz) = sizeof_ctype(ty, self.layouts) {
                let mut src_node = init;
                loop {
                    match src_node.get_str("kind").unwrap_or("") {
                        "ParenExpr" => {
                            if let Some(c) = src_node.get_array("inner").and_then(|v| v.first()) {
                                src_node = c;
                                continue;
                            }
                        }
                        "ImplicitCastExpr" if src_node.get_str("castKind") == Some("LValueToRValue") => {
                            if let Some(c) = src_node.get_array("inner").and_then(|v| v.first()) {
                                src_node = c;
                                continue;
                            }
                        }
                        _ => {}
                    }
                    break;
                }
                if src_node.get_str("kind") == Some("ConditionalOperator") {
                    if let Some(cs) = src_node.get_array("inner") {
                        if cs.len() >= 3 {
                            let (pre_c, ce) = self.lower_expr(&cs[0])?;
                            stmts.extend(pre_c);
                            let ts = self.lower_init_into_lvalue(addr.clone(), ty, &cs[1], already_zeroed)?;
                            let es = self.lower_init_into_lvalue(addr, ty, &cs[2], already_zeroed)?;
                            stmts.push(Stmt::IfElse(ce, Box::new(Stmt::seq_all(ts)), Box::new(Stmt::seq_all(es))));
                            return Ok(stmts);
                        }
                    }
                }
                let is_lval = matches!(
                    src_node.get_str("kind").unwrap_or(""),
                    "DeclRefExpr" | "MemberExpr" | "ArraySubscriptExpr" | "CompoundLiteralExpr" | "UnaryOperator"
                );
                let (pre, src_ptr) = if is_lval {
                    let (p, sp, _) = self.lower_lvalue(src_node)?;
                    (p, sp)
                } else {
                    self.lower_expr(init)?
                };
                stmts.extend(pre);
                let memmove_params = vec![
                    CTy::Ptr(Box::new(CTy::Void)),
                    CTy::Ptr(Box::new(CTy::Const(Box::new(CTy::Void)))),
                    CTy::Int("u64"),
                ];
                self.ext_protos
                    .entry("memmove".to_string())
                    .or_insert_with(|| FnProto {
                        name: "memmove".to_string(),
                        ret_ty: CTy::Ptr(Box::new(CTy::Void)),
                        params: memmove_params.clone(),
                        variadic: false,
                    });
                stmts.push(Stmt::Call(
                    None,
                    Expr::AddrOfFn {
                        tu: None,
                        name: "memmove".to_string(),
                        ret: CTy::Ptr(Box::new(CTy::Void)),
                        params: memmove_params,
                        variadic: false,
                    },
                    vec![
                        Expr::Cast(CTy::Ptr(Box::new(CTy::Void)), Box::new(addr)),
                        Expr::Cast(
                            CTy::Ptr(Box::new(CTy::Const(Box::new(CTy::Void)))),
                            Box::new(src_ptr),
                        ),
                        Expr::IntLit("u64", sz as i128),
                    ],
                ));
                return Ok(stmts);
            }
        }
        // Scalar expression
        let (pre, ie) = self.lower_expr(init)?;
        stmts.extend(pre);
        stmts.push(Stmt::Store(addr, ty.unqual().clone(), ie));
        Ok(stmts)
    }

    fn lower_init_slots(
        &mut self,
        addr: &Expr,
        tag: &str,
        fields: &[RecordField],
        slots: &[InitSlot],
        elems: &[JsonValue],
    ) -> Result<Vec<Stmt>, String> {
        let mut stmts = Vec::new();
        for (slot, el) in slots.iter().zip(elems.iter()) {
            if Self::is_zero_init_node(el) {
                continue;
            }
            match slot {
                InitSlot::Field(idx) => {
                    let fld = &fields[*idx];
                    let fty = parse_ctype_with(&fld.raw_ty, self.typedefs);
                    collect_tags_in_ty(&fty, self.used_tags);
                    if fld.bit_offset.is_some() {
                        let (pre, ev) = self.lower_expr(el)?;
                        stmts.extend(pre);
                        stmts.push(Stmt::StoreBitfield(
                            addr.clone(),
                            tag.to_string(),
                            fld.name.clone(),
                            ev,
                        ));
                    } else {
                        let faddr = Expr::FieldAddr(
                            Box::new(addr.clone()),
                            tag.to_string(),
                            fld.name.clone(),
                        );
                        stmts.extend(self.lower_init_into_lvalue(faddr, &fty, el, true)?);
                    }
                }
                InitSlot::AnonRecord {
                    is_union: false,
                    slots: sub_slots,
                } => {
                    let sub_elems = if el.get_str("kind") == Some("InitListExpr") {
                        init_list_elems(el)
                    } else {
                        std::slice::from_ref(el)
                    };
                    stmts.extend(self.lower_init_slots(addr, tag, fields, sub_slots, sub_elems)?);
                }
                InitSlot::AnonRecord {
                    is_union: true,
                    slots: sub_slots,
                } => {
                    let sub_elems = if el.get_str("kind") == Some("InitListExpr") {
                        init_list_elems(el)
                    } else {
                        std::slice::from_ref(el)
                    };
                    let fname_opt = el
                        .get("field")
                        .and_then(|f| f.get_str("name"))
                        .map(|s| s.to_string())
                        .or_else(|| {
                            sub_slots.first().and_then(|s| match s {
                                InitSlot::Field(idx) => Some(fields[*idx].name.clone()),
                                _ => None,
                            })
                        });
                    if let (Some(fname), Some(sub_el)) = (fname_opt, sub_elems.first()) {
                        if let Some(fld) = fields.iter().find(|f| f.name == fname) {
                            let fty = parse_ctype_with(&fld.raw_ty, self.typedefs);
                            collect_tags_in_ty(&fty, self.used_tags);
                            if fld.bit_offset.is_some() {
                                let (pre, ev) = self.lower_expr(sub_el)?;
                                stmts.extend(pre);
                                stmts.push(Stmt::StoreBitfield(
                                    addr.clone(),
                                    tag.to_string(),
                                    fld.name.clone(),
                                    ev,
                                ));
                            } else {
                                let faddr = Expr::FieldAddr(
                                    Box::new(addr.clone()),
                                    tag.to_string(),
                                    fld.name.clone(),
                                );
                                stmts.extend(self.lower_init_into_lvalue(faddr, &fty, sub_el, true)?);
                            }
                        } else if fname.is_empty() {
                            if let Some(InitSlot::AnonRecord {
                                is_union: false,
                                slots: inner_slots,
                            }) = sub_slots.first()
                            {
                                let inner_elems = if sub_el.get_str("kind") == Some("InitListExpr") {
                                    init_list_elems(sub_el)
                                } else {
                                    std::slice::from_ref(sub_el)
                                };
                                stmts.extend(self.lower_init_slots(
                                    addr,
                                    tag,
                                    fields,
                                    inner_slots,
                                    inner_elems,
                                )?);
                            }
                        }
                    }
                }
            }
        }
        Ok(stmts)
    }

    fn lower_global_init_slots(
        &mut self,
        fields: &[RecordField],
        slots: &[InitSlot],
        elems: &[JsonValue],
        out: &mut [GlobalInit],
    ) -> Result<(), String> {
        for (slot, el) in slots.iter().zip(elems.iter()) {
            if Self::is_zero_init_node(el) {
                continue;
            }
            match slot {
                InitSlot::Field(idx) => {
                    let fty = parse_ctype_with(&fields[*idx].raw_ty, self.typedefs);
                    out[*idx] = self.lower_global_init_node(&fty, el)?;
                }
                InitSlot::AnonRecord {
                    is_union: false,
                    slots: sub_slots,
                } => {
                    let sub_elems = if el.get_str("kind") == Some("InitListExpr") {
                        init_list_elems(el)
                    } else {
                        std::slice::from_ref(el)
                    };
                    self.lower_global_init_slots(fields, sub_slots, sub_elems, out)?;
                }
                InitSlot::AnonRecord {
                    is_union: true,
                    slots: sub_slots,
                } => {
                    let sub_elems = if el.get_str("kind") == Some("InitListExpr") {
                        init_list_elems(el)
                    } else {
                        std::slice::from_ref(el)
                    };
                    let fname_opt = el
                        .get("field")
                        .and_then(|f| f.get_str("name"))
                        .map(|s| s.to_string())
                        .or_else(|| {
                            sub_slots.first().and_then(|s| match s {
                                InitSlot::Field(idx) => Some(fields[*idx].name.clone()),
                                _ => None,
                            })
                        });
                    if let (Some(fname), Some(sub_el)) = (fname_opt, sub_elems.first()) {
                        if let Some((idx, fld)) = fields.iter().enumerate().find(|(_, f)| f.name == fname) {
                            let fty = parse_ctype_with(&fld.raw_ty, self.typedefs);
                            out[idx] = self.lower_global_init_node(&fty, sub_el)?;
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn lower_global_init_node(&mut self, ty: &CTy, init: &JsonValue) -> Result<GlobalInit, String> {
        let kind = init.get_str("kind").unwrap_or("");
        match kind {
            "ConstantExpr" | "ParenExpr" | "ExprWithCleanups" => {
                if let Some(inner) = init.get_array("inner").and_then(|v| v.first()) {
                    return self.lower_global_init_node(ty, inner);
                }
                Ok(GlobalInit::Zero)
            }
            "ImplicitValueInitExpr" => Ok(GlobalInit::Zero),
            "InitListExpr" => {
                let elems = init_list_elems(init);
                match ty.unqual() {
                    CTy::Union(tag) => {
                        self.used_tags.insert(tag.clone());
                        let lay = self.layouts.get(tag).cloned();
                        let fname = init
                            .get("field")
                            .and_then(|f| f.get_str("name"))
                            .map(|s| s.to_string())
                            .or_else(|| {
                                lay.as_ref()
                                    .and_then(|l| l.fields.first())
                                    .map(|f| f.name.clone())
                            });
                        if let (Some(fname), Some(el)) = (fname, elems.first()) {
                            let fty = lay
                                .as_ref()
                                .and_then(|l| l.fields.iter().find(|f| f.name == fname))
                                .map(|f| parse_ctype_with(&f.raw_ty, self.typedefs))
                                .unwrap_or_else(|| type_from_node(el, self.typedefs));
                            let gi = self.lower_global_init_node(&fty, el)?;
                            Ok(GlobalInit::UnionField(fname, Box::new(gi)))
                        } else {
                            Ok(GlobalInit::Zero)
                        }
                    }
                    CTy::Struct(tag) => {
                        self.used_tags.insert(tag.clone());
                        let lay = self.layouts.get(tag).cloned();
                        let mut out = Vec::new();
                        if let Some(l) = lay {
                            out.resize(l.fields.len(), GlobalInit::Zero);
                            self.lower_global_init_slots(&l.fields, &l.init_tree, elems, &mut out)?;
                        } else {
                            for el in elems {
                                let ety = type_from_node(el, self.typedefs);
                                out.push(self.lower_global_init_node(&ety, el)?);
                            }
                        }
                        Ok(GlobalInit::List(out))
                    }
                    CTy::Array(elem_ty, _) => {
                        let mut out = Vec::new();
                        for el in elems {
                            out.push(self.lower_global_init_node(elem_ty, el)?);
                        }
                        Ok(GlobalInit::List(out))
                    }
                    _ => {
                        if let Some(el) = elems.first() {
                            self.lower_global_init_node(ty, el)
                        } else {
                            Ok(GlobalInit::Zero)
                        }
                    }
                }
            }
            "UnaryOperator" if init.get_str("opcode") == Some("&") => {
                if let Some(sub) = init.get_array("inner").and_then(|v| v.first()) {
                    let sub_u = self.unwrap_parens(sub);
                    if sub_u.get_str("kind") == Some("CompoundLiteralExpr") {
                        let cl_ty = type_from_node(sub_u, self.typedefs);
                        collect_tags_in_ty(&cl_ty, self.used_tags);
                        let cl_init = sub_u
                            .get_array("inner")
                            .and_then(|v| v.first())
                            .ok_or("global CompoundLiteralExpr empty")?;
                        let hoisted_init = self.lower_global_init_node(&cl_ty, cl_init)?;
                        let idx = self.hoisted_globals.len();
                        let gname = format!("__glit_{}_{}", self.cur_fn_name, idx);
                        let is_const = is_const_ty(&cl_ty);
                        self.hoisted_globals.push(GlobalDef {
                            is_static: true,
                            name: gname.clone(),
                            ty: cl_ty.clone(),
                            is_const,
                            init: Some(hoisted_init),
                        });
                        return Ok(GlobalInit::Expr(Expr::AddrOfGlobal(
                            Some(self.tu_id.to_string()),
                            gname,
                            cl_ty,
                        )));
                    }
                }
                let (pre, e) = self.lower_expr(init)?;
                if !pre.is_empty() {
                    return Err(format!(
                        "non-constant global initializer expression `{kind}` emitted statements"
                    ));
                }
                Ok(GlobalInit::Expr(e))
            }
            _ => {
                if matches!(ty.unqual(), CTy::Int(_) | CTy::Bool) {
                    if let Some(v) = eval_const_expr(init, self.enum_consts, self.typedefs, self.layouts) {
                        let k = int_kind_of(ty);
                        let norm = if matches!(ty.unqual(), CTy::Bool) {
                            if v != 0 { 1 } else { 0 }
                        } else {
                            normalize_int_for_kind(v, k)
                        };
                        return Ok(GlobalInit::Expr(Expr::IntLit(k, norm)));
                    }
                }
                let (pre, e) = self.lower_expr(init)?;
                if !pre.is_empty() {
                    return Err(format!(
                        "non-constant global initializer expression `{kind}` emitted statements"
                    ));
                }
                Ok(GlobalInit::Expr(e))
            }
        }
    }

    fn collect_addr_taken(&mut self, root: &JsonValue) {
        let mut stack = vec![root];
        while let Some(node) = stack.pop() {
            if node.get_str("kind") == Some("LabelStmt") {
                if let (Some(did), Some(lname)) = (node.get_str("declId"), node.get_str("name")) {
                    self.label_names.insert(did.to_string(), lname.to_string());
                }
            }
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
                    stack.push(c);
                }
            }
        }
    }

    /// Lower an lvalue expression to its pointer address `(pre_stmts, addr_expr, elem_ty)`.
    fn lower_lvalue(&mut self, node: &JsonValue) -> Result<(Vec<Stmt>, Expr, CTy), String> {
        let kind = node.get_str("kind").unwrap_or("");
        let ty = type_from_node(node, self.typedefs);
        match kind {
            "ParenExpr" | "PredefinedExpr" | "ExprWithCleanups" => {
                let inner = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .ok_or("empty ParenExpr/PredefinedExpr/ExprWithCleanups")?;
                self.lower_lvalue(inner)
            }
            "ImplicitCastExpr" | "CStyleCastExpr" => {
                let inner = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .ok_or("empty lvalue cast")?;
                self.lower_lvalue(inner)
            }
            "GenericSelectionExpr" => {
                let children = node.get_array("inner").ok_or("GenericSelectionExpr empty")?;
                let sel = children
                    .iter()
                    .find(|c| c.get_bool("selected") == Some(true))
                    .ok_or("GenericSelectionExpr missing selected association")?;
                let expr = sel
                    .get_array("inner")
                    .and_then(|v| v.last())
                    .ok_or("GenericSelectionExpr selected association empty")?;
                self.lower_lvalue(expr)
            }
            "DeclRefExpr" => {
                let ref_decl = node.get("referencedDecl");
                let name = ref_decl
                    .and_then(|d| d.get_str("name"))
                    .ok_or("DeclRefExpr missing name")?
                    .to_string();
                if ref_decl.and_then(|d| d.get_str("kind")) == Some("FunctionDecl") {
                    let (ret, params, variadic) = self
                        .fn_sigs
                        .get(&name)
                        .cloned()
                        .unwrap_or_else(|| fn_sig_from_type(node, self.typedefs));
                    let tu = if self.static_fns.contains(&name) {
                        Some(self.tu_id.to_string())
                    } else {
                        None
                    };
                    let fty = CTy::FnPtr {
                        ret: Box::new(ret.clone()),
                        params: params.clone(),
                        variadic,
                    };
                    return Ok((
                        vec![],
                        Expr::AddrOfFn {
                            tu,
                            name,
                            ret,
                            params,
                            variadic,
                        },
                        fty,
                    ));
                }
                if let Some(mapped) = self.local_static_map.get(&name).cloned() {
                    Ok((vec![], Expr::AddrOfGlobal(Some(self.tu_id.to_string()), mapped, ty.clone()), ty))
                } else if self.local_set.contains(&name) {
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
            "StringLiteral" => {
                let raw = node.get_str("value").unwrap_or("\"\"");
                Ok((vec![], Expr::StrLit(unescape_c_string(raw)), ty))
            }
            "CompoundLiteralExpr" | "MaterializeTemporaryExpr" => {
                let child = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .ok_or("CompoundLiteralExpr/MaterializeTemporaryExpr empty")?;
                collect_tags_in_ty(&ty, self.used_tags);
                let tmp = self.fresh_addr_tmp(ty.clone());
                let addr = Expr::AddrOfLocal(tmp, ty.clone());
                let pre = self.lower_init_into_lvalue(addr.clone(), &ty, child, false)?;
                Ok((pre, addr, ty))
            }
            "UnaryOperator" if node.get_str("opcode") == Some("__extension__") => {
                let inner = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .ok_or("empty __extension__ lvalue")?;
                self.lower_lvalue(inner)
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
                // Anonymous struct/union hop (`field == ""`): layout flattens inner fields directly
                // onto the enclosing named record, so pass the base pointer & enclosing tag through.
                if field.is_empty() {
                    return if is_arrow {
                        let base_ty = type_from_node(base_node, self.typedefs);
                        let (pre, base_expr) = self.lower_expr(base_node)?;
                        let rec_ty = match base_ty.unqual() {
                            CTy::Ptr(inner) => inner.as_ref().clone(),
                            other => other.clone(),
                        };
                        Ok((pre, base_expr, rec_ty))
                    } else {
                        self.lower_lvalue(base_node)
                    };
                }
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
            if !self.local_static_map.contains_key(name)
                && self.local_set.contains(name)
                && !self.addr_taken.contains(name)
            {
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
            "ParenExpr" | "PredefinedExpr" | "ExprWithCleanups" => {
                let inner = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .ok_or("empty ParenExpr/PredefinedExpr/ExprWithCleanups")?;
                self.lower_expr(inner)
            }
            "ConstantExpr" => {
                let inner = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .ok_or("empty ConstantExpr")?;
                if matches!(ty.unqual(), CTy::Int(_) | CTy::Bool) {
                    if let Some(val) = node.get_str("value") {
                        if inner.get_str("kind") == Some("OffsetOfExpr")
                            || inner.get_str("kind") == Some("GenericSelectionExpr")
                        {
                            return Ok((vec![], Expr::IntLit(int_kind_of(&ty), parse_c_int_literal(val))));
                        }
                    }
                }
                match self.lower_expr(inner) {
                    Ok(res) => Ok(res),
                    Err(e) => {
                        if let Some(val) = node.get_str("value") {
                            if matches!(ty.unqual(), CTy::Int(_) | CTy::Bool) {
                                return Ok((vec![], Expr::IntLit(int_kind_of(&ty), parse_c_int_literal(val))));
                            }
                        }
                        Err(e)
                    }
                }
            }
            "OpaqueValueExpr" => {
                if let Some(e) = self.opaque_vals.last() {
                    Ok((vec![], e.clone()))
                } else if let Some(inner) = node.get_array("inner").and_then(|v| v.first()) {
                    self.lower_expr(inner)
                } else {
                    Err("OpaqueValueExpr with no active binding".to_string())
                }
            }
            "IntegerLiteral" => {
                let raw = node.get_str("value").unwrap_or("0");
                let v = parse_c_int_literal(raw);
                Ok((vec![], Expr::IntLit(int_kind_of(&ty), v)))
            }
            "FloatingLiteral" => {
                let raw = node.get_str("value").unwrap_or("0.0");
                let (fk, bits) = parse_c_float_bits(raw, &ty);
                Ok((vec![], Expr::FltLit(fk, bits)))
            }
            "ImplicitValueInitExpr" => Ok((vec![], zero_expr_for_type(&ty))),
            "CharacterLiteral" => {
                let v = node.get_i64("value").unwrap_or(0) as u32 as i32 as i128;
                Ok((vec![], Expr::IntLit(int_kind_of(&ty), v)))
            }
            "StringLiteral" => {
                let raw = node.get_str("value").unwrap_or("\"\"");
                Ok((vec![], Expr::StrLit(unescape_c_string(raw))))
            }
            "GenericSelectionExpr" => {
                let children = node.get_array("inner").ok_or("GenericSelectionExpr empty")?;
                let sel = children
                    .iter()
                    .find(|c| c.get_bool("selected") == Some(true))
                    .ok_or("GenericSelectionExpr missing selected association")?;
                let expr = sel
                    .get_array("inner")
                    .and_then(|v| v.last())
                    .ok_or("GenericSelectionExpr selected association empty")?;
                self.lower_expr(expr)
            }
            "VAArgExpr" => {
                let child = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .ok_or("VAArgExpr empty")?;
                let (mut pre, ap) = self.lower_expr(child)?;
                let tmp = self.fresh_tmp(ty.clone());
                pre.push(Stmt::SetLocal(tmp.clone(), Expr::VaArg(Box::new(ap), ty.clone())));
                Ok((pre, Expr::Var(tmp, ty)))
            }
            "OffsetOfExpr" => {
                let id = node.get_str("id").unwrap_or("");
                let (type_text, member_path) = self
                    .offsetofs
                    .get(id)
                    .ok_or_else(|| format!("OffsetOfExpr missing source metadata for id `{id}`"))?;
                let root_ty = parse_ctype_with(type_text, self.typedefs);
                if let Some(tag) = root_ty.record_tag() {
                    self.used_tags.insert(tag);
                }
                let off = compute_offsetof(&root_ty, member_path, self.layouts, self.typedefs)
                    .ok_or_else(|| {
                        format!("cannot compute offsetof({type_text}, {member_path})")
                    })?;
                self.const_asserts.insert(
                    format!("__builtin_offsetof({type_text}, {member_path})"),
                    off as i128,
                );
                Ok((vec![], Expr::IntLit("u64", off as i128)))
            }
            "AtomicExpr" => {
                let name = node.get_str("name").ok_or("AtomicExpr missing name")?.to_string();
                let children = node.get_array("inner").ok_or("AtomicExpr empty")?;
                let mut stmts = Vec::new();
                let mut raw_args = Vec::new();
                let mut raw_tys = Vec::new();
                for c in children {
                    let (pre, e) = self.lower_expr(c)?;
                    stmts.extend(pre);
                    raw_args.push(e);
                    raw_tys.push(type_from_node(c, self.typedefs));
                }
                // Clang AST stores 3-arg atomic ops as [ptr, order, val], while C source takes (ptr, val, order)!
                let (args, ptys) = if raw_args.len() == 3
                    && matches!(
                        name.as_str(),
                        "__c11_atomic_fetch_add"
                            | "__c11_atomic_fetch_sub"
                            | "__c11_atomic_fetch_and"
                            | "__c11_atomic_fetch_or"
                            | "__c11_atomic_fetch_xor"
                            | "__c11_atomic_store"
                            | "__c11_atomic_exchange"
                    ) {
                    (
                        vec![raw_args[0].clone(), raw_args[2].clone(), raw_args[1].clone()],
                        vec![raw_tys[0].clone(), raw_tys[2].clone(), raw_tys[1].clone()],
                    )
                } else {
                    (raw_args, raw_tys)
                };
                let callee = Expr::AddrOfFn {
                    tu: None,
                    name,
                    ret: ty.clone(),
                    params: ptys,
                    variadic: false,
                };
                if ty.is_void() {
                    stmts.push(Stmt::Call(None, callee, args));
                    Ok((stmts, Expr::IntLit("i32", 0)))
                } else {
                    let tmp = self.fresh_tmp(ty.clone());
                    stmts.push(Stmt::Call(Some(tmp.clone()), callee, args));
                    Ok((stmts, Expr::Var(tmp, ty)))
                }
            }
            "CompoundLiteralExpr" => {
                let child = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .ok_or("CompoundLiteralExpr empty")?;
                collect_tags_in_ty(&ty, self.used_tags);
                let tmp = self.fresh_addr_tmp(ty.clone());
                let addr = Expr::AddrOfLocal(tmp.clone(), ty.clone());
                let mut pre = self.lower_init_into_lvalue(addr.clone(), &ty, child, false)?;
                if !matches!(ty.unqual(), CTy::Struct(_) | CTy::Union(_) | CTy::Array(_, _)) {
                    let val_tmp = self.fresh_tmp(ty.clone());
                    pre.push(Stmt::Load(val_tmp.clone(), addr, ty.clone()));
                    Ok((pre, Expr::Var(val_tmp, ty)))
                } else {
                    Ok((pre, Expr::Var(tmp, ty)))
                }
            }
            "InitListExpr" => {
                if !matches!(ty.unqual(), CTy::Struct(_) | CTy::Union(_) | CTy::Array(_, _)) {
                    let elems = init_list_elems(node);
                    if let Some(first) = elems.first() {
                        return self.lower_expr(first);
                    }
                    return Ok((vec![], zero_expr_for_type(&ty)));
                }
                collect_tags_in_ty(&ty, self.used_tags);
                let tmp = self.fresh_addr_tmp(ty.clone());
                let addr = Expr::AddrOfLocal(tmp.clone(), ty.clone());
                let pre = self.lower_init_into_lvalue(addr, &ty, node, false)?;
                Ok((pre, Expr::Var(tmp, ty)))
            }
            "ImplicitCastExpr" | "CStyleCastExpr" => {
                let cast_kind = node.get_str("castKind").unwrap_or("");
                let child = node
                    .get_array("inner")
                    .and_then(|v| v.first())
                    .ok_or("empty cast")?;
                match cast_kind {
                    "FunctionToPointerDecay" | "BuiltinFnToFnPtr" => self.lower_expr(child),
                    "ArrayToPointerDecay" => {
                        if child.get_str("kind") == Some("StringLiteral") {
                            self.lower_expr(child)
                        } else {
                            let (pre, addr, _) = self.lower_lvalue(child)?;
                            Ok((pre, addr))
                        }
                    }
                    "LValueToRValue" => {
                        if self.is_bitfield_member(child) {
                            let (mut pre, base_ptr, tag, field, elem_ty) =
                                self.lower_member_base(child)?;
                            let tmp = self.fresh_tmp(elem_ty.clone());
                            pre.push(Stmt::LoadBitfield(tmp.clone(), base_ptr, tag, field));
                            Ok((pre, Expr::Var(tmp, elem_ty)))
                        } else if let Some(loc_name) = self.is_direct_local_var(child) {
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
                        let cty = type_from_node(child, self.typedefs);
                        let (mut pre, e) = self.lower_expr(child)?;
                        if !cty.is_void()
                            && !matches!(cty.unqual(), CTy::Struct(_) | CTy::Union(_) | CTy::Array(_, _))
                            && expr_can_trap(&e)
                        {
                            let tmp = self.fresh_tmp(cty);
                            pre.push(Stmt::SetLocal(tmp, e));
                        }
                        Ok((pre, Expr::IntLit("i32", 0)))
                    }
                    "IntegralToBoolean" => {
                        let (pre, ce) = self.lower_expr(child)?;
                        Ok((pre, Expr::Cast(CTy::Bool, Box::new(ce))))
                    }
                    _ => {
                        let (pre, ce) = self.lower_expr(child)?;
                        if kind == "CStyleCastExpr"
                            || matches!(
                                cast_kind,
                                "IntegralCast"
                                    | "BitCast"
                                    | "IntegralToPointer"
                                    | "PointerToIntegral"
                                    | "IntegralToFloating"
                                    | "FloatingToIntegral"
                                    | "FloatingCast"
                            )
                        {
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
                    let v = ref_decl
                        .get_str("id")
                        .and_then(|id| self.enum_consts.get(&format!("__id:{id}")))
                        .or_else(|| self.enum_consts.get(&name))
                        .copied()
                        .unwrap_or(0);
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
                } else if !self.local_static_map.contains_key(&name)
                    && self.local_set.contains(&name)
                    && !self.addr_taken.contains(&name)
                {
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
                collect_tags_in_ty(&arg_ty, self.used_tags);
                let sz = if op == "sizeof" {
                    sizeof_ctype(&arg_ty, self.layouts).ok_or_else(|| {
                        format!("cannot determine sizeof for type {arg_ty:?}")
                    })?
                } else {
                    alignof_ctype(&arg_ty, self.layouts).unwrap_or(8)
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
                        if matches!(ty.unqual(), CTy::FnPtr { .. }) {
                            return self.lower_expr(child);
                        }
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
                        if self.is_bitfield_member(child) {
                            let (pre, base_ptr, tag, field, elem_ty) =
                                self.lower_member_base(child)?;
                            stmts.extend(pre);
                            stmts.push(Stmt::LoadBitfield(
                                old_tmp.clone(),
                                base_ptr.clone(),
                                tag.clone(),
                                field.clone(),
                            ));
                            let next_tmp = self.fresh_tmp(elem_ty.clone());
                            let next_e = Expr::Binary(
                                if delta > 0 { "add" } else { "sub" },
                                Box::new(Expr::Var(old_tmp.clone(), elem_ty.clone())),
                                Box::new(Expr::IntLit(int_kind_of(&elem_ty), 1)),
                                elem_ty.clone(),
                            );
                            stmts.push(Stmt::SetLocal(next_tmp.clone(), next_e));
                            stmts.push(Stmt::StoreBitfield(
                                base_ptr.clone(),
                                tag.clone(),
                                field.clone(),
                                Expr::Var(next_tmp.clone(), elem_ty.clone()),
                            ));
                            let res = if is_postfix {
                                Expr::Var(old_tmp, elem_ty)
                            } else {
                                let rd_tmp = self.fresh_tmp(elem_ty.clone());
                                stmts.push(Stmt::LoadBitfield(rd_tmp.clone(), base_ptr, tag, field));
                                Expr::Var(rd_tmp, elem_ty)
                            };
                            Ok((stmts, res))
                        } else if let Some(loc_name) = self.is_direct_local_var(child) {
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
                                    Box::new(one_expr_for_type(&ty)),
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
                                    Box::new(one_expr_for_type(&elem_ty)),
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
                        if matches!(ty.unqual(), CTy::Struct(_) | CTy::Union(_)) {
                            let (mut stmts, addr, elem_ty) = self.lower_lvalue(lhs_n)?;
                            collect_tags_in_ty(&elem_ty, self.used_tags);
                            stmts.extend(self.lower_init_into_lvalue(addr.clone(), &elem_ty, rhs_n, false)?);
                            return Ok((stmts, addr));
                        }
                        let (mut stmts, rhs_e) = self.lower_expr(rhs_n)?;
                        if self.is_bitfield_member(lhs_n) {
                            let (pre_l, base_ptr, tag, field, elem_ty) =
                                self.lower_member_base(lhs_n)?;
                            stmts.extend(pre_l);
                            let tmp = self.fresh_tmp(elem_ty.clone());
                            stmts.push(Stmt::SetLocal(tmp.clone(), rhs_e));
                            stmts.push(Stmt::StoreBitfield(
                                base_ptr.clone(),
                                tag.clone(),
                                field.clone(),
                                Expr::Var(tmp, elem_ty.clone()),
                            ));
                            let rd_tmp = self.fresh_tmp(elem_ty.clone());
                            stmts.push(Stmt::LoadBitfield(rd_tmp.clone(), base_ptr, tag, field));
                            Ok((stmts, Expr::Var(rd_tmp, elem_ty)))
                        } else if let Some(loc_name) = self.is_direct_local_var(lhs_n) {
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
                        let mut terms = Vec::new();
                        let mut stack = vec![node];
                        while let Some(cur) = stack.pop() {
                            let u = self.unwrap_parens(cur);
                            if u.get_str("kind") == Some("BinaryOperator")
                                && u.get_str("opcode") == Some("&&")
                            {
                                if let Some(cs) = u.get_array("inner") {
                                    if cs.len() >= 2 {
                                        stack.push(&cs[1]);
                                        stack.push(&cs[0]);
                                        continue;
                                    }
                                }
                            }
                            terms.push(cur);
                        }
                        let tmp = self.fresh_tmp(CTy::Int("i32"));
                        if terms.len() == 2 {
                            let (mut stmts, le) = self.lower_expr(terms[0])?;
                            let (mut r_stmts, re) = self.lower_expr(terms[1])?;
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
                        } else {
                            let mut stmts = vec![Stmt::SetLocal(tmp.clone(), Expr::IntLit("i32", 1))];
                            for term in terms {
                                let (mut t_pre, te) = self.lower_expr(term)?;
                                t_pre.push(Stmt::IfElse(
                                    Expr::Unary("logNot", Box::new(te), CTy::Int("i32")),
                                    Box::new(Stmt::SetLocal(tmp.clone(), Expr::IntLit("i32", 0))),
                                    Box::new(Stmt::Skip),
                                ));
                                stmts.push(Stmt::IfElse(
                                    Expr::Var(tmp.clone(), CTy::Int("i32")),
                                    Box::new(Stmt::seq_all(t_pre)),
                                    Box::new(Stmt::Skip),
                                ));
                            }
                            Ok((stmts, Expr::Var(tmp, CTy::Int("i32"))))
                        }
                    }
                    "||" => {
                        let mut terms = Vec::new();
                        let mut stack = vec![node];
                        while let Some(cur) = stack.pop() {
                            let u = self.unwrap_parens(cur);
                            if u.get_str("kind") == Some("BinaryOperator")
                                && u.get_str("opcode") == Some("||")
                            {
                                if let Some(cs) = u.get_array("inner") {
                                    if cs.len() >= 2 {
                                        stack.push(&cs[1]);
                                        stack.push(&cs[0]);
                                        continue;
                                    }
                                }
                            }
                            terms.push(cur);
                        }
                        let tmp = self.fresh_tmp(CTy::Int("i32"));
                        if terms.len() == 2 {
                            let (mut stmts, le) = self.lower_expr(terms[0])?;
                            let (mut r_stmts, re) = self.lower_expr(terms[1])?;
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
                        } else {
                            let mut stmts = vec![Stmt::SetLocal(tmp.clone(), Expr::IntLit("i32", 0))];
                            for term in terms {
                                let (mut t_pre, te) = self.lower_expr(term)?;
                                t_pre.push(Stmt::IfElse(
                                    te,
                                    Box::new(Stmt::SetLocal(tmp.clone(), Expr::IntLit("i32", 1))),
                                    Box::new(Stmt::Skip),
                                ));
                                stmts.push(Stmt::IfElse(
                                    Expr::Unary(
                                        "logNot",
                                        Box::new(Expr::Var(tmp.clone(), CTy::Int("i32"))),
                                        CTy::Int("i32"),
                                    ),
                                    Box::new(Stmt::seq_all(t_pre)),
                                    Box::new(Stmt::Skip),
                                ));
                            }
                            Ok((stmts, Expr::Var(tmp, CTy::Int("i32"))))
                        }
                    }
                    "," => {
                        let lty = type_from_node(lhs_n, self.typedefs);
                        let (mut pre1, le) = self.lower_expr(lhs_n)?;
                        if !lty.is_void()
                            && !matches!(lty.unqual(), CTy::Struct(_) | CTy::Union(_) | CTy::Array(_, _))
                            && expr_can_trap(&le)
                        {
                            let tmp = self.fresh_tmp(lty);
                            pre1.push(Stmt::SetLocal(tmp, le));
                        }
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
                            collect_tags_in_ty(&elem, self.used_tags);
                            return Ok((pre1, Expr::PtrAdd(Box::new(le), elem, Box::new(re))));
                        }
                        if op == "+" && rt.is_ptr_like() {
                            let elem = rt.ptr_elem().cloned().unwrap_or(CTy::Int("i8"));
                            collect_tags_in_ty(&elem, self.used_tags);
                            return Ok((pre1, Expr::PtrAdd(Box::new(re), elem, Box::new(le))));
                        }
                        if op == "-" && lt.is_ptr_like() && rt.is_ptr_like() {
                            let elem = lt.ptr_elem().cloned().unwrap_or(CTy::Int("i8"));
                            collect_tags_in_ty(&elem, self.used_tags);
                            return Ok((pre1, Expr::PtrDiff(Box::new(le), Box::new(re), elem)));
                        }
                        if op == "-" && lt.is_ptr_like() {
                            let elem = lt.ptr_elem().cloned().unwrap_or(CTy::Int("i8"));
                            collect_tags_in_ty(&elem, self.used_tags);
                            let neg_r = Expr::Unary(
                                "neg",
                                Box::new(Expr::Cast(CTy::Int("i64"), Box::new(re))),
                                CTy::Int("i64"),
                            );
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
                if self.is_bitfield_member(lhs_n) {
                    let (pre_l, base_ptr, tag, field, elem_ty) = self.lower_member_base(lhs_n)?;
                    stmts.extend(pre_l);
                    let cur_tmp = self.fresh_tmp(elem_ty.clone());
                    stmts.push(Stmt::LoadBitfield(
                        cur_tmp.clone(),
                        base_ptr.clone(),
                        tag.clone(),
                        field.clone(),
                    ));
                    let res_tmp = self.fresh_tmp(elem_ty.clone());
                    let new_e = Expr::Binary(
                        bop,
                        Box::new(Expr::Var(cur_tmp, elem_ty.clone())),
                        Box::new(re),
                        elem_ty.clone(),
                    );
                    stmts.push(Stmt::SetLocal(res_tmp.clone(), new_e));
                    stmts.push(Stmt::StoreBitfield(
                        base_ptr.clone(),
                        tag.clone(),
                        field.clone(),
                        Expr::Var(res_tmp, elem_ty.clone()),
                    ));
                    let rd_tmp = self.fresh_tmp(elem_ty.clone());
                    stmts.push(Stmt::LoadBitfield(rd_tmp.clone(), base_ptr, tag, field));
                    Ok((stmts, Expr::Var(rd_tmp, elem_ty)))
                } else if let Some(loc_name) = self.is_direct_local_var(lhs_n) {
                    let cur = Expr::Var(loc_name.clone(), ty.clone());
                    let new_e = if let Some(elem) = ty.ptr_elem() {
                        let idx = if bop == "sub" {
                            Expr::Unary(
                                "neg",
                                Box::new(Expr::Cast(CTy::Int("i64"), Box::new(re))),
                                CTy::Int("i64"),
                            )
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
                    let new_e = if let Some(elem) = elem_ty.ptr_elem() {
                        let idx = if bop == "sub" {
                            Expr::Unary(
                                "neg",
                                Box::new(Expr::Cast(CTy::Int("i64"), Box::new(re))),
                                CTy::Int("i64"),
                            )
                        } else {
                            re
                        };
                        Expr::PtrAdd(
                            Box::new(Expr::Var(cur_tmp, elem_ty.clone())),
                            elem.clone(),
                            Box::new(idx),
                        )
                    } else {
                        Expr::Binary(
                            bop,
                            Box::new(Expr::Var(cur_tmp, elem_ty.clone())),
                            Box::new(re),
                            elem_ty.clone(),
                        )
                    };
                    stmts.push(Stmt::SetLocal(res_tmp.clone(), new_e));
                    stmts.push(Stmt::Store(
                        addr,
                        elem_ty.clone(),
                        Expr::Var(res_tmp.clone(), elem_ty.clone()),
                    ));
                    Ok((stmts, Expr::Var(res_tmp, elem_ty)))
                }
            }
            "BinaryConditionalOperator" => {
                let children = node.get_array("inner").ok_or("BinaryConditionalOperator empty")?;
                if children.len() < 4 {
                    return Err("BinaryConditionalOperator < 4 children".to_string());
                }
                let common_ty = type_from_node(&children[0], self.typedefs);
                let (mut stmts, common_e) = self.lower_expr(&children[0])?;
                let ctmp = self.fresh_tmp(common_ty.clone());
                stmts.push(Stmt::SetLocal(ctmp.clone(), common_e));
                self.opaque_vals.push(Expr::Var(ctmp, common_ty));
                let (c_pre, ce) = self.lower_expr(&children[1])?;
                let (mut ts, te) = self.lower_expr(&children[2])?;
                self.opaque_vals.pop();
                stmts.extend(c_pre);
                let (mut es, ee) = self.lower_expr(&children[3])?;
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
                if let Some(bname) = builtin_callee_name(&children[0]) {
                    if bname == "__builtin_expect" && children.len() == 3 {
                        let (mut stmts, e1) = self.lower_expr(&children[1])?;
                        let (s2, e2) = self.lower_expr(&children[2])?;
                        stmts.extend(s2);
                        if expr_can_trap(&e2) {
                            let t2 = self.fresh_tmp(type_from_node(&children[2], self.typedefs));
                            stmts.push(Stmt::SetLocal(t2, e2));
                        }
                        return Ok((stmts, Expr::Cast(ty, Box::new(e1))));
                    }
                    if matches!(
                        bname,
                        "__builtin_add_overflow"
                            | "__builtin_sub_overflow"
                            | "__builtin_mul_overflow"
                    ) && children.len() == 4
                    {
                        let out_ptr_ty = type_from_node(&children[3], self.typedefs);
                        if let CTy::Ptr(inner) = out_ptr_ty.unqual() {
                            if let CTy::Int(out_k) = inner.unqual() {
                                if let Some((omin, omax)) = int_kind_bounds(out_k) {
                                    let a_ty = type_from_node(&children[1], self.typedefs);
                                    let b_ty = type_from_node(&children[2], self.typedefs);
                                    let a_ok = matches!(a_ty.unqual(), CTy::Int(k) if *k != "i128" && *k != "u128")
                                        || matches!(a_ty.unqual(), CTy::Bool);
                                    let b_ok = matches!(b_ty.unqual(), CTy::Int(k) if *k != "i128" && *k != "u128")
                                        || matches!(b_ty.unqual(), CTy::Bool);
                                    if a_ok && b_ok {
                                        let (mut stmts, ea) = self.lower_expr(&children[1])?;
                                        let (sb, eb) = self.lower_expr(&children[2])?;
                                        stmts.extend(sb);
                                        let (sp, ep) = self.lower_expr(&children[3])?;
                                        stmts.extend(sp);
                                        let both_unsigned = is_unsigned_int_ty(a_ty.unqual())
                                            && is_unsigned_int_ty(b_ty.unqual());
                                        let use_u128 =
                                            bname == "__builtin_mul_overflow" && both_unsigned;
                                        let wk = if use_u128 { "u128" } else { "i128" };
                                        let wty = CTy::Int(wk);
                                        let bop = match bname {
                                            "__builtin_add_overflow" => "add",
                                            "__builtin_sub_overflow" => "sub",
                                            _ => "mul",
                                        };
                                        let wtmp = self.fresh_tmp(wty.clone());
                                        stmts.push(Stmt::SetLocal(
                                            wtmp.clone(),
                                            Expr::Binary(
                                                bop,
                                                Box::new(Expr::Cast(wty.clone(), Box::new(ea))),
                                                Box::new(Expr::Cast(wty.clone(), Box::new(eb))),
                                                wty.clone(),
                                            ),
                                        ));
                                        let out_elem_ty = CTy::Int(out_k);
                                        stmts.push(Stmt::Store(
                                            ep,
                                            out_elem_ty.clone(),
                                            Expr::Cast(
                                                out_elem_ty,
                                                Box::new(Expr::Var(wtmp.clone(), wty.clone())),
                                            ),
                                        ));
                                        let ov_i32 = if use_u128 {
                                            Expr::Binary(
                                                "gt",
                                                Box::new(Expr::Var(wtmp, wty)),
                                                Box::new(Expr::IntLit("u128", omax)),
                                                CTy::Int("i32"),
                                            )
                                        } else {
                                            let lo = Expr::Binary(
                                                "lt",
                                                Box::new(Expr::Var(wtmp.clone(), wty.clone())),
                                                Box::new(Expr::IntLit("i128", omin)),
                                                CTy::Int("i32"),
                                            );
                                            let hi = Expr::Binary(
                                                "gt",
                                                Box::new(Expr::Var(wtmp, wty)),
                                                Box::new(Expr::IntLit("i128", omax)),
                                                CTy::Int("i32"),
                                            );
                                            Expr::Binary(
                                                "bitOr",
                                                Box::new(lo),
                                                Box::new(hi),
                                                CTy::Int("i32"),
                                            )
                                        };
                                        return Ok((stmts, Expr::Cast(ty, Box::new(ov_i32))));
                                    }
                                }
                            }
                        }
                    }
                }
                let (mut stmts, mut callee_e) = self.lower_expr(&children[0])?;
                let mut arg_exprs = Vec::new();
                let mut arg_tys = Vec::new();
                for arg in &children[1..] {
                    arg_tys.push(type_from_node(arg, self.typedefs));
                    let (apre, ae) = self.lower_expr(arg)?;
                    stmts.extend(apre);
                    arg_exprs.push(ae);
                }
                if let Expr::AddrOfFn { name, params, variadic, .. } = &mut callee_e {
                    if name.starts_with("__builtin_") && params.is_empty() && !*variadic && !arg_tys.is_empty() {
                        *params = arg_tys;
                    }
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
                if self.is_bitfield_member(node) {
                    let (mut pre, base_ptr, tag, field, elem_ty) = self.lower_member_base(node)?;
                    let tmp = self.fresh_tmp(elem_ty.clone());
                    pre.push(Stmt::LoadBitfield(tmp.clone(), base_ptr, tag, field));
                    Ok((pre, Expr::Var(tmp, elem_ty)))
                } else {
                    let (mut pre, addr, elem_ty) = self.lower_lvalue(node)?;
                    let tmp = self.fresh_tmp(elem_ty.clone());
                    pre.push(Stmt::Load(tmp.clone(), addr, elem_ty.clone()));
                    Ok((pre, Expr::Var(tmp, elem_ty)))
                }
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
                if ty.is_void() {
                    for s in items {
                        stmts.push(self.lower_stmt(s)?);
                    }
                    Ok((stmts, Expr::IntLit("i32", 0)))
                } else {
                    for s in &items[..items.len() - 1] {
                        stmts.push(self.lower_stmt(s)?);
                    }
                    let (last_pre, last_e) = self.lower_expr(&items[items.len() - 1])?;
                    stmts.extend(last_pre);
                    Ok((stmts, last_e))
                }
            }
            other => Err(format!("unsupported expression AST node: {other}")),
        }
    }

    fn lower_compound(&mut self, node: &JsonValue, is_root: bool) -> Result<Stmt, String> {
        let has_label = !is_root && stmt_contains_label(node);
        let saved_locals_len = self.locals.len();
        let saved_local_set = self.local_set.clone();
        let saved_block_decls = std::mem::take(&mut self.block_decls);
        let saved_local_static = self.local_static_map.clone();
        let mut out = Vec::new();
        for c in node.get_array("inner").unwrap_or(&[]) {
            out.push(self.lower_stmt(c)?);
        }
        let body = Stmt::seq_all(out);
        self.block_decls = saved_block_decls;
        self.local_static_map = saved_local_static;
        if is_root || self.locals.len() == saved_locals_len {
            Ok(body)
        } else {
            let added = self.locals.split_off(saved_locals_len);
            let mut block_locals = Vec::new();
            for mut loc in added {
                if self.addr_taken.contains(&loc.name) {
                    loc.is_address_taken = true;
                }
                // Keep non-address-taken ANF register temporaries (`__t*`) at function level,
                // and hoist non-shadowing locals of labeled blocks so `goto` into a nested
                // block works without synthesizing a `Stmt::Scope` barrier.
                let hoist_for_goto = has_label && !saved_local_set.contains(&loc.name);
                if (!loc.is_address_taken && loc.name.starts_with("__t")) || hoist_for_goto {
                    self.locals.push(loc);
                } else {
                    block_locals.push(loc);
                }
            }
            self.local_set = saved_local_set;
            if block_locals.is_empty() {
                Ok(body)
            } else {
                Ok(Stmt::Scope(block_locals, Box::new(body)))
            }
        }
    }

    fn lower_switch_item(
        &mut self,
        node: &JsonValue,
        cond_kind: &str,
        cases: &mut Vec<(Option<String>, Vec<Stmt>)>,
        pre_decls: &mut Vec<Stmt>,
    ) -> Result<(), String> {
        let kind = node.get_str("kind").unwrap_or("");
        match kind {
            "AttributedStmt" => {
                if let Some(last) = node.get_array("inner").and_then(|v| v.last()) {
                    return self.lower_switch_item(last, cond_kind, cases, pre_decls);
                }
                Ok(())
            }
            "CaseStmt" => {
                let cs = node.get_array("inner").ok_or("CaseStmt empty")?;
                if cs.len() < 2 {
                    return Err("CaseStmt < 2 children".to_string());
                }
                let val = eval_const_expr(&cs[0], self.enum_consts, self.typedefs, self.layouts).ok_or_else(|| {
                    format!("cannot evaluate constant CaseStmt expression: {:?}", cs[0].get_str("kind"))
                })?;
                let val_str = match cond_kind {
                    "u32" => (val as u32).to_string(),
                    "u64" => (val as u64).to_string(),
                    "u128" => (val as u128).to_string(),
                    "i32" => (val as i32).to_string(),
                    "i64" => (val as i64).to_string(),
                    _ => val.to_string(),
                };
                cases.push((Some(val_str), Vec::new()));
                let sub = cs.last().unwrap();
                self.lower_switch_item(sub, cond_kind, cases, pre_decls)
            }
            "DefaultStmt" => {
                let cs = node.get_array("inner").ok_or("DefaultStmt empty")?;
                cases.push((None, Vec::new()));
                if let Some(sub) = cs.first() {
                    self.lower_switch_item(sub, cond_kind, cases, pre_decls)?;
                }
                Ok(())
            }
            _ => {
                let s = self.lower_stmt(node)?;
                if let Some((_, cur_body)) = cases.last_mut() {
                    cur_body.push(s);
                } else {
                    pre_decls.push(s);
                }
                Ok(())
            }
        }
    }

    fn lower_stmt(&mut self, node: &JsonValue) -> Result<Stmt, String> {
        let kind = node.get_str("kind").unwrap_or("");
        match kind {
            "NullStmt" => Ok(Stmt::Skip),
            "AttributedStmt" => {
                if let Some(last) = node.get_array("inner").and_then(|v| v.last()) {
                    self.lower_stmt(last)
                } else {
                    Ok(Stmt::Skip)
                }
            }
            "CompoundStmt" => self.lower_compound(node, false),
            "DeclStmt" => {
                let mut out = Vec::new();
                for d in node.get_array("inner").unwrap_or(&[]) {
                    if d.get_str("kind") != Some("VarDecl") {
                        continue;
                    }
                    let name = d.get_str("name").ok_or("VarDecl missing name")?.to_string();
                    let ty = type_from_node(d, self.typedefs);
                    collect_tags_in_ty(&ty, self.used_tags);
                    // Function-local `static` variable: hoist to TU-scoped static global
                    if d.get_str("storageClass") == Some("static") {
                        let idx = self.hoisted_globals.len();
                        let unique_name = format!("__static_{}_{}_{}", self.cur_fn_name, name, idx);
                        let is_const = is_const_ty(&ty);
                        let init = if let Some(init_node) = find_var_init(d) {
                            Some(self.lower_global_init_node(&ty, init_node)?)
                        } else {
                            None
                        };
                        self.hoisted_globals.push(GlobalDef {
                            is_static: true,
                            name: unique_name.clone(),
                            ty,
                            is_const,
                            init,
                        });
                        self.local_static_map.insert(name, unique_name);
                        continue;
                    }
                    let is_at = self.addr_taken.contains(&name)
                        || matches!(ty.unqual(), CTy::Struct(_) | CTy::Union(_) | CTy::Array(_, _));
                    if is_at {
                        self.addr_taken.insert(name.clone());
                    }
                    if !self.block_decls.contains(&name) {
                        self.block_decls.insert(name.clone());
                        self.local_set.insert(name.clone());
                        self.locals.push(LocalDecl {
                            name: name.clone(),
                            ty: ty.clone(),
                            is_address_taken: is_at,
                        });
                    }
                    if let Some(init) = find_var_init(d) {
                        let ikind = init.get_str("kind").unwrap_or("");
                        if is_at
                            && matches!(
                                ikind,
                                "InitListExpr" | "ImplicitValueInitExpr" | "StringLiteral"
                            )
                            && matches!(
                                ty.unqual(),
                                CTy::Struct(_) | CTy::Union(_) | CTy::Array(_, _)
                            )
                        {
                            let addr = Expr::AddrOfLocal(name, ty.clone());
                            out.extend(self.lower_init_into_lvalue(addr, &ty, init, false)?);
                        } else if is_at {
                            let addr = Expr::AddrOfLocal(name, ty.clone());
                            out.extend(self.lower_init_into_lvalue(addr, &ty, init, false)?);
                        } else {
                            let (mut pre, ie) = self.lower_expr(init)?;
                            pre.push(Stmt::SetLocal(name, ie));
                            out.extend(pre);
                        }
                    }
                }
                Ok(Stmt::seq_all(out))
            }
            "SwitchStmt" => {
                let children = node.get_array("inner").ok_or("SwitchStmt empty")?;
                if children.len() < 2 {
                    return Err("SwitchStmt < 2 children".to_string());
                }
                let cond_ty = type_from_node(&children[0], self.typedefs);
                let cond_kind = int_kind_of(&cond_ty);
                let (mut stmts, ce) = self.lower_expr(&children[0])?;
                let body_node = children.last().unwrap();
                let mut cases: Vec<(Option<String>, Vec<Stmt>)> = Vec::new();
                let mut pre_decls: Vec<Stmt> = Vec::new();
                if body_node.get_str("kind") == Some("CompoundStmt") {
                    for item in body_node.get_array("inner").unwrap_or(&[]) {
                        self.lower_switch_item(item, cond_kind, &mut cases, &mut pre_decls)?;
                    }
                } else {
                    self.lower_switch_item(body_node, cond_kind, &mut cases, &mut pre_decls)?;
                }
                stmts.extend(pre_decls);
                let mut acc = Stmt::Skip;
                for (k, body_stmts) in cases.into_iter().rev() {
                    acc = Stmt::SwitchCase(k, Box::new(Stmt::seq_all(body_stmts)), Box::new(acc));
                }
                stmts.push(Stmt::SwitchStmt(ce, Box::new(acc)));
                Ok(Stmt::seq_all(stmts))
            }
            "CaseStmt" | "DefaultStmt" => {
                // Rare standalone case/default nested inside another stmt; lower its inner stmt
                if let Some(sub) = node.get_array("inner").and_then(|v| v.last()) {
                    self.lower_stmt(sub)
                } else {
                    Ok(Stmt::Skip)
                }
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
                let has_cont = stmt_has_top_continue(&children[0]);
                let body = self.lower_stmt(&children[0])?;
                let (c_pre, ce) = self.lower_expr(&children[1])?;
                if has_cont {
                    let first = self.fresh_tmp(CTy::Int("i32"));
                    let mut cond_check = c_pre;
                    cond_check.push(Stmt::IfElse(
                        Expr::Unary("logNot", Box::new(ce), CTy::Int("i32")),
                        Box::new(Stmt::Break),
                        Box::new(Stmt::Skip),
                    ));
                    let loop_body = Stmt::seq_all(vec![
                        Stmt::IfElse(
                            Expr::Unary("logNot", Box::new(Expr::Var(first.clone(), CTy::Int("i32"))), CTy::Int("i32")),
                            Box::new(Stmt::seq_all(cond_check)),
                            Box::new(Stmt::Skip),
                        ),
                        Stmt::SetLocal(first.clone(), Expr::IntLit("i32", 0)),
                        body,
                    ]);
                    Ok(Stmt::seq_all(vec![
                        Stmt::SetLocal(first, Expr::IntLit("i32", 1)),
                        Stmt::WhileLoop(Expr::IntLit("i32", 1), Box::new(loop_body)),
                    ]))
                } else {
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
                let has_inc = children[3].get_str("kind").is_some();
                let inc_s = if has_inc {
                    self.lower_stmt(&children[3])?
                } else {
                    Stmt::Skip
                };
                let has_cont = has_inc && stmt_has_top_continue(&children[4]);
                let body = self.lower_stmt(&children[4])?;
                let mut loop_body = Vec::new();
                if has_cont {
                    let first = self.fresh_tmp(CTy::Int("i32"));
                    out.push(Stmt::SetLocal(first.clone(), Expr::IntLit("i32", 1)));
                    loop_body.push(Stmt::IfElse(
                        Expr::Unary("logNot", Box::new(Expr::Var(first.clone(), CTy::Int("i32"))), CTy::Int("i32")),
                        Box::new(inc_s),
                        Box::new(Stmt::Skip),
                    ));
                    loop_body.push(Stmt::SetLocal(first, Expr::IntLit("i32", 0)));
                    loop_body.extend(c_pre);
                    loop_body.push(Stmt::IfElse(
                        Expr::Unary("logNot", Box::new(ce), CTy::Int("i32")),
                        Box::new(Stmt::Break),
                        Box::new(Stmt::Skip),
                    ));
                    loop_body.push(body);
                    out.push(Stmt::WhileLoop(
                        Expr::IntLit("i32", 1),
                        Box::new(Stmt::seq_all(loop_body)),
                    ));
                } else if !c_pre.is_empty() {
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
                    .map(|s| s.to_string())
                    .or_else(|| {
                        node.get_str("targetLabelDeclId").map(|id| {
                            self.label_names
                                .get(id)
                                .cloned()
                                .unwrap_or_else(|| id.to_string())
                        })
                    })
                    .unwrap_or_else(|| "L_unknown".to_string());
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
                // Expression statement — preserve potentially-trapping expressions (e.g. `p + 1;`, `c << 31;`).
                let ety = type_from_node(node, self.typedefs);
                let (mut pre, e) = self.lower_expr(node)?;
                if !ety.is_void()
                    && !matches!(ety.unqual(), CTy::Struct(_) | CTy::Union(_) | CTy::Array(_, _))
                    && expr_can_trap(&e)
                {
                    let tmp = self.fresh_tmp(ety);
                    pre.push(Stmt::SetLocal(tmp, e));
                }
                Ok(Stmt::seq_all(pre))
            }
        }
    }
}

fn register_typedef(decl: &JsonValue, typedefs: &mut HashMap<String, CTy>) {
    if let Some(name) = decl.get_str("name") {
        let enum_node = decl
            .get_array("inner")
            .and_then(|v| v.first())
            .and_then(|c| {
                if c.get_str("kind") == Some("EnumType") {
                    Some(c)
                } else {
                    c.get_array("inner")
                        .and_then(|v| v.first())
                        .filter(|g| g.get_str("kind") == Some("EnumType"))
                }
            });
        let is_enum = enum_node.is_some();
        let enum_id = enum_node
            .and_then(|en| en.get("decl"))
            .and_then(|d| d.get_str("id"));
        let qt = decl.get("type").and_then(|t| t.get_str("qualType")).unwrap_or("");
        let desug = decl
            .get("type")
            .and_then(|t| t.get_str("desugaredQualType"))
            .unwrap_or("");
        let resolved = if is_enum || qt.starts_with("enum ") {
            enum_id
                .and_then(|id| typedefs.get(&format!("__enum_id:{id}")))
                .or_else(|| typedefs.get(qt))
                .or_else(|| typedefs.get(desug))
                .cloned()
                .unwrap_or(CTy::Int("u32"))
        } else if desug == name && qt.starts_with("struct ") {
            CTy::Struct(sanitize_record_tag(qt.trim_start_matches("struct ")))
        } else if desug == name && qt.starts_with("union ") {
            CTy::Union(sanitize_record_tag(qt.trim_start_matches("union ")))
        } else {
            type_from_node(decl, typedefs)
        };
        let eff_qt = if !desug.is_empty() { desug } else { qt };
        let is_bare_fn_ty = matches!(resolved, CTy::FnPtr { .. })
            && eff_qt.trim().ends_with(')')
            && !eff_qt.contains("(*");
        if is_bare_fn_ty {
            typedefs.insert(format!("__bare_fn:{name}"), resolved.clone());
        }
        typedefs.insert(name.to_string(), resolved);
    }
}

fn collect_nested_typedefs(root: &JsonValue, typedefs: &mut HashMap<String, CTy>) {
    let mut stack = vec![root];
    let mut found = Vec::new();
    while let Some(node) = stack.pop() {
        match node {
            JsonValue::Object(entries) => {
                if node.get_str("kind") == Some("TypedefDecl") && node.get("type").is_some() {
                    found.push(node);
                }
                for (_, v) in entries {
                    stack.push(v);
                }
            }
            JsonValue::Array(items) => {
                for it in items.iter().rev() {
                    stack.push(it);
                }
            }
            _ => {}
        }
    }
    for td in found {
        register_typedef(td, typedefs);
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
    let mut header_static_fns: HashMap<String, &JsonValue> = HashMap::new();
    let mut header_static_vars: HashMap<String, &JsonValue> = HashMap::new();
    let mut main_decls: Vec<&JsonValue> = Vec::new();
    let mut bitfield_ids: HashSet<String> = HashSet::new();
    collect_bitfield_and_enum_ids(ast, &mut bitfield_ids, &mut enum_consts);

    // Pass 1: collect typedefs, enum constants, and function signatures across TU + headers
    for (decl, origin) in declarations_with_sources(ast) {
        let kind = decl.get_str("kind").unwrap_or("");
        match kind {
            "TypedefDecl" => {
                register_typedef(decl, &mut typedefs);
            }
            "EnumDecl" => {
                let mut next_val: i128 = 0;
                let mut has_neg = false;
                for c in decl.get_array("inner").unwrap_or(&[]) {
                    if c.get_str("kind") == Some("EnumConstantDecl") {
                        if let Some(cname) = c.get_str("name") {
                            if let Some(init) = find_var_init(c) {
                                if let Some(v) = eval_const_expr(init, &enum_consts, &typedefs, &cfg.layouts) {
                                    next_val = v;
                                }
                            }
                            if next_val < 0 {
                                has_neg = true;
                            }
                            if let Some(cid) = c.get_str("id") {
                                enum_consts.insert(format!("__id:{cid}"), next_val);
                            }
                            enum_consts.insert(cname.to_string(), next_val);
                            next_val += 1;
                        }
                    }
                }
                let enum_ty = if has_neg { CTy::Int("i32") } else { CTy::Int("u32") };
                if let Some(id) = decl.get_str("id") {
                    typedefs.insert(format!("__enum_id:{id}"), enum_ty.clone());
                }
                if let Some(ename) = decl.get_str("name") {
                    if !ename.is_empty() {
                        typedefs.insert(format!("enum {ename}"), enum_ty);
                    }
                }
            }
            "FunctionDecl" => {
                if let Some(name) = decl.get_str("name") {
                    let sig = fn_sig_from_type(decl, &typedefs);
                    fn_sigs.insert(name.to_string(), sig);
                    let orig_real = origin.as_deref().map(realpath_string);
                    if orig_real.as_deref() == Some(source_real.as_str()) {
                        main_decls.push(decl);
                        if decl.get_str("storageClass") == Some("static") {
                            static_fns.insert(name.to_string());
                        }
                    } else if decl.get_str("storageClass") == Some("static")
                        && orig_real.as_deref().map(|p| !is_system_header(p)).unwrap_or(false)
                        && decl
                            .get_array("inner")
                            .map(|v| v.iter().any(|c| c.get_str("kind") == Some("CompoundStmt")))
                            .unwrap_or(false)
                    {
                        header_static_fns.insert(name.to_string(), decl);
                    }
                }
            }
            "VarDecl" => {
                let orig_real = origin.as_deref().map(realpath_string);
                if orig_real.as_deref() == Some(source_real.as_str()) {
                    main_decls.push(decl);
                    if decl.get_str("storageClass") == Some("static") {
                        if let Some(name) = decl.get_str("name") {
                            static_globals.insert(name.to_string());
                        }
                    }
                } else if decl.get_str("storageClass") == Some("static")
                    && orig_real.as_deref().map(|p| !is_system_header(p)).unwrap_or(false)
                {
                    if let Some(name) = decl.get_str("name") {
                        header_static_vars.insert(name.to_string(), decl);
                    }
                }
            }
            _ => {}
        }
    }

    // Demand-driven transitive closure of `static inline` functions & `static` globals in project headers
    let mut needed_header_fns: BTreeSet<String> = BTreeSet::new();
    let mut needed_header_vars: BTreeSet<String> = BTreeSet::new();
    let mut ref_worklist: Vec<String> = Vec::new();
    for d in &main_decls {
        collect_decl_refs(d, &mut ref_worklist);
    }
    while let Some(rname) = ref_worklist.pop() {
        if let Some(&fdecl) = header_static_fns.get(&rname) {
            if needed_header_fns.insert(rname.clone()) {
                static_fns.insert(rname.clone());
                collect_decl_refs(fdecl, &mut ref_worklist);
            }
        }
        if let Some(&vdecl) = header_static_vars.get(&rname) {
            if needed_header_vars.insert(rname.clone()) {
                static_globals.insert(rname.clone());
                collect_decl_refs(vdecl, &mut ref_worklist);
            }
        }
    }

    // Pass 2: lower definitions originating in `source_real` plus referenced header `static` definitions
    let mut globals: Vec<GlobalDef> = Vec::new();
    let mut fns: Vec<FnDef> = Vec::new();
    let mut used_tags: BTreeSet<String> = BTreeSet::new();
    let mut const_asserts: BTreeMap<String, i128> = BTreeMap::new();
    let mut ext_protos: BTreeMap<String, FnProto> = BTreeMap::new();
    let mut emitted_header_fns: HashSet<String> = HashSet::new();
    let mut emitted_header_vars: HashSet<String> = HashSet::new();

    for (decl, origin) in declarations_with_sources(ast) {
        let in_source = origin.as_deref().map(realpath_string).as_deref() == Some(source_real.as_str());
        let kind = decl.get_str("kind").unwrap_or("");
        if !in_source {
            let name = decl.get_str("name").unwrap_or("");
            match kind {
                "FunctionDecl" => {
                    let has_body = decl
                        .get_array("inner")
                        .map(|v| v.iter().any(|c| c.get_str("kind") == Some("CompoundStmt")))
                        .unwrap_or(false);
                    if !has_body
                        || decl.get_str("storageClass") != Some("static")
                        || !needed_header_fns.contains(name)
                        || !emitted_header_fns.insert(name.to_string())
                    {
                        continue;
                    }
                }
                "VarDecl" => {
                    if decl.get_str("storageClass") != Some("static")
                        || !needed_header_vars.contains(name)
                        || !emitted_header_vars.insert(name.to_string())
                    {
                        continue;
                    }
                }
                _ => continue,
            }
        }
        match kind {
            "VarDecl" => {
                if decl.get_str("storageClass") == Some("extern") {
                    continue;
                }
                let name = decl.get_str("name").ok_or("global VarDecl missing name")?.to_string();
                let ty = type_from_node(decl, &typedefs);
                let is_static = decl.get_str("storageClass") == Some("static")
                    || static_globals.contains(&name);
                let is_const = is_const_ty(&ty);
                collect_tags_in_ty(&ty, &mut used_tags);
                let mut hoisted_from_global = Vec::new();
                let init = if decl.get_str("init").is_some() {
                    if let Some(init_node) = find_var_init(decl) {
                        let mut gctx = FnLowerCtx {
                            tu_id: &cfg.c_name,
                            cur_fn_name: &name,
                            static_fns: &static_fns,
                            static_globals: &static_globals,
                            enum_consts: &enum_consts,
                            typedefs: &typedefs,
                            fn_sigs: &fn_sigs,
                            layouts: &cfg.layouts,
                            bitfield_ids: &bitfield_ids,
                            offsetofs: &cfg.offsetofs,
                            used_tags: &mut used_tags,
                            const_asserts: &mut const_asserts,
                            ext_protos: &mut ext_protos,
                            hoisted_globals: &mut hoisted_from_global,
                            local_static_map: HashMap::new(),
                            label_names: HashMap::new(),
                            local_set: HashSet::new(),
                            block_decls: HashSet::new(),
                            addr_taken: HashSet::new(),
                            locals: Vec::new(),
                            tmp_idx: 0,
                            opaque_vals: Vec::new(),
                        };
                        Some(gctx.lower_global_init_node(&ty, init_node)?)
                    } else {
                        None
                    }
                } else {
                    None
                };
                globals.extend(hoisted_from_global);
                if let Some(prev) = globals
                    .iter_mut()
                    .find(|g| g.name == name && g.is_static == is_static)
                {
                    if init.is_some() {
                        prev.ty = ty;
                        prev.is_const = is_const;
                        prev.init = init;
                    } else if matches!(prev.ty.unqual(), CTy::Array(_, 0))
                        && !matches!(ty.unqual(), CTy::Array(_, 0))
                    {
                        prev.ty = ty;
                        prev.is_const = is_const;
                    }
                } else {
                    globals.push(GlobalDef {
                        is_static,
                        name,
                        ty,
                        is_const,
                        init,
                    });
                }
            }
            "FunctionDecl" => {
                let children = decl.get_array("inner").unwrap_or(&[]);
                let Some(body_node) = children.iter().find(|c| c.get_str("kind") == Some("CompoundStmt")) else {
                    continue;
                };
                let name = decl.get_str("name").ok_or("FunctionDecl missing name")?.to_string();
                let is_static = decl.get_str("storageClass") == Some("static")
                    || static_fns.contains(&name);
                let (ret_ty, _, variadic) = fn_sig_from_type(decl, &typedefs);
                let mut params = Vec::new();
                let mut local_set = HashSet::new();
                let mut block_decls = HashSet::new();
                for c in children {
                    if c.get_str("kind") == Some("ParmVarDecl") {
                        let pname = c.get_str("name").unwrap_or("_arg").to_string();
                        let pty = type_from_node(c, &typedefs);
                        collect_tags_in_ty(&pty, &mut used_tags);
                        local_set.insert(pname.clone());
                        block_decls.insert(pname.clone());
                        params.push((pname, pty));
                    }
                }
                let mut fn_typedefs = typedefs.clone();
                collect_nested_typedefs(body_node, &mut fn_typedefs);
                let mut hoisted_globals = Vec::new();
                let mut ctx = FnLowerCtx {
                    tu_id: &cfg.c_name,
                    cur_fn_name: &name,
                    static_fns: &static_fns,
                    static_globals: &static_globals,
                    enum_consts: &enum_consts,
                    typedefs: &fn_typedefs,
                    fn_sigs: &fn_sigs,
                    layouts: &cfg.layouts,
                    bitfield_ids: &bitfield_ids,
                    offsetofs: &cfg.offsetofs,
                    used_tags: &mut used_tags,
                    const_asserts: &mut const_asserts,
                    ext_protos: &mut ext_protos,
                    hoisted_globals: &mut hoisted_globals,
                    local_static_map: HashMap::new(),
                    label_names: HashMap::new(),
                    local_set,
                    block_decls,
                    addr_taken: HashSet::new(),
                    locals: Vec::new(),
                    tmp_idx: 0,
                    opaque_vals: Vec::new(),
                };
                ctx.collect_addr_taken(body_node);
                let mut body = ctx.lower_compound(body_node, true)?;
                // Update is_address_taken flags on locals discovered during lowering
                for loc in &mut ctx.locals {
                    if ctx.addr_taken.contains(&loc.name) {
                        loc.is_address_taken = true;
                    }
                }
                // Spill address-taken parameters to stack locals (`__param_x` -> `&x`)
                let mut spill_stmts = Vec::new();
                for (pname, pty) in &mut params {
                    if ctx.addr_taken.contains(pname.as_str())
                        && !matches!(pty.unqual(), CTy::Struct(_) | CTy::Union(_))
                    {
                        let orig_name = pname.clone();
                        let reg_name = format!("__param_{orig_name}");
                        *pname = reg_name.clone();
                        ctx.locals.insert(
                            0,
                            LocalDecl {
                                name: orig_name.clone(),
                                ty: pty.clone(),
                                is_address_taken: true,
                            },
                        );
                        spill_stmts.push(Stmt::Store(
                            Expr::AddrOfLocal(orig_name, pty.clone()),
                            pty.unqual().clone(),
                            Expr::Var(reg_name, pty.clone()),
                        ));
                    }
                }
                if !spill_stmts.is_empty() {
                    spill_stmts.push(body);
                    body = Stmt::seq_all(spill_stmts);
                }
                let fn_locals = std::mem::take(&mut ctx.locals);
                drop(ctx);
                globals.extend(hoisted_globals);
                fns.push(FnDef {
                    is_static,
                    name,
                    ret_ty,
                    params,
                    variadic,
                    locals: fn_locals,
                    body,
                });
            }
            _ => {}
        }
    }

    // Transitively include any nested record tags referenced by fields of `used_tags`
    let mut tag_worklist: Vec<String> = used_tags.iter().cloned().collect();
    while let Some(t) = tag_worklist.pop() {
        if let Some(lay) = cfg.layouts.get(&t) {
            for f in &lay.fields {
                let fty = parse_ctype_with(&f.raw_ty, &typedefs);
                let mut sub = BTreeSet::new();
                collect_tags_in_ty(&fty, &mut sub);
                for st in sub {
                    if used_tags.insert(st.clone()) {
                        tag_worklist.push(st);
                    }
                }
            }
        }
    }

    if cfg.emit_json {
        return Ok(emit_core_json_tu(
            cfg,
            &used_tags,
            &typedefs,
            &globals,
            &ext_protos,
            &const_asserts,
            &fns,
        ));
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
    let max_init_depth = globals
        .iter()
        .filter_map(|g| g.init.as_ref().map(|i| i.max_depth()))
        .max()
        .unwrap_or(0);
    if max_init_depth >= 100 {
        let depth = (max_init_depth * 8).max(4096);
        writeln!(out, "set_option maxRecDepth {depth}\n").unwrap();
    }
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
            let is_union = lay.is_union || matches!(typedefs.get(&lay.tag), Some(CTy::Union(_)));
            tag_entries.push(format!(
                "    {{ tag := {}, isUnion := {}, size := {}, align := {}, fields := [{}] }}",
                lean_str(&lay.tag),
                if is_union { "true" } else { "false" },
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
            let init_field = match &g.init {
                None => String::new(),
                Some(gi) => format!(", init? := some {}", gi.to_lean()),
            };
            writeln!(
                out,
                "    {{ sym := {}, ty := {}, isConst := {}{} }}{comma}",
                lean_sym(tu, &g.name),
                g.ty.to_lean(),
                if g.is_const { "true" } else { "false" },
                init_field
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

fn init_list_elems(init: &JsonValue) -> &[JsonValue] {
    if let Some(arr) = init.get_array("inner") {
        if !arr.is_empty() {
            return arr;
        }
    }
    if let Some(af) = init.get_array("array_filler") {
        if af.len() > 1 {
            return &af[1..];
        }
    }
    &[]
}

fn find_var_init(decl: &JsonValue) -> Option<&JsonValue> {
    decl.get_array("inner")?.iter().find(|c| {
        let k = c.get_str("kind").unwrap_or("");
        !k.ends_with("Attr") && !k.ends_with("Comment")
    })
}

fn expr_can_trap(e: &Expr) -> bool {
    match e {
        Expr::IntLit(_, _)
        | Expr::FltLit(_, _)
        | Expr::NullPtr(_)
        | Expr::StrLit(_)
        | Expr::AddrOfLocal(_, _)
        | Expr::AddrOfGlobal(_, _, _)
        | Expr::AddrOfFn { .. } => false,
        Expr::Var(name, _) => !name.starts_with("__t"),
        _ => true,
    }
}

fn collect_tags_in_ty(ty: &CTy, out: &mut BTreeSet<String>) {
    match ty {
        CTy::Struct(t) | CTy::Union(t) => {
            out.insert(t.clone());
        }
        CTy::Ptr(inner) | CTy::Array(inner, _) | CTy::Const(inner) => {
            collect_tags_in_ty(inner, out);
        }
        CTy::FnPtr { ret, params, .. } => {
            collect_tags_in_ty(ret, out);
            for p in params {
                collect_tags_in_ty(p, out);
            }
        }
        _ => {}
    }
}

fn alignof_ctype(ty: &CTy, layouts: &HashMap<String, RecordLayout>) -> Option<usize> {
    match ty.unqual() {
        CTy::Void | CTy::Bool | CTy::Int("i8" | "u8") => Some(1),
        CTy::Int("i16" | "u16") => Some(2),
        CTy::Int("i32" | "u32") | CTy::Flt("f32") => Some(4),
        CTy::Int("i64" | "u64") | CTy::Flt("f64") | CTy::Ptr(_) | CTy::FnPtr { .. } => Some(8),
        CTy::Int("i128" | "u128") => Some(16),
        CTy::Array(elem, _) => alignof_ctype(elem, layouts),
        CTy::Struct(tag) | CTy::Union(tag) => layouts.get(tag).map(|l| l.align),
        _ => None,
    }
}

fn eval_const_expr(
    node: &JsonValue,
    enums: &HashMap<String, i128>,
    typedefs: &HashMap<String, CTy>,
    layouts: &HashMap<String, RecordLayout>,
) -> Option<i128> {
    let kind = node.get_str("kind")?;
    match kind {
        "ConstantExpr" | "ParenExpr" | "ExprWithCleanups" => {
            if let Some(val) = node.get_str("value") {
                return Some(parse_c_int_literal(val));
            }
            eval_const_expr(node.get_array("inner")?.first()?, enums, typedefs, layouts)
        }
        "ImplicitCastExpr" | "CStyleCastExpr" => {
            let v = eval_const_expr(node.get_array("inner")?.first()?, enums, typedefs, layouts)?;
            let ty = type_from_node(node, typedefs);
            match ty.unqual() {
                CTy::Bool => Some(if v != 0 { 1 } else { 0 }),
                CTy::Int(k) => Some(normalize_int_for_kind(v, k)),
                _ => Some(v),
            }
        }
        "GenericSelectionExpr" => {
            let sel = node
                .get_array("inner")?
                .iter()
                .find(|c| c.get_bool("selected") == Some(true))?;
            let expr = sel.get_array("inner")?.last()?;
            eval_const_expr(expr, enums, typedefs, layouts)
        }
        "IntegerLiteral" => Some(parse_c_int_literal(node.get_str("value")?)),
        "CharacterLiteral" => Some(node.get_i64("value")? as u32 as i32 as i128),
        "DeclRefExpr" => {
            let ref_decl = node.get("referencedDecl")?;
            if let Some(id) = ref_decl.get_str("id") {
                if let Some(&v) = enums.get(&format!("__id:{id}")) {
                    return Some(v);
                }
            }
            let name = ref_decl.get_str("name")?;
            enums.get(name).copied()
        }
        "UnaryExprOrTypeTraitExpr" => {
            let name = node.get_str("name").unwrap_or("");
            let target_ty = if let Some(at) = node.get("argType") {
                let raw = at
                    .get_str("desugaredQualType")
                    .or_else(|| at.get_str("qualType"))
                    .unwrap_or("");
                parse_ctype_with(raw, typedefs)
            } else if let Some(child) = node.get_array("inner").and_then(|v| v.first()) {
                type_from_node(child, typedefs)
            } else {
                return None;
            };
            match name {
                "sizeof" => sizeof_ctype(&target_ty, layouts).map(|n| n as i128),
                "alignof" | "__alignof" => alignof_ctype(&target_ty, layouts).map(|n| n as i128),
                _ => None,
            }
        }
        "UnaryOperator" => {
            let v = eval_const_expr(node.get_array("inner")?.first()?, enums, typedefs, layouts)?;
            match node.get_str("opcode")? {
                "-" => Some(v.wrapping_neg()),
                "+" => Some(v),
                "~" => Some(!v),
                "!" => Some(if v == 0 { 1 } else { 0 }),
                "__extension__" => Some(v),
                _ => None,
            }
        }
        "ConditionalOperator" => {
            let cs = node.get_array("inner")?;
            let c = eval_const_expr(cs.first()?, enums, typedefs, layouts)?;
            if c != 0 {
                eval_const_expr(cs.get(1)?, enums, typedefs, layouts)
            } else {
                eval_const_expr(cs.get(2)?, enums, typedefs, layouts)
            }
        }
        "BinaryOperator" => {
            let cs = node.get_array("inner")?;
            let l = eval_const_expr(cs.first()?, enums, typedefs, layouts)?;
            let op = node.get_str("opcode")?;
            if op == "&&" {
                return if l == 0 {
                    Some(0)
                } else {
                    Some(if eval_const_expr(cs.get(1)?, enums, typedefs, layouts)? != 0 { 1 } else { 0 })
                };
            }
            if op == "||" {
                return if l != 0 {
                    Some(1)
                } else {
                    Some(if eval_const_expr(cs.get(1)?, enums, typedefs, layouts)? != 0 { 1 } else { 0 })
                };
            }
            let r = eval_const_expr(cs.get(1)?, enums, typedefs, layouts)?;
            match op {
                "+" => Some(l.wrapping_add(r)),
                "-" => Some(l.wrapping_sub(r)),
                "*" => Some(l.wrapping_mul(r)),
                "/" => if r != 0 { Some(l / r) } else { None },
                "%" => if r != 0 { Some(l % r) } else { None },
                "|" => Some(l | r),
                "&" => Some(l & r),
                "^" => Some(l ^ r),
                "<<" => Some(l.wrapping_shl(r as u32)),
                ">>" => Some(l.wrapping_shr(r as u32)),
                "==" => Some(if l == r { 1 } else { 0 }),
                "!=" => Some(if l != r { 1 } else { 0 }),
                "<" => Some(if l < r { 1 } else { 0 }),
                "<=" => Some(if l <= r { 1 } else { 0 }),
                ">" => Some(if l > r { 1 } else { 0 }),
                ">=" => Some(if l >= r { 1 } else { 0 }),
                _ => None,
            }
        }
        _ => None,
    }
}

fn push_json_str(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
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

fn push_json_sym(out: &mut String, tu: Option<&str>, name: &str) {
    out.push('[');
    match tu {
        Some(t) => push_json_str(out, t),
        None => out.push_str("null"),
    }
    out.push(',');
    push_json_str(out, name);
    out.push(']');
}

fn push_json_cty(out: &mut String, ty: &CTy) {
    match ty {
        CTy::Void => out.push_str("[\"void\"]"),
        CTy::Bool => out.push_str("[\"bool\"]"),
        CTy::Int(k) => {
            out.push_str("[\"int\",");
            push_json_str(out, k);
            out.push(']');
        }
        CTy::Flt(k) => {
            out.push_str("[\"flt\",");
            push_json_str(out, k);
            out.push(']');
        }
        CTy::Ptr(t) => {
            out.push_str("[\"ptr\",");
            push_json_cty(out, t);
            out.push(']');
        }
        CTy::FnPtr { ret, params, variadic } => {
            out.push_str("[\"fnPtr\",");
            push_json_cty(out, ret);
            out.push_str(",[");
            for (i, p) in params.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                push_json_cty(out, p);
            }
            out.push_str(if *variadic { "],true]" } else { "],false]" });
        }
        CTy::Array(t, n) => {
            out.push_str("[\"array\",");
            push_json_cty(out, t);
            let _ = write!(out, ",{n}]");
        }
        CTy::Struct(s) => {
            out.push_str("[\"struct\",");
            push_json_str(out, s);
            out.push(']');
        }
        CTy::Union(s) => {
            out.push_str("[\"union\",");
            push_json_str(out, s);
            out.push(']');
        }
        CTy::Const(t) => {
            out.push_str("[\"const\",");
            push_json_cty(out, t);
            out.push(']');
        }
    }
}

fn push_json_expr(out: &mut String, expr: &Expr) {
    match expr {
        Expr::IntLit(k, v) => {
            out.push_str("[\"intLit\",");
            push_json_str(out, k);
            out.push(',');
            if *k == "u128" {
                let _ = write!(out, "\"{}\"]", *v as u128);
            } else {
                let _ = write!(out, "\"{v}\"]");
            }
        }
        Expr::FltLit(k, bits) => {
            out.push_str("[\"fltLit\",");
            push_json_str(out, k);
            let _ = write!(out, ",\"{bits}\"]");
        }
        Expr::NullPtr(t) => {
            out.push_str("[\"nullPtr\",");
            push_json_cty(out, t);
            out.push(']');
        }
        Expr::Var(n, t) => {
            out.push_str("[\"var\",");
            push_json_str(out, n);
            out.push(',');
            push_json_cty(out, t);
            out.push(']');
        }
        Expr::AddrOfLocal(n, t) => {
            out.push_str("[\"addrOfLocal\",");
            push_json_str(out, n);
            out.push(',');
            push_json_cty(out, t);
            out.push(']');
        }
        Expr::AddrOfGlobal(tu, n, t) => {
            out.push_str("[\"addrOfGlobal\",");
            push_json_sym(out, tu.as_deref(), n);
            out.push(',');
            push_json_cty(out, t);
            out.push(']');
        }
        Expr::AddrOfFn { tu, name, ret, params, variadic } => {
            out.push_str("[\"addrOfFn\",");
            push_json_sym(out, tu.as_deref(), name);
            out.push(',');
            push_json_cty(out, ret);
            out.push_str(",[");
            for (i, p) in params.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                push_json_cty(out, p);
            }
            out.push_str(if *variadic { "],true]" } else { "],false]" });
        }
        Expr::StrLit(bs) => {
            out.push_str("[\"strLit\",[");
            for (i, b) in bs.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                let _ = write!(out, "{b}");
            }
            out.push_str("]]");
        }
        Expr::Unary(op, a, t) => {
            out.push_str("[\"unary\",");
            push_json_str(out, op);
            out.push(',');
            push_json_expr(out, a);
            out.push(',');
            push_json_cty(out, t);
            out.push(']');
        }
        Expr::Binary(op, l, r, t) => {
            out.push_str("[\"binary\",");
            push_json_str(out, op);
            out.push(',');
            push_json_expr(out, l);
            out.push(',');
            push_json_expr(out, r);
            out.push(',');
            push_json_cty(out, t);
            out.push(']');
        }
        Expr::PtrAdd(b, et, i) => {
            out.push_str("[\"ptrAdd\",");
            push_json_expr(out, b);
            out.push(',');
            push_json_cty(out, et);
            out.push(',');
            push_json_expr(out, i);
            out.push(']');
        }
        Expr::PtrDiff(l, r, et) => {
            out.push_str("[\"ptrDiff\",");
            push_json_expr(out, l);
            out.push(',');
            push_json_expr(out, r);
            out.push(',');
            push_json_cty(out, et);
            out.push(']');
        }
        Expr::FieldAddr(b, tag, fld) => {
            out.push_str("[\"fieldAddr\",");
            push_json_expr(out, b);
            out.push(',');
            push_json_str(out, tag);
            out.push(',');
            push_json_str(out, fld);
            out.push(']');
        }
        Expr::Cast(t, a) => {
            out.push_str("[\"cast\",");
            push_json_cty(out, t);
            out.push(',');
            push_json_expr(out, a);
            out.push(']');
        }
        Expr::VaArg(ap, t) => {
            out.push_str("[\"vaArg\",");
            push_json_expr(out, ap);
            out.push(',');
            push_json_cty(out, t);
            out.push(']');
        }
    }
}

fn push_json_local_decl(out: &mut String, l: &LocalDecl) {
    out.push('[');
    push_json_str(out, &l.name);
    out.push(',');
    push_json_cty(out, &l.ty);
    out.push_str(if l.is_address_taken { ",true]" } else { ",false]" });
}

fn push_json_stmt(out: &mut String, root: &Stmt) {
    enum JTask<'a> {
        Lit(&'static str),
        Node(&'a Stmt),
    }
    let mut stack: Vec<JTask<'_>> = vec![JTask::Node(root)];
    while let Some(task) = stack.pop() {
        match task {
            JTask::Lit(s) => out.push_str(s),
            JTask::Node(stmt) => match stmt {
                Stmt::Skip => out.push_str("[\"skip\"]"),
                Stmt::Seq(s1, s2) => {
                    out.push_str("[\"seq\",");
                    stack.push(JTask::Lit("]"));
                    stack.push(JTask::Node(s2));
                    stack.push(JTask::Lit(","));
                    stack.push(JTask::Node(s1));
                }
                Stmt::Scope(decls, body) => {
                    out.push_str("[\"scope\",[");
                    for (i, d) in decls.iter().enumerate() {
                        if i > 0 {
                            out.push(',');
                        }
                        push_json_local_decl(out, d);
                    }
                    out.push_str("],");
                    stack.push(JTask::Lit("]"));
                    stack.push(JTask::Node(body));
                }
                Stmt::SetLocal(n, e) => {
                    out.push_str("[\"setLocal\",");
                    push_json_str(out, n);
                    out.push(',');
                    push_json_expr(out, e);
                    out.push(']');
                }
                Stmt::Load(d, a, t) => {
                    out.push_str("[\"load\",");
                    push_json_str(out, d);
                    out.push(',');
                    push_json_expr(out, a);
                    out.push(',');
                    push_json_cty(out, t);
                    out.push(']');
                }
                Stmt::Store(a, t, v) => {
                    out.push_str("[\"store\",");
                    push_json_expr(out, a);
                    out.push(',');
                    push_json_cty(out, t);
                    out.push(',');
                    push_json_expr(out, v);
                    out.push(']');
                }
                Stmt::LoadBitfield(d, b, tag, fld) => {
                    out.push_str("[\"loadBitfield\",");
                    push_json_str(out, d);
                    out.push(',');
                    push_json_expr(out, b);
                    out.push(',');
                    push_json_str(out, tag);
                    out.push(',');
                    push_json_str(out, fld);
                    out.push(']');
                }
                Stmt::StoreBitfield(b, tag, fld, v) => {
                    out.push_str("[\"storeBitfield\",");
                    push_json_expr(out, b);
                    out.push(',');
                    push_json_str(out, tag);
                    out.push(',');
                    push_json_str(out, fld);
                    out.push(',');
                    push_json_expr(out, v);
                    out.push(']');
                }
                Stmt::Call(dst, cal, args) => {
                    out.push_str("[\"call\",");
                    match dst {
                        None => out.push_str("null"),
                        Some(s) => push_json_str(out, s),
                    }
                    out.push(',');
                    push_json_expr(out, cal);
                    out.push_str(",[");
                    for (i, a) in args.iter().enumerate() {
                        if i > 0 {
                            out.push(',');
                        }
                        push_json_expr(out, a);
                    }
                    out.push_str("]]");
                }
                Stmt::IfElse(c, t, e) => {
                    out.push_str("[\"ifElse\",");
                    push_json_expr(out, c);
                    out.push(',');
                    stack.push(JTask::Lit("]"));
                    stack.push(JTask::Node(e));
                    stack.push(JTask::Lit(","));
                    stack.push(JTask::Node(t));
                }
                Stmt::SwitchStmt(c, cs) => {
                    out.push_str("[\"switchStmt\",");
                    push_json_expr(out, c);
                    out.push(',');
                    stack.push(JTask::Lit("]"));
                    stack.push(JTask::Node(cs));
                }
                Stmt::SwitchCase(k, b, next) => {
                    out.push_str("[\"switchCase\",");
                    match k {
                        Some(v) => push_json_str(out, v),
                        None => out.push_str("null"),
                    }
                    out.push(',');
                    stack.push(JTask::Lit("]"));
                    stack.push(JTask::Node(next));
                    stack.push(JTask::Lit(","));
                    stack.push(JTask::Node(b));
                }
                Stmt::WhileLoop(c, b) => {
                    out.push_str("[\"whileLoop\",");
                    push_json_expr(out, c);
                    out.push(',');
                    stack.push(JTask::Lit("]"));
                    stack.push(JTask::Node(b));
                }
                Stmt::Break => out.push_str("[\"break\"]"),
                Stmt::Continue => out.push_str("[\"continue\"]"),
                Stmt::Goto(l) => {
                    out.push_str("[\"goto\",");
                    push_json_str(out, l);
                    out.push(']');
                }
                Stmt::Label(l, b) => {
                    out.push_str("[\"label\",");
                    push_json_str(out, l);
                    out.push(',');
                    stack.push(JTask::Lit("]"));
                    stack.push(JTask::Node(b));
                }
                Stmt::Return(None) => out.push_str("[\"return\",null]"),
                Stmt::Return(Some(e)) => {
                    out.push_str("[\"return\",");
                    push_json_expr(out, e);
                    out.push(']');
                }
            },
        }
    }
}

fn push_json_global_init(out: &mut String, gi: &GlobalInit) {
    match gi {
        GlobalInit::Zero => out.push_str("[\"zero\"]"),
        GlobalInit::Expr(e) => {
            out.push_str("[\"expr\",");
            push_json_expr(out, e);
            out.push(']');
        }
        GlobalInit::List(es) => {
            out.push_str("[\"list\",[");
            for (i, e) in es.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                push_json_global_init(out, e);
            }
            out.push_str("]]");
        }
        GlobalInit::UnionField(f, v) => {
            out.push_str("[\"unionField\",");
            push_json_str(out, f);
            out.push(',');
            push_json_global_init(out, v);
            out.push(']');
        }
    }
}

fn emit_core_json_tu(
    cfg: &CoreConfig,
    used_tags: &BTreeSet<String>,
    typedefs: &HashMap<String, CTy>,
    globals: &[GlobalDef],
    ext_protos: &BTreeMap<String, FnProto>,
    const_asserts: &BTreeMap<String, i128>,
    fns: &[FnDef],
) -> String {
    let mut out = String::with_capacity(65536);
    out.push_str("{\"tuId\":");
    push_json_str(&mut out, &cfg.c_name);
    out.push_str(",\"cFile\":");
    push_json_str(&mut out, &cfg.c_name);
    out.push_str(",\"includes\":[");
    for (i, h) in cfg.includes.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_json_str(&mut out, h);
    }
    out.push_str("],\"tags\":[");
    let mut first_tag = true;
    for tag in used_tags {
        if tag == "__va_list_tag" {
            continue;
        }
        if let Some(lay) = cfg.layouts.get(tag) {
            if !first_tag {
                out.push(',');
            }
            first_tag = false;
            let is_union = lay.is_union || matches!(typedefs.get(&lay.tag), Some(CTy::Union(_)));
            out.push_str("{\"tag\":");
            push_json_str(&mut out, &lay.tag);
            let _ = write!(
                out,
                ",\"isUnion\":{},\"size\":{},\"align\":{},\"fields\":[",
                if is_union { "true" } else { "false" },
                lay.size,
                lay.align
            );
            for (fi, f) in lay.fields.iter().enumerate() {
                if fi > 0 {
                    out.push(',');
                }
                out.push('[');
                push_json_str(&mut out, &f.name);
                let _ = write!(out, ",{},", f.offset);
                push_json_cty(&mut out, &parse_ctype_with(&f.raw_ty, typedefs));
                match f.bit_offset {
                    Some((s, w)) => {
                        let _ = write!(out, ",[{s},{w}]]");
                    }
                    None => out.push_str(",null]"),
                }
            }
            out.push_str("]}");
        }
    }
    out.push_str("],\"globals\":[");
    for (i, g) in globals.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let tu = if g.is_static { Some(cfg.c_name.as_str()) } else { None };
        out.push('[');
        push_json_sym(&mut out, tu, &g.name);
        out.push(',');
        push_json_cty(&mut out, &g.ty);
        out.push_str(if g.is_const { ",true," } else { ",false," });
        match &g.init {
            None => out.push_str("null"),
            Some(gi) => push_json_global_init(&mut out, gi),
        }
        out.push(']');
    }
    out.push_str("],\"extProtos\":[");
    for (i, p) in ext_protos.values().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push('[');
        push_json_sym(&mut out, None, &p.name);
        out.push(',');
        push_json_cty(&mut out, &p.ret_ty);
        out.push_str(",[");
        for (pi, pt) in p.params.iter().enumerate() {
            if pi > 0 {
                out.push(',');
            }
            push_json_cty(&mut out, pt);
        }
        out.push_str(if p.variadic { "],true]" } else { "],false]" });
    }
    out.push_str("],\"constAsserts\":[");
    for (i, (k, v)) in const_asserts.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push('[');
        push_json_str(&mut out, k);
        let _ = write!(out, ",\"{v}\"]");
    }
    out.push_str("],\"fns\":[");
    for (i, f) in fns.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let tu = if f.is_static { Some(cfg.c_name.as_str()) } else { None };
        out.push_str("{\"sym\":");
        push_json_sym(&mut out, tu, &f.name);
        out.push_str(",\"retTy\":");
        push_json_cty(&mut out, &f.ret_ty);
        out.push_str(",\"params\":[");
        for (pi, (pn, pt)) in f.params.iter().enumerate() {
            if pi > 0 {
                out.push(',');
            }
            out.push('[');
            push_json_str(&mut out, pn);
            out.push(',');
            push_json_cty(&mut out, pt);
            out.push(']');
        }
        out.push_str(if f.variadic { "],\"variadic\":true,\"locals\":[" } else { "],\"variadic\":false,\"locals\":[" });
        for (li, l) in f.locals.iter().enumerate() {
            if li > 0 {
                out.push(',');
            }
            push_json_local_decl(&mut out, l);
        }
        out.push_str("],\"body\":");
        push_json_stmt(&mut out, &f.body);
        out.push('}');
    }
    out.push_str("]}");
    out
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

    #[test]
    fn test_parse_ctype_ptr_to_array_multidim_and_anon_union() {
        assert_eq!(
            parse_ctype("const unsigned char (*)[16]"),
            CTy::Ptr(Box::new(CTy::Array(
                Box::new(CTy::Const(Box::new(CTy::Int("u8")))),
                16
            )))
        );
        assert_eq!(
            parse_ctype("int [3][4]"),
            CTy::Array(Box::new(CTy::Array(Box::new(CTy::Int("i32")), 4)), 3)
        );
        assert_eq!(
            parse_ctype("union (unnamed union at include/openssl/des.h:43:5) *"),
            CTy::Ptr(Box::new(CTy::Union("__anon_43_5".into())))
        );
        assert_eq!(
            sanitize_record_tag("(unnamed struct at crypto/ec/curve448/point_448.h:28:9)"),
            sanitize_record_tag("(unnamed at crypto/ec/curve448/point_448.h:28:9)")
        );
        assert_eq!(
            sanitize_record_tag("Outer::(unnamed at foo.h:10:3)"),
            "Outer__anon_10_3"
        );
    }

    #[test]
    fn test_parse_record_layouts_unnamed_typedef_and_nested_anon() {
        let dump = "\
*** Dumping AST Record Layout
         0 | gz_state
         0 |   int mode
         8 |   union (anonymous at foo.h:10:3)
         8 |     struct (anonymous at foo.h:11:5)
         8 |       int lo
        12 |       int hi
         8 |     unsigned long full
           | [sizeof=16, align=8]
";
        let map = parse_record_layouts(dump);
        let lay = map.get("gz_state").expect("gz_state layout");
        assert_eq!(lay.size, 16);
        let names: Vec<&str> = lay.fields.iter().map(|f| f.name.as_str()).collect();
        assert_eq!(names, vec!["mode", "lo", "hi", "full"]);
        assert_eq!(lay.fields[1].offset, 8);
        assert_eq!(lay.fields[2].offset, 12);
        assert_eq!(lay.fields[3].offset, 8);
    }

    #[test]
    fn test_octal_escape_fnptr_field_and_const_fnptr() {
        assert_eq!(
            unescape_c_string("\"a\\00012\\077\\x0a\""),
            vec![b'a', 0, b'1', b'2', b'?', b'\n']
        );
        assert_eq!(
            split_field_decl("int (*)(int) fn"),
            Some(("int (*)(int)".to_string(), "fn".to_string()))
        );
        assert_eq!(
            parse_ctype("int (*const)(int)"),
            CTy::Const(Box::new(CTy::FnPtr {
                ret: Box::new(CTy::Int("i32")),
                params: vec![CTy::Int("i32")],
                variadic: false,
            }))
        );
    }

    #[test]
    fn test_int128_fnptr_array_and_anon_init_tree() {
        assert_eq!(parse_ctype("__int128"), CTy::Int("i128"));
        assert_eq!(parse_ctype("unsigned __int128"), CTy::Int("u128"));
        assert_eq!(
            parse_ctype("int (**)(void)"),
            CTy::Ptr(Box::new(CTy::FnPtr {
                ret: Box::new(CTy::Int("i32")),
                params: vec![],
                variadic: false,
            }))
        );
        assert_eq!(
            parse_ctype("int (*[8])(void)"),
            CTy::Array(
                Box::new(CTy::FnPtr {
                    ret: Box::new(CTy::Int("i32")),
                    params: vec![],
                    variadic: false,
                }),
                8
            )
        );
        let dump = "\
*** Dumping AST Record Layout
         0 | struct s
         0 |   int a
         4 |   struct s::(anonymous at t.c:1:12)
         4 |     int b
         8 |     int c
        12 |   int d
           | [sizeof=16, align=4]
";
        let map = parse_record_layouts(dump);
        let lay = map.get("s").expect("struct s");
        assert_eq!(lay.init_tree.len(), 3);
        assert!(matches!(lay.init_tree[0], InitSlot::Field(0)));
        assert!(matches!(lay.init_tree[1], InitSlot::AnonRecord { is_union: false, ref slots } if slots.len() == 2));
        assert!(matches!(lay.init_tree[2], InitSlot::Field(3)));
        assert_eq!(normalize_int_for_kind(0xffffffff_i128, "i8"), -1);
        assert_eq!(
            normalize_int_for_kind(0xf000000000000000_u64 as i128, "i64"),
            -1152921504606846976_i128
        );
        assert_eq!(split_field_decl("unsigned int "), None);
        assert_eq!(split_field_decl("unsigned int s"), Some(("unsigned int".to_string(), "s".to_string())));
    }

    #[test]
    fn test_curl_fnptr_param_and_const_fnptr_array() {
        // Function taking a function-pointer parameter must NOT misparse nested `(*`
        assert_eq!(
            parse_ctype("void (struct bufref *, const void *, unsigned long, void (*)(void *))"),
            CTy::FnPtr {
                ret: Box::new(CTy::Void),
                params: vec![
                    CTy::Ptr(Box::new(CTy::Struct("bufref".to_string()))),
                    CTy::Ptr(Box::new(CTy::Const(Box::new(CTy::Void)))),
                    CTy::Int("u64"),
                    CTy::FnPtr {
                        ret: Box::new(CTy::Void),
                        params: vec![CTy::Ptr(Box::new(CTy::Void))],
                        variadic: false,
                    },
                ],
                variadic: false,
            }
        );
        // Array of const function pointers: `int (*const[6])(void)` and its decayed pointer `int (*const *)(void)`
        assert_eq!(
            parse_ctype("int (*const[6])(void)"),
            CTy::Array(
                Box::new(CTy::Const(Box::new(CTy::FnPtr {
                    ret: Box::new(CTy::Int("i32")),
                    params: vec![],
                    variadic: false,
                }))),
                6
            )
        );
        assert_eq!(
            parse_ctype("int (*const *)(void)"),
            CTy::Ptr(Box::new(CTy::Const(Box::new(CTy::FnPtr {
                ret: Box::new(CTy::Int("i32")),
                params: vec![],
                variadic: false,
            }))))
        );
        // Enum type parses as u32
        assert_eq!(parse_ctype("enum CURLcode"), CTy::Int("u32"));
    }
}
