//! Core-IR Rust AST types and Lean pretty-printing helpers.

use std::fmt::Write as _;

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
    pub(super) fn unqual(&self) -> &CTy {
        match self {
            CTy::Const(inner) => inner.unqual(),
            other => other,
        }
    }

    pub(super) fn is_void(&self) -> bool {
        matches!(self.unqual(), CTy::Void)
    }

    pub(super) fn is_ptr_like(&self) -> bool {
        matches!(self.unqual(), CTy::Ptr(_) | CTy::Array(_, _))
    }

    pub(super) fn ptr_elem(&self) -> Option<&CTy> {
        match self.unqual() {
            CTy::Ptr(inner) | CTy::Array(inner, _) => Some(inner),
            _ => None,
        }
    }

    pub(super) fn record_tag(&self) -> Option<String> {
        match self.unqual() {
            CTy::Struct(t) | CTy::Union(t) => Some(t.clone()),
            CTy::Ptr(inner) => inner.record_tag(),
            _ => None,
        }
    }

    pub(super) fn to_lean(&self) -> String {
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
pub(super) enum Expr {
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
    pub(super) fn to_lean(&self) -> String {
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
pub(super) enum Stmt {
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
    pub(super) fn seq_all(mut stmts: Vec<Stmt>) -> Stmt {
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

    pub(super) fn to_lean(&self, indent: usize) -> String {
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
pub(super) struct LocalDecl {
    pub(super) name: String,
    pub(super) ty: CTy,
    pub(super) is_address_taken: bool,
}

#[derive(Debug, Clone)]
pub(super) struct FnDef {
    pub(super) is_static: bool,
    pub(super) name: String,
    pub(super) ret_ty: CTy,
    pub(super) params: Vec<(String, CTy)>,
    pub(super) variadic: bool,
    pub(super) locals: Vec<LocalDecl>,
    pub(super) body: Stmt,
}

#[derive(Debug, Clone)]
pub(super) enum GlobalInit {
    Zero,
    Expr(Expr),
    List(Vec<GlobalInit>),
    UnionField(String, Box<GlobalInit>),
}

impl GlobalInit {
    pub(super) fn to_lean(&self) -> String {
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

    pub(super) fn max_depth(&self) -> usize {
        match self {
            GlobalInit::Zero | GlobalInit::Expr(_) => 1,
            GlobalInit::List(es) => es.len() + es.iter().map(|e| e.max_depth()).max().unwrap_or(0),
            GlobalInit::UnionField(_, v) => 1 + v.max_depth(),
        }
    }
}

pub(super) fn is_system_header(path: &str) -> bool {
    path.starts_with("/usr/include/")
        || path.starts_with("/usr/lib/")
        || path.starts_with("/usr/local/include/")
        || path.starts_with("/opt/homebrew/")
        || path.starts_with("/nix/store/")
        || path.starts_with("/Library/")
}

pub(super) fn collect_decl_refs(root: &JsonValue, out: &mut Vec<String>) {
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

pub(super) fn is_const_ty(ty: &CTy) -> bool {
    match ty {
        CTy::Const(_) => true,
        CTy::Array(inner, _) => is_const_ty(inner),
        _ => false,
    }
}

pub(super) fn builtin_callee_name(mut node: &JsonValue) -> Option<&str> {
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

pub(super) fn is_unsigned_int_ty(ty: &CTy) -> bool {
    matches!(ty, CTy::Int("u8" | "u16" | "u32" | "u64") | CTy::Bool)
}

pub(super) fn int_kind_bounds(k: &str) -> Option<(i128, i128)> {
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
pub(super) struct GlobalDef {
    pub(super) is_static: bool,
    pub(super) name: String,
    pub(super) ty: CTy,
    pub(super) is_const: bool,
    pub(super) init: Option<GlobalInit>,
}

#[derive(Debug, Clone)]
pub(super) struct FnProto {
    pub(super) name: String,
    pub(super) ret_ty: CTy,
    pub(super) params: Vec<CTy>,
    pub(super) variadic: bool,
}

pub(super) fn lean_str(s: &str) -> String {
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

pub(super) fn lean_sym(tu: Option<&str>, name: &str) -> String {
    match tu {
        None => format!("⟨none, {}⟩", lean_str(name)),
        Some(t) => format!("⟨some {}, {}⟩", lean_str(t), lean_str(name)),
    }
}

