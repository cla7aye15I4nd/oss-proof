//! Core-IR Rust AST types and helper predicates.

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
    SealLocal(String),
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

