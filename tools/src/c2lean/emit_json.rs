//! Compact JSON `Core.TranslationUnit` serializer (lossless parity with `emit_lean`).

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;

use super::ctype::parse_ctype_with;
use super::ir::{CTy, Expr, FnDef, FnProto, GlobalDef, GlobalInit, LocalDecl, Stmt};
use super::lower_tu::CoreConfig;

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
                Stmt::SealLocal(n) => {
                    out.push_str("[\"sealLocal\",");
                    push_json_str(out, n);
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

pub(super) fn emit_core_json_tu(
    cfg: &CoreConfig,
    used_tags: &BTreeSet<String>,
    typedefs: &HashMap<String, CTy>,
    globals: &[GlobalDef],
    ext_protos: &BTreeMap<String, FnProto>,
    const_asserts: &BTreeMap<String, i128>,
    fns: &[FnDef],
) -> Result<String, String> {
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
                push_json_cty(&mut out, &parse_ctype_with(&f.raw_ty, typedefs)?);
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
    Ok(out)
}

