//! Expression, lvalue, and C literal lowering into ANF `Core.IR`.

use super::ctype::{
    alignof_ctype, compute_offsetof, fn_sig_from_type, int_kind_of, parse_ctype_with,
    sizeof_ctype, type_from_node,
};
use super::ir::{
    builtin_callee_name, int_kind_bounds, is_unsigned_int_ty, CTy, Expr, FnProto, Stmt,
};
use super::json::JsonValue;
use super::lower_init::FnLowerCtx;
use super::lower_tu::{collect_tags_in_ty, expr_can_trap, init_list_elems};

pub(super) fn parse_c_int_literal(s: &str) -> i128 {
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

pub(super) fn unescape_c_string(s: &str) -> Vec<u8> {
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

pub(super) fn one_expr_for_type(ty: &CTy) -> Expr {
    match ty.unqual() {
        CTy::Flt("f32") => Expr::FltLit("f32", 1.0_f32.to_bits() as u64),
        CTy::Flt("f64") => Expr::FltLit("f64", 1.0_f64.to_bits()),
        _ => Expr::IntLit(int_kind_of(ty), 1),
    }
}

pub(super) fn normalize_int_for_kind(v: i128, k: &str) -> i128 {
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

pub(super) fn zero_expr_for_type(ty: &CTy) -> Expr {
    match ty.unqual() {
        CTy::Bool => Expr::Cast(CTy::Bool, Box::new(Expr::IntLit("i32", 0))),
        CTy::Int(k) => Expr::IntLit(k, 0),
        CTy::Flt(k) => Expr::FltLit(k, 0),
        CTy::Ptr(p) => Expr::NullPtr((**p).clone()),
        CTy::FnPtr { .. } => Expr::Cast(ty.unqual().clone(), Box::new(Expr::IntLit("i32", 0))),
        _ => Expr::IntLit("i32", 0),
    }
}


impl<'a> FnLowerCtx<'a> {
    pub(super) fn collect_addr_taken(&mut self, root: &JsonValue) {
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
    pub(super) fn lower_lvalue(&mut self, node: &JsonValue) -> Result<(Vec<Stmt>, Expr, CTy), String> {
        let kind = node.get_str("kind").unwrap_or("");
        let ty = type_from_node(node, self.typedefs)?;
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
                    let (ret, params, variadic) = match self.fn_sigs.get(&name).cloned() {
                        Some(sig) => sig,
                        None => fn_sig_from_type(node, self.typedefs)?,
                    };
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
                        let base_ty = type_from_node(base_node, self.typedefs)?;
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
                    let base_ty = type_from_node(base_node, self.typedefs)?;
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
                let t0 = type_from_node(&children[0], self.typedefs)?;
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

    /// Lower the struct/union assignment `lhs = rhs` to its effect. Returns the statements with
    /// the address and type of the left operand.
    fn lower_struct_assign(
        &mut self,
        lhs_n: &JsonValue,
        rhs_n: &JsonValue,
    ) -> Result<(Vec<Stmt>, Expr, CTy), String> {
        let (mut stmts, addr, elem_ty) = self.lower_lvalue(lhs_n)?;
        collect_tags_in_ty(&elem_ty, self.used_tags);
        stmts.extend(self.lower_init_into_lvalue(addr.clone(), &elem_ty, rhs_n, false)?);
        Ok((stmts, addr, elem_ty))
    }

    /// Lower an expression evaluated only for its effects: an expression statement, an operand
    /// of a cast to `void`, the left operand of a comma. A scalar that can trap is still
    /// computed. A struct/union assignment is performed without reading its value back.
    pub(super) fn lower_discarded(&mut self, node: &JsonValue) -> Result<Vec<Stmt>, String> {
        let ty = type_from_node(node, self.typedefs)?;
        let is_agg = matches!(ty.unqual(), CTy::Struct(_) | CTy::Union(_));
        let inner = self.unwrap_parens(node);
        if is_agg
            && inner.get_str("kind") == Some("BinaryOperator")
            && inner.get_str("opcode") == Some("=")
        {
            if let Some([lhs_n, rhs_n]) = inner.get_array("inner") {
                return Ok(self.lower_struct_assign(lhs_n, rhs_n)?.0);
            }
        }
        let (mut pre, e) = self.lower_expr(node)?;
        if !ty.is_void()
            && !is_agg
            && !matches!(ty.unqual(), CTy::Array(_, _))
            && expr_can_trap(&e)
        {
            let tmp = self.fresh_tmp(ty);
            pre.push(Stmt::SetLocal(tmp, e));
        }
        Ok(pre)
    }

    /// Lower any expression into `(hoisted_stmts, pure_expr)`.
    pub(super) fn lower_expr(&mut self, node: &JsonValue) -> Result<(Vec<Stmt>, Expr), String> {
        let kind = node.get_str("kind").unwrap_or("");
        let ty = type_from_node(node, self.typedefs)?;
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
                let root_ty = parse_ctype_with(type_text, self.typedefs)?;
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
                    raw_tys.push(type_from_node(c, self.typedefs)?);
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
                if !matches!(ty.unqual(), CTy::Array(_, _)) {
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
                let mut pre = self.lower_init_into_lvalue(addr.clone(), &ty, node, false)?;
                if matches!(ty.unqual(), CTy::Array(_, _)) {
                    return Ok((pre, Expr::Var(tmp, ty)));
                }
                let val_tmp = self.fresh_tmp(ty.clone());
                pre.push(Stmt::Load(val_tmp.clone(), addr, ty.clone()));
                Ok((pre, Expr::Var(val_tmp, ty)))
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
                    "ToVoid" => Ok((self.lower_discarded(child)?, Expr::IntLit("i32", 0))),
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
                    let (ret, params, variadic) = match self.fn_sigs.get(&name).cloned() {
                        Some(sig) => sig,
                        None => fn_sig_from_type(ref_decl, self.typedefs)?,
                    };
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
                let arg_ty = if let Some(q) = node
                    .get("argType")
                    .and_then(|t| t.get_str("desugaredQualType").or_else(|| t.get_str("qualType")))
                {
                    parse_ctype_with(q, self.typedefs)?
                } else if let Some(c) = node.get_array("inner").and_then(|v| v.first()) {
                    type_from_node(c, self.typedefs)?
                } else {
                    return Err(format!("UnaryExprOrTypeTraitExpr `{op}` missing type/argument"));
                };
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
                            // The value of the assignment: the left operand, read back.
                            let (mut stmts, addr, elem_ty) = self.lower_struct_assign(lhs_n, rhs_n)?;
                            let tmp = self.fresh_tmp(elem_ty.clone());
                            stmts.push(Stmt::Load(tmp.clone(), addr, elem_ty.clone()));
                            return Ok((stmts, Expr::Var(tmp, elem_ty)));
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
                        let mut pre1 = self.lower_discarded(lhs_n)?;
                        let (pre2, re) = self.lower_expr(rhs_n)?;
                        pre1.extend(pre2);
                        Ok((pre1, re))
                    }
                    _ => {
                        let lt = type_from_node(lhs_n, self.typedefs)?;
                        let rt = type_from_node(rhs_n, self.typedefs)?;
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
                let common_ty = type_from_node(&children[0], self.typedefs)?;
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
                            let t2 = self.fresh_tmp(type_from_node(&children[2], self.typedefs)?);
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
                        let out_ptr_ty = type_from_node(&children[3], self.typedefs)?;
                        if let CTy::Ptr(inner) = out_ptr_ty.unqual() {
                            if let CTy::Int(out_k) = inner.unqual() {
                                if let Some((omin, omax)) = int_kind_bounds(out_k) {
                                    let a_ty = type_from_node(&children[1], self.typedefs)?;
                                    let b_ty = type_from_node(&children[2], self.typedefs)?;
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
                    arg_tys.push(type_from_node(arg, self.typedefs)?);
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

}
