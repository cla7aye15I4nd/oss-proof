//! Statement, control-flow, and scope lowering into `Core.Stmt`.

use std::collections::{HashMap, HashSet};

use super::ctype::{int_kind_of, type_from_node};
use super::ir::{is_const_ty, CTy, Expr, GlobalDef, LocalDecl, Stmt};
use super::json::JsonValue;
use super::lower_expr::normalize_int_for_kind;
use super::lower_init::FnLowerCtx;
use super::lower_tu::{collect_tags_in_ty, eval_const_expr, find_var_init};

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

fn has_any_switch_label(node: &JsonValue) -> bool {
    match node.get_str("kind").unwrap_or("") {
        "CaseStmt" | "DefaultStmt" => true,
        "SwitchStmt" => false,
        _ => node
            .get_array("inner")
            .map(|cs| cs.iter().any(has_any_switch_label))
            .unwrap_or(false),
    }
}

fn label_wraps_switch_case(node: &JsonValue) -> bool {
    let mut cur = node;
    loop {
        match cur.get_str("kind").unwrap_or("") {
            "CaseStmt" | "DefaultStmt" => return true,
            "LabelStmt" => {
                let Some(sub) = cur.get_array("inner").and_then(|v| v.first()) else {
                    return false;
                };
                cur = sub;
            }
            "AttributedStmt" => {
                let Some(sub) = cur.get_array("inner").and_then(|v| v.last()) else {
                    return false;
                };
                cur = sub;
            }
            _ => return false,
        }
    }
}

/// Returns true if `body_node` needs general label/goto switch dispatch (nested `case`/`default`,
/// GNU case range `case a ... b:`, or pre-case declarations/statements before the first `case`).
fn switch_needs_general_lowering(body_node: &JsonValue) -> bool {
    let check_item = |mut cur: &JsonValue, seen_case: &mut bool| -> bool {
        loop {
            match cur.get_str("kind").unwrap_or("") {
                "CaseStmt" => {
                    *seen_case = true;
                    let cs = cur.get_array("inner").unwrap_or(&[]);
                    if cs.len() >= 3 {
                        return true; // GNU case range
                    }
                    let Some(sub) = cs.last() else {
                        return false;
                    };
                    cur = sub;
                }
                "DefaultStmt" => {
                    *seen_case = true;
                    let Some(sub) = cur.get_array("inner").and_then(|v| v.first()) else {
                        return false;
                    };
                    cur = sub;
                }
                "AttributedStmt" => {
                    let Some(sub) = cur.get_array("inner").and_then(|v| v.last()) else {
                        return false;
                    };
                    cur = sub;
                }
                "LabelStmt" if label_wraps_switch_case(cur) => {
                    let Some(sub) = cur.get_array("inner").and_then(|v| v.first()) else {
                        return false;
                    };
                    cur = sub;
                }
                _ => {
                    return !*seen_case || has_any_switch_label(cur);
                }
            }
        }
    };
    let mut seen_case = false;
    if body_node.get_str("kind") == Some("CompoundStmt") {
        for item in body_node.get_array("inner").unwrap_or(&[]) {
            if check_item(item, &mut seen_case) {
                return true;
            }
        }
        false
    } else {
        check_item(body_node, &mut seen_case)
    }
}

pub(super) fn collect_bitfield_and_enum_ids(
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
                                let empty_off = HashMap::new();
                                if let Some(v) = eval_const_expr(init, enum_consts, &empty_td, &empty_lay, &empty_off) {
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

impl<'a> FnLowerCtx<'a> {
    fn lower_scoped<F>(&mut self, f: F) -> Result<Stmt, String>
    where
        F: FnOnce(&mut Self) -> Result<Stmt, String>,
    {
        let saved_locals_len = self.locals.len();
        let saved_local_set = self.local_set.clone();
        let saved_block_decls = std::mem::take(&mut self.block_decls);
        let saved_local_static = self.local_static_map.clone();
        let body = f(self)?;
        self.block_decls = saved_block_decls;
        self.local_static_map = saved_local_static;
        self.local_set = saved_local_set;
        if self.locals.len() == saved_locals_len {
            Ok(body)
        } else {
            let added = self.locals.split_off(saved_locals_len);
            let mut block_locals = Vec::new();
            for mut loc in added {
                if self.addr_taken.contains(&loc.name) {
                    loc.is_address_taken = true;
                }
                // Keep non-address-taken ANF register temporaries (`__t*`) at function level.
                if !loc.is_address_taken && loc.name.starts_with("__t") {
                    self.locals.push(loc);
                } else {
                    block_locals.push(loc);
                }
            }
            if block_locals.is_empty() {
                Ok(body)
            } else {
                Ok(Stmt::Scope(block_locals, Box::new(body)))
            }
        }
    }

    fn extract_addr_locals(&mut self, saved_len: usize) -> Vec<LocalDecl> {
        if self.locals.len() <= saved_len {
            return Vec::new();
        }
        let added = self.locals.split_off(saved_len);
        let mut scoped = Vec::new();
        for mut loc in added {
            if self.addr_taken.contains(&loc.name) {
                loc.is_address_taken = true;
            }
            if loc.is_address_taken {
                scoped.push(loc);
            } else {
                self.locals.push(loc);
            }
        }
        scoped
    }

    pub(super) fn lower_compound(&mut self, node: &JsonValue, is_root: bool) -> Result<Stmt, String> {
        if is_root {
            let mut out = Vec::new();
            for c in node.get_array("inner").unwrap_or(&[]) {
                out.push(self.lower_stmt(c)?);
            }
            return Ok(Stmt::seq_all(out));
        }
        self.lower_scoped(|this| {
            let mut out = Vec::new();
            for c in node.get_array("inner").unwrap_or(&[]) {
                out.push(this.lower_stmt(c)?);
            }
            Ok(Stmt::seq_all(out))
        })
    }

    fn collect_switch_cases(
        &self,
        node: &JsonValue,
        sw_id: usize,
        label_map: &mut HashMap<String, String>,
        cases: &mut Vec<(i128, Option<i128>, String)>,
        default_lbl: &mut Option<String>,
    ) -> Result<(), String> {
        match node.get_str("kind").unwrap_or("") {
            "SwitchStmt" => Ok(()),
            "CaseStmt" => {
                let cs = node.get_array("inner").ok_or("CaseStmt empty")?;
                if cs.len() < 2 {
                    return Err("CaseStmt < 2 children".to_string());
                }
                let lo = eval_const_expr(&cs[0], self.enum_consts, self.typedefs, self.layouts, self.offsetofs)
                    .ok_or_else(|| {
                        format!("cannot evaluate constant CaseStmt expression: {:?}", cs[0].get_str("kind"))
                    })?;
                let hi = if cs.len() >= 3 {
                    Some(
                        eval_const_expr(&cs[1], self.enum_consts, self.typedefs, self.layouts, self.offsetofs)
                            .ok_or_else(|| {
                                format!(
                                    "cannot evaluate constant CaseStmt range end: {:?}",
                                    cs[1].get_str("kind")
                                )
                            })?,
                    )
                } else {
                    None
                };
                let lbl = format!("__sw{sw_id}_c{}", cases.len());
                if let Some(id) = node.get_str("id") {
                    label_map.insert(id.to_string(), lbl.clone());
                }
                cases.push((lo, hi, lbl));
                if let Some(sub) = cs.last() {
                    self.collect_switch_cases(sub, sw_id, label_map, cases, default_lbl)?;
                }
                Ok(())
            }
            "DefaultStmt" => {
                let lbl = format!("__sw{sw_id}_def");
                if let Some(id) = node.get_str("id") {
                    label_map.insert(id.to_string(), lbl.clone());
                }
                *default_lbl = Some(lbl);
                if let Some(sub) = node.get_array("inner").and_then(|v| v.first()) {
                    self.collect_switch_cases(sub, sw_id, label_map, cases, default_lbl)?;
                }
                Ok(())
            }
            _ => {
                for c in node.get_array("inner").unwrap_or(&[]) {
                    self.collect_switch_cases(c, sw_id, label_map, cases, default_lbl)?;
                }
                Ok(())
            }
        }
    }

    fn lower_switch_item(
        &mut self,
        node: &JsonValue,
        cond_kind: &str,
        cases: &mut Vec<(Option<String>, Vec<Stmt>)>,
    ) -> Result<(), String> {
        let kind = node.get_str("kind").unwrap_or("");
        match kind {
            "AttributedStmt" => {
                if let Some(last) = node.get_array("inner").and_then(|v| v.last()) {
                    return self.lower_switch_item(last, cond_kind, cases);
                }
                Ok(())
            }
            "CaseStmt" => {
                let cs = node.get_array("inner").ok_or("CaseStmt empty")?;
                if cs.len() < 2 {
                    return Err("CaseStmt < 2 children".to_string());
                }
                let val = eval_const_expr(&cs[0], self.enum_consts, self.typedefs, self.layouts, self.offsetofs).ok_or_else(|| {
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
                self.lower_switch_item(sub, cond_kind, cases)
            }
            "DefaultStmt" => {
                let cs = node.get_array("inner").ok_or("DefaultStmt empty")?;
                cases.push((None, Vec::new()));
                if let Some(sub) = cs.first() {
                    self.lower_switch_item(sub, cond_kind, cases)?;
                }
                Ok(())
            }
            "LabelStmt" => {
                let lbl = node.get_str("name").unwrap_or("L_unknown").to_string();
                if let Some(sub) = node.get_array("inner").and_then(|v| v.first()) {
                    if label_wraps_switch_case(sub) {
                        let start_idx = cases.len();
                        self.lower_switch_item(sub, cond_kind, cases)?;
                        if let Some((_, body)) = cases.get_mut(start_idx) {
                            let inner = if body.is_empty() {
                                Stmt::Skip
                            } else {
                                Stmt::seq_all(std::mem::take(body))
                            };
                            body.push(Stmt::Label(lbl, Box::new(inner)));
                        }
                        return Ok(());
                    }
                    let s = self.lower_stmt(sub)?;
                    let labeled = Stmt::Label(lbl, Box::new(s));
                    if let Some((_, cur_body)) = cases.last_mut() {
                        cur_body.push(labeled);
                    }
                }
                Ok(())
            }
            _ => {
                let s = self.lower_stmt(node)?;
                if let Some((_, cur_body)) = cases.last_mut() {
                    cur_body.push(s);
                }
                Ok(())
            }
        }
    }

    pub(super) fn lower_stmt(&mut self, node: &JsonValue) -> Result<Stmt, String> {
        let kind = node.get_str("kind").unwrap_or("");
        match kind {
            "NullStmt" => Ok(Stmt::Skip),
            "GCCAsmStmt" => {
                // Zero-operand asm hints such as `__asm__("nop")`, `__asm__(".p2align 6")`,
                // or compiler barriers `__asm__("")` have no data operands and act as no-ops.
                // An asm statement with operands reaches this point only when its template is
                // not empty or it has outputs (`clang_ast::erase_noop_asm` removed the others).
                let has_operands = node
                    .get_array("inner")
                    .map(|v| !v.is_empty())
                    .unwrap_or(false);
                if has_operands {
                    Err("inline GCCAsmStmt with operands is not supported".to_string())
                } else {
                    Ok(Stmt::Skip)
                }
            }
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
                    let ty = type_from_node(d, self.typedefs)?;
                    collect_tags_in_ty(&ty, self.used_tags);
                    // Block-scope `extern` declaration re-exposes the file-scope symbol,
                    // unmasking any outer local or function-local `static` of the same name.
                    if d.get_str("storageClass") == Some("extern") {
                        self.local_set.remove(&name);
                        self.local_static_map.remove(&name);
                        continue;
                    }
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
                            let addr = Expr::AddrOfLocal(name.clone(), ty.clone());
                            out.extend(self.lower_init_into_lvalue(addr, &ty, init, false)?);
                        } else if is_at {
                            let addr = Expr::AddrOfLocal(name.clone(), ty.clone());
                            out.extend(self.lower_init_into_lvalue(addr, &ty, init, false)?);
                        } else {
                            let (mut pre, ie) = self.lower_expr(init)?;
                            pre.push(Stmt::SetLocal(name.clone(), ie));
                            out.extend(pre);
                        }
                    }
                    if is_at && self.ty_needs_seal(&ty) {
                        out.push(Stmt::SealLocal(name));
                    }
                }
                Ok(Stmt::seq_all(out))
            }
            "SwitchStmt" => {
                let children = node.get_array("inner").ok_or("SwitchStmt empty")?;
                if children.len() < 2 {
                    return Err("SwitchStmt < 2 children".to_string());
                }
                let cond_ty = type_from_node(&children[0], self.typedefs)?;
                let cond_kind = int_kind_of(&cond_ty);
                let (mut stmts, ce) = self.lower_expr(&children[0])?;
                let body_node = children.last().unwrap();
                if switch_needs_general_lowering(body_node) {
                    let sw_id = self.switch_idx;
                    self.switch_idx += 1;
                    let mut label_map = HashMap::new();
                    let mut case_entries = Vec::new();
                    let mut default_lbl = None;
                    self.collect_switch_cases(
                        body_node,
                        sw_id,
                        &mut label_map,
                        &mut case_entries,
                        &mut default_lbl,
                    )?;
                    let (norm_ty, norm_kind, ce_norm) = if matches!(cond_ty.unqual(), CTy::Bool) {
                        (
                            CTy::Int("i32"),
                            "i32",
                            Expr::Cast(CTy::Int("i32"), Box::new(ce)),
                        )
                    } else {
                        (CTy::Int(cond_kind), cond_kind, ce)
                    };
                    let cond_tmp = self.fresh_tmp(norm_ty.clone());
                    stmts.push(Stmt::SetLocal(cond_tmp.clone(), ce_norm));
                    let mut dispatch = match default_lbl {
                        Some(dl) => Stmt::Goto(dl),
                        None => Stmt::Break,
                    };
                    for (lo, hi_opt, lbl) in case_entries.into_iter().rev() {
                        let lo_n = normalize_int_for_kind(lo, norm_kind);
                        let cond_e = if let Some(hi) = hi_opt {
                            let hi_n = normalize_int_for_kind(hi, norm_kind);
                            let ge_lo = Expr::Binary(
                                "ge",
                                Box::new(Expr::Var(cond_tmp.clone(), norm_ty.clone())),
                                Box::new(Expr::IntLit(norm_kind, lo_n)),
                                CTy::Int("i32"),
                            );
                            let le_hi = Expr::Binary(
                                "le",
                                Box::new(Expr::Var(cond_tmp.clone(), norm_ty.clone())),
                                Box::new(Expr::IntLit(norm_kind, hi_n)),
                                CTy::Int("i32"),
                            );
                            Expr::Binary("bitAnd", Box::new(ge_lo), Box::new(le_hi), CTy::Int("i32"))
                        } else {
                            Expr::Binary(
                                "eq",
                                Box::new(Expr::Var(cond_tmp.clone(), norm_ty.clone())),
                                Box::new(Expr::IntLit(norm_kind, lo_n)),
                                CTy::Int("i32"),
                            )
                        };
                        dispatch = Stmt::IfElse(cond_e, Box::new(Stmt::Goto(lbl)), Box::new(dispatch));
                    }
                    self.switch_label_maps.push(label_map);
                    let lowered_body = self.lower_stmt(body_node);
                    self.switch_label_maps.pop();
                    let body = lowered_body?;
                    stmts.push(Stmt::SwitchStmt(
                        Expr::IntLit("i32", 0),
                        Box::new(Stmt::SwitchCase(
                            Some("0".to_string()),
                            Box::new(Stmt::seq_all(vec![dispatch, body])),
                            Box::new(Stmt::Skip),
                        )),
                    ));
                    Ok(Stmt::seq_all(stmts))
                } else {
                    let sw_body = self.lower_scoped(|this| {
                        let mut cases: Vec<(Option<String>, Vec<Stmt>)> = Vec::new();
                        if body_node.get_str("kind") == Some("CompoundStmt") {
                            for item in body_node.get_array("inner").unwrap_or(&[]) {
                                this.lower_switch_item(item, cond_kind, &mut cases)?;
                            }
                        } else {
                            this.lower_switch_item(body_node, cond_kind, &mut cases)?;
                        }
                        let mut acc = Stmt::Skip;
                        for (k, body_stmts) in cases.into_iter().rev() {
                            acc = Stmt::SwitchCase(k, Box::new(Stmt::seq_all(body_stmts)), Box::new(acc));
                        }
                        Ok(Stmt::SwitchStmt(ce, Box::new(acc)))
                    })?;
                    stmts.push(sw_body);
                    Ok(Stmt::seq_all(stmts))
                }
            }
            "CaseStmt" | "DefaultStmt" => {
                let lbl_opt = node
                    .get_str("id")
                    .and_then(|id| self.switch_label_maps.last().and_then(|m| m.get(id).cloned()));
                let sub_stmt = if let Some(sub) = node.get_array("inner").and_then(|v| v.last()) {
                    self.lower_stmt(sub)?
                } else {
                    Stmt::Skip
                };
                if let Some(lbl) = lbl_opt {
                    Ok(Stmt::Label(lbl, Box::new(sub_stmt)))
                } else {
                    Ok(sub_stmt)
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
                let saved_len = self.locals.len();
                let (c_pre, ce) = self.lower_expr(&children[0])?;
                let body = self.lower_stmt(&children[1])?;
                let iter_at = self.extract_addr_locals(saved_len);
                if c_pre.is_empty() && iter_at.is_empty() {
                    Ok(Stmt::WhileLoop(ce, Box::new(body)))
                } else {
                    let mut loop_stmts = c_pre;
                    loop_stmts.push(Stmt::IfElse(
                        Expr::Unary("logNot", Box::new(ce), CTy::Int("i32")),
                        Box::new(Stmt::Break),
                        Box::new(Stmt::Skip),
                    ));
                    loop_stmts.push(body);
                    let iter_body = Stmt::seq_all(loop_stmts);
                    let wrapped = if iter_at.is_empty() {
                        iter_body
                    } else {
                        Stmt::Scope(iter_at, Box::new(iter_body))
                    };
                    Ok(Stmt::WhileLoop(Expr::IntLit("i32", 1), Box::new(wrapped)))
                }
            }
            "DoStmt" => {
                let children = node.get_array("inner").ok_or("DoStmt empty")?;
                if children.len() < 2 {
                    return Err("DoStmt < 2 children".to_string());
                }
                let has_cont = stmt_has_top_continue(&children[0]);
                let saved_len = self.locals.len();
                let body = self.lower_stmt(&children[0])?;
                let (c_pre, ce) = self.lower_expr(&children[1])?;
                let iter_at = self.extract_addr_locals(saved_len);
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
                    let wrapped = if iter_at.is_empty() {
                        loop_body
                    } else {
                        Stmt::Scope(iter_at, Box::new(loop_body))
                    };
                    Ok(Stmt::seq_all(vec![
                        Stmt::SetLocal(first, Expr::IntLit("i32", 1)),
                        Stmt::WhileLoop(Expr::IntLit("i32", 1), Box::new(wrapped)),
                    ]))
                } else {
                    let mut loop_stmts = vec![body];
                    loop_stmts.extend(c_pre);
                    loop_stmts.push(Stmt::IfElse(
                        Expr::Unary("logNot", Box::new(ce), CTy::Int("i32")),
                        Box::new(Stmt::Break),
                        Box::new(Stmt::Skip),
                    ));
                    let iter_body = Stmt::seq_all(loop_stmts);
                    let wrapped = if iter_at.is_empty() {
                        iter_body
                    } else {
                        Stmt::Scope(iter_at, Box::new(iter_body))
                    };
                    Ok(Stmt::WhileLoop(Expr::IntLit("i32", 1), Box::new(wrapped)))
                }
            }
            "ForStmt" => {
                let children = node.get_array("inner").ok_or("ForStmt empty")?;
                if children.len() < 5 {
                    return Err("ForStmt < 5 children".to_string());
                }
                self.lower_scoped(|this| {
                    let mut out = Vec::new();
                    if children[0].get_str("kind").is_some() {
                        out.push(this.lower_stmt(&children[0])?);
                    }
                    let iter_len = this.locals.len();
                    let (c_pre, ce) = if children[2].get_str("kind").is_some() {
                        this.lower_expr(&children[2])?
                    } else {
                        (vec![], Expr::IntLit("i32", 1))
                    };
                    let has_inc = children[3].get_str("kind").is_some();
                    let inc_s = if has_inc {
                        this.lower_stmt(&children[3])?
                    } else {
                        Stmt::Skip
                    };
                    let has_cont = has_inc && stmt_has_top_continue(&children[4]);
                    let body = this.lower_stmt(&children[4])?;
                    let iter_at = this.extract_addr_locals(iter_len);
                    let mut loop_body = Vec::new();
                    if has_cont {
                        let first = this.fresh_tmp(CTy::Int("i32"));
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
                        let inner = Stmt::seq_all(loop_body);
                        let wrapped = if iter_at.is_empty() {
                            inner
                        } else {
                            Stmt::Scope(iter_at, Box::new(inner))
                        };
                        out.push(Stmt::WhileLoop(Expr::IntLit("i32", 1), Box::new(wrapped)));
                    } else if !c_pre.is_empty() || !iter_at.is_empty() {
                        loop_body.extend(c_pre);
                        loop_body.push(Stmt::IfElse(
                            Expr::Unary("logNot", Box::new(ce.clone()), CTy::Int("i32")),
                            Box::new(Stmt::Break),
                            Box::new(Stmt::Skip),
                        ));
                        loop_body.push(body);
                        loop_body.push(inc_s);
                        let inner = Stmt::seq_all(loop_body);
                        let wrapped = if iter_at.is_empty() {
                            inner
                        } else {
                            Stmt::Scope(iter_at, Box::new(inner))
                        };
                        out.push(Stmt::WhileLoop(Expr::IntLit("i32", 1), Box::new(wrapped)));
                    } else {
                        loop_body.push(body);
                        loop_body.push(inc_s);
                        out.push(Stmt::WhileLoop(ce, Box::new(Stmt::seq_all(loop_body))));
                    }
                    Ok(Stmt::seq_all(out))
                })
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
                Ok(Stmt::seq_all(self.lower_discarded(node)?))
            }
        }
    }
}
