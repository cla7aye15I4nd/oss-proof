//! Statement, control-flow, and scope lowering into `Core.Stmt`.

use std::collections::{HashMap, HashSet};

use super::ctype::{int_kind_of, type_from_node};
use super::ir::{is_const_ty, CTy, Expr, GlobalDef, LocalDecl, Stmt};
use super::json::JsonValue;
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

fn stmt_contains_label(node: &JsonValue) -> bool {
    match node.get_str("kind").unwrap_or("") {
        "LabelStmt" => true,
        _ => node
            .get_array("inner")
            .map(|cs| cs.iter().any(stmt_contains_label))
            .unwrap_or(false),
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

impl<'a> FnLowerCtx<'a> {
    pub(super) fn lower_compound(&mut self, node: &JsonValue, is_root: bool) -> Result<Stmt, String> {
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
            if !is_root {
                self.local_set = saved_local_set;
            }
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
            "LabelStmt" => {
                let lbl = node.get_str("name").unwrap_or("L_unknown").to_string();
                if let Some(sub) = node.get_array("inner").and_then(|v| v.first()) {
                    let sub_kind = sub.get_str("kind").unwrap_or("");
                    if matches!(
                        sub_kind,
                        "CaseStmt" | "DefaultStmt" | "LabelStmt" | "AttributedStmt"
                    ) {
                        let start_idx = cases.len();
                        self.lower_switch_item(sub, cond_kind, cases, pre_decls)?;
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
                    } else {
                        pre_decls.push(labeled);
                    }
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

    pub(super) fn lower_stmt(&mut self, node: &JsonValue) -> Result<Stmt, String> {
        let kind = node.get_str("kind").unwrap_or("");
        match kind {
            "NullStmt" => Ok(Stmt::Skip),
            "GCCAsmStmt" => {
                // Zero-operand asm hints such as `__asm__("nop")`, `__asm__(".p2align 6")`,
                // or compiler barriers `__asm__("")` have no data operands and act as no-ops.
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
                let cond_ty = type_from_node(&children[0], self.typedefs)?;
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
                Ok(Stmt::seq_all(self.lower_discarded(node)?))
            }
        }
    }
}
