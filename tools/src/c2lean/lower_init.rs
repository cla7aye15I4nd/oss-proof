//! Function lowering context (`FnLowerCtx`) and local/global initializer lowering.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use super::ctype::{int_kind_of, parse_ctype_with, sizeof_ctype, type_from_node};
use super::ir::{
    is_const_ty, CTy, Expr, FnProto, GlobalDef, GlobalInit, InitSlot, LocalDecl, RecordField,
    RecordLayout, Stmt,
};
use super::json::JsonValue;
use super::lower_expr::{
    fold_null_field_offset, normalize_int_for_kind, parse_c_float_bits, parse_c_int_literal,
    unescape_c_string, unescape_wide_c_string, zero_expr_for_type,
};
use super::lower_tu::{collect_tags_in_ty, eval_const_expr, init_list_elems};

pub(super) struct FnLowerCtx<'a> {
    pub(super) tu_id: &'a str,
    pub(super) cur_fn_name: &'a str,
    pub(super) static_fns: &'a HashSet<String>,
    pub(super) static_globals: &'a HashSet<String>,
    pub(super) enum_consts: &'a HashMap<String, i128>,
    pub(super) typedefs: &'a HashMap<String, CTy>,
    pub(super) fn_sigs: &'a HashMap<String, (CTy, Vec<CTy>, bool)>,
    pub(super) layouts: &'a HashMap<String, RecordLayout>,
    pub(super) bitfield_ids: &'a HashSet<String>,
    pub(super) offsetofs: &'a HashMap<String, (String, String)>,
    pub(super) used_tags: &'a mut BTreeSet<String>,
    pub(super) const_asserts: &'a mut BTreeMap<String, i128>,
    pub(super) ext_protos: &'a mut BTreeMap<String, FnProto>,
    pub(super) hoisted_globals: &'a mut Vec<GlobalDef>,
    pub(super) local_static_map: HashMap<String, String>,
    pub(super) label_names: HashMap<String, String>,
    pub(super) local_set: HashSet<String>,
    pub(super) block_decls: HashSet<String>,
    pub(super) addr_taken: HashSet<String>,
    pub(super) locals: Vec<LocalDecl>,
    pub(super) tmp_idx: usize,
    pub(super) switch_idx: usize,
    pub(super) switch_label_maps: Vec<HashMap<String, String>>,
    pub(super) opaque_vals: Vec<Expr>,
    pub(super) temp_scopes: Vec<Vec<LocalDecl>>,
}

impl<'a> FnLowerCtx<'a> {
    pub(super) fn fresh_tmp(&mut self, ty: CTy) -> String {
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

    pub(super) fn fresh_addr_tmp(&mut self, ty: CTy) -> String {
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

    pub(super) fn fresh_addr_tmp_qual(&mut self, ty: CTy) -> String {
        let name = format!("__t{}", self.tmp_idx);
        self.tmp_idx += 1;
        self.local_set.insert(name.clone());
        self.block_decls.insert(name.clone());
        self.addr_taken.insert(name.clone());
        self.locals.push(LocalDecl {
            name: name.clone(),
            ty,
            is_address_taken: true,
        });
        name
    }

    pub(super) fn fresh_temp_obj(&mut self, ty: CTy) -> String {
        let name = format!("__t{}", self.tmp_idx);
        self.tmp_idx += 1;
        let const_ty = if is_const_ty(&ty) {
            ty
        } else {
            CTy::Const(Box::new(ty))
        };
        let decl = LocalDecl {
            name: name.clone(),
            ty: const_ty,
            is_address_taken: true,
        };
        if let Some(scope) = self.temp_scopes.last_mut() {
            scope.push(decl);
        } else {
            self.local_set.insert(name.clone());
            self.block_decls.insert(name.clone());
            self.addr_taken.insert(name.clone());
            self.locals.push(decl);
        }
        name
    }

    pub(super) fn ty_needs_seal(&self, ty: &CTy) -> bool {
        self.ty_needs_seal_depth(ty, 16)
    }

    fn ty_needs_seal_depth(&self, ty: &CTy, depth: usize) -> bool {
        if depth == 0 {
            return false;
        }
        match ty {
            CTy::Const(_) => true,
            CTy::Array(inner, _) => self.ty_needs_seal_depth(inner, depth - 1),
            CTy::Struct(tag) | CTy::Union(tag) => {
                let Some(lay) = self.layouts.get(tag) else {
                    return false;
                };
                lay.fields.iter().any(|f| {
                    f.bit_offset.is_none()
                        && parse_ctype_with(&f.raw_ty, self.typedefs)
                            .map(|fty| self.ty_needs_seal_depth(&fty, depth - 1))
                            .unwrap_or(false)
                })
            }
            _ => false,
        }
    }

    pub(super) fn unwrap_parens<'b>(&self, mut node: &'b JsonValue) -> &'b JsonValue {
        while node.get_str("kind") == Some("ParenExpr") {
            if let Some(c) = node.get_array("inner").and_then(|v| v.first()) {
                node = c;
            } else {
                break;
            }
        }
        node
    }

    pub(super) fn is_bitfield_member(&self, node: &JsonValue) -> bool {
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
            let Ok(base_ty) = type_from_node(base_n, self.typedefs) else {
                return false;
            };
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

    pub(super) fn lower_member_base(
        &mut self,
        node: &JsonValue,
    ) -> Result<(Vec<Stmt>, Expr, String, String, CTy), String> {
        let n = self.unwrap_parens(node);
        let ty = type_from_node(n, self.typedefs)?;
        let field = n.get_str("name").ok_or("MemberExpr missing name")?.to_string();
        let is_arrow = n.get_bool("isArrow").unwrap_or(false);
        let base_node = n
            .get_array("inner")
            .and_then(|v| v.first())
            .ok_or("MemberExpr missing base")?;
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
        Ok((pre, base_ptr, tag, field, ty))
    }

    pub(super) fn emit_memset_zero(&mut self, addr: Expr, sz: usize) -> Stmt {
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

    pub(super) fn is_zero_init_node(node: &JsonValue) -> bool {
        match node.get_str("kind").unwrap_or("") {
            "ImplicitValueInitExpr" => true,
            "IntegerLiteral" => parse_c_int_literal(node.get_str("value").unwrap_or("0")) == 0,
            "CharacterLiteral" => node.get_i64("value").unwrap_or(0) == 0,
            "FloatingLiteral" => node
                .get_str("value")
                .map(|s| parse_c_float_bits(s, &CTy::Flt("f64")).1 == 0)
                .unwrap_or(false),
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

    pub(super) fn lower_init_into_lvalue(
        &mut self,
        addr: Expr,
        ty: &CTy,
        init: &JsonValue,
        already_zeroed: bool,
    ) -> Result<Vec<Stmt>, String> {
        let mut stmts = Vec::new();
        let ikind = init.get_str("kind").unwrap_or("");
        if ikind == "ExprWithCleanups" {
            if let Some(inner) = init.get_array("inner").and_then(|v| v.first()) {
                self.temp_scopes.push(Vec::new());
                let res = self.lower_init_into_lvalue(addr, ty, inner, already_zeroed);
                let temps = self.temp_scopes.pop().unwrap_or_default();
                let inner_stmts = res?;
                if temps.is_empty() {
                    return Ok(inner_stmts);
                }
                return Ok(vec![Stmt::Scope(temps, Box::new(Stmt::seq_all(inner_stmts)))]);
            }
        }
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
                let raw = init.get_str("value").unwrap_or("\"\"");
                if matches!(elem.unqual(), CTy::Int("i8" | "u8")) {
                    let bytes = unescape_c_string(raw);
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
                                Expr::IntLit(ek, normalize_int_for_kind(*b as i128, ek)),
                            ));
                        }
                    }
                    return Ok(stmts);
                } else if let CTy::Int(ek) = elem.unqual() {
                    let units = unescape_wide_c_string(raw);
                    if !already_zeroed {
                        if let Some(sz) = sizeof_ctype(ty, self.layouts) {
                            stmts.push(self.emit_memset_zero(addr.clone(), sz));
                        }
                    }
                    for (idx, &u) in units.iter().take(*n).enumerate() {
                        if u != 0 {
                            let elem_addr = Expr::PtrAdd(
                                Box::new(addr.clone()),
                                (**elem).clone(),
                                Box::new(Expr::IntLit("i64", idx as i128)),
                            );
                            stmts.push(Stmt::Store(
                                elem_addr,
                                (**elem).unqual().clone(),
                                Expr::IntLit(ek, normalize_int_for_kind(u as i128, ek)),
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
                    if elems.len() == 1
                        && elems[0].get_str("kind") == Some("StringLiteral")
                        && matches!(elem_ty.unqual(), CTy::Int(_))
                    {
                        return self.lower_init_into_lvalue(addr, ty, &elems[0], already_zeroed);
                    }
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
                            let fty = match lay
                                .as_ref()
                                .and_then(|l| l.fields.iter().find(|f| f.name == fname))
                            {
                                Some(f) => parse_ctype_with(&f.raw_ty, self.typedefs)?,
                                None => type_from_node(el, self.typedefs)?,
                            };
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
        // - If `init` is an lvalue or compound literal, copy the bytes with `memmove(&dst, &src, sz)`.
        // - Any other `init` (a call, the value of an assignment or comma expression, ...) is a
        //   struct value: store it.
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
                let is_lval = match src_node.get_str("kind").unwrap_or("") {
                    "DeclRefExpr" | "MemberExpr" | "ArraySubscriptExpr" | "CompoundLiteralExpr" => true,
                    "UnaryOperator" => src_node.get_str("opcode") == Some("*"),
                    _ => false,
                };
                if !is_lval {
                    let (pre, val) = self.lower_expr(init)?;
                    stmts.extend(pre);
                    stmts.push(Stmt::Store(addr, ty.unqual().clone(), val));
                    return Ok(stmts);
                }
                let (pre, src_ptr, _) = self.lower_lvalue(src_node)?;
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
                    let fty = parse_ctype_with(&fld.raw_ty, self.typedefs)?;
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
                            let fty = parse_ctype_with(&fld.raw_ty, self.typedefs)?;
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
                    let fty = parse_ctype_with(&fields[*idx].raw_ty, self.typedefs)?;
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
                            let fty = parse_ctype_with(&fld.raw_ty, self.typedefs)?;
                            out[idx] = self.lower_global_init_node(&fty, sub_el)?;
                        }
                    }
                }
            }
        }
        Ok(())
    }

    pub(super) fn lower_global_init_node(&mut self, ty: &CTy, init: &JsonValue) -> Result<GlobalInit, String> {
        let kind = init.get_str("kind").unwrap_or("");
        match kind {
            "ConstantExpr" | "ParenExpr" | "ExprWithCleanups" => {
                if let Some(inner) = init.get_array("inner").and_then(|v| v.first()) {
                    return self.lower_global_init_node(ty, inner);
                }
                Ok(GlobalInit::Zero)
            }
            "ImplicitValueInitExpr" => Ok(GlobalInit::Zero),
            "StringLiteral" => {
                let raw = init.get_str("value").unwrap_or("\"\"");
                if let CTy::Array(elem_ty, n) = ty.unqual() {
                    if !matches!(elem_ty.unqual(), CTy::Int("i8" | "u8")) {
                        let units = unescape_wide_c_string(raw);
                        let ek = int_kind_of(elem_ty);
                        let cap = if *n > 0 { *n } else { units.len() + 1 };
                        let mut out = Vec::with_capacity(cap.min(units.len() + 1));
                        for &u in units.iter().take(cap) {
                            out.push(GlobalInit::Expr(Expr::IntLit(
                                ek,
                                normalize_int_for_kind(u as i128, ek),
                            )));
                        }
                        if out.len() < cap {
                            out.push(GlobalInit::Expr(Expr::IntLit(ek, 0)));
                        }
                        return Ok(GlobalInit::List(out));
                    }
                }
                let (pre, e) = self.lower_expr(init)?;
                if !pre.is_empty() {
                    return Err(format!(
                        "non-constant global initializer expression `{kind}` emitted statements"
                    ));
                }
                if matches!(ty.unqual(), CTy::Int(_)) {
                    if let Some(off) = fold_null_field_offset(&e, self.layouts, false) {
                        let k = int_kind_of(ty);
                        return Ok(GlobalInit::Expr(Expr::IntLit(
                            k,
                            normalize_int_for_kind(off as i128, k),
                        )));
                    }
                }
                Ok(GlobalInit::Expr(e))
            }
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
                            let fty = match lay
                                .as_ref()
                                .and_then(|l| l.fields.iter().find(|f| f.name == fname))
                            {
                                Some(f) => parse_ctype_with(&f.raw_ty, self.typedefs)?,
                                None => type_from_node(el, self.typedefs)?,
                            };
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
                                let ety = type_from_node(el, self.typedefs)?;
                                out.push(self.lower_global_init_node(&ety, el)?);
                            }
                        }
                        Ok(GlobalInit::List(out))
                    }
                    CTy::Array(elem_ty, _) => {
                        if elems.len() == 1
                            && elems[0].get_str("kind") == Some("StringLiteral")
                            && matches!(elem_ty.unqual(), CTy::Int(_))
                        {
                            return self.lower_global_init_node(ty, &elems[0]);
                        }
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
                        let cl_ty = type_from_node(sub_u, self.typedefs)?;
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
                if matches!(ty.unqual(), CTy::Int(_)) {
                    if let Some(off) = fold_null_field_offset(&e, self.layouts, false) {
                        let k = int_kind_of(ty);
                        return Ok(GlobalInit::Expr(Expr::IntLit(
                            k,
                            normalize_int_for_kind(off as i128, k),
                        )));
                    }
                }
                Ok(GlobalInit::Expr(e))
            }
            _ => {
                if matches!(ty.unqual(), CTy::Int(_) | CTy::Bool) {
                    if let Some(v) = eval_const_expr(init, self.enum_consts, self.typedefs, self.layouts, self.offsetofs) {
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
                if matches!(ty.unqual(), CTy::Int(_)) {
                    if let Some(off) = fold_null_field_offset(&e, self.layouts, false) {
                        let k = int_kind_of(ty);
                        return Ok(GlobalInit::Expr(Expr::IntLit(
                            k,
                            normalize_int_for_kind(off as i128, k),
                        )));
                    }
                }
                Ok(GlobalInit::Expr(e))
            }
        }
    }
}

