//! Translation-unit lowering, typedef registration, and compile-time constant folding.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use super::clang_ast::{declarations_with_sources, realpath_string};
use super::ctype::{
    alignof_ctype, compute_offsetof, fn_sig_from_type, parse_ctype_with, sizeof_ctype,
    type_from_node,
};
use super::emit_json::emit_core_json_tu;
use super::emit_lean::emit_core_lean_tu;
use super::ir::{
    collect_decl_refs, is_const_ty, is_system_header, CTy, Expr, FnDef, FnProto, GlobalDef,
    LocalDecl, RecordLayout, Stmt,
};
use super::json::JsonValue;
use super::layout::sanitize_record_tag;
use super::lower_expr::{normalize_int_for_kind, parse_c_int_literal};
use super::lower_init::FnLowerCtx;
use super::lower_stmt::collect_bitfield_and_enum_ids;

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
            match type_from_node(decl, typedefs) {
                Ok(t) => t,
                Err(_) => return,
            }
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

fn is_tu_source_file(orig_real: Option<&str>, source_real: &str) -> bool {
    match orig_real {
        Some(p) => {
            p == source_real
                || (!is_system_header(p)
                    && (p.ends_with(".c") || p.ends_with(".inc") || p.ends_with(".inl")))
        }
        None => false,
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
                                if let Some(v) = eval_const_expr(init, &enum_consts, &typedefs, &cfg.layouts, &cfg.offsetofs) {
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
                    if let Ok(sig) = fn_sig_from_type(decl, &typedefs) {
                        fn_sigs.insert(name.to_string(), sig);
                    }
                    let orig_real = origin.as_deref().map(realpath_string);
                    if is_tu_source_file(orig_real.as_deref(), source_real.as_str()) {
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
                if is_tu_source_file(orig_real.as_deref(), source_real.as_str()) {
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
    struct FnAlias {
        name: String,
        is_static: bool,
        aliasee: String,
        ret_ty: CTy,
        params: Vec<CTy>,
        variadic: bool,
    }
    let mut globals: Vec<GlobalDef> = Vec::new();
    let mut fns: Vec<FnDef> = Vec::new();
    let mut fn_aliases: Vec<FnAlias> = Vec::new();
    let mut used_tags: BTreeSet<String> = BTreeSet::new();
    let mut const_asserts: BTreeMap<String, i128> = BTreeMap::new();
    let mut ext_protos: BTreeMap<String, FnProto> = BTreeMap::new();
    let mut emitted_header_fns: HashSet<String> = HashSet::new();
    let mut emitted_header_vars: HashSet<String> = HashSet::new();

    for (decl, origin) in declarations_with_sources(ast) {
        let orig_real = origin.as_deref().map(realpath_string);
        let in_source = is_tu_source_file(orig_real.as_deref(), source_real.as_str());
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
                let ty = type_from_node(decl, &typedefs)?;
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
                            switch_idx: 0,
                            switch_label_maps: Vec::new(),
                            opaque_vals: Vec::new(),
                            temp_scopes: Vec::new(),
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
                    if let Some(aliasee) = children
                        .iter()
                        .find(|c| c.get_str("kind") == Some("AliasAttr"))
                        .and_then(|a| a.get_str("aliasee"))
                    {
                        let name = decl.get_str("name").ok_or("FunctionDecl missing name")?.to_string();
                        let is_static = decl.get_str("storageClass") == Some("static")
                            || static_fns.contains(&name);
                        let (ret_ty, sig_params, variadic) = fn_sig_from_type(decl, &typedefs)?;
                        fn_aliases.push(FnAlias {
                            name,
                            is_static,
                            aliasee: aliasee.to_string(),
                            ret_ty,
                            params: sig_params,
                            variadic,
                        });
                    }
                    continue;
                };
                let name = decl.get_str("name").ok_or("FunctionDecl missing name")?.to_string();
                let is_static = decl.get_str("storageClass") == Some("static")
                    || static_fns.contains(&name);
                let (ret_ty, sig_params, variadic) = fn_sig_from_type(decl, &typedefs)?;
                let mut params = Vec::new();
                let mut local_set = HashSet::new();
                let mut block_decls = HashSet::new();
                for c in children {
                    if c.get_str("kind") == Some("ParmVarDecl") {
                        let pname = c.get_str("name").unwrap_or("_arg").to_string();
                        let pty = type_from_node(c, &typedefs)?;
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
                    switch_idx: 0,
                    switch_label_maps: Vec::new(),
                    opaque_vals: Vec::new(),
                    temp_scopes: Vec::new(),
                };
                // A struct or union parameter is an object like every other aggregate local:
                // it lives in a stack block and each use goes through its address.
                for (pname, pty) in &params {
                    if matches!(pty.unqual(), CTy::Struct(_) | CTy::Union(_)) {
                        ctx.addr_taken.insert(pname.clone());
                    }
                }
                ctx.collect_addr_taken(body_node);
                let mut body = ctx.lower_compound(body_node, true)?;
                // Update is_address_taken flags on locals discovered during lowering
                for loc in &mut ctx.locals {
                    if ctx.addr_taken.contains(&loc.name) {
                        loc.is_address_taken = true;
                    }
                }
                // Handle K&R promoted parameters (where ABI signature type differs from declared
                // ParmVarDecl type, e.g. `f(c) unsigned char c;`) and spill address-taken
                // parameters to stack locals (`__param_x` / `__knr_x` -> `x`).
                let mut spill_stmts = Vec::new();
                let mut extra_locals = Vec::new();
                for (idx, (pname, pty)) in params.iter_mut().enumerate() {
                    let is_at = ctx.addr_taken.contains(pname.as_str());
                    // The `const` of `f(const size_t n)` belongs to the object `n`, not to the
                    // type `f` is called through (C17 6.7.6.3p15): the parameter is passed
                    // unqualified, and an address-taken `n` is spilled to a `const` local.
                    let decl_ty = pty.clone();
                    *pty = decl_ty.unqual().clone();
                    let sig_ty_opt = sig_params.get(idx).filter(|st| *st != pty).cloned();
                    if let Some(sig_ty) = sig_ty_opt {
                        collect_tags_in_ty(&sig_ty, ctx.used_tags);
                        let orig_name = pname.clone();
                        let reg_name = format!("__knr_{orig_name}");
                        *pname = reg_name.clone();
                        *pty = sig_ty.clone();
                        extra_locals.push(LocalDecl {
                            name: orig_name.clone(),
                            ty: decl_ty.clone(),
                            is_address_taken: is_at,
                        });
                        let init_val = if sig_ty.unqual() == decl_ty.unqual() {
                            Expr::Var(reg_name, sig_ty)
                        } else {
                            Expr::Cast(
                                decl_ty.unqual().clone(),
                                Box::new(Expr::Var(reg_name, sig_ty)),
                            )
                        };
                        if is_at {
                            spill_stmts.push(Stmt::Store(
                                Expr::AddrOfLocal(orig_name.clone(), decl_ty.clone()),
                                decl_ty.unqual().clone(),
                                init_val,
                            ));
                            if ctx.ty_needs_seal(&decl_ty) {
                                spill_stmts.push(Stmt::SealLocal(orig_name));
                            }
                        } else {
                            spill_stmts.push(Stmt::SetLocal(orig_name, init_val));
                        }
                    } else if is_at {
                        let orig_name = pname.clone();
                        let reg_name = format!("__param_{orig_name}");
                        *pname = reg_name.clone();
                        extra_locals.push(LocalDecl {
                            name: orig_name.clone(),
                            ty: decl_ty.clone(),
                            is_address_taken: true,
                        });
                        spill_stmts.push(Stmt::Store(
                            Expr::AddrOfLocal(orig_name.clone(), decl_ty.clone()),
                            pty.clone(),
                            Expr::Var(reg_name, pty.clone()),
                        ));
                        if ctx.ty_needs_seal(&decl_ty) {
                            spill_stmts.push(Stmt::SealLocal(orig_name));
                        }
                    }
                }
                if !extra_locals.is_empty() {
                    extra_locals.append(&mut ctx.locals);
                    ctx.locals = extra_locals;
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

    // Resolve `__attribute__((alias(...)))` / `weak_alias(...)` declarations.
    if !fn_aliases.is_empty() {
        let alias_targets: HashMap<String, String> = fn_aliases
            .iter()
            .map(|a| (a.name.clone(), a.aliasee.clone()))
            .collect();
        for alias in fn_aliases {
            if fns.iter().any(|f| f.name == alias.name) {
                continue;
            }
            let mut target = alias.aliasee.as_str();
            let mut seen: HashSet<&str> = HashSet::new();
            seen.insert(alias.name.as_str());
            while seen.insert(target) {
                if fns.iter().any(|f| f.name == target) {
                    break;
                }
                if let Some(next) = alias_targets.get(target) {
                    target = next.as_str();
                } else {
                    break;
                }
            }
            if let Some(base) = fns.iter().find(|f| f.name == target).cloned() {
                ext_protos.remove(&alias.name);
                fns.push(FnDef {
                    is_static: alias.is_static,
                    name: alias.name,
                    ..base
                });
            } else if !alias.variadic {
                collect_tags_in_ty(&alias.ret_ty, &mut used_tags);
                let mut params = Vec::with_capacity(alias.params.len());
                let mut args = Vec::with_capacity(alias.params.len());
                for (i, pty) in alias.params.iter().enumerate() {
                    collect_tags_in_ty(pty, &mut used_tags);
                    let pname = format!("__a{i}");
                    params.push((pname.clone(), pty.clone()));
                    args.push(Expr::Var(pname, pty.clone()));
                }
                let callee = Expr::AddrOfFn {
                    tu: None,
                    name: target.to_string(),
                    ret: alias.ret_ty.clone(),
                    params: alias.params.clone(),
                    variadic: false,
                };
                ext_protos.entry(target.to_string()).or_insert_with(|| FnProto {
                    name: target.to_string(),
                    ret_ty: alias.ret_ty.clone(),
                    params: alias.params.clone(),
                    variadic: false,
                });
                let (locals, body) = if alias.ret_ty.is_void() {
                    (Vec::new(), Stmt::Call(None, callee, args))
                } else {
                    let ret_name = "__ret".to_string();
                    let locals = vec![LocalDecl {
                        name: ret_name.clone(),
                        ty: alias.ret_ty.clone(),
                        is_address_taken: false,
                    }];
                    let body = Stmt::Seq(
                        Box::new(Stmt::Call(Some(ret_name.clone()), callee, args)),
                        Box::new(Stmt::Return(Some(Expr::Var(ret_name, alias.ret_ty.clone())))),
                    );
                    (locals, body)
                };
                ext_protos.remove(&alias.name);
                fns.push(FnDef {
                    is_static: alias.is_static,
                    name: alias.name,
                    ret_ty: alias.ret_ty,
                    params,
                    variadic: false,
                    locals,
                    body,
                });
            }
        }
    }

    // Transitively include any nested record tags referenced by fields of `used_tags`
    let mut tag_worklist: Vec<String> = used_tags.iter().cloned().collect();
    while let Some(t) = tag_worklist.pop() {
        if let Some(lay) = cfg.layouts.get(&t) {
            for f in &lay.fields {
                let fty = parse_ctype_with(&f.raw_ty, &typedefs)?;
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
        return emit_core_json_tu(
            cfg,
            &used_tags,
            &typedefs,
            &globals,
            &ext_protos,
            &const_asserts,
            &fns,
        );
    }

    emit_core_lean_tu(
        cfg,
        &used_tags,
        &typedefs,
        &globals,
        &ext_protos,
        &const_asserts,
        &fns,
    )
}

pub(super) fn init_list_elems(init: &JsonValue) -> &[JsonValue] {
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

pub(super) fn find_var_init(decl: &JsonValue) -> Option<&JsonValue> {
    decl.get_array("inner")?.iter().find(|c| {
        let k = c.get_str("kind").unwrap_or("");
        !k.ends_with("Attr") && !k.ends_with("Comment")
    })
}

pub(super) fn expr_can_trap(e: &Expr) -> bool {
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

pub(super) fn collect_tags_in_ty(ty: &CTy, out: &mut BTreeSet<String>) {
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


pub(super) fn eval_const_expr(
    node: &JsonValue,
    enums: &HashMap<String, i128>,
    typedefs: &HashMap<String, CTy>,
    layouts: &HashMap<String, RecordLayout>,
    offsetofs: &HashMap<String, (String, String)>,
) -> Option<i128> {
    let kind = node.get_str("kind")?;
    match kind {
        "ConstantExpr" | "ParenExpr" | "ExprWithCleanups" => {
            if let Some(val) = node.get_str("value") {
                return Some(parse_c_int_literal(val));
            }
            eval_const_expr(node.get_array("inner")?.first()?, enums, typedefs, layouts, offsetofs)
        }
        "ImplicitCastExpr" | "CStyleCastExpr" => {
            let v = eval_const_expr(node.get_array("inner")?.first()?, enums, typedefs, layouts, offsetofs)?;
            let ty = type_from_node(node, typedefs).ok()?;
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
            eval_const_expr(expr, enums, typedefs, layouts, offsetofs)
        }
        "OffsetOfExpr" => {
            let id = node.get_str("id")?;
            let (type_text, member_path) = offsetofs.get(id)?;
            let root_ty = parse_ctype_with(type_text, typedefs).ok()?;
            compute_offsetof(&root_ty, member_path, layouts, typedefs).map(|n| n as i128)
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
                parse_ctype_with(raw, typedefs).ok()?
            } else if let Some(child) = node.get_array("inner").and_then(|v| v.first()) {
                type_from_node(child, typedefs).ok()?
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
            let v = eval_const_expr(node.get_array("inner")?.first()?, enums, typedefs, layouts, offsetofs)?;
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
            let c = eval_const_expr(cs.first()?, enums, typedefs, layouts, offsetofs)?;
            if c != 0 {
                eval_const_expr(cs.get(1)?, enums, typedefs, layouts, offsetofs)
            } else {
                eval_const_expr(cs.get(2)?, enums, typedefs, layouts, offsetofs)
            }
        }
        "BinaryOperator" => {
            let cs = node.get_array("inner")?;
            let l = eval_const_expr(cs.first()?, enums, typedefs, layouts, offsetofs)?;
            let op = node.get_str("opcode")?;
            if op == "&&" {
                return if l == 0 {
                    Some(0)
                } else {
                    Some(if eval_const_expr(cs.get(1)?, enums, typedefs, layouts, offsetofs)? != 0 { 1 } else { 0 })
                };
            }
            if op == "||" {
                return if l != 0 {
                    Some(1)
                } else {
                    Some(if eval_const_expr(cs.get(1)?, enums, typedefs, layouts, offsetofs)? != 0 { 1 } else { 0 })
                };
            }
            let r = eval_const_expr(cs.get(1)?, enums, typedefs, layouts, offsetofs)?;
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

