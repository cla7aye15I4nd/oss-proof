//! Function lowering context (`FnLowerCtx`) and local/global initializer lowering.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use super::ctype::{alignof_ctype, int_kind_of, parse_ctype_with, sizeof_ctype, type_from_node};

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
    /// The temporaries the lowering made. The registers among them (`fresh_tmp`) are always
    /// assigned before they are read and are kept at function level. Told apart from C locals
    /// by this set, never by the spelling of a name.
    pub(super) gen_temps: HashSet<String>,
    /// Statements run when the function is entered, before its body: the initial value of a
    /// generated loop flag that a `goto` into the loop body would otherwise leave unset.
    pub(super) prologue: Vec<Stmt>,
}

/// A C identifier must not have the shape of a name the translator generates: `__t<N>`
/// (temporaries), `__param_*` / `__knr_*` (incoming parameters), `__static_*` / `__wstr_*` /
/// `__glit_*` (hoisted objects), `__sw<N>_*` (switch labels). Such an identifier is rejected;
/// renaming it silently would make two objects one.
pub(super) fn check_user_ident(name: &str, what: &str) -> Result<(), String> {
    let digits_then = |rest: &str, tail: &str| {
        let n = rest.bytes().take_while(|b| b.is_ascii_digit()).count();
        n > 0 && rest[n..].starts_with(tail) && (!tail.is_empty() || n == rest.len())
    };
    let generated = name.strip_prefix("__t").map(|r| digits_then(r, "")).unwrap_or(false)
        || name.strip_prefix("__sw").map(|r| digits_then(r, "_")).unwrap_or(false)
        || ["__param_", "__knr_", "__static_", "__wstr_", "__glit_"].iter().any(|p| name.starts_with(p));
    if generated {
        Err(format!("{what} `{name}` has the form of a name the translator generates"))
    } else {
        Ok(())
    }
}

/// The member of a union that an initialiser list initialises.
enum UnionTarget<'s> {
    /// A named member, by index into the record's flattened field list.
    Field(usize),
    /// An anonymous struct or union member.
    Anon(&'s InitSlot),
}

/// Which member the `InitListExpr` `list` of a union initialises (C17 6.7.9p17: the first named
/// member, or the designated one). Clang records it as `field`; an anonymous member has no name
/// there, so it can be told only when the union has exactly one anonymous member. `slots` are
/// the union's members, `fields` the flattened fields of the enclosing named record.
fn union_init_target<'s>(
    list: &JsonValue,
    fields: &[RecordField],
    slots: &'s [InitSlot],
) -> Result<UnionTarget<'s>, String> {
    let first = || match slots.first() {
        Some(InitSlot::Field(idx)) => Ok(UnionTarget::Field(*idx)),
        Some(anon) => Ok(UnionTarget::Anon(anon)),
        None => Err("initialiser for a union without members".to_string()),
    };
    let Some(field) = list.get("field") else {
        return first();
    };
    match field.get_str("name").filter(|n| !n.is_empty()) {
        Some(name) => slots
            .iter()
            .find_map(|s| match s {
                InitSlot::Field(idx) if fields[*idx].name == name => Some(UnionTarget::Field(*idx)),
                _ => None,
            })
            .ok_or_else(|| format!("union initialiser names `{name}`, which is not a member of the union")),
        None => {
            let mut anon = slots.iter().filter(|s| matches!(s, InitSlot::AnonRecord { .. }));
            match (anon.next(), anon.next()) {
                (Some(one), None) => Ok(UnionTarget::Anon(one)),
                _ => Err("initialiser for an anonymous member of a union with several anonymous \
                          members: the AST does not say which one"
                    .to_string()),
            }
        }
    }
}

/// Check the attributes of a declaration the translator emits (`what` names it in the error):
/// a function definition, a file-scope object, a local or a parameter.
///
/// Accepted are attributes without effect on the execution the model defines: diagnostics
/// (`nonstring`, `format`, `deprecated`), inlining and optimisation hints, visibility, section
/// placement, `weak` and function `alias` (resolved by the lowering and the linker), and the
/// attributes that only add undefined
/// behaviour the model does not check (`nonnull`, `returns_nonnull`, `noreturn`, `malloc`,
/// `alloc_size`, `alloc_align`, `assume_aligned`, `const`, `pure`): for those the model is the
/// more permissive side, recorded in docs/PLAN.md row E3.
///
/// Rejected are attributes that run code the lowering would not run (`constructor`,
/// `destructor`, `cleanup`), that change which object or function a name denotes (`ifunc`,
/// `weakref`, `overloadable`, an `alias` on an object), that change the calling convention
/// (`naked`, `interrupt`, `pass_object_size`), an alignment above that of the object's type
/// (`over_aligned`, computed by `check_object_attrs`), and every attribute not listed: an
/// attribute is never dropped unseen.
pub(super) fn check_decl_attrs(decl: &JsonValue, what: &str, over_aligned: bool) -> Result<(), String> {
    let name = decl.get_str("name").unwrap_or("?");
    for c in decl.get_array("inner").unwrap_or(&[]) {
        let kind = c.get_str("kind").unwrap_or("");
        if !kind.ends_with("Attr") {
            continue;
        }
        let ok = match kind {
            "AlwaysInlineAttr" | "NoInlineAttr" | "ColdAttr" | "HotAttr" | "FlattenAttr"
            | "MinSizeAttr" | "OptimizeNoneAttr" | "ArtificialAttr" | "LeafAttr" | "TargetAttr"
            | "UnusedAttr" | "UsedAttr" | "RetainAttr" | "DeprecatedAttr" | "UnavailableAttr"
            | "AvailabilityAttr" | "WarnUnusedResultAttr" | "FormatAttr" | "FormatArgAttr"
            | "SentinelAttr" | "AnnotateAttr" | "DiagnoseIfAttr" | "NoEscapeAttr"
            | "VisibilityAttr" | "SectionAttr" | "WeakAttr" | "CommonAttr" | "NoCommonAttr"
            | "BuiltinAttr" | "NoBuiltinAttr" | "AsmLabelAttr" | "ModeAttr" | "TLSModelAttr"
            | "NoSanitizeAttr" | "NoInstrumentFunctionAttr" | "DisableSanitizerInstrumentationAttr"
            | "NoDebugAttr" | "NoStackProtectorAttr" | "NoSplitStackAttr" | "NoProfileFunctionAttr"
            | "NoThrowAttr" | "ConstAttr" | "PureAttr" | "NonNullAttr" | "ReturnsNonNullAttr"
            | "RestrictAttr" | "AllocSizeAttr" | "AllocAlignAttr" | "AssumeAlignedAttr"
            | "NoReturnAttr" | "C11NoReturnAttr" | "ReturnsTwiceAttr" | "MayAliasAttr"
            | "UninitializedAttr" | "CountedByAttr" | "NonStringAttr" => true,
            "AliasAttr" => what == "function",
            "AlignedAttr" => !over_aligned,
            _ => false,
        };
        if !ok {
            let attr = kind.trim_end_matches("Attr");
            return Err(if kind == "AlignedAttr" {
                format!("{what} `{name}` is aligned above the alignment of its type, which the model does not provide")
            } else {
                format!("attribute `{attr}` on {what} `{name}` is not supported")
            });
        }
    }
    Ok(())
}

/// The alignment an `AlignedAttr` child of `decl` asks for (`_Alignas (N)`, `aligned (N)`); a
/// bare `aligned` is the largest alignment of the target, 16. `None` without the attribute.
pub(super) fn requested_alignment(decl: &JsonValue) -> Option<Result<usize, String>> {
    decl.get_array("inner")?.iter().filter(|c| c.get_str("kind") == Some("AlignedAttr")).map(|a| {
        match a.get_array("inner").and_then(|v| v.first()) {
            None => Ok(16),
            Some(e) if e.get_str("kind").is_none() => Ok(16),
            Some(e) => e
                .get_str("value")
                .and_then(|v| v.parse::<usize>().ok())
                .ok_or_else(|| "alignment attribute whose value the AST does not carry".to_string()),
        }
    }).reduce(|a, b| Ok(a?.max(b?)))
}

/// The key under which the typedef table records that typedef `name` asks for an alignment
/// above that of the type it names (`typedef int T __attribute__((aligned(64)))`).
pub(super) fn over_aligned_typedef_key(name: &str) -> String {
    format!("__overaligned_typedef:{name}")
}

/// The typedef name a declared type is spelled with, if it is one: `const T`, `T[4]` give `T`;
/// a pointer or function type gives none (the pointer itself has its own alignment).
pub(super) fn spelled_typedef_name(qual_type: &str) -> Option<&str> {
    let base = qual_type.split('[').next().unwrap_or("").trim();
    if base.contains(['*', '(']) {
        return None;
    }
    base.split_whitespace()
        .rfind(|t| !matches!(*t, "const" | "volatile" | "restrict" | "_Atomic" | "__restrict"))
}

/// `check_decl_attrs` for an object of type `ty` declared by `decl`.
pub(super) fn check_object_attrs(
    decl: &JsonValue,
    ty: &CTy,
    layouts: &HashMap<String, RecordLayout>,
    typedefs: &HashMap<String, CTy>,
    what: &str,
) -> Result<(), String> {
    let spelled = decl.get("type").and_then(|t| t.get_str("qualType")).and_then(spelled_typedef_name);
    if spelled.is_some_and(|n| typedefs.contains_key(&over_aligned_typedef_key(n))) {
        let name = decl.get_str("name").unwrap_or("?");
        return Err(format!(
            "{what} `{name}` is aligned above the alignment of its type, which the model does not provide"
        ));
    }
    let over = match requested_alignment(decl) {
        None => false,
        Some(req) => {
            let natural = alignof_ctype(ty, layouts)
                .ok_or_else(|| format!("cannot determine alignment of type {ty:?}"))?;
            req? > natural
        }
    };
    check_decl_attrs(decl, what, over)
}

impl<'a> FnLowerCtx<'a> {
    pub(super) fn fresh_tmp(&mut self, ty: CTy) -> String {
        let name = format!("__t{}", self.tmp_idx);
        self.tmp_idx += 1;
        self.gen_temps.insert(name.clone());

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
        self.gen_temps.insert(name.clone());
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
        self.gen_temps.insert(name.clone());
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
        self.gen_temps.insert(name.clone());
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
            "IntegerLiteral" => node.get_str("value").map(parse_c_int_literal) == Some(Ok(0)),
            "CharacterLiteral" => node.get_i64("value") == Some(0),
            "FloatingLiteral" => node
                .get_str("value")
                .and_then(|s| parse_c_float_bits(s, &CTy::Flt("f64")).ok())
                .map(|(_, bits)| bits == 0)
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
            // The elements of a list with an array filler are under `array_filler`, not `inner`
            // (`init_list_elems`): `{1, 2}` for an `int[4]` member is not a zero initialiser.
            "InitListExpr" => init_list_elems(node).iter().all(Self::is_zero_init_node),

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
                    let (Some(l), Some(el)) = (lay, elems.first()) else {
                        return Ok(stmts);
                    };
                    if Self::is_zero_init_node(el) {
                        return Ok(stmts);
                    }
                    match union_init_target(init, &l.fields, &l.init_tree)? {
                        UnionTarget::Field(idx) => {
                            let fld = &l.fields[idx];
                            let fty = parse_ctype_with(&fld.raw_ty, self.typedefs)?;
                            let faddr = Expr::FieldAddr(Box::new(addr), tag.clone(), fld.name.clone());
                            stmts.extend(self.lower_init_into_lvalue(faddr, &fty, el, true)?);
                        }
                        UnionTarget::Anon(slot) => {
                            stmts.extend(self.lower_init_slots(
                                &addr,
                                tag,
                                &l.fields,
                                std::slice::from_ref(slot),
                                std::slice::from_ref(el),
                            )?);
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
                    let Some(sub_el) = sub_elems.first() else {
                        continue;
                    };
                    match union_init_target(el, fields, sub_slots)? {
                        UnionTarget::Field(idx) => {
                            stmts.extend(self.lower_init_slots(
                                addr,
                                tag,
                                fields,
                                &[InitSlot::Field(idx)],
                                std::slice::from_ref(sub_el),
                            )?);
                        }
                        UnionTarget::Anon(slot) => {
                            stmts.extend(self.lower_init_slots(
                                addr,
                                tag,
                                fields,
                                std::slice::from_ref(slot),
                                std::slice::from_ref(sub_el),
                            )?);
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
            // GNU C lets a static object initialise its flexible array member; the object is
            // then larger than its type. A `GlobalDef` has the size of its type, so the
            // elements would lie outside the object: reject, also when they are all zero.
            if let InitSlot::Field(idx) = slot {
                let flexible = matches!(
                    parse_ctype_with(&fields[*idx].raw_ty, self.typedefs)?.unqual(),
                    CTy::Array(_, 0)
                );
                let empty = el.get_str("kind") == Some("ImplicitValueInitExpr")
                    || (el.get_str("kind") == Some("InitListExpr") && init_list_elems(el).is_empty());
                if flexible && !empty {
                    return Err(format!(
                        "static initialiser for the flexible array member `{}` is not supported: \
                         the object would be larger than its type",
                        fields[*idx].name
                    ));
                }
            }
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
                    let Some(sub_el) = sub_elems.first() else {
                        continue;
                    };
                    match union_init_target(el, fields, sub_slots)? {
                        UnionTarget::Field(idx) => {
                            let fty = parse_ctype_with(&fields[idx].raw_ty, self.typedefs)?;
                            out[idx] = self.lower_global_init_node(&fty, sub_el)?;
                        }
                        UnionTarget::Anon(slot) => {
                            self.lower_global_init_slots(
                                fields,
                                std::slice::from_ref(slot),
                                std::slice::from_ref(sub_el),
                                out,
                            )?;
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
                        let (Some(l), Some(el)) = (lay, elems.first()) else {
                            return Ok(GlobalInit::Zero);
                        };
                        match union_init_target(init, &l.fields, &l.init_tree)? {
                            UnionTarget::Field(idx) => {
                                let fld = &l.fields[idx];
                                let fty = parse_ctype_with(&fld.raw_ty, self.typedefs)?;
                                let gi = self.lower_global_init_node(&fty, el)?;
                                Ok(GlobalInit::UnionField(fld.name.clone(), Box::new(gi)))
                            }
                            // `GlobalInit` names one member of a union; an anonymous struct member
                            // is several members of the union at once.
                            UnionTarget::Anon(_) => Err(format!(
                                "static initialiser for an anonymous member of union `{tag}` is not supported"
                            )),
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

