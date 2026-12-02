//! Core AST-to-Lean `C99.DSL` translator (targeting unified `C99.DSL` directly).

use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

use super::clang_ast::{declarations_with_sources, split_top};
use super::headers::{realpath_string, HeaderContext};
use super::json::JsonValue;
use super::types::{
    collapse_ws, find_anon_record_types, fn_type_parts, has_word, is_ident_start, is_word_byte,
    match_ptr_to_array, replace_anon_enum_types, replace_anon_typedef_tags, replace_ident_star,
    replace_unnamed_record_in_cast, replace_va_list_tag_ptr, replace_words,
    split_fn_ptr_from_clean, split_ptr_type, split_top_commas, strip_attribute_parens,
    strip_outer_restrict, strip_trailing_paren_stars, TypeState,
};

pub struct Config {
    pub source_name: String,
    pub namespace: String,
    pub tu_name: String,
    pub c_name: String,
    pub extra_imports: Vec<String>,
    pub extra_includes: Vec<String>,
    pub local_includes: Vec<String>,
    pub emit_decls: bool,
    pub self_contained: bool,
    pub compiler_headers: HashSet<PathBuf>,
    pub project_headers: Option<PathBuf>,
    pub generated_headers: Option<PathBuf>,
}

const LAYOUT_ATTRS: &[&str] = &[
    "AlignedAttr",
    "PackedAttr",
    "TransparentUnionAttr",
    "MSStructAttr",
    "ModeAttr",
    "VecTypeHintAttr",
];

const BUILTIN_TYPEDEFS: &[&str] = &[
    "__builtin_va_list",
    "__NSConstantString",
    "__va_list_tag",
    "__int128_t",
    "__uint128_t",
    "__builtin_ms_va_list",
];

const SILENT_ATTRS: &[&str] = &[
    "FormatAttr",
    "WarnUnusedResultAttr",
    "DeprecatedAttr",
    "UnusedAttr",
    "BuiltinAttr",
    "ModeAttr",
    "VisibilityAttr",
    "NoSanitizeAttr",
    "FormatArgAttr",
    "SentinelAttr",
    "NoDebugAttr",
    "AvailabilityAttr",
    "NoInstrumentFunctionAttr",
    "FullComment",
    "AccessAttr",
    "DLLImportAttr",
];

const TY_KEYWORDS: &[&str] = &[
    "const",
    "volatile",
    "restrict",
    "unsigned",
    "signed",
    "char",
    "short",
    "int",
    "long",
    "float",
    "double",
    "void",
    "_Bool",
    "static",
    "inline",
    "extern",
    "struct",
    "union",
    "enum",
    "__restrict",
    "__int128",
    "_Complex",
    "register",
    "auto",
];

fn simple_attr_name(kind: &str) -> Option<&'static str> {
    match kind {
        "ConstAttr" => Some("const"),
        "PureAttr" => Some("pure"),
        "NoThrowAttr" => Some("nothrow"),
        "ColdAttr" => Some("cold"),
        "HotAttr" => Some("hot"),
        "ReturnsTwiceAttr" => Some("returns_twice"),
        "ReturnsNonNullAttr" => Some("returns_nonnull"),
        "NoReturnAttr" | "C11NoReturnAttr" => Some("noreturn"),
        "AlwaysInlineAttr" => Some("always_inline"),
        "NoInlineAttr" => Some("noinline"),
        "LeafAttr" => Some("leaf"),
        "UsedAttr" => Some("used"),
        "WeakAttr" => Some("weak"),
        "FlattenAttr" => Some("flatten"),
        "MinSizeAttr" => Some("minsize"),
        "ArtificialAttr" => Some("artificial"),
        "GNUInlineAttr" => Some("gnu_inline"),
        _ => None,
    }
}

fn elem_bytes(normalized: &str) -> Option<usize> {
    match normalized {
        "char" | "char unsigned" => Some(1),
        "short" | "short unsigned" => Some(2),
        "int" | "int unsigned" | "unsigned" | "float" => Some(4),
        "long" | "long unsigned" | "long long" | "long long unsigned" | "double" => Some(8),
        "__int128" | "__int128 unsigned" => Some(16),
        _ => None,
    }
}

fn canonical_path_buf(p: &Path) -> PathBuf {
    std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf())
}

pub struct C2Lean<'a> {
    pub project_headers: Option<PathBuf>,
    pub generated_headers: Option<PathBuf>,
    pub header_context: Option<HeaderContext>,
    pub source_path: String,
    pub namespace: String,
    pub tu_name: String,
    pub c_name: String,
    pub extra_imports: Vec<String>,
    pub extra_includes: Vec<String>,
    pub local_includes: Vec<String>,
    pub emit_decls: bool,
    pub self_contained: bool,
    pub compiler_headers: HashSet<PathBuf>,

    pub visibility: HashMap<String, String>,
    pub attr_args: HashMap<String, String>,
    pub offsetofs: HashMap<String, (String, String)>,
    pub atomic_ops: HashMap<String, String>,
    pub asm_texts: HashMap<String, String>,
    pub pre_cmd: Option<(String, Vec<String>, String)>,

    pub types: TypeState,
    pub attrs_ignored: BTreeSet<String>,

    owned_anon: HashSet<String>,
    uses_hidden: bool,
    uses_extern_hidden: bool,
    uses_dll_import: bool,
    enums_done: HashSet<String>,
    anon_record: Option<&'a JsonValue>,
    records_by_location: HashMap<(String, String), &'a JsonValue>,
    anon_names: HashMap<String, String>,
    pending_top: Vec<String>,
    may_alias: HashSet<(String, String)>,
    ret_aliases: HashMap<String, String>,
    fn_typedefs: HashMap<String, String>,
    cast_structs: HashMap<String, String>,
    cast_struct_tags: HashMap<(Vec<(String, String)>, bool), String>,
    cast_defs: Option<Vec<(Vec<(String, String)>, bool)>>,
    attrs_emitted: HashSet<(String, Vec<String>, String)>,
    by_id: HashMap<String, &'a JsonValue>,
    declared_tags: HashSet<(String, String)>,
    used_size_t: bool,
    protos_emitted: HashSet<String>,
    fns_defined: HashSet<String>,
    label_map: HashMap<String, String>,
    project_path_cache: HashMap<String, Option<String>>,
}

impl<'a> C2Lean<'a> {
    pub fn new(cfg: Config) -> Self {
        let project_headers = cfg.project_headers.map(|p| canonical_path_buf(&p));
        let generated_headers = cfg.generated_headers.map(|p| canonical_path_buf(&p));
        let source_path = realpath_string(&cfg.source_name);
        Self {
            project_headers,
            generated_headers,
            header_context: None,
            source_path,
            namespace: cfg.namespace,
            tu_name: cfg.tu_name,
            c_name: cfg.c_name,
            extra_imports: cfg.extra_imports,
            extra_includes: cfg.extra_includes,
            local_includes: cfg.local_includes,
            emit_decls: cfg.emit_decls,
            self_contained: cfg.self_contained,
            compiler_headers: cfg.compiler_headers,
            visibility: HashMap::new(),
            attr_args: HashMap::new(),
            offsetofs: HashMap::new(),
            atomic_ops: HashMap::new(),
            asm_texts: HashMap::new(),
            pre_cmd: None,
            types: TypeState::default(),
            attrs_ignored: BTreeSet::new(),
            owned_anon: HashSet::new(),
            uses_hidden: false,
            uses_extern_hidden: false,
            uses_dll_import: false,
            enums_done: HashSet::new(),
            anon_record: None,
            records_by_location: HashMap::new(),
            anon_names: HashMap::new(),
            pending_top: Vec::new(),
            may_alias: HashSet::new(),
            ret_aliases: HashMap::new(),
            fn_typedefs: HashMap::new(),
            cast_structs: HashMap::new(),
            cast_struct_tags: HashMap::new(),
            cast_defs: None,
            attrs_emitted: HashSet::new(),
            by_id: HashMap::new(),
            declared_tags: HashSet::new(),
            used_size_t: false,
            protos_emitted: HashSet::new(),
            fns_defined: HashSet::new(),
            label_map: HashMap::new(),
            project_path_cache: HashMap::new(),
        }
    }

    pub fn project_path(&mut self, filename: &str) -> Option<String> {
        if let Some(cached) = self.project_path_cache.get(filename) {
            return cached.clone();
        }
        let res = Self::compute_project_path(
            filename,
            self.project_headers.as_deref(),
            self.generated_headers.as_deref(),
        );
        self.project_path_cache
            .insert(filename.to_string(), res.clone());
        res
    }

    pub fn compute_project_path(
        filename: &str,
        project_headers: Option<&Path>,
        generated_headers: Option<&Path>,
    ) -> Option<String> {
        let resolved = PathBuf::from(realpath_string(filename));
        if let Some(ph) = project_headers {
            if let Ok(rel) = resolved.strip_prefix(ph) {
                return Some(rel.to_string_lossy().into_owned());
            }
        }
        if let Some(gh) = generated_headers {
            if let Ok(rel) = resolved.strip_prefix(gh) {
                return Some(Path::new("generated").join(rel).to_string_lossy().into_owned());
            }
        }
        None
    }

    // ---- Type formatting methods (with direct re-entrant `name_cast_structs`) ----

    fn clean_qual(&mut self, qtype: &str) -> Result<String, String> {
        let mut q = replace_words(
            qtype,
            &["__restrict", "restrict", "_Nullable", "_Nonnull"],
            " ",
        );
        q = replace_words(&q, &["bool"], "_Bool");
        q = replace_words(&q, &["__int128_t"], "__int128");
        q = replace_words(&q, &["__uint128_t"], "unsigned __int128");
        q = strip_trailing_paren_stars(&q);
        if !self.types.anon_typedef_names.is_empty() {
            q = replace_anon_typedef_tags(&q, &self.types.anon_typedef_names);
        }
        if q.contains("(unnamed struct at") || q.contains("(unnamed union at") {
            q = self.name_cast_structs(&q)?;
        }
        q = replace_va_list_tag_ptr(&q, "va_list ");
        for (name, alias) in &self.types.fn_ptr_alias {
            q = replace_ident_star(&q, name, alias);
        }
        q = replace_anon_enum_types(&q);
        Ok(collapse_ws(&q))
    }

    fn split_fn_ptr(
        &mut self,
        qtype: &str,
    ) -> Result<Option<(String, String, String, Vec<String>)>, String> {
        let cleaned = self.clean_qual(qtype)?;
        Ok(split_fn_ptr_from_clean(cleaned))
    }

    fn fp_alias(&mut self, ret: &str, params: &[String]) -> Result<String, String> {
        let mut p_rendered = Vec::with_capacity(params.len());
        for p in params {
            p_rendered.push(self.nested(p)?);
        }
        let p_str = if p_rendered.is_empty() {
            "void".to_string()
        } else {
            p_rendered.join(", ")
        };
        let ret_fmt = self.fmt_type(ret)?;
        let text = format!("{ret_fmt} (*)({p_str})");
        if let Some(existing) = self.types.fp_aliases.get(&text) {
            return Ok(existing.clone());
        }
        let name = self
            .types
            .generated_name("fp", self.types.fp_aliases.len() + 1);
        let decl = text.replacen("(*)", &format!("(*{name})"), 1);
        self.types.fp_aliases.insert(text, name.clone());
        self.types.new_typedefs.push(format!("c_typedef {decl};"));
        self.types.new_typedefs.push(String::new());
        Ok(name)
    }

    fn ptr_to_array(&mut self, q: &str) -> Result<Option<String>, String> {
        let Some((base, stars, arr)) = match_ptr_to_array(q) else {
            return Ok(None);
        };
        let base_s = base.to_string();
        let stars_s = stars.to_string();
        let arr_s = arr.to_string();
        let base_fmt = self.fmt_type(&base_s)?;
        let text = format!("{base_fmt} {arr_s}");
        let alias = if let Some(existing) = self.types.fp_aliases.get(&text) {
            existing.clone()
        } else {
            let name = self
                .types
                .generated_name("arr", self.types.fp_aliases.len() + 1);
            let base_fmt2 = self.fmt_type(&base_s)?;
            self.types.fp_aliases.insert(text, name.clone());
            self.types
                .new_typedefs
                .push(format!("c_typedef {base_fmt2} {name}{arr_s};"));
            self.types.new_typedefs.push(String::new());
            name
        };
        Ok(Some(format!("{alias} {stars_s}")))
    }

    fn nested(&mut self, qtype: &str) -> Result<String, String> {
        if let Some((ret, stars, arr, params)) = self.split_fn_ptr(qtype)? {
            let alias = self.fp_alias(&ret, &params)?;
            let extra_stars = "*".repeat(stars.len().saturating_sub(1));
            let arr_part = if arr.is_empty() {
                String::new()
            } else {
                format!(" {arr}")
            };
            return Ok(format!("{alias} {extra_stars}{arr_part}").trim().to_string());
        }
        self.fmt_type(qtype)
    }

    fn fmt_param_type(&mut self, qtype: &str) -> Result<String, String> {
        if let Some((ret, stars, arr, params)) = self.split_fn_ptr(qtype)? {
            if stars != "*" || !arr.is_empty() {
                return self.nested(qtype);
            }
            let mut p_rendered = Vec::with_capacity(params.len());
            for p in &params {
                p_rendered.push(self.nested(p)?);
            }
            let p_str = if p_rendered.is_empty() {
                "void".to_string()
            } else {
                p_rendered.join(", ")
            };
            let ret_fmt = self.fmt_type(&ret)?;
            return Ok(format!("{ret_fmt} (*)({p_str})"));
        }
        self.fmt_type(qtype)
    }

    fn fmt_type(&mut self, qtype: &str) -> Result<String, String> {
        let qtype = self.clean_qual(qtype)?;
        if let Some((_ret, stars, arr, params)) = self.split_fn_ptr(&qtype)? {
            let mut has_fn_param = false;
            for p in &params {
                if self.split_fn_ptr(p)?.is_some() {
                    has_fn_param = true;
                    break;
                }
            }
            if stars != "*" || !arr.is_empty() || has_fn_param {
                return self.nested(&qtype);
            }
        }
        if let Some(pa) = self.ptr_to_array(&qtype)? {
            return Ok(pa);
        }
        let (base, ptrs, arr) = split_ptr_type(&qtype);
        let mut out = base;
        if !ptrs.is_empty() {
            out.push(' ');
            out.push_str(&ptrs);
        }
        if !arr.is_empty() {
            out.push(' ');
            out.push_str(&arr);
        }
        Ok(out)
    }

    fn fmt_decl(&mut self, qtype: &str, name: &str) -> Result<String, String> {
        let qtype = self.clean_qual(qtype)?;
        if let Some((ret, stars, arr, params)) = self.split_fn_ptr(&qtype)? {
            if stars != "*" || !arr.is_empty() {
                let alias = self.fp_alias(&ret, &params)?;
                let extra_stars = "*".repeat(stars.len().saturating_sub(1));
                return Ok(format!("{alias} {extra_stars}{name}{arr}"));
            }
            let mut p_rendered = Vec::with_capacity(params.len());
            for p in &params {
                p_rendered.push(self.nested(p)?);
            }
            let p_str = if p_rendered.is_empty() {
                "void".to_string()
            } else {
                p_rendered.join(", ")
            };
            let ret_fmt = self.fmt_type(&ret)?;
            return Ok(format!("{ret_fmt} (*{name})({p_str})"));
        }
        if let Some(pa) = self.ptr_to_array(&qtype)? {
            return Ok(format!("{pa}{name}"));
        }
        let (base, ptrs, arr) = split_ptr_type(&qtype);
        if !ptrs.is_empty() {
            Ok(format!("{base} {ptrs} {name}{arr}"))
        } else {
            Ok(format!("{base} {name}{arr}"))
        }
    }

    fn fmt_decl_r(&mut self, qtype: &str, name: &str) -> Result<String, String> {
        if let Some(stripped) = strip_outer_restrict(qtype) {
            self.fmt_decl(&stripped, &format!("restrict {name}"))
        } else {
            self.fmt_decl(qtype, name)
        }
    }

    // ---- Scanners ----

    fn scan_labels(&mut self, node: &JsonValue) {
        match node {
            JsonValue::Object(_) => {
                if node.get_str("kind") == Some("LabelStmt") {
                    if let Some(name) = node.get_str("name") {
                        for key in ["id", "declId"] {
                            if let Some(id) = node.get_str(key) {
                                self.label_map.insert(id.to_string(), name.to_string());
                            }
                        }
                    }
                }
                if let Some(inner) = node.get_array("inner") {
                    for c in inner {
                        self.scan_labels(c);
                    }
                }
            }
            JsonValue::Array(items) => {
                for c in items {
                    self.scan_labels(c);
                }
            }
            _ => {}
        }
    }

    fn scan_size_t(&mut self, node: &JsonValue) {
        match node {
            JsonValue::Object(_) => {
                if let Some(qt) = node.get("type").and_then(|t| t.get_str("qualType")) {
                    if qt.contains("size_t") {
                        self.used_size_t = true;
                    }
                }
                for k in ["inner", "array_filler"] {
                    if let Some(items) = node.get_array(k) {
                        for c in items {
                            self.scan_size_t(c);
                        }
                    }
                }
            }
            JsonValue::Array(items) => {
                for c in items {
                    self.scan_size_t(c);
                }
            }
            _ => {}
        }
    }

    // ---- Expressions ----

    fn unwrap_expr<'b>(mut node: &'b JsonValue) -> &'b JsonValue {
        while matches!(
            node.get_str("kind"),
            Some(
                "ImplicitCastExpr"
                    | "ConstantExpr"
                    | "ExprWithCleanups"
                    | "MaterializeTemporaryExpr"
            )
        ) {
            let Some(inner) = node.get_array("inner") else {
                break;
            };
            if inner.is_empty() {
                break;
            }
            node = &inner[0];
        }
        node
    }

    fn emit_condition(&mut self, node: &'a JsonValue) -> Result<String, String> {
        let mut expr = Self::unwrap_expr(node);
        while expr.get_str("kind") == Some("ParenExpr") {
            let inner = expr.get_array("inner").unwrap_or(&[]);
            if inner.is_empty() {
                break;
            }
            expr = Self::unwrap_expr(&inner[0]);
        }
        if expr.get_str("kind") == Some("BinaryOperator") && expr.get_str("opcode") == Some("==") {
            return self.emit_expr(expr);
        }
        self.emit_expr(node)
    }

    fn emit_expr(&mut self, node: &'a JsonValue) -> Result<String, String> {
        let node = Self::unwrap_expr(node);
        let k = node.get_str("kind").unwrap_or("");
        let inner = node.get_array("inner").unwrap_or(&[]);

        if k == "IntegerLiteral" {
            let val = node.get_str("value").unwrap_or("0");
            let qt = node
                .get("type")
                .and_then(|t| t.get_str("qualType"))
                .unwrap_or("int");
            let suf = if qt.contains("unsigned long long") || qt.contains("long long") {
                if qt.contains("unsigned") {
                    "ULL"
                } else {
                    "LL"
                }
            } else if qt.contains("unsigned long") || qt.contains("size_t") {
                "UL"
            } else if qt.contains("long") {
                "L"
            } else if qt.contains("unsigned") {
                "U"
            } else {
                ""
            };
            return Ok(format!("{val}{suf}"));
        }

        if k == "CharacterLiteral" {
            let v = node.get_i64("value").unwrap_or(0);
            if (32..=126).contains(&v) {
                let ch = (v as u8) as char;
                if ch != '\'' && ch != '\\' {
                    return Ok(format!("'{ch}'"));
                }
            }
            return Ok(format!("'\\x{v:02x}'"));
        }

        if k == "StringLiteral" {
            return Ok(Self::lean_string(node.get_str("value").unwrap_or("\"\"")));
        }

        if k == "DeclRefExpr" {
            let name = node
                .get("referencedDecl")
                .and_then(|r| r.get_str("name"))
                .or_else(|| node.get_str("name"))
                .unwrap_or("");
            return Ok(name.to_string());
        }

        if k == "ParenExpr" {
            return Ok(format!("({})", self.emit_expr(&inner[0])?));
        }

        if k == "CStyleCastExpr" {
            let qt = node
                .get("type")
                .and_then(|t| t.get_str("qualType"))
                .unwrap_or("int");
            let sub = self.emit_expr(&inner[0])?;
            let ty = self.fmt_type(qt)?;
            return Ok(format!("({ty}){sub}"));
        }

        if k == "CompoundLiteralExpr" {
            let qt = node
                .get("type")
                .and_then(|t| t.get_str("qualType"))
                .unwrap_or("int");
            let mut init = self.emit_init(&inner[0], 0)?;
            if !init.trim_start().starts_with('{') {
                init = format!("{{ {init} }}");
            }
            let ty = self.fmt_type(qt)?;
            return Ok(format!("({ty}){init}"));
        }

        if k == "ArraySubscriptExpr" {
            let base = self.emit_expr(&inner[0])?;
            let idx = self.emit_expr(&inner[1])?;
            return Ok(format!("{base}[{idx}]"));
        }

        if k == "MemberExpr" {
            let mut op = if node.get_bool("isArrow").unwrap_or(false) {
                "->"
            } else {
                "."
            };
            let mut b = Self::unwrap_expr(&inner[0]);
            let bq = inner[0]
                .get("type")
                .and_then(|t| t.get_str("qualType"))
                .unwrap_or("");
            if bq.contains("(unnamed struct at") {
                let mname = node.get_str("name").unwrap_or("");
                let mqt = node
                    .get("type")
                    .and_then(|t| t.get_str("qualType"))
                    .unwrap_or("");
                self.register_cast_struct(bq, mname, mqt);
            }
            while b.get_str("kind") == Some("MemberExpr")
                && b.get_str("name").unwrap_or("").is_empty()
            {
                let b_inner = b.get_array("inner").unwrap_or(&[]);
                if b_inner.is_empty() {
                    break;
                }
                op = if b.get_bool("isArrow").unwrap_or(false) {
                    "->"
                } else {
                    "."
                };
                b = Self::unwrap_expr(&b_inner[0]);
            }
            let base_s = self.emit_expr(b)?;
            let name = node.get_str("name").unwrap_or("");
            return Ok(format!("{base_s}{op}{name}"));
        }

        if k == "TypeTraitExpr" {
            if inner.len() != 2 {
                return Err("Unsupported expr kind: TypeTraitExpr".to_string());
            }
            let mut tys = Vec::with_capacity(2);
            for t in inner {
                let raw = self.trait_type(t)?;
                let q = strip_attribute_parens(&raw);
                if let Some((ret, params)) = fn_type_parts(&q) {
                    let fptr = format!("{ret} (*)({params})");
                    let rendered = self.fmt_param_type(&fptr)?;
                    tys.push(format!("__c_fn_type({rendered})"));
                } else {
                    tys.push(self.fmt_param_type(&q)?);
                }
            }
            return Ok(format!(
                "__builtin_types_compatible_p({}, {})",
                tys[0], tys[1]
            ));
        }

        if k == "StmtExpr" {
            if inner.is_empty() || inner[0].get_str("kind") != Some("CompoundStmt") {
                return Err("Unsupported expr kind: StmtExpr without a block".to_string());
            }
            let body = self.emit_se_stmt(&inner[0])?;
            return Ok(format!("__c_stmt_expr({body})"));
        }

        if k == "AtomicExpr" {
            let op = node
                .get_str("id")
                .and_then(|id| self.atomic_ops.get(id))
                .cloned();
            let mut a = Vec::with_capacity(inner.len());
            for x in inner {
                a.push(self.emit_expr(x)?);
            }
            let idx: Option<&[usize]> = match op.as_deref() {
                Some(o)
                    if o.starts_with("__c11_atomic_fetch_")
                        || o.starts_with("__atomic_fetch_")
                        || matches!(
                            o,
                            "__atomic_add_fetch"
                                | "__atomic_sub_fetch"
                                | "__atomic_and_fetch"
                                | "__atomic_or_fetch"
                                | "__atomic_xor_fetch"
                                | "__atomic_nand_fetch"
                        ) =>
                {
                    Some(&[0, 2, 1])
                }
                Some("__c11_atomic_init" | "__c11_atomic_load" | "__atomic_load_n") => {
                    Some(&[0, 1])
                }
                Some(
                    "__c11_atomic_store"
                    | "__c11_atomic_exchange"
                    | "__atomic_load"
                    | "__atomic_store_n"
                    | "__atomic_store"
                    | "__atomic_exchange_n",
                ) => Some(&[0, 2, 1]),
                Some("__atomic_exchange") => Some(&[0, 2, 3, 1]),
                Some(
                    "__c11_atomic_compare_exchange_strong" | "__c11_atomic_compare_exchange_weak",
                ) => Some(&[0, 2, 4, 1, 3]),
                Some("__atomic_compare_exchange_n" | "__atomic_compare_exchange") => {
                    Some(&[0, 2, 4, 5, 1, 3])
                }
                _ => None,
            };
            let Some(order_idx) = idx else {
                return Err(format!(
                    "Unsupported expr kind: AtomicExpr {}",
                    op.as_deref().unwrap_or("None")
                ));
            };
            if a.len() != order_idx.len() {
                return Err(format!(
                    "Unsupported expr kind: AtomicExpr {}",
                    op.as_deref().unwrap_or("None")
                ));
            }
            let reordered: Vec<&str> = order_idx.iter().map(|&i| a[i].as_str()).collect();
            return Ok(format!("{}({})", op.unwrap(), reordered.join(", ")));
        }

        if k == "ShuffleVectorExpr" {
            let mut args = Vec::with_capacity(inner.len());
            for x in inner {
                args.push(self.emit_expr(x)?);
            }
            return Ok(format!("__builtin_shufflevector({})", args.join(", ")));
        }

        if k == "VAArgExpr" {
            let ap = Self::unwrap_expr(&inner[0]);
            if ap.get_str("kind") != Some("DeclRefExpr") {
                return Err(
                    "Unsupported expr kind: VAArgExpr on something other than a variable"
                        .to_string(),
                );
            }
            let ap_s = self.emit_expr(ap)?;
            let qt = node
                .get("type")
                .and_then(|t| t.get_str("qualType"))
                .unwrap_or("int");
            let ty = self.fmt_type(qt)?;
            return Ok(format!("va_arg({ap_s}, {ty})"));
        }

        if k == "FloatingLiteral" {
            let mut v = node.get_str("value").unwrap_or("0").to_string();
            if !v
                .bytes()
                .any(|b| matches!(b, b'.' | b'e' | b'E' | b'n' | b'N'))
            {
                v.push_str(".0");
            }
            let qt = node
                .get("type")
                .and_then(|t| t.get_str("qualType"))
                .unwrap_or("double");
            let suf = if qt == "float" {
                "f"
            } else if qt == "long double" {
                "L"
            } else {
                ""
            };
            return Ok(format!("__c_flt \"{v}{suf}\""));
        }

        if k == "GenericSelectionExpr" {
            for c in inner {
                if c.get_bool("selected").unwrap_or(false) {
                    if let Some(cinner) = c.get_array("inner") {
                        if let Some(last) = cinner.last() {
                            return self.emit_expr(last);
                        }
                    }
                }
            }
            return Err("Unsupported expr kind: GenericSelectionExpr".to_string());
        }

        if k == "PredefinedExpr" {
            if let Some(name) = node.get_str("name") {
                if matches!(name, "__func__" | "__FUNCTION__" | "__PRETTY_FUNCTION__") {
                    return Ok(name.to_string());
                }
            }
            return Err(format!(
                "Unsupported expr kind: PredefinedExpr {}",
                node.get_str("name").unwrap_or("None")
            ));
        }

        if k == "OffsetOfExpr" {
            let tm = node
                .get_str("id")
                .and_then(|id| self.offsetofs.get(id))
                .cloned();
            let Some((ty_s, member)) = tm else {
                return Err("Unsupported expr kind: OffsetOfExpr".to_string());
            };
            let ty = self.fmt_type(&ty_s)?;
            return Ok(format!("__builtin_offsetof({ty}, {member})"));
        }

        if k == "CallExpr" {
            let fn_s = self.emit_expr(&inner[0])?;
            let mut args = Vec::with_capacity(inner.len().saturating_sub(1));
            for a in &inner[1..] {
                args.push(self.emit_expr(a)?);
            }
            return Ok(format!("{fn_s}({})", args.join(", ")));
        }

        if k == "UnaryOperator" {
            let op = node.get_str("opcode").unwrap_or("");
            if op == "__extension__" {
                return self.emit_expr(&inner[0]);
            }
            let dsl_op = if op == "--" { ".-" } else { op };
            let sub = self.emit_expr(&inner[0])?;
            if node.get_bool("isPostfix").unwrap_or(false) {
                return Ok(format!("{sub}{dsl_op}"));
            }
            if dsl_op == "-" && sub.starts_with('-') {
                return Ok(format!("-({sub})"));
            }
            return Ok(format!("{dsl_op}{sub}"));
        }

        if k == "BinaryOperator" || k == "CompoundAssignOperator" {
            let op = node.get_str("opcode").unwrap_or("");
            let lhs = self.emit_expr(&inner[0])?;
            let rhs = self.emit_expr(&inner[1])?;
            if op == "," {
                return Ok(format!("{lhs}, {rhs}"));
            }
            return Ok(format!("{lhs} {op} {rhs}"));
        }

        if k == "ConditionalOperator" {
            let c = self.emit_expr(&inner[0])?;
            let t = self.emit_expr(&inner[1])?;
            let e = self.emit_expr(&inner[2])?;
            return Ok(format!("{c} ? {t} : {e}"));
        }

        if k == "UnaryExprOrTypeTraitExpr" {
            let name = node.get_str("name").unwrap_or("sizeof");
            if !inner.is_empty() {
                let sub = self.emit_expr(&inner[0])?;
                return Ok(format!("({name}({sub}))"));
            }
            let arg_qt = node
                .get("argType")
                .and_then(|t| t.get_str("qualType"))
                .unwrap_or("int");
            let ty = self.fmt_type(arg_qt)?;
            return Ok(format!("({name}({ty}))"));
        }

        let dump = node.to_compact_string();
        let snippet: String = dump.chars().take(160).collect();
        Err(format!("Unsupported expr kind: {k} ({snippet})"))
    }

    fn trait_type(&self, t: &JsonValue) -> Result<String, String> {
        let q = t
            .get("type")
            .and_then(|ty| ty.get_str("qualType"))
            .unwrap_or("int");
        let inner = t.get_array("inner").unwrap_or(&[]);
        if !q.contains("typeof") {
            return Ok(q.to_string());
        }
        let k = t.get_str("kind").unwrap_or("");
        if k == "TypeOfExprType" && !inner.is_empty() {
            return Ok(inner[0]
                .get("type")
                .and_then(|ty| ty.get_str("qualType"))
                .unwrap_or("int")
                .to_string());
        }
        if k == "PointerType" && !inner.is_empty() {
            let base = strip_attribute_parens(&self.trait_type(&inner[0])?);
            if let Some((b_head, b_arr)) = split_trailing_sized_arrays(&base) {
                return Ok(format!("{} (*){b_arr}", b_head.trim()));
            }
            if let Some((ret, params)) = fn_type_parts(&base) {
                return Ok(format!("{ret} (*)({params})"));
            }
            return Ok(format!("{base} *"));
        }
        if matches!(k, "ElaboratedType" | "ParenType" | "TypeOfType") && !inner.is_empty() {
            return self.trait_type(&inner[0]);
        }
        Err("Unsupported expr kind: TypeTraitExpr on such a typeof".to_string())
    }

    pub fn lean_string(lit: &str) -> String {
        if lit.len() < 2 || !lit.starts_with('"') || !lit.ends_with('"') {
            return lit.to_string();
        }
        let body = &lit[1..lit.len() - 1];
        let bytes = body.as_bytes();
        let mut out: Vec<u8> = Vec::with_capacity(bytes.len());
        let mut i = 0;
        while i < bytes.len() {
            if bytes[i] != b'\\' {
                out.push(bytes[i]);
                i += 1;
                continue;
            }
            if i + 1 >= bytes.len() {
                out.push(b'\\');
                break;
            }
            let nx = bytes[i + 1];
            match nx {
                b'n' => {
                    out.push(10);
                    i += 2;
                }
                b't' => {
                    out.push(9);
                    i += 2;
                }
                b'r' => {
                    out.push(13);
                    i += 2;
                }
                b'a' => {
                    out.push(7);
                    i += 2;
                }
                b'b' => {
                    out.push(8);
                    i += 2;
                }
                b'f' => {
                    out.push(12);
                    i += 2;
                }
                b'v' => {
                    out.push(11);
                    i += 2;
                }
                b'\\' => {
                    out.push(92);
                    i += 2;
                }
                b'"' => {
                    out.push(34);
                    i += 2;
                }
                b'\'' => {
                    out.push(39);
                    i += 2;
                }
                b'?' => {
                    out.push(63);
                    i += 2;
                }
                b'x' => {
                    let mut j = i + 2;
                    while j < bytes.len() && bytes[j].is_ascii_hexdigit() {
                        j += 1;
                    }
                    let hex_str = std::str::from_utf8(&bytes[i + 2..j]).unwrap_or("0");
                    let val = u32::from_str_radix(hex_str, 16).unwrap_or(0);
                    out.push((val & 0xFF) as u8);
                    i = j;
                }
                b'0'..=b'7' => {
                    let mut j = i + 1;
                    let limit = (i + 4).min(bytes.len());
                    while j < limit && (b'0'..=b'7').contains(&bytes[j]) {
                        j += 1;
                    }
                    let oct_str = std::str::from_utf8(&bytes[i + 1..j]).unwrap_or("0");
                    let val = u32::from_str_radix(oct_str, 8).unwrap_or(0);
                    out.push((val & 0xFF) as u8);
                    i = j;
                }
                _ => {
                    out.push(nx);
                    i += 2;
                }
            }
        }

        match std::str::from_utf8(&out) {
            Err(_) => {
                let mut hex = String::with_capacity(out.len() * 2 + 12);
                hex.push_str("__c_bytes \"");
                for b in &out {
                    let _ = write!(hex, "{b:02x}");
                }
                hex.push('"');
                hex
            }
            Ok(text) => {
                let mut res = String::with_capacity(text.len() + 2);
                res.push('"');
                for ch in text.chars() {
                    let b = ch as u32;
                    if b == 34 {
                        res.push_str("\\\"");
                    } else if b == 92 {
                        res.push_str("\\\\");
                    } else if (32..127).contains(&b) {
                        res.push(ch);
                    } else if b < 128 {
                        let _ = write!(res, "\\x{b:02x}");
                    } else if b < 0x10000 {
                        let _ = write!(res, "\\u{b:04x}");
                    } else {
                        res.push(ch);
                    }
                }
                res.push('"');
                res
            }
        }
    }

    fn cast_struct_defs(&mut self) -> &[(Vec<(String, String)>, bool)] {
        if self.cast_defs.is_none() {
            let pre = if let Some((ref clang, ref extra, ref c_file)) = self.pre_cmd {
                Command::new(clang)
                    .args(["-E", "-P"])
                    .args(extra)
                    .arg(c_file)
                    .output()
                    .map(|o| String::from_utf8_lossy(&o.stdout).into_owned())
                    .unwrap_or_default()
            } else {
                String::new()
            };
            self.cast_defs = Some(parse_cast_struct_defs(&pre));
        }
        self.cast_defs.as_deref().unwrap_or(&[])
    }

    fn register_cast_struct(&mut self, qt: &str, member: &str, member_qt: &str) {
        let Some(key_loc) = find_unnamed_struct_loc(qt) else {
            return;
        };
        if self.cast_structs.contains_key(key_loc) {
            return;
        }
        let defs = self.cast_struct_defs().to_vec();
        let mut cands: Vec<(Vec<(String, String)>, bool)> = defs
            .into_iter()
            .filter(|(fields, _)| fields.len() == 1 && fields[0].1 == member)
            .collect();
        if cands.len() > 1 {
            let want: Vec<String> = member_qt
                .split_whitespace()
                .filter(|&w| w != "const" && w != "volatile")
                .map(|s| s.to_string())
                .collect();
            cands.retain(|(fields, _)| {
                let fwords: Vec<&str> = fields[0].0.split_whitespace().collect();
                fwords.len() == want.len()
                    && fwords.iter().zip(want.iter()).all(|(a, b)| *a == b.as_str())
            });
        }
        let distinct_fields: HashSet<&Vec<(String, String)>> =
            cands.iter().map(|(f, _)| f).collect();
        if distinct_fields.len() != 1 || cands.len() != 1 {
            return;
        }
        let (fields, packed) = cands.into_iter().next().unwrap();
        let key = (fields.clone(), packed);
        let tag = if let Some(existing) = self.cast_struct_tags.get(&key) {
            existing.clone()
        } else {
            let t = self
                .types
                .generated_name("cast", self.cast_struct_tags.len() + 1);
            self.cast_struct_tags.insert(key, t.clone());
            self.pending_top.push(format!("c_struct {t} {{"));
            for (ft, fnm) in &fields {
                self.pending_top.push(format!("  {ft} {fnm};"));
            }
            self.pending_top.push(format!(
                "}}{};",
                if packed { " c_packed" } else { "" }
            ));
            self.pending_top.push(String::new());
            t
        };
        self.cast_structs.insert(key_loc.to_string(), tag);
    }

    fn name_cast_structs(&mut self, q: &str) -> Result<String, String> {
        // Collect matches first or replace sequentially with &mut self.
        replace_unnamed_record_in_cast(q, |tag, key| {
            if !self.cast_structs.contains_key(key) {
                let rec = self.anon_record;
                let col = rec.and_then(|r| r.get("loc")).and_then(|l| l.get_usize("col"));
                let tag_matches = rec
                    .map(|r| r.get_str("tagUsed").unwrap_or("struct") == tag)
                    .unwrap_or(false);
                let col_ok = col.map(|c| key.ends_with(&format!(":{c}"))).unwrap_or(true);
                let Some(rec) = rec else {
                    return Err("Unsupported expr kind: unnamed struct in a type name".to_string());
                };
                if !tag_matches || !col_ok {
                    return Err("Unsupported expr kind: unnamed struct in a type name".to_string());
                }
                let rec_id = rec.get_str("id").unwrap_or("").to_string();
                let gen = if let Some(existing) = self.anon_names.get(&rec_id) {
                    existing.clone()
                } else {
                    let g = self
                        .types
                        .generated_name("anon", self.anon_names.len() + 1);
                    self.anon_names.insert(rec_id, g.clone());
                    let fields = self.emit_fields(rec, 2)?;
                    self.pending_top.push(format!("c_{tag} {g} {{"));
                    self.pending_top.extend(fields);
                    self.pending_top.push("};".to_string());
                    self.pending_top.push(String::new());
                    g
                };
                self.cast_structs.insert(key.to_string(), gen);
            }
            let name = self.cast_structs.get(key).unwrap();
            Ok(format!("{tag} {name}"))
        })
    }

    fn emit_se_stmt(&mut self, node: &'a JsonValue) -> Result<String, String> {
        let k = node.get_str("kind").unwrap_or("");
        let inner = node.get_array("inner").unwrap_or(&[]);
        if k == "NullStmt" {
            return Ok("{ }".to_string());
        }
        if k == "CompoundStmt" {
            let mut decls = Vec::new();
            let mut stmts = Vec::new();
            for st in inner {
                if st.get_str("kind") == Some("DeclStmt") {
                    if !stmts.is_empty() {
                        return Err(
                            "Unsupported expr kind: StmtExpr with a declaration after a statement"
                                .to_string(),
                        );
                    }
                    for v in st.get_array("inner").unwrap_or(&[]) {
                        let q = v
                            .get("type")
                            .and_then(|t| t.get_str("qualType"))
                            .unwrap_or("");
                        let sc = v.get_str("storageClass").unwrap_or("register");
                        if v.get_str("kind") != Some("VarDecl")
                            || q.contains('[')
                            || q.contains("(*")
                            || sc != "register"
                        {
                            return Err(
                                "Unsupported expr kind: StmtExpr with such a declaration"
                                    .to_string(),
                            );
                        }
                        let init: Vec<&JsonValue> = v
                            .get_array("inner")
                            .unwrap_or(&[])
                            .iter()
                            .filter(|c| !c.get_str("kind").unwrap_or("").ends_with("Attr"))
                            .collect();
                        let ty = self.fmt_type(q)?;
                        let vname = v.get_str("name").unwrap_or("");
                        if let Some(first_init) = init.first() {
                            let iv = self.emit_expr(first_init)?;
                            decls.push(format!("{ty} {vname} = {iv}; "));
                        } else {
                            decls.push(format!("{ty} {vname}; "));
                        }
                    }
                } else {
                    stmts.push(format!("{} ", self.emit_se_stmt(st)?));
                }
            }
            return Ok(format!("{{ {}{}}}", decls.join(""), stmts.join("")));
        }
        if k == "IfStmt" {
            if node.get_bool("hasInit").unwrap_or(false) || node.get_bool("hasVar").unwrap_or(false)
            {
                return Err("Unsupported expr kind: StmtExpr with such an if".to_string());
            }
            let cond = self.emit_condition(&inner[0])?;
            let then_s = self.emit_se_stmt(&inner[1])?;
            let mut text = format!("if ({cond}) {then_s}");
            if inner.len() > 2 {
                let else_s = self.emit_se_stmt(&inner[2])?;
                text.push_str(&format!(" else {else_s}"));
            }
            return Ok(text);
        }
        if k == "GCCAsmStmt" {
            let lines = self.emit_stmt_lines(node, 0)?;
            return Ok(lines.into_iter().next().unwrap_or_default());
        }
        if k.ends_with("Stmt") && k != "StmtExpr" {
            return Err(format!("Unsupported expr kind: StmtExpr containing {k}"));
        }
        Ok(format!("{};", self.emit_expr(node)?))
    }

    fn aggregate_initializer(&self, ty: &JsonValue) -> bool {
        if let Some(alias_id) = ty.get_str("typeAliasDeclId") {
            if let Some(alias) = self.by_id.get(alias_id) {
                let mut nodes = alias.get_array("inner").unwrap_or(&[]);
                while let Some(node) = nodes.first() {
                    let kind = node.get_str("kind").unwrap_or("");
                    if kind == "RecordType" || kind.ends_with("ArrayType") {
                        return true;
                    }
                    if matches!(
                        kind,
                        "PointerType" | "BuiltinType" | "EnumType" | "FunctionProtoType"
                    ) {
                        return false;
                    }
                    nodes = node.get_array("inner").unwrap_or(&[]);
                }
            }
        }
        let q = ty
            .get_str("desugaredQualType")
            .or_else(|| ty.get_str("qualType"))
            .unwrap_or("")
            .trim();
        if has_ptr_to_array_syntax(q) {
            return false;
        }
        if q.ends_with(']') {
            return true;
        }
        !q.contains('*') && (has_word(q, "struct") || has_word(q, "union"))
    }

    fn emit_init(&mut self, node: &'a JsonValue, indent: usize) -> Result<String, String> {
        let node = Self::unwrap_expr(node);
        let k = node.get_str("kind").unwrap_or("");
        if k == "InitListExpr" {
            let inner = node.get_array("inner").unwrap_or(&[]);
            if let Some(fname) = node.get("field").and_then(|f| f.get_str("name")) {
                if !fname.is_empty() && inner.len() == 1 {
                    let val = self.emit_init(&inner[0], indent + 2)?;
                    return Ok(format!("{{ .{fname} = {val} }}"));
                }
            }
            let filler = node.get_array("array_filler").unwrap_or(&[]);
            let mut items: &[JsonValue] = if !filler.is_empty() {
                &filler[1..]
            } else {
                inner
            };
            while self.project_headers.is_none()
                && !items.is_empty()
                && items.last().and_then(|it| it.get_str("kind")) == Some("ImplicitValueInitExpr")
            {
                items = &items[..items.len() - 1];
            }
            let mut rendered = Vec::with_capacity(items.len());
            for it in items {
                if it.get_str("kind") == Some("ImplicitValueInitExpr") {
                    let empty = JsonValue::empty_object();
                    let ty = it.get("type").unwrap_or(&empty);
                    rendered.push(if self.aggregate_initializer(ty) {
                        "{ 0 }".to_string()
                    } else {
                        "0".to_string()
                    });
                    continue;
                }
                rendered.push(self.emit_init(it, indent + 2)?);
            }
            if rendered.len() <= 8 {
                return Ok(format!("{{ {} }}", rendered.join(", ")));
            }
            let pad = " ".repeat(indent + 2);
            let mut rows = Vec::with_capacity(rendered.len().div_ceil(8));
            for chunk in rendered.chunks(8) {
                rows.push(format!("{pad}{}", chunk.join(", ")));
            }
            return Ok(format!(
                "{{\n{}\n{}}}",
                rows.join(",\n"),
                " ".repeat(indent)
            ));
        }
        self.emit_expr(node)
    }

    // ---- Statements ----

    fn emit_stmt_lines(&mut self, node: &'a JsonValue, indent: usize) -> Result<Vec<String>, String> {
        let pad = " ".repeat(indent);
        let k = node.get_str("kind").unwrap_or("");
        let inner = node.get_array("inner").unwrap_or(&[]);

        if k == "NullStmt" {
            return Ok(vec![format!("{pad};")]);
        }

        if k == "AttributedStmt" {
            let has_fallthrough = inner
                .iter()
                .any(|st| st.get_str("kind") == Some("FallThroughAttr"));
            if has_fallthrough
                && inner
                    .iter()
                    .all(|st| matches!(st.get_str("kind"), Some("FallThroughAttr" | "NullStmt")))
            {
                return Ok(vec![format!("{pad}__c_fallthrough;")]);
            }
            let mut out = Vec::new();
            for st in inner {
                if !st.get_str("kind").unwrap_or("").ends_with("Attr") {
                    out.extend(self.emit_stmt_lines(st, indent)?);
                }
            }
            return Ok(out);
        }

        if k == "GCCAsmStmt" {
            let text = node
                .get_str("id")
                .and_then(|id| self.asm_texts.get(id))
                .map(|s| s.as_str())
                .unwrap_or("");
            let Some(body) = extract_gcc_asm_body(text) else {
                return Err("Unsupported stmt kind: GCCAsmStmt".to_string());
            };
            let stripped = strip_c_block_comments(body);
            let secs: Vec<String> = split_top(&stripped, ':')
                .into_iter()
                .map(|x| x.trim().to_string())
                .collect();
            let lits = extract_c_string_literals(&secs[0]);
            let mut joined = String::from("\"");
            for l in &lits {
                joined.push_str(&l[1..l.len() - 1]);
            }
            joined.push('"');
            let template = Self::lean_string(&joined);

            let mut exprs = Vec::with_capacity(inner.len());
            for e in inner {
                exprs.push(self.emit_expr(e)?);
            }
            let mut ops: Vec<Vec<String>> = Vec::new();
            for sec in secs.iter().skip(1).take(2) {
                let mut cs = Vec::new();
                for o in split_top(sec, ',') {
                    if o.trim().is_empty() {
                        continue;
                    }
                    let Some(lit) = extract_leading_c_string_literal(&o) else {
                        return Err("Unsupported stmt kind: GCCAsmStmt".to_string());
                    };
                    cs.push(lit.to_string());
                }
                ops.push(cs);
            }
            while ops.len() < 2 {
                ops.push(Vec::new());
            }
            if ops[0].len() + ops[1].len() != exprs.len() || secs.len() > 4 {
                return Err("Unsupported stmt kind: GCCAsmStmt".to_string());
            }
            let outs: Vec<String> = ops[0]
                .iter()
                .zip(exprs.iter())
                .map(|(c, e)| format!("{c}({e})"))
                .collect();
            let ins: Vec<String> = ops[1]
                .iter()
                .zip(exprs.iter().skip(ops[0].len()))
                .map(|(c, e)| format!("{c}({e})"))
                .collect();
            let clob = if secs.len() > 3 {
                let parts: Vec<String> = split_top(&secs[3], ',')
                    .into_iter()
                    .map(|x| x.trim().to_string())
                    .collect();
                format!(" : {}", parts.join(", "))
            } else {
                String::new()
            };
            return Ok(vec![format!(
                "{pad}__asm__({template} : {} : {}{clob});",
                outs.join(", "),
                ins.join(", ")
            )]);
        }

        if k == "CompoundStmt" {
            let mut out = vec![format!("{pad}{{")];
            for st in inner {
                out.extend(self.emit_stmt_lines(st, indent + 2)?);
            }
            out.push(format!("{pad}}}"));
            return Ok(out);
        }

        if k == "DeclStmt" {
            let mut out = Vec::new();
            for d in inner {
                let dk = d.get_str("kind").unwrap_or("");
                if dk == "RecordDecl" && d.get_str("name").unwrap_or("").is_empty() {
                    self.anon_record = Some(d);
                } else if dk == "VarDecl" && d.get_str("storageClass") == Some("extern") {
                    // declared at file level via hoist_enums
                } else if dk == "VarDecl" {
                    out.extend(self.emit_var_decl(d, indent, false)?);
                } else if !matches!(
                    dk,
                    "FunctionDecl"
                        | "TypedefDecl"
                        | "EnumDecl"
                        | "RecordDecl"
                        | "StaticAssertDecl"
                        | "EmptyDecl"
                ) {
                    return Err(format!("Unsupported expr kind: {dk} in a block"));
                }
            }
            return Ok(out);
        }

        if k == "IfStmt" {
            let has_else = node.get_bool("hasElse").unwrap_or(false);
            if node.get_bool("hasInit").unwrap_or(false) || node.get_bool("hasVar").unwrap_or(false)
            {
                return Err("IfStmt init/var not supported".to_string());
            }
            let cond = self.emit_condition(&inner[0])?;
            let then_n = &inner[1];
            let mut lines = Vec::new();
            if then_n.get_str("kind") == Some("CompoundStmt") {
                lines.push(format!("{pad}if ({cond}) {{"));
                for st in then_n.get_array("inner").unwrap_or(&[]) {
                    lines.extend(self.emit_stmt_lines(st, indent + 2)?);
                }
                if has_else && inner.len() > 2 {
                    let else_n = &inner[2];
                    if else_n.get_str("kind") == Some("CompoundStmt") {
                        lines.push(format!("{pad}}} else {{"));
                        for st in else_n.get_array("inner").unwrap_or(&[]) {
                            lines.extend(self.emit_stmt_lines(st, indent + 2)?);
                        }
                        lines.push(format!("{pad}}}"));
                    } else {
                        lines.push(format!("{pad}}} else"));
                        lines.extend(self.emit_stmt_lines(else_n, indent + 2)?);
                    }
                } else {
                    lines.push(format!("{pad}}}"));
                }
            } else {
                lines.push(format!("{pad}if ({cond})"));
                lines.extend(self.emit_stmt_lines(then_n, indent + 2)?);
                if has_else && inner.len() > 2 {
                    let else_n = &inner[2];
                    if else_n.get_str("kind") == Some("CompoundStmt") {
                        lines.push(format!("{pad}else {{"));
                        for st in else_n.get_array("inner").unwrap_or(&[]) {
                            lines.extend(self.emit_stmt_lines(st, indent + 2)?);
                        }
                        lines.push(format!("{pad}}}"));
                    } else {
                        lines.push(format!("{pad}else"));
                        lines.extend(self.emit_stmt_lines(else_n, indent + 2)?);
                    }
                }
            }
            return Ok(lines);
        }

        if k == "WhileStmt" {
            let cond = self.emit_condition(&inner[0])?;
            let body = &inner[1];
            if body.get_str("kind") == Some("CompoundStmt") {
                let mut lines = vec![format!("{pad}while ({cond}) {{")];
                for st in body.get_array("inner").unwrap_or(&[]) {
                    lines.extend(self.emit_stmt_lines(st, indent + 2)?);
                }
                lines.push(format!("{pad}}}"));
                return Ok(lines);
            }
            let mut lines = vec![format!("{pad}while ({cond})")];
            lines.extend(self.emit_stmt_lines(body, indent + 2)?);
            return Ok(lines);
        }

        if k == "DoStmt" {
            let body = &inner[0];
            let cond = self.emit_condition(&inner[1])?;
            if body.get_str("kind") == Some("CompoundStmt") {
                let mut lines = vec![format!("{pad}do {{")];
                for st in body.get_array("inner").unwrap_or(&[]) {
                    lines.extend(self.emit_stmt_lines(st, indent + 2)?);
                }
                lines.push(format!("{pad}}} while ({cond});"));
                return Ok(lines);
            }
            let mut lines = vec![format!("{pad}do")];
            lines.extend(self.emit_stmt_lines(body, indent + 2)?);
            lines.push(format!("{pad}while ({cond});"));
            return Ok(lines);
        }

        if k == "ForStmt" {
            let init_n = &inner[0];
            let cond_n = &inner[2];
            let inc_n = &inner[3];
            let body = &inner[4];
            if init_n.is_truthy() && init_n.get_str("kind") == Some("DeclStmt") {
                let mut lines = vec![format!("{pad}{{")];
                lines.extend(self.emit_stmt_lines(init_n, indent + 2)?);
                lines.extend(self.emit_for_body(None, cond_n, inc_n, body, indent + 2)?);
                lines.push(format!("{pad}}}"));
                return Ok(lines);
            }
            return self.emit_for_body(
                if init_n.is_truthy() { Some(init_n) } else { None },
                cond_n,
                inc_n,
                body,
                indent,
            );
        }

        if k == "SwitchStmt" {
            let scrut = self.emit_expr(&inner[0])?;
            let body = &inner[1];
            if body.get_str("kind") == Some("CompoundStmt") {
                let mut lines = vec![format!("{pad}switch ({scrut}) {{")];
                for st in body.get_array("inner").unwrap_or(&[]) {
                    lines.extend(self.emit_stmt_lines(st, indent)?);
                }
                lines.push(format!("{pad}}}"));
                return Ok(lines);
            }
            let mut lines = vec![format!("{pad}switch ({scrut})")];
            lines.extend(self.emit_stmt_lines(body, indent)?);
            return Ok(lines);
        }

        if k == "CaseStmt" {
            let val = self.emit_expr(&inner[0])?;
            let mut lines = vec![format!("{pad}case {val}:")];
            if inner.len() > 1 {
                let sub = &inner[1];
                let sub_indent =
                    if matches!(sub.get_str("kind"), Some("CaseStmt" | "DefaultStmt")) {
                        indent
                    } else {
                        indent + 2
                    };
                lines.extend(self.emit_stmt_lines(sub, sub_indent)?);
            }
            return Ok(lines);
        }

        if k == "DefaultStmt" {
            let mut lines = vec![format!("{pad}default:")];
            if let Some(sub) = inner.first() {
                let sub_indent =
                    if matches!(sub.get_str("kind"), Some("CaseStmt" | "DefaultStmt")) {
                        indent
                    } else {
                        indent + 2
                    };
                lines.extend(self.emit_stmt_lines(sub, sub_indent)?);
            }
            return Ok(lines);
        }

        if k == "BreakStmt" {
            return Ok(vec![format!("{pad}break;")]);
        }
        if k == "ContinueStmt" {
            return Ok(vec![format!("{pad}continue;")]);
        }
        if k == "GotoStmt" {
            let tid = node.get_str("targetLabelDeclId").unwrap_or("");
            let lbl = self
                .label_map
                .get(tid)
                .map(|s| s.as_str())
                .or_else(|| node.get_str("label"))
                .unwrap_or(tid)
                .to_string();
            return Ok(vec![format!("{pad}goto {lbl};")]);
        }
        if k == "LabelStmt" {
            let lbl = node.get_str("name").unwrap_or("");
            let mut lines = vec![format!("{pad}{lbl}:")];
            for sub in inner {
                lines.extend(self.emit_stmt_lines(sub, indent)?);
            }
            return Ok(lines);
        }
        if k == "ReturnStmt" {
            if let Some(first) = inner.first() {
                let v = self.emit_expr(first)?;
                return Ok(vec![format!("{pad}return {v};")]);
            }
            return Ok(vec![format!("{pad}return;")]);
        }

        let e = self.emit_expr(node)?;
        Ok(vec![format!("{pad}{e};")])
    }

    fn emit_for_body(
        &mut self,
        init_n: Option<&'a JsonValue>,
        cond_n: &'a JsonValue,
        inc_n: &'a JsonValue,
        body: &'a JsonValue,
        indent: usize,
    ) -> Result<Vec<String>, String> {
        let pad = " ".repeat(indent);
        let init_s = match init_n {
            Some(n) => self.emit_expr(n)?,
            None => String::new(),
        };
        let cond_s = if cond_n.is_truthy() {
            self.emit_condition(cond_n)?
        } else {
            String::new()
        };
        let inc_s = if inc_n.is_truthy() {
            self.emit_expr(inc_n)?
        } else {
            String::new()
        };
        if body.get_str("kind") == Some("CompoundStmt") {
            let mut lines = vec![format!("{pad}for ({init_s}; {cond_s}; {inc_s}) {{")];
            for st in body.get_array("inner").unwrap_or(&[]) {
                lines.extend(self.emit_stmt_lines(st, indent + 2)?);
            }
            lines.push(format!("{pad}}}"));
            return Ok(lines);
        }
        let mut lines = vec![format!("{pad}for ({init_s}; {cond_s}; {inc_s})")];
        lines.extend(self.emit_stmt_lines(body, indent + 2)?);
        Ok(lines)
    }

    // ---- Records, Fields, Enums, Typedefs ----

    fn emit_fields(&mut self, record: &'a JsonValue, indent: usize) -> Result<Vec<String>, String> {
        let mut lines = Vec::new();
        let mut pending: Option<&'a JsonValue> = None;
        let mut last_anon: Option<(String, &'a JsonValue)> = None;

        for c in record.get_array("inner").unwrap_or(&[]) {
            let k = c.get_str("kind").unwrap_or("");
            if k == "RecordDecl" && c.get_str("name").unwrap_or("").is_empty() {
                pending = Some(c);
            } else if k == "FieldDecl" {
                let qt = c
                    .get("type")
                    .and_then(|t| t.get_str("qualType"))
                    .unwrap_or("");
                let qt_k = strip_trailing_opt_arrays(qt);
                let is_anon_qt = qt.contains("unnamed") || qt.contains("anonymous");
                let same_last = last_anon
                    .as_ref()
                    .map(|(lk, _)| lk.as_str() == qt_k)
                    .unwrap_or(false);
                if is_anon_qt && !has_word(qt, "enum") && (pending.is_some() || same_last) {
                    self.layout_attrs(c, &[])?;
                    if let Some(p) = pending {
                        self.layout_attrs(p, &[])?;
                    }
                    let bare = strip_anon_record_parens_and_scopes(qt);
                    let bare_trimmed =
                        bare.trim_matches(|ch: char| ch.is_ascii_digit() || matches!(ch, '[' | ']' | ' '));
                    if bare_trimmed != "struct" && bare_trimmed != "union" {
                        return Err(format!(
                            "Unsupported expr kind: member declared with an unnamed struct in its type: {qt}"
                        ));
                    }
                }
                if let Some(p) = pending.filter(|_| is_anon_qt) {
                    let pad = " ".repeat(indent);
                    let arr = trailing_opt_arrays(qt);
                    let tag = p.get_str("tagUsed").unwrap_or("struct");
                    let fname = c.get_str("name").unwrap_or("");
                    lines.push(format!("{pad}{tag} {{"));
                    lines.extend(self.emit_fields(p, indent + 2)?);
                    lines.push(format!("{pad}}} {fname}{arr};"));
                    last_anon = Some((qt_k.to_string(), p));
                } else if same_last {
                    let (_, prev_rec) = last_anon.as_ref().unwrap();
                    let prev_rec = *prev_rec;
                    let pad = " ".repeat(indent);
                    let arr = trailing_opt_arrays(qt);
                    let tag = prev_rec.get_str("tagUsed").unwrap_or("struct");
                    let fname = c.get_str("name").unwrap_or("");
                    lines.push(format!("{pad}{tag} {{"));
                    lines.extend(self.emit_fields(prev_rec, indent + 2)?);
                    lines.push(format!("{pad}}} {fname}{arr};"));
                } else {
                    lines.extend(self.emit_field_decl(c, indent)?);
                }
                pending = None;
            }
        }
        Ok(lines)
    }

    fn emit_field_decl(&mut self, f: &JsonValue, indent: usize) -> Result<Vec<String>, String> {
        let pad = " ".repeat(indent);
        let name = f.get_str("name").unwrap_or("");
        let qt = Self::qt(f);
        self.layout_attrs(f, &[])?;
        if f.get_bool("isBitfield").unwrap_or(false) {
            let mut width: Option<String> = None;
            for c in f.get_array("inner").unwrap_or(&[]) {
                let target = if c.get_str("kind") != Some("ConstantExpr") {
                    Self::unwrap_expr(c)
                } else {
                    c
                };
                if let Some(v) = target.get("value") {
                    width = Some(json_scalar_to_string(v));
                    break;
                }
            }
            let Some(w) = width else {
                return Err("Unsupported expr kind: bit-field width".to_string());
            };
            let ty = self.fmt_type(qt)?;
            let line = format!("{pad}{ty} {name} : {w};").replace("  :", " :");
            return Ok(vec![line]);
        }
        if !name.is_empty() {
            let decl = self.fmt_decl_r(qt, name)?;
            return Ok(vec![format!("{pad}{decl};")]);
        }
        Ok(Vec::new())
    }

    fn layout_attrs<'b>(
        &mut self,
        d: &'b JsonValue,
        allow: &[&str],
    ) -> Result<HashMap<String, &'b JsonValue>, String> {
        let inner = d.get_array("inner").unwrap_or(&[]);
        let mut found: HashMap<String, &'b JsonValue> = HashMap::new();
        for c in inner {
            let k = c.get_str("kind").unwrap_or("");
            if LAYOUT_ATTRS.contains(&k) {
                found.insert(k.to_string(), c);
            }
        }
        let has_may_alias = inner
            .iter()
            .any(|c| c.get_str("kind") == Some("MayAliasAttr"));
        let is_named_record =
            d.get_str("kind") == Some("RecordDecl") && !d.get_str("name").unwrap_or("").is_empty();
        if has_may_alias && !is_named_record {
            self.attrs_ignored.insert("MayAliasAttr".to_string());
        }
        for kind in found.keys() {
            if !allow.contains(&kind.as_str()) {
                return Err(format!(
                    "Unsupported expr kind: {kind} on {}",
                    d.get_str("kind").unwrap_or("None")
                ));
            }
        }
        Ok(found)
    }

    fn emit_record_decl(&mut self, d: &'a JsonValue) -> Result<Vec<String>, String> {
        let tag = d.get_str("tagUsed").unwrap_or("struct");
        let name = d.get_str("name").unwrap_or("");
        if name.is_empty() {
            self.layout_attrs(d, &["AlignedAttr", "PackedAttr", "TransparentUnionAttr"])?;
            return Ok(Vec::new());
        }
        let mut pre = Vec::new();
        let has_may_alias = d
            .get_array("inner")
            .unwrap_or(&[])
            .iter()
            .any(|c| c.get_str("kind") == Some("MayAliasAttr"));
        let tag_key = (tag.to_string(), name.to_string());
        if has_may_alias && !self.may_alias.contains(&tag_key) {
            self.may_alias.insert(tag_key);
            pre.push(format!("c_pp \"{tag} __attribute__((may_alias)) {name};\""));
        }
        if !d.get_bool("completeDefinition").unwrap_or(false) {
            pre.push(format!("c_fwd {tag} {name};"));
            return Ok(pre);
        }
        let la = self.layout_attrs(d, &["AlignedAttr", "PackedAttr"])?;
        let mut aligned = String::new();
        if let Some(al) = la.get("AlignedAttr") {
            let vals = attr_constant_values(al);
            if vals.is_empty() {
                return Err("Unsupported expr kind: AlignedAttr without a constant".to_string());
            }
            aligned = format!(" c_aligned({})", vals[0]);
        }
        if la.contains_key("PackedAttr") {
            aligned.push_str(" c_packed");
        }
        let cmd = if tag == "struct" { "c_struct" } else { "c_union" };
        let mut lines = pre;
        lines.push(format!("{cmd} {name} {{"));
        lines.extend(self.emit_fields(d, 2)?);
        lines.push(format!("}}{aligned};"));
        Ok(lines)
    }

    fn enum_items(&mut self, d: &'a JsonValue) -> Result<Vec<String>, String> {
        let mut items = Vec::new();
        for c in d.get_array("inner").unwrap_or(&[]) {
            if c.get_str("kind") == Some("EnumConstantDecl") {
                let cname = c.get_str("name").unwrap_or("");
                let cinner: Vec<&JsonValue> = c
                    .get_array("inner")
                    .unwrap_or(&[])
                    .iter()
                    .filter(|x| !matches!(x.get_str("kind"), Some("FullComment" | "Attr")))
                    .collect();
                if let Some(&first) = cinner.first() {
                    let mut refs = HashSet::new();
                    let mut dummy_names = HashSet::new();
                    let mut dummy_tags = BTreeSet::new();
                    self.refs_of(first, &mut refs, &mut dummy_names, &mut dummy_tags);
                    if !refs.is_empty() {
                        if let Some(val) = first.get("value") {
                            items.push(format!("{cname} = {}", json_scalar_to_string(val)));
                            continue;
                        }
                    }
                    let expr_s = self.emit_expr(first)?;
                    items.push(format!("{cname} = {expr_s}"));
                } else {
                    items.push(cname.to_string());
                }
            }
        }
        Ok(items)
    }

    fn hoist_enums(
        &mut self,
        node: &'a JsonValue,
        enclosing_tags: &[(String, String)],
    ) -> Result<Vec<String>, String> {
        let mut out = Vec::new();
        match node {
            JsonValue::Array(items) => {
                for c in items {
                    out.extend(self.hoist_enums(c, enclosing_tags)?);
                }
            }
            JsonValue::Object(_) => {
                let k = node.get_str("kind").unwrap_or("");
                let id = node.get_str("id").unwrap_or("");
                if k == "RecordDecl"
                    && !node.get_str("name").unwrap_or("").is_empty()
                    && node.get_bool("completeDefinition").unwrap_or(false)
                    && !self.enums_done.contains(id)
                {
                    self.enums_done.insert(id.to_string());
                    let mut ids = HashSet::new();
                    let mut names = HashSet::new();
                    let mut tags = BTreeSet::new();
                    self.refs_of(node, &mut ids, &mut names, &mut tags);
                    for (tag, name) in enclosing_tags {
                        let key = (tag.clone(), name.clone());
                        if tags.contains(&key) && !self.declared_tags.contains(&key) {
                            self.declared_tags.insert(key);
                            out.push(format!("c_fwd {tag} {name};"));
                            out.push(String::new());
                        }
                    }
                    let own_tag = (
                        node.get_str("tagUsed").unwrap_or("struct").to_string(),
                        node.get_str("name").unwrap_or("").to_string(),
                    );
                    let mut next_enclosing = enclosing_tags.to_vec();
                    next_enclosing.push(own_tag.clone());
                    if let Some(inner) = node.get("inner") {
                        out.extend(self.hoist_enums(inner, &next_enclosing)?);
                    }
                    out.extend(self.emit_record_decl(node)?);
                    out.push(String::new());
                    self.declared_tags.insert(own_tag);
                } else if k == "TypedefDecl" && !self.enums_done.contains(id) {
                    self.enums_done.insert(id.to_string());
                    out.extend(self.emit_typedef_decl(node)?);
                    out.push(String::new());
                } else if k == "FunctionDecl"
                    || (k == "VarDecl" && node.get_str("storageClass") == Some("extern"))
                {
                    if !self.enums_done.contains(id) {
                        self.enums_done.insert(id.to_string());
                        if k == "FunctionDecl" {
                            out.extend(self.emit_fn_decl(node)?);
                        } else {
                            out.extend(self.emit_var_decl(node, 0, true)?);
                        }
                        out.push(String::new());
                    }
                } else if k == "EnumDecl" && !self.enums_done.contains(id) {
                    self.enums_done.insert(id.to_string());
                    let items = self.enum_items(node)?;
                    if node.get_str("name").unwrap_or("").is_empty()
                        && items.iter().any(|it| has_eq_neg(it))
                    {
                        return Err(
                            "Unsupported expr kind: unnamed enum with a negative constant"
                                .to_string(),
                        );
                    }
                    out.extend(self.emit_enum_decl(node)?);
                    out.push(String::new());
                } else if let Some(inner) = node.get("inner") {
                    out.extend(self.hoist_enums(inner, enclosing_tags)?);
                }
            }
            _ => {}
        }
        Ok(out)
    }

    fn emit_enum_decl(&mut self, d: &'a JsonValue) -> Result<Vec<String>, String> {
        let name = d.get_str("name").unwrap_or("");
        let items = self.enum_items(d)?;
        let header = if name.is_empty() {
            "c_enum {".to_string()
        } else {
            format!("c_enum {name} {{")
        };
        if items.len() <= 4 {
            return Ok(vec![format!("{header} {} }};", items.join(", "))]);
        }
        let mut lines = vec![header];
        for (idx, it) in items.iter().enumerate() {
            let sep = if idx + 1 < items.len() { "," } else { "" };
            lines.push(format!("  {it}{sep}"));
        }
        lines.push("};".to_string());
        Ok(lines)
    }

    fn qt(node: &JsonValue) -> &str {
        node.get("type")
            .and_then(|t| t.get_str("qualType"))
            .unwrap_or("")
    }

    fn find_owned_tag(node: &JsonValue) -> Option<&str> {
        for c in node.get_array("inner")? {
            if let Some(id) = c.get("ownedTagDecl").and_then(|o| o.get_str("id")) {
                return Some(id);
            }
        }
        None
    }

    fn emit_typedef_decl(&mut self, d: &'a JsonValue) -> Result<Vec<String>, String> {
        let name = d.get_str("name").unwrap_or("");
        let qt = Self::qt(d);
        if name.is_empty()
            || qt.is_empty()
            || BUILTIN_TYPEDEFS.contains(&name)
            || d.get_bool("isImplicit").unwrap_or(false)
        {
            return Ok(Vec::new());
        }
        let la = self.layout_attrs(d, &["AlignedAttr"])?;
        let al = la.get("AlignedAttr").copied();
        let vec_node = d
            .get_array("inner")
            .unwrap_or(&[])
            .iter()
            .find(|c| c.get_str("kind") == Some("VectorType"));
        if let Some(vec) = vec_node {
            let elem = vec
                .get_array("inner")
                .and_then(|a| a.first())
                .and_then(|c| c.get("type"))
                .and_then(|t| t.get_str("qualType"))
                .unwrap_or("");
            let mut words: Vec<&str> = elem
                .split_whitespace()
                .filter(|&w| w != "signed")
                .collect();
            words.sort_unstable();
            let norm = words.join(" ");
            let size = elem_bytes(&norm);
            let num_elems = vec.get_usize("numElements");
            let vals = al.map(attr_constant_values).unwrap_or_default();
            let (Some(sz), Some(ne)) = (size, num_elems) else {
                return Err(format!("Unsupported expr kind: VectorType of {elem}"));
            };
            if al.is_some() && vals.is_empty() {
                return Err(format!("Unsupported expr kind: VectorType of {elem}"));
            }
            let pre = if al.is_some() {
                format!("__c_aligned({}) ", vals[0])
            } else {
                String::new()
            };
            let elem_ty = self.fmt_type(elem)?;
            return Ok(vec![format!(
                "c_typedef {pre}__c_vector({}) {elem_ty} {name};",
                ne * sz
            )]);
        }
        if let Some(al_node) = al {
            let vals = attr_constant_values(al_node);
            if vals.is_empty() || qt.contains('(') || qt.contains('[') || qt.contains('*') {
                return Err("Unsupported expr kind: AlignedAttr on this typedef".to_string());
            }
            let owned = Self::find_owned_tag(d).and_then(|id| self.by_id.get(id).copied());
            if let Some(owned) = owned {
                if owned.get_str("kind") == Some("RecordDecl")
                    && owned.get_str("name").unwrap_or("").is_empty()
                {
                    let tag = owned.get_str("tagUsed").unwrap_or("struct");
                    let owned_id = owned.get_str("id").unwrap_or("").to_string();
                    let gen = self
                        .types
                        .generated_name("anon", self.anon_names.len() + 1);
                    self.anon_names.insert(owned_id, gen.clone());
                    let mut lines = vec![format!("c_{tag} {gen} {{")];
                    lines.extend(self.emit_fields(owned, 2)?);
                    lines.push("};".to_string());
                    lines.push(String::new());
                    lines.push(format!(
                        "c_typedef __c_aligned({}) {tag} {gen} {name};",
                        vals[0]
                    ));
                    return Ok(lines);
                }
            }
            let decl = self.fmt_decl(qt, name)?;
            return Ok(vec![format!("c_typedef __c_aligned({}) {decl};", vals[0])]);
        }
        if qt.contains("__builtin_va_list")
            || qt == "__gnuc_va_list"
            || qt == "va_list"
            || name == "va_list"
        {
            return Ok(Vec::new());
        }
        if let Some((ret, params)) = fn_type_parts(qt) {
            self.fn_typedefs.insert(name.to_string(), qt.to_string());
            let mut p_rendered = Vec::new();
            for p in split_top_commas(params) {
                p_rendered.push(self.nested(&p)?);
            }
            let ps = if p_rendered.is_empty() {
                "void".to_string()
            } else {
                p_rendered.join(", ")
            };
            let ret_ty = self.fmt_type(ret)?;
            return Ok(vec![format!("c_typedef_fn {ret_ty} {name}({ps});")]);
        }
        if !self.self_contained && (name == "size_t" || name.starts_with("__")) {
            return Ok(Vec::new());
        }
        let owned = Self::find_owned_tag(d).and_then(|id| self.by_id.get(id).copied());
        if let Some(owned) = owned {
            if owned.get_str("name").unwrap_or("").is_empty() {
                if owned.get_str("kind") == Some("RecordDecl") {
                    let tag = owned.get_str("tagUsed").unwrap_or("struct");
                    let o_la = self.layout_attrs(
                        owned,
                        &["AlignedAttr", "PackedAttr", "TransparentUnionAttr"],
                    )?;
                    if o_la.contains_key("TransparentUnionAttr") {
                        self.attrs_ignored
                            .insert("TransparentUnionAttr".to_string());
                    }
                    let mut o_attrs = String::new();
                    if let Some(o_al) = o_la.get("AlignedAttr") {
                        let vals = attr_constant_values(o_al);
                        if vals.is_empty() {
                            return Err(
                                "Unsupported expr kind: AlignedAttr without a constant".to_string()
                            );
                        }
                        o_attrs.push_str(&format!(" c_aligned({})", vals[0]));
                    }
                    if o_la.contains_key("PackedAttr") {
                        o_attrs.push_str(" c_packed");
                    }
                    if !o_attrs.is_empty() {
                        let owned_id = owned.get_str("id").unwrap_or("").to_string();
                        let gen = self
                            .types
                            .generated_name("anon", self.anon_names.len() + 1);
                        self.anon_names.insert(owned_id, gen.clone());
                        let mut lines = vec![format!("c_{tag} {gen} {{")];
                        lines.extend(self.emit_fields(owned, 2)?);
                        lines.push(format!("}}{o_attrs};"));
                        lines.push(String::new());
                        lines.push(format!("c_typedef {tag} {gen} {name};"));
                        return Ok(lines);
                    }
                    let mut lines = vec![format!("c_typedef {tag} {{")];
                    lines.extend(self.emit_fields(owned, 2)?);
                    lines.push(format!("}} {name};"));
                    return Ok(lines);
                }
                if owned.get_str("kind") == Some("EnumDecl") {
                    let items = self.enum_items(owned)?;
                    return Ok(vec![format!(
                        "c_typedef enum {{ {} }} {name};",
                        items.join(", ")
                    )]);
                }
            }
        }
        let decl = self.fmt_decl(qt, name)?;
        Ok(vec![format!("c_typedef {decl};")])
    }

    // ---- Variables & Functions ----

    fn emit_var_decl(
        &mut self,
        d: &'a JsonValue,
        indent: usize,
        is_global: bool,
    ) -> Result<Vec<String>, String> {
        let pad = " ".repeat(indent);
        let name = d.get_str("name").unwrap_or("");
        let mut qt = Self::qt(d).to_string();
        let sc = d.get_str("storageClass").unwrap_or("");
        let la = self.layout_attrs(d, &["AlignedAttr"])?;
        let al = la.get("AlignedAttr").copied();
        let al_vals = al.map(attr_constant_values).unwrap_or_default();
        let mut anon_text: Option<String> = None;

        if let Some((start, end, tag, loc)) = find_anon_record_types(&qt).into_iter().next() {
            let tag_s = tag.to_string();
            let loc_s = loc.to_string();
            let matched_slice = qt[start..end].to_string();
            let rec = self
                .records_by_location
                .get(&(tag_s.clone(), loc_s))
                .copied()
                .or(self.anon_record);
            let Some(rec) = rec else {
                return Err("Unsupported expr kind: object of an unnamed struct type".to_string());
            };
            if rec.get_str("tagUsed").unwrap_or("struct") != tag_s {
                return Err("Unsupported expr kind: object of an unnamed struct type".to_string());
            }
            let rec_id = rec.get_str("id").unwrap_or("").to_string();
            let tagname = if let Some(existing) = self.anon_names.get(&rec_id) {
                existing.clone()
            } else {
                let tn = self
                    .types
                    .generated_name("anon", self.anon_names.len() + 1);
                self.anon_names.insert(rec_id, tn.clone());
                let cmd = if tag_s == "struct" {
                    "c_struct"
                } else {
                    "c_union"
                };
                let rec_la = self.layout_attrs(rec, &["AlignedAttr", "PackedAttr"])?;
                let mut rec_attrs = String::new();
                if let Some(r_al) = rec_la.get("AlignedAttr") {
                    let vals = attr_constant_values(r_al);
                    if vals.is_empty() {
                        return Err(
                            "Unsupported expr kind: AlignedAttr without a constant".to_string()
                        );
                    }
                    rec_attrs.push_str(&format!(" c_aligned({})", vals[0]));
                }
                if rec_la.contains_key("PackedAttr") {
                    rec_attrs.push_str(" c_packed");
                }
                let fields = self.emit_fields(rec, 2)?;
                self.pending_top.push(format!("{cmd} {tn} {{"));
                self.pending_top.extend(fields);
                self.pending_top.push(format!("}}{rec_attrs};"));
                self.pending_top.push(String::new());
                tn
            };
            anon_text = Some(format!("{tag_s} {tagname}"));
            qt = qt.replace(&matched_slice, "__c2l_anon_t");
        }
        if al.is_some() && (al_vals.is_empty() || qt.contains('*') || qt.contains('(')) {
            return Err("Unsupported expr kind: AlignedAttr on this variable".to_string());
        }

        let inner = d.get_array("inner").unwrap_or(&[]);
        let mut prefix = if is_global {
            "c_global ".to_string()
        } else {
            pad
        };
        if sc == "static" {
            prefix.push_str("static ");
        } else if is_global && inner.iter().any(|c| c.get_str("kind") == Some("DLLImportAttr")) {
            self.uses_dll_import = true;
            prefix.push_str("C2L_DLL_IMPORT ");
        } else if is_global && sc == "extern" {
            if self.is_hidden(d) {
                self.uses_extern_hidden = true;
                prefix.push_str("C2L_EXTERN_HIDDEN ");
            } else {
                prefix.push_str("extern ");
            }
        } else if is_global && self.is_hidden(d) {
            prefix.push_str("C2L_HIDDEN ");
        }

        let mut decl_s = self.fmt_decl_r(&qt, name)?;
        if let Some(ref at) = anon_text {
            decl_s = decl_s.replace("__c2l_anon_t", at);
        }
        if al.is_some() {
            let (q_pfx, rest) = split_leading_cv_quals(&decl_s);
            decl_s = format!("{q_pfx}__c_aligned({}) {rest}", al_vals[0]);
        }
        let init_node = inner.iter().find(|c| {
            let ck = c.get_str("kind").unwrap_or("");
            !ck.ends_with("Attr") && ck != "FullComment"
        });
        if let Some(init) = init_node {
            let init_s = self.emit_init(init, indent)?;
            Ok(vec![format!("{prefix}{decl_s} = {init_s};")])
        } else {
            Ok(vec![format!("{prefix}{decl_s};")])
        }
    }

    fn fn_attr_decl(&mut self, d: &JsonValue, full_qt: &str, sc: &str, inline: &str) -> Vec<String> {
        let name = d.get_str("name").unwrap_or("");
        let mut attrs: Vec<String> = Vec::new();
        let mut asm = String::new();
        for c in d.get_array("inner").unwrap_or(&[]) {
            let kind = c.get_str("kind").unwrap_or("");
            if !kind.ends_with("Attr") {
                continue;
            }
            let cid = c.get_str("id").unwrap_or("");
            let raw_toks: Vec<&str> = self
                .attr_args
                .get(cid)
                .map(|s| s.split_whitespace().collect())
                .unwrap_or_default();
            if raw_toks.contains(&"Implicit") && kind != "WeakAttr" {
                continue;
            }
            let toks: Vec<&str> = raw_toks
                .into_iter()
                .filter(|&t| t != "Inherited" && t != "Implicit")
                .collect();
            if let Some(simple) = simple_attr_name(kind) {
                attrs.push(simple.to_string());
            } else if kind == "VisibilityAttr"
                && self.visibility.get(cid).map(|s| s.as_str()) == Some("Default")
            {
                attrs.push("visibility(\"default\")".to_string());
            } else if kind == "ConstructorAttr" || kind == "DestructorAttr" {
                let prio = if !toks.is_empty() && toks[0] != "65535" {
                    format!("({})", toks[0])
                } else {
                    String::new()
                };
                let base = &kind[..kind.len() - 4].to_ascii_lowercase();
                attrs.push(format!("{base}{prio}"));
            } else if kind == "NonNullAttr" {
                if toks.is_empty() {
                    attrs.push("nonnull".to_string());
                } else {
                    attrs.push(format!("nonnull({})", toks.join(", ")));
                }
            } else if kind == "RestrictAttr" {
                attrs.push("malloc".to_string());
            } else if kind == "AllocSizeAttr" && !toks.is_empty() {
                attrs.push(format!("alloc_size({})", toks.join(", ")));
            } else if kind == "AllocAlignAttr" && !toks.is_empty() {
                attrs.push(format!("alloc_align({})", toks[0]));
            } else if kind == "TargetAttr" && !toks.is_empty() {
                attrs.push(format!("target({})", toks[0]));
            } else if kind == "SectionAttr" && !toks.is_empty() {
                attrs.push(format!("section({})", toks[0]));
            } else if kind == "AsmLabelAttr" && !toks.is_empty() {
                asm = format!(" __asm__({})", toks[0]);
            } else if !SILENT_ATTRS.contains(&kind) {
                self.attrs_ignored.insert(kind.to_string());
            }
        }
        if full_qt.contains("__attribute__((noreturn))") && !attrs.iter().any(|a| a == "noreturn") {
            attrs.push("noreturn".to_string());
        }
        let key = (name.to_string(), attrs.clone(), asm.clone());
        if (attrs.is_empty() && asm.is_empty()) || self.attrs_emitted.contains(&key) {
            return Vec::new();
        }
        let clean_qt = full_qt.replace(" __attribute__((noreturn))", "");
        let ret = clean_qt.split('(').next().unwrap_or("").trim();
        if let Some(lp) = clean_qt.find('(') {
            if clean_qt[lp + 1..].starts_with('*') {
                self.attrs_ignored
                    .insert("attributes on a function returning a function pointer".to_string());
                return Vec::new();
            }
        }
        self.attrs_emitted.insert(key);
        let mut params: Vec<String> = d
            .get_array("inner")
            .unwrap_or(&[])
            .iter()
            .filter(|c| c.get_str("kind") == Some("ParmVarDecl"))
            .map(|c| Self::qt(c).to_string())
            .collect();
        if d.get_bool("variadic").unwrap_or(false) {
            params.push("...".to_string());
        }
        let pre = format!(
            "{}{}",
            if sc.is_empty() {
                String::new()
            } else {
                format!("{sc} ")
            },
            if inline.is_empty() {
                String::new()
            } else {
                "inline ".to_string()
            }
        );
        let p_str = if params.is_empty() {
            "void".to_string()
        } else {
            params.join(", ")
        };
        let mut text = format!("{pre}{ret} {name}({p_str}){asm}");
        if !attrs.is_empty() {
            text.push_str(&format!(" __attribute__(({}))", attrs.join(", ")));
        }
        text = replace_words(&text, &["bool"], "_Bool");
        text = replace_va_list_tag_ptr(&text, "__builtin_va_list ");
        text.push(';');
        let escaped = text.replace('\\', "\\\\").replace('"', "\\\"");
        vec![format!("c_pp \"{escaped}\"")]
    }

    fn is_hidden(&mut self, d: &JsonValue) -> bool {
        for c in d.get_array("inner").unwrap_or(&[]) {
            if c.get_str("kind") == Some("VisibilityAttr") {
                let cid = c.get_str("id").unwrap_or("");
                if self.visibility.get(cid).map(|s| s.as_str()) == Some("Hidden") {
                    self.uses_hidden = true;
                    return true;
                }
            }
        }
        false
    }

    fn emit_fn_decl(&mut self, d: &'a JsonValue) -> Result<Vec<String>, String> {
        let name = d.get_str("name").unwrap_or("");
        let mut full_qt = Self::qt(d).to_string();

        // Function returning a pointer to a function: `R (*(PARAMS))(FPARAMS)`
        if let Some((ret_head, open_idx)) = match_fn_returning_fn_ptr(&full_qt) {
            let bytes = full_qt.as_bytes();
            let mut i = open_idx;
            let mut depth: i32 = 1;
            while i < bytes.len() && depth > 0 {
                if bytes[i] == b'(' {
                    depth += 1;
                } else if bytes[i] == b')' {
                    depth -= 1;
                }
                i += 1;
            }
            let params = &full_qt[open_idx..i - 1];
            let rest = &full_qt[i..];
            if rest.starts_with(")(") && rest.ends_with(')') {
                let fptr = format!("{} (*)({})", ret_head.trim(), &rest[2..rest.len() - 1]);
                let alias = if let Some(existing) = self.ret_aliases.get(&fptr) {
                    existing.clone()
                } else {
                    let a = self
                        .types
                        .generated_name("fnret", self.ret_aliases.len() + 1);
                    self.ret_aliases.insert(fptr.clone(), a.clone());
                    let decl = self.fmt_decl(&fptr, &a)?;
                    self.pending_top.push(format!("c_typedef {decl};"));
                    self.pending_top.push(String::new());
                    a
                };
                full_qt = format!("{alias} ({params})");
            }
        }

        if !full_qt.contains('(') {
            if let Some(dq) = d.get("type").and_then(|t| t.get_str("desugaredQualType")) {
                full_qt = dq.to_string();
            }
        }

        // Redundant parens: `void (*(int))` -> `void *(int)`
        if let Some(simplified) = strip_redundant_fn_decl_parens(&full_qt) {
            full_qt = simplified;
        }

        let ret_qt = full_qt.split('(').next().unwrap_or("").trim().to_string();
        let mut sc = d.get_str("storageClass").unwrap_or("").to_string();
        let mut is_inline = d.get_bool("inline").unwrap_or(false);

        let mut prev = d.get_str("previousDecl").map(|s| s.to_string());
        let mut hops = 0usize;
        while let Some(pid) = prev {
            if hops >= 64 {
                break;
            }
            let Some(pd) = self.by_id.get(&pid).copied() else {
                break;
            };
            if pd.get_str("storageClass") == Some("static") && sc.is_empty() {
                sc = "static".to_string();
            }
            if pd.get_str("storageClass") == Some("static") && pd.get_bool("inline").unwrap_or(false)
            {
                is_inline = true;
            }
            prev = pd.get_str("previousDecl").map(|s| s.to_string());
            hops += 1;
        }

        let inline = if is_inline { " inline" } else { "" };
        let mut sc_prefix = if !sc.is_empty() {
            format!("{sc}{inline} ")
        } else {
            String::new()
        };

        let inner = d.get_array("inner").unwrap_or(&[]);
        let hidden = self.is_hidden(d) && sc.is_empty();
        let params: Vec<&'a JsonValue> = inner
            .iter()
            .filter(|c| c.get_str("kind") == Some("ParmVarDecl"))
            .collect();
        let body = inner.iter().find(|c| c.get_str("kind") == Some("CompoundStmt"));

        let param_s = if params.is_empty() {
            if ends_with_empty_parens_opt_attr(&full_qt) {
                "...".to_string()
            } else {
                "void".to_string()
            }
        } else {
            let mut p_strs = Vec::with_capacity(params.len() + 1);
            for (i, p) in params.iter().enumerate() {
                let pname = p
                    .get_str("name")
                    .filter(|s| !s.is_empty())
                    .map(|s| s.to_string())
                    .unwrap_or_else(|| format!("arg{i}"));
                let pqt = Self::qt(p);
                let decl = if body.is_some() {
                    self.fmt_decl_r(pqt, &pname)?
                } else {
                    self.fmt_decl(pqt, &pname)?
                };
                p_strs.push(decl);
            }
            if d.get_bool("variadic").unwrap_or(false) {
                p_strs.push("...".to_string());
            }
            p_strs.join(", ")
        };

        let mid = if hidden { "C2L_HIDDEN " } else { "" };
        if body.is_none() && inner.iter().any(|c| c.get_str("kind") == Some("DLLImportAttr")) {
            self.uses_dll_import = true;
            sc_prefix = "C2L_DLL_IMPORT ".to_string();
        }

        let ret_ty = self.fmt_type(&ret_qt)?;
        let sig = format!("{sc_prefix}{ret_ty} {mid}{name}({param_s})");
        let mut attr_lines = if self.self_contained {
            self.fn_attr_decl(d, &full_qt, &sc, inline)
        } else {
            Vec::new()
        };

        if let Some(body_node) = body {
            if sc == "extern" && !inline.is_empty() && self.self_contained {
                let mut raw_params = Vec::with_capacity(params.len());
                for (i, p) in params.iter().enumerate() {
                    let pname = p
                        .get_str("name")
                        .filter(|s| !s.is_empty())
                        .map(|s| s.to_string())
                        .unwrap_or_else(|| format!("arg{i}"));
                    let rp = replace_words(&format!("{} {pname}", Self::qt(p)), &["bool"], "_Bool");
                    raw_params.push(rp);
                }
                let rp_str = if raw_params.is_empty() {
                    "void".to_string()
                } else {
                    raw_params.join(", ")
                };
                let head = format!(
                    "extern inline __attribute__((gnu_inline)) {ret_qt} {name}({rp_str}) {{"
                );
                let mut raw = vec![head];
                for st in body_node.get_array("inner").unwrap_or(&[]) {
                    for l in self.emit_stmt_lines(st, 2)? {
                        raw.push(l.replace(".-", "--"));
                    }
                }
                raw.push("}".to_string());
                let pp: Vec<String> = raw
                    .into_iter()
                    .map(|l| format!("c_pp \"{}\"", l.replace('\\', "\\\\").replace('"', "\\\"")))
                    .collect();
                if self.protos_emitted.contains(name) || self.fns_defined.contains(name) {
                    attr_lines.extend(pp);
                    return Ok(attr_lines);
                }
                self.protos_emitted.insert(name.to_string());
                attr_lines.push(format!("c_proto extern {ret_ty} {name}({param_s});"));
                attr_lines.extend(pp);
                return Ok(attr_lines);
            }
        }

        let Some(body_node) = body else {
            if !self.emit_decls
                || self.protos_emitted.contains(name)
                || self.fns_defined.contains(name)
            {
                return Ok(attr_lines);
            }
            self.protos_emitted.insert(name.to_string());
            if !inline.is_empty() && sc.is_empty() {
                attr_lines.push("c_pp \"inline\"".to_string());
            }
            attr_lines.push(format!("c_proto {sig};"));
            return Ok(attr_lines);
        };

        self.fns_defined.insert(name.to_string());
        if !inline.is_empty() && sc.is_empty() {
            attr_lines.push("c_pp \"inline\"".to_string());
        }
        if self.self_contained && inner.iter().any(|c| c.get_str("kind") == Some("UnusedAttr")) {
            attr_lines.push("c_pp \"__attribute__((unused))\"".to_string());
        }
        // Unified C99.DSL directly: no `#[unproved]` annotation.
        let mut lines = attr_lines;
        lines.push(format!("c_fn {sig} {{"));
        for st in body_node.get_array("inner").unwrap_or(&[]) {
            lines.extend(self.emit_stmt_lines(st, 2)?);
        }
        lines.push("}".to_string());
        Ok(lines)
    }

    // ---- Dependency closure ----

    fn refs_of_qualtype(
        &self,
        q_raw: &str,
        is_qual_type: bool,
        out_ids: &mut HashSet<String>,
        out_names: &mut HashSet<String>,
        out_tags: &mut BTreeSet<(String, String)>,
    ) {
        if q_raw.is_empty() {
            return;
        }
        if q_raw.contains(" at ") {
            for (_, _, tag, loc) in find_anon_record_types(q_raw) {
                if let Some(rec) = self
                    .records_by_location
                    .get(&(tag.to_string(), loc.to_string()))
                {
                    if let Some(id) = rec.get_str("id") {
                        out_ids.insert(id.to_string());
                    }
                }
            }
        }
        let mut q = strip_scoped_and_bare_anon_parens(q_raw);
        if !self.types.anon_typedef_names.is_empty() {
            q = replace_anon_typedef_tags(&q, &self.types.anon_typedef_names);
        }
        for (tag, name) in find_tag_refs(&q) {
            out_tags.insert((tag.to_string(), name.to_string()));
        }
        if is_qual_type {
            let without_tags = strip_tag_refs(&q);
            for ident in find_identifiers(&without_tags) {
                if !TY_KEYWORDS.contains(&ident) {
                    out_names.insert(ident.to_string());
                }
            }
        }
    }

    fn refs_of(
        &self,
        node: &JsonValue,
        out_ids: &mut HashSet<String>,
        out_names: &mut HashSet<String>,
        out_tags: &mut BTreeSet<(String, String)>,
    ) {
        match node {
            JsonValue::Array(items) => {
                for c in items {
                    self.refs_of(c, out_ids, out_names, out_tags);
                }
            }
            JsonValue::Object(entries) => {
                if node.get_str("kind") == Some("OffsetOfExpr") {
                    if let Some(id) = node.get_str("id") {
                        if let Some((ty_s, _)) = self.offsetofs.get(id) {
                            self.refs_of_qualtype(ty_s, true, out_ids, out_names, out_tags);
                        }
                    }
                }
                for key in ["referencedDecl", "decl", "ownedTagDecl"] {
                    if let Some(id) = node.get(key).and_then(|v| v.get_str("id")) {
                        out_ids.insert(id.to_string());
                    }
                }
                for key in ["type", "argType"] {
                    if let Some(v) = node.get(key) {
                        if v.as_object().is_some() {
                            if let Some(q) = v.get_str("qualType") {
                                self.refs_of_qualtype(q, true, out_ids, out_names, out_tags);
                            }
                            if let Some(q) = v.get_str("desugaredQualType") {
                                self.refs_of_qualtype(q, false, out_ids, out_names, out_tags);
                            }
                        }
                    }
                }
                for (k, v) in entries {
                    if k != "loc"
                        && k != "range"
                        && matches!(v, JsonValue::Object(_) | JsonValue::Array(_))
                    {
                        self.refs_of(v, out_ids, out_names, out_tags);
                    }
                }
            }
            _ => {}
        }
    }

    fn compute_needed(&self, decls: &[(&'a JsonValue, Option<String>, bool)]) -> HashSet<String> {
        let mut typedefs: HashMap<&str, &'a JsonValue> = HashMap::new();
        let mut records: HashMap<(&str, &str), &'a JsonValue> = HashMap::new();
        let mut enums: HashMap<&str, &'a JsonValue> = HashMap::new();
        let mut funcs: HashMap<&str, Vec<&'a JsonValue>> = HashMap::new();
        let mut gvars: HashMap<&str, Vec<&'a JsonValue>> = HashMap::new();
        let mut enum_of_const: HashMap<&str, &'a JsonValue> = HashMap::new();

        for &(d, _, _) in decls {
            let k = d.get_str("kind").unwrap_or("");
            let name = d.get_str("name").unwrap_or("");
            if k == "TypedefDecl" && !name.is_empty() {
                typedefs.entry(name).or_insert(d);
            } else if k == "RecordDecl" && !name.is_empty() {
                let key = (d.get_str("tagUsed").unwrap_or("struct"), name);
                if d.get_bool("completeDefinition").unwrap_or(false) || !records.contains_key(&key) {
                    records.insert(key, d);
                }
            } else if k == "EnumDecl" {
                if !name.is_empty() {
                    enums.insert(name, d);
                }
                for c in d.get_array("inner").unwrap_or(&[]) {
                    if c.get_str("kind") == Some("EnumConstantDecl") {
                        if let Some(cid) = c.get_str("id") {
                            enum_of_const.insert(cid, d);
                        }
                    }
                }
            } else if k == "FunctionDecl" && !name.is_empty() {
                funcs.entry(name).or_default().push(d);
            } else if k == "VarDecl" && !name.is_empty() {
                gvars.entry(name).or_default().push(d);
            }
        }

        let mut needed: HashSet<String> = HashSet::new();
        let mut work: Vec<&'a JsonValue> = Vec::new();
        for &(d, _, is_main) in decls {
            if is_main {
                if let Some(id) = d.get_str("id") {
                    needed.insert(id.to_string());
                }
                work.push(d);
            }
        }

        let want = |d_opt: Option<&'a JsonValue>,
                    needed: &mut HashSet<String>,
                    work: &mut Vec<&'a JsonValue>| {
            if let Some(d) = d_opt {
                if let Some(id) = d.get_str("id") {
                    if needed.insert(id.to_string()) {
                        work.push(d);
                    }
                }
            }
        };

        while let Some(d) = work.pop() {
            if self.project_headers.is_some() {
                if let Some(pid) = d.get_str("previousDecl") {
                    want(self.by_id.get(pid).copied(), &mut needed, &mut work);
                }
            }
            let mut ids = HashSet::new();
            let mut names = HashSet::new();
            let mut tags = BTreeSet::new();
            self.refs_of(d, &mut ids, &mut names, &mut tags);
            for i in &ids {
                if let Some(&t) = self.by_id.get(i.as_str()) {
                    want(Some(t), &mut needed, &mut work);
                    let tk = t.get_str("kind").unwrap_or("");
                    if tk == "FunctionDecl" {
                        if let Some(tname) = t.get_str("name") {
                            if let Some(list) = funcs.get(tname) {
                                for &o in list {
                                    want(Some(o), &mut needed, &mut work);
                                }
                            }
                        }
                    } else if tk == "VarDecl" {
                        if let Some(tname) = t.get_str("name") {
                            if let Some(list) = gvars.get(tname) {
                                for &o in list {
                                    want(Some(o), &mut needed, &mut work);
                                }
                            }
                        }
                    }
                } else if let Some(&ed) = enum_of_const.get(i.as_str()) {
                    want(Some(ed), &mut needed, &mut work);
                }
            }
            for nme in &names {
                want(typedefs.get(nme.as_str()).copied(), &mut needed, &mut work);
            }
            for (tag, nme) in &tags {
                let target = if tag != "enum" {
                    records.get(&(tag.as_str(), nme.as_str())).copied()
                } else {
                    enums.get(nme.as_str()).copied()
                };
                want(target, &mut needed, &mut work);
            }
        }
        needed
    }

    // ---- Top-level translation ----

    pub fn translate(&mut self, ast: &'a JsonValue) -> Result<String, String> {
        let mut all_decls: Vec<(&'a JsonValue, Option<String>, bool)> = Vec::new();
        let mut target_decls: Vec<&'a JsonValue> = Vec::new();

        for (d, cur_file) in declarations_with_sources(ast) {
            let mut is_main = cur_file
                .as_deref()
                .map(|cf| !cf.is_empty() && realpath_string(cf) == self.source_path)
                .unwrap_or(false);
            if !is_main && self.self_contained {
                if let Some(cf) = cur_file.as_deref() {
                    if !cf.is_empty() && !cf.starts_with("/usr/") {
                        let sc = d.get_str("storageClass").unwrap_or("");
                        let dk = d.get_str("kind").unwrap_or("");
                        if dk == "VarDecl" {
                            is_main = sc != "static" && sc != "extern";
                        } else if dk == "FunctionDecl" {
                            is_main = sc != "static"
                                && !d.get_bool("inline").unwrap_or(false)
                                && d.get_array("inner")
                                    .unwrap_or(&[])
                                    .iter()
                                    .any(|c| c.get_str("kind") == Some("CompoundStmt"));
                        }
                    }
                }
            }
            if let Some(cf) = cur_file.as_deref() {
                if !cf.is_empty() && self.project_path(cf).is_some() {
                    let dk = d.get_str("kind").unwrap_or("");
                    if dk == "FunctionDecl"
                        && d.get_array("inner")
                            .unwrap_or(&[])
                            .iter()
                            .any(|c| c.get_str("kind") == Some("CompoundStmt"))
                    {
                        is_main = true;
                    }
                    if dk == "VarDecl"
                        && (d.get_str("storageClass") != Some("extern")
                            || d.get("init").map(|v| v.is_truthy()).unwrap_or(false))
                    {
                        is_main = true;
                    }
                }
                if !cf.is_empty()
                    && d.get_str("kind") == Some("RecordDecl")
                    && d.get_str("name").unwrap_or("").is_empty()
                {
                    if let Some(loc) = d.get("loc") {
                        if let (Some(line), Some(col)) =
                            (loc.get_usize("line"), loc.get_usize("col"))
                        {
                            let tag = d.get_str("tagUsed").unwrap_or("struct").to_string();
                            let key = (tag, format!("{cf}:{line}:{col}"));
                            self.records_by_location.insert(key, d);
                        }
                    }
                }
            }
            if let Some(id) = d.get_str("id") {
                self.by_id.insert(id.to_string(), d);
            }
            all_decls.push((d, cur_file, is_main));
            if is_main {
                target_decls.push(d);
            }
        }

        self.types.anon_typedef_names.clear();
        let tag_names: HashSet<&str> = all_decls
            .iter()
            .filter(|(d, _, _)| d.get_str("kind") == Some("RecordDecl"))
            .filter_map(|(d, _, _)| d.get_str("name"))
            .collect();
        for &(d, _, _) in &all_decls {
            if d.get_str("kind") == Some("TypedefDecl") {
                let name = d.get_str("name").unwrap_or("");
                if !tag_names.contains(name) {
                    if let Some(o) =
                        Self::find_owned_tag(d).and_then(|id| self.by_id.get(id).copied())
                    {
                        if o.get_str("kind") == Some("RecordDecl")
                            && o.get_str("name").unwrap_or("").is_empty()
                        {
                            self.types.anon_typedef_names.insert(name.to_string());
                        }
                    }
                }
            }
        }

        if self.self_contained {
            let mut needed = self.compute_needed(&all_decls);
            let has_non_implicit = all_decls.iter().any(|(d, _, _)| {
                d.get_str("id").is_some_and(|id| needed.contains(id))
                    && !d.get_bool("isImplicit").unwrap_or(false)
            });
            if !has_non_implicit {
                for (d, path, _) in &all_decls {
                    let has_path = path.as_deref().is_some_and(|p| !p.is_empty());
                    let name = d.get_str("name").unwrap_or("_");
                    let has_builtin = d
                        .get_array("inner")
                        .unwrap_or(&[])
                        .iter()
                        .any(|n| n.get_str("kind") == Some("BuiltinType"));
                    if has_path
                        && d.get_str("kind") == Some("TypedefDecl")
                        && !d.get_bool("isImplicit").unwrap_or(false)
                        && !name.starts_with('_')
                        && has_builtin
                    {
                        if let Some(id) = d.get_str("id") {
                            needed.insert(id.to_string());
                        }
                        break;
                    }
                }
            }
            target_decls = all_decls
                .iter()
                .filter_map(|(d, path, is_main)| {
                    let id = d.get_str("id")?;
                    if !needed.contains(id) {
                        return None;
                    }
                    let excluded_compiler_hdr = !*is_main
                        && !self.compiler_headers.is_empty()
                        && path.as_deref().is_some_and(|p| {
                            !p.is_empty()
                                && self
                                    .compiler_headers
                                    .contains(&canonical_path_buf(Path::new(p)))
                        });
                    if excluded_compiler_hdr {
                        None
                    } else {
                        Some(*d)
                    }
                })
                .collect();
            for &d in &target_decls {
                if d.get_str("kind") == Some("TypedefDecl") {
                    if let Some(o) =
                        Self::find_owned_tag(d).and_then(|id| self.by_id.get(id).copied())
                    {
                        if o.get_str("name").unwrap_or("").is_empty() {
                            if let Some(oid) = o.get_str("id") {
                                self.owned_anon.insert(oid.to_string());
                            }
                        }
                    }
                }
            }
        }

        for &d in &target_decls {
            self.scan_size_t(d);
            self.scan_labels(d);
        }

        let mut out: Vec<String> = vec!["import C99.DSL".to_string()];
        for imp in &self.extra_imports {
            out.push(format!("import {imp}"));
        }
        if self.self_contained {
            out.push(String::new());
            out.push("set_option maxRecDepth 2000000".to_string());
            out.push("set_option maxHeartbeats 0".to_string());
        }
        out.push(String::new());
        out.push(format!("namespace {}", self.namespace));
        out.push(String::new());
        out.push("open C99".to_string());
        out.push(String::new());
        if self.used_size_t && self.extra_imports.is_empty() && !self.self_contained {
            out.push("c_typedef unsigned long size_t;".to_string());
            out.push(String::new());
        }
        let tu_begin_line = format!("c_tu_begin {} \"{}\"", self.tu_name, self.c_name);
        out.push(tu_begin_line.clone());
        out.push(String::new());
        if self.used_size_t && self.extra_includes.is_empty() && !self.self_contained {
            out.push("c_include \"stddef.h\"".to_string());
        }
        for inc in &self.extra_includes {
            out.push(format!("c_include \"{inc}\""));
        }
        for linc in &self.local_includes {
            out.push(format!("c_include_local \"{linc}\""));
        }
        if (self.used_size_t && self.extra_includes.is_empty())
            || !self.extra_includes.is_empty()
            || !self.local_includes.is_empty()
        {
            out.push(String::new());
        }

        let origins: HashMap<&str, Option<&str>> = all_decls
            .iter()
            .filter_map(|(d, p, _)| d.get_str("id").map(|id| (id, p.as_deref())))
            .collect();

        for &d in &target_decls {
            let start = out.len();
            let k = d.get_str("kind").unwrap_or("");
            let id = d.get_str("id").unwrap_or("");
            if d.get_bool("isImplicit").unwrap_or(false) || self.owned_anon.contains(id) {
                continue;
            }
            let me: Option<(String, String)> = if k == "RecordDecl" {
                Some((
                    d.get_str("tagUsed").unwrap_or("struct").to_string(),
                    d.get_str("name").unwrap_or("").to_string(),
                ))
            } else {
                None
            };
            if self.self_contained
                && matches!(k, "TypedefDecl" | "RecordDecl" | "VarDecl" | "FunctionDecl")
            {
                let mut ids = HashSet::new();
                let mut names = HashSet::new();
                let mut tags = BTreeSet::new();
                self.refs_of(d, &mut ids, &mut names, &mut tags);
                for (tag, nme) in tags {
                    let is_me = me
                        .as_ref()
                        .is_some_and(|(mt, mn)| mt == &tag && mn == &nme);
                    let key = (tag.clone(), nme.clone());
                    if tag != "enum" && !self.declared_tags.contains(&key) && !is_me {
                        self.declared_tags.insert(key);
                        out.push(format!("c_fwd {tag} {nme};"));
                        out.push(String::new());
                    }
                }
            }
            let mark = out.len();
            if matches!(k, "RecordDecl" | "FunctionDecl" | "TypedefDecl") {
                let enc: Vec<(String, String)> = if k == "RecordDecl" {
                    me.iter()
                        .filter(|(_, n)| !n.is_empty())
                        .cloned()
                        .collect()
                } else {
                    Vec::new()
                };
                if let Some(inner) = d.get("inner") {
                    out.extend(self.hoist_enums(inner, &enc)?);
                }
            }
            if k == "TypedefDecl" {
                if let Some(owned) =
                    Self::find_owned_tag(d).and_then(|oid| self.by_id.get(oid).copied())
                {
                    if owned.get_str("kind") == Some("RecordDecl") {
                        if let Some(oinner) = owned.get("inner") {
                            out.extend(self.hoist_enums(oinner, &[])?);
                        }
                    }
                }
            }
            if k == "RecordDecl" && d.get_str("name").unwrap_or("").is_empty() {
                self.anon_record = Some(d);
            }
            match k {
                "TypedefDecl" => {
                    let t_lines = self.emit_typedef_decl(d)?;
                    if !t_lines.is_empty() {
                        out.extend(t_lines);
                        out.push(String::new());
                    }
                }
                "RecordDecl" => {
                    let r_lines = self.emit_record_decl(d)?;
                    if !r_lines.is_empty() {
                        out.extend(r_lines);
                        out.push(String::new());
                    }
                    if let Some((mt, mn)) = me {
                        if !mn.is_empty() {
                            self.declared_tags.insert((mt, mn));
                        }
                    }
                }
                "EnumDecl" => {
                    let e_lines = self.emit_enum_decl(d)?;
                    if !e_lines.is_empty() {
                        out.extend(e_lines);
                        out.push(String::new());
                    }
                }
                "VarDecl" => {
                    let v_lines = self.emit_var_decl(d, 0, true)?;
                    let pending = std::mem::take(&mut self.pending_top);
                    out.extend(pending);
                    if self.self_contained
                        && d.get_array("inner")
                            .unwrap_or(&[])
                            .iter()
                            .any(|c| c.get_str("kind") == Some("UnusedAttr"))
                    {
                        out.push("c_pp \"__attribute__((unused))\"".to_string());
                    }
                    out.extend(v_lines);
                    out.push(String::new());
                }
                "FunctionDecl" => {
                    let fn_lines = self.emit_fn_decl(d)?;
                    let pending = std::mem::take(&mut self.pending_top);
                    out.extend(pending);
                    if !fn_lines.is_empty() {
                        out.extend(fn_lines);
                        out.push(String::new());
                    }
                }
                _ => {}
            }
            if !self.types.new_typedefs.is_empty() || !self.pending_top.is_empty() {
                let mut splice = std::mem::take(&mut self.pending_top);
                splice.extend(std::mem::take(&mut self.types.new_typedefs));
                out.splice(mark..mark, splice);
            }
            if out.len() > start && self.header_context.is_some() {
                let origin = origins.get(id).copied().flatten();
                let ph = self.project_headers.clone();
                let gh = self.generated_headers.clone();
                let (before, after) = self.header_context.as_mut().unwrap().wrappers(
                    origin,
                    d,
                    |p| Self::compute_project_path(p, ph.as_deref(), gh.as_deref()),
                );
                if !before.is_empty() {
                    out.splice(start..start, before);
                }
                out.extend(after);
            }
        }

        if self.self_contained && out.iter().any(|l| l.contains("va_list")) {
            if let Some(i) = out.iter().position(|l| l == &tu_begin_line) {
                out.splice(
                    i + 1..i + 1,
                    [String::new(), "c_include \"stdarg.h\"".to_string()],
                );
            }
        }
        if self.self_contained && (self.uses_hidden || self.uses_extern_hidden) {
            if let Some(i) = out.iter().position(|l| l == &tu_begin_line) {
                out.splice(
                    i + 1..i + 1,
                    [
                        "c_pp \"#undef C99_HIDDEN\"".to_string(),
                        "c_pp \"#define C99_HIDDEN __attribute__((visibility(\\\"hidden\\\")))\""
                            .to_string(),
                    ],
                );
            }
        }
        if self.uses_hidden {
            if let Some(i) = out.iter().position(|l| l == &tu_begin_line) {
                out.splice(
                    i..i,
                    ["c_link_alias C2L_HIDDEN := hidden".to_string(), String::new()],
                );
            }
        }
        if self.uses_dll_import {
            if let Some(i) = out.iter().position(|l| l == &tu_begin_line) {
                out.splice(
                    i..i,
                    [
                        "c_link_alias C2L_DLL_IMPORT := dllImport".to_string(),
                        String::new(),
                    ],
                );
            }
        }
        if self.uses_extern_hidden {
            if let Some(i) = out.iter().position(|l| l == &tu_begin_line) {
                out.splice(
                    i..i,
                    [
                        "c_link_alias C2L_EXTERN_HIDDEN := externHidden".to_string(),
                        String::new(),
                    ],
                );
            }
        }

        out.push(format!("c_tu_end {}", self.tu_name));
        out.push(String::new());
        out.push(format!("end {}", self.namespace));
        out.push(String::new());
        Ok(out.join("\n"))
    }
}

// ---- Pure string helpers for Clang qualType & attribute patterns ----

fn json_scalar_to_string(v: &JsonValue) -> String {
    match v {
        JsonValue::Str(s) => s.clone(),
        JsonValue::Int(i) => i.to_string(),
        JsonValue::UInt(u) => u.to_string(),
        JsonValue::Bool(b) => b.to_string(),
        _ => v.to_compact_string(),
    }
}

fn attr_constant_values(al: &JsonValue) -> Vec<String> {
    al.get_array("inner")
        .unwrap_or(&[])
        .iter()
        .filter_map(|c| c.get("value").map(json_scalar_to_string))
        .collect()
}

/// Split `^(.*?)((?:\[\d+\])+)$` into `(head, arr_suffix)`.
fn split_trailing_sized_arrays(s: &str) -> Option<(&str, &str)> {
    let bytes = s.as_bytes();
    let mut end = bytes.len();
    let mut count = 0usize;
    while end > 0 && bytes[end - 1] == b']' {
        let mut p = end - 1;
        let d_end = p;
        while p > 0 && bytes[p - 1].is_ascii_digit() {
            p -= 1;
        }
        if p == d_end || p == 0 || bytes[p - 1] != b'[' {
            break;
        }
        end = p - 1;
        count += 1;
    }
    if count > 0 {
        Some((&s[..end], &s[end..]))
    } else {
        None
    }
}

fn trailing_opt_arrays(s: &str) -> &str {
    let bytes = s.as_bytes();
    let mut end = bytes.len();
    while end > 0 && bytes[end - 1] == b']' {
        let mut p = end - 1;
        while p > 0 && bytes[p - 1].is_ascii_digit() {
            p -= 1;
        }
        if p == 0 || bytes[p - 1] != b'[' {
            break;
        }
        end = p - 1;
    }
    &s[end..]
}

fn strip_trailing_opt_arrays(s: &str) -> &str {
    let arr = trailing_opt_arrays(s);
    s[..s.len() - arr.len()].trim()
}

/// Equivalent to `re.sub(r"(\w+::)*\((?:unnamed|anonymous)[^)]*\)", "", qt)`.
fn strip_anon_record_parens_and_scopes(qt: &str) -> String {
    let bytes = qt.as_bytes();
    let mut out = String::with_capacity(qt.len());
    let mut i = 0;
    while i < bytes.len() {
        let mut p = i;
        // Skip zero or more `\w+::`
        loop {
            let wstart = p;
            while p < bytes.len() && is_word_byte(bytes[p]) {
                p += 1;
            }
            if p > wstart && bytes[p..].starts_with(b"::") {
                p += 2;
            } else {
                p = wstart;
                break;
            }
        }
        if bytes[p..].starts_with(b"(unnamed") || bytes[p..].starts_with(b"(anonymous") {
            if let Some(close) = qt[p..].find(')') {
                i = p + close + 1;
                continue;
            }
        }
        let ch = qt[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

/// Equivalent to:
/// `re.sub(r"\b(struct|union|enum)\s+\w+::\((?:unnamed|anonymous)[^)]*\)", " ", q)`
/// followed by `re.sub(r"\((?:unnamed|anonymous)[^)]*\)", " ", q)`.
fn strip_scoped_and_bare_anon_parens(q: &str) -> String {
    let mut tmp = String::with_capacity(q.len());
    let bytes = q.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let kw_len = if q[i..].starts_with("struct") && (i == 0 || !is_word_byte(bytes[i - 1])) {
            Some(6)
        } else if q[i..].starts_with("union") && (i == 0 || !is_word_byte(bytes[i - 1])) {
            Some(5)
        } else if q[i..].starts_with("enum") && (i == 0 || !is_word_byte(bytes[i - 1])) {
            Some(4)
        } else {
            None
        };
        if let Some(kl) = kw_len {
            let mut p = i + kl;
            if p < bytes.len() && bytes[p].is_ascii_whitespace() {
                while p < bytes.len() && bytes[p].is_ascii_whitespace() {
                    p += 1;
                }
                let wstart = p;
                while p < bytes.len() && is_word_byte(bytes[p]) {
                    p += 1;
                }
                if p > wstart
                    && (q[p..].starts_with("::(unnamed") || q[p..].starts_with("::(anonymous"))
                {
                    if let Some(close) = q[p..].find(')') {
                        tmp.push(' ');
                        i = p + close + 1;
                        continue;
                    }
                }
            }
        }
        let ch = q[i..].chars().next().unwrap();
        tmp.push(ch);
        i += ch.len_utf8();
    }

    let mut out = String::with_capacity(tmp.len());
    let tb = tmp.as_bytes();
    let mut j = 0;
    while j < tb.len() {
        if tmp[j..].starts_with("(unnamed") || tmp[j..].starts_with("(anonymous") {
            if let Some(close) = tmp[j..].find(')') {
                out.push(' ');
                j += close + 1;
                continue;
            }
        }
        let ch = tmp[j..].chars().next().unwrap();
        out.push(ch);
        j += ch.len_utf8();
    }
    out
}

fn find_tag_refs(q: &str) -> Vec<(&str, &str)> {
    let mut out = Vec::new();
    let bytes = q.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let tag = if q[i..].starts_with("struct") && (i == 0 || !is_word_byte(bytes[i - 1])) {
            Some("struct")
        } else if q[i..].starts_with("union") && (i == 0 || !is_word_byte(bytes[i - 1])) {
            Some("union")
        } else if q[i..].starts_with("enum") && (i == 0 || !is_word_byte(bytes[i - 1])) {
            Some("enum")
        } else {
            None
        };
        if let Some(t) = tag {
            let mut p = i + t.len();
            if p < bytes.len() && bytes[p].is_ascii_whitespace() {
                while p < bytes.len() && bytes[p].is_ascii_whitespace() {
                    p += 1;
                }
                let nstart = p;
                while p < bytes.len() && is_word_byte(bytes[p]) {
                    p += 1;
                }
                if p > nstart {
                    out.push((t, &q[nstart..p]));
                    i = p;
                    continue;
                }
            }
        }
        i += 1;
    }
    out
}

fn strip_tag_refs(q: &str) -> String {
    let mut out = String::with_capacity(q.len());
    let bytes = q.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let kw_len = if q[i..].starts_with("struct") && (i == 0 || !is_word_byte(bytes[i - 1])) {
            Some(6)
        } else if q[i..].starts_with("union") && (i == 0 || !is_word_byte(bytes[i - 1])) {
            Some(5)
        } else if q[i..].starts_with("enum") && (i == 0 || !is_word_byte(bytes[i - 1])) {
            Some(4)
        } else {
            None
        };
        if let Some(kl) = kw_len {
            let mut p = i + kl;
            if p < bytes.len() && bytes[p].is_ascii_whitespace() {
                while p < bytes.len() && bytes[p].is_ascii_whitespace() {
                    p += 1;
                }
                let nstart = p;
                while p < bytes.len() && is_word_byte(bytes[p]) {
                    p += 1;
                }
                if p > nstart {
                    out.push(' ');
                    i = p;
                    continue;
                }
            }
        }
        let ch = q[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

fn find_identifiers(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if is_ident_start(bytes[i]) {
            let start = i;
            i += 1;
            while i < bytes.len() && is_word_byte(bytes[i]) {
                i += 1;
            }
            out.push(&s[start..i]);
        } else {
            i += 1;
        }
    }
    out
}

fn find_unnamed_struct_loc(qt: &str) -> Option<&str> {
    let pfx = "struct (unnamed struct at ";
    let idx = qt.find(pfx)?;
    let rest = &qt[idx + pfx.len()..];
    let close = rest.find(')')?;
    Some(&rest[..close])
}

/// Match `struct\s*\{([^{}]*)\}\s*(__attribute__\s*\(\(\s*_*packed_*\s*\)\))?\s*\*\s*\)`
/// in preprocessed text.
fn parse_cast_struct_defs(pre: &str) -> Vec<(Vec<(String, String)>, bool)> {
    let mut seen: HashSet<(Vec<(String, String)>, bool)> = HashSet::new();
    let bytes = pre.as_bytes();
    let mut i = 0;
    while let Some(rel) = pre[i..].find("struct") {
        let pos = i + rel;
        let mut p = pos + 6;
        while p < bytes.len() && bytes[p].is_ascii_whitespace() {
            p += 1;
        }
        if bytes.get(p) != Some(&b'{') {
            i = pos + 6;
            continue;
        }
        let body_start = p + 1;
        p = body_start;
        let mut valid_body = true;
        while p < bytes.len() && bytes[p] != b'}' {
            if bytes[p] == b'{' {
                valid_body = false;
                break;
            }
            p += 1;
        }
        if !valid_body || p >= bytes.len() {
            i = body_start;
            continue;
        }
        let body = &pre[body_start..p];
        p += 1;
        while p < bytes.len() && bytes[p].is_ascii_whitespace() {
            p += 1;
        }
        let mut packed = false;
        if pre[p..].starts_with("__attribute__") {
            let mut ap = p + "__attribute__".len();
            while ap < bytes.len() && bytes[ap].is_ascii_whitespace() {
                ap += 1;
            }
            if pre[ap..].starts_with("((") {
                ap += 2;
                while ap < bytes.len() && bytes[ap].is_ascii_whitespace() {
                    ap += 1;
                }
                let pstart = ap;
                while ap < bytes.len() && bytes[ap] == b'_' {
                    ap += 1;
                }
                if pre[ap..].starts_with("packed") {
                    ap += 6;
                    while ap < bytes.len() && bytes[ap] == b'_' {
                        ap += 1;
                    }
                    let _ = pstart;
                    while ap < bytes.len() && bytes[ap].is_ascii_whitespace() {
                        ap += 1;
                    }
                    if pre[ap..].starts_with("))") {
                        packed = true;
                        p = ap + 2;
                        while p < bytes.len() && bytes[p].is_ascii_whitespace() {
                            p += 1;
                        }
                    }
                }
            }
        }
        if bytes.get(p) == Some(&b'*') {
            p += 1;
            while p < bytes.len() && bytes[p].is_ascii_whitespace() {
                p += 1;
            }
            if bytes.get(p) == Some(&b')') {
                let mut fields = Vec::new();
                for f in body.split(';') {
                    let norm = collapse_ws(f);
                    if let Some((ft, fnm)) = split_simple_field(&norm) {
                        fields.push((ft.to_string(), fnm.to_string()));
                    }
                }
                seen.insert((fields, packed));
                i = p + 1;
                continue;
            }
        }
        i = pos + 6;
    }
    seen.into_iter().collect()
}

/// Match `^([\w ]+?)\s*(\w+)$`.
fn split_simple_field(norm: &str) -> Option<(&str, &str)> {
    if norm.is_empty()
        || !norm
            .bytes()
            .all(|b| is_word_byte(b) || b == b' ')
    {
        return None;
    }
    let idx = norm.rfind(' ')?;
    let lhs = norm[..idx].trim_end();
    let rhs = &norm[idx + 1..];
    if lhs.is_empty() || rhs.is_empty() || !rhs.bytes().all(is_word_byte) {
        return None;
    }
    Some((lhs, rhs))
}

/// Match `\(\s*\*[^)]*\)\s*\[`.
fn has_ptr_to_array_syntax(q: &str) -> bool {
    let bytes = q.as_bytes();
    for i in 0..bytes.len() {
        if bytes[i] != b'(' {
            continue;
        }
        let mut p = i + 1;
        while p < bytes.len() && bytes[p].is_ascii_whitespace() {
            p += 1;
        }
        if bytes.get(p) != Some(&b'*') {
            continue;
        }
        while p < bytes.len() && bytes[p] != b')' {
            p += 1;
        }
        if p >= bytes.len() {
            break;
        }
        p += 1;
        while p < bytes.len() && bytes[p].is_ascii_whitespace() {
            p += 1;
        }
        if bytes.get(p) == Some(&b'[') {
            return true;
        }
    }
    false
}

/// Match `\s*(?:__asm__|__asm|asm)\s*(?:volatile|__volatile__)?\s*\((.*)\)\s*$` (dotall).
fn extract_gcc_asm_body(text: &str) -> Option<&str> {
    let s = text.trim();
    let rest = s
        .strip_prefix("__asm__")
        .or_else(|| s.strip_prefix("__asm"))
        .or_else(|| s.strip_prefix("asm"))?;
    let rest = rest.trim_start();
    let rest = rest
        .strip_prefix("__volatile__")
        .or_else(|| rest.strip_prefix("volatile"))
        .unwrap_or(rest)
        .trim_start();
    let rest = rest.strip_prefix('(')?;
    rest.strip_suffix(')')
}

fn strip_c_block_comments(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut i = 0;
    while i < s.len() {
        if s[i..].starts_with("/*") {
            if let Some(end) = s[i + 2..].find("*/") {
                out.push(' ');
                i += 2 + end + 2;
                continue;
            }
        }
        let ch = s[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

fn extract_c_string_literals(s: &str) -> Vec<&str> {
    let bytes = s.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'"' {
            let start = i;
            i += 1;
            while i < bytes.len() && bytes[i] != b'"' {
                i += if bytes[i] == b'\\' { 2 } else { 1 };
            }
            if i < bytes.len() {
                i += 1;
                out.push(&s[start..i]);
            }
        } else {
            i += 1;
        }
    }
    out
}

fn extract_leading_c_string_literal(s: &str) -> Option<&str> {
    let s = s.trim_start();
    if !s.starts_with('"') {
        return None;
    }
    let bytes = s.as_bytes();
    let mut i = 1;
    while i < bytes.len() && bytes[i] != b'"' {
        i += if bytes[i] == b'\\' { 2 } else { 1 };
    }
    if i < bytes.len() && bytes[i] == b'"' {
        Some(&s[..i + 1])
    } else {
        None
    }
}

/// Match `=\s*\(?-` in an enum item string.
fn has_eq_neg(s: &str) -> bool {
    let Some(eq) = s.find('=') else {
        return false;
    };
    let rest = s[eq + 1..].trim_start();
    let rest = rest.strip_prefix('(').unwrap_or(rest);
    rest.starts_with('-')
}

/// Match `((?:(?:const|volatile)\s+)*)(.*)$`.
fn split_leading_cv_quals(s: &str) -> (&str, &str) {
    let mut pos = 0;
    let bytes = s.as_bytes();
    loop {
        let rest = &s[pos..];
        let next = if let Some(after) = rest.strip_prefix("const") {
            if !after.is_empty() && after.as_bytes()[0].is_ascii_whitespace() {
                Some(5)
            } else {
                None
            }
        } else if let Some(after) = rest.strip_prefix("volatile") {
            if !after.is_empty() && after.as_bytes()[0].is_ascii_whitespace() {
                Some(8)
            } else {
                None
            }
        } else {
            None
        };
        if let Some(n) = next {
            pos += n;
            while pos < bytes.len() && bytes[pos].is_ascii_whitespace() {
                pos += 1;
            }
        } else {
            break;
        }
    }
    (&s[..pos], &s[pos..])
}

/// Match `^(.*?)\(\*\(` -> `(prefix, index_after_open_paren)`.
fn match_fn_returning_fn_ptr(q: &str) -> Option<(&str, usize)> {
    let idx = q.find("(*(")?;
    Some((&q[..idx], idx + 3))
}

/// Match `^(.*?)\(\s*(\*+)\s*(\(.*\))\)((?: __attribute__\(\(\w+\)\))*)$`.
fn strip_redundant_fn_decl_parens(q: &str) -> Option<String> {
    let (core, trailing_attrs) = split_trailing_word_attrs(q);
    if !core.ends_with(')') {
        return None;
    }
    let bytes = core.as_bytes();
    let inner_end = bytes.len() - 1;
    for i in 0..inner_end {
        if bytes[i] != b'(' {
            continue;
        }
        let mut p = i + 1;
        while p < inner_end && bytes[p].is_ascii_whitespace() {
            p += 1;
        }
        let sstart = p;
        while p < inner_end && bytes[p] == b'*' {
            p += 1;
        }
        if p == sstart {
            continue;
        }
        let send = p;
        while p < inner_end && bytes[p].is_ascii_whitespace() {
            p += 1;
        }
        if p < inner_end && bytes[p] == b'(' && bytes[inner_end - 1] == b')' {
            let prefix = core[..i].trim_end();
            let stars = &core[sstart..send];
            let params = &core[p..inner_end];
            return Some(format!("{prefix} {stars}{params}{trailing_attrs}"));
        }
    }
    None
}

fn split_trailing_word_attrs(q: &str) -> (&str, &str) {
    let mut end = q.len();
    loop {
        let slice = &q[..end];
        if !slice.ends_with("))") {
            break;
        }
        let Some(idx) = slice.rfind(" __attribute__((") else {
            break;
        };
        let word = &slice[idx + " __attribute__((".len()..slice.len() - 2];
        if !word.is_empty() && word.bytes().all(is_word_byte) {
            end = idx;
        } else {
            break;
        }
    }
    (&q[..end], &q[end..])
}

/// Match `\(\)(?: __attribute__\(\(.*\)\))?$`.
fn ends_with_empty_parens_opt_attr(q: &str) -> bool {
    if q.ends_with("()") {
        return true;
    }
    if let Some(idx) = q.rfind(" __attribute__((") {
        if q.ends_with("))") && q[..idx].ends_with("()") {
            return true;
        }
    }
    false
}
