//! Canonical `static inline` header deduplicator and compact dedup-plan emitter.
//!
//! Uses streaming batch-parallel parsing + deduplication (`parse_and_deduplicate_library`),
//! compact 12-byte occurrence records, and delta-only per-TU declaration overrides so even
//! OpenSSL's 1,078 TUs / 584,591 raw `c_fn` copies analyze in ~100–200 MB RAM and <1s.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::path::{Path, PathBuf};

use super::json::{to_pretty_string, JsonValue};
use super::parser::{
    format_hash_hex, parse_files_parallel, tokenize, DefineConst, DiscoveredFile, GlobalDecl,
    MacroDecl, ParsedFn, ParsedUnit, StructDecl, TokKind,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DedupKind {
    UniqueCoreC,
    SharedHeaderInline,
    SharedDuplicate,
}

impl DedupKind {
    pub fn as_str(self) -> &'static str {
        match self {
            DedupKind::UniqueCoreC => "unique_core_c",
            DedupKind::SharedHeaderInline => "shared_header_inline",
            DedupKind::SharedDuplicate => "shared_duplicate",
        }
    }
}

/// Compact 12-byte occurrence reference into `DedupLibrary::tu_summaries`.
#[derive(Debug, Clone, Copy)]
pub struct FnOccurrence {
    pub tu_idx: u32,
    pub start_line: u32,
    pub end_line: u32,
}

#[derive(Debug, Clone)]
pub struct CanonicalFn {
    pub id: usize,
    pub canonical_name: String,
    pub rep: ParsedFn,
    pub rep_tu_idx: usize,
    pub kind: DedupKind,
    pub has_name_collision: bool,
    pub occurrences: Vec<FnOccurrence>,
}

#[derive(Debug, Clone)]
pub struct NameCollisionVariant {
    pub canonical_id: usize,
    pub canonical_name: String,
    pub rep_tu: String,
    pub rep_file: String,
    pub body_hash_hex: String,
    pub normalized_sig: String,
    pub occurrence_count: usize,
    pub is_static: bool,
    pub is_inline: bool,
}

#[derive(Debug, Clone)]
pub struct NameCollision {
    pub name: String,
    pub variants: Vec<NameCollisionVariant>,
}

#[derive(Debug, Clone)]
pub struct TuSummary {
    pub file: PathBuf,
    pub tu_name: String,
    pub source_c_path: String,
    pub namespace: String,
    pub is_header: bool,
}

/// Library-scoped and delta TU-scoped declaration metadata for accurate C99 scoping at low RAM.
#[derive(Debug, Clone, Default)]
pub struct LibraryDecls {
    pub static_aliases: BTreeSet<String>,
    pub link_aliases: BTreeSet<String>,
    /// Transitive pointer typedefs across headers + library.
    pub ptr_typedefs: BTreeSet<String>,
    /// All typedef names (including non-pointer typedefs).
    pub all_typedef_names: BTreeSet<String>,
    /// Typedef alias -> target string (shared baseline).
    pub typedef_targets: HashMap<String, String>,
    /// Header & non-static globals: name -> GlobalDecl.
    pub shared_globals: HashMap<String, GlobalDecl>,
    /// TU-scoped static globals: tu_idx -> (name -> GlobalDecl).
    pub tu_static_globals: Vec<HashMap<String, GlobalDecl>>,
    /// Delta per-TU typedef targets (only entries differing from `typedef_targets`).
    pub tu_typedef_overrides: Vec<HashMap<String, String>>,
    /// Delta per-TU struct/union declarations (only entries differing from `shared_structs`).
    pub tu_struct_overrides: Vec<HashMap<String, StructDecl>>,
    /// Shared library structs/unions (tag & aliases -> StructDecl).
    pub shared_structs: HashMap<String, StructDecl>,
    /// Enum constant values: name -> i64.
    pub enum_consts: HashMap<String, i64>,
    /// Enum tag/alias -> is_unsigned.
    pub enum_types: HashMap<String, bool>,
    /// `c_define_const` / zero-arg string & int constants.
    pub define_consts: HashMap<String, DefineConst>,
    /// Macro definitions: name -> rhs.
    pub macros: HashMap<String, String>,
    /// All bitfield field names known in the library.
    pub bitfield_names: BTreeSet<String>,
}

impl LibraryDecls {
    pub fn lookup_global_for_tu(&self, tu_idx: usize, name: &str) -> Option<&GlobalDecl> {
        if let Some(tu_globs) = self.tu_static_globals.get(tu_idx) {
            if let Some(g) = tu_globs.get(name) {
                return Some(g);
            }
        }
        self.shared_globals.get(name)
    }

    pub fn lookup_struct_for_tu(&self, tu_idx: usize, tag_or_alias: &str) -> Option<&StructDecl> {
        if let Some(ts) = self.tu_struct_overrides.get(tu_idx) {
            if let Some(s) = ts.get(tag_or_alias) {
                return Some(s);
            }
        }
        self.shared_structs.get(tag_or_alias)
    }

    pub fn lookup_typedef_for_tu(&self, tu_idx: usize, alias: &str) -> Option<&str> {
        if let Some(tt) = self.tu_typedef_overrides.get(tu_idx) {
            if let Some(v) = tt.get(alias) {
                return Some(v.as_str());
            }
        }
        self.typedef_targets.get(alias).map(String::as_str)
    }
}

#[derive(Debug, Clone)]
pub struct DedupLibrary {
    pub library: String,
    pub tu_count: usize,
    pub header_count: usize,
    pub proto_count: usize,
    pub structs_with_bitfields: usize,
    pub structs_with_nested_agg: usize,
    pub define_const_int_count: usize,
    pub raw_fn_instances: usize,
    pub tu_summaries: Vec<TuSummary>,
    pub decls: LibraryDecls,
    pub canonical_fns: Vec<CanonicalFn>,
    pub name_collisions: Vec<NameCollision>,
    /// `(tu_idx, fn_name) -> canonical_id` for accurate TU-local static call resolution.
    pub tu_fn_lookup: HashMap<(usize, String), usize>,
    /// `fn_name -> canonical_id` for external (non-static) linkage resolution.
    pub extern_fn_lookup: HashMap<String, usize>,
    /// `fn_name -> all canonical_ids` (fallback lookup).
    pub all_fn_lookup: HashMap<String, Vec<usize>>,
}

impl DedupLibrary {
    pub fn unique_count(&self) -> usize {
        self.canonical_fns.len()
    }

    pub fn shared_inline_unique(&self) -> usize {
        self.canonical_fns
            .iter()
            .filter(|f| f.kind == DedupKind::SharedHeaderInline)
            .count()
    }

    pub fn shared_inline_raw_copies(&self) -> usize {
        self.canonical_fns
            .iter()
            .filter(|f| f.kind == DedupKind::SharedHeaderInline)
            .map(|f| f.occurrences.len())
            .sum()
    }

    pub fn shared_all_unique(&self) -> usize {
        self.canonical_fns
            .iter()
            .filter(|f| f.occurrences.len() >= 2)
            .count()
    }

    pub fn shared_all_raw_copies(&self) -> usize {
        self.canonical_fns
            .iter()
            .filter(|f| f.occurrences.len() >= 2)
            .map(|f| f.occurrences.len())
            .sum()
    }

    pub fn unique_core_c_count(&self) -> usize {
        self.canonical_fns
            .iter()
            .filter(|f| f.kind == DedupKind::UniqueCoreC)
            .count()
    }

    pub fn non_inline_unique_count(&self) -> usize {
        self.canonical_fns
            .iter()
            .filter(|f| !f.rep.is_inline)
            .count()
    }

    pub fn bloat_factor(&self) -> f64 {
        if self.canonical_fns.is_empty() {
            1.0
        } else {
            self.raw_fn_instances as f64 / self.canonical_fns.len() as f64
        }
    }

    pub fn saved_copies(&self) -> usize {
        self.raw_fn_instances.saturating_sub(self.canonical_fns.len())
    }
}

fn compute_ptr_typedef_closure(
    initial_ptrs: &BTreeSet<String>,
    targets: &HashMap<String, String>,
) -> BTreeSet<String> {
    let mut ptrs = initial_ptrs.clone();
    let mut changed = true;
    while changed {
        changed = false;
        for (alias, rhs) in targets {
            if ptrs.contains(alias) {
                continue;
            }
            if rhs.contains('*') {
                ptrs.insert(alias.clone());
                changed = true;
                continue;
            }
            let toks = tokenize(rhs);
            let mut prev_tag = false;
            for t in &toks {
                if t.kind == TokKind::Ident {
                    let word = t.text(rhs);
                    if matches!(word, "struct" | "union" | "enum") {
                        prev_tag = true;
                        continue;
                    }
                    if !prev_tag && ptrs.contains(word) {
                        ptrs.insert(alias.clone());
                        changed = true;
                        break;
                    }
                }
                prev_tag = false;
            }
        }
    }
    ptrs
}

fn link_struct_typedef_aliases(
    structs: &mut HashMap<String, StructDecl>,
    typedef_targets: &HashMap<String, String>,
) {
    let entries: Vec<(String, String)> = typedef_targets
        .iter()
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    for (alias, target) in entries {
        let trimmed = target.trim();
        let tag_opt = trimmed
            .strip_prefix("struct ")
            .or_else(|| trimmed.strip_prefix("union "))
            .map(str::trim);
        if let Some(tag) = tag_opt {
            if !tag.contains(' ') && !tag.contains('*') {
                if let Some(mut si) = structs.get(tag).cloned() {
                    if !si.aliases.contains(&alias) {
                        si.aliases.push(alias.clone());
                    }
                    structs.insert(tag.to_string(), si.clone());
                    structs.insert(alias, si);
                }
            }
        }
    }
}

fn apply_library_metadata_to_fn(
    f: &mut ParsedFn,
    static_aliases: &BTreeSet<String>,
    link_aliases: &BTreeSet<String>,
    ptr_typedefs: &BTreeSet<String>,
) {
    let mut changed_sig = false;
    let ret_toks = tokenize(&f.ret_type);
    let mut new_ret = Vec::with_capacity(ret_toks.len());
    for t in &ret_toks {
        if t.kind == TokKind::Ident {
            let s = t.text(&f.ret_type);
            if static_aliases.contains(s) || link_aliases.contains(s) {
                if !f.qualifiers.iter().any(|q| q == s) {
                    f.qualifiers.push(s.to_string());
                }
                if static_aliases.contains(s) {
                    f.is_static = true;
                }
                changed_sig = true;
                continue;
            }
        }
        new_ret.push(t.text(&f.ret_type));
    }
    if changed_sig && !new_ret.is_empty() {
        f.ret_type = new_ret.join(" ");
        let param_sigs: Vec<&str> = f.params.iter().map(|p| p.raw.as_str()).collect();
        f.normalized_sig = format!("{} ( {} )", f.ret_type, param_sigs.join(" , "));
    }

    for p in &mut f.params {
        if p.is_ptr {
            continue;
        }
        let ptoks = tokenize(&p.type_str);
        let mut prev_tag = false;
        for t in &ptoks {
            if t.kind == TokKind::Ident {
                let w = t.text(&p.type_str);
                if matches!(w, "struct" | "union" | "enum") {
                    prev_tag = true;
                    continue;
                }
                if !prev_tag && ptr_typedefs.contains(w) {
                    p.is_ptr = true;
                    break;
                }
            }
            prev_tag = false;
        }
    }
}

/// Incremental streaming deduplicator that folds `ParsedUnit`s one at a time and immediately drops
/// duplicate bodies and redundant struct/typedef definitions.
struct DedupBuilder {
    library: String,
    tu_count: usize,
    header_count: usize,
    proto_count: usize,
    structs_with_bitfields: usize,
    structs_with_nested_agg: usize,
    define_const_int_count: usize,
    raw_fn_instances: usize,
    tu_summaries: Vec<TuSummary>,
    decls: LibraryDecls,
    init_ptrs: BTreeSet<String>,
    key_to_canon: HashMap<(String, String, u64), usize>,
    canonical_fns: Vec<CanonicalFn>,
    tu_fn_lookup: HashMap<(usize, String), usize>,
}

impl DedupBuilder {
    fn new(library: String) -> Self {
        let mut decls = LibraryDecls::default();
        decls.static_aliases.insert("static".to_string());
        Self {
            library,
            tu_count: 0,
            header_count: 0,
            proto_count: 0,
            structs_with_bitfields: 0,
            structs_with_nested_agg: 0,
            define_const_int_count: 0,
            raw_fn_instances: 0,
            tu_summaries: Vec::new(),
            decls,
            init_ptrs: BTreeSet::new(),
            key_to_canon: HashMap::new(),
            canonical_fns: Vec::new(),
            tu_fn_lookup: HashMap::new(),
        }
    }

    fn ingest_unit(&mut self, mut u: ParsedUnit) {
        let tu_idx = self.tu_summaries.len();
        self.proto_count += u.proto_count;
        self.tu_summaries.push(TuSummary {
            file: u.path.clone(),
            tu_name: u.tu_name.clone(),
            source_c_path: u.source_c_path.clone(),
            namespace: u.namespace.clone(),
            is_header: u.is_header,
        });
        if u.is_header {
            self.header_count += 1;
        } else {
            self.tu_count += 1;
        }

        for sa in u.static_aliases {
            self.decls.static_aliases.insert(sa);
        }
        for (la, _) in u.link_aliases {
            self.decls.link_aliases.insert(la);
        }
        for dc in u.define_consts {
            if dc.int_val.is_some() {
                self.define_const_int_count += 1;
            }
            self.decls.define_consts.insert(dc.name.clone(), dc);
        }
        for MacroDecl { name, rhs } in u.macros {
            self.decls.macros.insert(name, rhs);
        }
        for en in u.enums {
            for (ename, eval) in en.items {
                self.decls.enum_consts.insert(ename, eval);
            }
            if let Some(tag) = en.tag {
                self.decls.enum_types.insert(tag, en.is_unsigned);
            }
            if let Some(alias) = en.alias {
                self.decls.enum_types.insert(alias, en.is_unsigned);
            }
        }

        let mut td_override = HashMap::new();
        for td in u.typedefs {
            self.decls.all_typedef_names.insert(td.alias.clone());
            if td.is_ptr {
                self.init_ptrs.insert(td.alias.clone());
            }
            match self.decls.typedef_targets.get(&td.alias) {
                None => {
                    self.decls.typedef_targets.insert(td.alias, td.target);
                }
                Some(existing) if existing != &td.target => {
                    td_override.insert(td.alias, td.target);
                }
                Some(_) => {}
            }
        }
        self.decls.tu_typedef_overrides.push(td_override);

        let mut st_override = HashMap::new();
        for st in u.structs {
            if st.has_bitfield {
                self.structs_with_bitfields += 1;
            }
            if st.has_nested_agg {
                self.structs_with_nested_agg += 1;
            }
            for bf in &st.bitfield_names {
                self.decls.bitfield_names.insert(bf.clone());
            }
            let same_as_shared = self
                .decls
                .shared_structs
                .get(&st.tag)
                .map(|ex| ex.fields.len() == st.fields.len() && ex.is_union == st.is_union)
                .unwrap_or(false);
            if !self.decls.shared_structs.contains_key(&st.tag) {
                for al in &st.aliases {
                    self.decls.shared_structs.insert(al.clone(), st.clone());
                }
                self.decls.shared_structs.insert(st.tag.clone(), st);
            } else if !same_as_shared {
                for al in &st.aliases {
                    st_override.insert(al.clone(), st.clone());
                }
                st_override.insert(st.tag.clone(), st);
            }
        }
        self.decls.tu_struct_overrides.push(st_override);

        let mut tu_stat_g = HashMap::new();
        for g in u.globals {
            if u.is_header || !g.is_static {
                self.decls.shared_globals.insert(g.name.clone(), g);
            } else {
                tu_stat_g.insert(g.name.clone(), g);
            }
        }
        self.decls.tu_static_globals.push(tu_stat_g);

        // Deduplicate functions immediately and drop duplicate bodies!
        let mut seen_in_tu: BTreeSet<String> = BTreeSet::new();
        for mut f in std::mem::take(&mut u.functions) {
            if !seen_in_tu.insert(f.name.clone()) {
                continue;
            }
            apply_library_metadata_to_fn(
                &mut f,
                &self.decls.static_aliases,
                &self.decls.link_aliases,
                &self.init_ptrs,
            );

            self.raw_fn_instances += 1;
            let occ = FnOccurrence {
                tu_idx: tu_idx as u32,
                start_line: f.start_line,
                end_line: f.end_line,
            };

            let key = (f.name.clone(), f.normalized_sig.clone(), f.normalized_body_hash);
            let cid = if let Some(&existing_id) = self.key_to_canon.get(&key) {
                self.canonical_fns[existing_id].occurrences.push(occ);
                existing_id
            } else {
                let new_id = self.canonical_fns.len();
                let cname = f.name.clone();
                self.key_to_canon.insert(key, new_id);
                self.canonical_fns.push(CanonicalFn {
                    id: new_id,
                    canonical_name: cname,
                    rep: f,
                    rep_tu_idx: tu_idx,
                    kind: DedupKind::UniqueCoreC,
                    has_name_collision: false,
                    occurrences: vec![occ],
                });
                new_id
            };
            self.tu_fn_lookup
                .insert((tu_idx, self.canonical_fns[cid].rep.name.clone()), cid);
        }
    }

    fn finalize(mut self) -> DedupLibrary {
        self.decls.ptr_typedefs =
            compute_ptr_typedef_closure(&self.init_ptrs, &self.decls.typedef_targets);
        link_struct_typedef_aliases(&mut self.decls.shared_structs, &self.decls.typedef_targets);

        // Apply final transitive ptr_typedefs & library aliases to all unique canonical functions
        for cf in &mut self.canonical_fns {
            apply_library_metadata_to_fn(
                &mut cf.rep,
                &self.decls.static_aliases,
                &self.decls.link_aliases,
                &self.decls.ptr_typedefs,
            );
        }

        let mut by_name: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        for cf in &mut self.canonical_fns {
            cf.kind = if cf.occurrences.len() >= 2 {
                if cf.rep.is_inline || cf.rep.is_static {
                    DedupKind::SharedHeaderInline
                } else {
                    DedupKind::SharedDuplicate
                }
            } else {
                DedupKind::UniqueCoreC
            };
            by_name.entry(cf.rep.name.clone()).or_default().push(cf.id);
        }

        let mut name_collisions = Vec::new();
        let mut extern_fn_lookup: HashMap<String, usize> = HashMap::new();
        let mut all_fn_lookup: HashMap<String, Vec<usize>> = HashMap::new();

        for (name, ids) in by_name {
            if ids.len() >= 2 {
                let mut variants = Vec::with_capacity(ids.len());
                for (v_idx, &id) in ids.iter().enumerate() {
                    let cf = &mut self.canonical_fns[id];
                    cf.has_name_collision = true;
                    let file_stem = cf
                        .rep
                        .file
                        .file_name()
                        .and_then(|s| s.to_str())
                        .unwrap_or(&cf.rep.tu_name)
                        .trim_end_matches(".c.lean")
                        .trim_end_matches(".lean");
                    cf.canonical_name = format!("{}__{}__v{}", file_stem, cf.rep.name, v_idx);
                    variants.push(NameCollisionVariant {
                        canonical_id: id,
                        canonical_name: cf.canonical_name.clone(),
                        rep_tu: cf.rep.tu_name.clone(),
                        rep_file: cf.rep.file.display().to_string(),
                        body_hash_hex: format_hash_hex(cf.rep.normalized_body_hash),
                        normalized_sig: cf.rep.normalized_sig.clone(),
                        occurrence_count: cf.occurrences.len(),
                        is_static: cf.rep.is_static,
                        is_inline: cf.rep.is_inline,
                    });
                }
                name_collisions.push(NameCollision {
                    name: name.clone(),
                    variants,
                });
            }
            if let Some(&ext_id) = ids.iter().find(|&&id| !self.canonical_fns[id].rep.is_static) {
                extern_fn_lookup.insert(name.clone(), ext_id);
            } else if ids.len() == 1 {
                extern_fn_lookup.insert(name.clone(), ids[0]);
            }
            all_fn_lookup.insert(name, ids);
        }

        DedupLibrary {
            library: self.library,
            tu_count: self.tu_count,
            header_count: self.header_count,
            proto_count: self.proto_count,
            structs_with_bitfields: self.structs_with_bitfields,
            structs_with_nested_agg: self.structs_with_nested_agg,
            define_const_int_count: self.define_const_int_count,
            raw_fn_instances: self.raw_fn_instances,
            tu_summaries: self.tu_summaries,
            decls: self.decls,
            canonical_fns: self.canonical_fns,
            name_collisions,
            tu_fn_lookup: self.tu_fn_lookup,
            extern_fn_lookup,
            all_fn_lookup,
        }
    }
}

/// Deduplicate an in-memory vector of parsed units (headers are automatically processed first).
#[cfg(test)]
pub fn deduplicate_library(library: String, units: Vec<ParsedUnit>) -> DedupLibrary {
    let mut builder = DedupBuilder::new(library);
    let (headers, sources): (Vec<_>, Vec<_>) = units.into_iter().partition(|u| u.is_header);
    for u in headers {
        builder.ingest_unit(u);
    }
    for u in sources {
        builder.ingest_unit(u);
    }
    builder.finalize()
}

/// Stream-parse and deduplicate a library's files in parallel batches of 64, keeping peak RAM low.
pub fn parse_and_deduplicate_library(
    library: String,
    files: &[DiscoveredFile],
    threads: usize,
) -> Result<DedupLibrary, String> {
    let mut builder = DedupBuilder::new(library);
    let mut header_files = Vec::new();
    let mut source_files = Vec::new();
    for f in files {
        let is_h = f
            .path
            .file_name()
            .and_then(|s| s.to_str())
            .map(|s| s.ends_with(".h.lean"))
            .unwrap_or(false);
        if is_h {
            header_files.push(f.clone());
        } else {
            source_files.push(f.clone());
        }
    }

    if !header_files.is_empty() {
        for u in parse_files_parallel(&header_files, threads)? {
            builder.ingest_unit(u);
        }
    }

    const BATCH_SIZE: usize = 64;
    for chunk in source_files.chunks(BATCH_SIZE) {
        let units = parse_files_parallel(chunk, threads)?;
        for u in units {
            builder.ingest_unit(u);
        }
    }

    Ok(builder.finalize())
}

/// Infer a coarse header/prefix cluster for a shared `static inline` function name.
pub fn infer_inline_cluster(fn_name: &str) -> String {
    if fn_name.starts_with("ossl_check_") {
        return "ossl_check_* (safestack.h / crypto.h)".to_string();
    }
    if fn_name.starts_with("sk_") {
        return "sk_* (openssl/safestack.h)".to_string();
    }
    if fn_name.starts_with("lh_") {
        return "lh_* (openssl/lhash.h)".to_string();
    }
    if fn_name.starts_with("OSSL_") || fn_name.starts_with("ossl_") {
        return "ossl_* (internal/crypto headers)".to_string();
    }
    if let Some(pos) = fn_name.find('_') {
        if pos >= 2 {
            return format!("{}_*", &fn_name[..pos]);
        }
    }
    fn_name.to_string()
}

pub fn dedup_library_to_json(lib: &DedupLibrary, top_n: usize) -> JsonValue {
    let mut shared_sorted: Vec<&CanonicalFn> = lib
        .canonical_fns
        .iter()
        .filter(|f| f.occurrences.len() >= 2)
        .collect();
    shared_sorted.sort_by(|a, b| {
        b.occurrences
            .len()
            .cmp(&a.occurrences.len())
            .then_with(|| a.rep.name.cmp(&b.rep.name))
    });

    let mut cluster_stats: BTreeMap<String, (usize, usize)> = BTreeMap::new();
    for cf in &shared_sorted {
        let cl = infer_inline_cluster(&cf.rep.name);
        let e = cluster_stats.entry(cl).or_insert((0, 0));
        e.0 += 1;
        e.1 += cf.occurrences.len();
    }
    let mut clusters_vec: Vec<(String, usize, usize)> = cluster_stats
        .into_iter()
        .map(|(k, (u, r))| (k, u, r))
        .collect();
    clusters_vec.sort_by(|a, b| b.2.cmp(&a.2).then_with(|| a.0.cmp(&b.0)));

    let top_shared_json: Vec<JsonValue> = shared_sorted
        .iter()
        .take(top_n)
        .map(|cf| {
            JsonValue::obj([
                ("name", JsonValue::str(&cf.rep.name)),
                ("canonical_name", JsonValue::str(&cf.canonical_name)),
                ("kind", JsonValue::str(cf.kind.as_str())),
                ("copies", JsonValue::usize(cf.occurrences.len())),
                ("is_static", JsonValue::Bool(cf.rep.is_static)),
                ("is_inline", JsonValue::Bool(cf.rep.is_inline)),
                ("body_hash", JsonValue::str(format_hash_hex(cf.rep.normalized_body_hash))),
                ("signature", JsonValue::str(&cf.rep.normalized_sig)),
            ])
        })
        .collect();

    let top_clusters_json: Vec<JsonValue> = clusters_vec
        .iter()
        .take(top_n)
        .map(|(cl, uniq, raw)| {
            JsonValue::obj([
                ("cluster", JsonValue::str(cl)),
                ("unique_fns", JsonValue::usize(*uniq)),
                ("raw_copies", JsonValue::usize(*raw)),
                ("saved_copies", JsonValue::usize(raw.saturating_sub(*uniq))),
            ])
        })
        .collect();

    let collisions_json: Vec<JsonValue> = lib
        .name_collisions
        .iter()
        .take(top_n)
        .map(|col| {
            JsonValue::obj([
                ("name", JsonValue::str(&col.name)),
                ("variant_count", JsonValue::usize(col.variants.len())),
                (
                    "variants",
                    JsonValue::arr(col.variants.iter().map(|v| {
                        JsonValue::obj([
                            ("canonical_name", JsonValue::str(&v.canonical_name)),
                            ("rep_tu", JsonValue::str(&v.rep_tu)),
                            ("body_hash", JsonValue::str(&v.body_hash_hex)),
                            ("copies", JsonValue::usize(v.occurrence_count)),
                            ("is_static", JsonValue::Bool(v.is_static)),
                            ("is_inline", JsonValue::Bool(v.is_inline)),
                        ])
                    })),
                ),
            ])
        })
        .collect();

    let savings_pct = if lib.raw_fn_instances == 0 {
        0.0
    } else {
        100.0 * lib.saved_copies() as f64 / lib.raw_fn_instances as f64
    };

    JsonValue::obj([
        ("library", JsonValue::str(&lib.library)),
        ("tus", JsonValue::usize(lib.tu_count)),
        ("headers", JsonValue::usize(lib.header_count)),
        ("protos", JsonValue::usize(lib.proto_count)),
        ("structs_with_bitfields", JsonValue::usize(lib.structs_with_bitfields)),
        ("structs_with_nested_agg", JsonValue::usize(lib.structs_with_nested_agg)),
        ("define_const_ints", JsonValue::usize(lib.define_const_int_count)),
        ("raw_fn_instances", JsonValue::usize(lib.raw_fn_instances)),
        ("unique_functions", JsonValue::usize(lib.unique_count())),
        ("unique_core_c", JsonValue::usize(lib.unique_core_c_count())),
        ("non_inline_unique", JsonValue::usize(lib.non_inline_unique_count())),
        ("shared_inline_unique", JsonValue::usize(lib.shared_inline_unique())),
        ("shared_inline_raw_copies", JsonValue::usize(lib.shared_inline_raw_copies())),
        ("shared_all_unique", JsonValue::usize(lib.shared_all_unique())),
        ("shared_all_raw_copies", JsonValue::usize(lib.shared_all_raw_copies())),
        ("name_collision_groups", JsonValue::usize(lib.name_collisions.len())),
        ("bloat_factor", JsonValue::f64_round(lib.bloat_factor(), 2)),
        ("saved_copies", JsonValue::usize(lib.saved_copies())),
        ("savings_pct", JsonValue::f64_round(savings_pct, 2)),
        ("top_clusters", JsonValue::Array(top_clusters_json)),
        ("top_duplicated_functions", JsonValue::Array(top_shared_json)),
        ("name_collisions_sample", JsonValue::Array(collisions_json)),
    ])
}

/// Emit compact canonical dedup plan files (`dedup_plan.json` and `shared_inlines_plan.md`)
/// into `out_dir/<library>/`. Uses normalized `units` table + integer `unit_ids` arrays.
pub fn emit_dedup_plan(lib: &DedupLibrary, out_dir: &Path) -> Result<PathBuf, String> {
    let lib_dir = out_dir.join(&lib.library);
    fs::create_dir_all(&lib_dir)
        .map_err(|e| format!("failed to create dedup plan dir {}: {}", lib_dir.display(), e))?;

    let mut shared: Vec<&CanonicalFn> = lib
        .canonical_fns
        .iter()
        .filter(|f| f.occurrences.len() >= 2)
        .collect();
    shared.sort_by(|a, b| {
        b.occurrences
            .len()
            .cmp(&a.occurrences.len())
            .then_with(|| a.rep.name.cmp(&b.rep.name))
    });

    let shared_json: Vec<JsonValue> = shared
        .iter()
        .map(|cf| {
            let line_span = cf
                .occurrences
                .first()
                .map(|o| (o.start_line, o.end_line))
                .unwrap_or((0, 0));
            JsonValue::obj([
                ("canonical_id", JsonValue::usize(cf.id)),
                ("name", JsonValue::str(&cf.rep.name)),
                ("canonical_name", JsonValue::str(&cf.canonical_name)),
                ("kind", JsonValue::str(cf.kind.as_str())),
                ("cluster", JsonValue::str(infer_inline_cluster(&cf.rep.name))),
                ("body_hash", JsonValue::str(format_hash_hex(cf.rep.normalized_body_hash))),
                ("signature", JsonValue::str(&cf.rep.normalized_sig)),
                ("copy_count", JsonValue::usize(cf.occurrences.len())),
                ("rep_unit_id", JsonValue::usize(cf.rep_tu_idx)),
                ("rep_start_line", JsonValue::UInt(line_span.0 as u64)),
                ("rep_end_line", JsonValue::UInt(line_span.1 as u64)),
                (
                    "unit_ids",
                    JsonValue::arr(
                        cf.occurrences
                            .iter()
                            .map(|o| JsonValue::UInt(o.tu_idx as u64)),
                    ),
                ),
            ])
        })
        .collect();

    let collisions_full: Vec<JsonValue> = lib
        .name_collisions
        .iter()
        .map(|col| {
            JsonValue::obj([
                ("name", JsonValue::str(&col.name)),
                (
                    "variants",
                    JsonValue::arr(col.variants.iter().map(|v| {
                        JsonValue::obj([
                            ("canonical_id", JsonValue::usize(v.canonical_id)),
                            ("canonical_name", JsonValue::str(&v.canonical_name)),
                            ("rep_tu", JsonValue::str(&v.rep_tu)),
                            ("rep_file", JsonValue::str(&v.rep_file)),
                            ("body_hash", JsonValue::str(&v.body_hash_hex)),
                            ("signature", JsonValue::str(&v.normalized_sig)),
                            ("copies", JsonValue::usize(v.occurrence_count)),
                            ("is_static", JsonValue::Bool(v.is_static)),
                            ("is_inline", JsonValue::Bool(v.is_inline)),
                        ])
                    })),
                ),
            ])
        })
        .collect();

    let plan_obj = JsonValue::obj([
        ("summary", dedup_library_to_json(lib, 25)),
        (
            "units",
            JsonValue::arr(lib.tu_summaries.iter().enumerate().map(|(uid, t)| {
                JsonValue::obj([
                    ("id", JsonValue::usize(uid)),
                    ("file", JsonValue::str(t.file.display().to_string())),
                    ("tu_name", JsonValue::str(&t.tu_name)),
                    ("source_c_path", JsonValue::str(&t.source_c_path)),
                    ("namespace", JsonValue::str(&t.namespace)),
                    ("is_header", JsonValue::Bool(t.is_header)),
                ])
            })),
        ),
        ("shared_inlines", JsonValue::Array(shared_json)),
        ("name_collisions", JsonValue::Array(collisions_full)),
    ]);

    let plan_path = lib_dir.join("dedup_plan.json");
    fs::write(&plan_path, to_pretty_string(&plan_obj))
        .map_err(|e| format!("failed to write {}: {}", plan_path.display(), e))?;

    let mut md = String::new();
    md.push_str(&format!("# Canonical Header Deduplication Plan — `{}`\n\n", lib.library));
    md.push_str(&format!(
        "- **TUs scanned**: {}\n- **Raw `c_fn` instances**: {}\n- **Unique canonical functions**: {}\n- **Shared header `static inline` unique / raw copies**: {} / {}\n- **Unique core `.c` (non-duplicated)**: {} (non-inline: {})\n- **Distinct-body name collisions**: {}\n- **Bloat factor**: {:.2}x (saves {} duplicate copies)\n\n",
        lib.tu_count,
        lib.raw_fn_instances,
        lib.unique_count(),
        lib.shared_inline_unique(),
        lib.shared_inline_raw_copies(),
        lib.unique_core_c_count(),
        lib.non_inline_unique_count(),
        lib.name_collisions.len(),
        lib.bloat_factor(),
        lib.saved_copies(),
    ));
    md.push_str("## Top Shared Header Inline Functions to Hoist\n\n");
    md.push_str("| Function | Copies | Kind | Hash | Cluster |\n|---|---:|---|---|---|\n");
    for cf in shared.iter().take(40) {
        md.push_str(&format!(
            "| `{}` | {} | `{}` | `{}` | `{}` |\n",
            cf.rep.name,
            cf.occurrences.len(),
            cf.kind.as_str(),
            &format_hash_hex(cf.rep.normalized_body_hash)[..12],
            infer_inline_cluster(&cf.rep.name),
        ));
    }
    let md_path = lib_dir.join("shared_inlines_plan.md");
    fs::write(&md_path, md)
        .map_err(|e| format!("failed to write {}: {}", md_path.display(), e))?;

    Ok(plan_path)
}
