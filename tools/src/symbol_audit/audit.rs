//! Core audit logic combining ELF symbol tables, Lean contracts, Machine/Libc.lean,
//! and the audited `symbol_exclusions.json` manifest.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::SystemTime;

use super::elf::{run_readelf_syms, ElfSymbolTable};
use super::json::{self, JsonValue};
use super::lean::{analyze_lean_project, LakefileConfig};

#[derive(Debug, Clone, Default)]
pub struct ProjectExclusions {
    pub excluded_exports: BTreeMap<String, String>,
    pub deferred_imports: BTreeMap<String, String>,
    pub invalid_exclusions: Vec<String>,
    pub runtime_imports: BTreeSet<String>,
}

#[derive(Debug, Clone, Default)]
pub struct ExclusionsManifest {
    root: BTreeMap<String, JsonValue>,
}

impl ExclusionsManifest {
    pub fn load(path: &Path) -> Result<Self, String> {
        if !path.is_file() {
            return Ok(Self::default());
        }
        let raw = fs::read_to_string(path)
            .map_err(|e| format!("failed to read {}: {}", path.display(), e))?;
        Self::parse_str(&raw).map_err(|e| format!("invalid exclusions manifest {}: {}", path.display(), e))
    }

    pub fn parse_str(raw: &str) -> Result<Self, String> {
        let val = json::parse(raw)?;
        let obj = val
            .as_object()
            .ok_or_else(|| "exclusions manifest root must be a JSON object".to_string())?;
        Ok(Self { root: obj.clone() })
    }

    pub fn for_project(&self, project: Option<&str>) -> ProjectExclusions {
        let mut cfg = ProjectExclusions::default();

        if let Some(default_obj) = self.root.get("_default").and_then(JsonValue::as_object) {
            if let Some(arr) = default_obj.get("runtime_imports").and_then(JsonValue::as_array) {
                for item in arr {
                    if let Some(s) = item.as_str() {
                        let trimmed = s.trim();
                        if !trimmed.is_empty() {
                            cfg.runtime_imports.insert(trimmed.to_string());
                        }
                    }
                }
            }
        }

        let Some(proj) = project else {
            return cfg;
        };

        let entry = self.root.get(proj).or_else(|| {
            self.root
                .iter()
                .find(|(k, _)| k.eq_ignore_ascii_case(proj))
                .map(|(_, v)| v)
        });
        let Some(obj) = entry.and_then(JsonValue::as_object) else {
            return cfg;
        };

        if let Some(excl_map) = obj.get("excluded_exports").and_then(JsonValue::as_object) {
            for (sym, reason_val) in excl_map {
                match reason_val.as_str().map(str::trim) {
                    Some(reason) if !reason.is_empty() => {
                        cfg.excluded_exports.insert(sym.clone(), reason.to_string());
                    }
                    _ => {
                        cfg.invalid_exclusions.push(sym.clone());
                    }
                }
            }
            cfg.invalid_exclusions.sort();
        }

        if let Some(def_map) = obj.get("deferred_imports").and_then(JsonValue::as_object) {
            for (sym, reason_val) in def_map {
                match reason_val.as_str().map(str::trim) {
                    Some(reason) if !reason.is_empty() => {
                        cfg.deferred_imports.insert(sym.clone(), reason.to_string());
                    }
                    _ => {
                        cfg.invalid_exclusions.push(format!("deferred_import:{}", sym));
                    }
                }
            }
            cfg.invalid_exclusions.sort();
        }

        if let Some(arr) = obj.get("runtime_imports").and_then(JsonValue::as_array) {
            for item in arr {
                if let Some(s) = item.as_str() {
                    let trimmed = s.trim();
                    if !trimmed.is_empty() {
                        cfg.runtime_imports.insert(trimmed.to_string());
                    }
                }
            }
        }

        cfg
    }
}

pub fn discover_projects(root: &Path) -> Result<Vec<String>, String> {
    let projects_dir = root.join("lean").join("projects");
    if !projects_dir.is_dir() {
        return Ok(Vec::new());
    }
    let mut found = Vec::new();
    let entries = fs::read_dir(&projects_dir)
        .map_err(|e| format!("failed to read {}: {}", projects_dir.display(), e))?;
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() && path.join("Tool.lean").is_file() {
            if let Some(name) = path.file_name().and_then(|s| s.to_str()) {
                found.push(name.to_string());
            }
        }
    }
    found.sort();
    Ok(found)
}

pub fn resolve_project_name(root: &Path, requested: &str) -> Result<String, String> {
    let projects_dir = root.join("lean").join("projects");
    if projects_dir.join(requested).is_dir() {
        return Ok(requested.to_string());
    }
    if let Ok(entries) = fs::read_dir(&projects_dir) {
        let mut names: Vec<String> = entries
            .flatten()
            .filter(|e| e.path().is_dir())
            .filter_map(|e| e.file_name().to_str().map(String::from))
            .collect();
        names.sort();
        for name in names {
            if name.eq_ignore_ascii_case(requested) {
                return Ok(name);
            }
        }
    }
    Err(format!(
        "unknown project `{}` under {}",
        requested,
        projects_dir.display()
    ))
}

fn find_files_named(dir: &Path, target: &str, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            find_files_named(&path, target, out);
        } else if path.file_name().and_then(|s| s.to_str()) == Some(target) && path.is_file() {
            out.push(path);
        }
    }
}

pub fn discover_project_archives(
    root: &Path,
    project: &str,
    lake_cfg: &LakefileConfig,
) -> Vec<PathBuf> {
    let build_dir = root.join("build");
    if !build_dir.is_dir() {
        return Vec::new();
    }

    let key = project.to_lowercase();
    let mut archive_names: Vec<String> = Vec::new();
    if let Some(entries) = lake_cfg.translation_archives.get(&key) {
        for entry in entries {
            if let Some(fname) = Path::new(entry).file_name().and_then(|s| s.to_str()) {
                if !fname.contains('*') {
                    archive_names.push(fname.to_string());
                }
            }
        }
    }
    if archive_names.is_empty() {
        if key == "example" {
            archive_names.push("bytes.o".to_string());
        } else if key == "zlib" {
            archive_names.push("libz.a".to_string());
        } else {
            archive_names.push(format!("lib{}.a", key));
        }
    }

    let mut chosen = Vec::new();
    for name in archive_names {
        let mut matches = Vec::new();
        find_files_named(&build_dir, &name, &mut matches);
        if matches.is_empty() {
            continue;
        }
        matches.sort_by(|a, b| {
            let ta = a
                .metadata()
                .and_then(|m| m.modified())
                .unwrap_or(SystemTime::UNIX_EPOCH);
            let tb = b
                .metadata()
                .and_then(|m| m.modified())
                .unwrap_or(SystemTime::UNIX_EPOCH);
            tb.cmp(&ta).then_with(|| a.cmp(b))
        });
        let preferred = matches
            .iter()
            .find(|p| p.components().any(|c| c.as_os_str() == "reference"))
            .or_else(|| matches.first());
        if let Some(p) = preferred {
            chosen.push(p.clone());
        }
    }
    chosen
}

#[derive(Debug, Clone)]
pub struct ProjectAuditResult {
    pub project: String,
    pub proof_status: String,
    pub library_scope: String,
    pub source: String,
    pub archives: Vec<String>,
    pub exported_funcs: Vec<String>,
    pub exported_objects: Vec<String>,
    pub exported_other: Vec<String>,
    pub hidden_symbols: Vec<String>,
    pub translated_funcs: Vec<String>,
    pub contracted_public: Vec<String>,
    pub contracted_internal: Vec<String>,
    pub excluded_exports: BTreeMap<String, String>,
    pub invalid_exclusions: Vec<String>,
    pub unused_exclusions: Vec<String>,
    pub unaccounted_funcs: Vec<String>,
    pub unaccounted_objects: Vec<String>,
    pub unaccounted_exports: Vec<String>,
    pub orphan_contracts: Vec<String>,
    pub external_imports: Vec<String>,
    pub modeled_imports: Vec<String>,
    pub runtime_imports: Vec<String>,
    pub project_external_modeled: Vec<String>,
    pub unmodeled_imports: Vec<String>,
    pub strict_enforced: bool,
    pub strict_failures: Vec<String>,
}

impl ProjectAuditResult {
    pub fn passed(&self) -> bool {
        self.strict_failures.is_empty()
    }

    pub fn status_label(&self) -> String {
        if self.proof_status == "proved" && self.library_scope == "subset" {
            "proved (subset)".to_string()
        } else {
            self.proof_status.clone()
        }
    }

    pub fn result_badge(&self) -> &'static str {
        if !self.passed() {
            "FAIL"
        } else if !self.strict_enforced
            && (!self.unaccounted_exports.is_empty() || !self.unmodeled_imports.is_empty())
        {
            "PARTIAL"
        } else {
            "PASS"
        }
    }

    pub fn to_json(&self) -> JsonValue {
        let mut m = BTreeMap::new();
        let str_arr = |v: &[String]| {
            JsonValue::Array(v.iter().map(|s| JsonValue::Str(s.clone())).collect())
        };
        let excl_obj = JsonValue::Object(
            self.excluded_exports
                .iter()
                .map(|(k, v)| (k.clone(), JsonValue::Str(v.clone())))
                .collect(),
        );
        m.insert("project".into(), JsonValue::Str(self.project.clone()));
        m.insert("proof_status".into(), JsonValue::Str(self.proof_status.clone()));
        m.insert("library_scope".into(), JsonValue::Str(self.library_scope.clone()));
        m.insert("source".into(), JsonValue::Str(self.source.clone()));
        m.insert("archives".into(), str_arr(&self.archives));
        m.insert("exported_funcs".into(), str_arr(&self.exported_funcs));
        m.insert("exported_objects".into(), str_arr(&self.exported_objects));
        m.insert("exported_other".into(), str_arr(&self.exported_other));
        m.insert("hidden_symbols".into(), str_arr(&self.hidden_symbols));
        m.insert("translated_funcs".into(), str_arr(&self.translated_funcs));
        m.insert("contracted_public".into(), str_arr(&self.contracted_public));
        m.insert("contracted_internal".into(), str_arr(&self.contracted_internal));
        m.insert("excluded_exports".into(), excl_obj);
        m.insert("invalid_exclusions".into(), str_arr(&self.invalid_exclusions));
        m.insert("unused_exclusions".into(), str_arr(&self.unused_exclusions));
        m.insert("unaccounted_funcs".into(), str_arr(&self.unaccounted_funcs));
        m.insert("unaccounted_objects".into(), str_arr(&self.unaccounted_objects));
        m.insert("unaccounted_exports".into(), str_arr(&self.unaccounted_exports));
        m.insert("orphan_contracts".into(), str_arr(&self.orphan_contracts));
        m.insert("external_imports".into(), str_arr(&self.external_imports));
        m.insert("modeled_imports".into(), str_arr(&self.modeled_imports));
        m.insert("runtime_imports".into(), str_arr(&self.runtime_imports));
        m.insert(
            "project_external_modeled".into(),
            str_arr(&self.project_external_modeled),
        );
        m.insert("unmodeled_imports".into(), str_arr(&self.unmodeled_imports));
        m.insert("strict_enforced".into(), JsonValue::Bool(self.strict_enforced));
        m.insert("strict_failures".into(), str_arr(&self.strict_failures));
        m.insert("passed".into(), JsonValue::Bool(self.passed()));
        m.insert("result".into(), JsonValue::Str(self.result_badge().to_string()));
        JsonValue::Object(m)
    }
}

pub fn audit_project(
    root: &Path,
    project: &str,
    lake_cfg: &LakefileConfig,
    libc_model: &BTreeSet<String>,
    manifest: &ExclusionsManifest,
    explicit_archives: &[PathBuf],
    no_elf: bool,
    explicit_target: bool,
) -> Result<ProjectAuditResult, String> {
    let explicit_elf = !explicit_archives.is_empty();
    let archives: Vec<PathBuf> = if explicit_elf {
        explicit_archives.to_vec()
    } else if !no_elf {
        discover_project_archives(root, project, lake_cfg)
    } else {
        Vec::new()
    };

    let elf_opt = if !archives.is_empty() {
        let mut tables = Vec::with_capacity(archives.len());
        for path in &archives {
            tables.push(run_readelf_syms(path)?);
        }
        Some(ElfSymbolTable::merge(&tables))
    } else {
        None
    };

    let archive_labels: Vec<String> = archives
        .iter()
        .map(|p| p.display().to_string())
        .collect();

    audit_project_with_elf(
        root,
        project,
        lake_cfg,
        libc_model,
        manifest,
        elf_opt.as_ref(),
        archive_labels,
        explicit_elf,
        explicit_target,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn audit_project_with_elf(
    root: &Path,
    project: &str,
    lake_cfg: &LakefileConfig,
    libc_model: &BTreeSet<String>,
    manifest: &ExclusionsManifest,
    elf_opt: Option<&ElfSymbolTable>,
    archive_labels: Vec<String>,
    explicit_elf: bool,
    explicit_target: bool,
) -> Result<ProjectAuditResult, String> {
    let lean_info = analyze_lean_project(root, project, lake_cfg)?;
    let excl = manifest.for_project(Some(project));

    let (
        source,
        exported_funcs,
        exported_objects,
        exported_other,
        hidden_symbols,
        external_imports,
        orphan_contracts,
    ) = if let Some(elf) = elf_opt {
        let orphans: Vec<String> = lean_info
            .contracted_public
            .difference(&elf.defined_funcs)
            .cloned()
            .collect();
        (
            "elf".to_string(),
            elf.exported_funcs.clone(),
            elf.exported_objects.clone(),
            elf.exported_other.clone(),
            elf.hidden_symbols.clone(),
            elf.external_imports(),
            orphans,
        )
    } else {
        let translated = lean_info.translated_funcs();
        let orphans: Vec<String> = lean_info
            .contracted_public
            .difference(&translated)
            .cloned()
            .collect();
        (
            "static-lean".to_string(),
            lean_info.exported_funcs(),
            lean_info.exported_objects(),
            BTreeSet::new(),
            lean_info.hidden_symbols(),
            lean_info.static_external_calls.clone(),
            orphans,
        )
    };

    let mut all_exports = exported_funcs.clone();
    all_exports.extend(exported_objects.iter().cloned());
    all_exports.extend(exported_other.iter().cloned());

    let mut active_exclusions = BTreeMap::new();
    for sym in &all_exports {
        if lean_info.contracted_public.contains(sym) {
            continue;
        }
        if let Some(reason) = excl.excluded_exports.get(sym) {
            active_exclusions.insert(sym.clone(), reason.clone());
        }
    }
    let unused_exclusions: Vec<String> = excl
        .excluded_exports
        .keys()
        .filter(|sym| !all_exports.contains(*sym))
        .cloned()
        .collect();

    let mut accounted: BTreeSet<String> = lean_info.contracted_public.clone();
    accounted.extend(active_exclusions.keys().cloned());

    let unaccounted_funcs: Vec<String> = exported_funcs.difference(&accounted).cloned().collect();
    let unaccounted_objects: Vec<String> =
        exported_objects.difference(&accounted).cloned().collect();
    let unaccounted_other: Vec<String> = exported_other.difference(&accounted).cloned().collect();
    let mut unaccounted_set = BTreeSet::new();
    unaccounted_set.extend(unaccounted_funcs.iter().cloned());
    unaccounted_set.extend(unaccounted_objects.iter().cloned());
    unaccounted_set.extend(unaccounted_other.iter().cloned());
    let unaccounted_exports: Vec<String> = unaccounted_set.into_iter().collect();

    let modeled_imports: Vec<String> = external_imports
        .intersection(libc_model)
        .cloned()
        .collect();
    let remaining_imports: BTreeSet<String> = external_imports
        .difference(libc_model)
        .cloned()
        .collect();
    let runtime_imports: Vec<String> = remaining_imports
        .intersection(&excl.runtime_imports)
        .cloned()
        .collect();
    let unmodeled_imports: Vec<String> = remaining_imports
        .difference(&excl.runtime_imports)
        .cloned()
        .collect();
    let project_external_modeled: Vec<String> = unmodeled_imports
        .iter()
        .filter(|s| lean_info.project_external_modeled.contains(*s))
        .cloned()
        .collect();

    // Strict enforcement policy:
    // - Always fail on structural defects (empty exclusion reasons, orphan contracts).
    // - Enforce 100% export + libc import accounting on explicitly targeted runs
    //   (`--project`/`--archive`) and on `proved` projects (except auto-discovered full
    //   upstream archives for intentionally partial `proved (subset)` projects in `--all`).
    let auto_subset_elf =
        !explicit_target && !explicit_elf && source == "elf" && lean_info.library_scope == "subset";
    let strict_enforced =
        explicit_target || (lean_info.proof_status == "proved" && !auto_subset_elf);

    let mut strict_failures = Vec::new();
    if !excl.invalid_exclusions.is_empty() {
        strict_failures.push(format!(
            "empty/invalid exclusion reason(s): {}",
            excl.invalid_exclusions.join(", ")
        ));
    }
    if !orphan_contracts.is_empty() {
        strict_failures.push(format!(
            "{} orphan contract(s): {}",
            orphan_contracts.len(),
            orphan_contracts.join(", ")
        ));
    }
    if strict_enforced {
        if !unaccounted_exports.is_empty() {
            strict_failures.push(format!(
                "{} unaccounted export(s): {}",
                unaccounted_exports.len(),
                preview_list(&unaccounted_exports, 10)
            ));
        }
        if !unmodeled_imports.is_empty() {
            let unwaived_imports: Vec<String> = unmodeled_imports
                .iter()
                .filter(|s| {
                    !excl.deferred_imports.contains_key(*s)
                        && !lean_info.project_external_modeled.contains(*s)
                })
                .cloned()
                .collect();
            if !unwaived_imports.is_empty() {
                strict_failures.push(format!(
                    "{} unmodeled external import(s): {}",
                    unwaived_imports.len(),
                    preview_list(&unwaived_imports, 10)
                ));
            }
        }
    }

    let translated_funcs: Vec<String> = lean_info.translated_funcs().into_iter().collect();

    Ok(ProjectAuditResult {
        project: project.to_string(),
        proof_status: lean_info.proof_status,
        library_scope: lean_info.library_scope,
        source,
        archives: archive_labels,
        exported_funcs: exported_funcs.into_iter().collect(),
        exported_objects: exported_objects.into_iter().collect(),
        exported_other: exported_other.into_iter().collect(),
        hidden_symbols: hidden_symbols.into_iter().collect(),
        translated_funcs,
        contracted_public: lean_info.contracted_public.into_iter().collect(),
        contracted_internal: lean_info.contracted_internal.into_iter().collect(),
        excluded_exports: active_exclusions,
        invalid_exclusions: excl.invalid_exclusions,
        unused_exclusions,
        unaccounted_funcs,
        unaccounted_objects,
        unaccounted_exports,
        orphan_contracts,
        external_imports: external_imports.into_iter().collect(),
        modeled_imports,
        runtime_imports,
        project_external_modeled,
        unmodeled_imports,
        strict_enforced,
        strict_failures,
    })
}

pub fn audit_archive_standalone(
    archives: &[PathBuf],
    libc_model: &BTreeSet<String>,
    manifest: &ExclusionsManifest,
) -> Result<ProjectAuditResult, String> {
    let mut tables = Vec::with_capacity(archives.len());
    for p in archives {
        tables.push(run_readelf_syms(p)?);
    }
    let elf = ElfSymbolTable::merge(&tables);
    let excl = manifest.for_project(None);

    let all_exports: Vec<String> = elf.all_exports().into_iter().collect();
    let ext_imports = elf.external_imports();
    let modeled_imports: Vec<String> = ext_imports.intersection(libc_model).cloned().collect();
    let remaining: BTreeSet<String> = ext_imports.difference(libc_model).cloned().collect();
    let runtime_imports: Vec<String> = remaining
        .intersection(&excl.runtime_imports)
        .cloned()
        .collect();
    let unmodeled_imports: Vec<String> = remaining
        .difference(&excl.runtime_imports)
        .cloned()
        .collect();

    let mut strict_failures = Vec::new();
    if !all_exports.is_empty() {
        strict_failures.push(format!(
            "{} unaccounted export(s) (no project contracts supplied)",
            all_exports.len()
        ));
    }
    if !unmodeled_imports.is_empty() {
        strict_failures.push(format!(
            "{} unmodeled external import(s): {}",
            unmodeled_imports.len(),
            preview_list(&unmodeled_imports, 10)
        ));
    }

    let label = archives
        .iter()
        .map(|p| {
            p.file_name()
                .and_then(|s| s.to_str())
                .unwrap_or("archive")
                .to_string()
        })
        .collect::<Vec<_>>()
        .join(", ");

    Ok(ProjectAuditResult {
        project: label,
        proof_status: "archive-only".to_string(),
        library_scope: "archive-only".to_string(),
        source: "elf".to_string(),
        archives: archives.iter().map(|p| p.display().to_string()).collect(),
        exported_funcs: elf.exported_funcs.iter().cloned().collect(),
        exported_objects: elf.exported_objects.iter().cloned().collect(),
        exported_other: elf.exported_other.iter().cloned().collect(),
        hidden_symbols: elf.hidden_symbols.iter().cloned().collect(),
        translated_funcs: Vec::new(),
        contracted_public: Vec::new(),
        contracted_internal: Vec::new(),
        excluded_exports: BTreeMap::new(),
        invalid_exclusions: Vec::new(),
        unused_exclusions: Vec::new(),
        unaccounted_funcs: elf.exported_funcs.into_iter().collect(),
        unaccounted_objects: elf.exported_objects.into_iter().collect(),
        unaccounted_exports: all_exports,
        orphan_contracts: Vec::new(),
        external_imports: ext_imports.into_iter().collect(),
        modeled_imports,
        runtime_imports,
        project_external_modeled: Vec::new(),
        unmodeled_imports,
        strict_enforced: true,
        strict_failures,
    })
}

pub fn preview_list(items: &[String], limit: usize) -> String {
    if items.len() <= limit {
        items.join(", ")
    } else {
        format!(
            "{} (+{} more)",
            items[..limit].join(", "),
            items.len() - limit
        )
    }
}
