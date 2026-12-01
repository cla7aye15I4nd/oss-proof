//! ELF symbol table analysis via `readelf -Ws` (`readelf --wide --syms`).

use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ElfSymbolTable {
    /// Defined GLOBAL/WEAK DEFAULT symbols with type FUNC or IFUNC.
    pub exported_funcs: BTreeSet<String>,
    /// Defined GLOBAL/WEAK DEFAULT symbols with type OBJECT.
    pub exported_objects: BTreeSet<String>,
    /// Defined GLOBAL/WEAK DEFAULT non-ABS symbols with type NOTYPE (e.g. asm labels).
    pub exported_other: BTreeSet<String>,
    /// All defined GLOBAL/WEAK FUNC/IFUNC symbols across all visibilities (DEFAULT + HIDDEN/INTERNAL).
    pub defined_funcs: BTreeSet<String>,
    /// All defined GLOBAL/WEAK OBJECT symbols across all visibilities.
    pub defined_objects: BTreeSet<String>,
    /// All defined GLOBAL/WEAK non-section/non-file symbols across all visibilities
    /// (used to resolve intra-archive cross-object UND references).
    pub defined_all: BTreeSet<String>,
    /// Defined GLOBAL/WEAK HIDDEN/INTERNAL FUNC/IFUNC/OBJECT symbols.
    pub hidden_symbols: BTreeSet<String>,
    /// Defined LOCAL FUNC/IFUNC symbols (ignored for exports and imports).
    pub local_funcs: BTreeSet<String>,
    /// Raw GLOBAL/WEAK UND symbol references across all archive members.
    pub raw_undefined: BTreeSet<String>,
    /// Member names parsed from `File: ...` headers, in order of appearance.
    pub members: Vec<String>,
}

impl ElfSymbolTable {
    /// External undefined imports (`UND` minus all archive-internal definitions).
    pub fn external_imports(&self) -> BTreeSet<String> {
        self.raw_undefined
            .difference(&self.defined_all)
            .cloned()
            .collect()
    }

    /// All exported symbols (`FUNC` + `OBJECT` + `OTHER`).
    pub fn all_exports(&self) -> BTreeSet<String> {
        let mut out = self.exported_funcs.clone();
        out.extend(self.exported_objects.iter().cloned());
        out.extend(self.exported_other.iter().cloned());
        out
    }

    /// Merge multiple ELF symbol tables (e.g. multi-archive libraries like libcrypto.a + libssl.a).
    pub fn merge(tables: &[ElfSymbolTable]) -> ElfSymbolTable {
        let mut merged = ElfSymbolTable::default();
        for t in tables {
            merged.exported_funcs.extend(t.exported_funcs.iter().cloned());
            merged.exported_objects.extend(t.exported_objects.iter().cloned());
            merged.exported_other.extend(t.exported_other.iter().cloned());
            merged.defined_funcs.extend(t.defined_funcs.iter().cloned());
            merged.defined_objects.extend(t.defined_objects.iter().cloned());
            merged.defined_all.extend(t.defined_all.iter().cloned());
            merged.hidden_symbols.extend(t.hidden_symbols.iter().cloned());
            merged.local_funcs.extend(t.local_funcs.iter().cloned());
            merged.raw_undefined.extend(t.raw_undefined.iter().cloned());
            merged.members.extend(t.members.iter().cloned());
        }
        merged
    }
}

/// Strip `@GLIBC_...` / `@@GLIBC_...` version suffix from a raw ELF symbol token.
pub fn normalize_symbol_name(raw: &str) -> &str {
    raw.split('@').next().unwrap_or("")
}

/// Parse `readelf -Ws` (`readelf --wide --syms`) text output.
pub fn parse_readelf_syms(text: &str) -> ElfSymbolTable {
    let mut table = ElfSymbolTable::default();
    let mut seen_members = BTreeSet::new();

    for line in text.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("File:") {
            let member = rest.trim().to_string();
            if !member.is_empty() && seen_members.insert(member.clone()) {
                table.members.push(member);
            }
            continue;
        }

        let tokens: Vec<&str> = trimmed.split_whitespace().collect();
        // Minimum row: `Num: Value Size Type Bind Vis Ndx Name` (8 tokens)
        if tokens.len() < 8 {
            continue;
        }
        let Some(num_str) = tokens[0].strip_suffix(':') else {
            continue;
        };
        if num_str.is_empty() || !num_str.bytes().all(|b| b.is_ascii_digit()) {
            continue;
        }
        // Validate hex Value and decimal-or-hex Size
        if !tokens[1].bytes().all(|b| b.is_ascii_hexdigit()) {
            continue;
        }
        let size_str = tokens[2].strip_prefix("0x").unwrap_or(tokens[2]);
        if size_str.is_empty() || !size_str.bytes().all(|b| b.is_ascii_hexdigit()) {
            continue;
        }

        let stype = tokens[3];
        let bind = tokens[4];
        let vis = tokens[5];

        // Skip optional bracketed st_other annotations such as `[<other>: 20]`
        let mut idx = 6;
        while idx < tokens.len() && tokens[idx].starts_with('[') {
            while idx < tokens.len() && !tokens[idx].ends_with(']') {
                idx += 1;
            }
            idx += 1;
        }
        if idx + 1 >= tokens.len() {
            continue;
        }
        let ndx = tokens[idx];
        let raw_name = tokens[idx + 1];
        let name = normalize_symbol_name(raw_name);
        if name.is_empty() {
            continue;
        }

        if matches!(stype, "SECTION" | "FILE") {
            continue;
        }

        if bind == "LOCAL" {
            if ndx != "UND" && matches!(stype, "FUNC" | "IFUNC") {
                table.local_funcs.insert(name.to_string());
            }
            continue;
        }

        if !matches!(bind, "GLOBAL" | "WEAK") {
            continue;
        }

        if ndx == "UND" {
            table.raw_undefined.insert(name.to_string());
            continue;
        }

        // Ignore linker version-tag ABS/NOTYPE pseudo-symbols (e.g. GLIBC_2.2.5)
        if ndx == "ABS" && stype == "NOTYPE" {
            continue;
        }

        // Defined GLOBAL or WEAK symbol (any visibility satisfies intra-archive UND)
        table.defined_all.insert(name.to_string());
        if matches!(stype, "FUNC" | "IFUNC") {
            table.defined_funcs.insert(name.to_string());
        } else if stype == "OBJECT" {
            table.defined_objects.insert(name.to_string());
        }

        if matches!(vis, "HIDDEN" | "INTERNAL") {
            if matches!(stype, "FUNC" | "IFUNC" | "OBJECT") {
                table.hidden_symbols.insert(name.to_string());
            }
            continue;
        }

        if vis == "DEFAULT" {
            if matches!(stype, "FUNC" | "IFUNC") {
                table.exported_funcs.insert(name.to_string());
            } else if stype == "OBJECT" {
                table.exported_objects.insert(name.to_string());
            } else if stype == "NOTYPE" {
                table.exported_other.insert(name.to_string());
            }
        }
    }

    table
}

/// Run `readelf -Ws <path>` on an archive (`.a`) or ELF object (`.o`/`.so`).
pub fn run_readelf_syms(path: &Path) -> Result<ElfSymbolTable, String> {
    if !path.is_file() {
        return Err(format!("ELF archive/object does not exist: {}", path.display()));
    }
    let output = Command::new("readelf")
        .arg("-Ws")
        .arg(path)
        .output()
        .map_err(|e| format!("failed to execute `readelf -Ws {}`: {}", path.display(), e))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!(
            "`readelf -Ws {}` exited with {}: {}",
            path.display(),
            output.status,
            stderr.trim()
        ));
    }
    let stdout = String::from_utf8_lossy(&output.stdout);
    Ok(parse_readelf_syms(&stdout))
}
