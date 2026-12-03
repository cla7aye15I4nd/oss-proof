//! Comprehensive unit and integration tests for `symbol-audit`.

use std::collections::BTreeSet;
use std::fs;
use std::path::PathBuf;
use std::process::{Command, ExitCode};
use std::sync::atomic::{AtomicU64, Ordering};

use super::audit::{
    audit_project, audit_project_with_elf, discover_projects, ExclusionsManifest,
};
use super::elf::{parse_readelf_syms, run_readelf_syms};
use super::json::{self, JsonValue};
use super::lean::{parse_lakefile, parse_libc_model};
use super::{detect_repo_root, format_json, format_markdown, run_cli, DEFAULT_EXCLUSIONS_REL, LIBC_MODEL_REL};

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> Self {
        let id = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("oss_proof_{}_{}_{}", prefix, pid, id));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }

    fn write(&self, rel: &str, content: &str) -> PathBuf {
        let full = self.path.join(rel);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).expect("create parent dirs");
        }
        fs::write(&full, content).expect("write fixture file");
        full
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn repo_root() -> PathBuf {
    detect_repo_root(None).expect("detect oss-proof repo root")
}

// ---------------------------------------------------------------------------
// 1. readelf -Ws parsing tests
// ---------------------------------------------------------------------------

#[test]
fn test_readelf_global_weak_local_vis_and_types() {
    let sample = r#"
File: build/libdemo.a(demo.c.o)

Symbol table '.symtab' contains 14 entries:
   Num:    Value          Size Type    Bind   Vis      Ndx Name
     0: 0000000000000000     0 NOTYPE  LOCAL  DEFAULT  UND
     1: 0000000000000000     0 FILE    LOCAL  DEFAULT  ABS demo.c
     2: 0000000000000000     0 SECTION LOCAL  DEFAULT    2 .text
     3: 0000000000000000    32 FUNC    LOCAL  DEFAULT    2 static_helper
     4: 0000000000000020    16 OBJECT  LOCAL  DEFAULT    4 static_table
     5: 0000000000000040   120 FUNC    GLOBAL DEFAULT    2 api_func
     6: 00000000000000c0    64 FUNC    WEAK   DEFAULT    2 weak_api_func
     7: 0000000000000100    40 FUNC    GLOBAL HIDDEN     2 hidden_helper
     8: 0000000000000130    24 FUNC    GLOBAL INTERNAL   2 internal_helper
     9: 0000000000000000   256 OBJECT  GLOBAL DEFAULT    4 public_table
    10: 0000000000000000     4 OBJECT  GLOBAL DEFAULT  COM common_flag
    11: 0000000000000000    16 OBJECT  GLOBAL HIDDEN     4 hidden_table
    12: 0000000000000000     0 NOTYPE  GLOBAL DEFAULT  ABS GLIBC_2.2.5
    13: 0000000000000000     0 FUNC    GLOBAL DEFAULT  UND malloc
"#;
    let tbl = parse_readelf_syms(sample);
    assert_eq!(
        tbl.exported_funcs,
        BTreeSet::from(["api_func".to_string(), "weak_api_func".to_string()])
    );
    assert_eq!(
        tbl.exported_objects,
        BTreeSet::from(["common_flag".to_string(), "public_table".to_string()])
    );
    assert_eq!(
        tbl.hidden_symbols,
        BTreeSet::from([
            "hidden_helper".to_string(),
            "hidden_table".to_string(),
            "internal_helper".to_string(),
        ])
    );
    assert!(tbl.local_funcs.contains("static_helper"));
    assert!(!tbl.all_exports().contains("static_helper"));
    assert!(!tbl.all_exports().contains("hidden_helper"));
    assert!(!tbl.all_exports().contains("internal_helper"));
    assert!(!tbl.all_exports().contains("GLIBC_2.2.5"));
    assert_eq!(tbl.external_imports(), BTreeSet::from(["malloc".to_string()]));
    assert_eq!(tbl.members, vec!["build/libdemo.a(demo.c.o)".to_string()]);
}

#[test]
fn test_readelf_versioned_symbols_and_annotations() {
    let sample = r#"
Symbol table '.symtab' contains 7 entries:
   Num:    Value          Size Type    Bind   Vis      Ndx Name
     0: 0000000000000000     0 NOTYPE  LOCAL  DEFAULT  UND
     1: 0000000000000000     0 FUNC    GLOBAL DEFAULT  UND memcpy@GLIBC_2.14 (2)
     2: 0000000000000000     0 NOTYPE  GLOBAL DEFAULT  UND stat64@@GLIBC_2.2.5
     3: 0000000000000000     0 NOTYPE  GLOBAL DEFAULT  UND __stack_chk_fail@GLIBC_2.4 (3)
     4: 0000000000000000  0x80 FUNC    GLOBAL DEFAULT [<other>: 20] 2 exported_v@@LIB_1.0
     5: 0000000000000000    32 IFUNC   GLOBAL DEFAULT    2 ifunc_dispatch
     6: 0000000000000000     0 NOTYPE  GLOBAL DEFAULT  UND _GLOBAL_OFFSET_TABLE_
"#;
    let tbl = parse_readelf_syms(sample);
    assert_eq!(
        tbl.exported_funcs,
        BTreeSet::from(["exported_v".to_string(), "ifunc_dispatch".to_string()])
    );
    assert_eq!(
        tbl.external_imports(),
        BTreeSet::from([
            "_GLOBAL_OFFSET_TABLE_".to_string(),
            "__stack_chk_fail".to_string(),
            "memcpy".to_string(),
            "stat64".to_string(),
        ])
    );
}

#[test]
fn test_readelf_multi_member_archive_resolves_cross_object_calls() {
    // Member a.o calls `b_exported`, `b_hidden`, and `b_global_data` defined in b.o,
    // plus external `malloc` and `free@GLIBC_2.2.5`.
    // Cross-object calls MUST NOT appear in `external_imports()`.
    let sample = r#"
File: libmulti.a(a.o)

Symbol table '.symtab' contains 8 entries:
   Num:    Value          Size Type    Bind   Vis      Ndx Name
     0: 0000000000000000     0 NOTYPE  LOCAL  DEFAULT  UND
     1: 0000000000000000    40 FUNC    GLOBAL DEFAULT    1 a_entry
     2: 0000000000000000     0 NOTYPE  GLOBAL DEFAULT  UND b_exported
     3: 0000000000000000     0 NOTYPE  GLOBAL DEFAULT  UND b_hidden
     4: 0000000000000000     0 NOTYPE  GLOBAL DEFAULT  UND b_global_data
     5: 0000000000000000     0 NOTYPE  GLOBAL DEFAULT  UND malloc
     6: 0000000000000000     0 NOTYPE  GLOBAL DEFAULT  UND free@GLIBC_2.2.5

File: libmulti.a(b.o)

Symbol table '.symtab' contains 6 entries:
   Num:    Value          Size Type    Bind   Vis      Ndx Name
     0: 0000000000000000     0 NOTYPE  LOCAL  DEFAULT  UND
     1: 0000000000000000    24 FUNC    GLOBAL DEFAULT    1 b_exported
     2: 0000000000000020    18 FUNC    GLOBAL HIDDEN     1 b_hidden
     3: 0000000000000000    64 OBJECT  GLOBAL HIDDEN     3 b_global_data
     4: 0000000000000000     0 NOTYPE  GLOBAL DEFAULT  UND memcpy@GLIBC_2.14
"#;
    let tbl = parse_readelf_syms(sample);
    assert_eq!(
        tbl.exported_funcs,
        BTreeSet::from(["a_entry".to_string(), "b_exported".to_string()])
    );
    assert_eq!(
        tbl.external_imports(),
        BTreeSet::from([
            "free".to_string(),
            "malloc".to_string(),
            "memcpy".to_string(),
        ])
    );
    assert!(!tbl.external_imports().contains("b_exported"));
    assert!(!tbl.external_imports().contains("b_hidden"));
    assert!(!tbl.external_imports().contains("b_global_data"));
}

// ---------------------------------------------------------------------------
// 2. Regression tests: unaccounted exports, exclusions, unmodeled imports, orphans
// ---------------------------------------------------------------------------

fn setup_minimal_repo(tmp: &TempDir, proj: &str, code_lean: &str, root_lean: &str, proved: bool) {
    tmp.write(
        LIBC_MODEL_REL,
        r#"
namespace Machine
namespace Libc
inductive ExtOk : String → List Val → Mem → OSState → Val → Mem → OSState → Prop where
  | malloc_ok : ExtOk "malloc" [] m os .null m os
  | free_ok : ExtOk "free" [] m os .void m os
  | memcpy_ok : ExtOk "memcpy" [] m os .null m os
  | lseek_ok (fn : String) (hfn : fn = "lseek" ∨ fn = "lseek64") : ExtOk fn [] m os .null m os
  | printf_ok (fn : String) (hfn : fn = "snprintf" ∨ fn = "vsnprintf") : ExtOk fn [] m os .null m os
def ExtStep := ()
end Libc
end Machine
"#,
    );
    let scope = if proved { "full" } else { "unproved" };
    tmp.write("lakefile.toml", &format!("[proof-scope]\n{proj} = \"{scope}\"\n"));
    tmp.write(&format!("lean/projects/{}/Tool.lean", proj), "def main := 0\n");
    if proved {
        tmp.write(&format!("lean/projects/{}/Proof.lean", proj), "theorem ok : True := trivial\n");
    }
    tmp.write(&format!("lean/projects/{}.lean", proj), root_lean);
    tmp.write(&format!("lean/projects/{}/Code/mod.c.lean", proj), code_lean);
}

#[test]
fn test_declared_scope_controls_whole_archive_accounting() {
    let tmp = TempDir::new("scope");
    setup_minimal_repo(&tmp, "Demo", "", "", true);
    let elf = parse_readelf_syms(
        "1: 0000000000000000 32 FUNC GLOBAL DEFAULT 1 extra_api\n\
         2: 0000000000000000 0 NOTYPE GLOBAL DEFAULT UND extra_import\n",
    );
    let config = |scope: &str| {
        let path = tmp.write("lakefile.toml", &format!(
            "[proof-scope]\nDemo = \"{scope}\"\n[upstream.demo]\nfiles = [\"demo.c\"]\n"
        ));
        parse_lakefile(&path)
    };
    let libc = BTreeSet::new();
    let manifest = ExclusionsManifest::default();
    let audit = |cfg: &_, explicit| {
        audit_project_with_elf(
            &tmp.path, "Demo", cfg, &libc, &manifest, Some(&elf), vec![], explicit, explicit,
        )
    };

    // A list of covered .c files may describe every member of the reference archive.
    let full = audit(&config("full").unwrap(), false).unwrap();
    assert_eq!(full.result_badge(), "FAIL");
    assert_eq!(full.unaccounted_exports, ["extra_api"]);
    assert_eq!(full.unmodeled_imports, ["extra_import"]);
    let subset = config("subset").unwrap();
    assert_eq!(audit(&subset, false).unwrap().result_badge(), "PARTIAL");
    assert_eq!(audit(&subset, true).unwrap().result_badge(), "FAIL");

    // Adding a Proof.lean does not promote an unproved project.
    let unproved = audit(&config("unproved").unwrap(), false).unwrap();
    assert_eq!(unproved.proof_status, "unproved");
    assert!(config("typo").is_err());
    let missing = parse_lakefile(&tmp.write("lakefile.toml", "")).unwrap();
    let error = audit(&missing, false).unwrap_err();
    assert!(error.contains("missing [proof-scope].Demo"));
    fs::remove_file(tmp.path.join("lean/projects/Demo/Proof.lean")).unwrap();
    assert!(audit(&subset, false).unwrap_err().contains("no Proof.lean"));
}

#[test]
fn test_regression_zlib_9_unaccounted_exports_fails_strict() {
    // Reproduce the 9 undocumented libz.a exports gap without exclusions.
    let tmp = TempDir::new("zlib9");
    let code = r#"
namespace MiniZlib.Core
c_tu_begin coreTU "core.c"
c_fn int deflate(int x)
  requires true;
  ensures true;
{ return x; }
c_fn int inflate(int x)
  requires true;
  ensures true;
{ return x; }
c_fn int deflateResetKeep(int x) { return x; }
c_fn int get_crc_table(void) { return 0; }
c_fn int gzvprintf(int x) { return x; }
c_fn int inflateCodesUsed(void) { return 0; }
c_fn int inflateResetKeep(int x) { return x; }
c_fn int inflateSyncPoint(int x) { return x; }
c_fn int inflateUndermine(int x) { return x; }
c_fn int inflateValidate(int x) { return x; }
c_fn int zError(int x) { return x; }
c_tu_end coreTU
end MiniZlib.Core
"#;
    let root_lean = r#"
namespace MiniZlib
def allContracts := MiniZlib.Core.coreTUContracts
end MiniZlib
"#;
    setup_minimal_repo(&tmp, "MiniZlib", code, root_lean, true);
    let empty_excl = tmp.write("exclusions.json", "{}\n");

    // Run CLI with --strict and empty exclusions -> MUST exit non-zero!
    let exit = run_cli(&[
        "--root".into(),
        tmp.path.display().to_string(),
        "--exclusions".into(),
        empty_excl.display().to_string(),
        "--project".into(),
        "MiniZlib".into(),
        "--strict".into(),
    ])
    .expect("run_cli");
    assert_eq!(exit, ExitCode::from(1));

    // Verify exact 9 unaccounted exports in structured audit result
    let libc = parse_libc_model(&tmp.path.join(LIBC_MODEL_REL)).unwrap();
    let lake = parse_lakefile(&tmp.path.join("lakefile.toml")).unwrap();
    let manifest = ExclusionsManifest::load(&empty_excl).unwrap();
    let res = audit_project(
        &tmp.path, "MiniZlib", &lake, &libc, &manifest, &[], true, true,
    )
    .unwrap();
    assert!(!res.passed());
    assert_eq!(
        res.unaccounted_exports,
        vec![
            "deflateResetKeep",
            "get_crc_table",
            "gzvprintf",
            "inflateCodesUsed",
            "inflateResetKeep",
            "inflateSyncPoint",
            "inflateUndermine",
            "inflateValidate",
            "zError",
        ]
    );
}

#[test]
fn test_strict_passes_with_reasons_and_fails_on_empty_reason() {
    let tmp = TempDir::new("excl_reason");
    let code = r#"
c_tu_begin tTU "t.c"
c_fn int pub_ok(void)
  requires true;
  ensures true;
{ return 0; }
c_fn int undocumented_fn(void) { return 1; }
c_tu_end tTU
"#;
    let root_lean = "def allContracts := tTUContracts\n";
    setup_minimal_repo(&tmp, "Demo", code, root_lean, true);

    // 1. Valid non-empty reason -> --strict PASSES (exit 0)
    let valid_excl = tmp.write(
        "valid.json",
        r#"{
  "Demo": {
    "excluded_exports": {
      "undocumented_fn": "Explicitly excluded internal compatibility symbol per docs/SAFETY.md."
    },
    "runtime_imports": []
  }
}"#,
    );
    let exit_ok = run_cli(&[
        "--root".into(),
        tmp.path.display().to_string(),
        "--exclusions".into(),
        valid_excl.display().to_string(),
        "--project".into(),
        "Demo".into(),
        "--strict".into(),
    ])
    .unwrap();
    assert_eq!(exit_ok, ExitCode::SUCCESS);

    // 2. Empty reason `""` -> --strict FAILS (exit 1)
    let empty_reason = tmp.write(
        "empty_reason.json",
        r#"{
  "Demo": {
    "excluded_exports": {
      "undocumented_fn": ""
    }
  }
}"#,
    );
    let exit_empty = run_cli(&[
        "--root".into(),
        tmp.path.display().to_string(),
        "--exclusions".into(),
        empty_reason.display().to_string(),
        "--project".into(),
        "Demo".into(),
        "--strict".into(),
    ])
    .unwrap();
    assert_eq!(exit_empty, ExitCode::from(1));

    // 3. Whitespace-only reason `"   "` -> --strict FAILS (exit 1)
    let ws_reason = tmp.write(
        "ws_reason.json",
        r#"{
  "Demo": {
    "excluded_exports": {
      "undocumented_fn": "   \t\n  "
    }
  }
}"#,
    );
    let exit_ws = run_cli(&[
        "--root".into(),
        tmp.path.display().to_string(),
        "--exclusions".into(),
        ws_reason.display().to_string(),
        "--project".into(),
        "Demo".into(),
        "--strict".into(),
    ])
    .unwrap();
    assert_eq!(exit_ws, ExitCode::from(1));
}

#[test]
fn test_unmodeled_external_libc_import_flagged() {
    let tmp = TempDir::new("unmod_imp");
    let code = r#"
c_tu_begin tTU "t.c"
c_fn int my_api(void)
  requires true;
  ensures true;
{ return 0; }
c_tu_end tTU
"#;
    let root_lean = "def allContracts := tTUContracts\n";
    setup_minimal_repo(&tmp, "Demo", code, root_lean, true);

    let libc = parse_libc_model(&tmp.path.join(LIBC_MODEL_REL)).unwrap();
    let lake = parse_lakefile(&tmp.path.join("lakefile.toml")).unwrap();
    let manifest = ExclusionsManifest::parse_str(
        r#"{
  "_default": {
    "runtime_imports": ["_GLOBAL_OFFSET_TABLE_", "__stack_chk_fail", "__errno_location"]
  }
}"#,
    )
    .unwrap();

    // ELF calls modeled `malloc`, `lseek64`, `vsnprintf`, CRT `__stack_chk_fail` + `__errno_location`,
    // AND unmodeled `printf` and `fopen64@GLIBC_2.2.5`.
    let elf = parse_readelf_syms(
        r#"
   Num:    Value          Size Type    Bind   Vis      Ndx Name
     1: 0000000000000000    32 FUNC    GLOBAL DEFAULT    1 my_api
     2: 0000000000000000     0 NOTYPE  GLOBAL DEFAULT  UND malloc
     3: 0000000000000000     0 NOTYPE  GLOBAL DEFAULT  UND lseek64@GLIBC_2.2.5
     4: 0000000000000000     0 NOTYPE  GLOBAL DEFAULT  UND vsnprintf
     5: 0000000000000000     0 NOTYPE  GLOBAL DEFAULT  UND __stack_chk_fail
     6: 0000000000000000     0 NOTYPE  GLOBAL DEFAULT  UND __errno_location
     7: 0000000000000000     0 NOTYPE  GLOBAL DEFAULT  UND printf@GLIBC_2.2.5
     8: 0000000000000000     0 NOTYPE  GLOBAL DEFAULT  UND fopen64@GLIBC_2.2.5
"#,
    );

    let res = audit_project_with_elf(
        &tmp.path,
        "Demo",
        &lake,
        &libc,
        &manifest,
        Some(&elf),
        vec!["libdemo.a".into()],
        true,
        true,
    )
    .unwrap();
    assert!(!res.passed());
    assert_eq!(res.modeled_imports, vec!["lseek64", "malloc", "vsnprintf"]);
    assert_eq!(res.runtime_imports, vec!["__errno_location", "__stack_chk_fail"]);
    assert_eq!(res.unmodeled_imports, vec!["fopen64", "printf"]);
}

#[test]
fn test_orphan_contract_detected_in_lean_and_elf_modes() {
    let tmp = TempDir::new("orphan");
    let code = r#"
c_tu_begin tTU "t.c"
c_fn int real_api(void)
  requires true;
  ensures true;
{ return 0; }
c_tu_end tTU
"#;
    // Typo `real_api_typo_contract` wired into allContracts
    let root_lean = "def allContracts := [real_api_contract, real_api_typo_contract]\n";
    setup_minimal_repo(&tmp, "OrphanProj", code, root_lean, true);

    let libc = parse_libc_model(&tmp.path.join(LIBC_MODEL_REL)).unwrap();
    let lake = parse_lakefile(&tmp.path.join("lakefile.toml")).unwrap();
    let manifest = ExclusionsManifest::default();

    // Static-Lean mode catches the typo contract
    let res_lean = audit_project(
        &tmp.path, "OrphanProj", &lake, &libc, &manifest, &[], true, true,
    )
    .unwrap();
    assert!(!res_lean.passed());
    assert_eq!(res_lean.orphan_contracts, vec!["real_api_typo"]);

    // ELF mode catches upstream rename even when Lean still has `real_api`
    let root_clean = "def allContracts := tTUContracts\n";
    tmp.write("lean/projects/OrphanProj.lean", root_clean);
    let renamed_elf = parse_readelf_syms(
        r#"
   Num:    Value          Size Type    Bind   Vis      Ndx Name
     1: 0000000000000000    32 FUNC    GLOBAL DEFAULT    1 real_api_v2
"#,
    );
    let res_elf = audit_project_with_elf(
        &tmp.path,
        "OrphanProj",
        &lake,
        &libc,
        &manifest,
        Some(&renamed_elf),
        vec!["liborphan.a".into()],
        true,
        true,
    )
    .unwrap();
    assert!(!res_elf.passed());
    assert_eq!(res_elf.orphan_contracts, vec!["real_api"]);
    assert_eq!(res_elf.unaccounted_funcs, vec!["real_api_v2"]);
}

// ---------------------------------------------------------------------------
// 3. JSON parser & serializer tests
// ---------------------------------------------------------------------------

#[test]
fn test_json_parse_and_roundtrip() {
    let input = r#"{
  "flag": true,
  "empty": null,
  "num": 42,
  "neg": -7,
  "text": "hello \"world\"\n\t\u0041",
  "arr": [1, "two", false, {"nested": []}]
}"#;
    let parsed = json::parse(input).expect("parse valid JSON");
    let obj = parsed.as_object().unwrap();
    assert_eq!(obj.get("flag"), Some(&JsonValue::Bool(true)));
    assert_eq!(obj.get("empty"), Some(&JsonValue::Null));
    assert_eq!(obj.get("num"), Some(&JsonValue::Int(42)));
    assert_eq!(obj.get("neg"), Some(&JsonValue::Int(-7)));
    assert_eq!(
        obj.get("text").and_then(JsonValue::as_str),
        Some("hello \"world\"\n\tA")
    );

    let serialized = json::to_pretty_string(&parsed);
    let reparsed = json::parse(&serialized).expect("round-trip JSON");
    assert_eq!(parsed, reparsed);

    let unicode = r#"{"é中😀":"😀中é\uD83D\uDE00"}"#;
    let parsed = json::parse(unicode).unwrap();
    assert_eq!(parsed.as_object().unwrap()["é中😀"].as_str(), Some("😀中é😀"));
    assert_eq!(json::parse(&json::to_pretty_string(&parsed)).unwrap(), parsed);
    assert!(json::parse(r#""\u123中""#).is_err());

    assert!(json::parse("{bad}").is_err());
    assert!(json::parse("[1, 2,]").is_err());
    assert!(json::parse("123 trailing").is_err());
}

// ---------------------------------------------------------------------------
// 4. Real repository integration tests (Machine/Libc.lean + lean/projects/*)
// ---------------------------------------------------------------------------

#[test]
fn test_real_machine_libc_lean_parsing() {
    let root = repo_root();
    let libc = parse_libc_model(&root.join(LIBC_MODEL_REL)).expect("parse real Machine/Libc.lean");
    let expected: BTreeSet<String> = [
        "calloc", "close", "fcntl", "free", "lseek", "lseek64", "malloc", "memchr", "memcmp",
        "memcpy", "memmove", "memset", "open", "read", "snprintf", "strerror", "strlen",
        "vsnprintf", "write",
    ]
    .into_iter()
    .map(String::from)
    .collect();
    assert_eq!(libc, expected);
}

#[test]
fn test_real_repo_all_projects_audit_passes_strict() {
    let root = repo_root();
    let libc = parse_libc_model(&root.join(LIBC_MODEL_REL)).unwrap();
    let lake = parse_lakefile(&root.join("lakefile.toml")).unwrap();
    let manifest = ExclusionsManifest::load(&root.join(DEFAULT_EXCLUSIONS_REL)).unwrap();

    let projects = discover_projects(&root).unwrap();
    assert!(projects.len() >= 14, "expected >=14 projects, found {:?}", projects);
    assert!(projects.contains(&"Zlib".to_string()));
    assert!(projects.contains(&"Libpsl".to_string()));
    assert!(projects.contains(&"Example".to_string()));

    let mut results = Vec::new();
    for proj in &projects {
        let r = audit_project(&root, proj, &lake, &libc, &manifest, &[], true, false).unwrap();
        assert!(
            r.passed(),
            "expected project {} to pass --all --strict, got failures: {:?}",
            proj,
            r.strict_failures
        );
        results.push(r);
    }

    // Verify exact Zlib numbers matching docs/SAFETY.md
    let zlib = results.iter().find(|r| r.project == "Zlib").unwrap();
    assert_eq!(zlib.proof_status, "proved");
    assert_eq!(zlib.library_scope, "full");
    assert_eq!(zlib.exported_funcs.len(), 95);
    assert_eq!(zlib.contracted_public.len(), 86);
    assert_eq!(zlib.exported_objects.len(), 3);
    assert_eq!(zlib.excluded_exports.len(), 12); // 9 undocumented funcs + 3 const objects
    assert!(zlib.unaccounted_exports.is_empty());
    assert!(zlib.orphan_contracts.is_empty());
    assert!(zlib.unmodeled_imports.is_empty());
    assert_eq!(zlib.modeled_imports.len(), 17);

    // Verify Libpsl status & counts
    let libpsl = results.iter().find(|r| r.project == "Libpsl").unwrap();
    assert_eq!(libpsl.proof_status, "proved");
    assert_eq!(libpsl.library_scope, "full");
    assert_eq!(libpsl.exported_funcs.len(), 24);
    assert_eq!(libpsl.contracted_public.len(), 24);
    assert_eq!(libpsl.contracted_internal, vec!["psl_strdup"]);
    assert!(libpsl.unaccounted_exports.is_empty());
    assert!(libpsl.orphan_contracts.is_empty());
    assert_eq!(libpsl.external_imports.len(), 20);
    assert_eq!(libpsl.modeled_imports.len(), 6);
    assert_eq!(libpsl.unmodeled_imports.len(), 14);
    assert_eq!(libpsl.project_external_modeled.len(), 14);

    // Verify JSON and Markdown outputs render validly
    let json_str = format_json(&results, &libc, &root.join(LIBC_MODEL_REL));
    let parsed = json::parse(&json_str).expect("valid JSON output");
    assert_eq!(
        parsed
            .as_object()
            .unwrap()
            .get("summary")
            .and_then(JsonValue::as_object)
            .unwrap()
            .get("failed"),
        Some(&JsonValue::Int(0))
    );
    let md = format_markdown(&results, &libc);
    assert!(md.contains("| Zlib | proved |"));
    assert!(md.contains("| Libpsl | proved |"));
    assert!(md.contains("| Brotli | proved (subset) |"));

    // Verify CLI --all --strict exits 0
    let exit = run_cli(&[
        "--root".into(),
        root.display().to_string(),
        "--all".into(),
        "--no-elf".into(),
        "--strict".into(),
    ])
    .unwrap();
    assert_eq!(exit, ExitCode::SUCCESS);
}

#[test]
fn test_real_zlib_without_exclusions_catches_9_undocumented_exports() {
    let root = repo_root();
    let libc = parse_libc_model(&root.join(LIBC_MODEL_REL)).unwrap();
    let lake = parse_lakefile(&root.join("lakefile.toml")).unwrap();
    let empty_manifest = ExclusionsManifest::default();

    let zlib = audit_project(
        &root, "Zlib", &lake, &libc, &empty_manifest, &[], true, true,
    )
    .unwrap();
    assert!(!zlib.passed());
    assert_eq!(
        zlib.unaccounted_funcs,
        vec![
            "deflateResetKeep",
            "get_crc_table",
            "gzvprintf",
            "inflateCodesUsed",
            "inflateResetKeep",
            "inflateSyncPoint",
            "inflateUndermine",
            "inflateValidate",
            "zError",
        ]
    );
    assert_eq!(
        zlib.unaccounted_objects,
        vec!["deflate_copyright", "inflate_copyright", "z_errmsg"]
    );
}

// ---------------------------------------------------------------------------
// 5. End-to-end real compiled ELF archive test (clang/cc + ar + readelf -Ws)
// ---------------------------------------------------------------------------

fn find_c_compiler() -> Option<&'static str> {
    for cand in ["clang", "cc", "gcc"] {
        if Command::new(cand).arg("--version").output().is_ok() {
            return Some(cand);
        }
    }
    None
}

#[test]
fn test_end_to_end_real_compiled_archive_readelf() {
    let Some(cc) = find_c_compiler() else {
        return; // skip only if host has no C compiler
    };
    let tmp = TempDir::new("real_elf");
    let a_c = tmp.write(
        "a.c",
        r#"
#include <stdlib.h>
extern int cross_hidden(int x);
extern int cross_pub(int x);
static int tu_local(int x) { return x + 1; }
void *alloc_entry(size_t n) { return malloc(n); }
void free_entry(void *p) { free(p); }
int public_entry(int n) {
    return cross_hidden(tu_local(n)) + cross_pub(n);
}
__attribute__((weak)) int weak_entry(int n) { return n * 2; }
"#,
    );
    let b_c = tmp.write(
        "b.c",
        r#"
extern int puts(const char *s);
const char exported_banner[] = "hello";
__attribute__((visibility("hidden"))) int cross_hidden(int x) { return x + 3; }
int cross_pub(int x) { return puts(exported_banner) + x; }
"#,
    );
    let a_o = tmp.path.join("a.o");
    let b_o = tmp.path.join("b.o");
    let archive = tmp.path.join("librealtest.a");

    for (src, obj) in [(&a_c, &a_o), (&b_c, &b_o)] {
        let status = Command::new(cc)
            .args(["-O2", "-c", "-fno-stack-protector"])
            .arg(src)
            .arg("-o")
            .arg(obj)
            .status()
            .expect("compile C test object");
        assert!(status.success(), "failed compiling {}", src.display());
    }
    let ar_status = Command::new("ar")
        .args(["rcs"])
        .arg(&archive)
        .arg(&a_o)
        .arg(&b_o)
        .status()
        .expect("create test archive");
    assert!(ar_status.success());

    let tbl = run_readelf_syms(&archive).expect("run readelf -Ws on test archive");
    assert_eq!(
        tbl.exported_funcs,
        BTreeSet::from([
            "alloc_entry".to_string(),
            "cross_pub".to_string(),
            "free_entry".to_string(),
            "public_entry".to_string(),
            "weak_entry".to_string(),
        ])
    );
    assert_eq!(
        tbl.exported_objects,
        BTreeSet::from(["exported_banner".to_string()])
    );
    assert!(tbl.hidden_symbols.contains("cross_hidden"));
    assert!(!tbl.all_exports().contains("cross_hidden"));
    assert!(!tbl.all_exports().contains("tu_local"));

    // Internal cross-object calls (`cross_hidden`, `cross_pub`) MUST be resolved!
    let imports = tbl.external_imports();
    assert!(!imports.contains("cross_hidden"));
    assert!(!imports.contains("cross_pub"));
    assert!(imports.contains("malloc"));
    assert!(imports.contains("free"));
    assert!(imports.contains("puts"));

    // Cross-check against real Machine/Libc.lean: `puts` must be flagged unmodeled!
    let root = repo_root();
    let libc = parse_libc_model(&root.join(LIBC_MODEL_REL)).unwrap();
    let manifest = ExclusionsManifest::load(&root.join(DEFAULT_EXCLUSIONS_REL)).unwrap();
    let res = super::audit::audit_archive_standalone(&[archive], &libc, &manifest).unwrap();
    assert!(res.modeled_imports.contains(&"malloc".to_string()));
    assert!(res.modeled_imports.contains(&"free".to_string()));
    assert!(res.unmodeled_imports.contains(&"puts".to_string()));
    assert!(!res.passed());
}
