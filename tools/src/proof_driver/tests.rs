//! Unit and integration tests for `proof-driver`.

use std::fs;
use std::path::PathBuf;
use std::time::{SystemTime, UNIX_EPOCH};

use super::classify::{classify_bottom_up, extract_all_features, Tier};
use super::dag::{build_call_graph_and_waves, dag_library_to_json};
use super::dedup::{dedup_library_to_json, deduplicate_library, emit_dedup_plan, DedupKind};
use super::harvest::{
    inject_contracts_in_tu_source, map_diagnostics_to_failing_cids, parse_lean_error_diagnostics,
    render_verus_contract, run_harvest, tu_has_unsupported_init_globals, FnLineSpan,
    HarvestCandidate, HarvestConfig, LocalPredKind,
};
use super::json::{self, to_pretty_string};
use super::parser::{parse_source, tokenize, TokKind};
use super::synth::{
    synthesize_all_specs, synthesize_library, synthesize_pcm_spec, ContractSummary,
    ReturnContractKind, SynthMode,
};
use super::verify::{check_soundness, parse_proc_status};

fn temp_test_dir(tag: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let p = std::env::temp_dir().join(format!("proof_driver_test_{}_{}", tag, nanos));
    fs::create_dir_all(&p).unwrap();
    p
}

#[test]
fn test_lexer_comments_strings_decrements_and_guillemets() {
    let src = r#"
import Foo.Code.«log.c»
/- outer /- nested comment with "quotes" and c_fn fake() {} -/ still outer -/
-- Lean line comment with c_fn fake2() {}
/* C block comment */
// C line comment
c_fn int dec_test(int x) {
  int y = x--;
  --y;
  const char *s = "not /* a comment */ and \"escaped\" { }";
  char c = '\n';
  return y + (int)c + (int)s[0];
}
"#;
    let toks = tokenize(src);
    // Ensure fake comments are completely stripped
    assert!(!toks.iter().any(|t| t.text(src) == "fake" || t.text(src) == "fake2"));
    // Ensure both C decrements (`x--` and `--y`) are preserved as MinusMinus
    let mm_count = toks.iter().filter(|t| t.kind == TokKind::MinusMinus).count();
    assert_eq!(mm_count, 2, "C decrements must not be stripped as Lean comments");
    // Ensure guillemet token is preserved
    assert!(toks.iter().any(|t| t.kind == TokKind::Guillemet && t.text(src) == "«log.c»"));
    // Ensure string and char literals are single tokens
    assert!(toks.iter().any(|t| t.kind == TokKind::StringLit));
    assert!(toks.iter().any(|t| t.kind == TokKind::CharLit && t.text(src) == "'\\n'"));

    let unit = parse_source(
        src,
        PathBuf::from("dec.c.lean"),
        "Test".to_string(),
        "Test.Code.«dec.c»".to_string(),
    );
    assert_eq!(unit.functions.len(), 1);
    assert_eq!(unit.functions[0].name, "dec_test");
}

#[test]
fn test_parser_structs_unions_typedefs_fnptr_and_contracts() {
    let src = r#"
namespace Test.Pkg
open C99
c_tu_begin sampleTU "src/sample.c"
c_link_alias local := static
c_define_const VER_STR := "1.2.3"
c_define_const FLAG_MASK := (1 << 4) | 3

c_typedef enum my_err {
  ERR_OK = 0,
  ERR_FAIL = -1
} my_err_t;

c_struct complex_s {
  int flags : 4;
  union {
    int a;
    long b;
  } u;
  unsigned char buf[16];
  int (*cb)(void *);
  unsigned long count;
  const char *label;
};
c_typedef struct complex_s complex_t;
c_typedef complex_t *complex_p;

c_global static int g_level = 0;

c_fn local int get_count(const complex_t *s, int (*cmp)(const void *, const void *))
  requires true;
  modifies nothing;
  ensures true;
{
  return (int)s->count;
}
"#;
    let unit = parse_source(
        src,
        PathBuf::from("sample.c.lean"),
        "Test".to_string(),
        "Test.Code.«sample.c»".to_string(),
    );
    assert_eq!(unit.namespace, "Test.Pkg");
    assert_eq!(unit.tu_name, "sampleTU");
    assert_eq!(unit.source_c_path, "src/sample.c");
    assert_eq!(unit.define_consts.len(), 2);
    assert_eq!(unit.define_consts[0].str_val.as_deref(), Some("1.2.3"));
    assert_eq!(unit.define_consts[1].int_val, Some(19));

    assert_eq!(unit.enums.len(), 1);
    assert!(!unit.enums[0].is_unsigned);
    assert_eq!(unit.enums[0].items, vec![("ERR_OK".into(), 0), ("ERR_FAIL".into(), -1)]);

    assert_eq!(unit.structs.len(), 1);
    let st = &unit.structs[0];
    assert_eq!(st.tag, "complex_s");
    assert!(st.has_bitfield);
    assert!(st.has_nested_agg);
    assert_eq!(st.bitfield_names, vec!["flags"]);
    // Untouched bitfields/nested unions/arrays/fnptrs are skipped while scalar fields survive!
    let fnames: Vec<&str> = st.fields.iter().map(|f| f.name.as_str()).collect();
    assert_eq!(fnames, vec!["count", "label"]);

    assert_eq!(unit.functions.len(), 1);
    let f = &unit.functions[0];
    assert_eq!(f.name, "get_count");
    assert!(f.is_static);
    assert_eq!(f.ret_type, "int");
    assert_eq!(f.params.len(), 2);
    assert!(f.params[0].is_ptr);
    assert!(f.params[1].is_fn_ptr);
    assert_eq!(f.params[1].name, "cmp");
    assert_eq!(f.requires.len(), 1);
    assert_eq!(f.modifies.len(), 1);
    assert_eq!(f.ensures.len(), 1);
}

#[test]
fn test_canonical_dedup_identical_inline_vs_distinct_static_collision() {
    let tu1 = r#"
c_tu_begin tu1 "a.c"
c_fn static inline int shared_add(int a, int b) {
  /* comment variant 1 */
  return a + b;
}
c_fn static int local_helper(int x) {
  return x + 1;
}
c_fn int entry_a(int x) {
  return shared_add(local_helper(x), 2);
}
"#;
    let tu2 = r#"
c_tu_begin tu2 "b.c"
c_fn static inline int shared_add(int a, int b) {
  // comment variant 2 and extra spaces
  return   a+b ;
}
c_fn static int local_helper(int x) {
  return x * 3;
}
c_fn int entry_b(int x) {
  return shared_add(local_helper(x), 4);
}
"#;
    let u1 = parse_source(tu1, PathBuf::from("a.c.lean"), "Demo".into(), "Demo.Code.«a.c»".into());
    let u2 = parse_source(tu2, PathBuf::from("b.c.lean"), "Demo".into(), "Demo.Code.«b.c»".into());
    assert_eq!(
        u1.functions[0].normalized_body_hash,
        u2.functions[0].normalized_body_hash,
        "FNV-1a hash must normalize whitespace and comments identically"
    );
    assert_ne!(
        u1.functions[1].normalized_body_hash,
        u2.functions[1].normalized_body_hash,
        "distinct static bodies must produce different FNV-1a hashes"
    );

    let dedup = deduplicate_library("Demo".into(), vec![u1, u2]);
    assert_eq!(dedup.raw_fn_instances, 6);
    assert_eq!(dedup.unique_count(), 5); // shared_add (1) + 2 distinct local_helper + entry_a + entry_b
    assert_eq!(dedup.shared_inline_unique(), 1);
    assert_eq!(dedup.shared_inline_raw_copies(), 2);
    assert_eq!(dedup.name_collisions.len(), 1);
    assert_eq!(dedup.name_collisions[0].name, "local_helper");
    assert_eq!(dedup.name_collisions[0].variants.len(), 2);

    let shared = dedup
        .canonical_fns
        .iter()
        .find(|f| f.rep.name == "shared_add")
        .unwrap();
    assert_eq!(shared.kind, DedupKind::SharedHeaderInline);
    assert_eq!(shared.occurrences.len(), 2);

    // Check TU-scoped static call resolution in DAG!
    let mut analyses = extract_all_features(&dedup, 2);
    let dag = build_call_graph_and_waves(&dedup, &mut analyses);
    classify_bottom_up(&dedup, &dag, &mut analyses);

    let entry_a_id = dedup.canonical_fns.iter().position(|f| f.rep.name == "entry_a").unwrap();
    let entry_b_id = dedup.canonical_fns.iter().position(|f| f.rep.name == "entry_b").unwrap();
    let helper_a_id = dedup
        .canonical_fns
        .iter()
        .position(|f| f.rep.name == "local_helper" && f.rep.tu_name == "tu1")
        .unwrap();
    let helper_b_id = dedup
        .canonical_fns
        .iter()
        .position(|f| f.rep.name == "local_helper" && f.rep.tu_name == "tu2")
        .unwrap();
    assert!(analyses[entry_a_id].internal_call_ids.contains(&helper_a_id));
    assert!(!analyses[entry_a_id].internal_call_ids.contains(&helper_b_id));
    assert!(analyses[entry_b_id].internal_call_ids.contains(&helper_b_id));
    assert!(!analyses[entry_b_id].internal_call_ids.contains(&helper_a_id));

    // Check dedup plan emission & valid JSON
    let tmp = temp_test_dir("dedup");
    let plan_file = emit_dedup_plan(&dedup, &tmp).unwrap();
    let plan_txt = fs::read_to_string(&plan_file).unwrap();
    let parsed = json::parse(&plan_txt).unwrap();
    assert_eq!(
        parsed
            .as_object()
            .unwrap()
            .get("summary")
            .unwrap()
            .as_object()
            .unwrap()
            .get("raw_fn_instances")
            .unwrap()
            .as_i64(),
        Some(6)
    );
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_tarjan_scc_mutual_recursion_and_waves() {
    let src = r#"
c_tu_begin dagTU "dag.c"
c_fn int leaf(int x) { return x + 1; }
c_fn int mid(int x) { return leaf(x) * 2; }
c_fn int top(int x) { return mid(x) + 3; }
c_fn int fact(int n) { if (n <= 1) return 1; return n * fact(n - 1); }
c_fn int is_even(int n) { if (n == 0) return 1; return is_odd(n - 1); }
c_fn int is_odd(int n) { if (n == 0) return 0; return is_even(n - 1) + leaf(0); }
c_fn int parity_wrap(int n) { return is_even(n); }
"#;
    let u = parse_source(src, PathBuf::from("dag.c.lean"), "Dag".into(), "Dag.Code.«dag.c»".into());
    let dedup = deduplicate_library("Dag".into(), vec![u]);
    let mut analyses = extract_all_features(&dedup, 1);
    let dag = build_call_graph_and_waves(&dedup, &mut analyses);
    classify_bottom_up(&dedup, &dag, &mut analyses);

    let find = |name: &str| {
        let idx = dedup.canonical_fns.iter().position(|f| f.rep.name == name).unwrap();
        &analyses[idx]
    };

    assert_eq!(find("leaf").wave, 0);
    assert!(!find("leaf").is_recursive);
    assert_eq!(find("mid").wave, 1);
    assert_eq!(find("top").wave, 2);

    assert!(find("fact").is_recursive);
    assert_eq!(find("fact").tier, Tier::C4);

    assert!(find("is_even").is_recursive);
    assert!(find("is_odd").is_recursive);
    assert_eq!(find("is_even").scc_id, find("is_odd").scc_id);
    // Mutual cycle depends on `leaf` (wave 0), so cycle is at wave 1 and `parity_wrap` is wave 2
    assert_eq!(find("is_even").wave, 1);
    assert_eq!(find("parity_wrap").wave, 2);

    assert_eq!(dag.recursive_sccs.len(), 2);
    assert!(dag.recursive_sccs.iter().any(|r| !r.is_mutual && r.members.len() == 1));
    assert!(dag.recursive_sccs.iter().any(|r| r.is_mutual && r.members.len() == 2));

    let j = dag_library_to_json(&dedup, &dag, &analyses);
    let txt = to_pretty_string(&j);
    assert!(json::parse(&txt).is_ok());
}

#[test]
fn test_classify_c0_to_c5_and_has_star_write_regression() {
    let src = r#"
c_tu_begin clsTU "cls.c"
c_struct box_s { int v; };
c_typedef struct box_s box_t;

c_fn int pure_mul(int d) {
  return 75 * (d < 26);
}

c_fn int get_box(const box_t *b) {
  return b->v;
}

c_fn void guarded_write(int *p) {
  if (p != NULL) *p = 42;
}

c_fn void free_wrap(void *p) {
  free(p);
}

c_fn int counted_scan_no_false_star_write(const unsigned int *s, unsigned long n) {
  const unsigned int * s_end = s + n;
  unsigned int acc = 0;
  while (s < s_end) {
    acc += *s;
    s++;
  }
  return (int)acc;
}

c_fn int nested_loop_c4(int n) {
  int s = 0;
  for (int i = 0; i < n; i++) {
    for (int j = 0; j < n; j++) {
      s += i + j;
    }
  }
  return s;
}

c_fn void variadic_stdio_c5(const char *fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  vprintf(fmt, ap);
  va_end(ap);
}
"#;
    let u = parse_source(src, PathBuf::from("cls.c.lean"), "Cls".into(), "Cls.Code.«cls.c»".into());
    let dedup = deduplicate_library("Cls".into(), vec![u]);
    let mut analyses = extract_all_features(&dedup, 1);
    let dag = build_call_graph_and_waves(&dedup, &mut analyses);
    classify_bottom_up(&dedup, &dag, &mut analyses);

    let find = |name: &str| {
        let idx = dedup.canonical_fns.iter().position(|f| f.rep.name == name).unwrap();
        &analyses[idx]
    };

    // Binary multiplication `75 * (d < 26)` is NOT a pointer deref
    let pm = find("pure_mul");
    assert!(!pm.features.has_ptr_deref);
    assert!(!pm.features.has_ptr_write);
    assert_eq!(pm.tier, Tier::C0);

    // Struct getter is C1
    assert_eq!(find("get_box").tier, Tier::C1);

    // `if (p != NULL) *p = 42;` MUST detect unary star write & null guard
    let gw = find("guarded_write");
    assert!(gw.features.has_ptr_write);
    assert!(gw.features.has_null_guard);
    assert_eq!(gw.tier, Tier::C1);

    // Thin free wrapper is C2
    assert_eq!(find("free_wrap").tier, Tier::C2);

    // Regression test: `const unsigned int * s_end = s + n;` MUST NOT set `has_ptr_write`!
    let cs = find("counted_scan_no_false_star_write");
    assert!(!cs.features.has_ptr_write, "pointer decl must not be misclassified as star write");
    assert_eq!(cs.features.loop_count, 1);
    assert_eq!(cs.tier, Tier::C3);

    // Nested loop is C4
    assert_eq!(find("nested_loop_c4").tier, Tier::C4);

    // Variadic + stdio is C5
    assert_eq!(find("variadic_stdio_c5").tier, Tier::C5);
    assert_eq!(find("variadic_stdio_c5").tier.legacy_name(), "CLASS_4_HARD");
}

#[test]
fn test_pcm_synthesis_all_patterns_and_soundness() {
    let src = r#"
namespace Synth.Test
open C99
c_tu_begin sTU "s.c"
c_define_const MY_VER := "2.0.0"

c_struct range_s {
  int flags : 2;
  unsigned char pad[8];
  unsigned long begin;
  unsigned long end;
};
c_typedef struct range_s range_t;

c_global static int g_cfg = 0;

c_fn unsigned max_u(unsigned a, unsigned b) {
  return a > b ? a : b;
}

c_fn const char *get_ver(void) {
  return MY_VER;
}

c_fn const char *opt_ver(int req) {
  if (req <= 1) return "1.0";
  return NULL;
}

c_fn void set_cfg(int v) {
  g_cfg = v;
}

c_fn int get_cfg(void) {
  return g_cfg;
}

c_fn unsigned long range_len(const range_t *r) {
  return r->end - r->begin;
}

c_fn unsigned long range_begin_opt(const range_t *r) {
  if (!r) return 0;
  return r->begin;
}

c_fn void range_init(range_t *r, unsigned long begin, unsigned long end) {
  r->begin = begin;
  r->end = end;
}

c_fn int range_eq(const range_t *a, const range_t *b) {
  return a->begin == b->begin && a->end == b->end;
}

c_fn int load_i32(const int *p) {
  return *p;
}

c_fn void store_i32(int *p, int v) {
  *p = v;
}
"#;
    let u = parse_source(src, PathBuf::from("s.c.lean"), "Synth".into(), "Synth.Code.«s.c»".into());
    let dedup = deduplicate_library("Synth".into(), vec![u]);
    let mut analyses = extract_all_features(&dedup, 1);
    let dag = build_call_graph_and_waves(&dedup, &mut analyses);
    classify_bottom_up(&dedup, &dag, &mut analyses);

    let check_pat = |name: &str, expected_pat: &str| {
        let idx = dedup.canonical_fns.iter().position(|f| f.rep.name == name).unwrap();
        let sp = synthesize_pcm_spec(&dedup.canonical_fns[idx], &analyses[idx], &dedup);
        assert!(sp.is_provable, "{} should be provable", name);
        assert_eq!(sp.pattern, expected_pat, "pattern mismatch for {}", name);
        assert!(
            check_soundness(&sp.spec_code).is_none() && check_soundness(&sp.body_code).is_none(),
            "synthesized proof for {} must contain zero sorry/admit/axiom",
            name
        );
        assert!(
            sp.spec_code.contains("\n  paramTys :=") && sp.body_code.contains("\n  pcm_"),
            "synthesized Lean for {} must preserve 2-space tactic/field indentation",
            name
        );
        sp
    };

    check_pat("max_u", "c0_leaf_pcm");
    let gv = check_pat("get_ver", "c0_str_leaf_pcm");
    assert!(gv.spec_code.contains("CStrVal rv Frac.full bs"));
    let ov = check_pat("opt_ver", "c0_str_opt_leaf_pcm");
    assert!(ov.spec_code.contains("por ⌜rv = .null⌝"));
    let sc = check_pat("set_cfg", "c1_global_set_pcm");
    assert!(sc.spec_code.contains("PointsToAny") && sc.spec_code.contains("PointsToRW"));
    check_pat("get_cfg", "c1_global_get_pcm");
    let rl = check_pat("range_len", "c1_struct_multi_get_pcm");
    assert!(rl.spec_code.contains("o + off_end < ptrDiffLimit"));
    let rbo = check_pat("range_begin_opt", "c1_null_struct_get_pcm");
    assert!(rbo.spec_code.contains("OptStruct"));
    let ri = check_pat("range_init", "c1_struct_multi_set_pcm");
    assert!(ri.spec_code.contains("PointsToAny") && ri.spec_code.contains("PointsToRW"));
    check_pat("range_eq", "c1_multi_struct_get_pcm");
    check_pat("load_i32", "c1_scalar_ptr_get_pcm");
    let si = check_pat("store_i32", "c1_scalar_ptr_set_pcm");
    assert!(si.spec_code.contains("PointsToAny") && si.spec_code.contains("PointsToRW"));

    // End-to-end synthesize_library & manifest JSON check
    let tmp = temp_test_dir("synth");
    let report = synthesize_library(&dedup, &analyses, &tmp, SynthMode::PerFn, 2).unwrap();
    assert_eq!(report.synthesized_total, 11);
    assert_eq!(report.generated_files.len(), 11);
    let mtxt = fs::read_to_string(&report.manifest_path).unwrap();
    let mjson = json::parse(&mtxt).unwrap();
    assert_eq!(
        mjson.as_object().unwrap().get("synthesized_total").unwrap().as_i64(),
        Some(11)
    );
    for fpath in &report.generated_files {
        let code = fs::read_to_string(fpath).unwrap();
        assert!(check_soundness(&code).is_none());
    }
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_soundness_guard_and_proc_status_parser() {
    assert!(check_soundness("-- sorry in comment\n/- axiom in block comment -/\ndef s := \"sorry\"").is_none());
    assert!(check_soundness("theorem t : True := by sorry").is_some());
    assert!(check_soundness("theorem t : True := by admit").is_some());
    assert!(check_soundness("axiom bad : False").is_some());
    assert!(check_soundness("private axiom bad : False").is_some());

    let proc_sample = "Name:\tlean\nState:\tR (running)\nTgid:\t1234\nPid:\t1234\nPPid:\t1000\nVmPeak:\t2048000 kB\nVmRSS:\t1536000 kB\n";
    let (ppid, rss_kb) = parse_proc_status(proc_sample);
    assert_eq!(ppid, Some(1000));
    assert_eq!(rss_kb, 1_536_000);
}

#[test]
fn test_dedup_json_roundtrip() {
    let src = "c_tu_begin t \"t.c\"\nc_fn int f(void) { return 1; }\n";
    let u = parse_source(src, PathBuf::from("t.c.lean"), "T".into(), "T.Code.«t.c»".into());
    let dedup = deduplicate_library("T".into(), vec![u]);
    let j = dedup_library_to_json(&dedup, 10);
    let s = to_pretty_string(&j);
    let parsed = json::parse(&s).unwrap();
    assert_eq!(
        parsed.as_object().unwrap().get("library").unwrap().as_str(),
        Some("T")
    );
}

#[test]
fn test_fnptr_and_cyclic_typedef_no_oom() {
    let src = r#"
c_tu_begin fnptr "fnptr.c"
c_typedef void * (*alloc_fn)(void *, unsigned long);
c_typedef void * (*self_fn)(self_fn *, int);
c_typedef b_t * a_t;
c_typedef a_t * b_t;
c_struct S {
  alloc_fn alloc;
  self_fn cb;
  int (*mat)[8];
  unsigned int len;
};
c_fn unsigned int get_len(const struct S *s) {
  return s->len;
}
"#;
    let u = parse_source(src, PathBuf::from("fnptr.c.lean"), "FnPtr".into(), "FnPtr.Code.«fnptr.c»".into());
    let dedup = deduplicate_library("FnPtr".into(), vec![u]);
    let mut analyses = extract_all_features(&dedup, 1);
    let dag = build_call_graph_and_waves(&dedup, &mut analyses);
    classify_bottom_up(&dedup, &dag, &mut analyses);

    // Direct calls must terminate immediately with bounded output.
    let (c1, sk1) = super::synth::c_type_to_lean_cty("alloc_fn", &dedup.decls, 0);
    assert_eq!(c1, ".void");
    assert!(sk1.is_none());
    let (c2, sk2) = super::synth::c_type_to_lean_cty("self_fn", &dedup.decls, 0);
    assert_eq!(c2, ".void");
    assert!(sk2.is_none());
    let (c3, _) = super::synth::c_type_to_lean_cty("a_t", &dedup.decls, 0);
    assert!(!c3.is_empty());
    let (c4, sk4) = super::synth::c_type_to_lean_cty("int (*)[8]", &dedup.decls, 0);
    assert_eq!(c4, ".void");
    assert!(sk4.is_none());

    // Struct getter on a struct containing function-pointer fields synthesizes cleanly.
    let idx = dedup.canonical_fns.iter().position(|f| f.rep.name == "get_len").unwrap();
    let sp = synthesize_pcm_spec(&dedup.canonical_fns[idx], &analyses[idx], &dedup);
    assert!(sp.is_provable);
    assert_eq!(sp.pattern, "c1_struct_get_pcm");
}

#[test]
fn test_regression_union_multi_field_not_vacuous() {
    let src = r#"
c_tu_begin utu "u.c"
c_union val_u {
  int i;
  unsigned long u;
};
c_typedef union val_u val_t;

c_fn void union_set_both(val_t *p, int i, unsigned long u) {
  p->i = i;
  p->u = u;
}

c_fn unsigned long union_read_both(const val_t *p) {
  return (unsigned long)p->i + p->u;
}

c_fn int union_cmp_both(const val_t *a, const val_t *b) {
  return a->i == b->i && a->u == b->u;
}

c_fn void union_set_one(val_t *p, int i) {
  p->i = i;
}

c_fn int union_get_one(const val_t *p) {
  return p->i;
}
"#;
    let u = parse_source(src, PathBuf::from("u.c.lean"), "U".into(), "U.Code.«u.c»".into());
    let dedup = deduplicate_library("U".into(), vec![u]);
    let mut analyses = extract_all_features(&dedup, 1);
    let dag = build_call_graph_and_waves(&dedup, &mut analyses);
    classify_bottom_up(&dedup, &dag, &mut analyses);

    let synth = |name: &str| {
        let idx = dedup.canonical_fns.iter().position(|f| f.rep.name == name).unwrap();
        synthesize_pcm_spec(&dedup.canonical_fns[idx], &analyses[idx], &dedup)
    };

    // Multi-field union access must NEVER synthesize disjoint `PointsTo* ∗ PointsTo*` (vacuous `False`!).
    let sb = synth("union_set_both");
    assert!(!sb.is_provable && sb.pattern == "template");
    let rb = synth("union_read_both");
    assert!(!rb.is_provable && rb.pattern == "template");
    let cb = synth("union_cmp_both");
    assert!(!cb.is_provable && cb.pattern == "template");

    // Single-field union getter/setter remains valid and synthesizable.
    let so = synth("union_set_one");
    assert!(so.is_provable && so.pattern == "c1_struct_set_pcm");
    assert!(so.spec_code.contains("PointsToAny"));
    let go = synth("union_get_one");
    assert!(go.is_provable && go.pattern == "c1_struct_get_pcm");
}

#[test]
fn test_regression_ternary_and_shortcircuit_null_guards() {
    let src = r#"
c_tu_begin ngtu "ng.c"
c_struct node_s {
  int val;
  void *ptr;
};
c_typedef struct node_s node_t;

c_fn int ternary_guard(const node_t *p) {
  return p ? p->val : 0;
}

c_fn int ternary_neq_guard(const node_t *p) {
  return (p != NULL) ? p->val : -1;
}

c_fn int and_guard(const node_t *p) {
  return p && p->val;
}

c_fn int or_guard(const node_t *p) {
  return !p || p->val;
}

c_fn int not_field_no_guard(const node_t *p) {
  return !p->val;
}
"#;
    let u = parse_source(src, PathBuf::from("ng.c.lean"), "Ng".into(), "Ng.Code.«ng.c»".into());
    let dedup = deduplicate_library("Ng".into(), vec![u]);
    let mut analyses = extract_all_features(&dedup, 1);
    let dag = build_call_graph_and_waves(&dedup, &mut analyses);
    classify_bottom_up(&dedup, &dag, &mut analyses);

    let check = |name: &str| {
        let idx = dedup.canonical_fns.iter().position(|f| f.rep.name == name).unwrap();
        let a = &analyses[idx];
        let sp = synthesize_pcm_spec(&dedup.canonical_fns[idx], a, &dedup);
        (a.features.has_null_guard, sp)
    };

    for fname in ["ternary_guard", "ternary_neq_guard", "and_guard", "or_guard"] {
        let (has_ng, sp) = check(fname);
        assert!(has_ng, "{} must detect null guard", fname);
        assert_eq!(sp.pattern, "c1_null_struct_get_pcm", "{} must use OptStruct, not non-null getter", fname);
        assert!(sp.spec_code.contains("OptStruct"));
    }

    // `!p->val` dereferences `p` unconditionally; must NOT be misclassified as a null guard on `p`.
    let (has_ng_not_field, sp_nf) = check("not_field_no_guard");
    assert!(!has_ng_not_field, "!p->val is not a null guard on p");
    assert_eq!(sp_nf.pattern, "c1_struct_get_pcm");
}

#[test]
fn test_regression_pure_setters_use_points_to_any_and_bool_width() {
    let src = r#"
c_tu_begin set_tu "set.c"
c_struct pair_s {
  int a;
  int b;
};
c_typedef struct pair_s pair_t;
c_global static int g_num = 0;

c_fn void set_pair(pair_t *p, int a, int b) {
  p->a = a;
  p->b = b;
}

c_fn void set_pair_read_first(pair_t *p, int a, int b) {
  int old = p->a;
  p->a = a;
  p->b = b;
  (void)old;
}

c_fn void set_scalar(int *p, int v) {
  *p = v;
}

c_fn void set_global(int v) {
  g_num = v;
}
"#;
    let u = parse_source(src, PathBuf::from("set.c.lean"), "Set".into(), "Set.Code.«set.c»".into());
    let dedup = deduplicate_library("Set".into(), vec![u]);
    let mut analyses = extract_all_features(&dedup, 1);
    let dag = build_call_graph_and_waves(&dedup, &mut analyses);
    classify_bottom_up(&dedup, &dag, &mut analyses);

    let synth = |name: &str| {
        let idx = dedup.canonical_fns.iter().position(|f| f.rep.name == name).unwrap();
        synthesize_pcm_spec(&dedup.canonical_fns[idx], &analyses[idx], &dedup)
    };

    // Pure overwrite setters must use `PointsToAny` in `pre` (not `PointsToRW`) and `PointsToRW` in `post`.
    for fname in ["set_pair", "set_scalar", "set_global"] {
        let sp = synth(fname);
        assert!(sp.is_provable, "{} must synthesize", fname);
        let pre_part = sp.spec_code.split("post :=").next().unwrap();
        let post_part = sp.spec_code.split("post :=").nth(1).unwrap();
        assert!(pre_part.contains("PointsToAny"), "{} pre must use PointsToAny: {}", fname, pre_part);
        assert!(!pre_part.contains("PointsToRW"), "{} pre must not require pre-init PointsToRW: {}", fname, pre_part);
        assert!(post_part.contains("PointsToRW"), "{} post must produce PointsToRW: {}", fname, post_part);
    }

    // Mixed read+write field `a` keeps `PointsToRW` in `pre`, while write-only field `b` uses `PointsToAny`.
    let sp_mixed = synth("set_pair_read_first");
    assert!(sp_mixed.is_provable);
    let pre_mixed = sp_mixed.spec_code.split("post :=").next().unwrap();
    assert!(pre_mixed.contains("PointsToRW tags b (o + off_a)"));
    assert!(pre_mixed.contains("PointsToAny tags b (o + off_b)"));

    // `_Bool` / `bool` must map to 1-byte `.bool` (None scalarKind), not 4-byte `.int .i32`.
    let (bcty, bsk) = super::synth::c_type_to_lean_cty("_Bool", &dedup.decls, 0);
    assert_eq!(bcty, ".bool");
    assert!(bsk.is_none());
    let (bcty2, bsk2) = super::synth::c_type_to_lean_cty("bool", &dedup.decls, 0);
    assert_eq!(bcty2, ".bool");
    assert!(bsk2.is_none());
}

#[test]
fn test_regression_m8_pointer_return_postconditions() {
    let src = r#"
c_tu_begin m8tu "m8.c"
c_struct info_s {
  int ver;
  void *data;
};
c_typedef struct info_s info_t;

c_global static info_t g_info = { 1, NULL };
c_global static void * g_ptr = NULL;

c_fn const info_t *get_info_always(void) {
  return &g_info;
}

c_fn const info_t *get_info_opt(int req) {
  if (req > 1) return NULL;
  return &g_info;
}

c_fn void *get_global_ptr(void) {
  return g_ptr;
}

c_fn void *get_field_ptr(const info_t *s) {
  return s->data;
}

c_fn void *get_field_ptr_opt(const info_t *s) {
  return s ? s->data : NULL;
}

c_fn void *load_ptr(void **pp) {
  return *pp;
}

c_fn void *always_null_ptr(int x) {
  (void)x;
  return NULL;
}

c_fn void *opaque_select_ptr(void *a, void *b, int c) {
  return c ? a : b;
}
"#;
    let u = parse_source(src, PathBuf::from("m8.c.lean"), "M8".into(), "M8.Code.«m8.c»".into());
    let dedup = deduplicate_library("M8".into(), vec![u]);
    let mut analyses = extract_all_features(&dedup, 1);
    let dag = build_call_graph_and_waves(&dedup, &mut analyses);
    classify_bottom_up(&dedup, &dag, &mut analyses);

    let synth = |name: &str| {
        let idx = dedup.canonical_fns.iter().position(|f| f.rep.name == name).unwrap();
        synthesize_pcm_spec(&dedup.canonical_fns[idx], &analyses[idx], &dedup)
    };

    let gi = synth("get_info_always");
    assert!(gi.is_provable);
    assert!(gi.spec_code.contains("rv = .ptr b_g_info 0") && gi.spec_code.contains("BlockInfo b_g_info bm"));

    let gio = synth("get_info_opt");
    assert!(gio.is_provable);
    assert!(gio.spec_code.contains("rv = .null ∨ rv = .ptr b_g_info 0") && gio.spec_code.contains("BlockInfo b_g_info bm"));

    let ggp = synth("get_global_ptr");
    assert!(ggp.is_provable);
    assert!(ggp.spec_code.contains("rv = v0 ∧ PCMRetCanon"));

    let gfp = synth("get_field_ptr");
    assert!(gfp.is_provable);
    assert!(gfp.spec_code.contains("rv = v0 ∧ PCMRetCanon"));

    let gfpo = synth("get_field_ptr_opt");
    assert!(gfpo.is_provable);
    assert_eq!(gfpo.pattern, "c1_null_struct_get_pcm");
    assert!(gfpo.spec_code.contains("(rv = .null ∨ rv = g.2.2) ∧ PCMRetCanon"));

    let lp = synth("load_ptr");
    assert!(lp.is_provable);
    assert!(lp.spec_code.contains("rv = v ∧ PCMRetCanon"));

    let anp = synth("always_null_ptr");
    assert!(anp.is_provable);
    assert!(anp.spec_code.contains("⌜rv = .null⌝"));

    // Pointer-returning leaf with unknown target validity must NOT emit weak `PCMRetCanon`-only M8 spec.
    let op = synth("opaque_select_ptr");
    assert!(!op.is_provable && op.pattern == "template");
}

#[test]
fn test_c2_wrapper_synthesis_all_patterns() {
    let src = r#"
import C99.DSL

namespace C2Test
c_tu_begin tu "c2.c"

c_struct item {
  int val;
  int flags;
};

c_proto void free(void *p);
c_proto void *malloc(unsigned long n);
c_proto void *memcpy(void *dst, const void *src, unsigned long n);
c_proto void *memset(void *dst, int c, unsigned long n);

c_fn unsigned int leaf_add(unsigned int a, unsigned int b) {
  return a + b;
}

c_fn const char *leaf_str(int x) {
  if (x == 0) return "zero";
  return "nonzero";
}

c_fn int item_val(const struct item *it) {
  return it->val;
}

c_fn void free_direct(void *p) {
  free(p);
}

c_fn void free_guarded(void *p) {
  if (p) free(p);
}

c_fn void free_early(void *p) {
  if (!p) return;
  free(p);
}

c_fn void free_alloc_cb(void *p, void *user_data) {
  (void)user_data;
  free(p);
}

c_fn void *malloc_direct(unsigned long n) {
  return malloc(n);
}

c_fn void *malloc_guarded(unsigned long n) {
  if (n == 0) return (void *)0;
  return malloc(n);
}

c_fn void *memcpy_direct(void *dst, const void *src, unsigned long n) {
  return memcpy(dst, src, n);
}

c_fn void memcpy_guarded(void *dst, const void *src, unsigned long n) {
  if (n > 0) memcpy(dst, src, n);
}

c_fn void *memset_direct(void *dst, int c, unsigned long n) {
  return memset(dst, c, n);
}

c_fn void memzero_guarded(void *dst, unsigned long n) {
  if (n != 0) memset(dst, 0, n);
}

c_fn unsigned int fwd_add(unsigned int x, unsigned int y) {
  return leaf_add(x, y);
}

c_fn void fwd_free(void *p) {
  free_guarded(p);
}

c_fn int fwd_item_opt(const struct item *it) {
  if (!it) return -1;
  return item_val(it);
}

c_fn const char *fwd_str_opt(int x) {
  if (x < 0) return (void *)0;
  return leaf_str(x);
}

c_tu_end tu
end C2Test
"#;

    let u = parse_source(
        src,
        PathBuf::from("c2.c.lean"),
        "C2Test".into(),
        "C2Test.Code.«c2.c»".into(),
    );
    let dedup = deduplicate_library("C2Test".into(), vec![u]);
    let mut analyses = extract_all_features(&dedup, 1);
    let dag = build_call_graph_and_waves(&dedup, &mut analyses);
    classify_bottom_up(&dedup, &dag, &mut analyses);
    let specs = synthesize_all_specs(&dedup, &analyses, 1);

    let find_spec = |name: &str| {
        specs
            .iter()
            .find(|s| s.fn_name == name)
            .unwrap_or_else(|| panic!("missing spec for {}", name))
    };

    // Every single one of the 17 functions must synthesize cleanly with zero sorry/axiom.
    assert_eq!(specs.len(), 17);
    for sp in &specs {
        assert!(
            sp.is_provable,
            "expected {} to be provable, got pattern={}",
            sp.fn_name, sp.pattern
        );
        assert!(sp.contract.is_some(), "expected ContractSummary on {}", sp.fn_name);
        assert!(!sp.body_code.contains("sorry"));
        assert!(!sp.body_code.contains("admit"));
        assert!(!sp.body_code.contains("axiom "));
    }

    // 1. C2 free wrappers
    for name in ["free_direct", "free_guarded", "free_early", "free_alloc_cb"] {
        let sp = find_spec(name);
        assert_eq!(sp.pattern, "c2_free_wrapper_pcm");
        assert!(sp.spec_code.contains("PCMOrNullHeap"));
        assert!(sp.body_code.contains("WP.call_free_pcm"));
        assert!(matches!(sp.contract, Some(ContractSummary::FreeWrapper { .. })));
    }
    // Zero-index multi-param free wrapper must not emit unused `List.getElem?_cons_succ`
    assert!(!find_spec("free_alloc_cb")
        .body_code
        .contains("List.getElem?_cons_succ"));

    // 2. C2 malloc wrappers (M8 non-vacuous heap return)
    for name in ["malloc_direct", "malloc_guarded"] {
        let sp = find_spec(name);
        assert_eq!(sp.pattern, "c2_malloc_wrapper_pcm");
        assert!(sp.spec_code.contains("PCMHeapBlock"));
        assert!(sp.spec_code.contains("por ⌜rv = .null⌝"));
        assert!(sp.body_code.contains("WP.call_malloc_pcm"));
        assert!(matches!(sp.contract, Some(ContractSummary::MallocWrapper { .. })));
    }

    // 3. C2 memcpy / memset wrappers (ISO C2y n == 0 null-tolerant)
    for name in ["memcpy_direct", "memcpy_guarded"] {
        let sp = find_spec(name);
        assert_eq!(sp.pattern, "c2_memcpy_memset_wrapper_pcm");
        assert!(sp.spec_code.contains("OptUninitSlice"));
        assert!(sp.spec_code.contains("OptBytesSlice"));
        assert!(sp.body_code.contains("WP.call_memcpy_pcm"));
        assert!(matches!(sp.contract, Some(ContractSummary::MemcpyWrapper { .. })));
    }
    for name in ["memset_direct", "memzero_guarded"] {
        let sp = find_spec(name);
        assert_eq!(sp.pattern, "c2_memcpy_memset_wrapper_pcm");
        assert!(sp.spec_code.contains("OptUninitSlice"));
        assert!(sp.spec_code.contains("OptBytesSliceRW"));
        assert!(sp.body_code.contains("WP.call_memset_pcm"));
        assert!(matches!(sp.contract, Some(ContractSummary::MemsetWrapper { .. })));
    }

    // 4. Bottom-up Wave < k forwarding wrappers
    let fwd_add = find_spec("fwd_add");
    assert_eq!(fwd_add.pattern, "c2_forward_pcm");
    assert_eq!(fwd_add.callee_cids.len(), 1);
    assert!(fwd_add.body_code.contains("WP.call_args_pcm_ex"));

    let fwd_free = find_spec("fwd_free");
    assert_eq!(fwd_free.pattern, "c2_forward_pcm");
    assert_eq!(fwd_free.callee_cids.len(), 1);
    assert!(fwd_free.spec_code.contains("PCMOrNullHeap"));

    let fwd_item_opt = find_spec("fwd_item_opt");
    assert_eq!(fwd_item_opt.pattern, "c2_forward_pcm");
    assert!(fwd_item_opt.spec_code.contains("OptStruct"));
    assert!(matches!(
        &fwd_item_opt.contract,
        Some(ContractSummary::ForwardWrapper {
            null_guarded: true,
            inner,
            ..
        }) if matches!(inner.as_ref(), ContractSummary::StructGetter { nullable: true, .. })
    ));

    let fwd_str_opt = find_spec("fwd_str_opt");
    assert_eq!(fwd_str_opt.pattern, "c2_forward_pcm");
    assert!(fwd_str_opt.spec_code.contains("por ⌜rv = .null⌝ (pexists fun bs => CStrVal rv Frac.full bs)"));
    assert!(matches!(
        &fwd_str_opt.contract,
        Some(ContractSummary::ForwardWrapper { inner, .. })
            if matches!(inner.as_ref(), ContractSummary::PureLeaf { ret: ReturnContractKind::OptCStr })
    ));
}

#[test]
fn test_c2_wrapper_soundness_rejections() {
    let src = r#"
import C99.DSL

namespace C2Neg
c_tu_begin tu "c2_neg.c"

c_proto void *malloc(unsigned long n);
c_proto void free(void *p);

c_fn void *malloc_overflow_arith(unsigned long n) {
  return malloc(n + 1);
}

c_fn void *malloc_signed_size(int n) {
  return malloc((unsigned long)n);
}

c_fn void *opaque_ptr(void *a, void *b, int c) {
  return c ? a : b;
}

c_fn void *fwd_opaque(void *a, void *b, int c) {
  return opaque_ptr(a, b, c);
}

c_fn int scalar_leaf(int x) {
  return x ^ 1;
}

c_fn void *fwd_scalar_as_ptr(int x) {
  return (void *)(unsigned long)scalar_leaf(x);
}

c_tu_end tu
end C2Neg
"#;
    let u = parse_source(
        src,
        PathBuf::from("c2_neg.c.lean"),
        "C2Neg".into(),
        "C2Neg.Code.«c2_neg.c»".into(),
    );
    let dedup = deduplicate_library("C2Neg".into(), vec![u]);
    let mut analyses = extract_all_features(&dedup, 1);
    let dag = build_call_graph_and_waves(&dedup, &mut analyses);
    classify_bottom_up(&dedup, &dag, &mut analyses);
    let specs = synthesize_all_specs(&dedup, &analyses, 1);

    for rejected in [
        "malloc_overflow_arith",
        "malloc_signed_size",
        "opaque_ptr",
        "fwd_opaque",
        "fwd_scalar_as_ptr",
    ] {
        let sp = specs.iter().find(|s| s.fn_name == rejected).unwrap();
        assert!(
            !sp.is_provable && sp.pattern == "template",
            "expected unsafe/non-wide `{}` to be rejected, got pattern={}",
            rejected,
            sp.pattern
        );
    }
}

#[test]
fn test_harvest_verus_contract_injection_preserves_bodies() {
    let orig_src = r#"import C99.DSL

namespace Demo.Api
open C99 Machine

c_tu_begin sourceTU "api.c"

c_struct item {
  int val;
};

c_proto void free(void *p);
c_proto void *malloc(unsigned long n);
c_proto void *memcpy(void *dst, const void *src, unsigned long n);

c_fn int already_done(int x)
  requires true;
  modifies nothing;
  ensures true;
{
  return x;
}

c_fn unsigned int add_u32(unsigned int a, unsigned int b) {
  return a + b;
}

c_fn const char *err_str(int code) {
  if (code == 0) return "ok";
  return "err";
}

c_fn int get_val_opt(const struct item *it) {
  return it ? it->val : -1;
}

c_fn void my_free(void *p) {
  if (p) free(p);
}

c_fn void *my_alloc(unsigned long n) {
  return malloc(n);
}

c_fn void *my_copy(void *dst, const void *src, unsigned long n) {
  return memcpy(dst, src, n);
}

c_tu_end sourceTU
end Demo.Api
"#;

    let u = parse_source(
        orig_src,
        PathBuf::from("api.c.lean"),
        "Demo".into(),
        "Demo.Code.«api.c»".into(),
    );
    let dedup = deduplicate_library("Demo".into(), vec![u]);
    let mut analyses = extract_all_features(&dedup, 1);
    let dag = build_call_graph_and_waves(&dedup, &mut analyses);
    classify_bottom_up(&dedup, &dag, &mut analyses);
    let specs = synthesize_all_specs(&dedup, &analyses, 1);

    let mut cands: Vec<HarvestCandidate> = Vec::new();
    for sp in specs {
        let cf = &dedup.canonical_fns[sp.canonical_id];
        if !cf.rep.requires.is_empty() {
            continue;
        }
        let vc = render_verus_contract(sp.contract.as_ref().unwrap(), &cf.rep).unwrap();
        cands.push(HarvestCandidate {
            canonical_id: sp.canonical_id,
            fn_name: cf.rep.name.clone(),
            tu_file: cf.rep.file.clone(),
            lean_module: cf.rep.lean_module.clone(),
            namespace: cf.rep.namespace.clone(),
            tu_name: cf.rep.tu_name.clone(),
            start_line: cf.rep.start_line,
            end_line: cf.rep.end_line,
            is_public_export: true,
            spec: sp,
            verus: Some(vc),
        });
    }

    let cand_refs: Vec<&HarvestCandidate> = cands.iter().collect();
    let inj = inject_contracts_in_tu_source(orig_src, &cand_refs).unwrap();

    // Preamble must contain `c_spec_lib C99.Spec` and all 3 local predicates BEFORE `c_tu_begin`.
    let tu_begin_pos = inj.content.find("c_tu_begin sourceTU").unwrap();
    let preamble = &inj.content[..tu_begin_pos];
    assert!(preamble.contains("c_spec_lib C99.Spec"));
    assert!(preamble.contains("c_spec_pred auto_harvest_freeable [m] := AutoHarvestFreeable"));
    assert!(preamble.contains("c_spec_pred auto_harvest_alloc_ret [m'] := AutoHarvestAllocRet"));
    assert!(preamble.contains("c_spec_pred auto_harvest_sep_slices [m] := AutoHarvestSepSlices"));

    // Verify all 6 uncontracted functions got exact Verus contracts while `already_done` stayed untouched.
    assert_eq!(inj.injected_fns.len(), 6);
    assert!(inj.content.contains("ensures cstring(ret);"));
    assert!(inj
        .content
        .contains("requires it == NULL || initialized(it->val);"));
    assert!(inj.content.contains("requires auto_harvest_freeable(p);"));
    assert!(inj
        .content
        .contains("ensures auto_harvest_alloc_ret(n, ret);"));
    assert!(inj.content.contains(
        "requires n == 0 || (writable(dst, n) && readable(src, n) && auto_harvest_sep_slices(dst, src, n));"
    ));
    assert!(inj.content.contains("ensures ret == dst;"));

    // Re-parse the injected file and confirm EVERY function's normalized body hash is byte-identical!
    let u_before = parse_source(
        orig_src,
        PathBuf::from("api.c.lean"),
        "Demo".into(),
        "Demo.Code.«api.c»".into(),
    );
    let u_after = parse_source(
        &inj.content,
        PathBuf::from("api.c.lean"),
        "Demo".into(),
        "Demo.Code.«api.c»".into(),
    );
    assert_eq!(u_before.functions.len(), u_after.functions.len());
    for (fb, fa) in u_before.functions.iter().zip(u_after.functions.iter()) {
        assert_eq!(fb.name, fa.name);
        assert_eq!(
            fb.body_src, fa.body_src,
            "function body of `{}` must be byte-identical after contract injection",
            fb.name
        );
        assert_eq!(fb.normalized_body_hash, fa.normalized_body_hash);
    }

    // Check LocalPredKind coverage directly via `render_verus_contract`.
    let free_cand = cands.iter().find(|c| c.fn_name == "my_free").unwrap();
    assert_eq!(
        free_cand.verus.as_ref().unwrap().needed_preds,
        vec![LocalPredKind::Freeable]
    );
}

#[test]
fn test_harvest_lean_diagnostic_parser_and_cascade() {
    let raw = "\
info: building Mock.Proof.AutoHarvest
lean/projects/Mock/Proof/AutoHarvest.lean:42:4: error: tactic 'pcm_steps' failed
/abs/work/lean/projects/Mock/Code/foo.c.lean:18:10: error(lean.unknownIdentifier): Unknown identifier `bar`
error: lean/projects/Mock/Proof/AutoHarvest.lean:99:2: unsolved goals
lean/projects/Mock/Proof/AutoHarvest.lean:10:0: warning: unused variable
";
    let diags = parse_lean_error_diagnostics(raw);
    assert_eq!(diags.len(), 3);
    assert_eq!(diags[0].file, "lean/projects/Mock/Proof/AutoHarvest.lean");
    assert_eq!(diags[0].line, 42);
    assert_eq!(diags[0].col, 4);
    assert_eq!(diags[1].file, "/abs/work/lean/projects/Mock/Code/foo.c.lean");
    assert_eq!(diags[1].line, 18);
    assert_eq!(diags[2].file, "lean/projects/Mock/Proof/AutoHarvest.lean");
    assert_eq!(diags[2].line, 99);

    // Unsupported global initializer detection
    assert!(tu_has_unsupported_init_globals(
        "c_tu_begin t \"t.c\"\nc_global const double g_pi = 3.14159;\nc_tu_end t\n"
    )
    .is_some());
    assert!(tu_has_unsupported_init_globals(
        "c_tu_begin t \"t.c\"\nc_global const unsigned long g_sz = sizeof(int);\nc_tu_end t\n"
    )
    .is_some());
    assert!(tu_has_unsupported_init_globals(
        "c_tu_begin t \"t.c\"\nc_global const int g_ok = 42;\nc_tu_end t\n"
    )
    .is_none());

    // Transitive caller cascade test: callee cid=0 fails on line 42 -> forwarder cid=1 must also prune!
    let make_stub = |cid: usize, name: &str, callees: Vec<usize>| HarvestCandidate {
        canonical_id: cid,
        fn_name: name.to_string(),
        tu_file: PathBuf::from("/repo/lean/projects/Mock/Code/foo.c.lean"),
        lean_module: "Mock.Code.«foo.c»".to_string(),
        namespace: "Mock.Foo".to_string(),
        tu_name: "sourceTU".to_string(),
        start_line: 1,
        end_line: 10,
        is_public_export: true,
        spec: super::synth::GeneratedSpec {
            canonical_id: cid,
            fn_name: name.to_string(),
            canonical_name: name.to_string(),
            tier: Tier::C2,
            wave: if callees.is_empty() { 0 } else { 1 },
            scc_id: cid,
            pattern: "c2_forward_pcm".to_string(),
            is_provable: true,
            tactic_name: "pcm_auto_wrapper".to_string(),
            spec_name: format!("{}AutoSpec", name),
            body_thm: format!("{}_auto_body", name),
            fnvalid_thm: format!("{}_auto_fnValid", name),
            spec_code: String::new(),
            body_code: String::new(),
            fnvalid_code: String::new(),
            notes: Vec::new(),
            callee_cids: callees,
            contract: None,
        },
        verus: None,
    };
    let cands = vec![
        make_stub(0, "bad_callee", vec![]),
        make_stub(1, "fwd_caller", vec![0]),
        make_stub(2, "unrelated_ok", vec![]),
    ];
    let auto_path = PathBuf::from("/repo/lean/projects/Mock/Proof/AutoHarvest.lean");
    let spans = vec![
        FnLineSpan {
            canonical_id: 0,
            fn_name: "bad_callee".into(),
            start_line: 30,
            end_line: 55,
        },
        FnLineSpan {
            canonical_id: 1,
            fn_name: "fwd_caller".into(),
            start_line: 56,
            end_line: 80,
        },
        FnLineSpan {
            canonical_id: 2,
            fn_name: "unrelated_ok".into(),
            start_line: 110,
            end_line: 130,
        },
    ];
    let failing = map_diagnostics_to_failing_cids(
        &diags[..1],
        &cands,
        &auto_path,
        &spans,
        &std::collections::HashMap::new(),
    );
    assert!(failing.contains_key(&0));
    assert!(failing.contains_key(&1));
    assert!(!failing.contains_key(&2));
}

#[test]
fn test_harvest_end_to_end_dry_run_and_verify_auto_prune() {
    let root = temp_test_dir("harvest_e2e");
    let code_dir = root.join("lean/projects/MockLib/Code");
    let proof_dir = root.join("lean/projects/MockLib/Proof");
    let tools_dir = root.join("tools");
    fs::create_dir_all(&code_dir).unwrap();
    fs::create_dir_all(&proof_dir).unwrap();
    fs::create_dir_all(&tools_dir).unwrap();

    let api_path = code_dir.join("api.c.lean");
    let orig_api = r#"import C99.DSL

namespace MockLib.Api
open C99 Machine

c_tu_begin sourceTU "api.c"

c_fn static unsigned int internal_double(unsigned int x) {
  return x + x;
}

c_fn int mock_already_done(int x)
  requires true;
  modifies nothing;
  ensures true;
{
  return x;
}

c_fn unsigned int mock_good_leaf(unsigned int a, unsigned int b) {
  return a ^ b;
}

c_fn unsigned int mock_bad_leaf(unsigned int a) {
  return a + 1u;
}

c_fn unsigned int mock_fwd_double(unsigned int x) {
  return internal_double(x);
}

c_tu_end sourceTU
end MockLib.Api
"#;
    fs::write(&api_path, orig_api).unwrap();

    // Second TU with unsupported float global initializer — must be cleanly skipped!
    let skip_path = code_dir.join("float_skip.c.lean");
    let orig_skip = r#"import C99.DSL

namespace MockLib.FloatSkip
open C99 Machine

c_tu_begin sourceTU "float_skip.c"
c_global const double g_scale = 2.5;
c_fn unsigned int skip_me(unsigned int x) {
  return x;
}
c_tu_end sourceTU
end MockLib.FloatSkip
"#;
    fs::write(&skip_path, orig_skip).unwrap();

    let root_lean_path = root.join("lean/projects/MockLib.lean");
    let orig_root_lean = r#"import MockLib.Code.«api.c»
import MockLib.Code.«float_skip.c»

namespace MockLib

def contractedFiles : List C99.TU := []

def allFiles : List C99.TU := contractedFiles ++
  [
   Api.sourceTU,
   FloatSkip.sourceTU]

def allContracts : List (C99.FnContract Unit) := []

end MockLib
"#;
    fs::write(&root_lean_path, orig_root_lean).unwrap();

    let safety_lean_path = root.join("lean/projects/MockLib/Safety.lean");
    fs::write(&safety_lean_path, "import MockLib\nnamespace MockLib.Spec\nend MockLib.Spec\n")
        .unwrap();

    let proof_lean_path = root.join("lean/projects/MockLib/Proof.lean");
    let orig_proof_lean = "import MockLib.Safety\n\nnamespace MockLib.Proof\nend MockLib.Proof\n";
    fs::write(&proof_lean_path, orig_proof_lean).unwrap();

    let excl_path = tools_dir.join("symbol_exclusions.json");
    let orig_excl = r#"{
  "MockLib": {
    "excluded_exports": {
      "mock_good_leaf": "pending",
      "mock_bad_leaf": "pending",
      "mock_fwd_double": "pending",
      "skip_me": "pending",
      "mock_unproved_other": "pending"
    },
    "runtime_imports": []
  },
  "OtherLib": {
    "excluded_exports": {
      "other_fn": "keep"
    },
    "runtime_imports": []
  }
}
"#;
    fs::write(&excl_path, orig_excl).unwrap();

    // --- Subtest A: --dry-run leaves every file completely untouched ---
    let dry_cfg = HarvestConfig {
        project: "MockLib".to_string(),
        repo_root: root.clone(),
        max_fns: None,
        max_tus: None,
        dry_run: true,
        verify_cmd: None,
        public_only: true,
        threads: 1,
    };
    let dry_out = run_harvest(&dry_cfg).unwrap();
    assert!(dry_out.dry_run);
    assert_eq!(dry_out.rounds, 0);
    assert_eq!(dry_out.skipped_tus.len(), 1);
    assert_eq!(dry_out.initial_public_candidates, 3);
    assert_eq!(dry_out.verified_helper_fns, vec!["internal_double".to_string()]);
    assert_eq!(fs::read_to_string(&api_path).unwrap(), orig_api);
    assert_eq!(fs::read_to_string(&root_lean_path).unwrap(), orig_root_lean);
    assert_eq!(fs::read_to_string(&proof_lean_path).unwrap(), orig_proof_lean);
    assert_eq!(fs::read_to_string(&excl_path).unwrap(), orig_excl);
    assert!(!proof_dir.join("AutoHarvest.lean").exists());

    // --- Subtest B: Live verify-and-auto-prune loop ---
    // Mock verifier emits a Lean compiler diagnostic on `mock_bad_leaf`'s line in
    // `AutoHarvest.lean` on round 1, then passes once `mock_bad_leaf` is pruned on round 2.
    let verify_cmd = r#"ln=$(grep -n 'theorem mock_bad_leaf_auto_body' lean/projects/MockLib/Proof/AutoHarvest.lean | head -n1 | cut -d: -f1); if [ -n "$ln" ]; then echo "lean/projects/MockLib/Proof/AutoHarvest.lean:${ln}:2: error: simulated tactic failure"; exit 1; else exit 0; fi"#;
    let live_cfg = HarvestConfig {
        project: "MockLib".to_string(),
        repo_root: root.clone(),
        max_fns: None,
        max_tus: None,
        dry_run: false,
        verify_cmd: Some(verify_cmd.to_string()),
        public_only: true,
        threads: 1,
    };
    let out = run_harvest(&live_cfg).unwrap();
    assert!(!out.dry_run);
    assert_eq!(out.rounds, 2);
    assert_eq!(out.pruned_fns.len(), 1);
    assert_eq!(out.pruned_fns[0].0, "mock_bad_leaf");
    assert_eq!(out.verified_public_fns.len(), 2);
    assert!(out.verified_public_fns.contains(&"mock_good_leaf".to_string()));
    assert!(out.verified_public_fns.contains(&"mock_fwd_double".to_string()));
    assert!(!out.verified_public_fns.contains(&"mock_bad_leaf".to_string()));
    assert_eq!(out.verified_helper_fns, vec!["internal_double".to_string()]);

    // Check `api.c.lean`: ONLY `mock_good_leaf` and `mock_fwd_double` got injected contracts;
    // `mock_bad_leaf` was reverted and `internal_double` remained uncontracted!
    let final_api = fs::read_to_string(&api_path).unwrap();
    let parsed_final = parse_source(
        &final_api,
        api_path.clone(),
        "MockLib".into(),
        "MockLib.Code.«api.c»".into(),
    );
    let has_contract = |name: &str| {
        let f = parsed_final.functions.iter().find(|f| f.name == name).unwrap();
        !f.requires.is_empty()
    };
    assert!(has_contract("mock_already_done"));
    assert!(has_contract("mock_good_leaf"));
    assert!(has_contract("mock_fwd_double"));
    assert!(!has_contract("mock_bad_leaf"), "failing function contract must be reverted");
    assert!(!has_contract("internal_double"), "internal Wave<k helper must not get public contract");

    // Check `AutoHarvest.lean` contains verified public fns + helper, NOT `mock_bad_leaf`.
    let ah_src = fs::read_to_string(proof_dir.join("AutoHarvest.lean")).unwrap();
    assert!(ah_src.contains("import SepLogic.PCM"));
    assert!(ah_src.contains("open SepLogic.PCM SepLogic.PCM.ContractBridge"));
    assert!(ah_src.contains("mock_good_leafAutoSpec"));
    assert!(ah_src.contains("internal_doubleAutoSpec"));
    assert!(ah_src.contains("mock_fwd_doubleAutoSpec"));
    assert!(!ah_src.contains("mock_bad_leaf"));

    // Check `MockLib.lean` and `MockLib/Proof.lean` wiring.
    let final_root = fs::read_to_string(&root_lean_path).unwrap();
    assert!(final_root.contains("def contractedFiles : List C99.TU := [Api.sourceTU]"));
    assert!(final_root.contains("Api.sourceTUContracts"));
    // `Api.sourceTU` must not appear twice in `allFiles` remainder!
    let all_files_part = final_root.split("def allFiles").nth(1).unwrap();
    let all_files_list = all_files_part.split("def allContracts").next().unwrap();
    assert!(!all_files_list.contains("Api.sourceTU"));
    assert!(all_files_list.contains("FloatSkip.sourceTU"));

    let final_proof = fs::read_to_string(&proof_lean_path).unwrap();
    assert!(final_proof.contains("import MockLib.Proof.AutoHarvest"));

    // Check `tools/symbol_exclusions.json`: ONLY verified public functions were removed!
    let final_excl = json::parse(&fs::read_to_string(&excl_path).unwrap()).unwrap();
    let mock_excl = final_excl
        .get("MockLib")
        .unwrap()
        .get("excluded_exports")
        .unwrap()
        .as_object()
        .unwrap();
    assert!(!mock_excl.contains_key("mock_good_leaf"));
    assert!(!mock_excl.contains_key("mock_fwd_double"));
    assert!(mock_excl.contains_key("mock_bad_leaf"));
    assert!(mock_excl.contains_key("mock_unproved_other"));
    assert!(mock_excl.contains_key("skip_me"));
    let other_excl = final_excl
        .get("OtherLib")
        .unwrap()
        .get("excluded_exports")
        .unwrap()
        .as_object()
        .unwrap();
    assert!(other_excl.contains_key("other_fn"));

    let _ = fs::remove_dir_all(&root);
}
