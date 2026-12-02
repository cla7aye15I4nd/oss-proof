//! Unit and integration tests for `proof-driver`.

use std::fs;
use std::path::PathBuf;
use std::time::{SystemTime, UNIX_EPOCH};

use super::classify::{classify_bottom_up, extract_all_features, Tier};
use super::dag::{build_call_graph_and_waves, dag_library_to_json};
use super::dedup::{dedup_library_to_json, deduplicate_library, emit_dedup_plan, DedupKind};
use super::json::{self, to_pretty_string};
use super::parser::{parse_source, tokenize, TokKind};
use super::synth::{synthesize_library, synthesize_pcm_spec, SynthMode};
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
