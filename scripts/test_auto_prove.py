#!/usr/bin/env python3
"""Unit and integration tests for `scripts/gen_specs.py` and `scripts/auto_prove.py`."""

from __future__ import annotations

import json
from pathlib import Path
import sys
import tempfile
import unittest

SCRIPT_DIR = Path(__file__).resolve().parent
ROOT = SCRIPT_DIR.parent
sys.path.insert(0, str(SCRIPT_DIR))

import auto_prove as ap  # noqa: E402
import gen_specs as gs  # noqa: E402
import triage_functions as tf  # noqa: E402


MULTI_TIER_C_LEAN = r"""
import C99.DSL

namespace Demo.Multi

open C99 Machine

c_typedef unsigned long size_t;
c_typedef enum { ERR_OK = 0, ERR_BAD = 1 } err_t;
c_struct box {
  int val;
  unsigned int flags;
};

c_global static const char ver_str[6] = "1.0.0";
c_global static int build_id = 42;
c_global static const struct box default_box;

c_tu_begin demoTU "demo.c"

c_fn int pure_id(int x) {
  return x + 1;
}

c_fn err_t get_ok_code(void) {
  return ERR_OK;
}

c_fn const char *get_ver(void) {
  return ver_str;
}

c_fn int get_build_id(void) {
  return build_id;
}

c_fn const struct box *get_default_box(void) {
  return &default_box;
}

c_fn int box_get_val(const struct box *b) {
  return b->val;
}

c_fn int box_get_val_opt(const struct box *b) {
  if (!b) return -1;
  return b->val;
}

c_fn void box_set_val(struct box *b, int v) {
  b->val = v;
}

c_fn int fwd_pure(int x) {
  return pure_id(x);
}

c_fn void my_free(void *p) {
  free(p);
}

c_fn void my_opaque_free(void *opaque, void *p) {
  (void)opaque;
  free(p);
}

c_fn void *my_malloc(void *opaque, size_t n) {
  (void)opaque;
  return malloc(n);
}

c_fn void fill_bytes(unsigned char *dst, size_t n, unsigned char v) {
  size_t i;
  for (i = 0; i < n; i++)
    dst[i] = v;
}

c_fn void copy_bytes(unsigned char *dst, const unsigned char *src, size_t n) {
  size_t i;
  for (i = 0; i < n; i++)
    dst[i] = src[i];
}

c_fn unsigned long sum_u64(const unsigned long *a, size_t n) {
  unsigned long acc = 0;
  size_t i;
  for (i = 0; i < n; i++)
    acc += a[i];
  return acc;
}

c_fn int scan_cstr(const char *s) {
  while (*s) s++;
  return !*s;
}

c_fn int nested_hard(int n) {
  int i, j, acc = 0;
  for (i = 0; i < n; i++)
    for (j = 0; j < n; j++)
      acc += i + j;
  return acc;
}

c_tu_end demoTU

end Demo.Multi
"""


class TestAutoProve(unittest.TestCase):
    def test_soundness_checker(self) -> None:
        self.assertIsNone(ap.check_soundness("theorem ok : True := trivial\n"))
        self.assertIsNone(
            ap.check_soundness(
                '-- sorry admit axiom\n/- /- sorry -/ axiom foo : False -/\ndef s := "sorry axiom"\ntheorem ok : True := trivial\n'
            )
        )
        self.assertIsNotNone(ap.check_soundness("theorem bad : False := by sorry\n"))
        self.assertIsNotNone(ap.check_soundness("theorem bad : False := by admit\n"))
        self.assertIsNotNone(ap.check_soundness("axiom cheat : False\n"))
        self.assertIsNotNone(ap.check_soundness("private axiom cheat : False\n"))

    def test_gen_specs_covers_classes_0_to_3(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            (d / "demo.c.lean").write_text(MULTI_TIER_C_LEAN, encoding="utf-8")
            _, records, sccs, _ = tf.analyze_project("Demo", d)
            meta = gs.scan_project_decls(d)
            all_fns = {r.name: r for r in records}

            self.assertEqual(meta.enums.get("ERR_OK"), 0)
            self.assertEqual(meta.enums.get("ERR_BAD"), 1)
            self.assertIn("box", meta.structs)
            self.assertIn("ver_str", meta.globals)
            self.assertTrue(meta.globals["ver_str"].is_array)

            known: dict[str, gs.GeneratedSpec] = {}
            for comp in sccs:
                for name in comp:
                    fn = all_fns[name]
                    if fn.tier in ap.AUTO_TIERS:
                        known[name] = gs.synthesize_fn_spec(fn, meta, known, all_fns)

            expected_patterns = {
                "pure_id": ("CLASS_0_TRIVIAL", "c0_leaf", "c_accessor"),
                "get_ok_code": ("CLASS_0_TRIVIAL", "c0_leaf", "c_accessor"),
                "get_ver": ("CLASS_1_ACCESSOR", "c1_global_get", "c_global_get"),
                "get_build_id": ("CLASS_1_ACCESSOR", "c1_global_get", "c_global_get"),
                "get_default_box": ("CLASS_1_ACCESSOR", "c1_global_get", "c_global_get"),
                "box_get_val": ("CLASS_1_ACCESSOR", "c1_struct_get", "c_struct_get"),
                "box_get_val_opt": ("CLASS_1_ACCESSOR", "c1_null_struct_get", "c_null_struct_get"),
                "box_set_val": ("CLASS_1_ACCESSOR", "c1_struct_set", "c_struct_set"),
                "fwd_pure": ("CLASS_1_ACCESSOR", "c1_call_c0", "c_wrapper"),
                "my_free": ("CLASS_2_WRAPPER", "c2_free_wrap", "c_free_wrap"),
                "my_opaque_free": ("CLASS_2_WRAPPER", "c2_free_wrap", "c_free_wrap"),
                "my_malloc": ("CLASS_2_WRAPPER", "c2_malloc_wrap", "c_call_forward"),
                "fill_bytes": ("CLASS_3_SIMPLE_LOOP", "c3_buf_fill", "c_loop_buf_fill"),
                "copy_bytes": ("CLASS_3_SIMPLE_LOOP", "c3_buf_copy", "c_loop_buf_copy"),
                "sum_u64": ("CLASS_3_SIMPLE_LOOP", "c3_counted_scan", "c_loop_counted_scan"),
                "scan_cstr": ("CLASS_3_SIMPLE_LOOP", "c3_cstr_scan", "c_loop_cstr_scan"),
            }
            for fname, (tier, pat, tac) in expected_patterns.items():
                self.assertEqual(all_fns[fname].tier, tier, f"wrong tier for {fname}")
                self.assertIn(fname, known)
                g = known[fname]
                self.assertTrue(g.is_provable, f"{fname} should be provable")
                self.assertEqual(g.pattern, pat, f"wrong pattern for {fname}")
                self.assertEqual(g.tactic_name, tac, f"wrong tactic for {fname}")
                self.assertIsNone(ap.check_soundness(g.spec_code + "\n" + g.body_code))

            self.assertEqual(all_fns["nested_hard"].tier, "CLASS_4_HARD")

    def test_batched_failure_isolation_preserves_passing(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            src_dir = d / "src"
            out_dir = d / "out"
            src_dir.mkdir()
            (src_dir / "demo.c.lean").write_text(MULTI_TIER_C_LEAN, encoding="utf-8")

            def mock_checker(path: Path, _timeout: int) -> ap.LeanCheckResult:
                text = path.read_text(encoding="utf-8")
                v = ap.check_soundness(text)
                if v:
                    return ap.LeanCheckResult(False, 0.01, 2, "", v, v, v)
                # Fail whenever `box_set_val_auto_body` is present in the file
                if "theorem box_set_val_auto_body" in text:
                    diag = "error: Demo.lean:42:2: unsolved goals\n⊢ SafeN prog cfg ext n (RunState.running ...)"
                    return ap.LeanCheckResult(False, 0.05, 1, "", diag, diag)
                return ap.LeanCheckResult(True, 0.03, 0, "", "", "")

            summary = ap.run_pipeline(
                project="Demo",
                directory=src_dir,
                out_dir=out_dir,
                jobs=2,
                checker_fn=mock_checker,
            )

            by_name = {f["name"]: f for f in summary["functions"]}
            # All 15 other Class 0..3 functions must survive isolation!
            self.assertEqual(summary["proved_pass1"], 15)
            self.assertEqual(summary["repaired_pass2"], 0)
            self.assertEqual(summary["unproved"], 2)  # box_set_val + nested_hard
            self.assertEqual(by_name["box_set_val"]["status"], "failed_verify")
            self.assertIn("unsolved goals", by_name["box_set_val"]["stuck_goal"])
            self.assertEqual(by_name["pure_id"]["status"], "proved_pass1")
            self.assertEqual(by_name["fill_bytes"]["status"], "proved_pass1")
            self.assertEqual(by_name["nested_hard"]["status"], "hard_skipped")

            verified_unit = (out_dir / "verified" / "Auto_demo.lean").read_text(encoding="utf-8")
            self.assertIn("theorem pure_id_auto_body", verified_unit)
            self.assertNotIn("theorem box_set_val_auto_body", verified_unit)

            worklist = (out_dir / "HARD_WORKLIST.md").read_text(encoding="utf-8")
            self.assertIn("## Exact Residual Lean Goals / Diagnostics", worklist)
            self.assertIn("`box_set_val`", worklist)
            self.assertIn("`nested_hard`", worklist)
            self.assertTrue((out_dir / "summary.json").is_file())

    def test_pass2_repair_hook_succeeds_and_rejects_sorry(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            src_dir = d / "src"
            src_dir.mkdir()
            (src_dir / "demo.c.lean").write_text(MULTI_TIER_C_LEAN, encoding="utf-8")

            # Case A: Repair hook succeeds on attempt 2 with a clean proof
            repair_ok_script = d / "repair_ok.py"
            repair_ok_script.write_text(
                "import os, pathlib\n"
                "p = pathlib.Path(os.environ['AUTO_PROVE_LEAN_FILE'])\n"
                "att = int(os.environ['AUTO_PROVE_ATTEMPT'])\n"
                "if att >= 2:\n"
                "    p.write_text(p.read_text().replace('c_struct_set', 'c_accessor -- repaired'), encoding='utf-8')\n",
                encoding="utf-8",
            )

            def mock_checker(path: Path, _timeout: int) -> ap.LeanCheckResult:
                text = path.read_text(encoding="utf-8")
                v = ap.check_soundness(text)
                if v:
                    return ap.LeanCheckResult(False, 0.01, 2, "", v, v, v)
                if "theorem box_set_val_auto_body" in text and "c_struct_set" in text:
                    return ap.LeanCheckResult(False, 0.02, 1, "", "error: unsolved goal", "error: unsolved goal")
                return ap.LeanCheckResult(True, 0.02, 0, "", "", "")

            out_a = d / "out_a"
            sum_a = ap.run_pipeline(
                project="Demo",
                directory=src_dir,
                out_dir=out_a,
                jobs=1,
                repair_cmd=f"{sys.executable} {repair_ok_script}",
                max_repair_attempts=2,
                repair_timeout=30,
                checker_fn=mock_checker,
            )
            by_a = {f["name"]: f for f in sum_a["functions"]}
            self.assertEqual(by_a["box_set_val"]["status"], "repaired_pass2")
            self.assertEqual(by_a["box_set_val"]["repair_attempts"], 2)
            self.assertEqual(sum_a["repaired_pass2"], 1)

            # Case B: Repair hook cheats with `sorry` -> MUST be rejected & capped at 2 attempts
            repair_cheat_script = d / "repair_cheat.py"
            repair_cheat_script.write_text(
                "import os, pathlib\n"
                "p = pathlib.Path(os.environ['AUTO_PROVE_LEAN_FILE'])\n"
                "p.write_text(p.read_text().replace('c_struct_set', 'sorry'), encoding='utf-8')\n",
                encoding="utf-8",
            )
            out_b = d / "out_b"
            sum_b = ap.run_pipeline(
                project="Demo",
                directory=src_dir,
                out_dir=out_b,
                jobs=1,
                repair_cmd=f"{sys.executable} {repair_cheat_script}",
                max_repair_attempts=2,
                repair_timeout=30,
                checker_fn=mock_checker,
            )
            by_b = {f["name"]: f for f in sum_b["functions"]}
            self.assertEqual(by_b["box_set_val"]["status"], "failed_verify")
            self.assertEqual(by_b["box_set_val"]["repair_attempts"], 2)
            self.assertIn("soundness violation", by_b["box_set_val"]["stuck_goal"])

    def test_explicit_files_mode(self) -> None:
        bytes_c = ROOT / "lean" / "projects" / "Example" / "Code" / "bytes.c.lean"
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "out"

            def ok_checker(path: Path, _timeout: int) -> ap.LeanCheckResult:
                v = ap.check_soundness(path.read_text(encoding="utf-8"))
                return ap.LeanCheckResult(v is None, 0.01, 0 if v is None else 2, "", v or "", v or "", v)

            summary = ap.run_pipeline(
                explicit_files=[bytes_c],
                out_dir=out_dir,
                jobs=1,
                checker_fn=ok_checker,
            )
            self.assertEqual(summary["project"], "Example")
            self.assertEqual(summary["total_functions"], 2)
            self.assertEqual(summary["proved_pass1"], 2)

    def test_pcm_engine_nested_struct_global_set_and_m8_cstr(self) -> None:
        src = r"""
import C99.DSL
namespace Demo.PCM
open C99 Machine

c_struct complex_s {
  void *head;
  unsigned int flags : 3;
  struct { int inner_a; } nested;
  unsigned char buf[16];
  unsigned long count;
};

c_struct range_s {
  unsigned long begin;
  unsigned long end;
};

c_global static int log_level = 0;

c_tu_begin pcmTU "pcm.c"

c_fn const char *err_str(int code) {
  switch (code) {
  case 0: return "OK";
  default: return "ERR";
  }
}

c_fn void set_log_level(int lvl) {
  log_level = lvl;
}

c_fn unsigned long get_count(const struct complex_s *p) {
  return p->count;
}

c_fn void *get_head_opt(const struct complex_s *p) {
  if (!p) return (void *)0;
  return p->head;
}

c_fn void init_range(struct range_s *r, unsigned long b, unsigned long e) {
  r->begin = b;
  r->end = e;
}

c_fn int range_eq(const struct range_s *a, const struct range_s *b) {
  return a->begin == b->begin && a->end == b->end;
}

c_fn unsigned int read_u32(const unsigned int *p) {
  return *p;
}

c_tu_end pcmTU
end Demo.PCM
"""
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            src_dir = d / "src"
            src_dir.mkdir()
            (src_dir / "pcm.c.lean").write_text(src, encoding="utf-8")

            # Verify balanced-brace struct parsing captures fields around nested anonymous struct
            meta = gs.scan_project_decls(src_dir)
            self.assertIn("complex_s", meta.structs)
            field_names = {f.name for f in meta.structs["complex_s"].fields}
            self.assertIn("head", field_names)
            self.assertIn("count", field_names)
            self.assertTrue(meta.structs["complex_s"].has_bitfield)
            self.assertTrue(meta.structs["complex_s"].has_nested_agg)

            # Verify legacy seplogic skips mutating global setter instead of emitting bogus c1_global_get
            _, recs, sccs, _ = tf.analyze_project("DemoPCM", src_dir)
            all_fns = {r.name: r for r in recs}
            g_set_legacy = gs.synthesize_fn_spec(all_fns["set_log_level"], meta, {}, all_fns, engine="seplogic")
            self.assertFalse(g_set_legacy.is_provable)

            # Verify PCM engine synthesizes ALL 7 functions with M3/M8 upgrades!
            def ok_checker(path: Path, _timeout: int) -> ap.LeanCheckResult:
                v = ap.check_soundness(path.read_text(encoding="utf-8"))
                return ap.LeanCheckResult(v is None, 0.01, 0 if v is None else 2, "", v or "", v or "", v)

            out_pcm = d / "out_pcm"
            summary = ap.run_pipeline(
                project="DemoPCM",
                directory=src_dir,
                out_dir=out_pcm,
                jobs=1,
                checker_fn=ok_checker,
                engine="pcm",
            )
            self.assertEqual(summary["proved_pass1"], 7)
            by_fn = {f["name"]: f for f in summary["functions"]}
            self.assertEqual(by_fn["err_str"]["pattern"], "c0_str_switch_pcm")
            self.assertEqual(by_fn["set_log_level"]["pattern"], "c1_global_set_pcm")
            self.assertEqual(by_fn["get_count"]["pattern"], "c1_struct_get_pcm")
            self.assertEqual(by_fn["get_head_opt"]["pattern"], "c1_null_struct_get_pcm")
            self.assertEqual(by_fn["init_range"]["pattern"], "c1_struct_multi_set_pcm")
            self.assertEqual(by_fn["range_eq"]["pattern"], "c1_multi_struct_get_pcm")
            self.assertEqual(by_fn["read_u32"]["pattern"], "c1_scalar_ptr_get_pcm")

            lean_out = (out_pcm / "verified" / "Auto_pcm.lean").read_text(encoding="utf-8")
            self.assertIn("import SepLogic.PCM", lean_out)
            self.assertIn("CStrVal rv Frac.full bs", lean_out)
            self.assertIn("PointsToRW", lean_out)
            self.assertIn("OptStruct", lean_out)
            self.assertIn("ptrDiffLimit", lean_out)


if __name__ == "__main__":
    unittest.main()
