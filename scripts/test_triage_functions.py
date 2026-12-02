#!/usr/bin/env python3
"""Unit tests for `scripts/triage_functions.py`."""

from __future__ import annotations

import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import triage_functions as tf  # noqa: E402


SYNTHETIC_C_LEAN = r"""
import C99.DSL

namespace Synth.Demo

open C99 Machine

c_spec_pred ok [m'] := True
c_link_alias local := static
c_typedef struct item * item_p;
c_global static const int table[4] = { 1, 2, 3, 4 };
c_macro TBL(i) := table[(i) & 3]

/- Nested /- Lean comment -/ with 'single' quotes -/
c_tu_begin synthTU "synth.c"

c_fn int pure_arith(unsigned d)
  requires true;
  ensures view' == view;
{
  -- Lean line comment with 'prime
  return (int)(d + 22 + 75 * (d < 26));
}

c_fn const char * err_str(int code) {
  switch (code) {
  case -1: return "ERR_ONE";
  case -2: return "ERR_TWO";
  default: return "OK";
  }
}

c_fn local int read_field(const item_p p) {
  if (!p)
    return -1;
  return p->val + pure_arith(1);
}

c_fn int read_tbl(int idx) {
  return TBL(idx);
}

c_fn void free_wrap(char *p) {
  if (!p)
    return;
  free(p);
}

c_fn unsigned long sum_vec(const unsigned long *arr, unsigned long n) {
  unsigned long i, acc = 0;
  for (i = 0; i < n; i++) {
    acc += arr[i];
  }
  return acc;
}

c_fn int nested_hard(int n) {
  int i, j, s = 0;
  for (i = 0; i < n; i++) {
    for (j = 0; j < n; j++) {
      s += i + j;
    }
  }
  return s;
}

c_fn local int rec_a(int n) {
  if (n <= 0) return 0;
  return rec_b(n - 1);
}

c_fn local int rec_b(int n) {
  if (n <= 0) return 1;
  return rec_a(n - 1);
}

c_fn int cb_hard(int (*cmp)(const void *, const void *), const void *a, const void *b) {
  return cmp(a, b);
}

c_tu_end synthTU

end Synth.Demo
"""


class TestTriageFunctions(unittest.TestCase):
    def test_synthetic_ast_triage_and_scc(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            (d / "synth.c.lean").write_text(SYNTHETIC_C_LEAN, encoding="utf-8")
            _, records, sccs, _ = tf.analyze_project("Synth", d)
            by_name = {r.name: r for r in records}

            self.assertEqual(len(records), 10)
            self.assertEqual(by_name["pure_arith"].tier, "CLASS_0_TRIVIAL")
            self.assertEqual(by_name["err_str"].tier, "CLASS_0_TRIVIAL")
            self.assertTrue(by_name["err_str"].features.has_switch)
            self.assertEqual(by_name["read_field"].tier, "CLASS_1_ACCESSOR")
            self.assertTrue(by_name["read_field"].is_static)
            self.assertTrue(by_name["read_field"].features.has_null_guard)
            self.assertEqual(by_name["read_tbl"].tier, "CLASS_1_ACCESSOR")
            self.assertEqual(by_name["free_wrap"].tier, "CLASS_2_WRAPPER")
            self.assertEqual(by_name["sum_vec"].tier, "CLASS_3_SIMPLE_LOOP")
            self.assertEqual(by_name["nested_hard"].tier, "CLASS_4_HARD")
            self.assertEqual(by_name["cb_hard"].tier, "CLASS_4_HARD")
            self.assertEqual(by_name["rec_a"].tier, "CLASS_4_HARD")
            self.assertEqual(by_name["rec_b"].tier, "CLASS_4_HARD")

            # Mutual recursion SCC check
            self.assertTrue(by_name["rec_a"].is_recursive)
            self.assertEqual(by_name["rec_a"].scc_id, by_name["rec_b"].scc_id)

            # Bottom-up topological order: callee scc_id <= caller scc_id
            for fn in records:
                for callee in fn.internal_calls:
                    self.assertLessEqual(by_name[callee].scc_id, fn.scc_id)

            # Scaffold emits Auto_synth.lean with C0/C2/C3 auto-proofs and C1 template for opaque structs
            out = d / "out"
            rc = tf.main(["scaffold", "--project", "Synth", "--dir", str(d), "--out", str(out)])
            self.assertEqual(rc, 0)
            auto_lean = (out / "Auto_synth.lean").read_text(encoding="utf-8")
            self.assertIn("theorem pure_arith_auto_body", auto_lean)
            self.assertIn("c_accessor", auto_lean)
            self.assertIn("theorem err_str_auto_body", auto_lean)
            self.assertIn("theorem free_wrap_auto_body", auto_lean)
            self.assertIn("c_free_wrap", auto_lean)
            self.assertIn("theorem sum_vec_auto_body", auto_lean)
            self.assertIn("c_loop_counted_scan", auto_lean)
            self.assertIn("TEMPLATE (`CLASS_1_ACCESSOR`", auto_lean)

    def test_real_projects_speed_and_counts(self) -> None:
        expected_min = {"Example": 2, "Nghttp3": 1, "Libpsl": 60, "Zlib": 160}
        for proj, min_fns in expected_min.items():
            _, records, sccs, elapsed = tf.analyze_project(proj, None)
            self.assertGreaterEqual(len(records), min_fns, f"{proj} function count too low")
            self.assertLess(elapsed, 2.0, f"{proj} triage exceeded 2s budget ({elapsed:.2f}s)")
            by_name = {r.name: r for r in records}
            for fn in records:
                for c in fn.internal_calls:
                    self.assertLessEqual(by_name[c].scc_id, fn.scc_id)

        # Spot-check canonical benchmark examples from the specification
        _, psl_recs, _, _ = tf.analyze_project("Libpsl", None)
        psl = {r.name: r for r in psl_recs}
        self.assertEqual(psl["hexval"].tier, "CLASS_0_TRIVIAL")
        self.assertEqual(psl["encode_digit"].tier, "CLASS_0_TRIVIAL")
        self.assertEqual(psl["isspace_ascii"].tier, "CLASS_0_TRIVIAL")
        self.assertEqual(psl["psl_builtin"].tier, "CLASS_1_ACCESSOR")
        self.assertEqual(psl["psl_suffix_count"].tier, "CLASS_1_ACCESSOR")
        self.assertEqual(psl["psl_is_public_suffix"].tier, "CLASS_2_WRAPPER")
        self.assertEqual(psl["psl_free_string"].tier, "CLASS_2_WRAPPER")
        self.assertEqual(psl["str_is_ascii"].tier, "CLASS_3_SIMPLE_LOOP")
        self.assertEqual(psl["psl_load_fp"].tier, "CLASS_4_HARD")

    def test_star_write_decl_not_false_positive(self) -> None:
        src = r"""
import C99.DSL
namespace StarDecl
open C99 Machine
c_tu_begin starTU "star.c"
c_fn unsigned int sum_end(const unsigned int *s, unsigned long n) {
  const unsigned int *s_end = s + n;
  unsigned int acc = 0;
  while (s < s_end) { acc += *s++; }
  return acc;
}
c_fn void write_deref(unsigned int *p, unsigned int v) {
  *p = v;
}
c_tu_end starTU
end StarDecl
"""
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            (d / "star.c.lean").write_text(src, encoding="utf-8")
            _, records, _, _ = tf.analyze_project("StarDecl", d)
            by_name = {r.name: r for r in records}
            self.assertFalse(by_name["sum_end"].features.has_ptr_write)
            self.assertTrue(by_name["write_deref"].features.has_ptr_write)


if __name__ == "__main__":
    unittest.main()
