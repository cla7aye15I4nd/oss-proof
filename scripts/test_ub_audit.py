#!/usr/bin/env python3
"""Unit tests for `scripts/ub_audit.py` (Pragmatic Systems-C / ISO C2y UB Audit Scanner)."""

from __future__ import annotations

import json
import os
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ub_audit as ua  # noqa: E402


class TestPatchCorpusPrecisionRecall(unittest.TestCase):
    """Verify 100% recall on pre-patch bugs and 100% precision on post-patch fixes
    from both `patches/zlib.patch` and `patches/libpsl.patch`."""

    def test_verify_patch_corpus_pragmatic_c2y(self) -> None:
        ok, results = ua.verify_patch_corpus(dialect="pragmatic-c2y")
        self.assertGreaterEqual(len(results), 11)
        for r in results:
            self.assertTrue(r["recall_ok"], f"Missed pre-patch bug in {r['id']}: {r}")
            self.assertTrue(r["precision_ok"], f"False positive on post-patch fix in {r['id']}: {r}")
            self.assertEqual(r["post_categories"], [], f"Post-patch snippet not clean in {r['id']}: {r}")
        self.assertTrue(ok)

    def test_cli_verify_patch_corpus_json(self) -> None:
        rc = ua.main(["--verify-patch-corpus", "--json"])
        self.assertEqual(rc, 0)


class TestPragmaticC2yDialectPolicy(unittest.TestCase):
    """Verify ISO C2y (WG14 N3322) & Pragmatic Systems-C patterns are NOT flagged by default,
    and ARE surfaced only under `--dialect strict-c17` comparison mode."""

    BENIGN_C2Y_SNIPPET = r"""
typedef unsigned long size_t;
typedef unsigned int uint32_t;
int c2y_benign(unsigned char *p, unsigned char *q, int x) {
    unsigned char *a = NULL + 0;
    unsigned char *b = ((void *)0) + 0;
    long diff = NULL - NULL;
    p += 0;
    memcpy(p, q, 0);
    memmove(p, q, 0);
    memset(p, 0, 0);
    int shifted = x >> 8;
    uint32_t *w = (uint32_t *)p;
    return (int)(diff + shifted + (a == b) + (*w == 0));
}
"""

    def test_pragmatic_c2y_allows_benign_patterns(self) -> None:
        findings = ua.audit_source_snippet(self.BENIGN_C2Y_SNIPPET, dialect="pragmatic-c2y")
        self.assertEqual(findings, [], f"Pragmatic C2y should not flag benign patterns: {findings}")

    def test_strict_c17_flags_comparison_patterns(self) -> None:
        findings = ua.audit_source_snippet(self.BENIGN_C2Y_SNIPPET, dialect="strict-c17")
        rules = {f.rule for f in findings}
        self.assertTrue(all(f.category == "CAT_STRICT_C17" and f.severity == "LOW" for f in findings))
        self.assertIn("strict_c17_null_zero_arith", rules)
        self.assertIn("strict_c17_zero_len_memop", rules)
        self.assertIn("strict_c17_signed_rshift", rules)
        self.assertIn("strict_c17_ptr_type_pun", rules)


class TestCategoryDetectors(unittest.TestCase):
    """Targeted precision & recall tests for each category A-F."""

    def test_cat_a_signed_overflow_and_shifts(self) -> None:
        buggy = r"""
typedef struct { int cap; long pos; } buf_t;
int grow_and_shift(buf_t *b, int k, int n) {
    b->cap *= 2;
    b->pos += n;
    int m = 1 << 31;
    int s = k << 24;
    return m + s;
}
"""
        findings = ua.audit_source_snippet(buggy)
        cats = {f.category for f in findings}
        rules = {f.rule for f in findings}
        self.assertEqual(cats, {"CAT_A_SIGNED_OVERFLOW"})
        self.assertIn("signed_mul_growth", rules)
        self.assertIn("signed_add_sub_overflow", rules)
        self.assertIn("signed_left_shift", rules)

        safe = r"""
typedef unsigned long size_t;
typedef unsigned long uLong;
int safe_arith(const unsigned char *p, int n) {
    uLong m = (uLong)1 << 31;
    long long big = 1LL << 62;
    int masked = (p[0] & 0x1F) << 16;
    int i, sum = 0;
    for (i = 0; i < n; i++) {
        sum = i;
    }
    return (int)(m + big + masked + sum);
}
"""
        self.assertEqual(ua.audit_source_snippet(safe), [])

    def test_cat_b_ptr_oob_arith(self) -> None:
        buggy = r"""
typedef unsigned long size_t;
int scan_bad(const unsigned char *buf, size_t len, size_t step) {
    const unsigned char *end = buf + len;
    const unsigned char *p;
    if (!buf) return -1;
    if (buf + 4 > end) return -1;
    for (p = buf + len - 1; p >= buf; p--) {
        if (*p == 0) break;
    }
    p += step;
    return (int)(p - buf);
}
"""
        findings = ua.audit_source_snippet(buggy)
        rules = {f.rule for f in findings}
        self.assertTrue(all(f.category == "CAT_B_PTR_OOB_ARITH" for f in findings))
        self.assertIn("ptr_arith_before_null_check", rules)
        self.assertIn("ptr_add_in_bounds_check", rules)
        self.assertIn("backward_ptr_loop", rules)
        self.assertIn("ptr_add_assign_unguarded", rules)

        safe = r"""
typedef unsigned long size_t;
int scan_ok(const unsigned char *buf, size_t len, size_t step) {
    const unsigned char *end;
    const unsigned char *p;
    if (!buf) return -1;
    end = buf + len;
    if ((size_t)(end - buf) < 4) return -1;
    for (p = end; p > buf; p--) {
        if (p[-1] == 0) break;
    }
    if (step > (size_t)(end - p)) return -1;
    p += step;
    return (int)(p - buf);
}
"""
        self.assertEqual(ua.audit_source_snippet(safe), [])

    def test_cat_c_alloc_size_overflow(self) -> None:
        buggy = r"""
typedef unsigned long size_t;
void *alloc_bad(size_t n, size_t a, size_t b, void *old, size_t cap) {
    void *p = malloc(n * sizeof(long));
    void *q = malloc(a + b);
    void *r = realloc(old, cap *= 2);
    return p ? p : (q ? q : r);
}
"""
        findings = ua.audit_source_snippet(buggy)
        rules = {f.rule for f in findings}
        self.assertIn("alloc_mul_shift_overflow", rules)
        self.assertIn("alloc_add_overflow", rules)
        self.assertIn("alloc_inplace_mul", rules)

        safe = r"""
typedef unsigned long size_t;
void *alloc_ok(size_t n, void *old, size_t cap) {
    void *p = calloc(n, sizeof(long));
    if (!p) return NULL;
    if (cap > SIZE_MAX / 2) {
        free(p);
        return NULL;
    }
    void *r = realloc(old, cap *= 2);
    if (!r) {
        free(p);
        return NULL;
    }
    free(p);
    return r;
}
"""
        self.assertEqual(ua.audit_source_snippet(safe), [])

    def test_cat_d_fnptr_cast(self) -> None:
        buggy = r"""
void sort_items(void **arr, int n, int (*cmp)(const char **, const char **)) {
    qsort(arr, n, sizeof(void *), (int (*)(const void *, const void *))cmp);
}
"""
        findings = ua.audit_source_snippet(buggy)
        self.assertEqual(len(findings), 1)
        self.assertEqual(findings[0].category, "CAT_D_FNPTR_CAST")
        self.assertEqual(findings[0].severity, "HIGH")

        safe = r"""
void sort_ok(void **arr, int n, int (*cmp)(const void *, const void *)) {
    void (*null_cb)(void) = (void (*)(void))0;
    (void)null_cb;
    qsort(arr, n, sizeof(void *), cmp);
}
"""
        self.assertEqual(ua.audit_source_snippet(safe), [])

    def test_cat_e_bounds_check(self) -> None:
        buggy = r"""
int read_and_copy(int fd, const char *src) {
    char dst[32];
    int k = 0;
    long off = lseek(fd, 0, 1);
    if (off == -1) return -1;
    off -= 4;
    while (*src) {
        dst[k++] = *src++;
    }
    return (int)off + k;
}
"""
        findings = ua.audit_source_snippet(buggy)
        rules = {f.rule for f in findings}
        self.assertIn("syscall_eq_neg1", rules)
        self.assertIn("fixed_array_unchecked_inc", rules)

        safe = r"""
int read_and_copy_ok(int fd, const char *src) {
    char dst[32];
    int k = 0;
    long off = lseek(fd, 0, 1);
    if (off < 0) return -1;
    while (*src && k < 32) {
        dst[k++] = *src++;
    }
    return k;
}
"""
        self.assertEqual(ua.audit_source_snippet(safe), [])

    def test_cat_f_error_leak(self) -> None:
        buggy_goto = r"""
void *open_both(const char *path) {
    void *buf = malloc(128);
    void *fp = fopen(path, "r");
    if (!fp) return NULL;
    if (!buf) goto fail;
    return buf;
fail:
    free(buf);
    return NULL;
}
"""
        findings = ua.audit_source_snippet(buggy_goto)
        cats = {f.category for f in findings}
        self.assertIn("CAT_F_ERROR_LEAK", cats)

        buggy_early_ret = r"""
int parse_file(const char *path, int bad) {
    void *buf = malloc(64);
    if (!buf) return -1;
    if (bad) return -1;
    free(buf);
    return 0;
}
"""
        findings2 = ua.audit_source_snippet(buggy_early_ret)
        self.assertEqual(len(findings2), 1)
        self.assertEqual(findings2[0].category, "CAT_F_ERROR_LEAK")
        self.assertEqual(findings2[0].rule, "early_return_leak")

        safe = r"""
typedef struct { void *buf; } holder_t;
int parse_ok(holder_t *h, int bad) {
    void *buf = malloc(64);
    if (!buf) return -1;
    int rv = helper_new(&h->buf);
    if (rv < 0) {
        free(buf);
        return -1;
    }
    if (bad) goto cleanup;
    h->buf = buf;
    return 0;
cleanup:
    free(buf);
    return -1;
}
"""
        self.assertEqual(ua.audit_source_snippet(safe), [])


class TestCLeanParsingAndCLI(unittest.TestCase):
    """Test `.c.lean` parsing (comments, contracts, preprocessed INT_MAX) and CLI output."""

    SYNTH_C_LEAN = r"""
import C99.DSL
namespace Synth.Audit
open C99 Machine
c_typedef unsigned long size_t;
c_typedef struct vec { int cur; int max; void **items; } vec_t;
c_tu_begin auditTU "audit.c"

/- Pre-proof bug: unguarded v->max *= 2 and fnptr cast -/
c_fn int bad_c_lean(vec_t *v, int (*cmp)(const char **, const char **))
  requires true;
  modifies nothing;
{
  -- Lean comment with v->max *= 2 inside comment (must be ignored!)
  if (v->cur == v->max) {
    v->max *= 2;
  }
  qsort(v->items, v->cur, sizeof(void *), (int (*)(const void *, const void *))cmp);
  return 0;
}

c_fn int good_c_lean(vec_t *v)
  requires true;
{
  if (v->cur == v->max && v->max > 2147483647 / 2)
    return -1;
  if (v->cur == v->max) {
    v->max *= 2;
  }
  return 0;
}

c_tu_end auditTU
end Synth.Audit
"""

    def test_c_lean_parsing_and_dir_cli(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            d = Path(td)
            code_dir = d / "src"
            code_dir.mkdir()
            (code_dir / "audit.c.lean").write_text(self.SYNTH_C_LEAN, encoding="utf-8")
            out_dir = d / "out"

            rc = ua.main(["--dir", str(code_dir), "--out", str(out_dir)])
            self.assertEqual(rc, 0)

            rep = json.loads((out_dir / "ub_audit.json").read_text(encoding="utf-8"))
            md = (out_dir / "ub_audit.md").read_text(encoding="utf-8")

            self.assertEqual(rep["dialect"], "pragmatic-c2y")
            self.assertEqual(rep["functions_scanned"], 2)
            self.assertEqual(rep["total_findings"], 2)
            fns_flagged = {f["function"] for f in rep["findings"]}
            cats_flagged = {f["category"] for f in rep["findings"]}
            self.assertEqual(fns_flagged, {"bad_c_lean"})
            self.assertEqual(cats_flagged, {"CAT_A_SIGNED_OVERFLOW", "CAT_D_FNPTR_CAST"})
            # Exact line check: `v->max *= 2;` is on line 16 (leading newline in raw triple-quoted string)
            mul_f = next(f for f in rep["findings"] if f["category"] == "CAT_A_SIGNED_OVERFLOW")
            self.assertEqual(mul_f["line"], 16)
            self.assertIn("bad_c_lean", md)
            self.assertIn("CAT_D_FNPTR_CAST", md)

    def test_in_tree_projects_low_fp(self) -> None:
        clean_projects = [
            "Example", "Nghttp3", "Brotli", "Zstd",
            "Libunistring", "Nghttp2", "Ngtcp2", "Libssh2", "Libidn2",
        ]
        for proj in clean_projects:
            rep = ua.audit_target(project=proj, dialect="pragmatic-c2y")
            self.assertEqual(
                rep["total_findings"],
                0,
                f"Expected 0 findings on clean project {proj}, got {rep['findings']}",
            )
        psl_rep = ua.audit_target(project="Libpsl", dialect="pragmatic-c2y")
        self.assertGreaterEqual(psl_rep["functions_scanned"], 60)
        self.assertLessEqual(psl_rep["total_findings"], 2)
        self.assertLess(psl_rep["elapsed_sec"], 1.0)


class TestRegressionFixes(unittest.TestCase):
    """Regression tests for the 4 verified `scripts/ub_audit.py` bugs."""

    def test_octal_and_binary_integer_literals_do_not_crash(self) -> None:
        self.assertEqual(ua._parse_c_int_literal("0"), 0)
        self.assertEqual(ua._parse_c_int_literal("00"), 0)
        self.assertEqual(ua._parse_c_int_literal("077"), 63)
        self.assertEqual(ua._parse_c_int_literal("0377U"), 255)
        self.assertEqual(ua._parse_c_int_literal("0100UL"), 64)
        self.assertEqual(ua._parse_c_int_literal("0x1F"), 31)
        self.assertEqual(ua._parse_c_int_literal("0b1010"), 10)
        self.assertIsNone(ua._parse_c_int_literal("08"))
        self.assertIsNone(ua._parse_c_int_literal("09"))

        code = r"""
int octal_ops(int x, const unsigned char *p, const char *src) {
    char buf[0100];
    int k = 0;
    int a = (p[0] & 0377) << 010;
    int b = (x & 077) << 020;
    int c = 1 << 037;
    while (*src && k < 0100) {
        buf[k++] = *src++;
    }
    return a + b + c + (int)buf[0];
}
"""
        findings = ua.audit_source_snippet(code)
        # Only `1 << 037` (1 << 31) should be flagged; octal masks and octal array bound are safe.
        self.assertEqual(len(findings), 1, f"Unexpected findings on octal snippet: {findings}")
        self.assertEqual(findings[0].category, "CAT_A_SIGNED_OVERFLOW")
        self.assertEqual(findings[0].rule, "signed_left_shift")

    def test_extern_c_wrapper_extracts_enclosed_functions(self) -> None:
        code = r"""#include <stddef.h>
#if defined(__cplusplus) || defined(c_plusplus)
extern "C" {
#endif

typedef struct { int lim; } dec_state;

int brotli_like_bad(dec_state *s, const unsigned char *word, size_t len, size_t skip) {
    s->lim *= 8;
    if (word + skip > word + len) return -1;
    return s->lim;
}

int brotli_like_ok(int x) {
    return x;
}

#if defined(__cplusplus) || defined(c_plusplus)
}  /* extern "C" */
#endif
"""
        with tempfile.TemporaryDirectory() as td:
            f = Path(td) / "decode.c"
            f.write_text(code, encoding="utf-8")
            rep = ua.audit_target(directory=Path(td), dialect="pragmatic-c2y")
            self.assertEqual(rep["files_scanned"], 1)
            self.assertEqual(rep["functions_scanned"], 2)
            flagged_fns = {x["function"] for x in rep["findings"]}
            self.assertEqual(flagged_fns, {"brotli_like_bad"})
            # Exact line check: `s->lim *= 8;` is on line 9
            mul_f = next(x for x in rep["findings"] if x["rule"] == "signed_mul_growth")
            self.assertEqual(mul_f["line"], 9)

    def test_symlinked_directories_and_cycle_guard(self) -> None:
        buggy_c = r"""
void bad_cb(void **arr, int n, int (*cmp)(const char **, const char **)) {
    qsort(arr, n, sizeof(void *), (int (*)(const void *, const void *))cmp);
}
"""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            external = root / "external_src" / "nested"
            external.mkdir(parents=True)
            (external / "target.c").write_text(buggy_c, encoding="utf-8")

            scan_dir = root / "scan"
            scan_dir.mkdir()
            # Valid directory symlink to external tree
            os.symlink(external, scan_dir / "linked_nested")
            # Duplicate symlink to the same directory (must not double-scan)
            os.symlink(external, scan_dir / "linked_dup")
            # Direct self-cycle and ancestor cycle (must terminate safely)
            os.symlink(scan_dir, scan_dir / "cycle_self")
            sub = scan_dir / "sub"
            sub.mkdir()
            os.symlink(scan_dir, sub / "cycle_parent")
            # Broken symlink (must not crash)
            os.symlink(root / "does_not_exist", scan_dir / "broken_link")

            rep = ua.audit_target(directory=scan_dir, dialect="pragmatic-c2y")
            self.assertEqual(rep["files_scanned"], 1)
            self.assertEqual(rep["functions_scanned"], 1)
            self.assertEqual(rep["total_findings"], 1)
            self.assertEqual(rep["findings"][0]["category"], "CAT_D_FNPTR_CAST")

    def test_cat_f_out_param_constructors_and_cleanup_labels(self) -> None:
        safe_patterns = r"""
typedef enum {
    STATUS_OK = 0,
    STATUS_ERR_NOMEM = -1
} status_code;

typedef struct item item_t;

int nghttp2_session_callbacks_new(item_t **callbacks_ptr) {
    *callbacks_ptr = calloc(1, sizeof(void *));
    if (*callbacks_ptr == NULL) {
        return STATUS_ERR_NOMEM;
    }
    return 0;
}

int out_param_with_cast_new(void **out) {
    void *p = malloc(64);
    if (!p) {
        return -1;
    }
    *out = (void *)p;
    return 0;
}

status_code enum_status_create(item_t **out) {
    status_code result = item_create(out);
    if (result) {
        goto out;
    }
out:
    return result;
}

int braced_null_check_and_macro_free(void *session, int cond) {
    int rc = 0;
    struct item *it = item_create();
    if (!it) {
        rc = -1;
        goto out;
    }
    if (cond) {
        rc = -2;
        goto out;
    }
    return 0;
out:
    LIBSSH2_FREE(session, (void *)it);
    return rc;
}

int freed_on_main_path_before_goto(int bad) {
    struct item *bio = BIO_new();
    if (!bio) {
        return -1;
    }
    BIO_free(bio);
    if (bad) {
        goto fail;
    }
    return 0;
fail:
    return -1;
}
"""
        findings = ua.audit_source_snippet(safe_patterns)
        cat_f = [f for f in findings if f.category == "CAT_F_ERROR_LEAK"]
        self.assertEqual(cat_f, [], f"Unexpected CAT_F false positives: {cat_f}")

        # Verify real leaks AFTER an earlier conditional cleanup branch are still caught!
        real_leak = r"""
int leak_after_unrelated_branch(int c1, int c2) {
    void *buf = malloc(64);
    if (!buf) {
        return -1;
    }
    if (c1) {
        free(buf);
        return -1;
    }
    if (c2) {
        return -1;
    }
    free(buf);
    return 0;
}
"""
        leak_findings = ua.audit_source_snippet(real_leak)
        self.assertEqual(len(leak_findings), 1, f"Expected real leak after unrelated branch: {leak_findings}")
        self.assertEqual(leak_findings[0].category, "CAT_F_ERROR_LEAK")
        self.assertEqual(leak_findings[0].rule, "early_return_leak")


if __name__ == "__main__":
    unittest.main()
