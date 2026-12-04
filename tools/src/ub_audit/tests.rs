//! All 16 unit and integration tests ported 1-for-1 from `scripts/test_ub_audit.py`.

use std::collections::BTreeSet;
use std::fs;
use std::process::ExitCode;

#[cfg(unix)]
use std::os::unix::fs::symlink;

use super::corpus::verify_patch_corpus;
use super::detectors::audit_source_snippet;
use super::parser::parse_c_int_literal;
use super::{audit_target, run_cli};
use crate::common::TempDirGuard;
use crate::proof_driver::json;

const BENIGN_C2Y_SNIPPET: &str = r#"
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
"#;

const SYNTH_C_LEAN: &str = r#"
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
"#;

// 1. TestPatchCorpusPrecisionRecall
#[test]
fn test_verify_patch_corpus_pragmatic_c2y() {
    let (ok, results) = verify_patch_corpus("pragmatic-c2y");
    assert!(results.len() >= 11);
    for r in &results {
        assert!(r.recall_ok, "Missed pre-patch bug in {}: {:?}", r.id, r);
        assert!(
            r.precision_ok,
            "False positive on post-patch fix in {}: {:?}",
            r.id, r
        );
        assert!(
            r.post_categories.is_empty(),
            "Post-patch snippet not clean in {}: {:?}",
            r.id, r
        );
    }
    assert!(ok);
}

// 2. TestPatchCorpusPrecisionRecall CLI JSON
#[test]
fn test_cli_verify_patch_corpus_json() {
    let rc = run_cli(&["--verify-patch-corpus".into(), "--json".into()]).unwrap();
    assert_eq!(rc, ExitCode::SUCCESS);
}

// 3. TestPragmaticC2yDialectPolicy - allows benign
#[test]
fn test_pragmatic_c2y_allows_benign_patterns() {
    let findings = audit_source_snippet(BENIGN_C2Y_SNIPPET, "snippet.c", false, "pragmatic-c2y");
    assert!(
        findings.is_empty(),
        "Pragmatic C2y should not flag benign patterns: {:?}",
        findings
    );
}

// 4. TestPragmaticC2yDialectPolicy - strict-c17 flags comparison patterns
#[test]
fn test_strict_c17_flags_comparison_patterns() {
    let findings = audit_source_snippet(BENIGN_C2Y_SNIPPET, "snippet.c", false, "strict-c17");
    let rules: BTreeSet<&str> = findings.iter().map(|f| f.rule.as_str()).collect();
    assert!(findings
        .iter()
        .all(|f| f.category == "CAT_STRICT_C17" && f.severity == "LOW"));
    assert!(rules.contains("strict_c17_null_zero_arith"));
    assert!(rules.contains("strict_c17_zero_len_memop"));
    assert!(rules.contains("strict_c17_signed_rshift"));
    assert!(rules.contains("strict_c17_ptr_type_pun"));
}

// 5. Category A
#[test]
fn test_cat_a_signed_overflow_and_shifts() {
    let buggy = r#"
typedef struct { int cap; long pos; } buf_t;
int grow_and_shift(buf_t *b, int k, int n) {
    b->cap *= 2;
    b->pos += n;
    int m = 1 << 31;
    int s = k << 24;
    return m + s;
}
"#;
    let findings = audit_source_snippet(buggy, "snippet.c", false, "pragmatic-c2y");
    let cats: BTreeSet<&str> = findings.iter().map(|f| f.category.as_str()).collect();
    let rules: BTreeSet<&str> = findings.iter().map(|f| f.rule.as_str()).collect();
    assert_eq!(cats, BTreeSet::from(["CAT_A_SIGNED_OVERFLOW"]));
    assert!(rules.contains("signed_mul_growth"));
    assert!(rules.contains("signed_add_sub_overflow"));
    assert!(rules.contains("signed_left_shift"));

    let safe = r#"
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
"#;
    assert_eq!(
        audit_source_snippet(safe, "snippet.c", false, "pragmatic-c2y"),
        vec![]
    );
}

// 6. Category B
#[test]
fn test_cat_b_ptr_oob_arith() {
    let buggy = r#"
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
"#;
    let findings = audit_source_snippet(buggy, "snippet.c", false, "pragmatic-c2y");
    let rules: BTreeSet<&str> = findings.iter().map(|f| f.rule.as_str()).collect();
    assert!(findings.iter().all(|f| f.category == "CAT_B_PTR_OOB_ARITH"));
    assert!(rules.contains("ptr_arith_before_null_check"));
    assert!(rules.contains("ptr_add_in_bounds_check"));
    assert!(rules.contains("backward_ptr_loop"));
    assert!(rules.contains("ptr_add_assign_unguarded"));

    let safe = r#"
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
"#;
    assert_eq!(
        audit_source_snippet(safe, "snippet.c", false, "pragmatic-c2y"),
        vec![]
    );
}

// 7. Category C
#[test]
fn test_cat_c_alloc_size_overflow() {
    let buggy = r#"
typedef unsigned long size_t;
void *alloc_bad(size_t n, size_t a, size_t b, void *old, size_t cap) {
    void *p = malloc(n * sizeof(long));
    void *q = malloc(a + b);
    void *r = realloc(old, cap *= 2);
    return p ? p : (q ? q : r);
}
"#;
    let findings = audit_source_snippet(buggy, "snippet.c", false, "pragmatic-c2y");
    let rules: BTreeSet<&str> = findings.iter().map(|f| f.rule.as_str()).collect();
    assert!(rules.contains("alloc_mul_shift_overflow"));
    assert!(rules.contains("alloc_add_overflow"));
    assert!(rules.contains("alloc_inplace_mul"));

    let safe = r#"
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
"#;
    assert_eq!(
        audit_source_snippet(safe, "snippet.c", false, "pragmatic-c2y"),
        vec![]
    );
}

// 8. Category D
#[test]
fn test_cat_d_fnptr_cast() {
    let buggy = r#"
void sort_items(void **arr, int n, int (*cmp)(const char **, const char **)) {
    qsort(arr, n, sizeof(void *), (int (*)(const void *, const void *))cmp);
}
"#;
    let findings = audit_source_snippet(buggy, "snippet.c", false, "pragmatic-c2y");
    assert_eq!(findings.len(), 1);
    assert_eq!(findings[0].category, "CAT_D_FNPTR_CAST");
    assert_eq!(findings[0].severity, "HIGH");

    let safe = r#"
void sort_ok(void **arr, int n, int (*cmp)(const void *, const void *)) {
    void (*null_cb)(void) = (void (*)(void))0;
    (void)null_cb;
    qsort(arr, n, sizeof(void *), cmp);
}
"#;
    assert_eq!(
        audit_source_snippet(safe, "snippet.c", false, "pragmatic-c2y"),
        vec![]
    );
}

// 9. Category E
#[test]
fn test_cat_e_bounds_check() {
    let buggy = r#"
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
"#;
    let findings = audit_source_snippet(buggy, "snippet.c", false, "pragmatic-c2y");
    let rules: BTreeSet<&str> = findings.iter().map(|f| f.rule.as_str()).collect();
    assert!(rules.contains("syscall_eq_neg1"));
    assert!(rules.contains("fixed_array_unchecked_inc"));

    let safe = r#"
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
"#;
    assert_eq!(
        audit_source_snippet(safe, "snippet.c", false, "pragmatic-c2y"),
        vec![]
    );
}

// 10. Category F
#[test]
fn test_cat_f_error_leak() {
    let buggy_goto = r#"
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
"#;
    let findings = audit_source_snippet(buggy_goto, "snippet.c", false, "pragmatic-c2y");
    let cats: BTreeSet<&str> = findings.iter().map(|f| f.category.as_str()).collect();
    assert!(cats.contains("CAT_F_ERROR_LEAK"));

    let buggy_early_ret = r#"
int parse_file(const char *path, int bad) {
    void *buf = malloc(64);
    if (!buf) return -1;
    if (bad) return -1;
    free(buf);
    return 0;
}
"#;
    let findings2 = audit_source_snippet(buggy_early_ret, "snippet.c", false, "pragmatic-c2y");
    assert_eq!(findings2.len(), 1);
    assert_eq!(findings2[0].category, "CAT_F_ERROR_LEAK");
    assert_eq!(findings2[0].rule, "early_return_leak");

    let safe = r#"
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
"#;
    assert_eq!(
        audit_source_snippet(safe, "snippet.c", false, "pragmatic-c2y"),
        vec![]
    );
}

// 11. `.c.lean` parsing and `--dir` / `--out` CLI
#[test]
fn test_c_lean_parsing_and_dir_cli() {
    let tmp = TempDirGuard::new("oss-proof-ub-clean").unwrap();
    let code_dir = tmp.path.join("src");
    fs::create_dir_all(&code_dir).unwrap();
    fs::write(code_dir.join("audit.c.lean"), SYNTH_C_LEAN).unwrap();
    let out_dir = tmp.path.join("out");

    let rc = run_cli(&[
        "--dir".into(),
        code_dir.display().to_string(),
        "--out".into(),
        out_dir.display().to_string(),
    ])
    .unwrap();
    assert_eq!(rc, ExitCode::SUCCESS);

    let json_text = fs::read_to_string(out_dir.join("ub_audit.json")).unwrap();
    let rep = json::parse(&json_text).unwrap();
    let obj = rep.as_object().unwrap();
    let md = fs::read_to_string(out_dir.join("ub_audit.md")).unwrap();

    assert_eq!(obj["dialect"].as_str(), Some("pragmatic-c2y"));
    assert_eq!(obj["functions_scanned"].as_i64(), Some(2));
    assert_eq!(obj["total_findings"].as_i64(), Some(2));

    let json::JsonValue::Array(findings) = &obj["findings"] else {
        panic!("expected findings array");
    };
    let fns_flagged: BTreeSet<&str> = findings
        .iter()
        .map(|f| f.as_object().unwrap()["function"].as_str().unwrap())
        .collect();
    let cats_flagged: BTreeSet<&str> = findings
        .iter()
        .map(|f| f.as_object().unwrap()["category"].as_str().unwrap())
        .collect();
    assert_eq!(fns_flagged, BTreeSet::from(["bad_c_lean"]));
    assert_eq!(
        cats_flagged,
        BTreeSet::from(["CAT_A_SIGNED_OVERFLOW", "CAT_D_FNPTR_CAST"])
    );
    let mul_f = findings
        .iter()
        .find(|f| f.as_object().unwrap()["category"].as_str() == Some("CAT_A_SIGNED_OVERFLOW"))
        .unwrap();
    assert_eq!(mul_f.as_object().unwrap()["line"].as_i64(), Some(16));
    assert!(md.contains("bad_c_lean"));
    assert!(md.contains("CAT_D_FNPTR_CAST"));
}

// 12. In-tree projects low false-positive rate
#[test]
fn test_in_tree_projects_low_fp() {
    let clean_projects = [
        "Example",
    ];
    for proj in clean_projects {
        let rep = audit_target(Some(proj), None, "pragmatic-c2y", "LOW", None).unwrap();
        assert_eq!(
            rep.total_findings(),
            0,
            "Expected 0 findings on clean project {proj}, got {:?}",
            rep.findings
        );
    }
    let psl_rep = audit_target(Some("Libpsl"), None, "pragmatic-c2y", "LOW", None).unwrap();
    assert!(psl_rep.functions_scanned >= 60);
    assert!(psl_rep.total_findings() <= 2);
    assert!(psl_rep.elapsed_sec < 1.0);

    // Full 100%-translated multi-TU libraries: check bounded findings-per-function density.
    for (proj, min_files, min_fns, max_pct) in [
        ("Brotli", 35, 3000, 10),
        ("Curl", 193, 12000, 5),
        ("Krb5", 566, 40000, 5),
        ("Libidn2", 73, 450, 15),
        ("Libssh2", 30, 450, 35),
        ("Libunistring", 591, 3000, 15),
        ("Nghttp2", 26, 800, 10),
        ("Nghttp3", 32, 800, 10),
        ("Ngtcp2", 46, 2000, 10),
        ("OpenLDAP", 126, 1100, 25),
        ("OpenSSL", 1085, 22000, 10),
        ("Zstd", 30, 5000, 15),
    ] {
        let rep = audit_target(Some(proj), None, "pragmatic-c2y", "LOW", None).unwrap();
        assert!(rep.files_scanned >= min_files, "{proj}: files_scanned={}", rep.files_scanned);
        assert!(rep.functions_scanned >= min_fns, "{proj}: functions_scanned={}", rep.functions_scanned);
        assert!(
            rep.total_findings() * 100 <= rep.functions_scanned * max_pct,
            "{proj}: high finding density {}/{}",
            rep.total_findings(),
            rep.functions_scanned
        );
    }
}

// 13. Regression: octal and binary integer literals
#[test]
fn test_octal_and_binary_integer_literals_do_not_crash() {
    assert_eq!(parse_c_int_literal("0"), Some(0));
    assert_eq!(parse_c_int_literal("00"), Some(0));
    assert_eq!(parse_c_int_literal("077"), Some(63));
    assert_eq!(parse_c_int_literal("0377U"), Some(255));
    assert_eq!(parse_c_int_literal("0100UL"), Some(64));
    assert_eq!(parse_c_int_literal("0x1F"), Some(31));
    assert_eq!(parse_c_int_literal("0b1010"), Some(10));
    assert_eq!(parse_c_int_literal("08"), None);
    assert_eq!(parse_c_int_literal("09"), None);

    let code = r#"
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
"#;
    let findings = audit_source_snippet(code, "snippet.c", false, "pragmatic-c2y");
    assert_eq!(
        findings.len(),
        1,
        "Unexpected findings on octal snippet: {:?}",
        findings
    );
    assert_eq!(findings[0].category, "CAT_A_SIGNED_OVERFLOW");
    assert_eq!(findings[0].rule, "signed_left_shift");
}

// 14. Regression: `extern "C" { ... }` wrapper
#[test]
fn test_extern_c_wrapper_extracts_enclosed_functions() {
    let code = r#"#include <stddef.h>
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
"#;
    let tmp = TempDirGuard::new("oss-proof-ub-externc").unwrap();
    fs::write(tmp.path.join("decode.c"), code).unwrap();
    let rep = audit_target(None, Some(&tmp.path), "pragmatic-c2y", "LOW", None).unwrap();
    assert_eq!(rep.files_scanned, 1);
    assert_eq!(rep.functions_scanned, 2);
    let flagged_fns: BTreeSet<&str> = rep.findings.iter().map(|f| f.function.as_str()).collect();
    assert_eq!(flagged_fns, BTreeSet::from(["brotli_like_bad"]));
    let mul_f = rep
        .findings
        .iter()
        .find(|f| f.rule == "signed_mul_growth")
        .unwrap();
    assert_eq!(mul_f.line, 9);
}

// 15. Regression: symlinked directories and cycle guard
#[cfg(unix)]
#[test]
fn test_symlinked_directories_and_cycle_guard() {
    let buggy_c = r#"
void bad_cb(void **arr, int n, int (*cmp)(const char **, const char **)) {
    qsort(arr, n, sizeof(void *), (int (*)(const void *, const void *))cmp);
}
"#;
    let tmp = TempDirGuard::new("oss-proof-ub-symlink").unwrap();
    let external = tmp.path.join("external_src").join("nested");
    fs::create_dir_all(&external).unwrap();
    fs::write(external.join("target.c"), buggy_c).unwrap();

    let scan_dir = tmp.path.join("scan");
    fs::create_dir_all(&scan_dir).unwrap();
    symlink(&external, scan_dir.join("linked_nested")).unwrap();
    symlink(&external, scan_dir.join("linked_dup")).unwrap();
    symlink(&scan_dir, scan_dir.join("cycle_self")).unwrap();
    let sub = scan_dir.join("sub");
    fs::create_dir_all(&sub).unwrap();
    symlink(&scan_dir, sub.join("cycle_parent")).unwrap();
    symlink(tmp.path.join("does_not_exist"), scan_dir.join("broken_link")).unwrap();

    let rep = audit_target(None, Some(&scan_dir), "pragmatic-c2y", "LOW", None).unwrap();
    assert_eq!(rep.files_scanned, 1);
    assert_eq!(rep.functions_scanned, 1);
    assert_eq!(rep.total_findings(), 1);
    assert_eq!(rep.findings[0].category, "CAT_D_FNPTR_CAST");
}

// 16. Regression: CAT_F out-param constructors and cleanup labels
#[test]
fn test_cat_f_out_param_constructors_and_cleanup_labels() {
    let safe_patterns = r#"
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
"#;
    let findings = audit_source_snippet(safe_patterns, "snippet.c", false, "pragmatic-c2y");
    let cat_f: Vec<_> = findings
        .iter()
        .filter(|f| f.category == "CAT_F_ERROR_LEAK")
        .collect();
    assert!(cat_f.is_empty(), "Unexpected CAT_F false positives: {:?}", cat_f);

    let real_leak = r#"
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
"#;
    let leak_findings = audit_source_snippet(real_leak, "snippet.c", false, "pragmatic-c2y");
    assert_eq!(
        leak_findings.len(),
        1,
        "Expected real leak after unrelated branch: {:?}",
        leak_findings
    );
    assert_eq!(leak_findings[0].category, "CAT_F_ERROR_LEAK");
    assert_eq!(leak_findings[0].rule, "early_return_leak");
}
