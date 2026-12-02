//! Built-in patch corpus verification (`--verify-patch-corpus`):
//! 11 real pre-patch vs post-patch cases derived directly from `patches/zlib.patch`
//! and `patches/libpsl.patch`.

use std::collections::BTreeSet;

use super::detectors::audit_source_snippet;
use crate::proof_driver::json::JsonValue;

pub struct PatchCorpusCase {
    pub id: &'static str,
    pub source: &'static str,
    pub expected_category: &'static str,
    pub also_expected_pre: &'static [&'static str],
    pub pre: &'static str,
    pub post: &'static str,
}

pub const PATCH_CORPUS: &[PatchCorpusCase] = &[
    PatchCorpusCase {
        id: "libpsl_GetNextOffset_ptr_add_and_step",
        source: "patches/libpsl.patch (src/lookup_string_in_fixed_set.c:GetNextOffset)",
        expected_category: "CAT_B_PTR_OOB_ARITH",
        also_expected_pre: &[],
        pre: r#"
typedef unsigned long size_t;
static int GetNextOffset(const unsigned char **pos, const unsigned char *end, const unsigned char **offset) {
    size_t bytes_consumed;
    if (*pos == end) return 0;
    CHECK_LT(*pos + 2, end);
    switch (**pos & 0x60) {
    case 0x60:
        *offset += (((*pos)[0] & 0x1F) << 16) | ((*pos)[1] << 8) | (*pos)[2];
        bytes_consumed = 3;
        break;
    default:
        *offset += (*pos)[0] & 0x3F;
        bytes_consumed = 1;
    }
    *pos += bytes_consumed;
    return 1;
}
"#,
        post: r#"
typedef unsigned long size_t;
static int GetNextOffset(const unsigned char **pos, const unsigned char *end, const unsigned char **offset) {
    size_t bytes_consumed;
    size_t step;
    if (*pos == end) return 0;
    if ((size_t)(end - *pos) < 3) return 0;
    switch (**pos & 0x60) {
    case 0x60:
        step = (size_t)((((*pos)[0] & 0x1F) << 16) | ((*pos)[1] << 8) | (*pos)[2]);
        bytes_consumed = 3;
        break;
    default:
        step = (size_t)((*pos)[0] & 0x3F);
        bytes_consumed = 1;
    }
    if (step > (size_t)(end - *offset)) return 0;
    *offset += step;
    *pos += bytes_consumed;
    return 1;
}
"#,
    },
    PatchCorpusCase {
        id: "libpsl_LookupStringInFixedSet_null_arith",
        source: "patches/libpsl.patch (src/lookup_string_in_fixed_set.c:LookupStringInFixedSet)",
        expected_category: "CAT_B_PTR_OOB_ARITH",
        also_expected_pre: &[],
        pre: r#"
typedef unsigned long size_t;
int LookupStringInFixedSet(const unsigned char *graph, size_t length, const char *key, size_t key_length) {
    const unsigned char *pos = graph;
    const unsigned char *end = graph + length;
    const char *key_end = key + key_length;
    if (!graph || !key) return -1;
    return (int)(end - pos) + (int)(key_end - key);
}
"#,
        post: r#"
typedef unsigned long size_t;
int LookupStringInFixedSet(const unsigned char *graph, size_t length, const char *key, size_t key_length) {
    const unsigned char *pos = graph;
    const unsigned char *end;
    const char *key_end;
    if (!graph || !key) return -1;
    end = graph + length;
    key_end = key + key_length;
    return (int)(end - pos) + (int)(key_end - key);
}
"#,
    },
    PatchCorpusCase {
        id: "libpsl_vector_add_signed_max_overflow",
        source: "patches/libpsl.patch (src/psl.c:vector_add)",
        expected_category: "CAT_A_SIGNED_OVERFLOW",
        also_expected_pre: &[],
        pre: r#"
typedef struct { int cur; int max; void **entry; } psl_vector_t;
static int vector_add(psl_vector_t *v, const void *elem) {
    if (v) {
        if (v->max == v->cur) {
            void *m = realloc(v->entry, v->max * 2 * sizeof(void *));
            if (m) {
                v->entry = m;
                v->max *= 2;
            } else {
                return -1;
            }
        }
        v->entry[v->cur++] = (void *)elem;
        return v->cur - 1;
    }
    return -1;
}
"#,
        post: r#"
typedef struct { int cur; int max; void **entry; } psl_vector_t;
static int vector_add(psl_vector_t *v, const void *elem) {
    if (v) {
        if (v->cur == v->max && v->max > INT_MAX / 2)
            return -1;
        if (v->max == v->cur) {
            void *m = realloc(v->entry, v->max * 2 * sizeof(void *));
            if (m) {
                v->entry = m;
                v->max *= 2;
            } else {
                return -1;
            }
        }
        v->entry[v->cur++] = (void *)elem;
        return v->cur - 1;
    }
    return -1;
}
"#,
    },
    PatchCorpusCase {
        id: "libpsl_vector_sort_fnptr_cast",
        source: "patches/libpsl.patch (src/psl.c:vector_sort)",
        expected_category: "CAT_D_FNPTR_CAST",
        also_expected_pre: &[],
        pre: r#"
typedef struct { int (*cmp)(const char **, const char **); void **entry; int cur; } psl_vector_t;
static void vector_sort(psl_vector_t *v) {
    if (v && v->cmp)
        qsort(v->entry, v->cur, sizeof(void *), (int(*)(const void *, const void *))v->cmp);
}
"#,
        post: r#"
typedef struct { int (*cmp)(const void *, const void *); void **entry; int cur; } psl_vector_t;
static void vector_sort(psl_vector_t *v) {
    if (v && v->cmp)
        qsort(v->entry, v->cur, sizeof(*v->entry), v->cmp);
}
"#,
    },
    PatchCorpusCase {
        id: "libpsl_backward_ptr_loop",
        source: "patches/libpsl.patch (src/psl.c:psl_unregistrable_domain)",
        expected_category: "CAT_B_PTR_OOB_ARITH",
        also_expected_pre: &[],
        pre: r#"
const char *psl_unregistrable_domain(const char *domain) {
    const char *p;
    int nlabels = 0;
    for (p = domain + strlen(domain) - 1; p >= domain; p--) {
        if (*p == '.' && ++nlabels > 8) {
            domain = p + 1;
            break;
        }
    }
    return domain;
}
"#,
        post: r#"
const char *psl_unregistrable_domain(const char *domain) {
    const char *p;
    int nlabels = 0;
    for (p = domain + strlen(domain); p > domain; p--) {
        if (p[-1] == '.' && ++nlabels > 8) {
            domain = p;
            break;
        }
    }
    return domain;
}
"#,
    },
    PatchCorpusCase {
        id: "libpsl_load_fp_realloc_overflow",
        source: "patches/libpsl.patch (src/psl.c:psl_load_fp)",
        expected_category: "CAT_C_ALLOC_SIZE_OVERFLOW",
        also_expected_pre: &[],
        pre: r#"
typedef unsigned long size_t;
void *load_dafsa(void *dafsa, size_t len, size_t size) {
    void *m;
    if (len >= size) {
        if (!(m = realloc(dafsa, size *= 2)))
            return NULL;
        dafsa = m;
    }
    return dafsa;
}
"#,
        post: r#"
typedef unsigned long size_t;
void *load_dafsa(void *dafsa, size_t len, size_t size) {
    void *m;
    if (len >= size) {
        if (size > (size_t)-1 / 2 || !(m = realloc(dafsa, size *= 2)))
            return NULL;
        dafsa = m;
    }
    return dafsa;
}
"#,
    },
    PatchCorpusCase {
        id: "libpsl_load_fp_counter_overflow_and_idna_leak",
        source: "patches/libpsl.patch (src/psl.c:psl_load_fp)",
        expected_category: "CAT_A_SIGNED_OVERFLOW",
        also_expected_pre: &["CAT_F_ERROR_LEAK"],
        pre: r#"
typedef struct { int nexceptions; int nsuffixes; } psl_ctx_t;
psl_ctx_t *load_rules(psl_ctx_t *psl, const char *p) {
    void *idna = psl_idna_open();
    if (!psl) goto fail;
    do {
        if (*p == '!') {
            psl->nexceptions++;
        } else {
            psl->nsuffixes++;
        }
    } while (*++p);
    psl_idna_close(idna);
    return psl;
fail:
    psl_free(psl);
    return NULL;
}
"#,
        post: r#"
typedef struct { int nexceptions; int nsuffixes; } psl_ctx_t;
psl_ctx_t *load_rules(psl_ctx_t *psl, const char *p) {
    void *idna = psl_idna_open();
    if (!psl) goto fail_idna;
    do {
        if (*p == '!') {
            if (psl->nexceptions == INT_MAX) goto fail_idna;
            psl->nexceptions++;
        } else {
            if (psl->nsuffixes == INT_MAX) goto fail_idna;
            psl->nsuffixes++;
        }
    } while (*++p);
    psl_idna_close(idna);
    return psl;
fail_idna:
    psl_idna_close(idna);
fail:
    psl_free(psl);
    return NULL;
}
"#,
    },
    PatchCorpusCase {
        id: "libpsl_is_ip6_continue_bound_bypass",
        source: "patches/libpsl.patch (src/psl.c:is_ip6)",
        expected_category: "CAT_E_BOUNDS_CHECK",
        also_expected_pre: &[],
        pre: r#"
static int is_ip6(const char *s) {
    int i, j, brk = -1;
    for (i = 0; ; i++) {
        if (s[0] == ':' && brk < 0) {
            brk = i;
            if (!*++s) break;
            continue;
        }
        j = 1;
        if (i == 7) return 0;
        if (s[j] != ':') return 0;
        s += j + 1;
    }
    return 1;
}
"#,
        post: r#"
static int is_ip6(const char *s) {
    int i, j, brk = -1;
    for (i = 0; ; i++) {
        if (s[0] == ':' && brk < 0) {
            brk = i;
            if (!*++s) break;
            if (i == 7) return 0;
            continue;
        }
        j = 1;
        if (i == 7) return 0;
        if (s[j] != ':') return 0;
        s += j + 1;
    }
    return 1;
}
"#,
    },
    PatchCorpusCase {
        id: "zlib_gzseek64_max_minus_neg_pos",
        source: "patches/zlib.patch (gzlib.c:gzseek64)",
        expected_category: "CAT_A_SIGNED_OVERFLOW",
        also_expected_pre: &[],
        pre: r#"
typedef long z_off64_t;
z_off64_t gzseek64_core(z_off64_t pos, z_off64_t offset) {
    if (offset > GZ_OFF_MAX - pos)
        return -1;
    if (offset < -pos)
        return -1;
    pos += offset;
    return pos;
}
"#,
        post: r#"
typedef long z_off64_t;
z_off64_t gzseek64_core(z_off64_t pos, z_off64_t offset) {
    if (pos > 0 && offset > GZ_OFF_MAX - pos)
        return -1;
    if (offset < -pos)
        return -1;
    pos += offset;
    return pos;
}
"#,
    },
    PatchCorpusCase {
        id: "zlib_gzoffset64_lseek_eq_neg1",
        source: "patches/zlib.patch (gzlib.c:gzoffset64)",
        expected_category: "CAT_E_BOUNDS_CHECK",
        also_expected_pre: &[],
        pre: r#"
typedef long z_off64_t;
typedef struct { int fd; int mode; unsigned avail_in; } gz_state;
z_off64_t gzoffset64_core(gz_state *state) {
    z_off64_t offset;
    offset = LSEEK(state->fd, 0, 1);
    if (offset == -1)
        return -1;
    if (state->mode == 1)
        offset -= state->avail_in;
    return offset;
}
"#,
        post: r#"
typedef long z_off64_t;
typedef struct { int fd; int mode; unsigned avail_in; } gz_state;
z_off64_t gzoffset64_core(gz_state *state) {
    z_off64_t offset;
    offset = LSEEK(state->fd, 0, 1);
    if (offset < 0)
        return -1;
    if (state->mode == 1)
        offset -= state->avail_in;
    return offset;
}
"#,
    },
    PatchCorpusCase {
        id: "zlib_gzwrite_pos_overflow",
        source: "patches/zlib.patch (gzwrite.c:gzputc/gzvprintf)",
        expected_category: "CAT_A_SIGNED_OVERFLOW",
        also_expected_pre: &[],
        pre: r#"
typedef long z_off64_t;
typedef struct { z_off64_t pos; } gz_x;
typedef struct { gz_x x; } gz_state;
int gzvprintf_core(gz_state *state, int len) {
    state->x.pos += len;
    return len;
}
"#,
        post: r#"
typedef long z_off64_t;
typedef struct { z_off64_t pos; } gz_x;
typedef struct { gz_x x; } gz_state;
int gzvprintf_core(gz_state *state, int len) {
    if (state->x.pos >= 0 && GZ_OFF_MAX - state->x.pos < len)
        return -1;
    state->x.pos += len;
    return len;
}
"#,
    },
];

#[derive(Debug, Clone)]
pub struct CorpusCaseResult {
    pub id: String,
    pub source: String,
    pub expected_categories: Vec<String>,
    pub pre_categories: Vec<String>,
    pub post_categories: Vec<String>,
    pub recall_ok: bool,
    pub precision_ok: bool,
    pub ok: bool,
}

impl CorpusCaseResult {
    pub fn to_json(&self) -> JsonValue {
        JsonValue::obj([
            ("id", JsonValue::str(&self.id)),
            ("source", JsonValue::str(&self.source)),
            (
                "expected_categories",
                JsonValue::arr(self.expected_categories.iter().map(JsonValue::str)),
            ),
            (
                "pre_categories",
                JsonValue::arr(self.pre_categories.iter().map(JsonValue::str)),
            ),
            (
                "post_categories",
                JsonValue::arr(self.post_categories.iter().map(JsonValue::str)),
            ),
            ("recall_ok", JsonValue::Bool(self.recall_ok)),
            ("precision_ok", JsonValue::Bool(self.precision_ok)),
            ("ok", JsonValue::Bool(self.ok)),
        ])
    }
}

pub fn verify_patch_corpus(dialect: &str) -> (bool, Vec<CorpusCaseResult>) {
    let mut results = Vec::with_capacity(PATCH_CORPUS.len());
    let mut all_ok = true;

    for case in PATCH_CORPUS {
        let pre_findings =
            audit_source_snippet(case.pre, &format!("{}_pre.c", case.id), false, dialect);
        let post_findings =
            audit_source_snippet(case.post, &format!("{}_post.c", case.id), false, dialect);

        let pre_cats: BTreeSet<String> = pre_findings.into_iter().map(|f| f.category).collect();
        let post_cats: BTreeSet<String> = post_findings.into_iter().map(|f| f.category).collect();

        let mut expected_cats = BTreeSet::new();
        expected_cats.insert(case.expected_category.to_string());
        for &extra in case.also_expected_pre {
            expected_cats.insert(extra.to_string());
        }

        let recall_ok = expected_cats.is_subset(&pre_cats);
        let precision_ok = expected_cats.is_disjoint(&post_cats);
        let ok = recall_ok && precision_ok;
        if !ok {
            all_ok = false;
        }
        results.push(CorpusCaseResult {
            id: case.id.to_string(),
            source: case.source.to_string(),
            expected_categories: expected_cats.into_iter().collect(),
            pre_categories: pre_cats.into_iter().collect(),
            post_categories: post_cats.into_iter().collect(),
            recall_ok,
            precision_ok,
            ok,
        });
    }

    (all_ok, results)
}
