import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.AStrnid

open C99

c_tu_begin sourceTU "crypto/asn1/a_strnid.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_pp "extern unsigned long strtoul(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern unsigned long strtoul(const char * __nptr, char * * __endptr, int __base);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_typedef __uint64_t uint64_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef int (*OPENSSL_sk_compfunc)(const void *, const void *);

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_new(OPENSSL_sk_compfunc cmp);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto int OPENSSL_sk_find(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto void OPENSSL_sk_sort(OPENSSL_STACK * st);

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_STRING;

c_fwd struct asn1_string_table_st;

c_typedef struct asn1_string_table_st ASN1_STRING_TABLE;

c_fwd struct ossl_init_settings_st;

c_typedef struct ossl_init_settings_st OPENSSL_INIT_SETTINGS;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int OPENSSL_init_crypto(uint64_t opts, const OPENSSL_INIT_SETTINGS * settings);

c_struct asn1_string_table_st {
  int nid;
  long minsize;
  long maxsize;
  unsigned long mask;
  unsigned long flags;
};

c_fwd struct stack_st_ASN1_STRING_TABLE;

c_typedef int (*sk_ASN1_STRING_TABLE_compfunc)(const ASN1_STRING_TABLE *const *, const ASN1_STRING_TABLE *const *);

c_typedef void (*sk_ASN1_STRING_TABLE_freefunc)(ASN1_STRING_TABLE *);

c_typedef ASN1_STRING_TABLE * (*sk_ASN1_STRING_TABLE_copyfunc)(const ASN1_STRING_TABLE *);

c_fn static inline void sk_ASN1_STRING_TABLE_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_ASN1_STRING_TABLE_freefunc freefunc = (sk_ASN1_STRING_TABLE_freefunc)freefunc_arg;
  freefunc((ASN1_STRING_TABLE *)ptr);
}

c_fn static inline void * sk_ASN1_STRING_TABLE_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_ASN1_STRING_TABLE_copyfunc copyfunc = (sk_ASN1_STRING_TABLE_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const ASN1_STRING_TABLE *)ptr);
}

c_fn static inline int sk_ASN1_STRING_TABLE_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const ASN1_STRING_TABLE *const *, const ASN1_STRING_TABLE *const *) = (int (*)(const ASN1_STRING_TABLE *const *, const ASN1_STRING_TABLE *const *))(cmp);
  const ASN1_STRING_TABLE *const * at = (const ASN1_STRING_TABLE *const *)a;
  const ASN1_STRING_TABLE *const * bt = (const ASN1_STRING_TABLE *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline ASN1_STRING_TABLE * ossl_check_ASN1_STRING_TABLE_type(ASN1_STRING_TABLE * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_ASN1_STRING_TABLE_sk_type(const struct stack_st_ASN1_STRING_TABLE * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_ASN1_STRING_TABLE_sk_type(struct stack_st_ASN1_STRING_TABLE * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_compfunc ossl_check_ASN1_STRING_TABLE_compfunc_type(sk_ASN1_STRING_TABLE_compfunc cmp) {
  return (OPENSSL_sk_compfunc)cmp;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_ASN1_STRING_TABLE_freefunc_type(sk_ASN1_STRING_TABLE_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto void ASN1_STRING_set_default_mask(unsigned long mask);

c_proto int ASN1_mbstring_copy(ASN1_STRING * * out, const unsigned char * in, int len, int inform, unsigned long mask);

c_proto int ASN1_mbstring_ncopy(ASN1_STRING * * out, const unsigned char * in, int len, int inform, unsigned long mask, long minsize, long maxsize);

c_proto ASN1_STRING_TABLE * ASN1_STRING_TABLE_get(int nid);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto const void * OBJ_bsearch_(const void * key, const void * base, int num, int size, int (*cmp)(const void *, const void *));

c_global static const ASN1_STRING_TABLE tbl_standard[28] = {
  { 13, 1, 64, (2 | 4 | 2048 | 8192), 0 }, { 14, 2, 2, 2, 2 }, { 15, 1, 128, (2 | 4 | 2048 | 8192), 0 }, { 16, 1, 128, (2 | 4 | 2048 | 8192), 0 }, { 17, 1, 64, (2 | 4 | 2048 | 8192), 0 }, { 18, 1, 64, (2 | 4 | 2048 | 8192), 0 }, { 48, 1, 128, 16, 2 }, { 49, 1, -1, ((2 | 4 | 2048 | 8192) | 16), 0 },
  { 54, 1, -1, ((2 | 4 | 2048 | 8192) | 16), 0 }, { 55, 1, -1, (2 | 4 | 2048 | 8192), 0 }, { 99, 1, 32768, (2 | 4 | 2048 | 8192), 0 }, { 100, 1, 32768, (2 | 4 | 2048 | 8192), 0 }, { 101, 1, 32768, (2 | 4 | 2048 | 8192), 0 }, { 105, 1, 64, 2, 2 }, { 156, -1, -1, 2048, 2 }, { 173, 1, 32768, (2 | 4 | 2048 | 8192), 0 },
  { 174, -1, -1, 2, 2 }, { 391, 1, -1, 16, 2 }, { 417, -1, -1, 2048, 2 }, { 460, 1, 256, 16, 2 }, { 957, 2, 2, 2, 2 }, { 1004, 1, 12, 1, 2 }, { 1005, 1, 13, 1, 2 }, { 1006, 1, 11, 1, 2 },
  { 1090, 3, 3, 2, 2 }, { 1091, 3, 3, 1, 2 }, { 1092, 0, -1, 8192, 2 }, { 1208, 1, 128, 8192, 2 }
};

c_global static struct stack_st_ASN1_STRING_TABLE * stable = ((void *)0);

c_proto static void st_free(ASN1_STRING_TABLE * tbl);

c_proto static int sk_table_cmp(const ASN1_STRING_TABLE *const * a, const ASN1_STRING_TABLE *const * b);

c_global static unsigned long global_mask = 8192;

c_fn void ASN1_STRING_set_default_mask(unsigned long mask) {
  global_mask = mask;
}

c_fn unsigned long ASN1_STRING_get_default_mask(void) {
  return global_mask;
}

c_fn int ASN1_STRING_set_default_mask_asc(const char * p) {
  unsigned long mask;
  char * end;
  if (((strncmp(p, "MASK:", (sizeof(("MASK:"))) - 1) == 0) ? ((p) += (sizeof(("MASK:"))) - 1, 1) : 0)) {
    if (*p == '\x00')
      return 0;
    mask = strtoul(p, &end, 0);
    if (*end)
      return 0;
  } else
    if (strcmp(p, "nombstr") == 0)
      mask = ~((unsigned long)(2048 | 8192));
    else
      if (strcmp(p, "pkix") == 0)
        mask = ~((unsigned long)4);
      else
        if (strcmp(p, "utf8only") == 0)
          mask = 8192;
        else
          if (strcmp(p, "default") == 0)
            mask = 4294967295L;
          else
            return 0;
  ASN1_STRING_set_default_mask(mask);
  return 1;
}

c_fn ASN1_STRING * ASN1_STRING_set_by_NID(ASN1_STRING * * out, const unsigned char * in, int inlen, int inform, int nid) {
  ASN1_STRING_TABLE * tbl;
  ASN1_STRING * str = ((void *)0);
  unsigned long mask;
  int ret;
  if (out == ((void *)0))
    out = &str;
  tbl = ASN1_STRING_TABLE_get(nid);
  if (tbl != ((void *)0)) {
    mask = tbl->mask;
    if (!(tbl->flags & 2))
      mask &= global_mask;
    ret = ASN1_mbstring_ncopy(out, in, inlen, inform, mask, tbl->minsize, tbl->maxsize);
  } else {
    ret = ASN1_mbstring_copy(out, in, inlen, inform, (2 | 4 | 2048 | 8192) & global_mask);
  }
  if (ret <= 0)
    return ((void *)0);
  return *out;
}

c_fn static int sk_table_cmp(const ASN1_STRING_TABLE *const * a, const ASN1_STRING_TABLE *const * b) {
  return (*a)->nid - (*b)->nid;
}

c_proto static int table_cmp_BSEARCH_CMP_FN(const void * arg0, const void * arg1);

c_proto static int table_cmp(const ASN1_STRING_TABLE * arg0, const ASN1_STRING_TABLE * arg1);

c_proto static ASN1_STRING_TABLE * OBJ_bsearch_table(ASN1_STRING_TABLE * key, const ASN1_STRING_TABLE * base, int num);

c_fn static int table_cmp(const ASN1_STRING_TABLE * a, const ASN1_STRING_TABLE * b) {
  return a->nid - b->nid;
}

c_fn static int table_cmp_BSEARCH_CMP_FN(const void * a_, const void * b_) {
  const ASN1_STRING_TABLE * a = a_;
  const ASN1_STRING_TABLE * b = b_;
  return table_cmp(a, b);
}

c_fn static ASN1_STRING_TABLE * OBJ_bsearch_table(ASN1_STRING_TABLE * key, const ASN1_STRING_TABLE * base, int num) {
  return (ASN1_STRING_TABLE *)OBJ_bsearch_(key, base, num, (sizeof(ASN1_STRING_TABLE)), table_cmp_BSEARCH_CMP_FN);
}

c_proto extern void dummy_prototype(void);

c_fn ASN1_STRING_TABLE * ASN1_STRING_TABLE_get(int nid) {
  int idx;
  ASN1_STRING_TABLE fnd;
  if (nid <= 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_strnid.c", 132, __func__), ERR_set_error)((13), ((262 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  OPENSSL_init_crypto(64L, ((void *)0));
  fnd.nid = nid;
  if (stable != ((void *)0)) {
    OPENSSL_sk_sort(ossl_check_ASN1_STRING_TABLE_sk_type(stable));
    idx = OPENSSL_sk_find(ossl_check_ASN1_STRING_TABLE_sk_type(stable), ossl_check_ASN1_STRING_TABLE_type(&fnd));
    if (idx >= 0)
      return ((ASN1_STRING_TABLE *)OPENSSL_sk_value(ossl_check_const_ASN1_STRING_TABLE_sk_type(stable), (idx)));
  }
  return OBJ_bsearch_table(&fnd, tbl_standard, ((sizeof((tbl_standard))) / (sizeof(((tbl_standard)[0])))));
}

c_fn static ASN1_STRING_TABLE * stable_get(int nid) {
  ASN1_STRING_TABLE * tmp;
  ASN1_STRING_TABLE * rv;
  if (stable == ((void *)0)) {
    stable = ((struct stack_st_ASN1_STRING_TABLE *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new(ossl_check_ASN1_STRING_TABLE_compfunc_type(sk_table_cmp)), sk_ASN1_STRING_TABLE_cmpfunc_thunk), sk_ASN1_STRING_TABLE_copyfunc_thunk), sk_ASN1_STRING_TABLE_freefunc_thunk));
    if (stable == ((void *)0))
      return ((void *)0);
  }
  tmp = ASN1_STRING_TABLE_get(nid);
  if (tmp != ((void *)0) && tmp->flags & 1)
    return tmp;
  if ((rv = CRYPTO_zalloc((sizeof((*rv))), "crypto/asn1/a_strnid.c", 170)) == ((void *)0))
    return ((void *)0);
  if (!OPENSSL_sk_push(ossl_check_ASN1_STRING_TABLE_sk_type(stable), ossl_check_ASN1_STRING_TABLE_type(rv))) {
    CRYPTO_free(rv, "crypto/asn1/a_strnid.c", 173);
    return ((void *)0);
  }
  if (tmp != ((void *)0)) {
    rv->nid = tmp->nid;
    rv->minsize = tmp->minsize;
    rv->maxsize = tmp->maxsize;
    rv->mask = tmp->mask;
    rv->flags = tmp->flags | 1;
  } else {
    rv->nid = nid;
    rv->minsize = -1;
    rv->maxsize = -1;
    rv->flags = 1;
  }
  return rv;
}

c_fn int ASN1_STRING_TABLE_add(int nid, long minsize, long maxsize, unsigned long mask, unsigned long flags) {
  ASN1_STRING_TABLE * tmp;
  if (nid <= 0 || (minsize >= 0 && maxsize >= 0 && minsize > maxsize)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_strnid.c", 198, __func__), ERR_set_error)((13), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  tmp = stable_get(nid);
  if (tmp == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_strnid.c", 204, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (minsize >= 0)
    tmp->minsize = minsize;
  if (maxsize >= 0)
    tmp->maxsize = maxsize;
  if (mask)
    tmp->mask = mask;
  if (flags)
    tmp->flags = 1 | flags;
  return 1;
}

c_fn void ASN1_STRING_TABLE_cleanup(void) {
  struct stack_st_ASN1_STRING_TABLE * tmp;
  tmp = stable;
  if (tmp == ((void *)0))
    return;
  stable = ((void *)0);
  OPENSSL_sk_pop_free(ossl_check_ASN1_STRING_TABLE_sk_type(tmp), ossl_check_ASN1_STRING_TABLE_freefunc_type(st_free));
}

c_fn static void st_free(ASN1_STRING_TABLE * tbl) {
  if (tbl->flags & 1)
    CRYPTO_free(tbl, "crypto/asn1/a_strnid.c", 232);
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.AStrnid
