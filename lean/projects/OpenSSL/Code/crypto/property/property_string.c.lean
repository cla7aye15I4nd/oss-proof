import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoProperty.PropertyString

open C99

c_tu_begin sourceTU "crypto/property/property_string.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto void * OPENSSL_sk_pop(OPENSSL_STACK * st);

c_fwd struct stack_st_OPENSSL_CSTRING;

c_typedef void (*sk_OPENSSL_CSTRING_freefunc)(char *);

c_typedef char * (*sk_OPENSSL_CSTRING_copyfunc)(const char *);

c_fn static inline void sk_OPENSSL_CSTRING_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OPENSSL_CSTRING_freefunc freefunc = (sk_OPENSSL_CSTRING_freefunc)freefunc_arg;
  freefunc((char *)ptr);
}

c_fn static inline void * sk_OPENSSL_CSTRING_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OPENSSL_CSTRING_copyfunc copyfunc = (sk_OPENSSL_CSTRING_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const char *)ptr);
}

c_fn static inline int sk_OPENSSL_CSTRING_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const char *const *, const char *const *) = (int (*)(const char *const *, const char *const *))(cmp);
  const char *const * at = (const char *const *)a;
  const char *const * bt = (const char *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline const char * ossl_check_OPENSSL_CSTRING_type(const char * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_OPENSSL_CSTRING_sk_type(const struct stack_st_OPENSSL_CSTRING * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_OPENSSL_CSTRING_sk_type(struct stack_st_OPENSSL_CSTRING * sk) {
  return (OPENSSL_STACK *)sk;
}

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef void CRYPTO_RWLOCK;

c_proto CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void);

c_proto int CRYPTO_THREAD_read_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_proto void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef int (*OPENSSL_LH_COMPFUNC)(const void *, const void *);

c_typedef int (*OPENSSL_LH_COMPFUNCTHUNK)(const void *, const void *, OPENSSL_LH_COMPFUNC);

c_typedef unsigned long (*OPENSSL_LH_HASHFUNC)(const void *);

c_typedef unsigned long (*OPENSSL_LH_HASHFUNCTHUNK)(const void *, OPENSSL_LH_HASHFUNC);

c_typedef void (*OPENSSL_LH_DOALL_FUNC)(void *);

c_typedef void (*OPENSSL_LH_DOALL_FUNC_THUNK)(void *, OPENSSL_LH_DOALL_FUNC);

c_typedef void (*OPENSSL_LH_DOALL_FUNCARG)(void *, void *);

c_typedef void (*OPENSSL_LH_DOALL_FUNCARG_THUNK)(void *, void *, OPENSSL_LH_DOALL_FUNCARG);

c_fwd struct lhash_st;

c_typedef struct lhash_st OPENSSL_LHASH;

c_proto int OPENSSL_LH_error(OPENSSL_LHASH * lh);

c_proto OPENSSL_LHASH * OPENSSL_LH_new(OPENSSL_LH_HASHFUNC h, OPENSSL_LH_COMPFUNC c);

c_proto OPENSSL_LHASH * OPENSSL_LH_set_thunks(OPENSSL_LHASH * lh, OPENSSL_LH_HASHFUNCTHUNK hw, OPENSSL_LH_COMPFUNCTHUNK cw, OPENSSL_LH_DOALL_FUNC_THUNK daw, OPENSSL_LH_DOALL_FUNCARG_THUNK daaw);

c_proto void OPENSSL_LH_free(OPENSSL_LHASH * lh);

c_proto void OPENSSL_LH_flush(OPENSSL_LHASH * lh);

c_proto void * OPENSSL_LH_insert(OPENSSL_LHASH * lh, void * data);

c_proto void * OPENSSL_LH_delete(OPENSSL_LHASH * lh, const void * data);

c_proto void * OPENSSL_LH_retrieve(OPENSSL_LHASH * lh, const void * data);

c_proto void OPENSSL_LH_doall(OPENSSL_LHASH * lh, OPENSSL_LH_DOALL_FUNC func);

c_proto void OPENSSL_LH_doall_arg(OPENSSL_LHASH * lh, OPENSSL_LH_DOALL_FUNCARG func, void * arg);

c_proto unsigned long OPENSSL_LH_strhash(const char * c);

c_proto unsigned long OPENSSL_LH_num_items(const OPENSSL_LHASH * lh);

c_proto unsigned long OPENSSL_LH_get_down_load(const OPENSSL_LHASH * lh);

c_proto void OPENSSL_LH_set_down_load(OPENSSL_LHASH * lh, unsigned long down_load);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void * ossl_lib_ctx_get_data(OSSL_LIB_CTX * arg0, int arg1);

c_typedef int OSSL_PROPERTY_IDX;

c_proto void ossl_property_string_data_free(void * arg0);

c_typedef struct {
  const char * s;
  OSSL_PROPERTY_IDX idx;
  char body[1];
} PROPERTY_STRING;

c_fwd union lh_PROPERTY_STRING_dummy;

c_union lh_PROPERTY_STRING_dummy {
  void * d1;
  unsigned long d2;
  int d3;
};

c_struct lhash_st_PROPERTY_STRING {
  union lh_PROPERTY_STRING_dummy dummy;
};

c_fn static unsigned long lh_PROPERTY_STRING_hfn_thunk(const void * data, OPENSSL_LH_HASHFUNC hfn) {
  unsigned long (*hfn_conv)(const PROPERTY_STRING *) = (unsigned long (*)(const PROPERTY_STRING *))hfn;
  return hfn_conv((const PROPERTY_STRING *)data);
}

c_fn static int lh_PROPERTY_STRING_cfn_thunk(const void * da, const void * db, OPENSSL_LH_COMPFUNC cfn) {
  int (*cfn_conv)(const PROPERTY_STRING *, const PROPERTY_STRING *) = (int (*)(const PROPERTY_STRING *, const PROPERTY_STRING *))cfn;
  return cfn_conv((const PROPERTY_STRING *)da, (const PROPERTY_STRING *)db);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_PROPERTY_STRING_free(struct lhash_st_PROPERTY_STRING * lh) {
  OPENSSL_LH_free((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_PROPERTY_STRING_flush(struct lhash_st_PROPERTY_STRING * lh) {
  OPENSSL_LH_flush((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline PROPERTY_STRING * lh_PROPERTY_STRING_insert(struct lhash_st_PROPERTY_STRING * lh, PROPERTY_STRING * d) {
  return (PROPERTY_STRING *)OPENSSL_LH_insert((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline PROPERTY_STRING * lh_PROPERTY_STRING_delete(struct lhash_st_PROPERTY_STRING * lh, const PROPERTY_STRING * d) {
  return (PROPERTY_STRING *)OPENSSL_LH_delete((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline PROPERTY_STRING * lh_PROPERTY_STRING_retrieve(struct lhash_st_PROPERTY_STRING * lh, const PROPERTY_STRING * d) {
  return (PROPERTY_STRING *)OPENSSL_LH_retrieve((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline int lh_PROPERTY_STRING_error(struct lhash_st_PROPERTY_STRING * lh) {
  return OPENSSL_LH_error((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned long lh_PROPERTY_STRING_num_items(struct lhash_st_PROPERTY_STRING * lh) {
  return OPENSSL_LH_num_items((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned long lh_PROPERTY_STRING_get_down_load(struct lhash_st_PROPERTY_STRING * lh) {
  return OPENSSL_LH_get_down_load((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_PROPERTY_STRING_set_down_load(struct lhash_st_PROPERTY_STRING * lh, unsigned long dl) {
  OPENSSL_LH_set_down_load((OPENSSL_LHASH *)lh, dl);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_PROPERTY_STRING_doall_thunk(void * node, OPENSSL_LH_DOALL_FUNC doall) {
  void (*doall_conv)(PROPERTY_STRING *) = (void (*)(PROPERTY_STRING *))doall;
  doall_conv((PROPERTY_STRING *)node);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_PROPERTY_STRING_doall_arg_thunk(void * node, void * arg, OPENSSL_LH_DOALL_FUNCARG doall) {
  void (*doall_conv)(PROPERTY_STRING *, void *) = (void (*)(PROPERTY_STRING *, void *))doall;
  doall_conv((PROPERTY_STRING *)node, arg);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_PROPERTY_STRING_doall(struct lhash_st_PROPERTY_STRING * lh, void (*doall)(PROPERTY_STRING *)) {
  OPENSSL_LH_doall((OPENSSL_LHASH *)lh, (OPENSSL_LH_DOALL_FUNC)doall);
}

c_pp "__attribute__((unused))"
c_fn static inline struct lhash_st_PROPERTY_STRING * lh_PROPERTY_STRING_new(unsigned long (*hfn)(const PROPERTY_STRING *), int (*cfn)(const PROPERTY_STRING *, const PROPERTY_STRING *)) {
  return (struct lhash_st_PROPERTY_STRING *)OPENSSL_LH_set_thunks(OPENSSL_LH_new((OPENSSL_LH_HASHFUNC)hfn, (OPENSSL_LH_COMPFUNC)cfn), lh_PROPERTY_STRING_hfn_thunk, lh_PROPERTY_STRING_cfn_thunk, lh_PROPERTY_STRING_doall_thunk, lh_PROPERTY_STRING_doall_arg_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_PROPERTY_STRING_doall_arg(struct lhash_st_PROPERTY_STRING * lh, void (*doallarg)(PROPERTY_STRING *, void *), void * arg) {
  OPENSSL_LH_doall_arg((OPENSSL_LHASH *)lh, (OPENSSL_LH_DOALL_FUNCARG)doallarg, arg);
}

c_fwd struct lhash_st_PROPERTY_STRING;

c_typedef struct lhash_st_PROPERTY_STRING PROP_TABLE;

c_typedef struct {
  CRYPTO_RWLOCK * lock;
  PROP_TABLE * prop_names;
  PROP_TABLE * prop_values;
  OSSL_PROPERTY_IDX prop_name_idx;
  OSSL_PROPERTY_IDX prop_value_idx;
  struct stack_st_OPENSSL_CSTRING * prop_namelist;
  struct stack_st_OPENSSL_CSTRING * prop_valuelist;
} PROPERTY_STRING_DATA;

c_fn static unsigned long property_hash(const PROPERTY_STRING * a) {
  return OPENSSL_LH_strhash(a->s);
}

c_fn static int property_cmp(const PROPERTY_STRING * a, const PROPERTY_STRING * b) {
  return strcmp(a->s, b->s);
}

c_fn static void property_free(PROPERTY_STRING * ps) {
  CRYPTO_free(ps, "crypto/property/property_string.c", 62);
}

c_fn static void property_table_free(PROP_TABLE * * pt) {
  PROP_TABLE * t = *pt;
  if (t != ((void *)0)) {
    lh_PROPERTY_STRING_doall(t, &property_free);
    lh_PROPERTY_STRING_free(t);
    *pt = ((void *)0);
  }
}

c_fn void ossl_property_string_data_free(void * vpropdata) {
  PROPERTY_STRING_DATA * propdata = vpropdata;
  if (propdata == ((void *)0))
    return;
  CRYPTO_THREAD_lock_free(propdata->lock);
  property_table_free(&propdata->prop_names);
  property_table_free(&propdata->prop_values);
  OPENSSL_sk_free(ossl_check_OPENSSL_CSTRING_sk_type(propdata->prop_namelist));
  OPENSSL_sk_free(ossl_check_OPENSSL_CSTRING_sk_type(propdata->prop_valuelist));
  propdata->prop_namelist = propdata->prop_valuelist = ((void *)0);
  propdata->prop_name_idx = propdata->prop_value_idx = 0;
  CRYPTO_free(propdata, "crypto/property/property_string.c", 93);
}

c_fn void * ossl_property_string_data_new(OSSL_LIB_CTX * ctx) {
  PROPERTY_STRING_DATA * propdata = CRYPTO_zalloc((sizeof((*propdata))), "crypto/property/property_string.c", 98);
  if (propdata == ((void *)0))
    return ((void *)0);
  propdata->lock = CRYPTO_THREAD_lock_new();
  propdata->prop_names = lh_PROPERTY_STRING_new(&property_hash, &property_cmp);
  propdata->prop_values = lh_PROPERTY_STRING_new(&property_hash, &property_cmp);
  propdata->prop_namelist = ((struct stack_st_OPENSSL_CSTRING *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_OPENSSL_CSTRING_cmpfunc_thunk), sk_OPENSSL_CSTRING_copyfunc_thunk), sk_OPENSSL_CSTRING_freefunc_thunk));
  propdata->prop_valuelist = ((struct stack_st_OPENSSL_CSTRING *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_OPENSSL_CSTRING_cmpfunc_thunk), sk_OPENSSL_CSTRING_copyfunc_thunk), sk_OPENSSL_CSTRING_freefunc_thunk));
  if (propdata->lock == ((void *)0) || propdata->prop_namelist == ((void *)0) || propdata->prop_valuelist == ((void *)0) || propdata->prop_names == ((void *)0) || propdata->prop_values == ((void *)0)) {
    ossl_property_string_data_free(propdata);
    return ((void *)0);
  }
  return propdata;
}

c_fn static PROPERTY_STRING * new_property_string(const char * s, OSSL_PROPERTY_IDX * pidx) {
  const size_t l = strlen(s);
  PROPERTY_STRING * ps = CRYPTO_malloc((sizeof((*ps))) + l, "crypto/property/property_string.c", 129);
  if (ps != ((void *)0)) {
    memcpy(ps->body, s, l + 1);
    ps->s = ps->body;
    ps->idx = ++*pidx;
    if (ps->idx == 0) {
      CRYPTO_free(ps, "crypto/property/property_string.c", 136);
      return ((void *)0);
    }
  }
  return ps;
}

c_fn static OSSL_PROPERTY_IDX ossl_property_string(OSSL_LIB_CTX * ctx, int name, int create, const char * s) {
  PROPERTY_STRING p;
  PROPERTY_STRING * ps;
  PROPERTY_STRING * ps_new;
  PROP_TABLE * t;
  OSSL_PROPERTY_IDX * pidx;
  PROPERTY_STRING_DATA * propdata = ossl_lib_ctx_get_data(ctx, 3);
  if (propdata == ((void *)0))
    return 0;
  t = name ? propdata->prop_names : propdata->prop_values;
  p.s = s;
  if (!CRYPTO_THREAD_read_lock(propdata->lock)) {
    (ERR_new(), ERR_set_debug("crypto/property/property_string.c", 158, __func__), ERR_set_error)((15), ((271 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  ps = lh_PROPERTY_STRING_retrieve(t, &p);
  if (ps == ((void *)0) && create) {
    CRYPTO_THREAD_unlock(propdata->lock);
    if (!CRYPTO_THREAD_write_lock(propdata->lock)) {
      (ERR_new(), ERR_set_debug("crypto/property/property_string.c", 165, __func__), ERR_set_error)((15), ((272 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    pidx = name ? &propdata->prop_name_idx : &propdata->prop_value_idx;
    ps = lh_PROPERTY_STRING_retrieve(t, &p);
    if (ps == ((void *)0) && (ps_new = new_property_string(s, pidx)) != ((void *)0)) {
      struct stack_st_OPENSSL_CSTRING * slist;
      slist = name ? propdata->prop_namelist : propdata->prop_valuelist;
      if (OPENSSL_sk_push(ossl_check_OPENSSL_CSTRING_sk_type(slist), ossl_check_OPENSSL_CSTRING_type(ps_new->s)) <= 0) {
        property_free(ps_new);
        CRYPTO_THREAD_unlock(propdata->lock);
        return 0;
      }
      lh_PROPERTY_STRING_insert(t, ps_new);
      if (lh_PROPERTY_STRING_error(t)) {
        ((const char *)OPENSSL_sk_pop(ossl_check_OPENSSL_CSTRING_sk_type(slist)));
        property_free(ps_new);
        .-*pidx;
        CRYPTO_THREAD_unlock(propdata->lock);
        return 0;
      }
      ps = ps_new;
    }
  }
  CRYPTO_THREAD_unlock(propdata->lock);
  return ps != ((void *)0) ? ps->idx : 0;
}

c_fn static const char * ossl_property_str(int name, OSSL_LIB_CTX * ctx, OSSL_PROPERTY_IDX idx) {
  const char * r;
  PROPERTY_STRING_DATA * propdata = ossl_lib_ctx_get_data(ctx, 3);
  if (propdata == ((void *)0))
    return ((void *)0);
  if (!CRYPTO_THREAD_read_lock(propdata->lock)) {
    (ERR_new(), ERR_set_debug("crypto/property/property_string.c", 228, __func__), ERR_set_error)((15), ((271 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  r = ((const char *)OPENSSL_sk_value(ossl_check_const_OPENSSL_CSTRING_sk_type(name ? propdata->prop_namelist : propdata->prop_valuelist), (idx - 1)));
  CRYPTO_THREAD_unlock(propdata->lock);
  return r;
}

c_fn OSSL_PROPERTY_IDX ossl_property_name(OSSL_LIB_CTX * ctx, const char * s, int create) {
  return ossl_property_string(ctx, 1, create, s);
}

c_fn const char * ossl_property_name_str(OSSL_LIB_CTX * ctx, OSSL_PROPERTY_IDX idx) {
  return ossl_property_str(1, ctx, idx);
}

c_fn OSSL_PROPERTY_IDX ossl_property_value(OSSL_LIB_CTX * ctx, const char * s, int create) {
  return ossl_property_string(ctx, 0, create, s);
}

c_fn const char * ossl_property_value_str(OSSL_LIB_CTX * ctx, OSSL_PROPERTY_IDX idx) {
  return ossl_property_str(0, ctx, idx);
}

c_tu_end sourceTU

end OpenSSL.CryptoProperty.PropertyString
