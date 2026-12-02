import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoProperty.DefnCache

open C99

c_tu_begin sourceTU "crypto/property/defn_cache.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef long __int64_t;

c_typedef __int64_t int64_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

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

c_proto void * ossl_lib_ctx_get_data(OSSL_LIB_CTX * arg0, int arg1);

c_fwd struct ossl_property_list_st;

c_typedef struct ossl_property_list_st OSSL_PROPERTY_LIST;

c_typedef enum { OSSL_PROPERTY_TYPE_STRING, OSSL_PROPERTY_TYPE_NUMBER, OSSL_PROPERTY_TYPE_VALUE_UNDEFINED } OSSL_PROPERTY_TYPE;

c_fwd struct ossl_property_definition_st;

c_typedef struct ossl_property_definition_st OSSL_PROPERTY_DEFINITION;

c_proto void ossl_property_free(OSSL_PROPERTY_LIST * p);

c_proto int ossl_lib_ctx_write_lock(OSSL_LIB_CTX * ctx);

c_proto int ossl_lib_ctx_read_lock(OSSL_LIB_CTX * ctx);

c_proto int ossl_lib_ctx_unlock(OSSL_LIB_CTX * ctx);

c_typedef int OSSL_PROPERTY_IDX;

c_typedef enum { OSSL_PROPERTY_OPER_EQ, OSSL_PROPERTY_OPER_NE, OSSL_PROPERTY_OVERRIDE } OSSL_PROPERTY_OPER;

c_struct ossl_property_definition_st {
  OSSL_PROPERTY_IDX name_idx;
  OSSL_PROPERTY_TYPE type;
  OSSL_PROPERTY_OPER oper;
  unsigned int optional : 1;
  union {
    int64_t int_val;
    OSSL_PROPERTY_IDX str_val;
  } v;
};

c_struct ossl_property_list_st {
  int num_properties;
  unsigned int has_optional : 1;
  OSSL_PROPERTY_DEFINITION properties[1];
};

c_typedef struct {
  const char * prop;
  OSSL_PROPERTY_LIST * defn;
  char body[1];
} PROPERTY_DEFN_ELEM;

c_fwd union lh_PROPERTY_DEFN_ELEM_dummy;

c_union lh_PROPERTY_DEFN_ELEM_dummy {
  void * d1;
  unsigned long d2;
  int d3;
};

c_struct lhash_st_PROPERTY_DEFN_ELEM {
  union lh_PROPERTY_DEFN_ELEM_dummy dummy;
};

c_fn static unsigned long lh_PROPERTY_DEFN_ELEM_hfn_thunk(const void * data, OPENSSL_LH_HASHFUNC hfn) {
  unsigned long (*hfn_conv)(const PROPERTY_DEFN_ELEM *) = (unsigned long (*)(const PROPERTY_DEFN_ELEM *))hfn;
  return hfn_conv((const PROPERTY_DEFN_ELEM *)data);
}

c_fn static int lh_PROPERTY_DEFN_ELEM_cfn_thunk(const void * da, const void * db, OPENSSL_LH_COMPFUNC cfn) {
  int (*cfn_conv)(const PROPERTY_DEFN_ELEM *, const PROPERTY_DEFN_ELEM *) = (int (*)(const PROPERTY_DEFN_ELEM *, const PROPERTY_DEFN_ELEM *))cfn;
  return cfn_conv((const PROPERTY_DEFN_ELEM *)da, (const PROPERTY_DEFN_ELEM *)db);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_PROPERTY_DEFN_ELEM_free(struct lhash_st_PROPERTY_DEFN_ELEM * lh) {
  OPENSSL_LH_free((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_PROPERTY_DEFN_ELEM_flush(struct lhash_st_PROPERTY_DEFN_ELEM * lh) {
  OPENSSL_LH_flush((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline PROPERTY_DEFN_ELEM * lh_PROPERTY_DEFN_ELEM_insert(struct lhash_st_PROPERTY_DEFN_ELEM * lh, PROPERTY_DEFN_ELEM * d) {
  return (PROPERTY_DEFN_ELEM *)OPENSSL_LH_insert((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline PROPERTY_DEFN_ELEM * lh_PROPERTY_DEFN_ELEM_delete(struct lhash_st_PROPERTY_DEFN_ELEM * lh, const PROPERTY_DEFN_ELEM * d) {
  return (PROPERTY_DEFN_ELEM *)OPENSSL_LH_delete((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline PROPERTY_DEFN_ELEM * lh_PROPERTY_DEFN_ELEM_retrieve(struct lhash_st_PROPERTY_DEFN_ELEM * lh, const PROPERTY_DEFN_ELEM * d) {
  return (PROPERTY_DEFN_ELEM *)OPENSSL_LH_retrieve((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline int lh_PROPERTY_DEFN_ELEM_error(struct lhash_st_PROPERTY_DEFN_ELEM * lh) {
  return OPENSSL_LH_error((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned long lh_PROPERTY_DEFN_ELEM_num_items(struct lhash_st_PROPERTY_DEFN_ELEM * lh) {
  return OPENSSL_LH_num_items((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned long lh_PROPERTY_DEFN_ELEM_get_down_load(struct lhash_st_PROPERTY_DEFN_ELEM * lh) {
  return OPENSSL_LH_get_down_load((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_PROPERTY_DEFN_ELEM_set_down_load(struct lhash_st_PROPERTY_DEFN_ELEM * lh, unsigned long dl) {
  OPENSSL_LH_set_down_load((OPENSSL_LHASH *)lh, dl);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_PROPERTY_DEFN_ELEM_doall_thunk(void * node, OPENSSL_LH_DOALL_FUNC doall) {
  void (*doall_conv)(PROPERTY_DEFN_ELEM *) = (void (*)(PROPERTY_DEFN_ELEM *))doall;
  doall_conv((PROPERTY_DEFN_ELEM *)node);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_PROPERTY_DEFN_ELEM_doall_arg_thunk(void * node, void * arg, OPENSSL_LH_DOALL_FUNCARG doall) {
  void (*doall_conv)(PROPERTY_DEFN_ELEM *, void *) = (void (*)(PROPERTY_DEFN_ELEM *, void *))doall;
  doall_conv((PROPERTY_DEFN_ELEM *)node, arg);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_PROPERTY_DEFN_ELEM_doall(struct lhash_st_PROPERTY_DEFN_ELEM * lh, void (*doall)(PROPERTY_DEFN_ELEM *)) {
  OPENSSL_LH_doall((OPENSSL_LHASH *)lh, (OPENSSL_LH_DOALL_FUNC)doall);
}

c_pp "__attribute__((unused))"
c_fn static inline struct lhash_st_PROPERTY_DEFN_ELEM * lh_PROPERTY_DEFN_ELEM_new(unsigned long (*hfn)(const PROPERTY_DEFN_ELEM *), int (*cfn)(const PROPERTY_DEFN_ELEM *, const PROPERTY_DEFN_ELEM *)) {
  return (struct lhash_st_PROPERTY_DEFN_ELEM *)OPENSSL_LH_set_thunks(OPENSSL_LH_new((OPENSSL_LH_HASHFUNC)hfn, (OPENSSL_LH_COMPFUNC)cfn), lh_PROPERTY_DEFN_ELEM_hfn_thunk, lh_PROPERTY_DEFN_ELEM_cfn_thunk, lh_PROPERTY_DEFN_ELEM_doall_thunk, lh_PROPERTY_DEFN_ELEM_doall_arg_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_PROPERTY_DEFN_ELEM_doall_arg(struct lhash_st_PROPERTY_DEFN_ELEM * lh, void (*doallarg)(PROPERTY_DEFN_ELEM *, void *), void * arg) {
  OPENSSL_LH_doall_arg((OPENSSL_LHASH *)lh, (OPENSSL_LH_DOALL_FUNCARG)doallarg, arg);
}

c_fwd struct lhash_st_PROPERTY_DEFN_ELEM;

c_fn static unsigned long property_defn_hash(const PROPERTY_DEFN_ELEM * a) {
  return OPENSSL_LH_strhash(a->prop);
}

c_fn static int property_defn_cmp(const PROPERTY_DEFN_ELEM * a, const PROPERTY_DEFN_ELEM * b) {
  return strcmp(a->prop, b->prop);
}

c_fn static void property_defn_free(PROPERTY_DEFN_ELEM * elem) {
  ossl_property_free(elem->defn);
  CRYPTO_free(elem, "crypto/property/defn_cache.c", 48);
}

c_fn void ossl_property_defns_free(void * vproperty_defns) {
  struct lhash_st_PROPERTY_DEFN_ELEM * property_defns = vproperty_defns;
  if (property_defns != ((void *)0)) {
    lh_PROPERTY_DEFN_ELEM_doall(property_defns, &property_defn_free);
    lh_PROPERTY_DEFN_ELEM_free(property_defns);
  }
}

c_fn void * ossl_property_defns_new(OSSL_LIB_CTX * ctx) {
  return lh_PROPERTY_DEFN_ELEM_new(&property_defn_hash, &property_defn_cmp);
}

c_fn OSSL_PROPERTY_LIST * ossl_prop_defn_get(OSSL_LIB_CTX * ctx, const char * prop) {
  PROPERTY_DEFN_ELEM elem;
  PROPERTY_DEFN_ELEM * r;
  struct lhash_st_PROPERTY_DEFN_ELEM * property_defns;
  property_defns = ossl_lib_ctx_get_data(ctx, 2);
  if (!__builtin_expect(!!((property_defns != ((void *)0)) != 0), 1) || !ossl_lib_ctx_read_lock(ctx))
    return ((void *)0);
  elem.prop = prop;
  r = lh_PROPERTY_DEFN_ELEM_retrieve(property_defns, &elem);
  ossl_lib_ctx_unlock(ctx);
  if (r == ((void *)0) || !__builtin_expect(!!((r->defn != ((void *)0)) != 0), 1))
    return ((void *)0);
  return r->defn;
}

c_fn int ossl_prop_defn_set(OSSL_LIB_CTX * ctx, const char * prop, OSSL_PROPERTY_LIST * * pl) {
  PROPERTY_DEFN_ELEM elem;
  PROPERTY_DEFN_ELEM * old;
  PROPERTY_DEFN_ELEM * p = ((void *)0);
  size_t len;
  struct lhash_st_PROPERTY_DEFN_ELEM * property_defns;
  int res = 1;
  property_defns = ossl_lib_ctx_get_data(ctx, 2);
  if (property_defns == ((void *)0))
    return 0;
  if (prop == ((void *)0))
    return 1;
  if (!ossl_lib_ctx_write_lock(ctx))
    return 0;
  elem.prop = prop;
  if (pl == ((void *)0)) {
    lh_PROPERTY_DEFN_ELEM_delete(property_defns, &elem);
    goto end;
  }
  if ((p = lh_PROPERTY_DEFN_ELEM_retrieve(property_defns, &elem)) != ((void *)0)) {
    ossl_property_free(*pl);
    *pl = p->defn;
    goto end;
  }
  len = strlen(prop);
  p = CRYPTO_malloc((sizeof((*p))) + len, "crypto/property/defn_cache.c", 120);
  if (p != ((void *)0)) {
    p->prop = p->body;
    p->defn = *pl;
    memcpy(p->body, prop, len + 1);
    old = lh_PROPERTY_DEFN_ELEM_insert(property_defns, p);
    if (!__builtin_expect(!!((old == ((void *)0)) != 0), 1))
      goto end;
    if (!lh_PROPERTY_DEFN_ELEM_error(property_defns))
      goto end;
  }
  CRYPTO_free(p, "crypto/property/defn_cache.c", 132);
  res = 0;
  end:
  ossl_lib_ctx_unlock(ctx);
  return res;
}

c_tu_end sourceTU

end OpenSSL.CryptoProperty.DefnCache
