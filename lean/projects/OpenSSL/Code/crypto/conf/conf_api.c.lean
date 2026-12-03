import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoConf.ConfApi

open C99

c_tu_begin sourceTU "crypto/conf/conf_api.c"


c_typedef unsigned long size_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_delete_ptr(OPENSSL_STACK * st, const void * p);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto void * OPENSSL_sk_pop(OPENSSL_STACK * st);

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct conf_st;

c_typedef struct conf_st CONF;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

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

c_proto void * OPENSSL_LH_insert(OPENSSL_LHASH * lh, void * data);

c_proto void * OPENSSL_LH_delete(OPENSSL_LHASH * lh, const void * data);

c_proto void * OPENSSL_LH_retrieve(OPENSSL_LHASH * lh, const void * data);

c_proto void OPENSSL_LH_doall(OPENSSL_LHASH * lh, OPENSSL_LH_DOALL_FUNC func);

c_proto void OPENSSL_LH_doall_arg_thunk(OPENSSL_LHASH * lh, OPENSSL_LH_DOALL_FUNCARG_THUNK daaw, OPENSSL_LH_DOALL_FUNCARG fn, void * arg);

c_proto unsigned long OPENSSL_LH_strhash(const char * c);

c_proto void OPENSSL_LH_set_down_load(OPENSSL_LHASH * lh, unsigned long down_load);

c_proto char * ossl_safe_getenv(const char * name);

c_typedef struct {
  char * section;
  char * name;
  char * value;
} CONF_VALUE;

c_fwd struct stack_st_CONF_VALUE;

c_typedef void (*sk_CONF_VALUE_freefunc)(CONF_VALUE *);

c_typedef CONF_VALUE * (*sk_CONF_VALUE_copyfunc)(const CONF_VALUE *);

c_fn static inline void sk_CONF_VALUE_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_CONF_VALUE_freefunc freefunc = (sk_CONF_VALUE_freefunc)freefunc_arg;
  freefunc((CONF_VALUE *)ptr);
}

c_fn static inline void * sk_CONF_VALUE_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_CONF_VALUE_copyfunc copyfunc = (sk_CONF_VALUE_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const CONF_VALUE *)ptr);
}

c_fn static inline int sk_CONF_VALUE_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const CONF_VALUE *const *, const CONF_VALUE *const *) = (int (*)(const CONF_VALUE *const *, const CONF_VALUE *const *))(cmp);
  const CONF_VALUE *const * at = (const CONF_VALUE *const *)a;
  const CONF_VALUE *const * bt = (const CONF_VALUE *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline CONF_VALUE * ossl_check_CONF_VALUE_type(CONF_VALUE * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_CONF_VALUE_sk_type(const struct stack_st_CONF_VALUE * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_CONF_VALUE_sk_type(struct stack_st_CONF_VALUE * sk) {
  return (OPENSSL_STACK *)sk;
}

c_fwd union lh_CONF_VALUE_dummy;

c_union lh_CONF_VALUE_dummy {
  void * d1;
  unsigned long d2;
  int d3;
};

c_struct lhash_st_CONF_VALUE {
  union lh_CONF_VALUE_dummy dummy;
};

c_typedef int (*lh_CONF_VALUE_compfunc)(const CONF_VALUE *, const CONF_VALUE *);

c_typedef unsigned long (*lh_CONF_VALUE_hashfunc)(const CONF_VALUE *);

c_typedef void (*lh_CONF_VALUE_doallfunc)(CONF_VALUE *);

c_fn static inline unsigned long lh_CONF_VALUE_hash_thunk(const void * data, OPENSSL_LH_HASHFUNC hfn) {
  unsigned long (*hfn_conv)(const CONF_VALUE *) = (unsigned long (*)(const CONF_VALUE *))hfn;
  return hfn_conv((const CONF_VALUE *)data);
}

c_fn static inline int lh_CONF_VALUE_comp_thunk(const void * da, const void * db, OPENSSL_LH_COMPFUNC cfn) {
  int (*cfn_conv)(const CONF_VALUE *, const CONF_VALUE *) = (int (*)(const CONF_VALUE *, const CONF_VALUE *))cfn;
  return cfn_conv((const CONF_VALUE *)da, (const CONF_VALUE *)db);
}

c_fn static inline void lh_CONF_VALUE_doall_thunk(void * node, OPENSSL_LH_DOALL_FUNC doall) {
  void (*doall_conv)(CONF_VALUE *) = (void (*)(CONF_VALUE *))doall;
  doall_conv((CONF_VALUE *)node);
}

c_fn static inline void lh_CONF_VALUE_doall_arg_thunk(void * node, void * arg, OPENSSL_LH_DOALL_FUNCARG doall) {
  void (*doall_conv)(CONF_VALUE *, void *) = (void (*)(CONF_VALUE *, void *))doall;
  doall_conv((CONF_VALUE *)node, arg);
}

c_pp "__attribute__((unused))"
c_fn static inline CONF_VALUE * ossl_check_CONF_VALUE_lh_plain_type(CONF_VALUE * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const CONF_VALUE * ossl_check_const_CONF_VALUE_lh_plain_type(const CONF_VALUE * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_LHASH * ossl_check_CONF_VALUE_lh_type(struct lhash_st_CONF_VALUE * lh) {
  return (OPENSSL_LHASH *)lh;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_LH_COMPFUNC ossl_check_CONF_VALUE_lh_compfunc_type(lh_CONF_VALUE_compfunc cmp) {
  return (OPENSSL_LH_COMPFUNC)cmp;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_LH_HASHFUNC ossl_check_CONF_VALUE_lh_hashfunc_type(lh_CONF_VALUE_hashfunc hfn) {
  return (OPENSSL_LH_HASHFUNC)hfn;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_LH_DOALL_FUNC ossl_check_CONF_VALUE_lh_doallfunc_type(lh_CONF_VALUE_doallfunc dfn) {
  return (OPENSSL_LH_DOALL_FUNC)dfn;
}

c_fwd struct conf_method_st;

c_typedef struct conf_method_st CONF_METHOD;

c_struct conf_method_st {
  const char * name;
  CONF * (*create)(CONF_METHOD *);
  int (*init)(CONF *);
  int (*destroy)(CONF *);
  int (*destroy_data)(CONF *);
  int (*load_bio)(CONF *, BIO *, long *);
  int (*dump)(const CONF *, BIO *);
  int (*is_number)(const CONF *, char);
  int (*to_int)(const CONF *, char);
  int (*load)(CONF *, const char *, long *);
};

c_struct conf_st {
  CONF_METHOD * meth;
  void * meth_data;
  struct lhash_st_CONF_VALUE * data;
  int flag_dollarid;
  int flag_abspath;
  char * includedir;
  OSSL_LIB_CTX * libctx;
};

c_proto CONF_VALUE * _CONF_get_section(const CONF * conf, const char * section);

c_proto static void value_free_hash(const CONF_VALUE * a, struct lhash_st_CONF_VALUE * conf);

c_proto static void value_free_stack_doall(CONF_VALUE * a);

c_fn CONF_VALUE * _CONF_get_section(const CONF * conf, const char * section) {
  CONF_VALUE vv;
  if (conf == ((void *)0) || section == ((void *)0))
    return ((void *)0);
  vv.name = ((void *)0);
  vv.section = (char *)section;
  return conf->data != ((void *)0) ? ((CONF_VALUE *)OPENSSL_LH_retrieve(ossl_check_CONF_VALUE_lh_type(conf->data), ossl_check_const_CONF_VALUE_lh_plain_type(&vv))) : ((void *)0);
}

c_fn struct stack_st_CONF_VALUE * _CONF_get_section_values(const CONF * conf, const char * section) {
  CONF_VALUE * v;
  v = _CONF_get_section(conf, section);
  if (v == ((void *)0))
    return ((void *)0);
  return ((struct stack_st_CONF_VALUE *)v->value);
}

c_fn int _CONF_add_string(CONF * conf, CONF_VALUE * section, CONF_VALUE * value) {
  CONF_VALUE * v = ((void *)0);
  struct stack_st_CONF_VALUE * ts;
  ts = (struct stack_st_CONF_VALUE *)section->value;
  value->section = section->section;
  if (!OPENSSL_sk_push(ossl_check_CONF_VALUE_sk_type(ts), ossl_check_CONF_VALUE_type(value)))
    return 0;
  v = ((CONF_VALUE *)OPENSSL_LH_insert(ossl_check_CONF_VALUE_lh_type(conf->data), ossl_check_CONF_VALUE_lh_plain_type(value)));
  if (OPENSSL_LH_error(ossl_check_CONF_VALUE_lh_type(conf->data))) {
    (void)((CONF_VALUE *)OPENSSL_sk_pop(ossl_check_CONF_VALUE_sk_type(ts)));
    return 0;
  }
  if (v != ((void *)0)) {
    (void)((CONF_VALUE *)OPENSSL_sk_delete_ptr(ossl_check_CONF_VALUE_sk_type(ts), ossl_check_CONF_VALUE_type(v)));
    CRYPTO_free(v->name, "crypto/conf/conf_api.c", 64);
    CRYPTO_free(v->value, "crypto/conf/conf_api.c", 65);
    CRYPTO_free(v, "crypto/conf/conf_api.c", 66);
  }
  return 1;
}

c_fn char * _CONF_get_string(const CONF * conf, const char * section, const char * name) {
  CONF_VALUE * v;
  CONF_VALUE vv;
  char * p;
  if (name == ((void *)0))
    return ((void *)0);
  if (conf == ((void *)0))
    return ossl_safe_getenv(name);
  if (conf->data == ((void *)0))
    return ((void *)0);
  if (section != ((void *)0)) {
    vv.name = (char *)name;
    vv.section = (char *)section;
    v = ((CONF_VALUE *)OPENSSL_LH_retrieve(ossl_check_CONF_VALUE_lh_type(conf->data), ossl_check_const_CONF_VALUE_lh_plain_type(&vv)));
    if (v != ((void *)0))
      return v->value;
    if (strcmp(section, "ENV") == 0) {
      p = ossl_safe_getenv(name);
      if (p != ((void *)0))
        return p;
    }
  }
  vv.section = "default";
  vv.name = (char *)name;
  v = ((CONF_VALUE *)OPENSSL_LH_retrieve(ossl_check_CONF_VALUE_lh_type(conf->data), ossl_check_const_CONF_VALUE_lh_plain_type(&vv)));
  if (v == ((void *)0))
    return ((void *)0);
  return v->value;
}

c_fn static unsigned long conf_value_hash(const CONF_VALUE * v) {
  return (OPENSSL_LH_strhash(v->section) << 2) ^ OPENSSL_LH_strhash(v->name);
}

c_fn static int conf_value_cmp(const CONF_VALUE * a, const CONF_VALUE * b) {
  int i;
  if (a->section != b->section) {
    i = strcmp(a->section, b->section);
    if (i != 0)
      return i;
  }
  if (a->name != ((void *)0) && b->name != ((void *)0))
    return strcmp(a->name, b->name);
  if (a->name == b->name)
    return 0;
  return (a->name == ((void *)0)) ? -1 : 1;
}

c_fn int _CONF_new_data(CONF * conf) {
  if (conf == ((void *)0))
    return 0;
  if (conf->data == ((void *)0)) {
    conf->data = ((struct lhash_st_CONF_VALUE *)OPENSSL_LH_set_thunks(OPENSSL_LH_new(ossl_check_CONF_VALUE_lh_hashfunc_type(conf_value_hash), ossl_check_CONF_VALUE_lh_compfunc_type(conf_value_cmp)), lh_CONF_VALUE_hash_thunk, lh_CONF_VALUE_comp_thunk, lh_CONF_VALUE_doall_thunk, lh_CONF_VALUE_doall_arg_thunk));
    if (conf->data == ((void *)0))
      return 0;
  }
  return 1;
}

c_typedef struct lhash_st_CONF_VALUE LH_CONF_VALUE;

c_pp "__attribute__((unused))"
c_fn static inline void lh_CONF_VALUE_doall_LH_CONF_VALUE_thunk(void * node, void * arg, OPENSSL_LH_DOALL_FUNCARG fn) {
  void (*fn_conv)(const CONF_VALUE *, LH_CONF_VALUE *) = (void (*)(const CONF_VALUE *, LH_CONF_VALUE *))fn;
  fn_conv((const CONF_VALUE *)node, (LH_CONF_VALUE *)arg);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_CONF_VALUE_doall_LH_CONF_VALUE(struct lhash_st_CONF_VALUE * lh, void (*fn)(const CONF_VALUE *, LH_CONF_VALUE *), LH_CONF_VALUE * arg) {
  OPENSSL_LH_doall_arg_thunk((OPENSSL_LHASH *)lh, lh_CONF_VALUE_doall_LH_CONF_VALUE_thunk, (OPENSSL_LH_DOALL_FUNCARG)fn, (void *)arg);
}

c_fwd struct lhash_st_CONF_VALUE;

c_fn void _CONF_free_data(CONF * conf) {
  if (conf == ((void *)0))
    return;
  CRYPTO_free(conf->includedir, "crypto/conf/conf_api.c", 146);
  conf->includedir = ((void *)0);
  if (conf->data == ((void *)0))
    return;
  OPENSSL_LH_set_down_load(ossl_check_CONF_VALUE_lh_type(conf->data), 0);
  lh_CONF_VALUE_doall_LH_CONF_VALUE(conf->data, value_free_hash, conf->data);
  OPENSSL_LH_doall(ossl_check_CONF_VALUE_lh_type(conf->data), ossl_check_CONF_VALUE_lh_doallfunc_type(value_free_stack_doall));
  OPENSSL_LH_free(ossl_check_CONF_VALUE_lh_type(conf->data));
  conf->data = ((void *)0);
}

c_fn static void value_free_hash(const CONF_VALUE * a, struct lhash_st_CONF_VALUE * conf) {
  if (a->name != ((void *)0))
    (void)((CONF_VALUE *)OPENSSL_LH_delete(ossl_check_CONF_VALUE_lh_type(conf), ossl_check_const_CONF_VALUE_lh_plain_type(a)));
}

c_fn static void value_free_stack_doall(CONF_VALUE * a) {
  CONF_VALUE * vv;
  struct stack_st_CONF_VALUE * sk;
  int i;
  if (a->name != ((void *)0))
    return;
  sk = (struct stack_st_CONF_VALUE *)a->value;
  for (i = OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(sk)) - 1; i >= 0; i.-) {
    vv = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(sk), (i)));
    CRYPTO_free(vv->value, "crypto/conf/conf_api.c", 183);
    CRYPTO_free(vv->name, "crypto/conf/conf_api.c", 184);
    CRYPTO_free(vv, "crypto/conf/conf_api.c", 185);
  }
  OPENSSL_sk_free(ossl_check_CONF_VALUE_sk_type(sk));
  CRYPTO_free(a->section, "crypto/conf/conf_api.c", 188);
  CRYPTO_free(a, "crypto/conf/conf_api.c", 189);
}

c_fn CONF_VALUE * _CONF_new_section(CONF * conf, const char * section) {
  struct stack_st_CONF_VALUE * sk = ((void *)0);
  size_t len;
  CONF_VALUE * v = ((void *)0);
  CONF_VALUE * vv;
  if (conf == ((void *)0) || conf->data == ((void *)0) || section == ((void *)0))
    return ((void *)0);
  if (_CONF_get_section(conf, section) != ((void *)0))
    return ((void *)0);
  len = strlen(section);
  if (len >= 2147483647)
    return ((void *)0);
  if ((sk = ((struct stack_st_CONF_VALUE *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_CONF_VALUE_cmpfunc_thunk), sk_CONF_VALUE_copyfunc_thunk), sk_CONF_VALUE_freefunc_thunk))) == ((void *)0))
    goto err;
  if ((v = CRYPTO_malloc((sizeof((*v))), "crypto/conf/conf_api.c", 207)) == ((void *)0))
    goto err;
  if ((v->section = CRYPTO_malloc(len + 1, "crypto/conf/conf_api.c", 209)) == ((void *)0))
    goto err;
  memcpy(v->section, section, len + 1);
  v->name = ((void *)0);
  v->value = (char *)sk;
  vv = ((CONF_VALUE *)OPENSSL_LH_insert(ossl_check_CONF_VALUE_lh_type(conf->data), ossl_check_CONF_VALUE_lh_plain_type(v)));
  if (vv != ((void *)0) || OPENSSL_LH_error(ossl_check_CONF_VALUE_lh_type(conf->data)) > 0)
    goto err;
  return v;
  err:
  OPENSSL_sk_free(ossl_check_CONF_VALUE_sk_type(sk));
  if (v != ((void *)0))
    CRYPTO_free(v->section, "crypto/conf/conf_api.c", 224);
  CRYPTO_free(v, "crypto/conf/conf_api.c", 225);
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoConf.ConfApi
