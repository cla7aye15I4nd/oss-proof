import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.ProviderConf

open C99

c_tu_begin sourceTU "crypto/provider_conf.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef int (*OPENSSL_sk_compfunc)(const void *, const void *);

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto void * OPENSSL_sk_set(OPENSSL_STACK * st, int i, const void * data);

c_proto OPENSSL_STACK * OPENSSL_sk_new(OPENSSL_sk_compfunc cmp);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_new_reserve(OPENSSL_sk_compfunc c, int n);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto int OPENSSL_sk_reserve(OPENSSL_STACK * st, int n);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto OPENSSL_STACK * OPENSSL_sk_deep_copy(const OPENSSL_STACK * arg0, OPENSSL_sk_copyfunc c, OPENSSL_sk_freefunc f);

c_proto int OPENSSL_sk_insert(OPENSSL_STACK * sk, const void * data, int where);

c_proto void * OPENSSL_sk_delete(OPENSSL_STACK * st, int loc);

c_proto void * OPENSSL_sk_delete_ptr(OPENSSL_STACK * st, const void * p);

c_proto int OPENSSL_sk_find(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_find_ex(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_find_all(const OPENSSL_STACK * st, const void * data, int * pnum);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_unshift(OPENSSL_STACK * st, const void * data);

c_proto void * OPENSSL_sk_shift(OPENSSL_STACK * st);

c_proto void * OPENSSL_sk_pop(OPENSSL_STACK * st);

c_proto void OPENSSL_sk_zero(OPENSSL_STACK * st);

c_proto OPENSSL_sk_compfunc OPENSSL_sk_set_cmp_func(OPENSSL_STACK * sk, OPENSSL_sk_compfunc cmp);

c_proto OPENSSL_STACK * OPENSSL_sk_dup(const OPENSSL_STACK * st);

c_proto void OPENSSL_sk_sort(OPENSSL_STACK * st);

c_proto int OPENSSL_sk_is_sorted(const OPENSSL_STACK * st);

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

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct conf_st;

c_typedef struct conf_st CONF;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_core_handle_st;

c_typedef struct ossl_core_handle_st OSSL_CORE_HANDLE;

c_struct ossl_dispatch_st {
  int function_id;
  void (*function)(void);
};

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef_fn int OSSL_provider_init_fn(const OSSL_CORE_HANDLE *, const OSSL_DISPATCH *, const OSSL_DISPATCH * *, void * *);

c_typedef void CRYPTO_RWLOCK;

c_proto CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_proto void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock);

c_proto size_t OPENSSL_strlcpy(char * dst, const char * src, size_t siz);

c_proto size_t OPENSSL_strlcat(char * dst, const char * src, size_t siz);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void ERR_clear_error(void);

c_typedef struct {
  char * section;
  char * name;
  char * value;
} CONF_VALUE;

c_fwd struct stack_st_CONF_VALUE;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_CONF_VALUE_sk_type(const struct stack_st_CONF_VALUE * sk) {
  return (const OPENSSL_STACK *)sk;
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

c_fwd struct conf_imodule_st;

c_typedef struct conf_imodule_st CONF_IMODULE;

c_fwd struct conf_module_st;

c_typedef struct conf_module_st CONF_MODULE;

c_typedef_fn int conf_init_func(CONF_IMODULE *, const CONF *);

c_typedef_fn void conf_finish_func(CONF_IMODULE *);

c_proto OSSL_LIB_CTX * NCONF_get0_libctx(const CONF * conf);

c_proto struct stack_st_CONF_VALUE * NCONF_get_section(const CONF * conf, const char * section);

c_proto int CONF_module_add(const char * name, conf_init_func * ifunc, conf_finish_func * ffunc);

c_proto const char * CONF_imodule_get_value(const CONF_IMODULE * md);

c_proto int OSSL_PROVIDER_add_conf_parameter(OSSL_PROVIDER * prov, const char * name, const char * value);

c_proto const char * OSSL_PROVIDER_get0_name(const OSSL_PROVIDER * prov);

c_fwd struct dso_st;

c_typedef struct dso_st DSO;

c_proto OSSL_PROVIDER * ossl_provider_find(OSSL_LIB_CTX * libctx, const char * name, int noconfig);

c_proto OSSL_PROVIDER * ossl_provider_new(OSSL_LIB_CTX * libctx, const char * name, OSSL_provider_init_fn * init_function, OSSL_PARAM * params, int noconfig);

c_proto void ossl_provider_free(OSSL_PROVIDER * prov);

c_proto int ossl_provider_set_module_path(OSSL_PROVIDER * prov, const char * module_path);

c_proto int ossl_provider_disable_fallback_loading(OSSL_LIB_CTX * libctx);

c_proto int ossl_provider_activate(OSSL_PROVIDER * prov, int upcalls, int aschild);

c_proto int ossl_provider_deactivate(OSSL_PROVIDER * prov, int removechildren);

c_proto int ossl_provider_add_to_store(OSSL_PROVIDER * prov, OSSL_PROVIDER * * actualprov, int retain_fallbacks);

c_proto void * ossl_lib_ctx_get_data(OSSL_LIB_CTX * arg0, int arg1);

c_struct conf_module_st {
  DSO * dso;
  char * name;
  conf_init_func * init;
  conf_finish_func * finish;
  int links;
  void * usr_data;
};

c_struct conf_imodule_st {
  CONF_MODULE * pmod;
  OSSL_LIB_CTX * libctx;
  char * name;
  char * value;
  unsigned long flags;
  void * usr_data;
};

c_proto int ossl_conf_parse_bool(const char * value, int * result);

c_fwd struct stack_st_INFOPAIR;

c_typedef struct {
  char * name;
  char * path;
  OSSL_provider_init_fn * init;
  struct stack_st_INFOPAIR * parameters;
  unsigned int is_fallback : 1;
} OSSL_PROVIDER_INFO;

c_proto void ossl_provider_info_clear(OSSL_PROVIDER_INFO * info);

c_proto int ossl_provider_info_add_to_store(OSSL_LIB_CTX * libctx, OSSL_PROVIDER_INFO * entry);

c_proto int ossl_provider_info_add_parameter(OSSL_PROVIDER_INFO * provinfo, const char * name, const char * value);

c_fwd struct stack_st_OSSL_PROVIDER;

c_typedef int (*sk_OSSL_PROVIDER_compfunc)(const OSSL_PROVIDER *const *, const OSSL_PROVIDER *const *);

c_typedef void (*sk_OSSL_PROVIDER_freefunc)(OSSL_PROVIDER *);

c_typedef OSSL_PROVIDER * (*sk_OSSL_PROVIDER_copyfunc)(const OSSL_PROVIDER *);

c_fn static inline void sk_OSSL_PROVIDER_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OSSL_PROVIDER_freefunc freefunc = (sk_OSSL_PROVIDER_freefunc)freefunc_arg;
  freefunc((OSSL_PROVIDER *)ptr);
}

c_fn static inline void * sk_OSSL_PROVIDER_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OSSL_PROVIDER_copyfunc copyfunc = (sk_OSSL_PROVIDER_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OSSL_PROVIDER *)ptr);
}

c_fn static inline int sk_OSSL_PROVIDER_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OSSL_PROVIDER *const *, const OSSL_PROVIDER *const *) = (int (*)(const OSSL_PROVIDER *const *, const OSSL_PROVIDER *const *))(cmp);
  const OSSL_PROVIDER *const * at = (const OSSL_PROVIDER *const *)a;
  const OSSL_PROVIDER *const * bt = (const OSSL_PROVIDER *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROVIDER_num(const struct stack_st_OSSL_PROVIDER * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_PROVIDER * sk_OSSL_PROVIDER_value(const struct stack_st_OSSL_PROVIDER * sk, int idx) {
  return (OSSL_PROVIDER *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_PROVIDER * sk_OSSL_PROVIDER_new(sk_OSSL_PROVIDER_compfunc compare) {
  OPENSSL_STACK * ret = OPENSSL_sk_new((OPENSSL_sk_compfunc)compare);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_PROVIDER_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_PROVIDER_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_PROVIDER_copyfunc_thunk);
  return (struct stack_st_OSSL_PROVIDER *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_PROVIDER * sk_OSSL_PROVIDER_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_PROVIDER_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_PROVIDER_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_PROVIDER_copyfunc_thunk);
  return (struct stack_st_OSSL_PROVIDER *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_PROVIDER * sk_OSSL_PROVIDER_new_reserve(sk_OSSL_PROVIDER_compfunc compare, int n) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_reserve((OPENSSL_sk_compfunc)compare, n);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_PROVIDER_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_PROVIDER_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_PROVIDER_copyfunc_thunk);
  return (struct stack_st_OSSL_PROVIDER *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROVIDER_reserve(struct stack_st_OSSL_PROVIDER * sk, int n) {
  return OPENSSL_sk_reserve((OPENSSL_STACK *)sk, n);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_PROVIDER_free(struct stack_st_OSSL_PROVIDER * sk) {
  OPENSSL_sk_free((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_PROVIDER_zero(struct stack_st_OSSL_PROVIDER * sk) {
  OPENSSL_sk_zero((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_PROVIDER * sk_OSSL_PROVIDER_delete(struct stack_st_OSSL_PROVIDER * sk, int i) {
  return (OSSL_PROVIDER *)OPENSSL_sk_delete((OPENSSL_STACK *)sk, i);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_PROVIDER * sk_OSSL_PROVIDER_delete_ptr(struct stack_st_OSSL_PROVIDER * sk, OSSL_PROVIDER * ptr) {
  return (OSSL_PROVIDER *)OPENSSL_sk_delete_ptr((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROVIDER_push(struct stack_st_OSSL_PROVIDER * sk, OSSL_PROVIDER * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROVIDER_unshift(struct stack_st_OSSL_PROVIDER * sk, OSSL_PROVIDER * ptr) {
  return OPENSSL_sk_unshift((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_PROVIDER * sk_OSSL_PROVIDER_pop(struct stack_st_OSSL_PROVIDER * sk) {
  return (OSSL_PROVIDER *)OPENSSL_sk_pop((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_PROVIDER * sk_OSSL_PROVIDER_shift(struct stack_st_OSSL_PROVIDER * sk) {
  return (OSSL_PROVIDER *)OPENSSL_sk_shift((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_PROVIDER_pop_free(struct stack_st_OSSL_PROVIDER * sk, sk_OSSL_PROVIDER_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_PROVIDER_freefunc_thunk;
  sk = (struct stack_st_OSSL_PROVIDER *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROVIDER_insert(struct stack_st_OSSL_PROVIDER * sk, OSSL_PROVIDER * ptr, int idx) {
  return OPENSSL_sk_insert((OPENSSL_STACK *)sk, (const void *)ptr, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_PROVIDER * sk_OSSL_PROVIDER_set(struct stack_st_OSSL_PROVIDER * sk, int idx, OSSL_PROVIDER * ptr) {
  return (OSSL_PROVIDER *)OPENSSL_sk_set((OPENSSL_STACK *)sk, idx, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROVIDER_find(const struct stack_st_OSSL_PROVIDER * sk, OSSL_PROVIDER * ptr) {
  return OPENSSL_sk_find((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROVIDER_find_ex(const struct stack_st_OSSL_PROVIDER * sk, OSSL_PROVIDER * ptr) {
  return OPENSSL_sk_find_ex((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROVIDER_find_all(const struct stack_st_OSSL_PROVIDER * sk, OSSL_PROVIDER * ptr, int * pnum) {
  return OPENSSL_sk_find_all((const OPENSSL_STACK *)sk, (const void *)ptr, pnum);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_PROVIDER_sort(struct stack_st_OSSL_PROVIDER * sk) {
  OPENSSL_sk_sort((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_PROVIDER_is_sorted(const struct stack_st_OSSL_PROVIDER * sk) {
  return OPENSSL_sk_is_sorted((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_PROVIDER * sk_OSSL_PROVIDER_dup(const struct stack_st_OSSL_PROVIDER * sk) {
  OPENSSL_STACK * ret = OPENSSL_sk_dup((const OPENSSL_STACK *)sk);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_PROVIDER_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_PROVIDER_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_PROVIDER_copyfunc_thunk);
  return (struct stack_st_OSSL_PROVIDER *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_PROVIDER * sk_OSSL_PROVIDER_deep_copy(const struct stack_st_OSSL_PROVIDER * sk, sk_OSSL_PROVIDER_copyfunc copyfunc, sk_OSSL_PROVIDER_freefunc freefunc) {
  OPENSSL_STACK * ret = OPENSSL_sk_deep_copy((const OPENSSL_STACK *)sk, (OPENSSL_sk_copyfunc)copyfunc, (OPENSSL_sk_freefunc)freefunc);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_PROVIDER_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_PROVIDER_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_PROVIDER_copyfunc_thunk);
  return (struct stack_st_OSSL_PROVIDER *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline sk_OSSL_PROVIDER_compfunc sk_OSSL_PROVIDER_set_cmp_func(struct stack_st_OSSL_PROVIDER * sk, sk_OSSL_PROVIDER_compfunc compare) {
  return (sk_OSSL_PROVIDER_compfunc)OPENSSL_sk_set_cmp_func((OPENSSL_STACK *)sk, (OPENSSL_sk_compfunc)compare);
}

c_typedef struct {
  CRYPTO_RWLOCK * lock;
  struct stack_st_OSSL_PROVIDER * activated_providers;
} PROVIDER_CONF_GLOBAL;

c_fn void * ossl_prov_conf_ctx_new(OSSL_LIB_CTX * libctx) {
  PROVIDER_CONF_GLOBAL * pcgbl = CRYPTO_zalloc((sizeof((*pcgbl))), "crypto/provider_conf.c", 33);
  if (pcgbl == ((void *)0))
    return ((void *)0);
  pcgbl->lock = CRYPTO_THREAD_lock_new();
  if (pcgbl->lock == ((void *)0)) {
    CRYPTO_free(pcgbl, "crypto/provider_conf.c", 40);
    return ((void *)0);
  }
  return pcgbl;
}

c_fn void ossl_prov_conf_ctx_free(void * vpcgbl) {
  PROVIDER_CONF_GLOBAL * pcgbl = vpcgbl;
  sk_OSSL_PROVIDER_pop_free(pcgbl->activated_providers, ossl_provider_free);
  ((void)0);
  CRYPTO_THREAD_lock_free(pcgbl->lock);
  CRYPTO_free(pcgbl, "crypto/provider_conf.c", 56);
}

c_fn static const char * skip_dot(const char * name) {
  const char * p = strchr(name, '.');
  if (p != ((void *)0))
    return p + 1;
  return name;
}

c_fn static int provider_conf_params_internal(OSSL_PROVIDER * prov, OSSL_PROVIDER_INFO * provinfo, const char * name, const char * value, const CONF * cnf, struct stack_st_OPENSSL_CSTRING * visited) {
  struct stack_st_CONF_VALUE * sect;
  int ok = 1;
  int rc = 0;
  sect = NCONF_get_section(cnf, value);
  if (sect != ((void *)0)) {
    int i;
    char buffer[512];
    size_t buffer_len = 0;
    ((void)0);
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_OPENSSL_CSTRING_sk_type(visited)); i++) {
      if (((const char *)OPENSSL_sk_value(ossl_check_const_OPENSSL_CSTRING_sk_type(visited), (i))) == value) {
        (ERR_new(), ERR_set_debug("crypto/provider_conf.c", 101, __func__), ERR_set_error)((14), (126), ((void *)0));
        return -1;
      }
    }
    if (!OPENSSL_sk_push(ossl_check_OPENSSL_CSTRING_sk_type(visited), ossl_check_OPENSSL_CSTRING_type(value)))
      return -1;
    if (name != ((void *)0)) {
      OPENSSL_strlcpy(buffer, name, (sizeof((buffer))));
      OPENSSL_strlcat(buffer, ".", (sizeof((buffer))));
      buffer_len = strlen(buffer);
    }
    for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(sect)); i++) {
      CONF_VALUE * sectconf = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(sect), (i)));
      if (buffer_len + strlen(sectconf->name) >= (sizeof((buffer)))) {
        ((const char *)OPENSSL_sk_pop(ossl_check_OPENSSL_CSTRING_sk_type(visited)));
        return -1;
      }
      buffer[buffer_len] = '\x00';
      OPENSSL_strlcat(buffer, sectconf->name, (sizeof((buffer))));
      rc = provider_conf_params_internal(prov, provinfo, buffer, sectconf->value, cnf, visited);
      if (rc < 0) {
        ((const char *)OPENSSL_sk_pop(ossl_check_OPENSSL_CSTRING_sk_type(visited)));
        return rc;
      }
    }
    ((const char *)OPENSSL_sk_pop(ossl_check_OPENSSL_CSTRING_sk_type(visited)));
    ((void)0);
  } else {
    ((void)0);
    if (prov != ((void *)0))
      ok = OSSL_PROVIDER_add_conf_parameter(prov, name, value);
    else
      ok = ossl_provider_info_add_parameter(provinfo, name, value);
  }
  return ok;
}

c_fn static int provider_conf_params(OSSL_PROVIDER * prov, OSSL_PROVIDER_INFO * provinfo, const char * name, const char * value, const CONF * cnf) {
  int rc;
  struct stack_st_OPENSSL_CSTRING * visited = ((struct stack_st_OPENSSL_CSTRING *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_OPENSSL_CSTRING_cmpfunc_thunk), sk_OPENSSL_CSTRING_copyfunc_thunk), sk_OPENSSL_CSTRING_freefunc_thunk));
  if (visited == ((void *)0))
    return -1;
  rc = provider_conf_params_internal(prov, provinfo, name, value, cnf, visited);
  OPENSSL_sk_free(ossl_check_OPENSSL_CSTRING_sk_type(visited));
  return rc;
}

c_fn static int prov_already_activated(const char * name, struct stack_st_OSSL_PROVIDER * activated) {
  int i;
  int max;
  if (activated == ((void *)0))
    return 0;
  max = sk_OSSL_PROVIDER_num(activated);
  for (i = 0; i < max; i++) {
    OSSL_PROVIDER * tstprov = sk_OSSL_PROVIDER_value(activated, i);
    if (strcmp(OSSL_PROVIDER_get0_name(tstprov), name) == 0) {
      return 1;
    }
  }
  return 0;
}

c_fn static int provider_conf_activate(OSSL_LIB_CTX * libctx, const char * name, const char * value, const char * path, int soft, const CONF * cnf) {
  PROVIDER_CONF_GLOBAL * pcgbl = ossl_lib_ctx_get_data(libctx, 16);
  OSSL_PROVIDER * prov = ((void *)0);
  OSSL_PROVIDER * actual = ((void *)0);
  int ok = 0;
  if (pcgbl == ((void *)0) || !CRYPTO_THREAD_write_lock(pcgbl->lock)) {
    (ERR_new(), ERR_set_debug("crypto/provider_conf.c", 212, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  if (!prov_already_activated(name, pcgbl->activated_providers)) {
    if (!ossl_provider_disable_fallback_loading(libctx)) {
      CRYPTO_THREAD_unlock(pcgbl->lock);
      (ERR_new(), ERR_set_debug("crypto/provider_conf.c", 225, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return -1;
    }
    prov = ossl_provider_find(libctx, name, 1);
    if (prov == ((void *)0))
      prov = ossl_provider_new(libctx, name, ((void *)0), ((void *)0), 1);
    if (prov == ((void *)0)) {
      CRYPTO_THREAD_unlock(pcgbl->lock);
      if (soft)
        ERR_clear_error();
      return (soft == 0) ? -1 : 0;
    }
    if (path != ((void *)0))
      ossl_provider_set_module_path(prov, path);
    ok = provider_conf_params(prov, ((void *)0), ((void *)0), value, cnf);
    if (ok == 1) {
      if (!ossl_provider_activate(prov, 1, 0)) {
        ok = 0;
      } else
        if (!ossl_provider_add_to_store(prov, &actual, 0)) {
          ossl_provider_deactivate(prov, 1);
          ok = 0;
        } else
          if (actual != prov && !ossl_provider_activate(actual, 1, 0)) {
            ossl_provider_free(actual);
            ok = 0;
          } else {
            if (pcgbl->activated_providers == ((void *)0))
              pcgbl->activated_providers = sk_OSSL_PROVIDER_new_null();
            if (pcgbl->activated_providers == ((void *)0) || !sk_OSSL_PROVIDER_push(pcgbl->activated_providers, actual)) {
              ossl_provider_deactivate(actual, 1);
              ossl_provider_free(actual);
              ok = 0;
            } else {
              ok = 1;
            }
          }
    }
    if (ok <= 0)
      ossl_provider_free(prov);
  }
  CRYPTO_THREAD_unlock(pcgbl->lock);
  return ok;
}

c_fn static int provider_conf_parse_bool_setting(const char * confname, const char * confvalue, int * val) {
  if (!ossl_conf_parse_bool(confvalue, val)) {
    (ERR_new(), ERR_set_debug("crypto/provider_conf.c", 280, __func__), ERR_set_error)(15, 105, "directive %s set to unrecognized value", confname);
    return 0;
  }
  return 1;
}

c_fn static int provider_conf_load(OSSL_LIB_CTX * libctx, const char * name, const char * value, const CONF * cnf) {
  int i;
  struct stack_st_CONF_VALUE * ecmds;
  int soft = 0;
  const char * path = ((void *)0);
  int activate = 0;
  int ok = 0;
  int added = 0;
  name = skip_dot(name);
  ((void)0);
  ecmds = NCONF_get_section(cnf, value);
  if (!ecmds) {
    (ERR_new(), ERR_set_debug("crypto/provider_conf.c", 306, __func__), ERR_set_error)(15, 105, "section=%s not found", value);
    return 0;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(ecmds)); i++) {
    CONF_VALUE * ecmd = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(ecmds), (i)));
    const char * confname = skip_dot(ecmd->name);
    const char * confvalue = ecmd->value;
    ((void)0);
    if (strcmp(confname, "identity") == 0) {
      name = confvalue;
    } else
      if (strcmp(confname, "soft_load") == 0) {
        if (!provider_conf_parse_bool_setting(confname, confvalue, &soft))
          return 0;
      } else
        if (strcmp(confname, "module") == 0) {
          path = confvalue;
        } else
          if (strcmp(confname, "activate") == 0) {
            if (!provider_conf_parse_bool_setting(confname, confvalue, &activate))
              return 0;
          }
  }
  if (activate) {
    ok = provider_conf_activate(libctx, name, value, path, soft, cnf);
  } else {
    OSSL_PROVIDER_INFO entry;
    memset(&entry, 0, (sizeof((entry))));
    ok = 1;
    if (name != ((void *)0)) {
      entry.name = CRYPTO_strdup(name, "crypto/provider_conf.c", 347);
      if (entry.name == ((void *)0))
        ok = 0;
    }
    if (ok && path != ((void *)0)) {
      entry.path = CRYPTO_strdup(path, "crypto/provider_conf.c", 352);
      if (entry.path == ((void *)0))
        ok = 0;
    }
    if (ok)
      ok = provider_conf_params(((void *)0), &entry, ((void *)0), value, cnf);
    if (ok >= 1 && (entry.path != ((void *)0) || entry.parameters != ((void *)0))) {
      ok = ossl_provider_info_add_to_store(libctx, &entry);
      added = ok;
    }
    if (added == 0)
      ossl_provider_info_clear(&entry);
  }
  return ok >= 0;
}

c_fn static int provider_conf_init(CONF_IMODULE * md, const CONF * cnf) {
  struct stack_st_CONF_VALUE * elist;
  CONF_VALUE * cval;
  int i;
  ((void)0);
  elist = NCONF_get_section(cnf, CONF_imodule_get_value(md));
  if (!elist) {
    (ERR_new(), ERR_set_debug("crypto/provider_conf.c", 390, __func__), ERR_set_error)((15), (105), ((void *)0));
    return 0;
  }
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(elist)); i++) {
    cval = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(elist), (i)));
    if (!provider_conf_load(NCONF_get0_libctx((CONF *)cnf), cval->name, cval->value, cnf))
      return 0;
  }
  return 1;
}

c_fn void ossl_provider_add_conf_module(void) {
  ((void)0);
  CONF_module_add("providers", provider_conf_init, ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.Crypto.ProviderConf
