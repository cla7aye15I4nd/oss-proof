import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoConf.ConfMod

open C99

c_tu_begin sourceTU "crypto/conf/conf_mod.c"


c_typedef unsigned long size_t;

c_typedef int pthread_once_t;

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern char * strrchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strrchr(const char * __s, int __c);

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

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct conf_st;

c_typedef struct conf_st CONF;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef pthread_once_t CRYPTO_ONCE;

c_proto int CRYPTO_THREAD_run_once(CRYPTO_ONCE * once, void (*init)(void));

c_proto int OSSL_LIB_CTX_get_conf_diagnostics(OSSL_LIB_CTX * ctx);

c_proto void OSSL_LIB_CTX_set_conf_diagnostics(OSSL_LIB_CTX * ctx, int value);

c_pp "__attribute__((unused))"
c_fn static inline int ERR_GET_REASON(unsigned long errcode) {
  if ((((errcode) & ((unsigned int)2147483647 + 1)) != 0))
    return errcode & ((unsigned int)2147483647);
  return errcode & 8388607;
}

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto unsigned long ERR_peek_last_error(void);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

c_proto char * ossl_safe_getenv(const char * name);

c_proto int ossl_asprintf(char * * str, const char * format, ...);

c_fwd struct rcu_lock_st;

c_typedef struct rcu_lock_st CRYPTO_RCU_LOCK;

c_proto CRYPTO_RCU_LOCK * ossl_rcu_lock_new(int num_writers, OSSL_LIB_CTX * ctx);

c_proto void ossl_rcu_lock_free(CRYPTO_RCU_LOCK * lock);

c_proto int ossl_rcu_read_lock(CRYPTO_RCU_LOCK * lock);

c_proto void ossl_rcu_write_lock(CRYPTO_RCU_LOCK * lock);

c_proto void ossl_rcu_write_unlock(CRYPTO_RCU_LOCK * lock);

c_proto void ossl_rcu_read_unlock(CRYPTO_RCU_LOCK * lock);

c_proto void ossl_synchronize_rcu(CRYPTO_RCU_LOCK * lock);

c_proto void * ossl_rcu_uptr_deref(void * * p);

c_proto void ossl_rcu_assign_uptr(void * * p, void * * v);

c_enum {
  _ISupper = ((0) < 8 ? ((1 << (0)) << 8) : ((1 << (0)) >> 8)),
  _ISlower = ((1) < 8 ? ((1 << (1)) << 8) : ((1 << (1)) >> 8)),
  _ISalpha = ((2) < 8 ? ((1 << (2)) << 8) : ((1 << (2)) >> 8)),
  _ISdigit = ((3) < 8 ? ((1 << (3)) << 8) : ((1 << (3)) >> 8)),
  _ISxdigit = ((4) < 8 ? ((1 << (4)) << 8) : ((1 << (4)) >> 8)),
  _ISspace = ((5) < 8 ? ((1 << (5)) << 8) : ((1 << (5)) >> 8)),
  _ISprint = ((6) < 8 ? ((1 << (6)) << 8) : ((1 << (6)) >> 8)),
  _ISgraph = ((7) < 8 ? ((1 << (7)) << 8) : ((1 << (7)) >> 8)),
  _ISblank = ((8) < 8 ? ((1 << (8)) << 8) : ((1 << (8)) >> 8)),
  _IScntrl = ((9) < 8 ? ((1 << (9)) << 8) : ((1 << (9)) >> 8)),
  _ISpunct = ((10) < 8 ? ((1 << (10)) << 8) : ((1 << (10)) >> 8)),
  _ISalnum = ((11) < 8 ? ((1 << (11)) << 8) : ((1 << (11)) >> 8))
};

c_pp "extern const unsigned short ** __ctype_b_loc(void) __attribute__((nothrow, const));"
c_proto extern const unsigned short * * __ctype_b_loc(void);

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

c_fwd struct stack_st_CONF_MODULE;

c_fwd struct stack_st_CONF_IMODULE;

c_typedef_fn int conf_init_func(CONF_IMODULE *, const CONF *);

c_typedef_fn void conf_finish_func(CONF_IMODULE *);

c_proto CONF * NCONF_new_ex(OSSL_LIB_CTX * libctx, CONF_METHOD * meth);

c_proto void NCONF_free(CONF * conf);

c_proto int NCONF_load(CONF * conf, const char * file, long * eline);

c_proto struct stack_st_CONF_VALUE * NCONF_get_section(const CONF * conf, const char * section);

c_proto char * NCONF_get_string(const CONF * conf, const char * group, const char * name);

c_proto int NCONF_get_number_e(const CONF * conf, const char * group, const char * name, long * result);

c_proto int CONF_modules_load(const CONF * cnf, const char * appname, unsigned long flags);

c_proto int CONF_modules_load_file_ex(OSSL_LIB_CTX * libctx, const char * filename, const char * appname, unsigned long flags);

c_proto void CONF_modules_unload(int all);

c_proto char * CONF_get1_default_config_file(void);

c_proto void OPENSSL_load_builtin_modules(void);

c_typedef void (*DSO_FUNC_TYPE)(void);

c_fwd struct dso_st;

c_typedef struct dso_st DSO;

c_fwd struct dso_meth_st;

c_typedef struct dso_meth_st DSO_METHOD;

c_proto int DSO_free(DSO * dso);

c_proto DSO * DSO_load(DSO * dso, const char * filename, DSO_METHOD * meth, int flags);

c_proto DSO_FUNC_TYPE DSO_bind_func(DSO * dso, const char * symname);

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

c_proto char * _CONF_get_string(const CONF * conf, const char * section, const char * name);

c_proto const char * X509_get_default_cert_area(void);

c_fwd struct stack_st_CONF_MODULE;

c_typedef int (*sk_CONF_MODULE_compfunc)(const CONF_MODULE *const *, const CONF_MODULE *const *);

c_typedef void (*sk_CONF_MODULE_freefunc)(CONF_MODULE *);

c_typedef CONF_MODULE * (*sk_CONF_MODULE_copyfunc)(const CONF_MODULE *);

c_fn static inline void sk_CONF_MODULE_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_CONF_MODULE_freefunc freefunc = (sk_CONF_MODULE_freefunc)freefunc_arg;
  freefunc((CONF_MODULE *)ptr);
}

c_fn static inline void * sk_CONF_MODULE_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_CONF_MODULE_copyfunc copyfunc = (sk_CONF_MODULE_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const CONF_MODULE *)ptr);
}

c_fn static inline int sk_CONF_MODULE_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const CONF_MODULE *const *, const CONF_MODULE *const *) = (int (*)(const CONF_MODULE *const *, const CONF_MODULE *const *))(cmp);
  const CONF_MODULE *const * at = (const CONF_MODULE *const *)a;
  const CONF_MODULE *const * bt = (const CONF_MODULE *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_CONF_MODULE_num(const struct stack_st_CONF_MODULE * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline CONF_MODULE * sk_CONF_MODULE_value(const struct stack_st_CONF_MODULE * sk, int idx) {
  return (CONF_MODULE *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_CONF_MODULE * sk_CONF_MODULE_new(sk_CONF_MODULE_compfunc compare) {
  OPENSSL_STACK * ret = OPENSSL_sk_new((OPENSSL_sk_compfunc)compare);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_CONF_MODULE_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_CONF_MODULE_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_CONF_MODULE_copyfunc_thunk);
  return (struct stack_st_CONF_MODULE *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_CONF_MODULE * sk_CONF_MODULE_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_CONF_MODULE_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_CONF_MODULE_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_CONF_MODULE_copyfunc_thunk);
  return (struct stack_st_CONF_MODULE *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_CONF_MODULE * sk_CONF_MODULE_new_reserve(sk_CONF_MODULE_compfunc compare, int n) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_reserve((OPENSSL_sk_compfunc)compare, n);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_CONF_MODULE_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_CONF_MODULE_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_CONF_MODULE_copyfunc_thunk);
  return (struct stack_st_CONF_MODULE *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_CONF_MODULE_reserve(struct stack_st_CONF_MODULE * sk, int n) {
  return OPENSSL_sk_reserve((OPENSSL_STACK *)sk, n);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_CONF_MODULE_free(struct stack_st_CONF_MODULE * sk) {
  OPENSSL_sk_free((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_CONF_MODULE_zero(struct stack_st_CONF_MODULE * sk) {
  OPENSSL_sk_zero((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline CONF_MODULE * sk_CONF_MODULE_delete(struct stack_st_CONF_MODULE * sk, int i) {
  return (CONF_MODULE *)OPENSSL_sk_delete((OPENSSL_STACK *)sk, i);
}

c_pp "__attribute__((unused))"
c_fn static inline CONF_MODULE * sk_CONF_MODULE_delete_ptr(struct stack_st_CONF_MODULE * sk, CONF_MODULE * ptr) {
  return (CONF_MODULE *)OPENSSL_sk_delete_ptr((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_CONF_MODULE_push(struct stack_st_CONF_MODULE * sk, CONF_MODULE * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_CONF_MODULE_unshift(struct stack_st_CONF_MODULE * sk, CONF_MODULE * ptr) {
  return OPENSSL_sk_unshift((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline CONF_MODULE * sk_CONF_MODULE_pop(struct stack_st_CONF_MODULE * sk) {
  return (CONF_MODULE *)OPENSSL_sk_pop((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline CONF_MODULE * sk_CONF_MODULE_shift(struct stack_st_CONF_MODULE * sk) {
  return (CONF_MODULE *)OPENSSL_sk_shift((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_CONF_MODULE_pop_free(struct stack_st_CONF_MODULE * sk, sk_CONF_MODULE_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_CONF_MODULE_freefunc_thunk;
  sk = (struct stack_st_CONF_MODULE *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_CONF_MODULE_insert(struct stack_st_CONF_MODULE * sk, CONF_MODULE * ptr, int idx) {
  return OPENSSL_sk_insert((OPENSSL_STACK *)sk, (const void *)ptr, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline CONF_MODULE * sk_CONF_MODULE_set(struct stack_st_CONF_MODULE * sk, int idx, CONF_MODULE * ptr) {
  return (CONF_MODULE *)OPENSSL_sk_set((OPENSSL_STACK *)sk, idx, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_CONF_MODULE_find(const struct stack_st_CONF_MODULE * sk, CONF_MODULE * ptr) {
  return OPENSSL_sk_find((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_CONF_MODULE_find_ex(const struct stack_st_CONF_MODULE * sk, CONF_MODULE * ptr) {
  return OPENSSL_sk_find_ex((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_CONF_MODULE_find_all(const struct stack_st_CONF_MODULE * sk, CONF_MODULE * ptr, int * pnum) {
  return OPENSSL_sk_find_all((const OPENSSL_STACK *)sk, (const void *)ptr, pnum);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_CONF_MODULE_sort(struct stack_st_CONF_MODULE * sk) {
  OPENSSL_sk_sort((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_CONF_MODULE_is_sorted(const struct stack_st_CONF_MODULE * sk) {
  return OPENSSL_sk_is_sorted((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_CONF_MODULE * sk_CONF_MODULE_dup(const struct stack_st_CONF_MODULE * sk) {
  OPENSSL_STACK * ret = OPENSSL_sk_dup((const OPENSSL_STACK *)sk);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_CONF_MODULE_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_CONF_MODULE_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_CONF_MODULE_copyfunc_thunk);
  return (struct stack_st_CONF_MODULE *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_CONF_MODULE * sk_CONF_MODULE_deep_copy(const struct stack_st_CONF_MODULE * sk, sk_CONF_MODULE_copyfunc copyfunc, sk_CONF_MODULE_freefunc freefunc) {
  OPENSSL_STACK * ret = OPENSSL_sk_deep_copy((const OPENSSL_STACK *)sk, (OPENSSL_sk_copyfunc)copyfunc, (OPENSSL_sk_freefunc)freefunc);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_CONF_MODULE_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_CONF_MODULE_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_CONF_MODULE_copyfunc_thunk);
  return (struct stack_st_CONF_MODULE *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline sk_CONF_MODULE_compfunc sk_CONF_MODULE_set_cmp_func(struct stack_st_CONF_MODULE * sk, sk_CONF_MODULE_compfunc compare) {
  return (sk_CONF_MODULE_compfunc)OPENSSL_sk_set_cmp_func((OPENSSL_STACK *)sk, (OPENSSL_sk_compfunc)compare);
}

c_fwd struct stack_st_CONF_IMODULE;

c_typedef int (*sk_CONF_IMODULE_compfunc)(const CONF_IMODULE *const *, const CONF_IMODULE *const *);

c_typedef void (*sk_CONF_IMODULE_freefunc)(CONF_IMODULE *);

c_typedef CONF_IMODULE * (*sk_CONF_IMODULE_copyfunc)(const CONF_IMODULE *);

c_fn static inline void sk_CONF_IMODULE_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_CONF_IMODULE_freefunc freefunc = (sk_CONF_IMODULE_freefunc)freefunc_arg;
  freefunc((CONF_IMODULE *)ptr);
}

c_fn static inline void * sk_CONF_IMODULE_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_CONF_IMODULE_copyfunc copyfunc = (sk_CONF_IMODULE_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const CONF_IMODULE *)ptr);
}

c_fn static inline int sk_CONF_IMODULE_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const CONF_IMODULE *const *, const CONF_IMODULE *const *) = (int (*)(const CONF_IMODULE *const *, const CONF_IMODULE *const *))(cmp);
  const CONF_IMODULE *const * at = (const CONF_IMODULE *const *)a;
  const CONF_IMODULE *const * bt = (const CONF_IMODULE *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_CONF_IMODULE_num(const struct stack_st_CONF_IMODULE * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline CONF_IMODULE * sk_CONF_IMODULE_value(const struct stack_st_CONF_IMODULE * sk, int idx) {
  return (CONF_IMODULE *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_CONF_IMODULE * sk_CONF_IMODULE_new(sk_CONF_IMODULE_compfunc compare) {
  OPENSSL_STACK * ret = OPENSSL_sk_new((OPENSSL_sk_compfunc)compare);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_CONF_IMODULE_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_CONF_IMODULE_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_CONF_IMODULE_copyfunc_thunk);
  return (struct stack_st_CONF_IMODULE *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_CONF_IMODULE * sk_CONF_IMODULE_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_CONF_IMODULE_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_CONF_IMODULE_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_CONF_IMODULE_copyfunc_thunk);
  return (struct stack_st_CONF_IMODULE *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_CONF_IMODULE * sk_CONF_IMODULE_new_reserve(sk_CONF_IMODULE_compfunc compare, int n) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_reserve((OPENSSL_sk_compfunc)compare, n);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_CONF_IMODULE_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_CONF_IMODULE_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_CONF_IMODULE_copyfunc_thunk);
  return (struct stack_st_CONF_IMODULE *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_CONF_IMODULE_reserve(struct stack_st_CONF_IMODULE * sk, int n) {
  return OPENSSL_sk_reserve((OPENSSL_STACK *)sk, n);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_CONF_IMODULE_free(struct stack_st_CONF_IMODULE * sk) {
  OPENSSL_sk_free((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_CONF_IMODULE_zero(struct stack_st_CONF_IMODULE * sk) {
  OPENSSL_sk_zero((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline CONF_IMODULE * sk_CONF_IMODULE_delete(struct stack_st_CONF_IMODULE * sk, int i) {
  return (CONF_IMODULE *)OPENSSL_sk_delete((OPENSSL_STACK *)sk, i);
}

c_pp "__attribute__((unused))"
c_fn static inline CONF_IMODULE * sk_CONF_IMODULE_delete_ptr(struct stack_st_CONF_IMODULE * sk, CONF_IMODULE * ptr) {
  return (CONF_IMODULE *)OPENSSL_sk_delete_ptr((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_CONF_IMODULE_push(struct stack_st_CONF_IMODULE * sk, CONF_IMODULE * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_CONF_IMODULE_unshift(struct stack_st_CONF_IMODULE * sk, CONF_IMODULE * ptr) {
  return OPENSSL_sk_unshift((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline CONF_IMODULE * sk_CONF_IMODULE_pop(struct stack_st_CONF_IMODULE * sk) {
  return (CONF_IMODULE *)OPENSSL_sk_pop((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline CONF_IMODULE * sk_CONF_IMODULE_shift(struct stack_st_CONF_IMODULE * sk) {
  return (CONF_IMODULE *)OPENSSL_sk_shift((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_CONF_IMODULE_pop_free(struct stack_st_CONF_IMODULE * sk, sk_CONF_IMODULE_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_CONF_IMODULE_freefunc_thunk;
  sk = (struct stack_st_CONF_IMODULE *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_CONF_IMODULE_insert(struct stack_st_CONF_IMODULE * sk, CONF_IMODULE * ptr, int idx) {
  return OPENSSL_sk_insert((OPENSSL_STACK *)sk, (const void *)ptr, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline CONF_IMODULE * sk_CONF_IMODULE_set(struct stack_st_CONF_IMODULE * sk, int idx, CONF_IMODULE * ptr) {
  return (CONF_IMODULE *)OPENSSL_sk_set((OPENSSL_STACK *)sk, idx, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_CONF_IMODULE_find(const struct stack_st_CONF_IMODULE * sk, CONF_IMODULE * ptr) {
  return OPENSSL_sk_find((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_CONF_IMODULE_find_ex(const struct stack_st_CONF_IMODULE * sk, CONF_IMODULE * ptr) {
  return OPENSSL_sk_find_ex((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_CONF_IMODULE_find_all(const struct stack_st_CONF_IMODULE * sk, CONF_IMODULE * ptr, int * pnum) {
  return OPENSSL_sk_find_all((const OPENSSL_STACK *)sk, (const void *)ptr, pnum);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_CONF_IMODULE_sort(struct stack_st_CONF_IMODULE * sk) {
  OPENSSL_sk_sort((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_CONF_IMODULE_is_sorted(const struct stack_st_CONF_IMODULE * sk) {
  return OPENSSL_sk_is_sorted((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_CONF_IMODULE * sk_CONF_IMODULE_dup(const struct stack_st_CONF_IMODULE * sk) {
  OPENSSL_STACK * ret = OPENSSL_sk_dup((const OPENSSL_STACK *)sk);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_CONF_IMODULE_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_CONF_IMODULE_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_CONF_IMODULE_copyfunc_thunk);
  return (struct stack_st_CONF_IMODULE *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_CONF_IMODULE * sk_CONF_IMODULE_deep_copy(const struct stack_st_CONF_IMODULE * sk, sk_CONF_IMODULE_copyfunc copyfunc, sk_CONF_IMODULE_freefunc freefunc) {
  OPENSSL_STACK * ret = OPENSSL_sk_deep_copy((const OPENSSL_STACK *)sk, (OPENSSL_sk_copyfunc)copyfunc, (OPENSSL_sk_freefunc)freefunc);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_CONF_IMODULE_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_CONF_IMODULE_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_CONF_IMODULE_copyfunc_thunk);
  return (struct stack_st_CONF_IMODULE *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline sk_CONF_IMODULE_compfunc sk_CONF_IMODULE_set_cmp_func(struct stack_st_CONF_IMODULE * sk, sk_CONF_IMODULE_compfunc compare) {
  return (sk_CONF_IMODULE_compfunc)OPENSSL_sk_set_cmp_func((OPENSSL_STACK *)sk, (OPENSSL_sk_compfunc)compare);
}

c_global static CRYPTO_ONCE init_module_list_lock = 0;

c_global static CRYPTO_RCU_LOCK * module_list_lock = ((void *)0);

c_global static struct stack_st_CONF_MODULE * supported_modules = ((void *)0);

c_global static struct stack_st_CONF_IMODULE * initialized_modules = ((void *)0);

c_global static CRYPTO_ONCE load_builtin_modules = 0;

c_proto static void module_free(CONF_MODULE * md);

c_proto static void module_finish(CONF_IMODULE * imod);

c_proto static int module_run(const CONF * cnf, const char * name, const char * value, unsigned long flags);

c_proto static CONF_MODULE * module_add(DSO * dso, const char * name, conf_init_func * ifunc, conf_finish_func * ffunc);

c_proto static CONF_MODULE * module_find(const char * name);

c_proto static int module_init(CONF_MODULE * pmod, const char * name, const char * value, const CONF * cnf);

c_proto static CONF_MODULE * module_load_dso(const CONF * cnf, const char * name, const char * value);

c_proto static int conf_modules_finish_int(void);

c_fn static void module_lists_free(void) {
  ossl_rcu_lock_free(module_list_lock);
  module_list_lock = ((void *)0);
  sk_CONF_MODULE_free(supported_modules);
  supported_modules = ((void *)0);
  sk_CONF_IMODULE_free(initialized_modules);
  initialized_modules = ((void *)0);
}

c_proto static int do_init_module_list_lock(void);

c_global static int do_init_module_list_lock_ossl_ret_ = 0;

c_fn static void do_init_module_list_lock_ossl_(void) {
  do_init_module_list_lock_ossl_ret_ = do_init_module_list_lock();
}

c_fn static int do_init_module_list_lock(void) {
  module_list_lock = ossl_rcu_lock_new(1, ((void *)0));
  if (module_list_lock == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/conf/conf_mod.c", 68, __func__), ERR_set_error)((14), ((15 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static int conf_diagnostics(const CONF * cnf) {
  int status;
  long result = 0;
  ERR_set_mark();
  status = NCONF_get_number_e(cnf, ((void *)0), "config_diagnostics", &result);
  ERR_pop_to_mark();
  if (status > 0) {
    OSSL_LIB_CTX_set_conf_diagnostics(cnf->libctx, result > 0);
    return result > 0;
  }
  return OSSL_LIB_CTX_get_conf_diagnostics(cnf->libctx);
}

c_fn int CONF_modules_load(const CONF * cnf, const char * appname, unsigned long flags) {
  struct stack_st_CONF_VALUE * values;
  CONF_VALUE * vl;
  char * vsection = ((void *)0);
  int ret;
  int i;
  if (!cnf)
    return 1;
  if (conf_diagnostics(cnf))
    flags &= ~(1 | 2 | 4 | 16);
  ERR_set_mark();
  if (appname)
    vsection = NCONF_get_string(cnf, ((void *)0), appname);
  if (!appname || (!vsection && (flags & 32)))
    vsection = NCONF_get_string(cnf, ((void *)0), "openssl_conf");
  if (!vsection) {
    ERR_pop_to_mark();
    return 1;
  }
  ((void)0);
  values = NCONF_get_section(cnf, vsection);
  if (values == ((void *)0)) {
    if (!(flags & 4)) {
      ERR_clear_last_mark();
      (ERR_new(), ERR_set_debug("crypto/conf/conf_mod.c", 127, __func__), ERR_set_error)(14, 124, "openssl_conf=%s", vsection);
    } else {
      ERR_pop_to_mark();
    }
    return 0;
  }
  ERR_pop_to_mark();
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(values)); i++) {
    vl = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(values), (i)));
    ERR_set_mark();
    ret = module_run(cnf, vl->name, vl->value, flags);
    ((void)0);
    if (ret <= 0)
      if (!(flags & 1)) {
        ERR_clear_last_mark();
        return ret;
      }
    ERR_pop_to_mark();
  }
  return 1;
}

c_fn int CONF_modules_load_file_ex(OSSL_LIB_CTX * libctx, const char * filename, const char * appname, unsigned long flags) {
  char * file = ((void *)0);
  CONF * conf = ((void *)0);
  int ret = 0;
  int diagnostics = OSSL_LIB_CTX_get_conf_diagnostics(libctx);
  ERR_set_mark();
  if (filename == ((void *)0)) {
    file = CONF_get1_default_config_file();
    if (file == ((void *)0))
      goto err;
    if (*file == '\x00') {
      ret = 1;
      goto err;
    }
  } else {
    file = (char *)filename;
  }
  conf = NCONF_new_ex(libctx, ((void *)0));
  if (conf == ((void *)0))
    goto err;
  if (NCONF_load(conf, file, ((void *)0)) <= 0) {
    if ((flags & 16) && (ERR_GET_REASON(ERR_peek_last_error()) == 114)) {
      ret = 1;
    }
    goto err;
  }
  ret = CONF_modules_load(conf, appname, flags);
  diagnostics = OSSL_LIB_CTX_get_conf_diagnostics(libctx);
  err:
  if (filename == ((void *)0))
    CRYPTO_free(file, "crypto/conf/conf_mod.c", 193);
  NCONF_free(conf);
  if ((flags & 2) != 0 && !diagnostics)
    ret = 1;
  if (ret > 0)
    ERR_pop_to_mark();
  else
    ERR_clear_last_mark();
  return ret;
}

c_fn int CONF_modules_load_file(const char * filename, const char * appname, unsigned long flags) {
  return CONF_modules_load_file_ex(((void *)0), filename, appname, flags);
}

c_proto static int do_load_builtin_modules(void);

c_global static int do_load_builtin_modules_ossl_ret_ = 0;

c_fn static void do_load_builtin_modules_ossl_(void) {
  do_load_builtin_modules_ossl_ret_ = do_load_builtin_modules();
}

c_fn static int do_load_builtin_modules(void) {
  OPENSSL_load_builtin_modules();
  return 1;
}

c_fn static int module_run(const CONF * cnf, const char * name, const char * value, unsigned long flags) {
  CONF_MODULE * md;
  int ret;
  if (!(CRYPTO_THREAD_run_once(&load_builtin_modules, do_load_builtin_modules_ossl_) ? do_load_builtin_modules_ossl_ret_ : 0))
    return -1;
  md = module_find(name);
  if (!md && !(flags & 8))
    md = module_load_dso(cnf, name, value);
  if (!md) {
    if (!(flags & 4)) {
      (ERR_new(), ERR_set_debug("crypto/conf/conf_mod.c", 236, __func__), ERR_set_error)(14, 113, "module=%s", name);
    }
    return -1;
  }
  ret = module_init(md, name, value, cnf);
  if (ret <= 0) {
    if (!(flags & 4))
      (ERR_new(), ERR_set_debug("crypto/conf/conf_mod.c", 246, __func__), ERR_set_error)(14, 109, "module=%s, value=%s retcode=%-8d", name, value, ret);
  }
  return ret;
}

c_fn static CONF_MODULE * module_load_dso(const CONF * cnf, const char * name, const char * value) {
  DSO * dso = ((void *)0);
  conf_init_func * ifunc;
  conf_finish_func * ffunc;
  const char * path = ((void *)0);
  int errcode = 0;
  CONF_MODULE * md;
  path = _CONF_get_string(cnf, value, "path");
  if (path == ((void *)0)) {
    path = name;
  }
  dso = DSO_load(((void *)0), path, ((void *)0), 0);
  if (dso == ((void *)0)) {
    errcode = 110;
    goto err;
  }
  ifunc = (conf_init_func *)DSO_bind_func(dso, "OPENSSL_init");
  if (ifunc == ((void *)0)) {
    errcode = 112;
    goto err;
  }
  ffunc = (conf_finish_func *)DSO_bind_func(dso, "OPENSSL_finish");
  md = module_add(dso, name, ifunc, ffunc);
  if (md == ((void *)0))
    goto err;
  return md;
  err:
  DSO_free(dso);
  (ERR_new(), ERR_set_debug("crypto/conf/conf_mod.c", 291, __func__), ERR_set_error)(14, errcode, "module=%s, path=%s", name, path);
  return ((void *)0);
}

c_fn static CONF_MODULE * module_add(DSO * dso, const char * name, conf_init_func * ifunc, conf_finish_func * ffunc) {
  CONF_MODULE * tmod = ((void *)0);
  struct stack_st_CONF_MODULE * old_modules;
  struct stack_st_CONF_MODULE * new_modules;
  if (!(CRYPTO_THREAD_run_once(&init_module_list_lock, do_init_module_list_lock_ossl_) ? do_init_module_list_lock_ossl_ret_ : 0))
    return ((void *)0);
  ossl_rcu_write_lock(module_list_lock);
  old_modules = ossl_rcu_uptr_deref((void * *)&supported_modules);
  if (old_modules == ((void *)0))
    new_modules = sk_CONF_MODULE_new_null();
  else
    new_modules = sk_CONF_MODULE_dup(old_modules);
  if (new_modules == ((void *)0))
    goto err;
  if ((tmod = CRYPTO_zalloc((sizeof((*tmod))), "crypto/conf/conf_mod.c", 318)) == ((void *)0))
    goto err;
  tmod->dso = dso;
  tmod->name = CRYPTO_strdup(name, "crypto/conf/conf_mod.c", 322);
  tmod->init = ifunc;
  tmod->finish = ffunc;
  if (tmod->name == ((void *)0))
    goto err;
  if (!sk_CONF_MODULE_push(new_modules, tmod))
    goto err;
  ossl_rcu_assign_uptr((void * *)&supported_modules, (void * *)&new_modules);
  ossl_rcu_write_unlock(module_list_lock);
  ossl_synchronize_rcu(module_list_lock);
  sk_CONF_MODULE_free(old_modules);
  return tmod;
  err:
  ossl_rcu_write_unlock(module_list_lock);
  if (tmod != ((void *)0)) {
    CRYPTO_free(tmod->name, "crypto/conf/conf_mod.c", 341);
    CRYPTO_free(tmod, "crypto/conf/conf_mod.c", 342);
  }
  sk_CONF_MODULE_free(new_modules);
  return ((void *)0);
}

c_fn static CONF_MODULE * module_find(const char * name) {
  CONF_MODULE * tmod;
  int i;
  size_t nchar;
  const char * p;
  struct stack_st_CONF_MODULE * mods;
  p = strrchr(name, '.');
  if (p)
    nchar = p - name;
  else
    nchar = strlen(name);
  if (!(CRYPTO_THREAD_run_once(&init_module_list_lock, do_init_module_list_lock_ossl_) ? do_init_module_list_lock_ossl_ret_ : 0))
    return ((void *)0);
  if (!ossl_rcu_read_lock(module_list_lock))
    return ((void *)0);
  mods = ossl_rcu_uptr_deref((void * *)&supported_modules);
  for (i = 0; i < sk_CONF_MODULE_num(mods); i++) {
    tmod = sk_CONF_MODULE_value(mods, i);
    if (strncmp(tmod->name, name, nchar) == 0) {
      ossl_rcu_read_unlock(module_list_lock);
      return tmod;
    }
  }
  ossl_rcu_read_unlock(module_list_lock);
  return ((void *)0);
}

c_fn static int module_init(CONF_MODULE * pmod, const char * name, const char * value, const CONF * cnf) {
  int ret = 1;
  int init_called = 0;
  CONF_IMODULE * imod = ((void *)0);
  struct stack_st_CONF_IMODULE * old_modules;
  struct stack_st_CONF_IMODULE * new_modules;
  imod = CRYPTO_malloc((sizeof((*imod))), "crypto/conf/conf_mod.c", 400);
  if (imod == ((void *)0))
    goto err;
  imod->pmod = pmod;
  imod->name = CRYPTO_strdup(name, "crypto/conf/conf_mod.c", 405);
  imod->value = CRYPTO_strdup(value, "crypto/conf/conf_mod.c", 406);
  imod->usr_data = ((void *)0);
  imod->libctx = ((void *)0);
  if (!imod->name || !imod->value)
    goto memerr;
  if (pmod->init) {
    ret = pmod->init(imod, cnf);
    init_called = 1;
    if (ret <= 0)
      goto err;
  }
  if (!(CRYPTO_THREAD_run_once(&init_module_list_lock, do_init_module_list_lock_ossl_) ? do_init_module_list_lock_ossl_ret_ : 0))
    goto err;
  ossl_rcu_write_lock(module_list_lock);
  old_modules = ossl_rcu_uptr_deref((void * *)&initialized_modules);
  if (old_modules == ((void *)0))
    new_modules = sk_CONF_IMODULE_new_null();
  else
    new_modules = sk_CONF_IMODULE_dup(old_modules);
  if (new_modules == ((void *)0)) {
    ossl_rcu_write_unlock(module_list_lock);
    (ERR_new(), ERR_set_debug("crypto/conf/conf_mod.c", 436, __func__), ERR_set_error)((14), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (!sk_CONF_IMODULE_push(new_modules, imod)) {
    ossl_rcu_write_unlock(module_list_lock);
    sk_CONF_IMODULE_free(new_modules);
    (ERR_new(), ERR_set_debug("crypto/conf/conf_mod.c", 443, __func__), ERR_set_error)((14), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  pmod->links++;
  ossl_rcu_assign_uptr((void * *)&initialized_modules, (void * *)&new_modules);
  ossl_rcu_write_unlock(module_list_lock);
  ossl_synchronize_rcu(module_list_lock);
  sk_CONF_IMODULE_free(old_modules);
  return ret;
  err:
  if (pmod->finish && init_called)
    pmod->finish(imod);
  memerr:
  if (imod) {
    CRYPTO_free(imod->name, "crypto/conf/conf_mod.c", 463);
    CRYPTO_free(imod->value, "crypto/conf/conf_mod.c", 464);
    CRYPTO_free(imod, "crypto/conf/conf_mod.c", 465);
  }
  return -1;
}

c_fn void CONF_modules_unload(int all) {
  int i;
  CONF_MODULE * md;
  struct stack_st_CONF_MODULE * old_modules;
  struct stack_st_CONF_MODULE * new_modules;
  struct stack_st_CONF_MODULE * to_delete;
  if (!conf_modules_finish_int())
    return;
  ossl_rcu_write_lock(module_list_lock);
  old_modules = ossl_rcu_uptr_deref((void * *)&supported_modules);
  new_modules = sk_CONF_MODULE_dup(old_modules);
  if (new_modules == ((void *)0)) {
    ossl_rcu_write_unlock(module_list_lock);
    return;
  }
  to_delete = sk_CONF_MODULE_new_null();
  for (i = sk_CONF_MODULE_num(new_modules) - 1; i >= 0; i.-) {
    md = sk_CONF_MODULE_value(new_modules, i);
    if (((md->links > 0) || !md->dso) && !all)
      continue;
    (void)sk_CONF_MODULE_delete(new_modules, i);
    sk_CONF_MODULE_push(to_delete, md);
  }
  if (sk_CONF_MODULE_num(new_modules) == 0) {
    sk_CONF_MODULE_free(new_modules);
    new_modules = ((void *)0);
  }
  ossl_rcu_assign_uptr((void * *)&supported_modules, (void * *)&new_modules);
  ossl_rcu_write_unlock(module_list_lock);
  ossl_synchronize_rcu(module_list_lock);
  sk_CONF_MODULE_free(old_modules);
  sk_CONF_MODULE_pop_free(to_delete, module_free);
}

c_fn static void module_free(CONF_MODULE * md) {
  DSO_free(md->dso);
  CRYPTO_free(md->name, "crypto/conf/conf_mod.c", 527);
  CRYPTO_free(md, "crypto/conf/conf_mod.c", 528);
}

c_fn static int conf_modules_finish_int(void) {
  CONF_IMODULE * imod;
  struct stack_st_CONF_IMODULE * old_modules;
  struct stack_st_CONF_IMODULE * new_modules = ((void *)0);
  if (!(CRYPTO_THREAD_run_once(&init_module_list_lock, do_init_module_list_lock_ossl_) ? do_init_module_list_lock_ossl_ret_ : 0))
    return 0;
  if (module_list_lock == ((void *)0))
    return 0;
  ossl_rcu_write_lock(module_list_lock);
  old_modules = ossl_rcu_uptr_deref((void * *)&initialized_modules);
  ossl_rcu_assign_uptr((void * *)&initialized_modules, (void * *)&new_modules);
  ossl_rcu_write_unlock(module_list_lock);
  ossl_synchronize_rcu(module_list_lock);
  while (sk_CONF_IMODULE_num(old_modules) > 0) {
    imod = sk_CONF_IMODULE_pop(old_modules);
    module_finish(imod);
  }
  sk_CONF_IMODULE_free(old_modules);
  return 1;
}

c_fn void CONF_modules_finish(void) {
  conf_modules_finish_int();
}

c_fn static void module_finish(CONF_IMODULE * imod) {
  if (!imod)
    return;
  if (imod->pmod->finish)
    imod->pmod->finish(imod);
  imod->pmod->links.-;
  CRYPTO_free(imod->name, "crypto/conf/conf_mod.c", 575);
  CRYPTO_free(imod->value, "crypto/conf/conf_mod.c", 576);
  CRYPTO_free(imod, "crypto/conf/conf_mod.c", 577);
}

c_fn int CONF_module_add(const char * name, conf_init_func * ifunc, conf_finish_func * ffunc) {
  if (module_add(((void *)0), name, ifunc, ffunc))
    return 1;
  else
    return 0;
}

c_fn void ossl_config_modules_free(void) {
  CONF_modules_unload(1);
  module_lists_free();
}

c_fn const char * CONF_imodule_get_name(const CONF_IMODULE * md) {
  return md->name;
}

c_fn const char * CONF_imodule_get_value(const CONF_IMODULE * md) {
  return md->value;
}

c_fn void * CONF_imodule_get_usr_data(const CONF_IMODULE * md) {
  return md->usr_data;
}

c_fn void CONF_imodule_set_usr_data(CONF_IMODULE * md, void * usr_data) {
  md->usr_data = usr_data;
}

c_fn CONF_MODULE * CONF_imodule_get_module(const CONF_IMODULE * md) {
  return md->pmod;
}

c_fn unsigned long CONF_imodule_get_flags(const CONF_IMODULE * md) {
  return md->flags;
}

c_fn void CONF_imodule_set_flags(CONF_IMODULE * md, unsigned long flags) {
  md->flags = flags;
}

c_fn void * CONF_module_get_usr_data(CONF_MODULE * pmod) {
  return pmod->usr_data;
}

c_fn void CONF_module_set_usr_data(CONF_MODULE * pmod, void * usr_data) {
  pmod->usr_data = usr_data;
}

c_fn char * CONF_get1_default_config_file(void) {
  const char * t;
  char * file;
  char * sep = "";
  if ((file = ossl_safe_getenv("OPENSSL_CONF")) != ((void *)0))
    return CRYPTO_strdup(file, "crypto/conf/conf_mod.c", 651);
  t = X509_get_default_cert_area();
  if (t == ((void *)0))
    return CRYPTO_strdup("", "crypto/conf/conf_mod.c", 664);
  sep = "/";
  if (ossl_asprintf(&file, "%s%s%s", t, sep, "openssl.cnf") < 0)
    return ((void *)0);
  return file;
}

c_fn int CONF_parse_list(const char * list_, int sep, int nospc, int (*list_cb)(const char *, int, void *), void * arg) {
  int ret;
  const char * lstart;
  const char * tmpend;
  const char * p;
  if (list_ == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/conf/conf_mod.c", 690, __func__), ERR_set_error)((14), (115), ((void *)0));
    return 0;
  }
  if ((unsigned char)sep == '\x00') {
    (ERR_new(), ERR_set_debug("crypto/conf/conf_mod.c", 695, __func__), ERR_set_error)((14), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  lstart = list_;
  for (; ; ) {
    if (nospc) {
      while (*lstart && ((*__ctype_b_loc())[(int)(((unsigned char)*lstart))] & (unsigned short)_ISspace))
        lstart++;
    }
    p = strchr(lstart, sep);
    if (p == lstart || *lstart == '\x00')
      ret = list_cb(((void *)0), 0, arg);
    else {
      if (p)
        tmpend = p - 1;
      else
        tmpend = lstart + strlen(lstart) - 1;
      if (nospc) {
        while (((*__ctype_b_loc())[(int)(((unsigned char)*tmpend))] & (unsigned short)_ISspace))
          tmpend.-;
      }
      ret = list_cb(lstart, (int)(tmpend - lstart + 1), arg);
    }
    if (ret <= 0)
      return ret;
    if (p == ((void *)0))
      return 1;
    lstart = p + 1;
  }
}

c_fn int ossl_conf_parse_bool(const char * value, int * result) {
  if (value == ((void *)0))
    return 0;
  if (strcmp(value, "1") == 0 || strcmp(value, "yes") == 0 || strcmp(value, "YES") == 0 || strcmp(value, "true") == 0 || strcmp(value, "TRUE") == 0 || strcmp(value, "on") == 0 || strcmp(value, "ON") == 0) {
    *result = 1;
    return 1;
  }
  if (strcmp(value, "0") == 0 || strcmp(value, "no") == 0 || strcmp(value, "NO") == 0 || strcmp(value, "false") == 0 || strcmp(value, "FALSE") == 0 || strcmp(value, "off") == 0 || strcmp(value, "OFF") == 0) {
    *result = 0;
    return 1;
  }
  return 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoConf.ConfMod
