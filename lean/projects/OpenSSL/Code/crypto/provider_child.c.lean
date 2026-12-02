import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.ProviderChild

open C99

c_tu_begin sourceTU "crypto/provider_child.c"


c_typedef unsigned long size_t;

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

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_core_handle_st;

c_typedef struct ossl_core_handle_st OSSL_CORE_HANDLE;

c_fwd struct openssl_core_ctx_st;

c_typedef struct openssl_core_ctx_st OPENSSL_CORE_CTX;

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

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef_fn OPENSSL_CORE_CTX * OSSL_FUNC_core_get_libctx_fn(const OSSL_CORE_HANDLE *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_core_get_libctx_fn * OSSL_FUNC_core_get_libctx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_core_get_libctx_fn *)opf->function;
}

c_typedef int (*c2lean_fp_2)(const OSSL_CORE_HANDLE *, void *);

c_typedef int (*c2lean_fp_3)(const char *, void *);

c_typedef_fn int OSSL_FUNC_provider_register_child_cb_fn(const OSSL_CORE_HANDLE *, c2lean_fp_2, c2lean_fp_2, c2lean_fp_3, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_provider_register_child_cb_fn * OSSL_FUNC_provider_register_child_cb(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_provider_register_child_cb_fn *)opf->function;
}

c_typedef_fn void OSSL_FUNC_provider_deregister_child_cb_fn(const OSSL_CORE_HANDLE *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_provider_deregister_child_cb_fn * OSSL_FUNC_provider_deregister_child_cb(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_provider_deregister_child_cb_fn *)opf->function;
}

c_typedef_fn const char * OSSL_FUNC_provider_name_fn(const OSSL_CORE_HANDLE *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_provider_name_fn * OSSL_FUNC_provider_name(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_provider_name_fn *)opf->function;
}

c_typedef_fn void * OSSL_FUNC_provider_get0_provider_ctx_fn(const OSSL_CORE_HANDLE *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_provider_get0_provider_ctx_fn * OSSL_FUNC_provider_get0_provider_ctx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_provider_get0_provider_ctx_fn *)opf->function;
}

c_typedef_fn const OSSL_DISPATCH * OSSL_FUNC_provider_get0_dispatch_fn(const OSSL_CORE_HANDLE *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_provider_get0_dispatch_fn * OSSL_FUNC_provider_get0_dispatch(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_provider_get0_dispatch_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_provider_up_ref_fn(const OSSL_CORE_HANDLE *, int);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_provider_up_ref_fn * OSSL_FUNC_provider_up_ref(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_provider_up_ref_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_provider_free_fn(const OSSL_CORE_HANDLE *, int);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_provider_free_fn * OSSL_FUNC_provider_free(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_provider_free_fn *)opf->function;
}

c_proto OSSL_PROVIDER * ossl_provider_find(OSSL_LIB_CTX * libctx, const char * name, int noconfig);

c_proto OSSL_PROVIDER * ossl_provider_new(OSSL_LIB_CTX * libctx, const char * name, OSSL_provider_init_fn * init_function, OSSL_PARAM * params, int noconfig);

c_proto void ossl_provider_free(OSSL_PROVIDER * prov);

c_proto int ossl_provider_is_child(const OSSL_PROVIDER * prov);

c_proto int ossl_provider_set_child(OSSL_PROVIDER * prov, const OSSL_CORE_HANDLE * handle);

c_proto const OSSL_CORE_HANDLE * ossl_provider_get_parent(OSSL_PROVIDER * prov);

c_proto int ossl_provider_activate(OSSL_PROVIDER * prov, int upcalls, int aschild);

c_proto int ossl_provider_deactivate(OSSL_PROVIDER * prov, int removechildren);

c_proto int ossl_provider_add_to_store(OSSL_PROVIDER * prov, OSSL_PROVIDER * * actualprov, int retain_fallbacks);

c_proto OSSL_LIB_CTX * ossl_provider_libctx(const OSSL_PROVIDER * prov);

c_proto void * ossl_lib_ctx_get_data(OSSL_LIB_CTX * arg0, int arg1);

c_proto int evp_set_default_properties_int(OSSL_LIB_CTX * libctx, const char * propq, int loadconfig, int mirrored);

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

c_struct child_prov_globals {
  const OSSL_CORE_HANDLE * handle;
  const OSSL_CORE_HANDLE * curr_prov;
  CRYPTO_RWLOCK * lock;
  OSSL_FUNC_core_get_libctx_fn * c_get_libctx;
  OSSL_FUNC_provider_register_child_cb_fn * c_provider_register_child_cb;
  OSSL_FUNC_provider_deregister_child_cb_fn * c_provider_deregister_child_cb;
  OSSL_FUNC_provider_name_fn * c_prov_name;
  OSSL_FUNC_provider_get0_provider_ctx_fn * c_prov_get0_provider_ctx;
  OSSL_FUNC_provider_get0_dispatch_fn * c_prov_get0_dispatch;
  OSSL_FUNC_provider_up_ref_fn * c_prov_up_ref;
  OSSL_FUNC_provider_free_fn * c_prov_free;
};

c_fn void * ossl_child_prov_ctx_new(OSSL_LIB_CTX * libctx) {
  return CRYPTO_zalloc((sizeof(struct child_prov_globals)), "crypto/provider_child.c", 39);
}

c_fn void ossl_child_prov_ctx_free(void * vgbl) {
  struct child_prov_globals * gbl = vgbl;
  CRYPTO_THREAD_lock_free(gbl->lock);
  CRYPTO_free(gbl, "crypto/provider_child.c", 47);
}

c_proto static int ossl_child_provider_init(const OSSL_CORE_HANDLE * arg0, const OSSL_DISPATCH * arg1, const OSSL_DISPATCH * * arg2, void * * arg3);

c_fn static int ossl_child_provider_init(const OSSL_CORE_HANDLE * handle, const OSSL_DISPATCH * in, const OSSL_DISPATCH * * out, void * * provctx) {
  OSSL_FUNC_core_get_libctx_fn * c_get_libctx = ((void *)0);
  OSSL_LIB_CTX * ctx;
  struct child_prov_globals * gbl;
  for (; in->function_id != 0; in++) {
    switch (in->function_id) {
    case 4:
      c_get_libctx = OSSL_FUNC_core_get_libctx(in);
    break;
    default:
      break;
    }
  }
  if (c_get_libctx == ((void *)0))
    return 0;
  ctx = (OSSL_LIB_CTX *)c_get_libctx(handle);
  gbl = ossl_lib_ctx_get_data(ctx, 18);
  if (gbl == ((void *)0))
    return 0;
  *provctx = gbl->c_prov_get0_provider_ctx(gbl->curr_prov);
  *out = gbl->c_prov_get0_dispatch(gbl->curr_prov);
  return 1;
}

c_fn static int provider_create_child_cb(const OSSL_CORE_HANDLE * prov, void * cbdata) {
  OSSL_LIB_CTX * ctx = cbdata;
  struct child_prov_globals * gbl;
  const char * provname;
  OSSL_PROVIDER * cprov;
  int ret = 0;
  gbl = ossl_lib_ctx_get_data(ctx, 18);
  if (gbl == ((void *)0))
    return 0;
  if (!CRYPTO_THREAD_write_lock(gbl->lock))
    return 0;
  provname = gbl->c_prov_name(prov);
  gbl->curr_prov = prov;
  if ((cprov = ossl_provider_find(ctx, provname, 1)) != ((void *)0)) {
    ossl_provider_free(cprov);
    if (!ossl_provider_activate(cprov, 0, 1))
      goto err;
  } else {
    if ((cprov = ossl_provider_new(ctx, provname, ossl_child_provider_init, ((void *)0), 1)) == ((void *)0))
      goto err;
    if (!ossl_provider_activate(cprov, 0, 0)) {
      ossl_provider_free(cprov);
      goto err;
    }
    if (!ossl_provider_set_child(cprov, prov) || !ossl_provider_add_to_store(cprov, ((void *)0), 0)) {
      ossl_provider_deactivate(cprov, 0);
      ossl_provider_free(cprov);
      goto err;
    }
  }
  ret = 1;
  err:
  CRYPTO_THREAD_unlock(gbl->lock);
  return ret;
}

c_fn static int provider_remove_child_cb(const OSSL_CORE_HANDLE * prov, void * cbdata) {
  OSSL_LIB_CTX * ctx = cbdata;
  struct child_prov_globals * gbl;
  const char * provname;
  OSSL_PROVIDER * cprov;
  gbl = ossl_lib_ctx_get_data(ctx, 18);
  if (gbl == ((void *)0))
    return 0;
  provname = gbl->c_prov_name(prov);
  cprov = ossl_provider_find(ctx, provname, 1);
  if (cprov == ((void *)0))
    return 0;
  ossl_provider_free(cprov);
  if (ossl_provider_is_child(cprov) && !ossl_provider_deactivate(cprov, 1))
    return 0;
  return 1;
}

c_fn static int provider_global_props_cb(const char * props, void * cbdata) {
  OSSL_LIB_CTX * ctx = cbdata;
  return evp_set_default_properties_int(ctx, props, 0, 1);
}

c_fn int ossl_provider_init_as_child(OSSL_LIB_CTX * ctx, const OSSL_CORE_HANDLE * handle, const OSSL_DISPATCH * in) {
  struct child_prov_globals * gbl;
  if (ctx == ((void *)0))
    return 0;
  gbl = ossl_lib_ctx_get_data(ctx, 18);
  if (gbl == ((void *)0))
    return 0;
  gbl->handle = handle;
  for (; in->function_id != 0; in++) {
    switch (in->function_id) {
    case 4:
      gbl->c_get_libctx = OSSL_FUNC_core_get_libctx(in);
    break;
    case 105:
      gbl->c_provider_register_child_cb = OSSL_FUNC_provider_register_child_cb(in);
    break;
    case 106:
      gbl->c_provider_deregister_child_cb = OSSL_FUNC_provider_deregister_child_cb(in);
    break;
    case 107:
      gbl->c_prov_name = OSSL_FUNC_provider_name(in);
    break;
    case 108:
      gbl->c_prov_get0_provider_ctx = OSSL_FUNC_provider_get0_provider_ctx(in);
    break;
    case 109:
      gbl->c_prov_get0_dispatch = OSSL_FUNC_provider_get0_dispatch(in);
    break;
    case 110:
      gbl->c_prov_up_ref = OSSL_FUNC_provider_up_ref(in);
    break;
    case 111:
      gbl->c_prov_free = OSSL_FUNC_provider_free(in);
    break;
    default:
      break;
    }
  }
  if (gbl->c_get_libctx == ((void *)0) || gbl->c_provider_register_child_cb == ((void *)0) || gbl->c_prov_name == ((void *)0) || gbl->c_prov_get0_provider_ctx == ((void *)0) || gbl->c_prov_get0_dispatch == ((void *)0) || gbl->c_prov_up_ref == ((void *)0) || gbl->c_prov_free == ((void *)0))
    return 0;
  gbl->lock = CRYPTO_THREAD_lock_new();
  if (gbl->lock == ((void *)0))
    return 0;
  if (!gbl->c_provider_register_child_cb(gbl->handle, provider_create_child_cb, provider_remove_child_cb, provider_global_props_cb, ctx))
    return 0;
  return 1;
}

c_fn void ossl_provider_deinit_child(OSSL_LIB_CTX * ctx) {
  struct child_prov_globals * gbl = ossl_lib_ctx_get_data(ctx, 18);
  if (gbl == ((void *)0))
    return;
  gbl->c_provider_deregister_child_cb(gbl->handle);
}

c_fn int ossl_provider_up_ref_parent(OSSL_PROVIDER * prov, int activate) {
  struct child_prov_globals * gbl;
  const OSSL_CORE_HANDLE * parent_handle;
  gbl = ossl_lib_ctx_get_data(ossl_provider_libctx(prov), 18);
  if (gbl == ((void *)0))
    return 0;
  parent_handle = ossl_provider_get_parent(prov);
  if (parent_handle == gbl->handle)
    return 1;
  return gbl->c_prov_up_ref(parent_handle, activate);
}

c_fn int ossl_provider_free_parent(OSSL_PROVIDER * prov, int deactivate) {
  struct child_prov_globals * gbl;
  const OSSL_CORE_HANDLE * parent_handle;
  gbl = ossl_lib_ctx_get_data(ossl_provider_libctx(prov), 18);
  if (gbl == ((void *)0))
    return 0;
  parent_handle = ossl_provider_get_parent(prov);
  if (parent_handle == gbl->handle)
    return 1;
  return gbl->c_prov_free(ossl_provider_get_parent(prov), deactivate);
}

c_tu_end sourceTU

end OpenSSL.Crypto.ProviderChild
