import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDso.DsoLib

open C99

c_tu_begin sourceTU "crypto/dso/dso_lib.c"


c_typedef unsigned long size_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_typedef void (*sk_void_freefunc)(void *);

c_typedef void * (*sk_void_copyfunc)(const void *);

c_fn static inline void sk_void_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_void_freefunc freefunc = (sk_void_freefunc)freefunc_arg;
  freefunc((void *)ptr);
}

c_fn static inline void * sk_void_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_void_copyfunc copyfunc = (sk_void_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const void *)ptr);
}

c_fn static inline int sk_void_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const void *const *, const void *const *) = (int (*)(const void *const *, const void *const *))(cmp);
  const void *const * at = (const void *const *)a;
  const void *const * bt = (const void *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_void_sk_type(struct stack_st_void * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef void (*DSO_FUNC_TYPE)(void);

c_fwd struct dso_st;

c_typedef struct dso_st DSO;

c_fwd struct dso_meth_st;

c_typedef struct dso_meth_st DSO_METHOD;

c_typedef char * (*DSO_NAME_CONVERTER_FUNC)(DSO *, const char *);

c_typedef char * (*DSO_MERGER_FUNC)(DSO *, const char *, const char *);

c_proto int DSO_free(DSO * dso);

c_proto long DSO_ctrl(DSO * dso, int cmd, long larg, void * parg);

c_proto int DSO_set_filename(DSO * dso, const char * filename);

c_proto DSO * DSO_load(DSO * dso, const char * filename, DSO_METHOD * meth, int flags);

c_proto DSO_METHOD * DSO_METHOD_openssl(void);

c_proto int DSO_pathbyaddr(void * addr, char * path, int sz);

c_enum memory_order {
  memory_order_relaxed = 0,
  memory_order_consume = 1,
  memory_order_acquire = 2,
  memory_order_release = 3,
  memory_order_acq_rel = 4,
  memory_order_seq_cst = 5
};

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fn static inline _Bool CRYPTO_UP_REF(CRYPTO_REF_COUNT * refcnt, int * ret) {
  *ret = __c11_atomic_fetch_add(&refcnt->val, 1, memory_order_relaxed) + 1;
  return 1;
}

c_fn static inline int CRYPTO_DOWN_REF(CRYPTO_REF_COUNT * refcnt, int * ret) {
  *ret = __c11_atomic_fetch_sub(&refcnt->val, 1, memory_order_release) - 1;
  if (*ret == 0)
    __c11_atomic_thread_fence(memory_order_acquire);
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int CRYPTO_NEW_REF(CRYPTO_REF_COUNT * refcnt, int n) {
  refcnt->val = n;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline void CRYPTO_FREE_REF(CRYPTO_REF_COUNT * refcnt) {
}

c_struct dso_st {
  DSO_METHOD * meth;
  struct stack_st_void * meth_data;
  CRYPTO_REF_COUNT references;
  int flags;
  CRYPTO_EX_DATA ex_data;
  DSO_NAME_CONVERTER_FUNC name_converter;
  DSO_MERGER_FUNC merger;
  char * filename;
  char * loaded_filename;
};

c_struct dso_meth_st {
  const char * name;
  int (*dso_load)(DSO *);
  int (*dso_unload)(DSO *);
  DSO_FUNC_TYPE (*dso_bind_func)(DSO *, const char *);
  long (*dso_ctrl)(DSO *, int, long, void *);
  DSO_NAME_CONVERTER_FUNC dso_name_converter;
  DSO_MERGER_FUNC dso_merger;
  int (*init)(DSO *);
  int (*finish)(DSO *);
  int (*pathbyaddr)(void *, char *, int);
  void * (*globallookup)(const char *);
};

c_fn static DSO * DSO_new_method(DSO_METHOD * meth) {
  DSO * ret;
  ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/dso/dso_lib.c", 17);
  if (ret == ((void *)0))
    return ((void *)0);
  ret->meth_data = ((struct stack_st_void *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_void_cmpfunc_thunk), sk_void_copyfunc_thunk), sk_void_freefunc_thunk));
  if (ret->meth_data == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dso/dso_lib.c", 23, __func__), ERR_set_error)((37), ((15 | (2 << 18L))), ((void *)0));
    CRYPTO_free(ret, "crypto/dso/dso_lib.c", 24);
    return ((void *)0);
  }
  ret->meth = DSO_METHOD_openssl();
  if (!CRYPTO_NEW_REF(&ret->references, 1)) {
    OPENSSL_sk_free(ossl_check_void_sk_type(ret->meth_data));
    CRYPTO_free(ret, "crypto/dso/dso_lib.c", 30);
    return ((void *)0);
  }
  if ((ret->meth->init != ((void *)0)) && !ret->meth->init(ret)) {
    DSO_free(ret);
    ret = ((void *)0);
  }
  return ret;
}

c_fn DSO * DSO_new(void) {
  return DSO_new_method(((void *)0));
}

c_fn int DSO_free(DSO * dso) {
  int i;
  if (dso == ((void *)0))
    return 1;
  if (CRYPTO_DOWN_REF(&dso->references, &i) <= 0)
    return 0;
  ((void)0);
  ;
  if (i > 0)
    return 1;
  ;
  if ((dso->flags & 4) == 0) {
    if ((dso->meth->dso_unload != ((void *)0)) && !dso->meth->dso_unload(dso)) {
      (ERR_new(), ERR_set_debug("crypto/dso/dso_lib.c", 64, __func__), ERR_set_error)((37), (107), ((void *)0));
      return 0;
    }
  }
  if ((dso->meth->finish != ((void *)0)) && !dso->meth->finish(dso)) {
    (ERR_new(), ERR_set_debug("crypto/dso/dso_lib.c", 70, __func__), ERR_set_error)((37), (102), ((void *)0));
    return 0;
  }
  OPENSSL_sk_free(ossl_check_void_sk_type(dso->meth_data));
  CRYPTO_free(dso->filename, "crypto/dso/dso_lib.c", 75);
  CRYPTO_free(dso->loaded_filename, "crypto/dso/dso_lib.c", 76);
  CRYPTO_FREE_REF(&dso->references);
  CRYPTO_free(dso, "crypto/dso/dso_lib.c", 78);
  return 1;
}

c_fn int DSO_flags(DSO * dso) {
  return ((dso == ((void *)0)) ? 0 : dso->flags);
}

c_fn int DSO_up_ref(DSO * dso) {
  int i;
  if (dso == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dso/dso_lib.c", 92, __func__), ERR_set_error)((37), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!CRYPTO_UP_REF(&dso->references, &i))
    return 0;
  ((void)0);
  ;
  ;
  return ((i > 1) ? 1 : 0);
}

c_fn DSO * DSO_load(DSO * dso, const char * filename, DSO_METHOD * meth, int flags) {
  DSO * ret;
  int allocated = 0;
  if (dso == ((void *)0)) {
    ret = DSO_new_method(meth);
    if (ret == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/dso/dso_lib.c", 112, __func__), ERR_set_error)((37), ((37 | (2 << 18L))), ((void *)0));
      goto err;
    }
    allocated = 1;
    if (DSO_ctrl(ret, 2, flags, ((void *)0)) < 0) {
      (ERR_new(), ERR_set_debug("crypto/dso/dso_lib.c", 118, __func__), ERR_set_error)((37), (100), ((void *)0));
      goto err;
    }
  } else
    ret = dso;
  if (ret->filename != ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dso/dso_lib.c", 125, __func__), ERR_set_error)((37), (110), ((void *)0));
    goto err;
  }
  if (filename != ((void *)0))
    if (!DSO_set_filename(ret, filename)) {
      (ERR_new(), ERR_set_debug("crypto/dso/dso_lib.c", 134, __func__), ERR_set_error)((37), (112), ((void *)0));
      goto err;
    }
  filename = ret->filename;
  if (filename == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dso/dso_lib.c", 139, __func__), ERR_set_error)((37), (111), ((void *)0));
    goto err;
  }
  if (ret->meth->dso_load == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dso/dso_lib.c", 143, __func__), ERR_set_error)((37), (108), ((void *)0));
    goto err;
  }
  if (!ret->meth->dso_load(ret)) {
    (ERR_new(), ERR_set_debug("crypto/dso/dso_lib.c", 147, __func__), ERR_set_error)((37), (103), ((void *)0));
    goto err;
  }
  return ret;
  err:
  if (allocated)
    DSO_free(ret);
  return ((void *)0);
}

c_fn DSO_FUNC_TYPE DSO_bind_func(DSO * dso, const char * symname) {
  DSO_FUNC_TYPE ret = ((void *)0);
  if ((dso == ((void *)0)) || (symname == ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/dso/dso_lib.c", 163, __func__), ERR_set_error)((37), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if (dso->meth->dso_bind_func == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dso/dso_lib.c", 167, __func__), ERR_set_error)((37), (108), ((void *)0));
    return ((void *)0);
  }
  if ((ret = dso->meth->dso_bind_func(dso, symname)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dso/dso_lib.c", 171, __func__), ERR_set_error)((37), (106), ((void *)0));
    return ((void *)0);
  }
  return ret;
}

c_fn long DSO_ctrl(DSO * dso, int cmd, long larg, void * parg) {
  if (dso == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dso/dso_lib.c", 190, __func__), ERR_set_error)((37), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  switch (cmd) {
  case 1:
    return dso->flags;
  case 2:
    dso->flags = (int)larg;
  return 0;
  case 3:
    dso->flags |= (int)larg;
  return 0;
  default:
    break;
  }
  if ((dso->meth == ((void *)0)) || (dso->meth->dso_ctrl == ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/dso/dso_lib.c", 210, __func__), ERR_set_error)((37), (108), ((void *)0));
    return -1;
  }
  return dso->meth->dso_ctrl(dso, cmd, larg, parg);
}

c_fn const char * DSO_get_filename(DSO * dso) {
  if (dso == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dso/dso_lib.c", 219, __func__), ERR_set_error)((37), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  return dso->filename;
}

c_fn int DSO_set_filename(DSO * dso, const char * filename) {
  char * copied;
  if ((dso == ((void *)0)) || (filename == ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/dso/dso_lib.c", 230, __func__), ERR_set_error)((37), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (dso->loaded_filename) {
    (ERR_new(), ERR_set_debug("crypto/dso/dso_lib.c", 234, __func__), ERR_set_error)((37), (110), ((void *)0));
    return 0;
  }
  copied = CRYPTO_strdup(filename, "crypto/dso/dso_lib.c", 238);
  if (copied == ((void *)0))
    return 0;
  CRYPTO_free(dso->filename, "crypto/dso/dso_lib.c", 241);
  dso->filename = copied;
  return 1;
}

c_fn char * DSO_merge(DSO * dso, const char * filespec1, const char * filespec2) {
  char * result = ((void *)0);
  if (dso == ((void *)0) || filespec1 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dso/dso_lib.c", 251, __func__), ERR_set_error)((37), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if ((dso->flags & 1) == 0) {
    if (dso->merger != ((void *)0))
      result = dso->merger(dso, filespec1, filespec2);
    else
      if (dso->meth->dso_merger != ((void *)0))
        result = dso->meth->dso_merger(dso, filespec1, filespec2);
  }
  return result;
}

c_fn char * DSO_convert_filename(DSO * dso, const char * filename) {
  char * result = ((void *)0);
  if (dso == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dso/dso_lib.c", 268, __func__), ERR_set_error)((37), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if (filename == ((void *)0))
    filename = dso->filename;
  if (filename == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dso/dso_lib.c", 274, __func__), ERR_set_error)((37), (111), ((void *)0));
    return ((void *)0);
  }
  if ((dso->flags & 1) == 0) {
    if (dso->name_converter != ((void *)0))
      result = dso->name_converter(dso, filename);
    else
      if (dso->meth->dso_name_converter != ((void *)0))
        result = dso->meth->dso_name_converter(dso, filename);
  }
  if (result == ((void *)0)) {
    result = CRYPTO_strdup(filename, "crypto/dso/dso_lib.c", 284);
    if (result == ((void *)0))
      return ((void *)0);
  }
  return result;
}

c_fn int DSO_pathbyaddr(void * addr, char * path, int sz) {
  DSO_METHOD * meth = DSO_METHOD_openssl();
  if (meth->pathbyaddr == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dso/dso_lib.c", 296, __func__), ERR_set_error)((37), (108), ((void *)0));
    return -1;
  }
  return (*meth->pathbyaddr)(addr, path, sz);
}

c_fn DSO * DSO_dsobyaddr(void * addr, int flags) {
  DSO * ret = ((void *)0);
  char * filename = ((void *)0);
  int len = DSO_pathbyaddr(addr, ((void *)0), 0);
  if (len < 0)
    return ((void *)0);
  filename = CRYPTO_malloc(len, "crypto/dso/dso_lib.c", 311);
  if (filename != ((void *)0) && DSO_pathbyaddr(addr, filename, len) == len)
    ret = DSO_load(((void *)0), filename, ((void *)0), flags);
  CRYPTO_free(filename, "crypto/dso/dso_lib.c", 316);
  return ret;
}

c_fn void * DSO_global_lookup(const char * name) {
  DSO_METHOD * meth = DSO_METHOD_openssl();
  if (meth->globallookup == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dso/dso_lib.c", 325, __func__), ERR_set_error)((37), (108), ((void *)0));
    return ((void *)0);
  }
  return (*meth->globallookup)(name);
}

c_tu_end sourceTU

end OpenSSL.CryptoDso.DsoLib
