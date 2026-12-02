import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.Provider

open C99

c_tu_begin sourceTU "crypto/provider.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_algorithm_st;

c_typedef struct ossl_algorithm_st OSSL_ALGORITHM;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_core_handle_st;

c_typedef struct ossl_core_handle_st OSSL_CORE_HANDLE;

c_struct ossl_dispatch_st {
  int function_id;
  void (*function)(void);
};

c_struct ossl_algorithm_st {
  const char * algorithm_names;
  const char * property_definition;
  const OSSL_DISPATCH * implementation;
  const char * algorithm_description;
};

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef_fn int OSSL_provider_init_fn(const OSSL_CORE_HANDLE *, const OSSL_DISPATCH *, const OSSL_DISPATCH * *, void * *);

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto OSSL_PROVIDER * OSSL_PROVIDER_load_ex(OSSL_LIB_CTX * arg0, const char * name, OSSL_PARAM * params);

c_proto OSSL_PROVIDER * OSSL_PROVIDER_try_load_ex(OSSL_LIB_CTX * arg0, const char * name, OSSL_PARAM * params, int retain_fallbacks);

c_proto OSSL_PROVIDER * ossl_provider_find(OSSL_LIB_CTX * libctx, const char * name, int noconfig);

c_proto OSSL_PROVIDER * ossl_provider_new(OSSL_LIB_CTX * libctx, const char * name, OSSL_provider_init_fn * init_function, OSSL_PARAM * params, int noconfig);

c_proto void ossl_provider_free(OSSL_PROVIDER * prov);

c_proto int ossl_provider_disable_fallback_loading(OSSL_LIB_CTX * libctx);

c_proto int ossl_provider_activate(OSSL_PROVIDER * prov, int upcalls, int aschild);

c_proto int ossl_provider_deactivate(OSSL_PROVIDER * prov, int removechildren);

c_proto int ossl_provider_add_to_store(OSSL_PROVIDER * prov, OSSL_PROVIDER * * actualprov, int retain_fallbacks);

c_proto void * ossl_provider_ctx(const OSSL_PROVIDER * prov);

c_proto int ossl_provider_doall_activated(OSSL_LIB_CTX * arg0, int (*cb)(OSSL_PROVIDER *, void *), void * cbdata);

c_proto const char * ossl_provider_name(const OSSL_PROVIDER * prov);

c_proto const OSSL_DISPATCH * ossl_provider_get0_dispatch(const OSSL_PROVIDER * prov);

c_proto const OSSL_PARAM * ossl_provider_gettable_params(const OSSL_PROVIDER * prov);

c_proto int ossl_provider_get_params(const OSSL_PROVIDER * prov, OSSL_PARAM * params);

c_proto int ossl_provider_get_capabilities(const OSSL_PROVIDER * prov, const char * capability, OSSL_CALLBACK * cb, void * arg);

c_proto int ossl_provider_self_test(const OSSL_PROVIDER * prov);

c_proto const OSSL_ALGORITHM * ossl_provider_query_operation(const OSSL_PROVIDER * prov, int operation_id, int * no_cache);

c_proto void ossl_provider_unquery_operation(const OSSL_PROVIDER * prov, int operation_id, const OSSL_ALGORITHM * algs);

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

c_fn OSSL_PROVIDER * OSSL_PROVIDER_try_load_ex(OSSL_LIB_CTX * libctx, const char * name, OSSL_PARAM * params, int retain_fallbacks) {
  OSSL_PROVIDER * prov = ((void *)0);
  OSSL_PROVIDER * actual;
  int isnew = 0;
  if ((prov = ossl_provider_find(libctx, name, 0)) == ((void *)0)) {
    if ((prov = ossl_provider_new(libctx, name, ((void *)0), params, 0)) == ((void *)0))
      return ((void *)0);
    isnew = 1;
  }
  if (!ossl_provider_activate(prov, 1, 0)) {
    ossl_provider_free(prov);
    return ((void *)0);
  }
  actual = prov;
  if (isnew && !ossl_provider_add_to_store(prov, &actual, retain_fallbacks)) {
    ossl_provider_deactivate(prov, 1);
    ossl_provider_free(prov);
    return ((void *)0);
  }
  if (actual != prov) {
    if (!ossl_provider_activate(actual, 1, 0)) {
      ossl_provider_free(actual);
      return ((void *)0);
    }
  }
  return actual;
}

c_fn OSSL_PROVIDER * OSSL_PROVIDER_try_load(OSSL_LIB_CTX * libctx, const char * name, int retain_fallbacks) {
  return OSSL_PROVIDER_try_load_ex(libctx, name, ((void *)0), retain_fallbacks);
}

c_fn OSSL_PROVIDER * OSSL_PROVIDER_load_ex(OSSL_LIB_CTX * libctx, const char * name, OSSL_PARAM * params) {
  if (ossl_provider_disable_fallback_loading(libctx))
    return OSSL_PROVIDER_try_load_ex(libctx, name, params, 0);
  return ((void *)0);
}

c_fn OSSL_PROVIDER * OSSL_PROVIDER_load(OSSL_LIB_CTX * libctx, const char * name) {
  return OSSL_PROVIDER_load_ex(libctx, name, ((void *)0));
}

c_fn int OSSL_PROVIDER_unload(OSSL_PROVIDER * prov) {
  if (!ossl_provider_deactivate(prov, 1))
    return 0;
  ossl_provider_free(prov);
  return 1;
}

c_fn const OSSL_PARAM * OSSL_PROVIDER_gettable_params(const OSSL_PROVIDER * prov) {
  return ossl_provider_gettable_params(prov);
}

c_fn int OSSL_PROVIDER_get_params(const OSSL_PROVIDER * prov, OSSL_PARAM * params) {
  return ossl_provider_get_params(prov, params);
}

c_fn const OSSL_ALGORITHM * OSSL_PROVIDER_query_operation(const OSSL_PROVIDER * prov, int operation_id, int * no_cache) {
  return ossl_provider_query_operation(prov, operation_id, no_cache);
}

c_fn void OSSL_PROVIDER_unquery_operation(const OSSL_PROVIDER * prov, int operation_id, const OSSL_ALGORITHM * algs) {
  ossl_provider_unquery_operation(prov, operation_id, algs);
}

c_fn void * OSSL_PROVIDER_get0_provider_ctx(const OSSL_PROVIDER * prov) {
  return ossl_provider_ctx(prov);
}

c_fn const OSSL_DISPATCH * OSSL_PROVIDER_get0_dispatch(const OSSL_PROVIDER * prov) {
  return ossl_provider_get0_dispatch(prov);
}

c_fn int OSSL_PROVIDER_self_test(const OSSL_PROVIDER * prov) {
  return ossl_provider_self_test(prov);
}

c_fn int OSSL_PROVIDER_get_capabilities(const OSSL_PROVIDER * prov, const char * capability, OSSL_CALLBACK * cb, void * arg) {
  return ossl_provider_get_capabilities(prov, capability, cb, arg);
}

c_fn int OSSL_PROVIDER_add_builtin(OSSL_LIB_CTX * libctx, const char * name, OSSL_provider_init_fn * init_fn) {
  OSSL_PROVIDER_INFO entry;
  if (name == ((void *)0) || init_fn == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/provider.c", 132, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  memset(&entry, 0, (sizeof((entry))));
  entry.name = CRYPTO_strdup(name, "crypto/provider.c", 136);
  if (entry.name == ((void *)0))
    return 0;
  entry.init = init_fn;
  if (!ossl_provider_info_add_to_store(libctx, &entry)) {
    ossl_provider_info_clear(&entry);
    return 0;
  }
  return 1;
}

c_fn const char * OSSL_PROVIDER_get0_name(const OSSL_PROVIDER * prov) {
  return ossl_provider_name(prov);
}

c_fn int OSSL_PROVIDER_do_all(OSSL_LIB_CTX * ctx, int (*cb)(OSSL_PROVIDER *, void *), void * cbdata) {
  return ossl_provider_doall_activated(ctx, cb, cbdata);
}

c_tu_end sourceTU

end OpenSSL.Crypto.Provider
