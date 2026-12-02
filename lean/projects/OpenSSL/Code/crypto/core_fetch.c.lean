import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.CoreFetch

open C99

c_tu_begin sourceTU "crypto/core_fetch.c"


c_typedef unsigned long size_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_algorithm_st;

c_typedef struct ossl_algorithm_st OSSL_ALGORITHM;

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

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ossl_lib_ctx_get_new_providers_loaded(OSSL_LIB_CTX * ctx, int op);

c_proto int ossl_lib_ctx_clear_new_providers_loaded(OSSL_LIB_CTX * ctx, int op);

c_struct ossl_method_construct_method_st {
  void * (*get_tmp_store)(void *);
  int (*lock_store)(void *, void *);
  int (*unlock_store)(void *, void *);
  void * (*get)(void *, const OSSL_PROVIDER * *, void *);
  int (*put)(void *, void *, const OSSL_PROVIDER *, const char *, const char *, void *);
  void * (*construct)(const OSSL_ALGORITHM *, OSSL_PROVIDER *, void *, int);
  void (*destruct)(void *, void *);
};

c_typedef struct ossl_method_construct_method_st OSSL_METHOD_CONSTRUCT_METHOD;

c_proto void ossl_algorithm_do_all(OSSL_LIB_CTX * libctx, int operation_id, OSSL_PROVIDER * provider, int (*pre)(OSSL_PROVIDER *, int, int, void *, int *), int (*reserve_store)(int, void *), void (*fn)(OSSL_PROVIDER *, const OSSL_ALGORITHM *, int, void *), int (*unreserve_store)(void *), int (*post)(OSSL_PROVIDER *, int, int, void *, int *), void * data);

c_fwd struct ossl_method_store_st;

c_typedef struct ossl_method_store_st OSSL_METHOD_STORE;

c_proto int ossl_provider_set_operation_bit(OSSL_PROVIDER * provider, size_t bitnum);

c_proto int ossl_provider_test_operation_bit(OSSL_PROVIDER * provider, size_t bitnum, int * result);

c_struct construct_data_st {
  OSSL_LIB_CTX * libctx;
  OSSL_METHOD_STORE * store;
  int operation_id;
  int force_store;
  OSSL_METHOD_CONSTRUCT_METHOD * mcm;
  void * mcm_data;
};

c_fn static int is_temporary_method_store(int no_store, void * cbdata) {
  struct construct_data_st * data = cbdata;
  return no_store && !data->force_store;
}

c_fn static int ossl_method_construct_reserve_store(int no_store, void * cbdata) {
  struct construct_data_st * data = cbdata;
  if (is_temporary_method_store(no_store, data) && data->store == ((void *)0)) {
    if ((data->store = data->mcm->get_tmp_store(data->mcm_data)) == ((void *)0))
      return 0;
  }
  return data->mcm->lock_store(data->store, data->mcm_data);
}

c_fn static int ossl_method_construct_unreserve_store(void * cbdata) {
  struct construct_data_st * data = cbdata;
  return data->mcm->unlock_store(data->store, data->mcm_data);
}

c_fn static int ossl_method_construct_precondition(OSSL_PROVIDER * provider, int operation_id, int no_store, void * cbdata, int * result) {
  if (!__builtin_expect(!!((result != ((void *)0)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/core_fetch.c", 65, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  *result = 0;
  if (!is_temporary_method_store(no_store, cbdata) && !ossl_provider_test_operation_bit(provider, operation_id, result))
    return 0;
  *result = !*result;
  return 1;
}

c_fn static int ossl_method_construct_postcondition(OSSL_PROVIDER * provider, int operation_id, int no_store, void * cbdata, int * result) {
  if (!__builtin_expect(!!((result != ((void *)0)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/core_fetch.c", 92, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  *result = 1;
  return is_temporary_method_store(no_store, cbdata) || ossl_provider_set_operation_bit(provider, operation_id);
}

c_fn static void ossl_method_construct_this(OSSL_PROVIDER * provider, const OSSL_ALGORITHM * algo, int no_store, void * cbdata) {
  struct construct_data_st * data = cbdata;
  void * method = ((void *)0);
  if ((method = data->mcm->construct(algo, provider, data->mcm_data, no_store)) == ((void *)0))
    return;
  ((void)0);
  data->mcm->put(no_store ? data->store : ((void *)0), method, provider, algo->algorithm_names, algo->property_definition, data->mcm_data);
  data->mcm->destruct(method, data->mcm_data);
}

c_fn void * ossl_method_construct(OSSL_LIB_CTX * libctx, int operation_id, OSSL_PROVIDER * * provider_rw, int force_store, OSSL_METHOD_CONSTRUCT_METHOD * mcm, void * mcm_data) {
  void * method = ((void *)0);
  OSSL_PROVIDER * provider = provider_rw != ((void *)0) ? *provider_rw : ((void *)0);
  struct construct_data_st cbdata;
  if (!ossl_lib_ctx_get_new_providers_loaded(libctx, operation_id)) {
    method = mcm->get(((void *)0), (const OSSL_PROVIDER * *)provider_rw, mcm_data);
    if (method != ((void *)0))
      return method;
  } else {
    ossl_lib_ctx_clear_new_providers_loaded(libctx, operation_id);
  }
  cbdata.store = ((void *)0);
  cbdata.force_store = force_store;
  cbdata.mcm = mcm;
  cbdata.mcm_data = mcm_data;
  ossl_algorithm_do_all(libctx, operation_id, provider, ossl_method_construct_precondition, ossl_method_construct_reserve_store, ossl_method_construct_this, ossl_method_construct_unreserve_store, ossl_method_construct_postcondition, &cbdata);
  if (cbdata.store != ((void *)0))
    method = mcm->get(cbdata.store, (const OSSL_PROVIDER * *)provider_rw, mcm_data);
  if (method == ((void *)0))
    method = mcm->get(((void *)0), (const OSSL_PROVIDER * *)provider_rw, mcm_data);
  return method;
}

c_tu_end sourceTU

end OpenSSL.Crypto.CoreFetch
