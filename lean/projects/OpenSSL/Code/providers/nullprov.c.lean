import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Providers.Nullprov

open C99

c_tu_begin sourceTU "providers/nullprov.c"


c_typedef unsigned long size_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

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

c_proto OSSL_PARAM * OSSL_PARAM_locate(OSSL_PARAM * p, const char * key);

c_proto int OSSL_PARAM_set_int(OSSL_PARAM * p, int val);

c_proto int OSSL_PARAM_set_utf8_ptr(OSSL_PARAM * p, const char * val);

c_proto int ossl_prov_is_running(void);

c_proto int ossl_null_provider_init(const OSSL_CORE_HANDLE * arg0, const OSSL_DISPATCH * arg1, const OSSL_DISPATCH * * arg2, void * * arg3);

c_global static const OSSL_PARAM null_param_types[5] = { { ("name"), (6), (((void *)0)), (0), ((size_t)-1) }, { ("version"), (6), (((void *)0)), (0), ((size_t)-1) }, { ("buildinfo"), (6), (((void *)0)), (0), ((size_t)-1) }, { ("status"), (1), (((void *)0)), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_fn static const OSSL_PARAM * null_gettable_params(const OSSL_PROVIDER * prov) {
  return null_param_types;
}

c_fn static int null_get_params(const OSSL_PROVIDER * provctx, OSSL_PARAM * params) {
  OSSL_PARAM * p;
  p = OSSL_PARAM_locate(params, "name");
  if (p != ((void *)0) && !OSSL_PARAM_set_utf8_ptr(p, "OpenSSL Null Provider"))
    return 0;
  p = OSSL_PARAM_locate(params, "version");
  if (p != ((void *)0) && !OSSL_PARAM_set_utf8_ptr(p, "4.2.0"))
    return 0;
  p = OSSL_PARAM_locate(params, "buildinfo");
  if (p != ((void *)0) && !OSSL_PARAM_set_utf8_ptr(p, "4.2.0-dev"))
    return 0;
  p = OSSL_PARAM_locate(params, "status");
  if (p != ((void *)0) && !OSSL_PARAM_set_int(p, ossl_prov_is_running()))
    return 0;
  return 1;
}

c_fn static const OSSL_ALGORITHM * null_query(OSSL_PROVIDER * prov, int operation_id, int * no_cache) {
  *no_cache = 0;
  return ((void *)0);
}

c_global static const OSSL_DISPATCH null_dispatch_table[4] = { { 1025, (void (*)(void))null_gettable_params }, { 1026, (void (*)(void))null_get_params }, { 1027, (void (*)(void))null_query }, { 0, ((void *)0) } };

c_fn int ossl_null_provider_init(const OSSL_CORE_HANDLE * handle, const OSSL_DISPATCH * in, const OSSL_DISPATCH * * out, void * * provctx) {
  *out = null_dispatch_table;
  *provctx = (void *)handle;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.Providers.Nullprov
