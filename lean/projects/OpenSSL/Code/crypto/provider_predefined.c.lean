import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.ProviderPredefined

open C99

c_tu_begin sourceTU "crypto/provider_predefined.c"

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_core_handle_st;

c_typedef struct ossl_core_handle_st OSSL_CORE_HANDLE;

c_struct ossl_dispatch_st {
  int function_id;
  void (*function)(void);
};

c_typedef_fn int OSSL_provider_init_fn(const OSSL_CORE_HANDLE *, const OSSL_DISPATCH *, const OSSL_DISPATCH * *, void * *);

c_fwd struct stack_st_INFOPAIR;

c_typedef struct {
  char * name;
  char * path;
  OSSL_provider_init_fn * init;
  struct stack_st_INFOPAIR * parameters;
  unsigned int is_fallback : 1;
} OSSL_PROVIDER_INFO;

c_proto int ossl_default_provider_init(const OSSL_CORE_HANDLE * arg0, const OSSL_DISPATCH * arg1, const OSSL_DISPATCH * * arg2, void * * arg3);

c_proto int ossl_base_provider_init(const OSSL_CORE_HANDLE * arg0, const OSSL_DISPATCH * arg1, const OSSL_DISPATCH * * arg2, void * * arg3);

c_proto int ossl_null_provider_init(const OSSL_CORE_HANDLE * arg0, const OSSL_DISPATCH * arg1, const OSSL_DISPATCH * * arg2, void * * arg3);

c_proto int ossl_fips_intern_provider_init(const OSSL_CORE_HANDLE * arg0, const OSSL_DISPATCH * arg1, const OSSL_DISPATCH * * arg2, void * * arg3);

c_global const OSSL_PROVIDER_INFO ossl_predefined_providers[4] = { { "default", ((void *)0), ossl_default_provider_init, ((void *)0), 1 }, { "base", ((void *)0), ossl_base_provider_init, ((void *)0), 0 }, { "null", ((void *)0), ossl_null_provider_init, ((void *)0), 0 }, { ((void *)0), ((void *)0), ((void *)0), ((void *)0), 0 } };

c_tu_end sourceTU

end OpenSSL.Crypto.ProviderPredefined
