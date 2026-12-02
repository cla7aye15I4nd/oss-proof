import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersCommon.ProviderCtx

open C99

c_tu_begin sourceTU "providers/common/provider_ctx.c"


c_typedef unsigned long size_t;

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_core_handle_st;

c_typedef struct ossl_core_handle_st OSSL_CORE_HANDLE;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto int OSSL_PARAM_modified(const OSSL_PARAM * p);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto const char * ossl_prov_ctx_get_param(PROV_CTX * ctx, const char * name, const char * defval);

c_fn PROV_CTX * ossl_prov_ctx_new(void) {
  return CRYPTO_zalloc((sizeof(PROV_CTX)), "providers/common/provider_ctx.c", 17);
}

c_fn void ossl_prov_ctx_free(PROV_CTX * ctx) {
  CRYPTO_free(ctx, "providers/common/provider_ctx.c", 22);
}

c_fn void ossl_prov_ctx_set0_libctx(PROV_CTX * ctx, OSSL_LIB_CTX * libctx) {
  if (ctx != ((void *)0))
    ctx->libctx = libctx;
}

c_fn void ossl_prov_ctx_set0_handle(PROV_CTX * ctx, const OSSL_CORE_HANDLE * handle) {
  if (ctx != ((void *)0))
    ctx->handle = handle;
}

c_fn void ossl_prov_ctx_set0_core_bio_method(PROV_CTX * ctx, BIO_METHOD * corebiometh) {
  if (ctx != ((void *)0))
    ctx->corebiometh = corebiometh;
}

c_fn void ossl_prov_ctx_set0_core_get_params(PROV_CTX * ctx, OSSL_FUNC_core_get_params_fn * c_get_params) {
  if (ctx != ((void *)0))
    ctx->core_get_params = c_get_params;
}

c_fn OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx) {
  if (ctx == ((void *)0))
    return ((void *)0);
  return ctx->libctx;
}

c_fn const OSSL_CORE_HANDLE * ossl_prov_ctx_get0_handle(PROV_CTX * ctx) {
  if (ctx == ((void *)0))
    return ((void *)0);
  return ctx->handle;
}

c_fn BIO_METHOD * ossl_prov_ctx_get0_core_bio_method(PROV_CTX * ctx) {
  if (ctx == ((void *)0))
    return ((void *)0);
  return ctx->corebiometh;
}

c_fn OSSL_FUNC_core_get_params_fn * ossl_prov_ctx_get0_core_get_params(PROV_CTX * ctx) {
  if (ctx == ((void *)0))
    return ((void *)0);
  return ctx->core_get_params;
}

c_fn const char * ossl_prov_ctx_get_param(PROV_CTX * ctx, const char * name, const char * defval) {
  char * val = ((void *)0);
  OSSL_PARAM param[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  if (ctx == ((void *)0) || ctx->handle == ((void *)0) || ctx->core_get_params == ((void *)0))
    return defval;
  param[0].key = (char *)name;
  param[0].data_type = 6;
  param[0].data = (void *)&val;
  param[0].data_size = (sizeof((val)));
  param[0].return_size = ((size_t)-1);
  if (ctx->core_get_params(ctx->handle, param) && OSSL_PARAM_modified(param) && val != ((void *)0))
    return val;
  return defval;
}

c_fn int ossl_prov_ctx_get_bool_param(PROV_CTX * ctx, const char * name, int defval) {
  const char * val = ossl_prov_ctx_get_param(ctx, name, ((void *)0));
  if (val != ((void *)0)) {
    if ((strcmp(val, "1") == 0) || (OPENSSL_strcasecmp(val, "yes") == 0) || (OPENSSL_strcasecmp(val, "true") == 0) || (OPENSSL_strcasecmp(val, "on") == 0))
      return 1;
    else
      if ((strcmp(val, "0") == 0) || (OPENSSL_strcasecmp(val, "no") == 0) || (OPENSSL_strcasecmp(val, "false") == 0) || (OPENSSL_strcasecmp(val, "off") == 0))
        return 0;
  }
  return defval;
}

c_tu_end sourceTU

end OpenSSL.ProvidersCommon.ProviderCtx
