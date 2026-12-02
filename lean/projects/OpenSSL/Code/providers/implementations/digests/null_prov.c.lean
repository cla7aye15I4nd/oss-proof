import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsDigests.NullProv

open C99

c_tu_begin sourceTU "providers/implementations/digests/null_prov.c"


c_typedef unsigned long size_t;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_typedef_fn void * OSSL_FUNC_digest_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_digest_init_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn void OSSL_FUNC_digest_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_digest_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_digest_get_params_fn(OSSL_PARAM *);

c_proto int ossl_prov_is_running(void);

c_proto const OSSL_PARAM * ossl_digest_default_gettable_params(void * provctx);

c_proto int ossl_digest_default_get_params(OSSL_PARAM * params, size_t blksz, size_t paramsz, unsigned long flags);

c_typedef struct {
  unsigned char nothing;
} NULLMD_CTX;

c_fn static int null_init(NULLMD_CTX * ctx) {
  return 1;
}

c_fn static int null_update(NULLMD_CTX * ctx, const void * data, size_t datalen) {
  return 1;
}

c_fn static int null_final(unsigned char * md, NULLMD_CTX * ctx) {
  return 1;
}

c_proto static int nullmd_internal_init(void * arg0, const OSSL_PARAM * arg1);

c_fn static int nullmd_internal_init(void * ctx, const OSSL_PARAM * params) {
  return ossl_prov_is_running() && null_init(ctx);
}

c_proto static void * nullmd_newctx(void * arg0);

c_proto static void nullmd_freectx(void * arg0);

c_proto static void * nullmd_dupctx(void * arg0);

c_fn static void * nullmd_newctx(void * prov_ctx) {
  if (!ossl_prov_is_running())
    return ((void *)0);
  return CRYPTO_zalloc((sizeof(NULLMD_CTX)), "providers/implementations/digests/null_prov.c", 52);
}

c_fn static void nullmd_freectx(void * vctx) {
  NULLMD_CTX * ctx = (NULLMD_CTX *)vctx;
  CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/digests/null_prov.c", 52);
}

c_fn static void * nullmd_dupctx(void * ctx) {
  NULLMD_CTX * in = (NULLMD_CTX *)ctx;
  NULLMD_CTX * ret = ossl_prov_is_running() ? CRYPTO_malloc((sizeof((*ret))), "providers/implementations/digests/null_prov.c", 52) : ((void *)0);
  if (ret != ((void *)0))
    *ret = *in;
  return ret;
}

c_fn static void nullmd_copyctx(void * voutctx, void * vinctx) {
  NULLMD_CTX * outctx = (NULLMD_CTX *)voutctx;
  NULLMD_CTX * inctx = (NULLMD_CTX *)vinctx;
  *outctx = *inctx;
}

c_proto static int nullmd_internal_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_fn static int nullmd_internal_final(void * ctx, unsigned char * out, size_t * outl, size_t outsz) {
  if (ossl_prov_is_running() && null_final(out, ctx)) {
    *outl = 0;
    return 1;
  }
  return 0;
}

c_proto static int nullmd_get_params(OSSL_PARAM * arg0);

c_fn static int nullmd_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, 0, 0, 0);
}

c_global const OSSL_DISPATCH ossl_nullmd_functions[10] = {
  { 1, (void (*)(void))nullmd_newctx }, { 3, (void (*)(void))null_update }, { 4, (void (*)(void))nullmd_internal_final }, { 6, (void (*)(void))nullmd_freectx }, { 7, (void (*)(void))nullmd_dupctx }, { 15, (void (*)(void))nullmd_copyctx }, { 8, (void (*)(void))nullmd_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params },
  { 2, (void (*)(void))nullmd_internal_init }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsDigests.NullProv
