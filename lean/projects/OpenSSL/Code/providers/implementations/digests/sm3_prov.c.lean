import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsDigests.Sm3Prov

open C99

c_tu_begin sourceTU "providers/implementations/digests/sm3_prov.c"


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

c_typedef unsigned int SM3_WORD;

c_struct SM3state_st {
  SM3_WORD A;
  SM3_WORD B;
  SM3_WORD C;
  SM3_WORD D;
  SM3_WORD E;
  SM3_WORD F;
  SM3_WORD G;
  SM3_WORD H;
  SM3_WORD Nl;
  SM3_WORD Nh;
  SM3_WORD data[16];
  unsigned int num;
};

c_typedef struct SM3state_st SM3_CTX;

c_proto int ossl_sm3_init(SM3_CTX * c);

c_proto int ossl_sm3_update(SM3_CTX * c, const void * data, size_t len);

c_proto int ossl_sm3_final(unsigned char * md, SM3_CTX * c);

c_typedef_fn void * OSSL_FUNC_digest_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_digest_init_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn void OSSL_FUNC_digest_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_digest_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_digest_get_params_fn(OSSL_PARAM *);

c_proto int ossl_prov_is_running(void);

c_proto const OSSL_PARAM * ossl_digest_default_gettable_params(void * provctx);

c_proto int ossl_digest_default_get_params(OSSL_PARAM * params, size_t blksz, size_t paramsz, unsigned long flags);

c_proto static int sm3_internal_init(void * arg0, const OSSL_PARAM * arg1);

c_fn static int sm3_internal_init(void * ctx, const OSSL_PARAM * params) {
  return ossl_prov_is_running() && ossl_sm3_init(ctx);
}

c_proto static void * sm3_newctx(void * arg0);

c_proto static void sm3_freectx(void * arg0);

c_proto static void * sm3_dupctx(void * arg0);

c_fn static void * sm3_newctx(void * prov_ctx) {
  if (!ossl_prov_is_running())
    return ((void *)0);
  return CRYPTO_zalloc((sizeof(SM3_CTX)), "providers/implementations/digests/sm3_prov.c", 18);
}

c_fn static void sm3_freectx(void * vctx) {
  SM3_CTX * ctx = (SM3_CTX *)vctx;
  CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/digests/sm3_prov.c", 18);
}

c_fn static void * sm3_dupctx(void * ctx) {
  SM3_CTX * in = (SM3_CTX *)ctx;
  SM3_CTX * ret = ossl_prov_is_running() ? CRYPTO_malloc((sizeof((*ret))), "providers/implementations/digests/sm3_prov.c", 18) : ((void *)0);
  if (ret != ((void *)0))
    *ret = *in;
  return ret;
}

c_fn static void sm3_copyctx(void * voutctx, void * vinctx) {
  SM3_CTX * outctx = (SM3_CTX *)voutctx;
  SM3_CTX * inctx = (SM3_CTX *)vinctx;
  *outctx = *inctx;
}

c_proto static int sm3_internal_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_fn static int sm3_internal_final(void * ctx, unsigned char * out, size_t * outl, size_t outsz) {
  if (ossl_prov_is_running() && outsz >= 32 && ossl_sm3_final(out, ctx)) {
    *outl = 32;
    return 1;
  }
  return 0;
}

c_proto static int sm3_get_params(OSSL_PARAM * arg0);

c_fn static int sm3_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, 64, 32, 0);
}

c_global const OSSL_DISPATCH ossl_sm3_functions[10] = {
  { 1, (void (*)(void))sm3_newctx }, { 3, (void (*)(void))ossl_sm3_update }, { 4, (void (*)(void))sm3_internal_final }, { 6, (void (*)(void))sm3_freectx }, { 7, (void (*)(void))sm3_dupctx }, { 15, (void (*)(void))sm3_copyctx }, { 8, (void (*)(void))sm3_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params },
  { 2, (void (*)(void))sm3_internal_init }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsDigests.Sm3Prov
