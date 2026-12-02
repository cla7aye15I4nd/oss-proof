import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsDigests.Md5Sha1Prov

open C99

c_tu_begin sourceTU "providers/implementations/digests/md5_sha1_prov.c"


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

c_proto const OSSL_PARAM * OSSL_PARAM_locate_const(const OSSL_PARAM * p, const char * key);

c_typedef_fn void * OSSL_FUNC_digest_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_digest_init_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn void OSSL_FUNC_digest_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_digest_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_digest_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_settable_ctx_params_fn(void *, void *);

c_typedef unsigned int MD5_LONG;

c_struct MD5state_st {
  MD5_LONG A;
  MD5_LONG B;
  MD5_LONG C;
  MD5_LONG D;
  MD5_LONG Nl;
  MD5_LONG Nh;
  MD5_LONG data[16];
  unsigned int num;
};

c_typedef struct MD5state_st MD5_CTX;

c_typedef unsigned int SHA_LONG;

c_struct SHAstate_st {
  SHA_LONG h0;
  SHA_LONG h1;
  SHA_LONG h2;
  SHA_LONG h3;
  SHA_LONG h4;
  SHA_LONG Nl;
  SHA_LONG Nh;
  SHA_LONG data[16];
  unsigned int num;
};

c_typedef struct SHAstate_st SHA_CTX;

c_struct md5_sha1_st {
  MD5_CTX md5;
  SHA_CTX sha1;
};

c_typedef struct md5_sha1_st MD5_SHA1_CTX;

c_proto int ossl_md5_sha1_init(MD5_SHA1_CTX * mctx);

c_proto int ossl_md5_sha1_update(MD5_SHA1_CTX * mctx, const void * data, size_t count);

c_proto int ossl_md5_sha1_final(unsigned char * md, MD5_SHA1_CTX * mctx);

c_proto int ossl_md5_sha1_ctrl(MD5_SHA1_CTX * mctx, int cmd, int mslen, void * ms);

c_proto int ossl_prov_is_running(void);

c_fn static inline int ossl_param_is_empty(const OSSL_PARAM * params) {
  return params == ((void *)0) || params->key == ((void *)0);
}

c_proto const OSSL_PARAM * ossl_digest_default_gettable_params(void * provctx);

c_proto int ossl_digest_default_get_params(OSSL_PARAM * params, size_t blksz, size_t paramsz, unsigned long flags);

c_proto static int md5_sha1_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * md5_sha1_settable_ctx_params(void * arg0, void * arg1);

c_global static const OSSL_PARAM known_md5_sha1_settable_ctx_params[2] = { { "ssl3-ms", 5, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_fn static const OSSL_PARAM * md5_sha1_settable_ctx_params(void * ctx, void * provctx) {
  return known_md5_sha1_settable_ctx_params;
}

c_fn static int md5_sha1_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  const OSSL_PARAM * p;
  MD5_SHA1_CTX * ctx = (MD5_SHA1_CTX *)vctx;
  if (ctx == ((void *)0))
    return 0;
  if (ossl_param_is_empty(params))
    return 1;
  p = OSSL_PARAM_locate_const(params, "ssl3-ms");
  if (p != ((void *)0) && p->data_type == 5)
    return ossl_md5_sha1_ctrl(ctx, 29, (int)p->data_size, p->data);
  return 1;
}

c_proto static int md5_sha1_internal_init(void * arg0, const OSSL_PARAM * arg1);

c_fn static int md5_sha1_internal_init(void * ctx, const OSSL_PARAM * params) {
  return ossl_prov_is_running() && ossl_md5_sha1_init(ctx) && md5_sha1_set_ctx_params(ctx, params);
}

c_proto static void * md5_sha1_newctx(void * arg0);

c_proto static void md5_sha1_freectx(void * arg0);

c_proto static void * md5_sha1_dupctx(void * arg0);

c_fn static void * md5_sha1_newctx(void * prov_ctx) {
  if (!ossl_prov_is_running())
    return ((void *)0);
  return CRYPTO_zalloc((sizeof(MD5_SHA1_CTX)), "providers/implementations/digests/md5_sha1_prov.c", 61);
}

c_fn static void md5_sha1_freectx(void * vctx) {
  MD5_SHA1_CTX * ctx = (MD5_SHA1_CTX *)vctx;
  CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/digests/md5_sha1_prov.c", 61);
}

c_fn static void * md5_sha1_dupctx(void * ctx) {
  MD5_SHA1_CTX * in = (MD5_SHA1_CTX *)ctx;
  MD5_SHA1_CTX * ret = ossl_prov_is_running() ? CRYPTO_malloc((sizeof((*ret))), "providers/implementations/digests/md5_sha1_prov.c", 61) : ((void *)0);
  if (ret != ((void *)0))
    *ret = *in;
  return ret;
}

c_fn static void md5_sha1_copyctx(void * voutctx, void * vinctx) {
  MD5_SHA1_CTX * outctx = (MD5_SHA1_CTX *)voutctx;
  MD5_SHA1_CTX * inctx = (MD5_SHA1_CTX *)vinctx;
  *outctx = *inctx;
}

c_proto static int md5_sha1_internal_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_fn static int md5_sha1_internal_final(void * ctx, unsigned char * out, size_t * outl, size_t outsz) {
  if (ossl_prov_is_running() && outsz >= (16 + 20) && ossl_md5_sha1_final(out, ctx)) {
    *outl = (16 + 20);
    return 1;
  }
  return 0;
}

c_proto static int md5_sha1_get_params(OSSL_PARAM * arg0);

c_fn static int md5_sha1_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, 64, (16 + 20), 0);
}

c_global const OSSL_DISPATCH ossl_md5_sha1_functions[12] = {
  { 1, (void (*)(void))md5_sha1_newctx }, { 3, (void (*)(void))ossl_md5_sha1_update }, { 4, (void (*)(void))md5_sha1_internal_final }, { 6, (void (*)(void))md5_sha1_freectx }, { 7, (void (*)(void))md5_sha1_dupctx }, { 15, (void (*)(void))md5_sha1_copyctx }, { 8, (void (*)(void))md5_sha1_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params },
  { 2, (void (*)(void))md5_sha1_internal_init }, { 12, (void (*)(void))md5_sha1_settable_ctx_params }, { 9, (void (*)(void))md5_sha1_set_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsDigests.Md5Sha1Prov
