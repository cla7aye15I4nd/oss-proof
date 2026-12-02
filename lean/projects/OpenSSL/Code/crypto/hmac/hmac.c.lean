import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoHmac.Hmac

open C99

c_tu_begin sourceTU "crypto/hmac/hmac.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct hmac_ctx_st;

c_typedef struct hmac_ctx_st HMAC_CTX;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto int EVP_MD_get_block_size(const EVP_MD * md);

c_proto int EVP_MD_xof(const EVP_MD * md);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto int EVP_MD_CTX_reset(EVP_MD_CTX * ctx);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_MD_CTX_copy_ex(EVP_MD_CTX * out, const EVP_MD_CTX * in);

c_proto void EVP_MD_CTX_set_flags(EVP_MD_CTX * ctx, int flags);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_proto unsigned char * EVP_Q_mac(OSSL_LIB_CTX * libctx, const char * name, const char * propq, const char * subalg, const OSSL_PARAM * params, const void * key, size_t keylen, const unsigned char * data, size_t datalen, unsigned char * out, size_t outsize, size_t * outlen);

c_proto extern int HMAC_CTX_reset(HMAC_CTX * ctx);

c_proto extern void HMAC_CTX_free(HMAC_CTX * ctx);

c_proto extern int HMAC_Init_ex(HMAC_CTX * ctx, const void * key, int len, const EVP_MD * md, ENGINE * impl);

c_struct hmac_ctx_st {
  const EVP_MD * md;
  EVP_MD_CTX * md_ctx;
  EVP_MD_CTX * i_ctx;
  EVP_MD_CTX * o_ctx;
  union {
    int dummy;
  } plat;
};

c_fn int HMAC_Init_ex(HMAC_CTX * ctx, const void * key, int len, const EVP_MD * md, ENGINE * impl) {
  int rv = 0;
  int reset = 0;
  int i;
  int j;
  unsigned char pad[144];
  unsigned int keytmp_length;
  unsigned char keytmp[144];
  if (md != ((void *)0) && md != ctx->md && (key == ((void *)0) || len < 0))
    return 0;
  if (impl != ((void *)0))
    return 0;
  if (md != ((void *)0))
    ctx->md = md;
  else
    if (ctx->md != ((void *)0))
      md = ctx->md;
    else
      return 0;
  if (EVP_MD_xof(md))
    return 0;
  if (key != ((void *)0)) {
    reset = 1;
    j = EVP_MD_get_block_size(md);
    if (!__builtin_expect(!!((j <= (int)(sizeof((keytmp)))) != 0), 1))
      return 0;
    if (j < 0)
      return 0;
    if (j < len) {
      if (!EVP_DigestInit_ex(ctx->md_ctx, md, ((void *)0)) || !EVP_DigestUpdate(ctx->md_ctx, key, len) || !EVP_DigestFinal_ex(ctx->md_ctx, keytmp, &keytmp_length))
        return 0;
    } else {
      if (len < 0 || len > (int)(sizeof((keytmp))))
        return 0;
      memcpy(keytmp, key, len);
      keytmp_length = len;
    }
    if (keytmp_length != 144)
      memset(&keytmp[keytmp_length], 0, 144 - keytmp_length);
    for (i = 0; i < 144; i++)
      pad[i] = 54 ^ keytmp[i];
    if (!EVP_DigestInit_ex(ctx->i_ctx, md, ((void *)0)) || !EVP_DigestUpdate(ctx->i_ctx, pad, EVP_MD_get_block_size(md)))
      goto err;
    for (i = 0; i < 144; i++)
      pad[i] = 92 ^ keytmp[i];
    if (!EVP_DigestInit_ex(ctx->o_ctx, md, ((void *)0)) || !EVP_DigestUpdate(ctx->o_ctx, pad, EVP_MD_get_block_size(md)))
      goto err;
  }
  if (!EVP_MD_CTX_copy_ex(ctx->md_ctx, ctx->i_ctx))
    goto err;
  rv = 1;
  err:
  if (reset) {
    OPENSSL_cleanse(keytmp, (sizeof((keytmp))));
    OPENSSL_cleanse(pad, (sizeof((pad))));
  }
  return rv;
}

c_fn int HMAC_Init(HMAC_CTX * ctx, const void * key, int len, const EVP_MD * md) {
  if (key && md)
    HMAC_CTX_reset(ctx);
  return HMAC_Init_ex(ctx, key, len, md, ((void *)0));
}

c_fn int HMAC_Update(HMAC_CTX * ctx, const unsigned char * data, size_t len) {
  if (!ctx->md)
    return 0;
  return EVP_DigestUpdate(ctx->md_ctx, data, len);
}

c_fn int HMAC_Final(HMAC_CTX * ctx, unsigned char * md, unsigned int * len) {
  unsigned int i;
  unsigned char buf[64];
  if (!ctx->md)
    goto err;
  if (!EVP_DigestFinal_ex(ctx->md_ctx, buf, &i))
    goto err;
  if (!EVP_MD_CTX_copy_ex(ctx->md_ctx, ctx->o_ctx))
    goto err;
  if (!EVP_DigestUpdate(ctx->md_ctx, buf, i))
    goto err;
  if (!EVP_DigestFinal_ex(ctx->md_ctx, md, len))
    goto err;
  return 1;
  err:
  return 0;
}

c_fn size_t HMAC_size(const HMAC_CTX * ctx) {
  int size = EVP_MD_get_size((ctx)->md);
  return (size < 0) ? 0 : size;
}

c_fn HMAC_CTX * HMAC_CTX_new(void) {
  HMAC_CTX * ctx = CRYPTO_zalloc((sizeof(HMAC_CTX)), "crypto/hmac/hmac.c", 169);
  if (ctx != ((void *)0)) {
    if (!HMAC_CTX_reset(ctx)) {
      HMAC_CTX_free(ctx);
      return ((void *)0);
    }
  }
  return ctx;
}

c_fn static void hmac_ctx_cleanup(HMAC_CTX * ctx) {
  EVP_MD_CTX_reset(ctx->i_ctx);
  EVP_MD_CTX_reset(ctx->o_ctx);
  EVP_MD_CTX_reset(ctx->md_ctx);
  ctx->md = ((void *)0);
}

c_fn void HMAC_CTX_free(HMAC_CTX * ctx) {
  if (ctx != ((void *)0)) {
    hmac_ctx_cleanup(ctx);
    EVP_MD_CTX_free(ctx->i_ctx);
    EVP_MD_CTX_free(ctx->o_ctx);
    EVP_MD_CTX_free(ctx->md_ctx);
    CRYPTO_free(ctx, "crypto/hmac/hmac.c", 199);
  }
}

c_fn static int hmac_ctx_alloc_mds(HMAC_CTX * ctx) {
  if (ctx->i_ctx == ((void *)0))
    ctx->i_ctx = EVP_MD_CTX_new();
  if (ctx->i_ctx == ((void *)0))
    return 0;
  if (ctx->o_ctx == ((void *)0))
    ctx->o_ctx = EVP_MD_CTX_new();
  if (ctx->o_ctx == ((void *)0))
    return 0;
  if (ctx->md_ctx == ((void *)0))
    ctx->md_ctx = EVP_MD_CTX_new();
  if (ctx->md_ctx == ((void *)0))
    return 0;
  return 1;
}

c_fn int HMAC_CTX_reset(HMAC_CTX * ctx) {
  hmac_ctx_cleanup(ctx);
  if (!hmac_ctx_alloc_mds(ctx)) {
    hmac_ctx_cleanup(ctx);
    return 0;
  }
  return 1;
}

c_fn int HMAC_CTX_copy(HMAC_CTX * dctx, HMAC_CTX * sctx) {
  if (!hmac_ctx_alloc_mds(dctx))
    goto err;
  if (!EVP_MD_CTX_copy_ex(dctx->i_ctx, sctx->i_ctx))
    goto err;
  if (!EVP_MD_CTX_copy_ex(dctx->o_ctx, sctx->o_ctx))
    goto err;
  if (!EVP_MD_CTX_copy_ex(dctx->md_ctx, sctx->md_ctx))
    goto err;
  dctx->md = sctx->md;
  return 1;
  err:
  hmac_ctx_cleanup(dctx);
  return 0;
}

c_fn unsigned char * HMAC(const EVP_MD * evp_md, const void * key, int key_len, const unsigned char * data, size_t data_len, unsigned char * md, unsigned int * md_len) {
  static unsigned char static_md[64];
  int size = EVP_MD_get_size(evp_md);
  size_t temp_md_len = 0;
  unsigned char * ret = ((void *)0);
  if (size > 0) {
    ret = EVP_Q_mac(((void *)0), "HMAC", ((void *)0), EVP_MD_get0_name(evp_md), ((void *)0), key, key_len, data, data_len, md == ((void *)0) ? static_md : md, size, &temp_md_len);
    if (md_len != ((void *)0))
      *md_len = (unsigned int)temp_md_len;
  }
  return ret;
}

c_fn void HMAC_CTX_set_flags(HMAC_CTX * ctx, unsigned long flags) {
  EVP_MD_CTX_set_flags(ctx->i_ctx, flags);
  EVP_MD_CTX_set_flags(ctx->o_ctx, flags);
  EVP_MD_CTX_set_flags(ctx->md_ctx, flags);
}

c_fn const EVP_MD * HMAC_CTX_get_md(const HMAC_CTX * ctx) {
  return ctx->md;
}

c_tu_end sourceTU

end OpenSSL.CryptoHmac.Hmac
