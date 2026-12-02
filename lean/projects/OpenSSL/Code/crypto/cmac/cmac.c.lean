import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCmac.Cmac

open C99

c_tu_begin sourceTU "crypto/cmac/cmac.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto const EVP_CIPHER * EVP_CIPHER_CTX_get0_cipher(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_get_block_size(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_copy(EVP_CIPHER_CTX * out, const EVP_CIPHER_CTX * in);

c_proto int EVP_Cipher(EVP_CIPHER_CTX * c, unsigned char * out, const unsigned char * in, unsigned int inl);

c_proto int EVP_EncryptInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv);

c_proto int EVP_EncryptInit_ex2(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, const unsigned char * key, const unsigned char * iv, const OSSL_PARAM * params);

c_proto EVP_CIPHER_CTX * EVP_CIPHER_CTX_new(void);

c_proto int EVP_CIPHER_CTX_reset(EVP_CIPHER_CTX * c);

c_proto void EVP_CIPHER_CTX_free(EVP_CIPHER_CTX * c);

c_proto int EVP_CIPHER_CTX_set_key_length(EVP_CIPHER_CTX * x, int keylen);

c_fwd struct CMAC_CTX_st;

c_typedef struct CMAC_CTX_st CMAC_CTX;

c_proto extern void CMAC_CTX_cleanup(CMAC_CTX * ctx);

c_proto int ossl_cmac_init(CMAC_CTX * ctx, const void * key, size_t keylen, const EVP_CIPHER * cipher, const OSSL_PARAM * param);

c_struct CMAC_CTX_st {
  EVP_CIPHER_CTX * cctx;
  unsigned char k1[32];
  unsigned char k2[32];
  unsigned char tbl[32];
  unsigned char last_block[32];
  int nlast_block;
};

c_fn static void make_kn(unsigned char * k1, const unsigned char * l, int bl) {
  int i;
  unsigned char c = l[0];
  unsigned char carry = c >> 7;
  unsigned char cnext;
  for (i = 0; i < bl - 1; i++, c = cnext)
    k1[i] = (c << 1) | ((cnext = l[i + 1]) >> 7);
  k1[i] = (c << 1) ^ ((0 - carry) & (bl == 16 ? 135 : 27));
}

c_fn CMAC_CTX * CMAC_CTX_new(void) {
  CMAC_CTX * ctx;
  if ((ctx = CRYPTO_malloc((sizeof((*ctx))), "crypto/cmac/cmac.c", 59)) == ((void *)0))
    return ((void *)0);
  ctx->cctx = EVP_CIPHER_CTX_new();
  if (ctx->cctx == ((void *)0)) {
    CRYPTO_free(ctx, "crypto/cmac/cmac.c", 63);
    return ((void *)0);
  }
  ctx->nlast_block = -1;
  return ctx;
}

c_fn void CMAC_CTX_cleanup(CMAC_CTX * ctx) {
  EVP_CIPHER_CTX_reset(ctx->cctx);
  OPENSSL_cleanse(ctx->tbl, 32);
  OPENSSL_cleanse(ctx->k1, 32);
  OPENSSL_cleanse(ctx->k2, 32);
  OPENSSL_cleanse(ctx->last_block, 32);
  ctx->nlast_block = -1;
}

c_fn EVP_CIPHER_CTX * CMAC_CTX_get0_cipher_ctx(CMAC_CTX * ctx) {
  return ctx->cctx;
}

c_fn void CMAC_CTX_free(CMAC_CTX * ctx) {
  if (!ctx)
    return;
  CMAC_CTX_cleanup(ctx);
  EVP_CIPHER_CTX_free(ctx->cctx);
  CRYPTO_free(ctx, "crypto/cmac/cmac.c", 91);
}

c_fn int CMAC_CTX_copy(CMAC_CTX * out, const CMAC_CTX * in) {
  int bl;
  if (in->nlast_block == -1)
    return 0;
  if ((bl = EVP_CIPHER_CTX_get_block_size(in->cctx)) == 0)
    return 0;
  if (!EVP_CIPHER_CTX_copy(out->cctx, in->cctx))
    return 0;
  memcpy(out->k1, in->k1, bl);
  memcpy(out->k2, in->k2, bl);
  memcpy(out->tbl, in->tbl, bl);
  memcpy(out->last_block, in->last_block, bl);
  out->nlast_block = in->nlast_block;
  return 1;
}

c_fn int ossl_cmac_init(CMAC_CTX * ctx, const void * key, size_t keylen, const EVP_CIPHER * cipher, const OSSL_PARAM * param) {
  static const unsigned char zero_iv[32] = { 0 };
  int block_len;
  if (key == ((void *)0) && cipher == ((void *)0) && keylen == 0) {
    if (ctx->nlast_block == -1)
      return 0;
    if (!EVP_EncryptInit_ex2(ctx->cctx, ((void *)0), ((void *)0), zero_iv, param))
      return 0;
    block_len = EVP_CIPHER_CTX_get_block_size(ctx->cctx);
    if (block_len == 0)
      return 0;
    memset(ctx->tbl, 0, block_len);
    ctx->nlast_block = 0;
    return 1;
  }
  if (cipher != ((void *)0)) {
    ctx->nlast_block = -1;
    if (!EVP_EncryptInit_ex2(ctx->cctx, cipher, ((void *)0), ((void *)0), param))
      return 0;
  }
  if (key != ((void *)0)) {
    int bl;
    ctx->nlast_block = -1;
    if (EVP_CIPHER_CTX_get0_cipher(ctx->cctx) == ((void *)0))
      return 0;
    if (keylen > 2147483647 || EVP_CIPHER_CTX_set_key_length(ctx->cctx, (int)keylen) <= 0)
      return 0;
    if (!EVP_EncryptInit_ex2(ctx->cctx, ((void *)0), key, zero_iv, param))
      return 0;
    if ((bl = EVP_CIPHER_CTX_get_block_size(ctx->cctx)) < 0)
      return 0;
    if (EVP_Cipher(ctx->cctx, ctx->tbl, zero_iv, bl) <= 0)
      return 0;
    make_kn(ctx->k1, ctx->tbl, bl);
    make_kn(ctx->k2, ctx->k1, bl);
    OPENSSL_cleanse(ctx->tbl, bl);
    if (!EVP_EncryptInit_ex2(ctx->cctx, ((void *)0), ((void *)0), zero_iv, param))
      return 0;
    memset(ctx->tbl, 0, bl);
    ctx->nlast_block = 0;
  }
  return 1;
}

c_fn int CMAC_Init(CMAC_CTX * ctx, const void * key, size_t keylen, const EVP_CIPHER * cipher, ENGINE * impl) {
  if (!__builtin_expect(!!((impl == ((void *)0)) != 0), 1))
    return 0;
  return ossl_cmac_init(ctx, key, keylen, cipher, ((void *)0));
}

c_fn int CMAC_Update(CMAC_CTX * ctx, const void * in, size_t dlen) {
  const unsigned char * data = in;
  int bl;
  size_t max_burst_blocks;
  size_t cipher_blocks;
  unsigned char buf[2048];
  if (ctx->nlast_block == -1)
    return 0;
  if (dlen == 0)
    return 1;
  if ((bl = EVP_CIPHER_CTX_get_block_size(ctx->cctx)) == 0)
    return 0;
  if (ctx->nlast_block > 0) {
    size_t nleft;
    nleft = bl - ctx->nlast_block;
    if (dlen < nleft)
      nleft = dlen;
    memcpy(ctx->last_block + ctx->nlast_block, data, nleft);
    dlen -= nleft;
    ctx->nlast_block += (int)nleft;
    if (dlen == 0)
      return 1;
    data += nleft;
    if (EVP_Cipher(ctx->cctx, ctx->tbl, ctx->last_block, bl) <= 0)
      return 0;
  }
  max_burst_blocks = 2048 / bl;
  cipher_blocks = (dlen - 1) / bl;
  if (max_burst_blocks == 0) {
    while (dlen > (size_t)bl) {
      if (EVP_Cipher(ctx->cctx, ctx->tbl, data, bl) <= 0)
        return 0;
      dlen -= bl;
      data += bl;
    }
  } else {
    while (cipher_blocks > max_burst_blocks) {
      if (EVP_Cipher(ctx->cctx, buf, data, (int)(max_burst_blocks * bl)) <= 0)
        return 0;
      dlen -= max_burst_blocks * bl;
      data += max_burst_blocks * bl;
      cipher_blocks -= max_burst_blocks;
    }
    if (cipher_blocks > 0) {
      if (EVP_Cipher(ctx->cctx, buf, data, (int)(cipher_blocks * bl)) <= 0)
        return 0;
      dlen -= cipher_blocks * bl;
      data += cipher_blocks * bl;
      memcpy(ctx->tbl, &buf[(cipher_blocks - 1) * bl], bl);
    }
  }
  memcpy(ctx->last_block, data, dlen);
  ctx->nlast_block = (int)dlen;
  return 1;
}

c_fn int CMAC_Final(CMAC_CTX * ctx, unsigned char * out, size_t * poutlen) {
  int i;
  int bl;
  int lb;
  if (ctx->nlast_block == -1)
    return 0;
  if ((bl = EVP_CIPHER_CTX_get_block_size(ctx->cctx)) == 0)
    return 0;
  if (poutlen != ((void *)0))
    *poutlen = (size_t)bl;
  if (!out)
    return 1;
  lb = ctx->nlast_block;
  if (lb == bl) {
    for (i = 0; i < bl; i++)
      out[i] = ctx->last_block[i] ^ ctx->k1[i];
  } else {
    ctx->last_block[lb] = 128;
    if (bl - lb > 1)
      memset(ctx->last_block + lb + 1, 0, bl - lb - 1);
    for (i = 0; i < bl; i++)
      out[i] = ctx->last_block[i] ^ ctx->k2[i];
  }
  if (EVP_Cipher(ctx->cctx, out, out, bl) <= 0) {
    OPENSSL_cleanse(out, bl);
    return 0;
  }
  return 1;
}

c_fn int CMAC_resume(CMAC_CTX * ctx) {
  if (ctx->nlast_block == -1)
    return 0;
  return EVP_EncryptInit_ex(ctx->cctx, ((void *)0), ((void *)0), ((void *)0), ctx->tbl);
}

c_tu_end sourceTU

end OpenSSL.CryptoCmac.Cmac
