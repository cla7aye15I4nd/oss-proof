import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoModes.Siv128

open C99

c_tu_begin sourceTU "crypto/modes/siv128.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int64_t int64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

c_fwd struct evp_mac_st;

c_typedef struct evp_mac_st EVP_MAC;

c_fwd struct evp_mac_ctx_st;

c_typedef struct evp_mac_ctx_st EVP_MAC_CTX;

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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto const char * EVP_CIPHER_get0_name(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_CTX_copy(EVP_CIPHER_CTX * out, const EVP_CIPHER_CTX * in);

c_proto int EVP_EncryptInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv);

c_proto int EVP_EncryptUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto int EVP_CipherInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv, int enc);

c_proto EVP_CIPHER_CTX * EVP_CIPHER_CTX_new(void);

c_proto void EVP_CIPHER_CTX_free(EVP_CIPHER_CTX * c);

c_proto EVP_MAC * EVP_MAC_fetch(OSSL_LIB_CTX * libctx, const char * algorithm, const char * properties);

c_proto int EVP_MAC_up_ref(EVP_MAC * mac);

c_proto void EVP_MAC_free(EVP_MAC * mac);

c_proto EVP_MAC_CTX * EVP_MAC_CTX_new(EVP_MAC * mac);

c_proto void EVP_MAC_CTX_free(EVP_MAC_CTX * ctx);

c_proto EVP_MAC_CTX * EVP_MAC_CTX_dup(const EVP_MAC_CTX * src);

c_proto int EVP_MAC_init(EVP_MAC_CTX * ctx, const unsigned char * key, size_t keylen, const OSSL_PARAM * params);

c_proto int EVP_MAC_update(EVP_MAC_CTX * ctx, const unsigned char * data, size_t datalen);

c_proto int EVP_MAC_final(EVP_MAC_CTX * ctx, unsigned char * out, size_t * outl, size_t outsize);

c_global extern const char *const OSSL_MAC_PARAM_cipher;

c_union siv_block_u {
  uint64_t word[2];
  unsigned char byte[16];
};

c_typedef union siv_block_u SIV_BLOCK;

c_struct siv128_context {
  SIV_BLOCK d;
  SIV_BLOCK tag;
  EVP_CIPHER_CTX * cipher_ctx;
  EVP_MAC * mac;
  EVP_MAC_CTX * mac_ctx_init;
  int final_ret;
  int crypto_ok;
};

c_typedef struct siv128_context SIV128_CONTEXT;

c_proto int ossl_siv128_init(SIV128_CONTEXT * ctx, const unsigned char * key, int klen, const EVP_CIPHER * cbc, const EVP_CIPHER * ctr, OSSL_LIB_CTX * libctx, const char * propq);

c_fn static inline uint32_t rotl8(uint32_t x) {
  return (x << 8) | (x >> 24);
}

c_fn static inline uint32_t rotr8(uint32_t x) {
  return (x >> 8) | (x << 24);
}

c_fn static inline uint64_t byteswap8(uint64_t x) {
  uint32_t high = (uint32_t)(x >> 32);
  uint32_t low = (uint32_t)x;
  high = (rotl8(high) & 16711935) | (rotr8(high) & 4278255360U);
  low = (rotl8(low) & 16711935) | (rotr8(low) & 4278255360U);
  return ((uint64_t)low) << 32 | (uint64_t)high;
}

c_fn static inline uint64_t siv128_getword(const SIV_BLOCK * b, size_t i) {
  const int ossl_is_little_endian = 1234 == 1234;
  if ((ossl_is_little_endian))
    return byteswap8(b->word[i]);
  return b->word[i];
}

c_fn static inline void siv128_putword(SIV_BLOCK * b, size_t i, uint64_t x) {
  const int ossl_is_little_endian = 1234 == 1234;
  if ((ossl_is_little_endian))
    b->word[i] = byteswap8(x);
  else
    b->word[i] = x;
}

c_fn static inline void siv128_xorblock(SIV_BLOCK * x, const SIV_BLOCK * y) {
  x->word[0] ^= y->word[0];
  x->word[1] ^= y->word[1];
}

c_fn static inline void siv128_dbl(SIV_BLOCK * b) {
  uint64_t high = siv128_getword(b, 0);
  uint64_t low = siv128_getword(b, 1);
  uint64_t high_carry = high & (((uint64_t)1) << 63);
  uint64_t low_carry = low & (((uint64_t)1) << 63);
  int64_t low_mask = -((int64_t)(high_carry >> 63)) & 135;
  uint64_t high_mask = low_carry >> 63;
  high = (high << 1) | high_mask;
  low = (low << 1) ^ (uint64_t)low_mask;
  siv128_putword(b, 0, high);
  siv128_putword(b, 1, low);
}

c_fn static inline int siv128_do_s2v_p(SIV128_CONTEXT * ctx, SIV_BLOCK * out, const unsigned char * in, size_t len) {
  SIV_BLOCK t;
  size_t out_len = (sizeof((out->byte)));
  EVP_MAC_CTX * mac_ctx;
  int ret = 0;
  if (len > 0 && (in == ((void *)0) || out == ((void *)0)))
    return 0;
  mac_ctx = EVP_MAC_CTX_dup(ctx->mac_ctx_init);
  if (mac_ctx == ((void *)0))
    return 0;
  if (len >= 16) {
    if (!EVP_MAC_update(mac_ctx, in, len - 16))
      goto err;
    memcpy(&t, in + (len - 16), 16);
    siv128_xorblock(&t, &ctx->d);
    if (!EVP_MAC_update(mac_ctx, t.byte, 16))
      goto err;
  } else {
    memset(&t, 0, (sizeof((t))));
    if (len > 0)
      memcpy(&t, in, len);
    t.byte[len] = 128;
    siv128_dbl(&ctx->d);
    siv128_xorblock(&t, &ctx->d);
    if (!EVP_MAC_update(mac_ctx, t.byte, 16))
      goto err;
  }
  if (!EVP_MAC_final(mac_ctx, out->byte, &out_len, (sizeof((out->byte)))) || out_len != 16)
    goto err;
  ret = 1;
  err:
  EVP_MAC_CTX_free(mac_ctx);
  return ret;
}

c_fn static inline int siv128_do_encrypt(EVP_CIPHER_CTX * ctx, unsigned char * out, const unsigned char * in, size_t len, SIV_BLOCK * icv) {
  int out_len = (int)len;
  if (!EVP_CipherInit_ex(ctx, ((void *)0), ((void *)0), ((void *)0), icv->byte, 1))
    return 0;
  return EVP_EncryptUpdate(ctx, out, &out_len, in, out_len);
}

c_fn SIV128_CONTEXT * ossl_siv128_new(const unsigned char * key, int klen, EVP_CIPHER * cbc, EVP_CIPHER * ctr, OSSL_LIB_CTX * libctx, const char * propq) {
  SIV128_CONTEXT * ctx;
  int ret;
  if ((ctx = CRYPTO_malloc((sizeof((*ctx))), "crypto/modes/siv128.c", 153)) != ((void *)0)) {
    ret = ossl_siv128_init(ctx, key, klen, cbc, ctr, libctx, propq);
    if (ret)
      return ctx;
    CRYPTO_free(ctx, "crypto/modes/siv128.c", 157);
  }
  return ((void *)0);
}

c_fn int ossl_siv128_init(SIV128_CONTEXT * ctx, const unsigned char * key, int klen, const EVP_CIPHER * cbc, const EVP_CIPHER * ctr, OSSL_LIB_CTX * libctx, const char * propq) {
  static const unsigned char zero[16] = { 0 };
  size_t out_len = 16;
  EVP_MAC_CTX * mac_ctx = ((void *)0);
  OSSL_PARAM params[2];
  const char * cbc_name;
  if (ctx == ((void *)0))
    return 0;
  memset(&ctx->d, 0, (sizeof((ctx->d))));
  if (key == ((void *)0)) {
    if (ctx->mac_ctx_init == ((void *)0) || (mac_ctx = EVP_MAC_CTX_dup(ctx->mac_ctx_init)) == ((void *)0) || !EVP_MAC_update(mac_ctx, zero, (sizeof((zero)))) || !EVP_MAC_final(mac_ctx, ctx->d.byte, &out_len, (sizeof((ctx->d.byte))))) {
      EVP_MAC_CTX_free(mac_ctx);
      return 0;
    }
    EVP_MAC_CTX_free(mac_ctx);
    ctx->final_ret = -1;
    ctx->crypto_ok = 1;
    return 1;
  }
  EVP_CIPHER_CTX_free(ctx->cipher_ctx);
  EVP_MAC_CTX_free(ctx->mac_ctx_init);
  EVP_MAC_free(ctx->mac);
  ctx->mac = ((void *)0);
  ctx->cipher_ctx = ((void *)0);
  ctx->mac_ctx_init = ((void *)0);
  if (cbc == ((void *)0) || ctr == ((void *)0))
    return 0;
  cbc_name = EVP_CIPHER_get0_name(cbc);
  params[0] = OSSL_PARAM_construct_utf8_string(OSSL_MAC_PARAM_cipher, (char *)cbc_name, 0);
  params[1] = OSSL_PARAM_construct_end();
  if ((ctx->cipher_ctx = EVP_CIPHER_CTX_new()) == ((void *)0) || (ctx->mac = EVP_MAC_fetch(libctx, "CMAC", propq)) == ((void *)0) || (ctx->mac_ctx_init = EVP_MAC_CTX_new(ctx->mac)) == ((void *)0) || !EVP_MAC_init(ctx->mac_ctx_init, key, klen, params) || !EVP_EncryptInit_ex(ctx->cipher_ctx, ctr, ((void *)0), key + klen, ((void *)0)) || (mac_ctx = EVP_MAC_CTX_dup(ctx->mac_ctx_init)) == ((void *)0) || !EVP_MAC_update(mac_ctx, zero, (sizeof((zero)))) || !EVP_MAC_final(mac_ctx, ctx->d.byte, &out_len, (sizeof((ctx->d.byte))))) {
    EVP_CIPHER_CTX_free(ctx->cipher_ctx);
    ctx->cipher_ctx = ((void *)0);
    EVP_MAC_CTX_free(ctx->mac_ctx_init);
    ctx->mac_ctx_init = ((void *)0);
    EVP_MAC_CTX_free(mac_ctx);
    EVP_MAC_free(ctx->mac);
    ctx->mac = ((void *)0);
    return 0;
  }
  EVP_MAC_CTX_free(mac_ctx);
  ctx->final_ret = -1;
  ctx->crypto_ok = 1;
  return 1;
}

c_fn int ossl_siv128_copy_ctx(SIV128_CONTEXT * dest, SIV128_CONTEXT * src) {
  memcpy(&dest->d, &src->d, (sizeof((src->d))));
  if (dest->cipher_ctx == ((void *)0)) {
    dest->cipher_ctx = EVP_CIPHER_CTX_new();
    if (dest->cipher_ctx == ((void *)0))
      return 0;
  }
  if (!EVP_CIPHER_CTX_copy(dest->cipher_ctx, src->cipher_ctx))
    return 0;
  EVP_MAC_CTX_free(dest->mac_ctx_init);
  dest->mac_ctx_init = EVP_MAC_CTX_dup(src->mac_ctx_init);
  if (dest->mac_ctx_init == ((void *)0))
    return 0;
  dest->mac = src->mac;
  if (dest->mac != ((void *)0))
    EVP_MAC_up_ref(dest->mac);
  return 1;
}

c_fn int ossl_siv128_aad(SIV128_CONTEXT * ctx, const unsigned char * aad, size_t len) {
  SIV_BLOCK mac_out;
  size_t out_len = 16;
  EVP_MAC_CTX * mac_ctx;
  siv128_dbl(&ctx->d);
  if ((mac_ctx = EVP_MAC_CTX_dup(ctx->mac_ctx_init)) == ((void *)0) || !EVP_MAC_update(mac_ctx, aad, len) || !EVP_MAC_final(mac_ctx, mac_out.byte, &out_len, (sizeof((mac_out.byte)))) || out_len != 16) {
    EVP_MAC_CTX_free(mac_ctx);
    return 0;
  }
  EVP_MAC_CTX_free(mac_ctx);
  siv128_xorblock(&ctx->d, &mac_out);
  return 1;
}

c_fn int ossl_siv128_encrypt(SIV128_CONTEXT * ctx, const unsigned char * in, unsigned char * out, size_t len) {
  SIV_BLOCK q;
  int ret = 0;
  int final_ret_value = -1;
  if (ctx->crypto_ok == 0)
    goto end;
  ctx->crypto_ok.-;
  if (!siv128_do_s2v_p(ctx, &q, in, len))
    goto end;
  memcpy(ctx->tag.byte, &q, 16);
  q.byte[8] &= 127;
  q.byte[12] &= 127;
  if (!siv128_do_encrypt(ctx->cipher_ctx, out, in, len, &q))
    goto end;
  ret = 1;
  final_ret_value = 0;
  end:
  ctx->final_ret = final_ret_value;
  return ret;
}

c_fn int ossl_siv128_decrypt(SIV128_CONTEXT * ctx, const unsigned char * in, unsigned char * out, size_t len) {
  unsigned char * p;
  SIV_BLOCK t;
  SIV_BLOCK q;
  int i;
  int ret = 0;
  int final_ret_value = -1;
  if (ctx->crypto_ok == 0)
    goto end;
  ctx->crypto_ok.-;
  memcpy(&q, ctx->tag.byte, 16);
  q.byte[8] &= 127;
  q.byte[12] &= 127;
  if (!siv128_do_encrypt(ctx->cipher_ctx, out, in, len, &q) || !siv128_do_s2v_p(ctx, &t, out, len))
    goto end;
  p = ctx->tag.byte;
  for (i = 0; i < 16; i++)
    t.byte[i] ^= p[i];
  if ((t.word[0] | t.word[1]) != 0) {
    OPENSSL_cleanse(out, len);
    goto end;
  }
  ret = 1;
  final_ret_value = 0;
  end:
  ctx->final_ret = final_ret_value;
  return ret;
}

c_fn int ossl_siv128_finish(SIV128_CONTEXT * ctx) {
  return ctx->final_ret;
}

c_fn int ossl_siv128_set_tag(SIV128_CONTEXT * ctx, const unsigned char * tag, size_t len) {
  if (len != 16)
    return 0;
  memcpy(ctx->tag.byte, tag, len);
  return 1;
}

c_fn int ossl_siv128_get_tag(SIV128_CONTEXT * ctx, unsigned char * tag, size_t len) {
  if (len != 16)
    return 0;
  memcpy(tag, ctx->tag.byte, len);
  return 1;
}

c_fn int ossl_siv128_cleanup(SIV128_CONTEXT * ctx) {
  if (ctx != ((void *)0)) {
    EVP_CIPHER_CTX_free(ctx->cipher_ctx);
    ctx->cipher_ctx = ((void *)0);
    EVP_MAC_CTX_free(ctx->mac_ctx_init);
    ctx->mac_ctx_init = ((void *)0);
    EVP_MAC_free(ctx->mac);
    ctx->mac = ((void *)0);
    OPENSSL_cleanse(&ctx->d, (sizeof((ctx->d))));
    OPENSSL_cleanse(&ctx->tag, (sizeof((ctx->tag))));
    ctx->final_ret = -1;
    ctx->crypto_ok = 1;
  }
  return 1;
}

c_fn int ossl_siv128_speed(SIV128_CONTEXT * ctx, int arg) {
  ctx->crypto_ok = (arg == 1) ? -1 : 1;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoModes.Siv128
