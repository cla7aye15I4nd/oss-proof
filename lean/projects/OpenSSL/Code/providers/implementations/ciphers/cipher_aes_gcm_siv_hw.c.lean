import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherAesGcmSivHw

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_aes_gcm_siv_hw.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int64_t int64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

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

c_proto void * CRYPTO_realloc(void * addr, size_t num, const char * file, int line);

c_proto int CRYPTO_memcmp(const void * in_a, const void * in_b, size_t len);

c_proto EVP_CIPHER * EVP_CIPHER_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_CIPHER_free(EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_CTX_copy(EVP_CIPHER_CTX * out, const EVP_CIPHER_CTX * in);

c_proto int EVP_EncryptInit_ex2(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, const unsigned char * key, const unsigned char * iv, const OSSL_PARAM * params);

c_proto int EVP_EncryptUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto EVP_CIPHER_CTX * EVP_CIPHER_CTX_new(void);

c_proto void EVP_CIPHER_CTX_free(EVP_CIPHER_CTX * c);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef struct {
  uint64_t hi;
  uint64_t lo;
} u128;

c_struct prov_cipher_hw_aes_gcm_siv_st {
  int (*initkey)(void *);
  int (*cipher)(void *, unsigned char *, const unsigned char *, size_t);
  int (*dup_ctx)(void *, void *);
  void (*clean_ctx)(void *);
};

c_typedef struct prov_cipher_hw_aes_gcm_siv_st PROV_CIPHER_HW_AES_GCM_SIV;

c_struct prov_aes_gcm_siv_ctx_st {
  EVP_CIPHER_CTX * ecb_ctx;
  const PROV_CIPHER_HW_AES_GCM_SIV * hw;
  uint8_t * aad;
  OSSL_LIB_CTX * libctx;
  OSSL_PROVIDER * provctx;
  size_t aad_len;
  size_t key_len;
  uint8_t key_gen_key[32];
  uint8_t msg_enc_key[32];
  uint8_t msg_auth_key[16];
  uint8_t tag[16];
  uint8_t user_tag[16];
  uint8_t nonce[12];
  u128 Htable[16];
  unsigned int enc : 1;
  unsigned int have_user_tag : 1;
  unsigned int generated_tag : 1;
  unsigned int used_enc : 1;
  unsigned int used_dec : 1;
  unsigned int speed : 1;
};

c_typedef struct prov_aes_gcm_siv_ctx_st PROV_AES_GCM_SIV_CTX;

c_proto void ossl_polyval_ghash_init(u128 * Htable, const uint64_t * H);

c_proto void ossl_polyval_ghash_hash(const u128 * Htable, uint8_t * tag, const uint8_t * inp, size_t len);

c_fn static inline uint32_t GSWAP4(uint32_t n) {
  return (((n & 255) << 24) | ((n & 65280) << 8) | ((n & 16711680) >> 8) | ((n & 4278190080U) >> 24));
}

c_fn static inline uint64_t GSWAP8(uint64_t n) {
  uint64_t result;
  result = GSWAP4(n & 4294967295U);
  result <<= 32;
  return result | GSWAP4(n >> 32);
}

c_proto static int aes_gcm_siv_ctr32(PROV_AES_GCM_SIV_CTX * ctx, const unsigned char * init_counter, unsigned char * out, const unsigned char * in, size_t len);

c_union c2lean_anon_1 {
  uint32_t counter;
  uint8_t block[16];
};

c_fn static int aes_gcm_siv_initkey(void * vctx) {
  PROV_AES_GCM_SIV_CTX * ctx = (PROV_AES_GCM_SIV_CTX *)vctx;
  uint8_t output[16];
  uint32_t counter = 0;
  size_t i;
  union c2lean_anon_1 data;
  int out_len;
  EVP_CIPHER * ecb = ((void *)0);
  const int ossl_is_little_endian = 1234 == 1234;
  switch (ctx->key_len) {
  case 16:
    ecb = EVP_CIPHER_fetch(ctx->libctx, "AES-128-ECB", ((void *)0));
  break;
  case 24:
    ecb = EVP_CIPHER_fetch(ctx->libctx, "AES-192-ECB", ((void *)0));
  break;
  case 32:
    ecb = EVP_CIPHER_fetch(ctx->libctx, "AES-256-ECB", ((void *)0));
  break;
  default:
    goto err;
  }
  if (ctx->ecb_ctx == ((void *)0) && (ctx->ecb_ctx = EVP_CIPHER_CTX_new()) == ((void *)0))
    goto err;
  if (!EVP_EncryptInit_ex2(ctx->ecb_ctx, ecb, ctx->key_gen_key, ((void *)0), ((void *)0)))
    goto err;
  memset(&data, 0, (sizeof((data))));
  memcpy(&data.block[(sizeof((data.counter)))], ctx->nonce, 12);
  ctx->generated_tag = 0;
  memset(ctx->tag, 0, 16);
  for (i = 0; i < 16; i += 8) {
    if ((ossl_is_little_endian)) {
      data.counter = counter;
    } else {
      data.counter = GSWAP4(counter);
    }
    out_len = 16;
    if (!EVP_EncryptUpdate(ctx->ecb_ctx, output, &out_len, data.block, 16))
      goto err;
    memcpy(&ctx->msg_auth_key[i], output, 8);
    counter++;
  }
  for (i = 0; i < ctx->key_len; i += 8) {
    if ((ossl_is_little_endian)) {
      data.counter = counter;
    } else {
      data.counter = GSWAP4(counter);
    }
    out_len = 16;
    if (!EVP_EncryptUpdate(ctx->ecb_ctx, output, &out_len, data.block, 16))
      goto err;
    memcpy(&ctx->msg_enc_key[i], output, 8);
    counter++;
  }
  if (!EVP_EncryptInit_ex2(ctx->ecb_ctx, ecb, ctx->msg_enc_key, ((void *)0), ((void *)0)))
    goto err;
  ctx->used_enc = 0;
  ctx->used_dec = 0;
  EVP_CIPHER_free(ecb);
  return 1;
  err:
  EVP_CIPHER_CTX_free(ctx->ecb_ctx);
  EVP_CIPHER_free(ecb);
  ctx->ecb_ctx = ((void *)0);
  return 0;
}

c_fn static int aes_gcm_siv_aad(PROV_AES_GCM_SIV_CTX * ctx, const unsigned char * aad, size_t len) {
  size_t to_alloc;
  uint8_t * ptr;
  uint64_t len64;
  if (len == 0)
    return 1;
  to_alloc = (((ctx->aad_len + len) + 15) & ~15);
  len64 = to_alloc;
  if (len64 > ((uint64_t)1 << 36))
    return 0;
  ptr = CRYPTO_realloc(ctx->aad, to_alloc, "providers/implementations/ciphers/cipher_aes_gcm_siv_hw.c", 125);
  if (ptr == ((void *)0))
    return 0;
  ctx->aad = ptr;
  memcpy(&ctx->aad[ctx->aad_len], aad, len);
  ctx->aad_len += len;
  if (to_alloc > ctx->aad_len)
    memset(&ctx->aad[ctx->aad_len], 0, to_alloc - ctx->aad_len);
  return 1;
}

c_fn static int aes_gcm_siv_encrypt(PROV_AES_GCM_SIV_CTX * ctx, const unsigned char * in, unsigned char * out, size_t len) {
  uint64_t len_blk[2];
  uint8_t S_s[16];
  uint8_t counter_block[16];
  uint8_t padding[16];
  size_t i;
  int64_t len64 = len;
  int out_len;
  int error = 0;
  const int ossl_is_little_endian = 1234 == 1234;
  ctx->generated_tag = 0;
  if (len64 > ((int64_t)1 << 36))
    return 0;
  if ((ossl_is_little_endian)) {
    len_blk[0] = (uint64_t)ctx->aad_len * 8;
    len_blk[1] = (uint64_t)len * 8;
  } else {
    len_blk[0] = GSWAP8((uint64_t)ctx->aad_len * 8);
    len_blk[1] = GSWAP8((uint64_t)len * 8);
  }
  memset(S_s, 0, 16);
  ossl_polyval_ghash_init(ctx->Htable, (const uint64_t *)ctx->msg_auth_key);
  if (ctx->aad != ((void *)0)) {
    ossl_polyval_ghash_hash(ctx->Htable, S_s, ctx->aad, (((ctx->aad_len) + 15) & ~15));
  }
  if (((len) & ~15) > 0)
    ossl_polyval_ghash_hash(ctx->Htable, S_s, in, ((len) & ~15));
  if (!(((len) & 15) == 0)) {
    memset(padding, 0, (sizeof((padding))));
    memcpy(padding, &in[((len) & ~15)], ((len) & 15));
    ossl_polyval_ghash_hash(ctx->Htable, S_s, padding, (sizeof((padding))));
  }
  ossl_polyval_ghash_hash(ctx->Htable, S_s, (uint8_t *)len_blk, (sizeof((len_blk))));
  for (i = 0; i < 12; i++)
    S_s[i] ^= ctx->nonce[i];
  S_s[16 - 1] &= 127;
  out_len = (sizeof((ctx->tag)));
  error |= !EVP_EncryptUpdate(ctx->ecb_ctx, ctx->tag, &out_len, S_s, (sizeof((S_s))));
  memcpy(counter_block, ctx->tag, 16);
  counter_block[16 - 1] |= 128;
  error |= !aes_gcm_siv_ctr32(ctx, counter_block, out, in, len);
  ctx->generated_tag = !error;
  ctx->used_enc = 1;
  return !error;
}

c_fn static int aes_gcm_siv_decrypt(PROV_AES_GCM_SIV_CTX * ctx, const unsigned char * in, unsigned char * out, size_t len) {
  uint8_t counter_block[16];
  uint64_t len_blk[2];
  uint8_t S_s[16];
  size_t i;
  uint64_t padding[2];
  int64_t len64 = len;
  int out_len;
  int error = 0;
  const int ossl_is_little_endian = 1234 == 1234;
  ctx->generated_tag = 0;
  if (len64 > ((int64_t)1 << 36))
    return 0;
  memcpy(counter_block, ctx->user_tag, (sizeof((counter_block))));
  counter_block[16 - 1] |= 128;
  error |= !aes_gcm_siv_ctr32(ctx, counter_block, out, in, len);
  if ((ossl_is_little_endian)) {
    len_blk[0] = (uint64_t)ctx->aad_len * 8;
    len_blk[1] = (uint64_t)len * 8;
  } else {
    len_blk[0] = GSWAP8((uint64_t)ctx->aad_len * 8);
    len_blk[1] = GSWAP8((uint64_t)len * 8);
  }
  memset(S_s, 0, 16);
  ossl_polyval_ghash_init(ctx->Htable, (const uint64_t *)ctx->msg_auth_key);
  if (ctx->aad != ((void *)0)) {
    ossl_polyval_ghash_hash(ctx->Htable, S_s, ctx->aad, (((ctx->aad_len) + 15) & ~15));
  }
  if (((len) & ~15) > 0)
    ossl_polyval_ghash_hash(ctx->Htable, S_s, out, ((len) & ~15));
  if (!(((len) & 15) == 0)) {
    padding[0] = padding[1] = 0;
    memcpy(padding, &out[((len) & ~15)], ((len) & 15));
    ossl_polyval_ghash_hash(ctx->Htable, S_s, (uint8_t *)padding, (sizeof((padding))));
  }
  ossl_polyval_ghash_hash(ctx->Htable, S_s, (uint8_t *)len_blk, 16);
  for (i = 0; i < 12; i++)
    S_s[i] ^= ctx->nonce[i];
  S_s[16 - 1] &= 127;
  out_len = (sizeof((ctx->tag)));
  error |= !EVP_EncryptUpdate(ctx->ecb_ctx, ctx->tag, &out_len, S_s, (sizeof((S_s))));
  ctx->generated_tag = !error;
  ctx->used_dec = 1;
  return !error;
}

c_fn static int aes_gcm_siv_finish(PROV_AES_GCM_SIV_CTX * ctx) {
  int ret = 0;
  if (ctx->enc) {
    if (ctx->generated_tag == 0 && aes_gcm_siv_encrypt(ctx, ((void *)0), ((void *)0), 0) == 0)
      return 0;
    return ctx->generated_tag;
  }
  if (ctx->generated_tag == 0 && aes_gcm_siv_decrypt(ctx, ((void *)0), ((void *)0), 0) == 0)
    return 0;
  ret = CRYPTO_memcmp(ctx->tag, ctx->user_tag, (sizeof((ctx->tag)))) == 0;
  ret &= ctx->have_user_tag;
  if (ret == 0 && ctx->have_user_tag)
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_gcm_siv_hw.c", 278, __func__), ERR_set_error)((57), (100), ((void *)0));
  return ret;
}

c_fn static int aes_gcm_siv_cipher(void * vctx, unsigned char * out, const unsigned char * in, size_t len) {
  PROV_AES_GCM_SIV_CTX * ctx = (PROV_AES_GCM_SIV_CTX *)vctx;
  if (ctx->ecb_ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_gcm_siv_hw.c", 288, __func__), ERR_set_error)((57), (114), ((void *)0));
    return 0;
  }
  if (in == ((void *)0))
    return aes_gcm_siv_finish(ctx);
  if (!ctx->speed && (ctx->used_enc || ctx->used_dec)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_gcm_siv_hw.c", 304, __func__), ERR_set_error)((57), (240), ((void *)0));
    return 0;
  }
  if (out == ((void *)0))
    return aes_gcm_siv_aad(ctx, in, len);
  if (ctx->enc)
    return aes_gcm_siv_encrypt(ctx, in, out, len);
  return aes_gcm_siv_decrypt(ctx, in, out, len);
}

c_fn static void aes_gcm_siv_clean_ctx(void * vctx) {
  PROV_AES_GCM_SIV_CTX * ctx = (PROV_AES_GCM_SIV_CTX *)vctx;
  EVP_CIPHER_CTX_free(ctx->ecb_ctx);
  ctx->ecb_ctx = ((void *)0);
}

c_fn static int aes_gcm_siv_dup_ctx(void * vdst, void * vsrc) {
  PROV_AES_GCM_SIV_CTX * dst = (PROV_AES_GCM_SIV_CTX *)vdst;
  PROV_AES_GCM_SIV_CTX * src = (PROV_AES_GCM_SIV_CTX *)vsrc;
  dst->ecb_ctx = ((void *)0);
  if (src->ecb_ctx != ((void *)0)) {
    if ((dst->ecb_ctx = EVP_CIPHER_CTX_new()) == ((void *)0))
      goto err;
    if (!EVP_CIPHER_CTX_copy(dst->ecb_ctx, src->ecb_ctx))
      goto err;
  }
  return 1;
  err:
  EVP_CIPHER_CTX_free(dst->ecb_ctx);
  dst->ecb_ctx = ((void *)0);
  return 0;
}

c_global static const PROV_CIPHER_HW_AES_GCM_SIV aes_gcm_siv_hw = { aes_gcm_siv_initkey, aes_gcm_siv_cipher, aes_gcm_siv_dup_ctx, aes_gcm_siv_clean_ctx };

c_fn const PROV_CIPHER_HW_AES_GCM_SIV * ossl_prov_cipher_hw_aes_gcm_siv(size_t keybits) {
  return &aes_gcm_siv_hw;
}

c_union c2lean_anon_2 {
  uint32_t x32[4];
  uint8_t x8[16];
};

c_fn static int aes_gcm_siv_ctr32(PROV_AES_GCM_SIV_CTX * ctx, const unsigned char * init_counter, unsigned char * out, const unsigned char * in, size_t len) {
  uint8_t keystream[16];
  int out_len;
  size_t i;
  size_t j;
  size_t todo;
  uint32_t counter;
  int error = 0;
  union c2lean_anon_2 block;
  const int ossl_is_little_endian = 1234 == 1234;
  memcpy(&block, init_counter, (sizeof((block))));
  if ((!ossl_is_little_endian)) {
    counter = GSWAP4(block.x32[0]);
  }
  for (i = 0; i < len; i += (sizeof((block)))) {
    out_len = 16;
    error |= !EVP_EncryptUpdate(ctx->ecb_ctx, keystream, &out_len, (uint8_t *)&block, (sizeof((block))));
    if ((ossl_is_little_endian)) {
      block.x32[0]++;
    } else {
      counter++;
      block.x32[0] = GSWAP4(counter);
    }
    todo = len - i;
    if (todo > (sizeof((keystream))))
      todo = (sizeof((keystream)));
    for (j = 0; j < todo; j++)
      out[i + j] = in[i + j] ^ keystream[j];
  }
  return !error;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherAesGcmSivHw
