import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherAesGcmHw

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_aes_gcm_hw.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned long __uintmax_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef __uintmax_t uintmax_t;

c_typedef unsigned long size_t;

c_typedef uintmax_t ossl_uintmax_t;

c_struct aes_key_st {
  unsigned int rd_key[60];
  int rounds;
};

c_typedef struct aes_key_st AES_KEY;

c_proto extern int AES_set_encrypt_key(const unsigned char * userKey, int bits, AES_KEY * key);

c_proto extern void AES_encrypt(const unsigned char * in, unsigned char * out, const AES_KEY * key);

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_global extern unsigned int OPENSSL_ia32cap_P[];

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_typedef void (*ctr128_f)(const unsigned char *, unsigned char *, size_t, const void *, const unsigned char *);

c_fwd struct gcm128_context;

c_typedef struct gcm128_context GCM128_CONTEXT;

c_proto void CRYPTO_gcm128_init(GCM128_CONTEXT * ctx, void * key, block128_f block);

c_proto int CRYPTO_gcm128_encrypt(GCM128_CONTEXT * ctx, const unsigned char * in, unsigned char * out, size_t len);

c_proto int CRYPTO_gcm128_decrypt(GCM128_CONTEXT * ctx, const unsigned char * in, unsigned char * out, size_t len);

c_proto int CRYPTO_gcm128_encrypt_ctr32(GCM128_CONTEXT * ctx, const unsigned char * in, unsigned char * out, size_t len, ctr128_f stream);

c_proto int CRYPTO_gcm128_decrypt_ctr32(GCM128_CONTEXT * ctx, const unsigned char * in, unsigned char * out, size_t len, ctr128_f stream);

c_typedef struct {
  uint64_t hi;
  uint64_t lo;
} u128;

c_typedef void (*gcm_init_fn)(u128 *, const uint64_t *);

c_typedef void (*gcm_ghash_fn)(uint64_t *, const u128 *, const uint8_t *, size_t);

c_typedef void (*gcm_gmult_fn)(uint64_t *, const u128 *);

c_struct gcm_funcs_st {
  gcm_init_fn ginit;
  gcm_ghash_fn ghash;
  gcm_gmult_fn gmult;
};

c_struct gcm128_context {
  union {
    uint64_t u[2];
    uint32_t d[4];
    uint8_t c[16];
    size_t t[2];
  } Yi;
  union {
    uint64_t u[2];
    uint32_t d[4];
    uint8_t c[16];
    size_t t[2];
  } EKi;
  union {
    uint64_t u[2];
    uint32_t d[4];
    uint8_t c[16];
    size_t t[2];
  } EK0;
  union {
    uint64_t u[2];
    uint32_t d[4];
    uint8_t c[16];
    size_t t[2];
  } len;
  union {
    uint64_t u[2];
    uint32_t d[4];
    uint8_t c[16];
    size_t t[2];
  } Xi;
  union {
    uint64_t u[2];
    uint32_t d[4];
    uint8_t c[16];
    size_t t[2];
  } H;
  u128 Htable[16];
  struct gcm_funcs_st funcs;
  unsigned int mres;
  unsigned int ares;
  block128_f block;
  void * key;
  unsigned char Xn[48];
};

c_fwd struct prov_gcm_hw_st;

c_typedef struct prov_gcm_hw_st PROV_GCM_HW;

c_struct prov_gcm_ctx_st {
  unsigned int mode;
  size_t keylen;
  size_t ivlen;
  size_t taglen;
  size_t tls_aad_pad_sz;
  size_t tls_aad_len;
  uint64_t tls_enc_records;
  size_t num;
  size_t bufsz;
  uint64_t flags;
  unsigned int iv_state;
  unsigned int enc : 1;
  unsigned int pad : 1;
  unsigned int key_set : 1;
  unsigned int iv_gen_rand : 1;
  unsigned int iv_gen : 1;
  unsigned char iv[128];
  unsigned char buf[16];
  OSSL_LIB_CTX * libctx;
  const PROV_GCM_HW * hw;
  GCM128_CONTEXT gcm;
  ctr128_f ctr;
};

c_typedef struct prov_gcm_ctx_st PROV_GCM_CTX;

c_typedef int (*OSSL_GCM_setkey_fn)(PROV_GCM_CTX *, const unsigned char *, size_t);

c_typedef int (*OSSL_GCM_setiv_fn)(PROV_GCM_CTX *, const unsigned char *, size_t);

c_typedef int (*OSSL_GCM_aadupdate_fn)(PROV_GCM_CTX *, const unsigned char *, size_t);

c_typedef int (*OSSL_GCM_cipherupdate_fn)(PROV_GCM_CTX *, const unsigned char *, size_t, unsigned char *);

c_typedef int (*OSSL_GCM_cipherfinal_fn)(PROV_GCM_CTX *, unsigned char *);

c_typedef int (*OSSL_GCM_oneshot_fn)(PROV_GCM_CTX *, unsigned char *, size_t, const unsigned char *, size_t, unsigned char *, unsigned char *, size_t);

c_struct prov_gcm_hw_st {
  OSSL_GCM_setkey_fn setkey;
  OSSL_GCM_setiv_fn setiv;
  OSSL_GCM_aadupdate_fn aadupdate;
  OSSL_GCM_cipherupdate_fn cipherupdate;
  OSSL_GCM_cipherfinal_fn cipherfinal;
  OSSL_GCM_oneshot_fn oneshot;
};

c_proto int ossl_gcm_setiv(PROV_GCM_CTX * ctx, const unsigned char * iv, size_t ivlen);

c_proto int ossl_gcm_aad_update(PROV_GCM_CTX * ctx, const unsigned char * aad, size_t aad_len);

c_proto int ossl_gcm_cipher_final(PROV_GCM_CTX * ctx, unsigned char * tag);

c_proto int ossl_gcm_one_shot(PROV_GCM_CTX * ctx, unsigned char * aad, size_t aad_len, const unsigned char * in, size_t in_len, unsigned char * out, unsigned char * tag, size_t tag_len);

c_typedef int (*aes_set_encrypt_key_fn)(const unsigned char *, int, AES_KEY *);

c_typedef void (*aes_block128_f)(const unsigned char *, unsigned char *, const AES_KEY *);

c_proto int vpaes_set_encrypt_key(const unsigned char * userKey, int bits, AES_KEY * key);

c_proto void vpaes_encrypt(const unsigned char * in, unsigned char * out, const AES_KEY * key);

c_proto void ossl_bsaes_ctr32_encrypt_blocks(const unsigned char * in, unsigned char * out, size_t len, const AES_KEY * key, const unsigned char * ivec);

c_proto void aesni_ctr32_encrypt_blocks(const unsigned char * in, unsigned char * out, size_t blocks, const void * key, const unsigned char * ivec);

c_proto size_t aesni_gcm_encrypt(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, uint64_t * Xi);

c_proto size_t aesni_gcm_decrypt(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, uint64_t * Xi);

c_proto void gcm_ghash_avx(uint64_t * Xi, const u128 * Htable, const uint8_t * in, size_t len);

c_struct prov_aes_gcm_ctx_st {
  PROV_GCM_CTX base;
  union {
    double align;
    ossl_uintmax_t align_int;
    void * align_ptr;
    AES_KEY ks;
  } ks;
  union {
    int dummy;
  } plat;
};

c_typedef struct prov_aes_gcm_ctx_st PROV_AES_GCM_CTX;

c_proto int ossl_aes_gcm_hw_initkey(PROV_GCM_CTX * ctx, const unsigned char * key, size_t keylen, aes_set_encrypt_key_fn fn_set_key, aes_block128_f fn_block, ctr128_f fn_ctr);

c_proto int ossl_generic_aes_gcm_cipher_update(PROV_GCM_CTX * ctx, const unsigned char * in, size_t len, unsigned char * out);

c_proto const PROV_GCM_HW * ossl_prov_aes_hw_gcm_aesni(void);

c_fn int ossl_aes_gcm_hw_initkey(PROV_GCM_CTX * ctx, const unsigned char * key, size_t keylen, aes_set_encrypt_key_fn fn_set_key, aes_block128_f fn_block, ctr128_f fn_ctr) {
  PROV_AES_GCM_CTX * actx = (PROV_AES_GCM_CTX *)ctx;
  AES_KEY * ks = &actx->ks.ks;
  int ret = fn_set_key(key, (int)(keylen * 8), ks);
  if (ret < 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_gcm_hw.c", 29, __func__), ERR_set_error)((57), (101), ((void *)0));
    return 0;
  }
  CRYPTO_gcm128_init(&ctx->gcm, ks, (block128_f)fn_block);
  ctx->ctr = fn_ctr;
  ctx->key_set = 1;
  return 1;
}

c_fn static int aes_gcm_initkey(PROV_GCM_CTX * ctx, const unsigned char * key, size_t keylen) {
  if ((OPENSSL_ia32cap_P[1] & (1 << (41 - 32)))) {
    return ossl_aes_gcm_hw_initkey(ctx, key, keylen, AES_set_encrypt_key, AES_encrypt, (ctr128_f)ossl_bsaes_ctr32_encrypt_blocks);
  } else
    if ((OPENSSL_ia32cap_P[1] & (1 << (41 - 32)))) {
      return ossl_aes_gcm_hw_initkey(ctx, key, keylen, vpaes_set_encrypt_key, vpaes_encrypt, ((void *)0));
    } else {
      return ossl_aes_gcm_hw_initkey(ctx, key, keylen, AES_set_encrypt_key, AES_encrypt, ((void *)0));
    }
}

c_fn int ossl_generic_aes_gcm_cipher_update(PROV_GCM_CTX * ctx, const unsigned char * in, size_t len, unsigned char * out) {
  if (ctx->enc) {
    if (ctx->ctr != ((void *)0)) {
      size_t bulk = 0;
      if (len >= 32 && (ctx->ctr == aesni_ctr32_encrypt_blocks && ctx->gcm.funcs.ghash == gcm_ghash_avx)) {
        size_t res = (16 - ctx->gcm.mres) % 16;
        if (CRYPTO_gcm128_encrypt(&ctx->gcm, in, out, res))
          return 0;
        bulk = aesni_gcm_encrypt(in + res, out + res, len - res, ctx->gcm.key, ctx->gcm.Yi.c, ctx->gcm.Xi.u);
        ctx->gcm.len.u[1] += bulk;
        bulk += res;
      }
      if (CRYPTO_gcm128_encrypt_ctr32(&ctx->gcm, in + bulk, out + bulk, len - bulk, ctx->ctr))
        return 0;
    } else {
      if (CRYPTO_gcm128_encrypt(&ctx->gcm, in, out, len))
        return 0;
    }
  } else {
    if (ctx->ctr != ((void *)0)) {
      size_t bulk = 0;
      if (len >= 16 && (ctx->ctr == aesni_ctr32_encrypt_blocks && ctx->gcm.funcs.ghash == gcm_ghash_avx)) {
        size_t res = (16 - ctx->gcm.mres) % 16;
        if (CRYPTO_gcm128_decrypt(&ctx->gcm, in, out, res))
          return 0;
        bulk = aesni_gcm_decrypt(in + res, out + res, len - res, ctx->gcm.key, ctx->gcm.Yi.c, ctx->gcm.Xi.u);
        ctx->gcm.len.u[1] += bulk;
        bulk += res;
      }
      if (CRYPTO_gcm128_decrypt_ctr32(&ctx->gcm, in + bulk, out + bulk, len - bulk, ctx->ctr))
        return 0;
    } else {
      if (CRYPTO_gcm128_decrypt(&ctx->gcm, in, out, len))
        return 0;
    }
  }
  return 1;
}

c_global static const PROV_GCM_HW aes_gcm = { aes_gcm_initkey, ossl_gcm_setiv, ossl_gcm_aad_update, ossl_generic_aes_gcm_cipher_update, ossl_gcm_cipher_final, ossl_gcm_one_shot };

c_fn const PROV_GCM_HW * ossl_prov_aes_hw_gcm(size_t keybits) {
  const PROV_GCM_HW * aes_gcm_hw = ((void *)0);
  aes_gcm_hw = ossl_prov_aes_hw_gcm_aesni();
  if (aes_gcm_hw == ((void *)0))
    aes_gcm_hw = &aes_gcm;
  return aes_gcm_hw;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherAesGcmHw
