import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CiphercommonCcmHw

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/ciphercommon_ccm_hw.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int CRYPTO_memcmp(const void * in_a, const void * in_b, size_t len);

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_typedef void (*ccm128_f)(const unsigned char *, unsigned char *, size_t, const void *, const unsigned char *, unsigned char *);

c_fwd struct ccm128_context;

c_typedef struct ccm128_context CCM128_CONTEXT;

c_proto int CRYPTO_ccm128_setiv(CCM128_CONTEXT * ctx, const unsigned char * nonce, size_t nlen, size_t mlen);

c_proto void CRYPTO_ccm128_aad(CCM128_CONTEXT * ctx, const unsigned char * aad, size_t alen);

c_proto int CRYPTO_ccm128_encrypt(CCM128_CONTEXT * ctx, const unsigned char * inp, unsigned char * out, size_t len);

c_proto int CRYPTO_ccm128_decrypt(CCM128_CONTEXT * ctx, const unsigned char * inp, unsigned char * out, size_t len);

c_proto int CRYPTO_ccm128_encrypt_ccm64(CCM128_CONTEXT * ctx, const unsigned char * inp, unsigned char * out, size_t len, ccm128_f stream);

c_proto int CRYPTO_ccm128_decrypt_ccm64(CCM128_CONTEXT * ctx, const unsigned char * inp, unsigned char * out, size_t len, ccm128_f stream);

c_proto size_t CRYPTO_ccm128_tag(CCM128_CONTEXT * ctx, unsigned char * tag, size_t len);

c_struct ccm128_context {
  union {
    uint64_t u[2];
    uint8_t c[16];
  } nonce;
  union {
    uint64_t u[2];
    uint8_t c[16];
  } cmac;
  uint64_t blocks;
  block128_f block;
  void * key;
};

c_fwd struct prov_ccm_hw_st;

c_typedef struct prov_ccm_hw_st PROV_CCM_HW;

c_struct prov_ccm_st {
  unsigned int enc : 1;
  unsigned int key_set : 1;
  unsigned int iv_set : 1;
  unsigned int tag_set : 1;
  unsigned int len_set : 1;
  size_t l;
  size_t m;
  size_t keylen;
  size_t tls_aad_len;
  size_t tls_aad_pad_sz;
  unsigned char iv[16];
  unsigned char buf[16];
  CCM128_CONTEXT ccm_ctx;
  ccm128_f str;
  const PROV_CCM_HW * hw;
};

c_typedef struct prov_ccm_st PROV_CCM_CTX;

c_typedef int (*OSSL_CCM_setkey_fn)(PROV_CCM_CTX *, const unsigned char *, size_t);

c_typedef int (*OSSL_CCM_setiv_fn)(PROV_CCM_CTX *, const unsigned char *, size_t, size_t);

c_typedef int (*OSSL_CCM_setaad_fn)(PROV_CCM_CTX *, const unsigned char *, size_t);

c_typedef int (*OSSL_CCM_auth_encrypt_fn)(PROV_CCM_CTX *, const unsigned char *, unsigned char *, size_t, unsigned char *, size_t);

c_typedef int (*OSSL_CCM_auth_decrypt_fn)(PROV_CCM_CTX *, const unsigned char *, unsigned char *, size_t, unsigned char *, size_t);

c_typedef int (*OSSL_CCM_gettag_fn)(PROV_CCM_CTX *, unsigned char *, size_t);

c_struct prov_ccm_hw_st {
  OSSL_CCM_setkey_fn setkey;
  OSSL_CCM_setiv_fn setiv;
  OSSL_CCM_setaad_fn setaad;
  OSSL_CCM_auth_encrypt_fn auth_encrypt;
  OSSL_CCM_auth_decrypt_fn auth_decrypt;
  OSSL_CCM_gettag_fn gettag;
};

c_fn int ossl_ccm_generic_setiv(PROV_CCM_CTX * ctx, const unsigned char * nonce, size_t nlen, size_t mlen) {
  return CRYPTO_ccm128_setiv(&ctx->ccm_ctx, nonce, nlen, mlen) == 0;
}

c_fn int ossl_ccm_generic_setaad(PROV_CCM_CTX * ctx, const unsigned char * aad, size_t alen) {
  CRYPTO_ccm128_aad(&ctx->ccm_ctx, aad, alen);
  return 1;
}

c_fn int ossl_ccm_generic_gettag(PROV_CCM_CTX * ctx, unsigned char * tag, size_t tlen) {
  return CRYPTO_ccm128_tag(&ctx->ccm_ctx, tag, tlen) > 0;
}

c_fn int ossl_ccm_generic_auth_encrypt(PROV_CCM_CTX * ctx, const unsigned char * in, unsigned char * out, size_t len, unsigned char * tag, size_t taglen) {
  int rv;
  if (ctx->str != ((void *)0))
    rv = CRYPTO_ccm128_encrypt_ccm64(&ctx->ccm_ctx, in, out, len, ctx->str) == 0;
  else
    rv = CRYPTO_ccm128_encrypt(&ctx->ccm_ctx, in, out, len) == 0;
  if (rv == 1 && tag != ((void *)0))
    rv = (CRYPTO_ccm128_tag(&ctx->ccm_ctx, tag, taglen) > 0);
  return rv;
}

c_fn int ossl_ccm_generic_auth_decrypt(PROV_CCM_CTX * ctx, const unsigned char * in, unsigned char * out, size_t len, unsigned char * expected_tag, size_t taglen) {
  int rv = 0;
  if (ctx->str != ((void *)0))
    rv = CRYPTO_ccm128_decrypt_ccm64(&ctx->ccm_ctx, in, out, len, ctx->str) == 0;
  else
    rv = CRYPTO_ccm128_decrypt(&ctx->ccm_ctx, in, out, len) == 0;
  if (rv) {
    unsigned char tag[16];
    if (!CRYPTO_ccm128_tag(&ctx->ccm_ctx, tag, taglen) || CRYPTO_memcmp(tag, expected_tag, taglen) != 0)
      rv = 0;
  }
  if (rv == 0)
    OPENSSL_cleanse(out, len);
  return rv;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CiphercommonCcmHw
