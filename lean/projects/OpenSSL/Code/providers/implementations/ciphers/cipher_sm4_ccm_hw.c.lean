import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherSm4CcmHw

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_sm4_ccm_hw.c"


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

c_struct SM4_KEY_st {
  uint32_t rk[32];
};

c_typedef struct SM4_KEY_st SM4_KEY;

c_proto int ossl_sm4_set_key(const uint8_t * key, SM4_KEY * ks);

c_proto void ossl_sm4_encrypt(const uint8_t * in, uint8_t * out, const SM4_KEY * ks);

c_global extern unsigned int OPENSSL_ia32cap_P[];

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_typedef void (*ccm128_f)(const unsigned char *, unsigned char *, size_t, const void *, const unsigned char *, unsigned char *);

c_fwd struct ccm128_context;

c_typedef struct ccm128_context CCM128_CONTEXT;

c_proto void CRYPTO_ccm128_init(CCM128_CONTEXT * ctx, unsigned int M, unsigned int L, void * key, block128_f block);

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

c_proto int ossl_ccm_generic_setiv(PROV_CCM_CTX * ctx, const unsigned char * nonce, size_t nlen, size_t mlen);

c_proto int ossl_ccm_generic_setaad(PROV_CCM_CTX * ctx, const unsigned char * aad, size_t alen);

c_proto int ossl_ccm_generic_gettag(PROV_CCM_CTX * ctx, unsigned char * tag, size_t tlen);

c_proto int ossl_ccm_generic_auth_encrypt(PROV_CCM_CTX * ctx, const unsigned char * in, unsigned char * out, size_t len, unsigned char * tag, size_t taglen);

c_proto int ossl_ccm_generic_auth_decrypt(PROV_CCM_CTX * ctx, const unsigned char * in, unsigned char * out, size_t len, unsigned char * expected_tag, size_t taglen);

c_proto int hw_x86_64_sm4_set_key(const unsigned char * userKey, SM4_KEY * key);

c_proto void hw_x86_64_sm4_encrypt(const unsigned char * in, unsigned char * out, const SM4_KEY * key);

c_struct prov_sm4_ccm_ctx_st {
  PROV_CCM_CTX base;
  union {
    double align;
    ossl_uintmax_t align_int;
    void * align_ptr;
    SM4_KEY ks;
  } ks;
};

c_typedef struct prov_sm4_ccm_ctx_st PROV_SM4_CCM_CTX;

c_fn static int ccm_sm4_initkey(PROV_CCM_CTX * ctx, const unsigned char * key, size_t keylen) {
  PROV_SM4_CCM_CTX * actx = (PROV_SM4_CCM_CTX *)ctx;
  {
    ossl_sm4_set_key(key, &actx->ks.ks);
    CRYPTO_ccm128_init(&ctx->ccm_ctx, (unsigned int)ctx->m, (unsigned int)ctx->l, &actx->ks.ks, (block128_f)ossl_sm4_encrypt);
    ctx->str = ctx->enc ? (ccm128_f)((void *)0) : (ccm128_f)((void *)0);
    ctx->key_set = 1;
    ;
  }
  return 1;
}

c_global static const PROV_CCM_HW ccm_sm4 = { ccm_sm4_initkey, ossl_ccm_generic_setiv, ossl_ccm_generic_setaad, ossl_ccm_generic_auth_encrypt, ossl_ccm_generic_auth_decrypt, ossl_ccm_generic_gettag };

c_fn static int hw_x86_64_sm4_ccm_initkey(PROV_CCM_CTX * ctx, const unsigned char * key, size_t keylen) {
  PROV_SM4_CCM_CTX * actx = (PROV_SM4_CCM_CTX *)ctx;
  hw_x86_64_sm4_set_key(key, &actx->ks.ks);
  CRYPTO_ccm128_init(&ctx->ccm_ctx, (unsigned int)ctx->m, (unsigned int)ctx->l, &actx->ks.ks, (block128_f)hw_x86_64_sm4_encrypt);
  ctx->str = ctx->enc ? (ccm128_f)((void *)0) : (ccm128_f)((void *)0);
  ctx->key_set = 1;
  ;
  return 1;
}

c_global static const PROV_CCM_HW hw_x86_64_sm4_ccm = { hw_x86_64_sm4_ccm_initkey, ossl_ccm_generic_setiv, ossl_ccm_generic_setaad, ossl_ccm_generic_auth_encrypt, ossl_ccm_generic_auth_decrypt, ossl_ccm_generic_gettag };

c_fn const PROV_CCM_HW * ossl_prov_sm4_hw_ccm(size_t keybits) {
  if (((OPENSSL_ia32cap_P[2] & (1 << 5)) && (OPENSSL_ia32cap_P[5] & (1 << 2))))
    return &hw_x86_64_sm4_ccm;
  else
    return &ccm_sm4;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherSm4CcmHw
