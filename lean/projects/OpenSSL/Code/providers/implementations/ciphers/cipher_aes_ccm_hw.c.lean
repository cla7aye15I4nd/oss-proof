import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherAesCcmHw

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_aes_ccm_hw.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned long __uintmax_t;

c_typedef __uint8_t uint8_t;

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

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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

c_typedef int (*aes_set_encrypt_key_fn)(const unsigned char *, int, AES_KEY *);

c_typedef void (*aes_block128_f)(const unsigned char *, unsigned char *, const AES_KEY *);

c_proto int vpaes_set_encrypt_key(const unsigned char * userKey, int bits, AES_KEY * key);

c_proto void vpaes_encrypt(const unsigned char * in, unsigned char * out, const AES_KEY * key);

c_struct prov_aes_ccm_ctx_st {
  PROV_CCM_CTX base;
  union {
    double align;
    ossl_uintmax_t align_int;
    void * align_ptr;
    struct {
      unsigned char pad[16];
      AES_KEY ks;
    } ks;
  } ccm;
};

c_typedef struct prov_aes_ccm_ctx_st PROV_AES_CCM_CTX;

c_proto int ossl_cipher_set_ccm_aes_initkey(PROV_CCM_CTX * ctx, const unsigned char * key, size_t keylen, aes_set_encrypt_key_fn fn_set_key, aes_block128_f fn_block, ccm128_f fn_ccm_enc, ccm128_f fn_ccm_dec);

c_proto const PROV_CCM_HW * ossl_prov_aes_hw_ccm_aesni(void);

c_fn int ossl_cipher_set_ccm_aes_initkey(PROV_CCM_CTX * ctx, const unsigned char * key, size_t keylen, aes_set_encrypt_key_fn fn_set_key, aes_block128_f fn_block, ccm128_f fn_ccm_enc, ccm128_f fn_ccm_dec) {
  PROV_AES_CCM_CTX * actx = (PROV_AES_CCM_CTX *)ctx;
  AES_KEY * ks = &actx->ccm.ks.ks;
  int ret = fn_set_key(key, (int)(keylen * 8), ks);
  if (ret < 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_ccm_hw.c", 30, __func__), ERR_set_error)((57), (101), ((void *)0));
    return 0;
  }
  CRYPTO_ccm128_init(&ctx->ccm_ctx, (unsigned int)ctx->m, (unsigned int)ctx->l, ks, (block128_f)fn_block);
  ctx->str = ctx->enc ? fn_ccm_enc : fn_ccm_dec;
  ctx->key_set = 1;
  return 1;
}

c_fn static int ccm_generic_aes_initkey(PROV_CCM_CTX * ctx, const unsigned char * key, size_t keylen) {
  if ((OPENSSL_ia32cap_P[1] & (1 << (41 - 32)))) {
    return ossl_cipher_set_ccm_aes_initkey(ctx, key, keylen, vpaes_set_encrypt_key, vpaes_encrypt, ((void *)0), ((void *)0));
  }
  return ossl_cipher_set_ccm_aes_initkey(ctx, key, keylen, AES_set_encrypt_key, AES_encrypt, ((void *)0), ((void *)0));
}

c_global static const PROV_CCM_HW aes_ccm = { ccm_generic_aes_initkey, ossl_ccm_generic_setiv, ossl_ccm_generic_setaad, ossl_ccm_generic_auth_encrypt, ossl_ccm_generic_auth_decrypt, ossl_ccm_generic_gettag };

c_fn const PROV_CCM_HW * ossl_prov_aes_hw_ccm(size_t keybits) {
  const PROV_CCM_HW * aes_ccm_hw = ((void *)0);
  aes_ccm_hw = ossl_prov_aes_hw_ccm_aesni();
  if (aes_ccm_hw != ((void *)0))
    return aes_ccm_hw;
  return &aes_ccm;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherAesCcmHw
