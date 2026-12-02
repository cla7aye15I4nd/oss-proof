import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherAesHwAesni

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_aes_hw_aesni.c"


c_typedef unsigned long size_t;

c_struct aes_key_st {
  unsigned int rd_key[60];
  int rounds;
};

c_typedef struct aes_key_st AES_KEY;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned long __uintmax_t;

c_typedef long __ssize_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef __uintmax_t uintmax_t;

c_typedef __ssize_t ssize_t;

c_typedef ssize_t ossl_ssize_t;

c_typedef uintmax_t ossl_uintmax_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_proto int CRYPTO_memcmp(const void * in_a, const void * in_b, size_t len);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_global extern unsigned int OPENSSL_ia32cap_P[];

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_typedef void (*cbc128_f)(const unsigned char *, unsigned char *, size_t, const void *, unsigned char *, int);

c_typedef void (*ecb128_f)(const unsigned char *, unsigned char *, size_t, const void *, int);

c_typedef void (*ctr128_f)(const unsigned char *, unsigned char *, size_t, const void *, const unsigned char *);

c_typedef void (*ccm128_f)(const unsigned char *, unsigned char *, size_t, const void *, const unsigned char *, unsigned char *);

c_fwd struct gcm128_context;

c_typedef struct gcm128_context GCM128_CONTEXT;

c_fwd struct ccm128_context;

c_typedef struct ccm128_context CCM128_CONTEXT;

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

c_fwd struct prov_cipher_hw_st;

c_typedef struct prov_cipher_hw_st PROV_CIPHER_HW;

c_fwd struct prov_cipher_ctx_st;

c_typedef struct prov_cipher_ctx_st PROV_CIPHER_CTX;

c_typedef_fn int PROV_CIPHER_HW_FN(PROV_CIPHER_CTX *, unsigned char *, const unsigned char *, size_t);

c_struct prov_cipher_ctx_st {
  unsigned char oiv[16];
  unsigned char buf[16];
  unsigned char iv[16];
  block128_f block;
  union {
    cbc128_f cbc;
    ctr128_f ctr;
    ecb128_f ecb;
  } stream;
  unsigned int mode;
  size_t keylen;
  size_t ivlen;
  size_t blocksize;
  size_t bufsz;
  unsigned int cts_mode;
  unsigned int pad : 1;
  unsigned int enc : 1;
  unsigned int iv_set : 1;
  unsigned int key_set : 1;
  unsigned int updated : 1;
  unsigned int variable_keylength : 1;
  unsigned int inverse_cipher : 1;
  unsigned int use_bits : 1;
  unsigned int tlsversion;
  unsigned char * tlsmac;
  int alloced;
  size_t tlsmacsize;
  int removetlspad;
  size_t removetlsfixed;
  unsigned int num;
  const PROV_CIPHER_HW * hw;
  const void * ks;
  OSSL_LIB_CTX * libctx;
};

c_struct prov_cipher_hw_st {
  int (*init)(PROV_CIPHER_CTX *, const uint8_t *, size_t);
  PROV_CIPHER_HW_FN * cipher;
  void (*copyctx)(PROV_CIPHER_CTX *, const PROV_CIPHER_CTX *);
};

c_proto int ossl_cipher_hw_generic_ofb128(PROV_CIPHER_CTX * arg0, unsigned char * arg1, const unsigned char * arg2, size_t arg3);

c_proto int ossl_cipher_hw_generic_cfb128(PROV_CIPHER_CTX * arg0, unsigned char * arg1, const unsigned char * arg2, size_t arg3);

c_proto int ossl_cipher_hw_generic_cfb8(PROV_CIPHER_CTX * arg0, unsigned char * arg1, const unsigned char * arg2, size_t arg3);

c_proto int ossl_cipher_hw_generic_cfb1(PROV_CIPHER_CTX * arg0, unsigned char * arg1, const unsigned char * arg2, size_t arg3);

c_proto int ossl_cipher_hw_generic_ctr(PROV_CIPHER_CTX * arg0, unsigned char * arg1, const unsigned char * arg2, size_t arg3);

c_typedef int (*aes_set_encrypt_key_fn)(const unsigned char *, int, AES_KEY *);

c_typedef void (*aes_block128_f)(const unsigned char *, unsigned char *, const AES_KEY *);

c_proto void ossl_aes_ctr_vaes(const unsigned char * in, unsigned char * out, size_t length, const AES_KEY * key, unsigned char * counter, unsigned char * ecount_buf, unsigned int * num);

c_proto int ossl_aes_ctr_vaes_eligible(void);

c_proto void ossl_aes_cbc_vaes_decrypt(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, int enc);

c_proto int ossl_aes_cbc_vaes_eligible(void);

c_proto int aesni_set_encrypt_key(const unsigned char * userKey, int bits, AES_KEY * key);

c_proto int aesni_set_decrypt_key(const unsigned char * userKey, int bits, AES_KEY * key);

c_proto void ossl_aes_cfb128_vaes_enc(const unsigned char * in, unsigned char * out, size_t len, const AES_KEY * ks, const unsigned char * ivec, ossl_ssize_t * num);

c_proto void ossl_aes_cfb128_vaes_dec(const unsigned char * in, unsigned char * out, size_t len, const AES_KEY * ks, const unsigned char * ivec, ossl_ssize_t * num);

c_proto int ossl_aes_cfb128_vaes_eligible(void);

c_proto void aesni_encrypt(const unsigned char * in, unsigned char * out, const AES_KEY * key);

c_proto void aesni_decrypt(const unsigned char * in, unsigned char * out, const AES_KEY * key);

c_proto void aesni_ecb_encrypt(const unsigned char * in, unsigned char * out, size_t length, const AES_KEY * key, int enc);

c_proto void aesni_cbc_encrypt(const unsigned char * in, unsigned char * out, size_t length, const AES_KEY * key, unsigned char * ivec, int enc);

c_proto void aesni_ctr32_encrypt_blocks(const unsigned char * in, unsigned char * out, size_t blocks, const void * key, const unsigned char * ivec);

c_proto void aesni_xts_encrypt(const unsigned char * in, unsigned char * out, size_t length, const AES_KEY * key1, const AES_KEY * key2, const unsigned char * iv);

c_proto void aesni_xts_decrypt(const unsigned char * in, unsigned char * out, size_t length, const AES_KEY * key1, const AES_KEY * key2, const unsigned char * iv);

c_proto int aesni_xts_avx512_eligible(void);

c_proto void aesni_xts_128_encrypt_avx512(const unsigned char * inp, unsigned char * out, size_t len, const AES_KEY * key1, const AES_KEY * key2, const unsigned char * iv);

c_proto void aesni_xts_128_decrypt_avx512(const unsigned char * inp, unsigned char * out, size_t len, const AES_KEY * key1, const AES_KEY * key2, const unsigned char * iv);

c_proto void aesni_xts_256_encrypt_avx512(const unsigned char * inp, unsigned char * out, size_t len, const AES_KEY * key1, const AES_KEY * key2, const unsigned char * iv);

c_proto void aesni_xts_256_decrypt_avx512(const unsigned char * inp, unsigned char * out, size_t len, const AES_KEY * key1, const AES_KEY * key2, const unsigned char * iv);

c_proto void aesni_ccm64_encrypt_blocks(const unsigned char * in, unsigned char * out, size_t blocks, const void * key, const unsigned char * ivec, unsigned char * cmac);

c_proto void aesni_ccm64_decrypt_blocks(const unsigned char * in, unsigned char * out, size_t blocks, const void * key, const unsigned char * ivec, unsigned char * cmac);

c_enum aes_modes {
  AES_MODE_ECB = 1,
  AES_MODE_CBC,
  AES_MODE_CFB128,
  AES_MODE_CFB8,
  AES_MODE_CFB1,
  AES_MODE_OFB128,
  AES_MODE_CTR
};

c_proto int ossl_cipher_set_aes_initkey(PROV_CIPHER_CTX * ctx, const unsigned char * key, size_t keylen, aes_set_encrypt_key_fn fn_set_key, aes_block128_f fn_block, ecb128_f fn_ecb, cbc128_f fn_cbc, ctr128_f fn_ctr);

c_proto void ossl_cipher_aes_copyctx(PROV_CIPHER_CTX * dst, const PROV_CIPHER_CTX * src);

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

c_proto int ossl_cipher_set_ccm_aes_initkey(PROV_CCM_CTX * ctx, const unsigned char * key, size_t keylen, aes_set_encrypt_key_fn fn_set_key, aes_block128_f fn_block, ccm128_f fn_ccm_enc, ccm128_f fn_ccm_dec);

c_typedef void (*OSSL_xts_stream_fn)(const unsigned char *, unsigned char *, size_t, const AES_KEY *, const AES_KEY *, const unsigned char *);

c_proto int ossl_cipher_set_aes_xts_initkey(PROV_CIPHER_CTX * ctx, const unsigned char * key, size_t keylen, aes_set_encrypt_key_fn fn_set_enc_key, aes_set_encrypt_key_fn fn_set_dec_key, aes_block128_f fn_block_enc, aes_block128_f fn_block_dec, OSSL_xts_stream_fn fn_stream_enc, OSSL_xts_stream_fn fn_stream_dec);

c_proto void ossl_cipher_hw_aes_xts_copyctx(PROV_CIPHER_CTX * dst, const PROV_CIPHER_CTX * src);

c_fn static int cipher_hw_aesni_initkey(PROV_CIPHER_CTX * ctx, const unsigned char * key, size_t keylen) {
  if ((ctx->mode == 1 || ctx->mode == 2) && !ctx->enc) {
    return ossl_cipher_set_aes_initkey(ctx, key, keylen, aesni_set_decrypt_key, aesni_decrypt, ((void *)0), (cbc128_f)aesni_cbc_encrypt, ((void *)0));
  } else {
    return ossl_cipher_set_aes_initkey(ctx, key, keylen, aesni_set_encrypt_key, aesni_encrypt, ((void *)0), (cbc128_f)aesni_cbc_encrypt, (ctr128_f)aesni_ctr32_encrypt_blocks);
  }
}

c_fn static int cipher_hw_aesni_ecb(PROV_CIPHER_CTX * ctx, unsigned char * out, const unsigned char * in, size_t len) {
  if (len < ctx->blocksize)
    return 1;
  aesni_ecb_encrypt(in, out, len, ctx->ks, ctx->enc);
  return 1;
}

c_global static const PROV_CIPHER_HW aesni_ecb = { cipher_hw_aesni_initkey, cipher_hw_aesni_ecb, ossl_cipher_aes_copyctx };

c_fn static int cipher_hw_aesni_cbc(PROV_CIPHER_CTX * ctx, unsigned char * out, const unsigned char * in, size_t len) {
  aesni_cbc_encrypt(in, out, len, ctx->ks, ctx->iv, ctx->enc);
  return 1;
}

c_global static const PROV_CIPHER_HW aesni_cbc = { cipher_hw_aesni_initkey, cipher_hw_aesni_cbc, ossl_cipher_aes_copyctx };

c_fn static int aes_cbc_vaes_wrapper(PROV_CIPHER_CTX * ctx, unsigned char * out, const unsigned char * in, size_t len) {
  if (!ctx->enc && len >= 256) {
    ossl_aes_cbc_vaes_decrypt(in, out, len, ctx->ks, ctx->iv, ctx->enc);
    return 1;
  }
  aesni_cbc_encrypt(in, out, len, ctx->ks, ctx->iv, ctx->enc);
  return 1;
}

c_global static const PROV_CIPHER_HW aesni_vaes_cbc = { cipher_hw_aesni_initkey, aes_cbc_vaes_wrapper, ossl_cipher_aes_copyctx };

c_fn static int aes_cfb128_vaes_encdec_wrapper(PROV_CIPHER_CTX * ctx, unsigned char * out, const unsigned char * in, size_t len) {
  ossl_ssize_t num;
  num = (ossl_ssize_t)ctx->num;
  if (num < 0) {
    ctx->num = -1;
    return 1;
  }
  if (ctx->enc)
    ossl_aes_cfb128_vaes_enc(in, out, len, ctx->ks, ctx->iv, &num);
  else
    ossl_aes_cfb128_vaes_dec(in, out, len, ctx->ks, ctx->iv, &num);
  ctx->num = (int)num;
  return 1;
}

c_global static const PROV_CIPHER_HW aesni_vaes_cfb128 = { cipher_hw_aesni_initkey, aes_cfb128_vaes_encdec_wrapper, ossl_cipher_aes_copyctx };

c_global static const PROV_CIPHER_HW aesni_cfb128 = { cipher_hw_aesni_initkey, ossl_cipher_hw_generic_cfb128, ossl_cipher_aes_copyctx };

c_global static const PROV_CIPHER_HW aesni_cfb8 = { cipher_hw_aesni_initkey, ossl_cipher_hw_generic_cfb8, ossl_cipher_aes_copyctx };

c_global static const PROV_CIPHER_HW aesni_cfb1 = { cipher_hw_aesni_initkey, ossl_cipher_hw_generic_cfb1, ossl_cipher_aes_copyctx };

c_global static const PROV_CIPHER_HW aesni_ofb128 = { cipher_hw_aesni_initkey, ossl_cipher_hw_generic_ofb128, ossl_cipher_aes_copyctx };

c_fn static int aes_ctr_vaes_wrapper(PROV_CIPHER_CTX * ctx, unsigned char * out, const unsigned char * in, size_t len) {
  const AES_KEY * key = (const AES_KEY *)ctx->ks;
  unsigned int num;
  if (len >= 64) {
    num = ctx->num;
    ossl_aes_ctr_vaes(in, out, len, key, ctx->iv, ctx->buf, &num);
    ctx->num = num;
    return 1;
  }
  return ossl_cipher_hw_generic_ctr(ctx, out, in, len);
}

c_global static const PROV_CIPHER_HW aesni_vaes_ctr = { cipher_hw_aesni_initkey, aes_ctr_vaes_wrapper, ossl_cipher_aes_copyctx };

c_global static const PROV_CIPHER_HW aesni_ctr = { cipher_hw_aesni_initkey, ossl_cipher_hw_generic_ctr, ossl_cipher_aes_copyctx };

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_aesni(enum aes_modes mode) {
  if ((OPENSSL_ia32cap_P[1] & (1 << (57 - 32)))) {
    switch (mode) {
    case AES_MODE_ECB:
      return &aesni_ecb;
    case AES_MODE_CBC:
      if (ossl_aes_cbc_vaes_eligible())
        return &aesni_vaes_cbc;
    return &aesni_cbc;
    case AES_MODE_CFB128:
      if (ossl_aes_cfb128_vaes_eligible())
        return &aesni_vaes_cfb128;
    return &aesni_cfb128;
    case AES_MODE_CFB8:
      return &aesni_cfb8;
    case AES_MODE_CFB1:
      return &aesni_cfb1;
    case AES_MODE_OFB128:
      return &aesni_ofb128;
    case AES_MODE_CTR:
      if (ossl_aes_ctr_vaes_eligible())
        return &aesni_vaes_ctr;
    return &aesni_ctr;
    default:
      return ((void *)0);
    }
  }
  return ((void *)0);
}

c_fn static int aesni_gcm_initkey(PROV_GCM_CTX * ctx, const unsigned char * key, size_t keylen) {
  return ossl_aes_gcm_hw_initkey(ctx, key, keylen, aesni_set_encrypt_key, aesni_encrypt, aesni_ctr32_encrypt_blocks);
}

c_global static const PROV_GCM_HW aesni_gcm = { aesni_gcm_initkey, ossl_gcm_setiv, ossl_gcm_aad_update, ossl_generic_aes_gcm_cipher_update, ossl_gcm_cipher_final, ossl_gcm_one_shot };

c_proto int ossl_vaes_vpclmulqdq_capable(void);

c_proto void ossl_aes_gcm_encrypt_avx512(const void * ks, void * gcm128ctx, unsigned int * pblocklen, const unsigned char * in, size_t len, unsigned char * out);

c_proto void ossl_aes_gcm_decrypt_avx512(const void * ks, void * gcm128ctx, unsigned int * pblocklen, const unsigned char * in, size_t len, unsigned char * out);

c_proto void ossl_aes_gcm_init_avx512(const void * ks, void * gcm128ctx);

c_proto void ossl_aes_gcm_setiv_avx512(const void * ks, void * gcm128ctx, const unsigned char * iv, size_t ivlen);

c_proto void ossl_aes_gcm_update_aad_avx512(void * gcm128ctx, const unsigned char * aad, size_t aadlen);

c_proto void ossl_aes_gcm_finalize_avx512(void * gcm128ctx, unsigned int pblocklen);

c_proto void ossl_gcm_gmult_avx512(uint64_t * Xi, const void * gcm128ctx);

c_fn static int vaes_gcm_setkey(PROV_GCM_CTX * ctx, const unsigned char * key, size_t keylen) {
  GCM128_CONTEXT * gcmctx = &ctx->gcm;
  PROV_AES_GCM_CTX * actx = (PROV_AES_GCM_CTX *)ctx;
  AES_KEY * ks = &actx->ks.ks;
  aesni_set_encrypt_key(key, (int)(keylen * 8), ks);
  memset(gcmctx, 0, (sizeof((*gcmctx))));
  gcmctx->key = ks;
  ctx->key_set = 1;
  ossl_aes_gcm_init_avx512(ks, gcmctx);
  return 1;
}

c_fn static int vaes_gcm_setiv(PROV_GCM_CTX * ctx, const unsigned char * iv, size_t ivlen) {
  GCM128_CONTEXT * gcmctx = &ctx->gcm;
  gcmctx->Yi.u[0] = 0;
  gcmctx->Yi.u[1] = 0;
  gcmctx->Xi.u[0] = 0;
  gcmctx->Xi.u[1] = 0;
  gcmctx->len.u[0] = 0;
  gcmctx->len.u[1] = 0;
  gcmctx->ares = 0;
  gcmctx->mres = 0;
  if (ivlen > (1ULL << 61))
    return 0;
  ossl_aes_gcm_setiv_avx512(gcmctx->key, gcmctx, iv, ivlen);
  return 1;
}

c_fn static int vaes_gcm_aadupdate(PROV_GCM_CTX * ctx, const unsigned char * aad, size_t aad_len) {
  GCM128_CONTEXT * gcmctx = &ctx->gcm;
  uint64_t alen = gcmctx->len.u[0];
  unsigned int ares;
  size_t i;
  size_t lenBlks;
  if (gcmctx->len.u[1] > 0)
    return -2;
  alen += aad_len;
  if ((alen > (1ULL << 61)) || (alen < aad_len))
    return 0;
  gcmctx->len.u[0] = alen;
  ares = gcmctx->ares;
  if (ares > 0) {
    while (ares > 0 && aad_len > 0) {
      gcmctx->Xi.c[15 - ares] ^= *(aad++);
      .-aad_len;
      ares = (ares + 1) % 16;
    }
    if (ares == 0) {
      ossl_gcm_gmult_avx512(gcmctx->Xi.u, gcmctx);
    } else {
      gcmctx->ares = ares;
      return 1;
    }
  }
  lenBlks = aad_len & ((size_t)(-16));
  if (lenBlks > 0) {
    ossl_aes_gcm_update_aad_avx512(gcmctx, aad, lenBlks);
    aad += lenBlks;
    aad_len -= lenBlks;
  }
  if (aad_len > 0) {
    ares = (unsigned int)aad_len;
    for (i = 0; i < aad_len; i++)
      gcmctx->Xi.c[15 - i] ^= aad[i];
  }
  gcmctx->ares = ares;
  return 1;
}

c_fn static int vaes_gcm_cipherupdate(PROV_GCM_CTX * ctx, const unsigned char * in, size_t len, unsigned char * out) {
  GCM128_CONTEXT * gcmctx = &ctx->gcm;
  uint64_t mlen = gcmctx->len.u[1];
  mlen += len;
  if (mlen > ((1ULL << 36) - 32) || (mlen < len))
    return 0;
  gcmctx->len.u[1] = mlen;
  if (gcmctx->ares > 0) {
    ossl_gcm_gmult_avx512(gcmctx->Xi.u, gcmctx);
    gcmctx->ares = 0;
  }
  if (ctx->enc)
    ossl_aes_gcm_encrypt_avx512(gcmctx->key, gcmctx, &gcmctx->mres, in, len, out);
  else
    ossl_aes_gcm_decrypt_avx512(gcmctx->key, gcmctx, &gcmctx->mres, in, len, out);
  return 1;
}

c_fn static int vaes_gcm_cipherfinal(PROV_GCM_CTX * ctx, unsigned char * tag) {
  GCM128_CONTEXT * gcmctx = &ctx->gcm;
  unsigned int * res = &gcmctx->mres;
  if (gcmctx->ares > 0)
    res = &gcmctx->ares;
  ossl_aes_gcm_finalize_avx512(gcmctx, *res);
  if (ctx->enc) {
    ctx->taglen = 16;
    memcpy(tag, gcmctx->Xi.c, ctx->taglen <= (sizeof((gcmctx->Xi.c))) ? ctx->taglen : (sizeof((gcmctx->Xi.c))));
    *res = 0;
  } else {
    return !CRYPTO_memcmp(gcmctx->Xi.c, tag, ctx->taglen);
  }
  return 1;
}

c_global static const PROV_GCM_HW vaes_gcm = { vaes_gcm_setkey, vaes_gcm_setiv, vaes_gcm_aadupdate, vaes_gcm_cipherupdate, vaes_gcm_cipherfinal, ossl_gcm_one_shot };

c_fn const PROV_GCM_HW * ossl_prov_aes_hw_gcm_aesni(void) {
  if (ossl_vaes_vpclmulqdq_capable())
    return &vaes_gcm;
  if ((OPENSSL_ia32cap_P[1] & (1 << (57 - 32))))
    return &aesni_gcm;
  return ((void *)0);
}

c_fn static int ccm_aesni_initkey(PROV_CCM_CTX * ctx, const unsigned char * key, size_t keylen) {
  return ossl_cipher_set_ccm_aes_initkey(ctx, key, keylen, aesni_set_encrypt_key, aesni_encrypt, aesni_ccm64_encrypt_blocks, aesni_ccm64_decrypt_blocks);
}

c_global static const PROV_CCM_HW aesni_ccm = { ccm_aesni_initkey, ossl_ccm_generic_setiv, ossl_ccm_generic_setaad, ossl_ccm_generic_auth_encrypt, ossl_ccm_generic_auth_decrypt, ossl_ccm_generic_gettag };

c_fn const PROV_CCM_HW * ossl_prov_aes_hw_ccm_aesni(void) {
  if ((OPENSSL_ia32cap_P[1] & (1 << (57 - 32))))
    return &aesni_ccm;
  return ((void *)0);
}

c_fn static int cipher_hw_aesni_xts_initkey(PROV_CIPHER_CTX * ctx, const unsigned char * key, size_t keylen) {
  void (*aesni_xts_enc)(const unsigned char *, unsigned char *, size_t, const AES_KEY *, const AES_KEY *, const unsigned char *);
  void (*aesni_xts_dec)(const unsigned char *, unsigned char *, size_t, const AES_KEY *, const AES_KEY *, const unsigned char *);
  aesni_xts_enc = aesni_xts_encrypt;
  aesni_xts_dec = aesni_xts_decrypt;
  if (aesni_xts_avx512_eligible()) {
    if (keylen == 64) {
      aesni_xts_enc = aesni_xts_256_encrypt_avx512;
      aesni_xts_dec = aesni_xts_256_decrypt_avx512;
    } else
      if (keylen == 32) {
        aesni_xts_enc = aesni_xts_128_encrypt_avx512;
        aesni_xts_dec = aesni_xts_128_decrypt_avx512;
      }
  }
  return ossl_cipher_set_aes_xts_initkey(ctx, key, keylen, aesni_set_encrypt_key, aesni_set_decrypt_key, aesni_encrypt, aesni_decrypt, aesni_xts_enc, aesni_xts_dec);
}

c_global static const PROV_CIPHER_HW aesni_xts = { cipher_hw_aesni_xts_initkey, ((void *)0), ossl_cipher_hw_aes_xts_copyctx };

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_aes_xts_aesni(void) {
  if ((OPENSSL_ia32cap_P[1] & (1 << (57 - 32))))
    return &aesni_xts;
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherAesHwAesni
