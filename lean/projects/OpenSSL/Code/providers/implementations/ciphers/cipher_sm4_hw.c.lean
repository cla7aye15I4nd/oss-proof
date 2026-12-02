import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherSm4Hw

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_sm4_hw.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uintmax_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uintmax_t uintmax_t;

c_typedef uintmax_t ossl_uintmax_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_global extern unsigned int OPENSSL_ia32cap_P[];

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_typedef void (*cbc128_f)(const unsigned char *, unsigned char *, size_t, const void *, unsigned char *, int);

c_typedef void (*ecb128_f)(const unsigned char *, unsigned char *, size_t, const void *, int);

c_typedef void (*ctr128_f)(const unsigned char *, unsigned char *, size_t, const void *, const unsigned char *);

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

c_proto int ossl_cipher_hw_generic_cbc(PROV_CIPHER_CTX * arg0, unsigned char * arg1, const unsigned char * arg2, size_t arg3);

c_proto int ossl_cipher_hw_generic_ecb(PROV_CIPHER_CTX * arg0, unsigned char * arg1, const unsigned char * arg2, size_t arg3);

c_proto int ossl_cipher_hw_generic_ofb128(PROV_CIPHER_CTX * arg0, unsigned char * arg1, const unsigned char * arg2, size_t arg3);

c_proto int ossl_cipher_hw_generic_cfb128(PROV_CIPHER_CTX * arg0, unsigned char * arg1, const unsigned char * arg2, size_t arg3);

c_proto int ossl_cipher_hw_generic_ctr(PROV_CIPHER_CTX * arg0, unsigned char * arg1, const unsigned char * arg2, size_t arg3);

c_struct SM4_KEY_st {
  uint32_t rk[32];
};

c_typedef struct SM4_KEY_st SM4_KEY;

c_proto int ossl_sm4_set_key(const uint8_t * key, SM4_KEY * ks);

c_proto void ossl_sm4_encrypt(const uint8_t * in, uint8_t * out, const SM4_KEY * ks);

c_proto void ossl_sm4_decrypt(const uint8_t * in, uint8_t * out, const SM4_KEY * ks);

c_proto int hw_x86_64_sm4_set_key(const unsigned char * userKey, SM4_KEY * key);

c_proto void hw_x86_64_sm4_encrypt(const unsigned char * in, unsigned char * out, const SM4_KEY * key);

c_proto void hw_x86_64_sm4_decrypt(const unsigned char * in, unsigned char * out, const SM4_KEY * key);

c_struct prov_cast_ctx_st {
  PROV_CIPHER_CTX base;
  union {
    double align;
    ossl_uintmax_t align_int;
    void * align_ptr;
    SM4_KEY ks;
  } ks;
};

c_typedef struct prov_cast_ctx_st PROV_SM4_CTX;

c_fn static int cipher_hw_sm4_initkey(PROV_CIPHER_CTX * ctx, const unsigned char * key, size_t keylen) {
  PROV_SM4_CTX * sctx = (PROV_SM4_CTX *)ctx;
  SM4_KEY * ks = &sctx->ks.ks;
  ctx->ks = ks;
  if (ctx->enc || (ctx->mode != 1 && ctx->mode != 2)) {
    {
      ossl_sm4_set_key(key, ks);
      ctx->block = (block128_f)ossl_sm4_encrypt;
    }
  } else {
    {
      ossl_sm4_set_key(key, ks);
      ctx->block = (block128_f)ossl_sm4_decrypt;
    }
  }
  return 1;
}

c_fn static void cipher_hw_sm4_copyctx(PROV_CIPHER_CTX * dst, const PROV_CIPHER_CTX * src) {
  PROV_SM4_CTX * sctx = (PROV_SM4_CTX *)src;
  PROV_SM4_CTX * dctx = (PROV_SM4_CTX *)dst;
  *dctx = *sctx;
  dst->ks = &dctx->ks.ks;
}

c_fn static int cipher_hw_x86_64_sm4_initkey(PROV_CIPHER_CTX * ctx, const unsigned char * key, size_t keylen) {
  PROV_SM4_CTX * sctx = (PROV_SM4_CTX *)ctx;
  SM4_KEY * ks = &sctx->ks.ks;
  ctx->ks = ks;
  hw_x86_64_sm4_set_key(key, ks);
  if (ctx->enc || (ctx->mode != 1 && ctx->mode != 2)) {
    ctx->block = (block128_f)hw_x86_64_sm4_encrypt;
    ctx->stream.cbc = ((void *)0);
  } else {
    ctx->block = (block128_f)hw_x86_64_sm4_decrypt;
    ctx->stream.cbc = ((void *)0);
  }
  return 1;
}

c_global static const PROV_CIPHER_HW sm4_cbc = { cipher_hw_sm4_initkey, ossl_cipher_hw_generic_cbc, cipher_hw_sm4_copyctx };

c_global static const PROV_CIPHER_HW hw_x86_64_sm4_cbc = { cipher_hw_x86_64_sm4_initkey, ossl_cipher_hw_generic_cbc, cipher_hw_sm4_copyctx };

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_sm4_cbc(size_t keybits) {
  if (((OPENSSL_ia32cap_P[2] & (1 << 5)) && (OPENSSL_ia32cap_P[5] & (1 << 2))))
    return &hw_x86_64_sm4_cbc;
  return &sm4_cbc;
}

c_global static const PROV_CIPHER_HW sm4_ecb = { cipher_hw_sm4_initkey, ossl_cipher_hw_generic_ecb, cipher_hw_sm4_copyctx };

c_global static const PROV_CIPHER_HW hw_x86_64_sm4_ecb = { cipher_hw_x86_64_sm4_initkey, ossl_cipher_hw_generic_ecb, cipher_hw_sm4_copyctx };

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_sm4_ecb(size_t keybits) {
  if (((OPENSSL_ia32cap_P[2] & (1 << 5)) && (OPENSSL_ia32cap_P[5] & (1 << 2))))
    return &hw_x86_64_sm4_ecb;
  return &sm4_ecb;
}

c_global static const PROV_CIPHER_HW sm4_ofb128 = { cipher_hw_sm4_initkey, ossl_cipher_hw_generic_ofb128, cipher_hw_sm4_copyctx };

c_global static const PROV_CIPHER_HW hw_x86_64_sm4_ofb128 = { cipher_hw_x86_64_sm4_initkey, ossl_cipher_hw_generic_ofb128, cipher_hw_sm4_copyctx };

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_sm4_ofb128(size_t keybits) {
  if (((OPENSSL_ia32cap_P[2] & (1 << 5)) && (OPENSSL_ia32cap_P[5] & (1 << 2))))
    return &hw_x86_64_sm4_ofb128;
  return &sm4_ofb128;
}

c_global static const PROV_CIPHER_HW sm4_cfb128 = { cipher_hw_sm4_initkey, ossl_cipher_hw_generic_cfb128, cipher_hw_sm4_copyctx };

c_global static const PROV_CIPHER_HW hw_x86_64_sm4_cfb128 = { cipher_hw_x86_64_sm4_initkey, ossl_cipher_hw_generic_cfb128, cipher_hw_sm4_copyctx };

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_sm4_cfb128(size_t keybits) {
  if (((OPENSSL_ia32cap_P[2] & (1 << 5)) && (OPENSSL_ia32cap_P[5] & (1 << 2))))
    return &hw_x86_64_sm4_cfb128;
  return &sm4_cfb128;
}

c_global static const PROV_CIPHER_HW sm4_ctr = { cipher_hw_sm4_initkey, ossl_cipher_hw_generic_ctr, cipher_hw_sm4_copyctx };

c_global static const PROV_CIPHER_HW hw_x86_64_sm4_ctr = { cipher_hw_x86_64_sm4_initkey, ossl_cipher_hw_generic_ctr, cipher_hw_sm4_copyctx };

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_sm4_ctr(size_t keybits) {
  if (((OPENSSL_ia32cap_P[2] & (1 << 5)) && (OPENSSL_ia32cap_P[5] & (1 << 2))))
    return &hw_x86_64_sm4_ctr;
  return &sm4_ctr;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherSm4Hw
