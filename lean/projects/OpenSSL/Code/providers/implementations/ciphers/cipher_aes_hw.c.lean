import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherAesHw

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_aes_hw.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uintmax_t;

c_typedef __uint8_t uint8_t;

c_typedef __uintmax_t uintmax_t;

c_typedef unsigned long size_t;

c_typedef uintmax_t ossl_uintmax_t;

c_struct aes_key_st {
  unsigned int rd_key[60];
  int rounds;
};

c_typedef struct aes_key_st AES_KEY;

c_proto extern int AES_set_encrypt_key(const unsigned char * userKey, int bits, AES_KEY * key);

c_proto extern int AES_set_decrypt_key(const unsigned char * userKey, int bits, AES_KEY * key);

c_proto extern void AES_encrypt(const unsigned char * in, unsigned char * out, const AES_KEY * key);

c_proto extern void AES_decrypt(const unsigned char * in, unsigned char * out, const AES_KEY * key);

c_proto extern void AES_cbc_encrypt(const unsigned char * in, unsigned char * out, size_t length, const AES_KEY * key, unsigned char * ivec, int enc);

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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

c_proto int ossl_cipher_hw_generic_cfb8(PROV_CIPHER_CTX * arg0, unsigned char * arg1, const unsigned char * arg2, size_t arg3);

c_proto int ossl_cipher_hw_generic_cfb1(PROV_CIPHER_CTX * arg0, unsigned char * arg1, const unsigned char * arg2, size_t arg3);

c_proto int ossl_cipher_hw_generic_ctr(PROV_CIPHER_CTX * arg0, unsigned char * arg1, const unsigned char * arg2, size_t arg3);

c_typedef int (*aes_set_encrypt_key_fn)(const unsigned char *, int, AES_KEY *);

c_typedef void (*aes_block128_f)(const unsigned char *, unsigned char *, const AES_KEY *);

c_proto int vpaes_set_encrypt_key(const unsigned char * userKey, int bits, AES_KEY * key);

c_proto int vpaes_set_decrypt_key(const unsigned char * userKey, int bits, AES_KEY * key);

c_proto void vpaes_encrypt(const unsigned char * in, unsigned char * out, const AES_KEY * key);

c_proto void vpaes_decrypt(const unsigned char * in, unsigned char * out, const AES_KEY * key);

c_proto void vpaes_cbc_encrypt(const unsigned char * in, unsigned char * out, size_t length, const AES_KEY * key, unsigned char * ivec, int enc);

c_proto void ossl_bsaes_cbc_encrypt(const unsigned char * in, unsigned char * out, size_t length, const AES_KEY * key, unsigned char * ivec, int enc);

c_proto void ossl_bsaes_ctr32_encrypt_blocks(const unsigned char * in, unsigned char * out, size_t len, const AES_KEY * key, const unsigned char * ivec);

c_struct prov_aes_ctx_st {
  PROV_CIPHER_CTX base;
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

c_typedef struct prov_aes_ctx_st PROV_AES_CTX;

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

c_proto int ossl_cipher_hw_aes_initkey(PROV_CIPHER_CTX * ctx, const unsigned char * key, size_t keylen);

c_proto void ossl_cipher_aes_copyctx(PROV_CIPHER_CTX * dst, const PROV_CIPHER_CTX * src);

c_proto const PROV_CIPHER_HW * ossl_prov_cipher_hw_aesni(enum aes_modes mode);

c_fn int ossl_cipher_set_aes_initkey(PROV_CIPHER_CTX * ctx, const unsigned char * key, size_t keylen, aes_set_encrypt_key_fn fn_set_key, aes_block128_f fn_block, ecb128_f fn_ecb, cbc128_f fn_cbc, ctr128_f fn_ctr) {
  PROV_AES_CTX * actx = (PROV_AES_CTX *)ctx;
  AES_KEY * ks = &actx->ks.ks;
  int ret = fn_set_key(key, (int)(keylen * 8), ks);
  if (ret < 0) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_aes_hw.c", 29, __func__), ERR_set_error)((57), (101), ((void *)0));
    return 0;
  }
  ctx->ks = ks;
  ctx->block = (block128_f)fn_block;
  switch (ctx->mode) {
  case 1:
    ctx->stream.ecb = fn_ecb;
  break;
  case 2:
    ctx->stream.cbc = fn_cbc;
  break;
  case 5:
    ctx->stream.ctr = fn_ctr;
  break;
  default:
    memset(&ctx->stream, 0, (sizeof((ctx->stream))));
  break;
  }
  return 1;
}

c_fn static int bsaes_initkey(PROV_CIPHER_CTX * ctx, const unsigned char * key, size_t keylen) {
  if ((OPENSSL_ia32cap_P[1] & (1 << (41 - 32)))) {
    if (ctx->mode == 2 && !ctx->enc)
      return ossl_cipher_set_aes_initkey(ctx, key, keylen, AES_set_decrypt_key, AES_decrypt, ((void *)0), (cbc128_f)ossl_bsaes_cbc_encrypt, ((void *)0));
    else
      if (ctx->mode == 5)
        return ossl_cipher_set_aes_initkey(ctx, key, keylen, AES_set_encrypt_key, AES_encrypt, ((void *)0), ((void *)0), (ctr128_f)ossl_bsaes_ctr32_encrypt_blocks);
  }
  return -1;
}

c_fn static int vpaes_initkey(PROV_CIPHER_CTX * ctx, const unsigned char * key, size_t keylen) {
  if ((OPENSSL_ia32cap_P[1] & (1 << (41 - 32)))) {
    if ((ctx->mode == 1 || ctx->mode == 2) && !ctx->enc) {
      return ossl_cipher_set_aes_initkey(ctx, key, keylen, vpaes_set_decrypt_key, vpaes_decrypt, ((void *)0), (cbc128_f)vpaes_cbc_encrypt, ((void *)0));
    } else {
      return ossl_cipher_set_aes_initkey(ctx, key, keylen, vpaes_set_encrypt_key, vpaes_encrypt, ((void *)0), (cbc128_f)vpaes_cbc_encrypt, ((void *)0));
    }
  }
  return -1;
}

c_fn int ossl_cipher_hw_aes_initkey(PROV_CIPHER_CTX * ctx, const unsigned char * key, size_t keylen) {
  int ret = 0;
  ret = bsaes_initkey(ctx, key, keylen);
  if (ret >= 0)
    return ret;
  ret = vpaes_initkey(ctx, key, keylen);
  if (ret >= 0)
    return ret;
  if ((ctx->mode == 1 || ctx->mode == 2) && !ctx->enc) {
    ret = ossl_cipher_set_aes_initkey(ctx, key, keylen, AES_set_decrypt_key, AES_decrypt, ((void *)0), (cbc128_f)AES_cbc_encrypt, ((void *)0));
  } else {
    ctr128_f fn_ctr = ((void *)0);
    ret = ossl_cipher_set_aes_initkey(ctx, key, keylen, AES_set_encrypt_key, AES_encrypt, ((void *)0), (cbc128_f)AES_cbc_encrypt, fn_ctr);
  }
  return ret;
}

c_fn void ossl_cipher_aes_copyctx(PROV_CIPHER_CTX * dst, const PROV_CIPHER_CTX * src) {
  PROV_AES_CTX * sctx = (PROV_AES_CTX *)src;
  PROV_AES_CTX * dctx = (PROV_AES_CTX *)dst;
  *dctx = *sctx;
  dst->ks = &dctx->ks.ks;
}

c_global static const PROV_CIPHER_HW aes_ecb = { ossl_cipher_hw_aes_initkey, ossl_cipher_hw_generic_ecb, ossl_cipher_aes_copyctx };

c_global static const PROV_CIPHER_HW aes_cbc = { ossl_cipher_hw_aes_initkey, ossl_cipher_hw_generic_cbc, ossl_cipher_aes_copyctx };

c_global static const PROV_CIPHER_HW aes_cfb128 = { ossl_cipher_hw_aes_initkey, ossl_cipher_hw_generic_cfb128, ossl_cipher_aes_copyctx };

c_global static const PROV_CIPHER_HW aes_cfb8 = { ossl_cipher_hw_aes_initkey, ossl_cipher_hw_generic_cfb8, ossl_cipher_aes_copyctx };

c_global static const PROV_CIPHER_HW aes_cfb1 = { ossl_cipher_hw_aes_initkey, ossl_cipher_hw_generic_cfb1, ossl_cipher_aes_copyctx };

c_global static const PROV_CIPHER_HW aes_ofb128 = { ossl_cipher_hw_aes_initkey, ossl_cipher_hw_generic_ofb128, ossl_cipher_aes_copyctx };

c_global static const PROV_CIPHER_HW aes_ctr = { ossl_cipher_hw_aes_initkey, ossl_cipher_hw_generic_ctr, ossl_cipher_aes_copyctx };

c_fn static const PROV_CIPHER_HW * ossl_prov_cipher_hw_aes_mode(enum aes_modes mode, size_t keybits) {
  const PROV_CIPHER_HW * aes_hw_mode = ((void *)0);
  aes_hw_mode = ossl_prov_cipher_hw_aesni(mode);
  if (aes_hw_mode == ((void *)0)) {
    switch (mode) {
    case AES_MODE_ECB:
      return &aes_ecb;
    case AES_MODE_CBC:
      return &aes_cbc;
    case AES_MODE_CFB128:
      return &aes_cfb128;
    case AES_MODE_CFB8:
      return &aes_cfb8;
    case AES_MODE_CFB1:
      return &aes_cfb1;
    case AES_MODE_OFB128:
      return &aes_ofb128;
    case AES_MODE_CTR:
      return &aes_ctr;
    }
  }
  return aes_hw_mode;
}

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_aes_ecb(size_t keybits) {
  return ossl_prov_cipher_hw_aes_mode(AES_MODE_ECB, keybits);
}

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_aes_cbc(size_t keybits) {
  return ossl_prov_cipher_hw_aes_mode(AES_MODE_CBC, keybits);
}

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_aes_cfb128(size_t keybits) {
  return ossl_prov_cipher_hw_aes_mode(AES_MODE_CFB128, keybits);
}

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_aes_cfb8(size_t keybits) {
  return ossl_prov_cipher_hw_aes_mode(AES_MODE_CFB8, keybits);
}

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_aes_cfb1(size_t keybits) {
  return ossl_prov_cipher_hw_aes_mode(AES_MODE_CFB1, keybits);
}

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_aes_ofb128(size_t keybits) {
  return ossl_prov_cipher_hw_aes_mode(AES_MODE_OFB128, keybits);
}

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_aes_ctr(size_t keybits) {
  return ossl_prov_cipher_hw_aes_mode(AES_MODE_CTR, keybits);
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherAesHw
