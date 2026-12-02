import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherAesXtsHw

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_aes_xts_hw.c"


c_typedef unsigned long size_t;

c_struct aes_key_st {
  unsigned int rd_key[60];
  int rounds;
};

c_typedef struct aes_key_st AES_KEY;

c_proto extern int AES_set_encrypt_key(const unsigned char * userKey, int bits, AES_KEY * key);

c_proto extern int AES_set_decrypt_key(const unsigned char * userKey, int bits, AES_KEY * key);

c_proto extern void AES_encrypt(const unsigned char * in, unsigned char * out, const AES_KEY * key);

c_proto extern void AES_decrypt(const unsigned char * in, unsigned char * out, const AES_KEY * key);

c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uintmax_t;

c_typedef __uint8_t uint8_t;

c_typedef __uintmax_t uintmax_t;

c_typedef uintmax_t ossl_uintmax_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_global extern unsigned int OPENSSL_ia32cap_P[];

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_typedef void (*cbc128_f)(const unsigned char *, unsigned char *, size_t, const void *, unsigned char *, int);

c_typedef void (*ecb128_f)(const unsigned char *, unsigned char *, size_t, const void *, int);

c_typedef void (*ctr128_f)(const unsigned char *, unsigned char *, size_t, const void *, const unsigned char *);

c_fwd struct xts128_context;

c_typedef struct xts128_context XTS128_CONTEXT;

c_struct xts128_context {
  void * key1;
  void * key2;
  block128_f block1;
  block128_f block2;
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

c_typedef int (*aes_set_encrypt_key_fn)(const unsigned char *, int, AES_KEY *);

c_typedef void (*aes_block128_f)(const unsigned char *, unsigned char *, const AES_KEY *);

c_proto int vpaes_set_encrypt_key(const unsigned char * userKey, int bits, AES_KEY * key);

c_proto int vpaes_set_decrypt_key(const unsigned char * userKey, int bits, AES_KEY * key);

c_proto void vpaes_encrypt(const unsigned char * in, unsigned char * out, const AES_KEY * key);

c_proto void vpaes_decrypt(const unsigned char * in, unsigned char * out, const AES_KEY * key);

c_proto void ossl_bsaes_xts_encrypt(const unsigned char * inp, unsigned char * out, size_t len, const AES_KEY * key1, const AES_KEY * key2, const unsigned char * iv);

c_proto void ossl_bsaes_xts_decrypt(const unsigned char * inp, unsigned char * out, size_t len, const AES_KEY * key1, const AES_KEY * key2, const unsigned char * iv);

c_typedef void (*OSSL_xts_stream_fn)(const unsigned char *, unsigned char *, size_t, const AES_KEY *, const AES_KEY *, const unsigned char *);

c_struct prov_aes_xts_ctx_st {
  PROV_CIPHER_CTX base;
  union {
    double align;
    ossl_uintmax_t align_int;
    void * align_ptr;
    AES_KEY ks;
  } ks1;
  union {
    double align;
    ossl_uintmax_t align_int;
    void * align_ptr;
    AES_KEY ks;
  } ks2;
  XTS128_CONTEXT xts;
  OSSL_xts_stream_fn stream;
  union {
    int dummy;
  } plat;
};

c_typedef struct prov_aes_xts_ctx_st PROV_AES_XTS_CTX;

c_proto int ossl_cipher_set_aes_xts_initkey(PROV_CIPHER_CTX * ctx, const unsigned char * key, size_t keylen, aes_set_encrypt_key_fn fn_set_enc_key, aes_set_encrypt_key_fn fn_set_dec_key, aes_block128_f fn_block_enc, aes_block128_f fn_block_dec, OSSL_xts_stream_fn fn_stream_enc, OSSL_xts_stream_fn fn_stream_dec);

c_proto void ossl_cipher_hw_aes_xts_copyctx(PROV_CIPHER_CTX * dst, const PROV_CIPHER_CTX * src);

c_proto const PROV_CIPHER_HW * ossl_prov_cipher_hw_aes_xts_aesni(void);

c_fn int ossl_cipher_set_aes_xts_initkey(PROV_CIPHER_CTX * ctx, const unsigned char * key, size_t keylen, aes_set_encrypt_key_fn fn_set_enc_key, aes_set_encrypt_key_fn fn_set_dec_key, aes_block128_f fn_block_enc, aes_block128_f fn_block_dec, OSSL_xts_stream_fn fn_stream_enc, OSSL_xts_stream_fn fn_stream_dec) {
  PROV_AES_XTS_CTX * xctx = (PROV_AES_XTS_CTX *)ctx;
  size_t bytes = keylen / 2;
  size_t bits = bytes * 8;
  if (ctx->enc) {
    fn_set_enc_key(key, (int)bits, &xctx->ks1.ks);
    xctx->xts.block1 = (block128_f)fn_block_enc;
  } else {
    fn_set_dec_key(key, (int)bits, &xctx->ks1.ks);
    xctx->xts.block1 = (block128_f)fn_block_dec;
  }
  fn_set_enc_key(key + bytes, (int)bits, &xctx->ks2.ks);
  xctx->xts.block2 = (block128_f)fn_block_enc;
  xctx->xts.key1 = &xctx->ks1;
  xctx->xts.key2 = &xctx->ks2;
  xctx->stream = ctx->enc ? fn_stream_enc : fn_stream_dec;
  return 1;
}

c_fn static int cipher_hw_aes_xts_generic_initkey(PROV_CIPHER_CTX * ctx, const unsigned char * key, size_t keylen) {
  OSSL_xts_stream_fn stream_enc = ((void *)0);
  OSSL_xts_stream_fn stream_dec = ((void *)0);
  if ((OPENSSL_ia32cap_P[1] & (1 << (41 - 32)))) {
    stream_enc = ossl_bsaes_xts_encrypt;
    stream_dec = ossl_bsaes_xts_decrypt;
    return ossl_cipher_set_aes_xts_initkey(ctx, key, keylen, AES_set_encrypt_key, AES_set_decrypt_key, AES_encrypt, AES_decrypt, stream_enc, stream_dec);
  }
  if ((OPENSSL_ia32cap_P[1] & (1 << (41 - 32)))) {
    return ossl_cipher_set_aes_xts_initkey(ctx, key, keylen, vpaes_set_encrypt_key, vpaes_set_decrypt_key, vpaes_encrypt, vpaes_decrypt, stream_enc, stream_dec);
  }
  return ossl_cipher_set_aes_xts_initkey(ctx, key, keylen, AES_set_encrypt_key, AES_set_decrypt_key, AES_encrypt, AES_decrypt, stream_enc, stream_dec);
}

c_fn void ossl_cipher_hw_aes_xts_copyctx(PROV_CIPHER_CTX * dst, const PROV_CIPHER_CTX * src) {
  PROV_AES_XTS_CTX * sctx = (PROV_AES_XTS_CTX *)src;
  PROV_AES_XTS_CTX * dctx = (PROV_AES_XTS_CTX *)dst;
  *dctx = *sctx;
  dctx->xts.key1 = &dctx->ks1.ks;
  dctx->xts.key2 = &dctx->ks2.ks;
}

c_global static const PROV_CIPHER_HW aes_generic_xts = { cipher_hw_aes_xts_generic_initkey, ((void *)0), ossl_cipher_hw_aes_xts_copyctx };

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_aes_xts(size_t keybits) {
  const PROV_CIPHER_HW * aes_xts_hw = ((void *)0);
  aes_xts_hw = ossl_prov_cipher_hw_aes_xts_aesni();
  if (aes_xts_hw == ((void *)0))
    return &aes_generic_xts;
  return aes_xts_hw;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherAesXtsHw
