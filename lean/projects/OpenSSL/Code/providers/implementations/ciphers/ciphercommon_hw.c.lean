import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CiphercommonHw

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/ciphercommon_hw.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_typedef void (*cbc128_f)(const unsigned char *, unsigned char *, size_t, const void *, unsigned char *, int);

c_typedef void (*ecb128_f)(const unsigned char *, unsigned char *, size_t, const void *, int);

c_typedef void (*ctr128_f)(const unsigned char *, unsigned char *, size_t, const void *, const unsigned char *);

c_proto void CRYPTO_cbc128_encrypt(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, block128_f block);

c_proto void CRYPTO_cbc128_decrypt(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, block128_f block);

c_proto void CRYPTO_ctr128_encrypt(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, unsigned char * ecount_buf, unsigned int * num, block128_f block);

c_proto void CRYPTO_ctr128_encrypt_ctr32(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, unsigned char * ecount_buf, unsigned int * num, ctr128_f ctr);

c_proto void CRYPTO_ofb128_encrypt(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, int * num, block128_f block);

c_proto void CRYPTO_cfb128_encrypt(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, int * num, int enc, block128_f block);

c_proto void CRYPTO_cfb128_8_encrypt(const unsigned char * in, unsigned char * out, size_t length, const void * key, unsigned char * ivec, int * num, int enc, block128_f block);

c_proto void CRYPTO_cfb128_1_encrypt(const unsigned char * in, unsigned char * out, size_t bits, const void * key, unsigned char * ivec, int * num, int enc, block128_f block);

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

c_proto int ossl_cipher_hw_generic_ofb128(PROV_CIPHER_CTX * arg0, unsigned char * arg1, const unsigned char * arg2, size_t arg3);

c_proto int ossl_cipher_hw_generic_cfb128(PROV_CIPHER_CTX * arg0, unsigned char * arg1, const unsigned char * arg2, size_t arg3);

c_proto int ossl_cipher_hw_generic_cfb8(PROV_CIPHER_CTX * arg0, unsigned char * arg1, const unsigned char * arg2, size_t arg3);

c_fn int ossl_cipher_hw_generic_cbc(PROV_CIPHER_CTX * dat, unsigned char * out, const unsigned char * in, size_t len) {
  if (dat->stream.cbc)
    (*dat->stream.cbc)(in, out, len, dat->ks, dat->iv, dat->enc);
  else
    if (dat->enc)
      CRYPTO_cbc128_encrypt(in, out, len, dat->ks, dat->iv, dat->block);
    else
      CRYPTO_cbc128_decrypt(in, out, len, dat->ks, dat->iv, dat->block);
  return 1;
}

c_fn int ossl_cipher_hw_generic_ecb(PROV_CIPHER_CTX * dat, unsigned char * out, const unsigned char * in, size_t len) {
  size_t i;
  size_t bl = dat->blocksize;
  if (len < bl)
    return 1;
  if (dat->stream.ecb) {
    (*dat->stream.ecb)(in, out, len, dat->ks, dat->enc);
  } else {
    for (i = 0, len -= bl; i <= len; i += bl)
      (*dat->block)(in + i, out + i, dat->ks);
  }
  return 1;
}

c_fn int ossl_cipher_hw_generic_ofb128(PROV_CIPHER_CTX * dat, unsigned char * out, const unsigned char * in, size_t len) {
  int num = dat->num;
  CRYPTO_ofb128_encrypt(in, out, len, dat->ks, dat->iv, &num, dat->block);
  dat->num = num;
  return 1;
}

c_fn int ossl_cipher_hw_generic_cfb128(PROV_CIPHER_CTX * dat, unsigned char * out, const unsigned char * in, size_t len) {
  int num = dat->num;
  CRYPTO_cfb128_encrypt(in, out, len, dat->ks, dat->iv, &num, dat->enc, dat->block);
  dat->num = num;
  return 1;
}

c_fn int ossl_cipher_hw_generic_cfb8(PROV_CIPHER_CTX * dat, unsigned char * out, const unsigned char * in, size_t len) {
  int num = dat->num;
  CRYPTO_cfb128_8_encrypt(in, out, len, dat->ks, dat->iv, &num, dat->enc, dat->block);
  dat->num = num;
  return 1;
}

c_fn int ossl_cipher_hw_generic_cfb1(PROV_CIPHER_CTX * dat, unsigned char * out, const unsigned char * in, size_t len) {
  int num = dat->num;
  if (dat->use_bits) {
    CRYPTO_cfb128_1_encrypt(in, out, len, dat->ks, dat->iv, &num, dat->enc, dat->block);
    dat->num = num;
    return 1;
  }
  while (len >= ((size_t)1 << ((sizeof(size_t)) * 8 - 4))) {
    CRYPTO_cfb128_1_encrypt(in, out, ((size_t)1 << ((sizeof(size_t)) * 8 - 4)) * 8, dat->ks, dat->iv, &num, dat->enc, dat->block);
    len -= ((size_t)1 << ((sizeof(size_t)) * 8 - 4));
    out += ((size_t)1 << ((sizeof(size_t)) * 8 - 4));
    in += ((size_t)1 << ((sizeof(size_t)) * 8 - 4));
  }
  if (len)
    CRYPTO_cfb128_1_encrypt(in, out, len * 8, dat->ks, dat->iv, &num, dat->enc, dat->block);
  dat->num = num;
  return 1;
}

c_fn int ossl_cipher_hw_generic_ctr(PROV_CIPHER_CTX * dat, unsigned char * out, const unsigned char * in, size_t len) {
  unsigned int num = dat->num;
  if (dat->stream.ctr)
    CRYPTO_ctr128_encrypt_ctr32(in, out, len, dat->ks, dat->iv, dat->buf, &num, dat->stream.ctr);
  else
    CRYPTO_ctr128_encrypt(in, out, len, dat->ks, dat->iv, dat->buf, &num, dat->block);
  dat->num = num;
  return 1;
}

c_fn int ossl_cipher_hw_chunked_cbc(PROV_CIPHER_CTX * ctx, unsigned char * out, const unsigned char * in, size_t inl) {
  while (inl >= ((size_t)1 << 30)) {
    ossl_cipher_hw_generic_cbc(ctx, out, in, ((size_t)1 << 30));
    inl -= ((size_t)1 << 30);
    in += ((size_t)1 << 30);
    out += ((size_t)1 << 30);
  }
  if (inl > 0)
    ossl_cipher_hw_generic_cbc(ctx, out, in, inl);
  return 1;
}

c_fn int ossl_cipher_hw_chunked_cfb8(PROV_CIPHER_CTX * ctx, unsigned char * out, const unsigned char * in, size_t inl) {
  size_t chunk = ((size_t)1 << 30);
  if (inl < chunk)
    chunk = inl;
  while (inl > 0 && inl >= chunk) {
    ossl_cipher_hw_generic_cfb8(ctx, out, in, inl);
    inl -= chunk;
    in += chunk;
    out += chunk;
    if (inl < chunk)
      chunk = inl;
  }
  return 1;
}

c_fn int ossl_cipher_hw_chunked_cfb128(PROV_CIPHER_CTX * ctx, unsigned char * out, const unsigned char * in, size_t inl) {
  size_t chunk = ((size_t)1 << 30);
  if (inl < chunk)
    chunk = inl;
  while (inl > 0 && inl >= chunk) {
    ossl_cipher_hw_generic_cfb128(ctx, out, in, inl);
    inl -= chunk;
    in += chunk;
    out += chunk;
    if (inl < chunk)
      chunk = inl;
  }
  return 1;
}

c_fn int ossl_cipher_hw_chunked_ofb128(PROV_CIPHER_CTX * ctx, unsigned char * out, const unsigned char * in, size_t inl) {
  while (inl >= ((size_t)1 << 30)) {
    ossl_cipher_hw_generic_ofb128(ctx, out, in, ((size_t)1 << 30));
    inl -= ((size_t)1 << 30);
    in += ((size_t)1 << 30);
    out += ((size_t)1 << 30);
  }
  if (inl > 0)
    ossl_cipher_hw_generic_ofb128(ctx, out, in, inl);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CiphercommonHw
