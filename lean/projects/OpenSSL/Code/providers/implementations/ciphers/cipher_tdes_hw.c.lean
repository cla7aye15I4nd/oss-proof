import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherTdesHw

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_tdes_hw.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uintmax_t;

c_typedef __uint8_t uint8_t;

c_typedef __uintmax_t uintmax_t;

c_typedef uintmax_t ossl_uintmax_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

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

c_typedef unsigned int DES_LONG;

c_typedef unsigned char DES_cblock[8];

c_typedef unsigned char const_DES_cblock[8];

c_struct DES_ks {
  union {
    DES_cblock cblock;
    DES_LONG deslong[2];
  } ks[16];
};

c_typedef struct DES_ks DES_key_schedule;

c_proto extern void DES_ecb3_encrypt(const_DES_cblock * input, DES_cblock * output, DES_key_schedule * ks1, DES_key_schedule * ks2, DES_key_schedule * ks3, int enc);

c_proto extern void DES_ede3_cbc_encrypt(const unsigned char * input, unsigned char * output, long length, DES_key_schedule * ks1, DES_key_schedule * ks2, DES_key_schedule * ks3, DES_cblock * ivec, int enc);

c_proto extern void DES_set_key_unchecked(const_DES_cblock * key, DES_key_schedule * schedule);

c_struct prov_tdes_ctx_st {
  PROV_CIPHER_CTX base;
  union {
    double align;
    ossl_uintmax_t align_int;
    void * align_ptr;
    DES_key_schedule ks[3];
  } tks;
  union {
    void (*cbc)(const void *, void *, size_t, const DES_key_schedule *, unsigned char *);
  } tstream;
};

c_typedef struct prov_tdes_ctx_st PROV_TDES_CTX;

c_proto int ossl_cipher_hw_tdes_ede3_initkey(PROV_CIPHER_CTX * ctx, const unsigned char * key, size_t keylen);

c_proto void ossl_cipher_hw_tdes_copyctx(PROV_CIPHER_CTX * dst, const PROV_CIPHER_CTX * src);

c_proto int ossl_cipher_hw_tdes_cbc(PROV_CIPHER_CTX * ctx, unsigned char * out, const unsigned char * in, size_t inl);

c_proto int ossl_cipher_hw_tdes_ecb(PROV_CIPHER_CTX * ctx, unsigned char * out, const unsigned char * in, size_t len);

c_fn int ossl_cipher_hw_tdes_ede3_initkey(PROV_CIPHER_CTX * ctx, const unsigned char * key, size_t keylen) {
  PROV_TDES_CTX * tctx = (PROV_TDES_CTX *)ctx;
  DES_cblock * deskey = (DES_cblock *)key;
  tctx->tstream.cbc = ((void *)0);
  DES_set_key_unchecked(&deskey[0], &tctx->tks.ks[0]);
  DES_set_key_unchecked(&deskey[1], &tctx->tks.ks[1]);
  DES_set_key_unchecked(&deskey[2], &tctx->tks.ks[2]);
  return 1;
}

c_fn void ossl_cipher_hw_tdes_copyctx(PROV_CIPHER_CTX * dst, const PROV_CIPHER_CTX * src) {
  PROV_TDES_CTX * sctx = (PROV_TDES_CTX *)src;
  PROV_TDES_CTX * dctx = (PROV_TDES_CTX *)dst;
  *dctx = *sctx;
  dst->ks = &dctx->tks.ks;
}

c_fn int ossl_cipher_hw_tdes_cbc(PROV_CIPHER_CTX * ctx, unsigned char * out, const unsigned char * in, size_t inl) {
  PROV_TDES_CTX * tctx = (PROV_TDES_CTX *)ctx;
  if (tctx->tstream.cbc != ((void *)0)) {
    (*tctx->tstream.cbc)(in, out, inl, tctx->tks.ks, ctx->iv);
    return 1;
  }
  while (inl >= ((size_t)1 << 30)) {
    DES_ede3_cbc_encrypt(in, out, (long)((size_t)1 << 30), &tctx->tks.ks[0], &tctx->tks.ks[1], &tctx->tks.ks[2], (DES_cblock *)ctx->iv, ctx->enc);
    inl -= ((size_t)1 << 30);
    in += ((size_t)1 << 30);
    out += ((size_t)1 << 30);
  }
  if (inl > 0)
    DES_ede3_cbc_encrypt(in, out, (long)inl, &tctx->tks.ks[0], &tctx->tks.ks[1], &tctx->tks.ks[2], (DES_cblock *)ctx->iv, ctx->enc);
  return 1;
}

c_fn int ossl_cipher_hw_tdes_ecb(PROV_CIPHER_CTX * ctx, unsigned char * out, const unsigned char * in, size_t len) {
  size_t i;
  PROV_TDES_CTX * tctx = (PROV_TDES_CTX *)ctx;
  if (len < 8)
    return 1;
  for (i = 0, len -= 8; i <= len; i += 8) {
    DES_ecb3_encrypt((const_DES_cblock *)(in + i), (DES_cblock *)(out + i), &tctx->tks.ks[0], &tctx->tks.ks[1], &tctx->tks.ks[2], ctx->enc);
  }
  return 1;
}

c_global static const PROV_CIPHER_HW ede3_ecb = { ossl_cipher_hw_tdes_ede3_initkey, ossl_cipher_hw_tdes_ecb, ossl_cipher_hw_tdes_copyctx };

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_tdes_ede3_ecb(void) {
  return &ede3_ecb;
}

c_global static const PROV_CIPHER_HW ede3_cbc = { ossl_cipher_hw_tdes_ede3_initkey, ossl_cipher_hw_tdes_cbc, ossl_cipher_hw_tdes_copyctx };

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_tdes_ede3_cbc(void) {
  return &ede3_cbc;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherTdesHw
