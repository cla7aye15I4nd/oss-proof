import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_tdes_default_hw.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uintmax_t;

c_typedef __uint8_t uint8_t;

c_typedef __uintmax_t uintmax_t;

c_typedef uintmax_t ossl_uintmax_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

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

c_proto extern void DES_ede3_cfb64_encrypt(const unsigned char * in, unsigned char * out, long length, DES_key_schedule * ks1, DES_key_schedule * ks2, DES_key_schedule * ks3, DES_cblock * ivec, int * num, int enc);

c_proto extern void DES_ede3_cfb_encrypt(const unsigned char * in, unsigned char * out, int numbits, long length, DES_key_schedule * ks1, DES_key_schedule * ks2, DES_key_schedule * ks3, DES_cblock * ivec, int enc);

c_proto extern void DES_ede3_ofb64_encrypt(const unsigned char * in, unsigned char * out, long length, DES_key_schedule * ks1, DES_key_schedule * ks2, DES_key_schedule * ks3, DES_cblock * ivec, int * num);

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

c_fn static int ossl_cipher_hw_tdes_ede2_initkey(PROV_CIPHER_CTX * ctx, const unsigned char * key, size_t keylen) {
  PROV_TDES_CTX * tctx = (PROV_TDES_CTX *)ctx;
  DES_cblock * deskey = (DES_cblock *)key;
  tctx->tstream.cbc = ((void *)0);
  DES_set_key_unchecked(&deskey[0], &tctx->tks.ks[0]);
  DES_set_key_unchecked(&deskey[1], &tctx->tks.ks[1]);
  memcpy(&tctx->tks.ks[2], &tctx->tks.ks[0], (sizeof((tctx->tks.ks[0]))));
  return 1;
}

c_fn static int ossl_cipher_hw_tdes_ofb(PROV_CIPHER_CTX * ctx, unsigned char * out, const unsigned char * in, size_t inl) {
  PROV_TDES_CTX * tctx = (PROV_TDES_CTX *)ctx;
  int num = ctx->num;
  while (inl >= ((size_t)1 << 30)) {
    DES_ede3_ofb64_encrypt(in, out, (long)((size_t)1 << 30), &tctx->tks.ks[0], &tctx->tks.ks[1], &tctx->tks.ks[2], (DES_cblock *)ctx->iv, &num);
    inl -= ((size_t)1 << 30);
    in += ((size_t)1 << 30);
    out += ((size_t)1 << 30);
  }
  if (inl > 0) {
    DES_ede3_ofb64_encrypt(in, out, (long)inl, &tctx->tks.ks[0], &tctx->tks.ks[1], &tctx->tks.ks[2], (DES_cblock *)ctx->iv, &num);
  }
  ctx->num = num;
  return 1;
}

c_fn static int ossl_cipher_hw_tdes_cfb(PROV_CIPHER_CTX * ctx, unsigned char * out, const unsigned char * in, size_t inl) {
  PROV_TDES_CTX * tctx = (PROV_TDES_CTX *)ctx;
  int num = ctx->num;
  while (inl >= ((size_t)1 << 30)) {
    DES_ede3_cfb64_encrypt(in, out, (long)((size_t)1 << 30), &tctx->tks.ks[0], &tctx->tks.ks[1], &tctx->tks.ks[2], (DES_cblock *)ctx->iv, &num, ctx->enc);
    inl -= ((size_t)1 << 30);
    in += ((size_t)1 << 30);
    out += ((size_t)1 << 30);
  }
  if (inl > 0) {
    DES_ede3_cfb64_encrypt(in, out, (long)inl, &tctx->tks.ks[0], &tctx->tks.ks[1], &tctx->tks.ks[2], (DES_cblock *)ctx->iv, &num, ctx->enc);
  }
  ctx->num = num;
  return 1;
}

c_fn static int ossl_cipher_hw_tdes_cfb1(PROV_CIPHER_CTX * ctx, unsigned char * out, const unsigned char * in, size_t inl) {
  PROV_TDES_CTX * tctx = (PROV_TDES_CTX *)ctx;
  size_t n;
  unsigned char c[1];
  unsigned char d[1] = { 0 };
  if (ctx->use_bits == 0)
    inl *= 8;
  for (n = 0; n < inl; ++n) {
    c[0] = (in[n / 8] & (1 << (7 - n % 8))) ? 128 : 0;
    DES_ede3_cfb_encrypt(c, d, 1, 1, &tctx->tks.ks[0], &tctx->tks.ks[1], &tctx->tks.ks[2], (DES_cblock *)ctx->iv, ctx->enc);
    out[n / 8] = (out[n / 8] & ~(128 >> (unsigned int)(n % 8))) | ((d[0] & 128) >> (unsigned int)(n % 8));
  }
  return 1;
}

c_fn static int ossl_cipher_hw_tdes_cfb8(PROV_CIPHER_CTX * ctx, unsigned char * out, const unsigned char * in, size_t inl) {
  PROV_TDES_CTX * tctx = (PROV_TDES_CTX *)ctx;
  while (inl >= ((size_t)1 << 30)) {
    DES_ede3_cfb_encrypt(in, out, 8, (long)((size_t)1 << 30), &tctx->tks.ks[0], &tctx->tks.ks[1], &tctx->tks.ks[2], (DES_cblock *)ctx->iv, ctx->enc);
    inl -= ((size_t)1 << 30);
    in += ((size_t)1 << 30);
    out += ((size_t)1 << 30);
  }
  if (inl > 0)
    DES_ede3_cfb_encrypt(in, out, 8, (long)inl, &tctx->tks.ks[0], &tctx->tks.ks[1], &tctx->tks.ks[2], (DES_cblock *)ctx->iv, ctx->enc);
  return 1;
}

c_global static const PROV_CIPHER_HW ede3_ofb = { ossl_cipher_hw_tdes_ede3_initkey, ossl_cipher_hw_tdes_ofb, ossl_cipher_hw_tdes_copyctx };

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_tdes_ede3_ofb(void) {
  return &ede3_ofb;
}

c_global static const PROV_CIPHER_HW ede3_cfb = { ossl_cipher_hw_tdes_ede3_initkey, ossl_cipher_hw_tdes_cfb, ossl_cipher_hw_tdes_copyctx };

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_tdes_ede3_cfb(void) {
  return &ede3_cfb;
}

c_global static const PROV_CIPHER_HW ede3_cfb1 = { ossl_cipher_hw_tdes_ede3_initkey, ossl_cipher_hw_tdes_cfb1, ossl_cipher_hw_tdes_copyctx };

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_tdes_ede3_cfb1(void) {
  return &ede3_cfb1;
}

c_global static const PROV_CIPHER_HW ede3_cfb8 = { ossl_cipher_hw_tdes_ede3_initkey, ossl_cipher_hw_tdes_cfb8, ossl_cipher_hw_tdes_copyctx };

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_tdes_ede3_cfb8(void) {
  return &ede3_cfb8;
}

c_global static const PROV_CIPHER_HW ede2_ecb = { ossl_cipher_hw_tdes_ede2_initkey, ossl_cipher_hw_tdes_ecb, ossl_cipher_hw_tdes_copyctx };

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_tdes_ede2_ecb(void) {
  return &ede2_ecb;
}

c_global static const PROV_CIPHER_HW ede2_cbc = { ossl_cipher_hw_tdes_ede2_initkey, ossl_cipher_hw_tdes_cbc, ossl_cipher_hw_tdes_copyctx };

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_tdes_ede2_cbc(void) {
  return &ede2_cbc;
}

c_global static const PROV_CIPHER_HW ede2_ofb = { ossl_cipher_hw_tdes_ede2_initkey, ossl_cipher_hw_tdes_ofb, ossl_cipher_hw_tdes_copyctx };

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_tdes_ede2_ofb(void) {
  return &ede2_ofb;
}

c_global static const PROV_CIPHER_HW ede2_cfb = { ossl_cipher_hw_tdes_ede2_initkey, ossl_cipher_hw_tdes_cfb, ossl_cipher_hw_tdes_copyctx };

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_tdes_ede2_cfb(void) {
  return &ede2_cfb;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherTdesDefaultHw
