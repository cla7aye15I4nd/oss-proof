import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherChacha20Hw

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_chacha20_hw.c"


c_typedef unsigned long size_t;

c_proto void ChaCha20_ctr32(unsigned char * out, const unsigned char * inp, size_t len, const unsigned int * key, const unsigned int * counter);

c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uintmax_t;

c_typedef __uint8_t uint8_t;

c_typedef __uintmax_t uintmax_t;

c_typedef uintmax_t ossl_uintmax_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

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

c_typedef struct {
  PROV_CIPHER_CTX base;
  union {
    double align;
    ossl_uintmax_t align_int;
    void * align_ptr;
    unsigned int d[8];
  } key;
  unsigned int counter[4];
  unsigned char buf[64];
  unsigned int partial_len;
} PROV_CHACHA20_CTX;

c_struct prov_cipher_hw_chacha20_st {
  PROV_CIPHER_HW base;
  int (*initiv)(PROV_CIPHER_CTX *);
};

c_typedef struct prov_cipher_hw_chacha20_st PROV_CIPHER_HW_CHACHA20;

c_fn static int chacha20_initkey(PROV_CIPHER_CTX * bctx, const uint8_t * key, size_t keylen) {
  PROV_CHACHA20_CTX * ctx = (PROV_CHACHA20_CTX *)bctx;
  unsigned int i;
  if (key != ((void *)0)) {
    for (i = 0; i < 32; i += 4)
      ctx->key.d[i / 4] = (((unsigned int)(key + i)[0]) | ((unsigned int)(key + i)[1] << 8) | ((unsigned int)(key + i)[2] << 16) | ((unsigned int)(key + i)[3] << 24));
  }
  ctx->partial_len = 0;
  return 1;
}

c_fn static int chacha20_initiv(PROV_CIPHER_CTX * bctx) {
  PROV_CHACHA20_CTX * ctx = (PROV_CHACHA20_CTX *)bctx;
  unsigned int i;
  if (bctx->iv_set) {
    for (i = 0; i < 16; i += 4)
      ctx->counter[i / 4] = (((unsigned int)(bctx->oiv + i)[0]) | ((unsigned int)(bctx->oiv + i)[1] << 8) | ((unsigned int)(bctx->oiv + i)[2] << 16) | ((unsigned int)(bctx->oiv + i)[3] << 24));
  }
  ctx->partial_len = 0;
  return 1;
}

c_fn static int chacha20_cipher(PROV_CIPHER_CTX * bctx, unsigned char * out, const unsigned char * in, size_t inl) {
  PROV_CHACHA20_CTX * ctx = (PROV_CHACHA20_CTX *)bctx;
  unsigned int n;
  unsigned int rem;
  unsigned int ctr32;
  n = ctx->partial_len;
  if (n > 0) {
    while (inl > 0 && n < 64) {
      *out++ = *in++ ^ ctx->buf[n++];
      inl.-;
    }
    ctx->partial_len = n;
    if (inl == 0)
      return 1;
    if (n == 64)
      ctx->partial_len = 0;
  }
  rem = (unsigned int)(inl % 64);
  inl -= rem;
  ctr32 = ctx->counter[0];
  while (inl >= 64) {
    size_t blocks = inl / 64;
    if ((sizeof(size_t)) > (sizeof(unsigned int)) && blocks > (1U << 28))
      blocks = (1U << 28);
    ctr32 += (unsigned int)blocks;
    if (ctr32 < blocks) {
      blocks -= ctr32;
      ctr32 = 0;
    }
    blocks *= 64;
    ChaCha20_ctr32(out, in, blocks, ctx->key.d, ctx->counter);
    inl -= blocks;
    in += blocks;
    out += blocks;
    ctx->counter[0] = ctr32;
    if (ctr32 == 0)
      ctx->counter[1]++;
  }
  if (rem > 0) {
    memset(ctx->buf, 0, (sizeof((ctx->buf))));
    ChaCha20_ctr32(ctx->buf, ctx->buf, 64, ctx->key.d, ctx->counter);
    if (++ctx->counter[0] == 0)
      ctx->counter[1]++;
    for (n = 0; n < rem; n++)
      out[n] = in[n] ^ ctx->buf[n];
    ctx->partial_len = rem;
  }
  return 1;
}

c_global static const PROV_CIPHER_HW_CHACHA20 chacha20_hw = { { chacha20_initkey, chacha20_cipher }, chacha20_initiv };

c_fn const PROV_CIPHER_HW * ossl_prov_cipher_hw_chacha20(size_t keybits) {
  return (const PROV_CIPHER_HW *)&chacha20_hw;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherChacha20Hw
