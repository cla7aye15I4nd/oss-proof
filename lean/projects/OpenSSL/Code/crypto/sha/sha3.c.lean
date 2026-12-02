import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoSha.Sha3

open C99

c_tu_begin sourceTU "crypto/sha/sha3.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_fwd struct keccak_st;

c_typedef struct keccak_st KECCAK1600_CTX;

c_typedef_fn size_t sha3_absorb_fn(KECCAK1600_CTX *, const unsigned char *, size_t);

c_typedef_fn int sha3_final_fn(KECCAK1600_CTX *, unsigned char *, size_t);

c_typedef_fn int sha3_squeeze_fn(KECCAK1600_CTX *, unsigned char *, size_t);

c_typedef uint64_t c2lean_arr_1[5];

c_typedef_fn size_t keccak_absorb_fn(c2lean_arr_1 *, const unsigned char *, size_t, size_t);

c_typedef_fn void keccak_squeeze_fn(c2lean_arr_1 *, unsigned char *, size_t, size_t, int);

c_struct prov_sha3_meth_st {
  sha3_absorb_fn * absorb;
  sha3_final_fn * final;
  sha3_squeeze_fn * squeeze;
};

c_typedef struct prov_sha3_meth_st PROV_SHA3_METHOD;

c_struct keccak_st {
  uint64_t A[5][5];
  unsigned char buf[168];
  size_t block_size;
  size_t md_size;
  size_t bufsz;
  unsigned char pad;
  PROV_SHA3_METHOD meth;
  int xof_state;
};

c_proto void ossl_sha3_reset(KECCAK1600_CTX * ctx);

c_proto int ossl_sha3_init(KECCAK1600_CTX * ctx, unsigned char pad, size_t bitlen);

c_proto int ossl_keccak_init(KECCAK1600_CTX * ctx, unsigned char pad, size_t typelen, size_t mdlen);

c_proto size_t ossl_sha3_absorb_default(KECCAK1600_CTX * ctx, const unsigned char * inp, size_t len);

c_proto int ossl_sha3_final_default(KECCAK1600_CTX * ctx, unsigned char * out, size_t outlen);

c_proto int ossl_shake_squeeze_default(KECCAK1600_CTX * ctx, unsigned char * out, size_t outlen);

c_proto int ossl_keccak_block_squeeze(KECCAK1600_CTX * ctx, unsigned char * out, size_t outlen, keccak_absorb_fn * absorb, keccak_squeeze_fn * squeeze);

c_proto size_t SHA3_absorb(c2lean_arr_1 *A, const unsigned char * inp, size_t len, size_t r);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void SHA3_squeeze(c2lean_arr_1 *A, unsigned char * out, size_t len, size_t r, int next);

c_fn void ossl_sha3_reset(KECCAK1600_CTX * ctx) {
  memset(ctx->A, 0, (sizeof((ctx->A))));
  ctx->bufsz = 0;
  ctx->xof_state = 0;
}

c_fn int ossl_sha3_init(KECCAK1600_CTX * ctx, unsigned char pad, size_t bitlen) {
  size_t bsz = (1600 - bitlen * 2) / 8;
  if (bsz <= (sizeof((ctx->buf)))) {
    ossl_sha3_reset(ctx);
    ctx->block_size = bsz;
    ctx->md_size = bitlen / 8;
    ctx->pad = pad;
    return 1;
  }
  return 0;
}

c_fn int ossl_keccak_init(KECCAK1600_CTX * ctx, unsigned char pad, size_t bitlen, size_t mdlen) {
  int ret = ossl_sha3_init(ctx, pad, bitlen);
  if (ret)
    ctx->md_size = mdlen / 8;
  return ret;
}

c_fn int ossl_sha3_absorb(KECCAK1600_CTX * ctx, const unsigned char * inp, size_t len) {
  const size_t bsz = ctx->block_size;
  size_t num;
  size_t rem;
  if (__builtin_expect(!!(len == 0), 0))
    return 1;
  if (!(ctx->xof_state == 0 || ctx->xof_state == 1))
    return 0;
  if ((num = ctx->bufsz) != 0) {
    rem = bsz - num;
    if (len < rem) {
      memcpy(ctx->buf + num, inp, len);
      ctx->bufsz += len;
      return 1;
    }
    memcpy(ctx->buf + num, inp, rem);
    inp += rem;
    len -= rem;
    ctx->meth.absorb(ctx, ctx->buf, bsz);
    ctx->bufsz = 0;
    ctx->xof_state = 1;
  }
  rem = ctx->meth.absorb(ctx, inp, len);
  if (len >= bsz)
    ctx->xof_state = 1;
  if (__builtin_expect(!!(rem > 0), 1)) {
    memcpy(ctx->buf, inp + len - rem, rem);
    ctx->bufsz = rem;
  }
  return 1;
}

c_fn int ossl_sha3_final(KECCAK1600_CTX * ctx, unsigned char * out, size_t outlen) {
  int ret;
  if (ctx->xof_state == 3 || ctx->xof_state == 2)
    return 0;
  if (outlen == 0)
    return 1;
  ret = ctx->meth.final(ctx, out, outlen);
  ctx->xof_state = 2;
  return ret;
}

c_fn int ossl_sha3_squeeze(KECCAK1600_CTX * ctx, unsigned char * out, size_t outlen) {
  int ret = 0;
  if (ctx->xof_state == 2)
    return 0;
  ret = ctx->meth.squeeze(ctx, out, outlen);
  ctx->xof_state = 3;
  return ret;
}

c_fn size_t ossl_sha3_absorb_default(KECCAK1600_CTX * ctx, const unsigned char * inp, size_t len) {
  return SHA3_absorb(ctx->A, inp, len, ctx->block_size);
}

c_fn int ossl_sha3_final_default(KECCAK1600_CTX * ctx, unsigned char * out, size_t outlen) {
  size_t bsz = ctx->block_size;
  size_t num = ctx->bufsz;
  memset(ctx->buf + num, 0, bsz - num);
  ctx->buf[num] = ctx->pad;
  ctx->buf[bsz - 1] |= 128;
  (void)SHA3_absorb(ctx->A, ctx->buf, bsz, bsz);
  SHA3_squeeze(ctx->A, out, outlen, bsz, 0);
  return 1;
}

c_fn int ossl_keccak_block_squeeze(KECCAK1600_CTX * ctx, unsigned char * out, size_t outlen, keccak_absorb_fn * absorb, keccak_squeeze_fn * squeeze) {
  size_t bsz = ctx->block_size;
  size_t num = ctx->bufsz;
  size_t len;
  int next = 1;
  if (ctx->xof_state != 3) {
    memset(ctx->buf + num, 0, bsz - num);
    ctx->buf[num] = ctx->pad;
    ctx->buf[bsz - 1] |= 128;
    (void)absorb(ctx->A, ctx->buf, bsz, bsz);
    num = ctx->bufsz = 0;
    next = 0;
  }
  if (num != 0) {
    if (outlen > ctx->bufsz)
      len = ctx->bufsz;
    else
      len = outlen;
    memcpy(out, ctx->buf + bsz - ctx->bufsz, len);
    out += len;
    outlen -= len;
    ctx->bufsz -= len;
  }
  if (outlen == 0)
    return 1;
  if (outlen >= bsz) {
    len = bsz * (outlen / bsz);
    squeeze(ctx->A, out, len, bsz, next);
    next = 1;
    out += len;
    outlen -= len;
  }
  if (outlen > 0) {
    squeeze(ctx->A, ctx->buf, bsz, bsz, next);
    memcpy(out, ctx->buf, outlen);
    ctx->bufsz = bsz - outlen;
  }
  return 1;
}

c_fn int ossl_shake_squeeze_default(KECCAK1600_CTX * ctx, unsigned char * out, size_t outlen) {
  return ossl_keccak_block_squeeze(ctx, out, outlen, SHA3_absorb, SHA3_squeeze);
}

c_global static PROV_SHA3_METHOD shake_generic_meth = { ossl_sha3_absorb_default, ossl_sha3_final_default, ossl_shake_squeeze_default };

c_fn KECCAK1600_CTX * ossl_shake256_new(void) {
  KECCAK1600_CTX * ctx = CRYPTO_zalloc((sizeof((*ctx))), "crypto/sha/sha3.c", 345);
  if (ctx == ((void *)0))
    return ((void *)0);
  ossl_keccak_init(ctx, '\x1f', 256, 0);
  ctx->md_size = (18446744073709551615UL);
  ctx->meth = shake_generic_meth;
  return ctx;
}

c_tu_end sourceTU

end OpenSSL.CryptoSha.Sha3
