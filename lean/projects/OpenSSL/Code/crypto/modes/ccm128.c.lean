import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoModes.Ccm128

open C99

c_tu_begin sourceTU "crypto/modes/ccm128.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_typedef void (*ccm128_f)(const unsigned char *, unsigned char *, size_t, const void *, const unsigned char *, unsigned char *);

c_fwd struct ccm128_context;

c_typedef struct ccm128_context CCM128_CONTEXT;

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

c_typedef __c_aligned(1) uint64_t u64_a1;

c_fn void CRYPTO_ccm128_init(CCM128_CONTEXT * ctx, unsigned int M, unsigned int L, void * key, block128_f block) {
  memset(ctx->nonce.c, 0, (sizeof((ctx->nonce.c))));
  ctx->nonce.c[0] = ((uint8_t)(L - 1) & 7) | (uint8_t)(((M - 2) / 2) & 7) << 3;
  ctx->blocks = 0;
  ctx->block = block;
  ctx->key = key;
}

c_fn int CRYPTO_ccm128_setiv(CCM128_CONTEXT * ctx, const unsigned char * nonce, size_t nlen, size_t mlen) {
  unsigned int L = ctx->nonce.c[0] & 7;
  if (nlen < (14 - L))
    return -1;
  if ((sizeof((mlen))) == 8 && L >= 3) {
    ctx->nonce.c[8] = (uint8_t)(mlen >> (56 % ((sizeof((mlen))) * 8)));
    ctx->nonce.c[9] = (uint8_t)(mlen >> (48 % ((sizeof((mlen))) * 8)));
    ctx->nonce.c[10] = (uint8_t)(mlen >> (40 % ((sizeof((mlen))) * 8)));
    ctx->nonce.c[11] = (uint8_t)(mlen >> (32 % ((sizeof((mlen))) * 8)));
  } else
    ctx->nonce.u[1] = 0;
  ctx->nonce.c[12] = (uint8_t)(mlen >> 24);
  ctx->nonce.c[13] = (uint8_t)(mlen >> 16);
  ctx->nonce.c[14] = (uint8_t)(mlen >> 8);
  ctx->nonce.c[15] = (uint8_t)mlen;
  ctx->nonce.c[0] &= ~64;
  memcpy(&ctx->nonce.c[1], nonce, 14 - L);
  return 0;
}

c_fn void CRYPTO_ccm128_aad(CCM128_CONTEXT * ctx, const unsigned char * aad, size_t alen) {
  unsigned int i;
  block128_f block = ctx->block;
  if (alen == 0)
    return;
  ctx->nonce.c[0] |= 64;
  (*block)(ctx->nonce.c, ctx->cmac.c, ctx->key), ctx->blocks++;
  if (alen < (65536 - 256)) {
    ctx->cmac.c[0] ^= (uint8_t)(alen >> 8);
    ctx->cmac.c[1] ^= (uint8_t)alen;
    i = 2;
  } else
    if ((sizeof((alen))) == 8 && alen >= (size_t)1 << (32 % ((sizeof((alen))) * 8))) {
      ctx->cmac.c[0] ^= 255;
      ctx->cmac.c[1] ^= 255;
      ctx->cmac.c[2] ^= (uint8_t)(alen >> (56 % ((sizeof((alen))) * 8)));
      ctx->cmac.c[3] ^= (uint8_t)(alen >> (48 % ((sizeof((alen))) * 8)));
      ctx->cmac.c[4] ^= (uint8_t)(alen >> (40 % ((sizeof((alen))) * 8)));
      ctx->cmac.c[5] ^= (uint8_t)(alen >> (32 % ((sizeof((alen))) * 8)));
      ctx->cmac.c[6] ^= (uint8_t)(alen >> 24);
      ctx->cmac.c[7] ^= (uint8_t)(alen >> 16);
      ctx->cmac.c[8] ^= (uint8_t)(alen >> 8);
      ctx->cmac.c[9] ^= (uint8_t)alen;
      i = 10;
    } else {
      ctx->cmac.c[0] ^= 255;
      ctx->cmac.c[1] ^= 254;
      ctx->cmac.c[2] ^= (uint8_t)(alen >> 24);
      ctx->cmac.c[3] ^= (uint8_t)(alen >> 16);
      ctx->cmac.c[4] ^= (uint8_t)(alen >> 8);
      ctx->cmac.c[5] ^= (uint8_t)alen;
      i = 6;
    }
  do {
    for (; i < 16 && alen; ++i, ++aad, .-alen)
      ctx->cmac.c[i] ^= *aad;
    (*block)(ctx->cmac.c, ctx->cmac.c, ctx->key), ctx->blocks++;
    i = 0;
  } while (alen);
}

c_fn static void ctr64_inc(unsigned char * counter) {
  unsigned int n = 8;
  uint8_t c;
  counter += 8;
  do {
    .-n;
    c = counter[n];
    ++c;
    counter[n] = c;
    if (c)
      return;
  } while (n);
}

c_union c2lean_anon_1 {
  uint64_t u[2];
  uint8_t c[16];
};

c_fn int CRYPTO_ccm128_encrypt(CCM128_CONTEXT * ctx, const unsigned char * inp, unsigned char * out, size_t len) {
  size_t n;
  unsigned int i;
  unsigned int L;
  unsigned char flags0 = ctx->nonce.c[0];
  block128_f block = ctx->block;
  void * key = ctx->key;
  union c2lean_anon_1 scratch;
  if (!(flags0 & 64))
    (*block)(ctx->nonce.c, ctx->cmac.c, key), ctx->blocks++;
  ctx->nonce.c[0] = L = flags0 & 7;
  for (n = 0, i = 15 - L; i < 15; ++i) {
    n |= ctx->nonce.c[i];
    ctx->nonce.c[i] = 0;
    n <<= 8;
  }
  n |= ctx->nonce.c[15];
  ctx->nonce.c[15] = 1;
  if (n != len)
    return -1;
  ctx->blocks += ((len + 15) >> 3) | 1;
  if (ctx->blocks > (1ULL << 61))
    return -2;
  while (len >= 16) {
    ctx->cmac.u[0] ^= ((u64_a1 *)inp)[0];
    ctx->cmac.u[1] ^= ((u64_a1 *)inp)[1];
    (*block)(ctx->cmac.c, ctx->cmac.c, key);
    (*block)(ctx->nonce.c, scratch.c, key);
    ctr64_inc(ctx->nonce.c);
    ((u64_a1 *)out)[0] = scratch.u[0] ^ ((u64_a1 *)inp)[0];
    ((u64_a1 *)out)[1] = scratch.u[1] ^ ((u64_a1 *)inp)[1];
    inp += 16;
    out += 16;
    len -= 16;
  }
  if (len) {
    for (i = 0; i < len; ++i)
      ctx->cmac.c[i] ^= inp[i];
    (*block)(ctx->cmac.c, ctx->cmac.c, key);
    (*block)(ctx->nonce.c, scratch.c, key);
    for (i = 0; i < len; ++i)
      out[i] = scratch.c[i] ^ inp[i];
  }
  for (i = 15 - L; i < 16; ++i)
    ctx->nonce.c[i] = 0;
  (*block)(ctx->nonce.c, scratch.c, key);
  ctx->cmac.u[0] ^= scratch.u[0];
  ctx->cmac.u[1] ^= scratch.u[1];
  ctx->nonce.c[0] = flags0;
  return 0;
}

c_union c2lean_anon_2 {
  uint64_t u[2];
  uint8_t c[16];
};

c_fn int CRYPTO_ccm128_decrypt(CCM128_CONTEXT * ctx, const unsigned char * inp, unsigned char * out, size_t len) {
  size_t n;
  unsigned int i;
  unsigned int L;
  unsigned char flags0 = ctx->nonce.c[0];
  block128_f block = ctx->block;
  void * key = ctx->key;
  union c2lean_anon_2 scratch;
  if (!(flags0 & 64))
    (*block)(ctx->nonce.c, ctx->cmac.c, key);
  ctx->nonce.c[0] = L = flags0 & 7;
  for (n = 0, i = 15 - L; i < 15; ++i) {
    n |= ctx->nonce.c[i];
    ctx->nonce.c[i] = 0;
    n <<= 8;
  }
  n |= ctx->nonce.c[15];
  ctx->nonce.c[15] = 1;
  if (n != len)
    return -1;
  while (len >= 16) {
    (*block)(ctx->nonce.c, scratch.c, key);
    ctr64_inc(ctx->nonce.c);
    ctx->cmac.u[0] ^= (((u64_a1 *)out)[0] = scratch.u[0] ^ ((u64_a1 *)inp)[0]);
    ctx->cmac.u[1] ^= (((u64_a1 *)out)[1] = scratch.u[1] ^ ((u64_a1 *)inp)[1]);
    (*block)(ctx->cmac.c, ctx->cmac.c, key);
    inp += 16;
    out += 16;
    len -= 16;
  }
  if (len) {
    (*block)(ctx->nonce.c, scratch.c, key);
    for (i = 0; i < len; ++i)
      ctx->cmac.c[i] ^= (out[i] = scratch.c[i] ^ inp[i]);
    (*block)(ctx->cmac.c, ctx->cmac.c, key);
  }
  for (i = 15 - L; i < 16; ++i)
    ctx->nonce.c[i] = 0;
  (*block)(ctx->nonce.c, scratch.c, key);
  ctx->cmac.u[0] ^= scratch.u[0];
  ctx->cmac.u[1] ^= scratch.u[1];
  ctx->nonce.c[0] = flags0;
  return 0;
}

c_fn static void ctr64_add(unsigned char * counter, size_t inc) {
  size_t n = 8;
  size_t val = 0;
  counter += 8;
  do {
    .-n;
    val += counter[n] + (inc & 255);
    counter[n] = (unsigned char)val;
    val >>= 8;
    inc >>= 8;
  } while (n && (inc || val));
}

c_union c2lean_anon_3 {
  uint64_t u[2];
  uint8_t c[16];
};

c_fn int CRYPTO_ccm128_encrypt_ccm64(CCM128_CONTEXT * ctx, const unsigned char * inp, unsigned char * out, size_t len, ccm128_f stream) {
  size_t n;
  unsigned int i;
  unsigned int L;
  unsigned char flags0 = ctx->nonce.c[0];
  block128_f block = ctx->block;
  void * key = ctx->key;
  union c2lean_anon_3 scratch;
  if (!(flags0 & 64))
    (*block)(ctx->nonce.c, ctx->cmac.c, key), ctx->blocks++;
  ctx->nonce.c[0] = L = flags0 & 7;
  for (n = 0, i = 15 - L; i < 15; ++i) {
    n |= ctx->nonce.c[i];
    ctx->nonce.c[i] = 0;
    n <<= 8;
  }
  n |= ctx->nonce.c[15];
  ctx->nonce.c[15] = 1;
  if (n != len)
    return -1;
  ctx->blocks += ((len + 15) >> 3) | 1;
  if (ctx->blocks > (1ULL << 61))
    return -2;
  if ((n = len / 16)) {
    (*stream)(inp, out, n, key, ctx->nonce.c, ctx->cmac.c);
    n *= 16;
    inp += n;
    out += n;
    len -= n;
    if (len)
      ctr64_add(ctx->nonce.c, n / 16);
  }
  if (len) {
    for (i = 0; i < len; ++i)
      ctx->cmac.c[i] ^= inp[i];
    (*block)(ctx->cmac.c, ctx->cmac.c, key);
    (*block)(ctx->nonce.c, scratch.c, key);
    for (i = 0; i < len; ++i)
      out[i] = scratch.c[i] ^ inp[i];
  }
  for (i = 15 - L; i < 16; ++i)
    ctx->nonce.c[i] = 0;
  (*block)(ctx->nonce.c, scratch.c, key);
  ctx->cmac.u[0] ^= scratch.u[0];
  ctx->cmac.u[1] ^= scratch.u[1];
  ctx->nonce.c[0] = flags0;
  return 0;
}

c_union c2lean_anon_4 {
  uint64_t u[2];
  uint8_t c[16];
};

c_fn int CRYPTO_ccm128_decrypt_ccm64(CCM128_CONTEXT * ctx, const unsigned char * inp, unsigned char * out, size_t len, ccm128_f stream) {
  size_t n;
  unsigned int i;
  unsigned int L;
  unsigned char flags0 = ctx->nonce.c[0];
  block128_f block = ctx->block;
  void * key = ctx->key;
  union c2lean_anon_4 scratch;
  if (!(flags0 & 64))
    (*block)(ctx->nonce.c, ctx->cmac.c, key);
  ctx->nonce.c[0] = L = flags0 & 7;
  for (n = 0, i = 15 - L; i < 15; ++i) {
    n |= ctx->nonce.c[i];
    ctx->nonce.c[i] = 0;
    n <<= 8;
  }
  n |= ctx->nonce.c[15];
  ctx->nonce.c[15] = 1;
  if (n != len)
    return -1;
  if ((n = len / 16)) {
    (*stream)(inp, out, n, key, ctx->nonce.c, ctx->cmac.c);
    n *= 16;
    inp += n;
    out += n;
    len -= n;
    if (len)
      ctr64_add(ctx->nonce.c, n / 16);
  }
  if (len) {
    (*block)(ctx->nonce.c, scratch.c, key);
    for (i = 0; i < len; ++i)
      ctx->cmac.c[i] ^= (out[i] = scratch.c[i] ^ inp[i]);
    (*block)(ctx->cmac.c, ctx->cmac.c, key);
  }
  for (i = 15 - L; i < 16; ++i)
    ctx->nonce.c[i] = 0;
  (*block)(ctx->nonce.c, scratch.c, key);
  ctx->cmac.u[0] ^= scratch.u[0];
  ctx->cmac.u[1] ^= scratch.u[1];
  ctx->nonce.c[0] = flags0;
  return 0;
}

c_fn size_t CRYPTO_ccm128_tag(CCM128_CONTEXT * ctx, unsigned char * tag, size_t len) {
  unsigned int M = (ctx->nonce.c[0] >> 3) & 7;
  M *= 2;
  M += 2;
  if (len != M)
    return 0;
  memcpy(tag, ctx->cmac.c, M);
  return M;
}

c_tu_end sourceTU

end OpenSSL.CryptoModes.Ccm128
