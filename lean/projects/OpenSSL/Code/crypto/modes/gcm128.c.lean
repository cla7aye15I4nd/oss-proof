import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoModes.Gcm128

open C99

c_tu_begin sourceTU "crypto/modes/gcm128.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int CRYPTO_memcmp(const void * in_a, const void * in_b, size_t len);

c_global extern unsigned int OPENSSL_ia32cap_P[];

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_typedef void (*ctr128_f)(const unsigned char *, unsigned char *, size_t, const void *, const unsigned char *);

c_fwd struct gcm128_context;

c_typedef struct gcm128_context GCM128_CONTEXT;

c_proto void CRYPTO_gcm128_init(GCM128_CONTEXT * ctx, void * key, block128_f block);

c_proto int CRYPTO_gcm128_finish(GCM128_CONTEXT * ctx, const unsigned char * tag, size_t len);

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

c_typedef __c_aligned(1) size_t size_t_aX;

c_fn static void gcm_init_4bit(u128 * Htable, const uint64_t * H) {
  u128 V;
  Htable[0].hi = 0;
  Htable[0].lo = 0;
  V.hi = H[0];
  V.lo = H[1];
  Htable[8] = V;
  do {
    if ((sizeof(size_t)) == 8) {
      uint64_t T = 16212958658533785600ULL & (0 - (V.lo & 1));
      V.lo = (V.hi << 63) | (V.lo >> 1);
      V.hi = (V.hi >> 1) ^ T;
    } else {
      uint32_t T = 3774873600U & (0 - (uint32_t)(V.lo & 1));
      V.lo = (V.hi << 63) | (V.lo >> 1);
      V.hi = (V.hi >> 1) ^ ((uint64_t)T << 32);
    }
  } while (0);
  Htable[4] = V;
  do {
    if ((sizeof(size_t)) == 8) {
      uint64_t T = 16212958658533785600ULL & (0 - (V.lo & 1));
      V.lo = (V.hi << 63) | (V.lo >> 1);
      V.hi = (V.hi >> 1) ^ T;
    } else {
      uint32_t T = 3774873600U & (0 - (uint32_t)(V.lo & 1));
      V.lo = (V.hi << 63) | (V.lo >> 1);
      V.hi = (V.hi >> 1) ^ ((uint64_t)T << 32);
    }
  } while (0);
  Htable[2] = V;
  do {
    if ((sizeof(size_t)) == 8) {
      uint64_t T = 16212958658533785600ULL & (0 - (V.lo & 1));
      V.lo = (V.hi << 63) | (V.lo >> 1);
      V.hi = (V.hi >> 1) ^ T;
    } else {
      uint32_t T = 3774873600U & (0 - (uint32_t)(V.lo & 1));
      V.lo = (V.hi << 63) | (V.lo >> 1);
      V.hi = (V.hi >> 1) ^ ((uint64_t)T << 32);
    }
  } while (0);
  Htable[1] = V;
  Htable[3].hi = V.hi ^ Htable[2].hi, Htable[3].lo = V.lo ^ Htable[2].lo;
  V = Htable[4];
  Htable[5].hi = V.hi ^ Htable[1].hi, Htable[5].lo = V.lo ^ Htable[1].lo;
  Htable[6].hi = V.hi ^ Htable[2].hi, Htable[6].lo = V.lo ^ Htable[2].lo;
  Htable[7].hi = V.hi ^ Htable[3].hi, Htable[7].lo = V.lo ^ Htable[3].lo;
  V = Htable[8];
  Htable[9].hi = V.hi ^ Htable[1].hi, Htable[9].lo = V.lo ^ Htable[1].lo;
  Htable[10].hi = V.hi ^ Htable[2].hi, Htable[10].lo = V.lo ^ Htable[2].lo;
  Htable[11].hi = V.hi ^ Htable[3].hi, Htable[11].lo = V.lo ^ Htable[3].lo;
  Htable[12].hi = V.hi ^ Htable[4].hi, Htable[12].lo = V.lo ^ Htable[4].lo;
  Htable[13].hi = V.hi ^ Htable[5].hi, Htable[13].lo = V.lo ^ Htable[5].lo;
  Htable[14].hi = V.hi ^ Htable[6].hi, Htable[14].lo = V.lo ^ Htable[6].lo;
  Htable[15].hi = V.hi ^ Htable[7].hi, Htable[15].lo = V.lo ^ Htable[7].lo;
}

c_proto void gcm_gmult_4bit(uint64_t * Xi, const u128 * Htable);

c_proto void gcm_ghash_4bit(uint64_t * Xi, const u128 * Htable, const uint8_t * inp, size_t len);

c_proto void gcm_init_clmul(u128 * Htable, const uint64_t * Xi);

c_proto void gcm_gmult_clmul(uint64_t * Xi, const u128 * Htable);

c_proto void gcm_ghash_clmul(uint64_t * Xi, const u128 * Htable, const uint8_t * inp, size_t len);

c_proto void gcm_init_avx(u128 * Htable, const uint64_t * Xi);

c_proto void gcm_gmult_avx(uint64_t * Xi, const u128 * Htable);

c_proto void gcm_ghash_avx(uint64_t * Xi, const u128 * Htable, const uint8_t * inp, size_t len);

c_fn static void gcm_get_funcs(struct gcm_funcs_st * ctx) {
  ctx->ginit = gcm_init_4bit;
  ctx->gmult = ((void *)0);
  ctx->ghash = ((void *)0);
  if (OPENSSL_ia32cap_P[1] & (1 << 1)) {
    if (((OPENSSL_ia32cap_P[1] >> 22) & 65) == 65) {
      ctx->ginit = gcm_init_avx;
      ctx->gmult = gcm_gmult_avx;
      ctx->ghash = gcm_ghash_avx;
    } else {
      ctx->ginit = gcm_init_clmul;
      ctx->gmult = gcm_gmult_clmul;
      ctx->ghash = gcm_ghash_clmul;
    }
    return;
  }
  ctx->gmult = gcm_gmult_4bit;
  ctx->ghash = gcm_ghash_4bit;
  return;
}

c_fn void ossl_gcm_init_4bit(u128 * Htable, const uint64_t * H) {
  struct gcm_funcs_st funcs;
  gcm_get_funcs(&funcs);
  funcs.ginit(Htable, H);
}

c_fn void ossl_gcm_gmult_4bit(uint64_t * Xi, const u128 * Htable) {
  struct gcm_funcs_st funcs;
  gcm_get_funcs(&funcs);
  funcs.gmult(Xi, Htable);
}

c_fn void ossl_gcm_ghash_4bit(uint64_t * Xi, const u128 * Htable, const uint8_t * inp, size_t len) {
  struct gcm_funcs_st funcs;
  uint64_t tmp[2];
  size_t i;
  gcm_get_funcs(&funcs);
  if (funcs.ghash != ((void *)0)) {
    funcs.ghash(Xi, Htable, inp, len);
  } else {
    for (i = 0; i < len; i += 16) {
      memcpy(tmp, &inp[i], (sizeof((tmp))));
      Xi[0] ^= tmp[0];
      Xi[1] ^= tmp[1];
      funcs.gmult(Xi, Htable);
    }
  }
}

c_fn void CRYPTO_gcm128_init(GCM128_CONTEXT * ctx, void * key, block128_f block) {
  const int ossl_is_little_endian = 1234 == 1234;
  memset(ctx, 0, (sizeof((*ctx))));
  ctx->block = block;
  ctx->key = key;
  (*block)(ctx->H.c, ctx->H.c, key);
  if ((ossl_is_little_endian)) {
    ctx->H.u[0] = __c_stmt_expr({ uint64_t ret_ = (ctx->H.u[0]); __asm__("bswapq %0" : "+r"(ret_) : ); ret_; });
    ctx->H.u[1] = __c_stmt_expr({ uint64_t ret_ = (ctx->H.u[1]); __asm__("bswapq %0" : "+r"(ret_) : ); ret_; });
  }
  gcm_get_funcs(&ctx->funcs);
  ctx->funcs.ginit(ctx->Htable, ctx->H.u);
}

c_fn void CRYPTO_gcm128_setiv(GCM128_CONTEXT * ctx, const unsigned char * iv, size_t len) {
  const int ossl_is_little_endian = 1234 == 1234;
  unsigned int ctr;
  ctx->len.u[0] = 0;
  ctx->len.u[1] = 0;
  ctx->ares = 0;
  ctx->mres = 0;
  if (len == 12) {
    memcpy(ctx->Yi.c, iv, 12);
    ctx->Yi.c[12] = 0;
    ctx->Yi.c[13] = 0;
    ctx->Yi.c[14] = 0;
    ctx->Yi.c[15] = 1;
    ctr = 1;
  } else {
    size_t i;
    uint64_t len0 = len;
    ctx->Xi.u[0] = 0;
    ctx->Xi.u[1] = 0;
    while (len >= 16) {
      for (i = 0; i < 16; ++i)
        ctx->Xi.c[i] ^= iv[i];
      ctx->funcs.gmult(ctx->Xi.u, ctx->Htable);
      iv += 16;
      len -= 16;
    }
    if (len) {
      for (i = 0; i < len; ++i)
        ctx->Xi.c[i] ^= iv[i];
      ctx->funcs.gmult(ctx->Xi.u, ctx->Htable);
    }
    len0 <<= 3;
    if ((ossl_is_little_endian)) {
      ctx->Xi.u[1] ^= __c_stmt_expr({ uint64_t ret_ = (len0); __asm__("bswapq %0" : "+r"(ret_) : ); ret_; });
    } else {
      ctx->Xi.u[1] ^= len0;
    }
    ctx->funcs.gmult(ctx->Xi.u, ctx->Htable);
    if ((ossl_is_little_endian))
      ctr = __c_stmt_expr({ uint32_t ret_ = (ctx->Xi.d[3]); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
    else
      ctr = ctx->Xi.d[3];
    ctx->Yi.u[0] = ctx->Xi.u[0];
    ctx->Yi.u[1] = ctx->Xi.u[1];
  }
  ctx->Xi.u[0] = 0;
  ctx->Xi.u[1] = 0;
  (*ctx->block)(ctx->Yi.c, ctx->EK0.c, ctx->key);
  ++ctr;
  if ((ossl_is_little_endian))
    ctx->Yi.d[3] = __c_stmt_expr({ uint32_t ret_ = (ctr); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
  else
    ctx->Yi.d[3] = ctr;
}

c_fn int CRYPTO_gcm128_aad(GCM128_CONTEXT * ctx, const unsigned char * aad, size_t len) {
  size_t i;
  unsigned int n;
  uint64_t alen = ctx->len.u[0];
  if (ctx->len.u[1])
    return -2;
  alen += len;
  if (alen > (1ULL << 61) || ((sizeof((len))) == 8 && alen < len))
    return -1;
  ctx->len.u[0] = alen;
  n = ctx->ares;
  if (n) {
    while (n && len) {
      ctx->Xi.c[n] ^= *(aad++);
      .-len;
      n = (n + 1) % 16;
    }
    if (n == 0)
      ctx->funcs.gmult(ctx->Xi.u, ctx->Htable);
    else {
      ctx->ares = n;
      return 0;
    }
  }
  if ((i = (len & (size_t)-16))) {
    ctx->funcs.ghash((ctx)->Xi.u, (ctx)->Htable, aad, i);
    aad += i;
    len -= i;
  }
  if (len) {
    n = (unsigned int)len;
    for (i = 0; i < len; ++i)
      ctx->Xi.c[i] ^= aad[i];
  }
  ctx->ares = n;
  return 0;
}

c_fn int CRYPTO_gcm128_encrypt(GCM128_CONTEXT * ctx, const unsigned char * in, unsigned char * out, size_t len) {
  const int ossl_is_little_endian = 1234 == 1234;
  unsigned int n;
  unsigned int ctr;
  unsigned int mres;
  size_t i;
  uint64_t mlen = ctx->len.u[1];
  block128_f block = ctx->block;
  void * key = ctx->key;
  mlen += len;
  if (mlen > ((1ULL << 36) - 32) || ((sizeof((len))) == 8 && mlen < len))
    return -1;
  ctx->len.u[1] = mlen;
  mres = ctx->mres;
  if (ctx->ares) {
    if (len == 0) {
      ctx->funcs.gmult(ctx->Xi.u, ctx->Htable);
      ctx->ares = 0;
      return 0;
    }
    memcpy(ctx->Xn, ctx->Xi.c, (sizeof((ctx->Xi))));
    ctx->Xi.u[0] = 0;
    ctx->Xi.u[1] = 0;
    mres = (sizeof((ctx->Xi)));
    ctx->ares = 0;
  }
  if ((ossl_is_little_endian))
    ctr = __c_stmt_expr({ uint32_t ret_ = (ctx->Yi.d[3]); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
  else
    ctr = ctx->Yi.d[3];
  n = mres % 16;
  if (16 % (sizeof(size_t)) == 0) {
    do {
      if (n) {
        while (n && len) {
          ctx->Xn[mres++] = *(out++) = *(in++) ^ ctx->EKi.c[n];
          .-len;
          n = (n + 1) % 16;
        }
        if (n == 0) {
          ctx->funcs.ghash((ctx)->Xi.u, (ctx)->Htable, ctx->Xn, mres);
          mres = 0;
        } else {
          ctx->mres = mres;
          return 0;
        }
      }
      if (len >= 16 && mres) {
        ctx->funcs.ghash((ctx)->Xi.u, (ctx)->Htable, ctx->Xn, mres);
        mres = 0;
      }
      while (len >= (3 * 1024)) {
        size_t j = (3 * 1024);
        while (j) {
          size_t_aX * out_t = (size_t_aX *)out;
          const size_t_aX * in_t = (const size_t_aX *)in;
          (*block)(ctx->Yi.c, ctx->EKi.c, key);
          ++ctr;
          if ((ossl_is_little_endian))
            ctx->Yi.d[3] = __c_stmt_expr({ uint32_t ret_ = (ctr); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
          else
            ctx->Yi.d[3] = ctr;
          for (i = 0; i < 16 / (sizeof(size_t)); ++i)
            out_t[i] = in_t[i] ^ ctx->EKi.t[i];
          out += 16;
          in += 16;
          j -= 16;
        }
        ctx->funcs.ghash((ctx)->Xi.u, (ctx)->Htable, out - (3 * 1024), (3 * 1024));
        len -= (3 * 1024);
      }
      if ((i = (len & (size_t)-16))) {
        size_t j = i;
        while (len >= 16) {
          size_t_aX * out_t = (size_t_aX *)out;
          const size_t_aX * in_t = (const size_t_aX *)in;
          (*block)(ctx->Yi.c, ctx->EKi.c, key);
          ++ctr;
          if ((ossl_is_little_endian))
            ctx->Yi.d[3] = __c_stmt_expr({ uint32_t ret_ = (ctr); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
          else
            ctx->Yi.d[3] = ctr;
          for (i = 0; i < 16 / (sizeof(size_t)); ++i)
            out_t[i] = in_t[i] ^ ctx->EKi.t[i];
          out += 16;
          in += 16;
          len -= 16;
        }
        ctx->funcs.ghash((ctx)->Xi.u, (ctx)->Htable, out - j, j);
      }
      if (len) {
        (*block)(ctx->Yi.c, ctx->EKi.c, key);
        ++ctr;
        if ((ossl_is_little_endian))
          ctx->Yi.d[3] = __c_stmt_expr({ uint32_t ret_ = (ctr); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
        else
          ctx->Yi.d[3] = ctr;
        while (len.-) {
          ctx->Xn[mres++] = out[n] = in[n] ^ ctx->EKi.c[n];
          ++n;
        }
      }
      ctx->mres = mres;
      return 0;
    } while (0);
  }
  for (i = 0; i < len; ++i) {
    if (n == 0) {
      (*block)(ctx->Yi.c, ctx->EKi.c, key);
      ++ctr;
      if ((ossl_is_little_endian))
        ctx->Yi.d[3] = __c_stmt_expr({ uint32_t ret_ = (ctr); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
      else
        ctx->Yi.d[3] = ctr;
    }
    ctx->Xn[mres++] = out[i] = in[i] ^ ctx->EKi.c[n];
    n = (n + 1) % 16;
    if (mres == (sizeof((ctx->Xn)))) {
      ctx->funcs.ghash((ctx)->Xi.u, (ctx)->Htable, ctx->Xn, (sizeof((ctx->Xn))));
      mres = 0;
    }
  }
  ctx->mres = mres;
  return 0;
}

c_fn int CRYPTO_gcm128_decrypt(GCM128_CONTEXT * ctx, const unsigned char * in, unsigned char * out, size_t len) {
  const int ossl_is_little_endian = 1234 == 1234;
  unsigned int n;
  unsigned int ctr;
  unsigned int mres;
  size_t i;
  uint64_t mlen = ctx->len.u[1];
  block128_f block = ctx->block;
  void * key = ctx->key;
  mlen += len;
  if (mlen > ((1ULL << 36) - 32) || ((sizeof((len))) == 8 && mlen < len))
    return -1;
  ctx->len.u[1] = mlen;
  mres = ctx->mres;
  if (ctx->ares) {
    if (len == 0) {
      ctx->funcs.gmult(ctx->Xi.u, ctx->Htable);
      ctx->ares = 0;
      return 0;
    }
    memcpy(ctx->Xn, ctx->Xi.c, (sizeof((ctx->Xi))));
    ctx->Xi.u[0] = 0;
    ctx->Xi.u[1] = 0;
    mres = (sizeof((ctx->Xi)));
    ctx->ares = 0;
  }
  if ((ossl_is_little_endian))
    ctr = __c_stmt_expr({ uint32_t ret_ = (ctx->Yi.d[3]); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
  else
    ctr = ctx->Yi.d[3];
  n = mres % 16;
  if (16 % (sizeof(size_t)) == 0) {
    do {
      if (n) {
        while (n && len) {
          *(out++) = (ctx->Xn[mres++] = *(in++)) ^ ctx->EKi.c[n];
          .-len;
          n = (n + 1) % 16;
        }
        if (n == 0) {
          ctx->funcs.ghash((ctx)->Xi.u, (ctx)->Htable, ctx->Xn, mres);
          mres = 0;
        } else {
          ctx->mres = mres;
          return 0;
        }
      }
      if (len >= 16 && mres) {
        ctx->funcs.ghash((ctx)->Xi.u, (ctx)->Htable, ctx->Xn, mres);
        mres = 0;
      }
      while (len >= (3 * 1024)) {
        size_t j = (3 * 1024);
        ctx->funcs.ghash((ctx)->Xi.u, (ctx)->Htable, in, (3 * 1024));
        while (j) {
          size_t_aX * out_t = (size_t_aX *)out;
          const size_t_aX * in_t = (const size_t_aX *)in;
          (*block)(ctx->Yi.c, ctx->EKi.c, key);
          ++ctr;
          if ((ossl_is_little_endian))
            ctx->Yi.d[3] = __c_stmt_expr({ uint32_t ret_ = (ctr); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
          else
            ctx->Yi.d[3] = ctr;
          for (i = 0; i < 16 / (sizeof(size_t)); ++i)
            out_t[i] = in_t[i] ^ ctx->EKi.t[i];
          out += 16;
          in += 16;
          j -= 16;
        }
        len -= (3 * 1024);
      }
      if ((i = (len & (size_t)-16))) {
        ctx->funcs.ghash((ctx)->Xi.u, (ctx)->Htable, in, i);
        while (len >= 16) {
          size_t_aX * out_t = (size_t_aX *)out;
          const size_t_aX * in_t = (const size_t_aX *)in;
          (*block)(ctx->Yi.c, ctx->EKi.c, key);
          ++ctr;
          if ((ossl_is_little_endian))
            ctx->Yi.d[3] = __c_stmt_expr({ uint32_t ret_ = (ctr); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
          else
            ctx->Yi.d[3] = ctr;
          for (i = 0; i < 16 / (sizeof(size_t)); ++i)
            out_t[i] = in_t[i] ^ ctx->EKi.t[i];
          out += 16;
          in += 16;
          len -= 16;
        }
      }
      if (len) {
        (*block)(ctx->Yi.c, ctx->EKi.c, key);
        ++ctr;
        if ((ossl_is_little_endian))
          ctx->Yi.d[3] = __c_stmt_expr({ uint32_t ret_ = (ctr); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
        else
          ctx->Yi.d[3] = ctr;
        while (len.-) {
          out[n] = (ctx->Xn[mres++] = in[n]) ^ ctx->EKi.c[n];
          ++n;
        }
      }
      ctx->mres = mres;
      return 0;
    } while (0);
  }
  for (i = 0; i < len; ++i) {
    uint8_t c;
    if (n == 0) {
      (*block)(ctx->Yi.c, ctx->EKi.c, key);
      ++ctr;
      if ((ossl_is_little_endian))
        ctx->Yi.d[3] = __c_stmt_expr({ uint32_t ret_ = (ctr); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
      else
        ctx->Yi.d[3] = ctr;
    }
    out[i] = (ctx->Xn[mres++] = c = in[i]) ^ ctx->EKi.c[n];
    n = (n + 1) % 16;
    if (mres == (sizeof((ctx->Xn)))) {
      ctx->funcs.ghash((ctx)->Xi.u, (ctx)->Htable, ctx->Xn, (sizeof((ctx->Xn))));
      mres = 0;
    }
  }
  ctx->mres = mres;
  return 0;
}

c_fn int CRYPTO_gcm128_encrypt_ctr32(GCM128_CONTEXT * ctx, const unsigned char * in, unsigned char * out, size_t len, ctr128_f stream) {
  const int ossl_is_little_endian = 1234 == 1234;
  unsigned int n;
  unsigned int ctr;
  unsigned int mres;
  size_t i;
  uint64_t mlen = ctx->len.u[1];
  void * key = ctx->key;
  mlen += len;
  if (mlen > ((1ULL << 36) - 32) || ((sizeof((len))) == 8 && mlen < len))
    return -1;
  ctx->len.u[1] = mlen;
  mres = ctx->mres;
  if (ctx->ares) {
    if (len == 0) {
      ctx->funcs.gmult(ctx->Xi.u, ctx->Htable);
      ctx->ares = 0;
      return 0;
    }
    memcpy(ctx->Xn, ctx->Xi.c, (sizeof((ctx->Xi))));
    ctx->Xi.u[0] = 0;
    ctx->Xi.u[1] = 0;
    mres = (sizeof((ctx->Xi)));
    ctx->ares = 0;
  }
  if ((ossl_is_little_endian))
    ctr = __c_stmt_expr({ uint32_t ret_ = (ctx->Yi.d[3]); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
  else
    ctr = ctx->Yi.d[3];
  n = mres % 16;
  if (n) {
    while (n && len) {
      ctx->Xn[mres++] = *(out++) = *(in++) ^ ctx->EKi.c[n];
      .-len;
      n = (n + 1) % 16;
    }
    if (n == 0) {
      ctx->funcs.ghash((ctx)->Xi.u, (ctx)->Htable, ctx->Xn, mres);
      mres = 0;
    } else {
      ctx->mres = mres;
      return 0;
    }
  }
  if (len >= 16 && mres) {
    ctx->funcs.ghash((ctx)->Xi.u, (ctx)->Htable, ctx->Xn, mres);
    mres = 0;
  }
  while (len >= (3 * 1024)) {
    (*stream)(in, out, (3 * 1024) / 16, key, ctx->Yi.c);
    ctr += (3 * 1024) / 16;
    if ((ossl_is_little_endian))
      ctx->Yi.d[3] = __c_stmt_expr({ uint32_t ret_ = (ctr); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
    else
      ctx->Yi.d[3] = ctr;
    ctx->funcs.ghash((ctx)->Xi.u, (ctx)->Htable, out, (3 * 1024));
    out += (3 * 1024);
    in += (3 * 1024);
    len -= (3 * 1024);
  }
  if ((i = (len & (size_t)-16))) {
    size_t j = i / 16;
    (*stream)(in, out, j, key, ctx->Yi.c);
    ctr += (unsigned int)j;
    if ((ossl_is_little_endian))
      ctx->Yi.d[3] = __c_stmt_expr({ uint32_t ret_ = (ctr); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
    else
      ctx->Yi.d[3] = ctr;
    in += i;
    len -= i;
    ctx->funcs.ghash((ctx)->Xi.u, (ctx)->Htable, out, i);
    out += i;
  }
  if (len) {
    (*ctx->block)(ctx->Yi.c, ctx->EKi.c, key);
    ++ctr;
    if ((ossl_is_little_endian))
      ctx->Yi.d[3] = __c_stmt_expr({ uint32_t ret_ = (ctr); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
    else
      ctx->Yi.d[3] = ctr;
    while (len.-) {
      ctx->Xn[mres++] = out[n] = in[n] ^ ctx->EKi.c[n];
      ++n;
    }
  }
  ctx->mres = mres;
  return 0;
}

c_fn int CRYPTO_gcm128_decrypt_ctr32(GCM128_CONTEXT * ctx, const unsigned char * in, unsigned char * out, size_t len, ctr128_f stream) {
  const int ossl_is_little_endian = 1234 == 1234;
  unsigned int n;
  unsigned int ctr;
  unsigned int mres;
  size_t i;
  uint64_t mlen = ctx->len.u[1];
  void * key = ctx->key;
  mlen += len;
  if (mlen > ((1ULL << 36) - 32) || ((sizeof((len))) == 8 && mlen < len))
    return -1;
  ctx->len.u[1] = mlen;
  mres = ctx->mres;
  if (ctx->ares) {
    if (len == 0) {
      ctx->funcs.gmult(ctx->Xi.u, ctx->Htable);
      ctx->ares = 0;
      return 0;
    }
    memcpy(ctx->Xn, ctx->Xi.c, (sizeof((ctx->Xi))));
    ctx->Xi.u[0] = 0;
    ctx->Xi.u[1] = 0;
    mres = (sizeof((ctx->Xi)));
    ctx->ares = 0;
  }
  if ((ossl_is_little_endian))
    ctr = __c_stmt_expr({ uint32_t ret_ = (ctx->Yi.d[3]); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
  else
    ctr = ctx->Yi.d[3];
  n = mres % 16;
  if (n) {
    while (n && len) {
      *(out++) = (ctx->Xn[mres++] = *(in++)) ^ ctx->EKi.c[n];
      .-len;
      n = (n + 1) % 16;
    }
    if (n == 0) {
      ctx->funcs.ghash((ctx)->Xi.u, (ctx)->Htable, ctx->Xn, mres);
      mres = 0;
    } else {
      ctx->mres = mres;
      return 0;
    }
  }
  if (len >= 16 && mres) {
    ctx->funcs.ghash((ctx)->Xi.u, (ctx)->Htable, ctx->Xn, mres);
    mres = 0;
  }
  while (len >= (3 * 1024)) {
    ctx->funcs.ghash((ctx)->Xi.u, (ctx)->Htable, in, (3 * 1024));
    (*stream)(in, out, (3 * 1024) / 16, key, ctx->Yi.c);
    ctr += (3 * 1024) / 16;
    if ((ossl_is_little_endian))
      ctx->Yi.d[3] = __c_stmt_expr({ uint32_t ret_ = (ctr); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
    else
      ctx->Yi.d[3] = ctr;
    out += (3 * 1024);
    in += (3 * 1024);
    len -= (3 * 1024);
  }
  if ((i = (len & (size_t)-16))) {
    size_t j = i / 16;
    ctx->funcs.ghash((ctx)->Xi.u, (ctx)->Htable, in, i);
    (*stream)(in, out, j, key, ctx->Yi.c);
    ctr += (unsigned int)j;
    if ((ossl_is_little_endian))
      ctx->Yi.d[3] = __c_stmt_expr({ uint32_t ret_ = (ctr); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
    else
      ctx->Yi.d[3] = ctr;
    out += i;
    in += i;
    len -= i;
  }
  if (len) {
    (*ctx->block)(ctx->Yi.c, ctx->EKi.c, key);
    ++ctr;
    if ((ossl_is_little_endian))
      ctx->Yi.d[3] = __c_stmt_expr({ uint32_t ret_ = (ctr); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
    else
      ctx->Yi.d[3] = ctr;
    while (len.-) {
      out[n] = (ctx->Xn[mres++] = in[n]) ^ ctx->EKi.c[n];
      ++n;
    }
  }
  ctx->mres = mres;
  return 0;
}

c_fn int CRYPTO_gcm128_finish(GCM128_CONTEXT * ctx, const unsigned char * tag, size_t len) {
  const int ossl_is_little_endian = 1234 == 1234;
  uint64_t alen = ctx->len.u[0] << 3;
  uint64_t clen = ctx->len.u[1] << 3;
  u128 bitlen;
  unsigned int mres = ctx->mres;
  if (mres) {
    unsigned int blocks = (mres + 15) & -16;
    memset(ctx->Xn + mres, 0, blocks - mres);
    mres = blocks;
    if (mres == (sizeof((ctx->Xn)))) {
      ctx->funcs.ghash((ctx)->Xi.u, (ctx)->Htable, ctx->Xn, mres);
      mres = 0;
    }
  } else
    if (ctx->ares) {
      ctx->funcs.gmult(ctx->Xi.u, ctx->Htable);
    }
  if ((ossl_is_little_endian)) {
    alen = __c_stmt_expr({ uint64_t ret_ = (alen); __asm__("bswapq %0" : "+r"(ret_) : ); ret_; });
    clen = __c_stmt_expr({ uint64_t ret_ = (clen); __asm__("bswapq %0" : "+r"(ret_) : ); ret_; });
  }
  bitlen.hi = alen;
  bitlen.lo = clen;
  memcpy(ctx->Xn + mres, &bitlen, (sizeof((bitlen))));
  mres += (sizeof((bitlen)));
  ctx->funcs.ghash((ctx)->Xi.u, (ctx)->Htable, ctx->Xn, mres);
  ctx->Xi.u[0] ^= ctx->EK0.u[0];
  ctx->Xi.u[1] ^= ctx->EK0.u[1];
  if (tag && len <= (sizeof((ctx->Xi))))
    return CRYPTO_memcmp(ctx->Xi.c, tag, len);
  else
    return -1;
}

c_fn void CRYPTO_gcm128_tag(GCM128_CONTEXT * ctx, unsigned char * tag, size_t len) {
  CRYPTO_gcm128_finish(ctx, ((void *)0), 0);
  memcpy(tag, ctx->Xi.c, len <= (sizeof((ctx->Xi.c))) ? len : (sizeof((ctx->Xi.c))));
}

c_fn GCM128_CONTEXT * CRYPTO_gcm128_new(void * key, block128_f block) {
  GCM128_CONTEXT * ret;
  if ((ret = CRYPTO_malloc((sizeof((*ret))), "crypto/modes/gcm128.c", 1642)) != ((void *)0))
    CRYPTO_gcm128_init(ret, key, block);
  return ret;
}

c_fn void CRYPTO_gcm128_release(GCM128_CONTEXT * ctx) {
  CRYPTO_clear_free(ctx, (sizeof((*ctx))), "crypto/modes/gcm128.c", 1650);
}

c_tu_end sourceTU

end OpenSSL.CryptoModes.Gcm128
