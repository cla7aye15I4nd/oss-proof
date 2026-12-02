import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAscon.AsconAead128

open C99

c_tu_begin sourceTU "crypto/ascon/ascon_aead128.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_typedef struct {
  uint64_t state[5];
  uint64_t key[2];
  size_t offset;
  uint64_t flags;
} ascon_aead128_ctx;

c_typedef ascon_aead128_ctx ASCON_AEAD_CTX;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_fn static inline __uint64_t __uint64_identity(__uint64_t __x) {
  return __x;
}

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int CRYPTO_memcmp(const void * in_a, const void * in_b, size_t len);

c_pp "__attribute__((unused))"
c_fn static inline unsigned char * OPENSSL_store_u64_le(unsigned char * out, uint64_t val) {
  uint64_t t = __uint64_identity(val);
  memcpy(out, (unsigned char *)&t, 8);
  return out + 8;
}

c_pp "__attribute__((unused))"
c_fn static inline const unsigned char * OPENSSL_load_u64_le(uint64_t * val, const unsigned char * in) {
  uint64_t t;
  memcpy((unsigned char *)&t, in, 8);
  *val = __uint64_identity(t);
  return in + 8;
}

c_fn static inline void ascon_aead128_update(ascon_aead128_ctx * ctx, unsigned char * out, const unsigned char * in, size_t len) {
  uint64_t s0;
  uint64_t s1;
  uint64_t s2;
  uint64_t s3;
  uint64_t s4;
  uint64_t flags;
  unsigned char pad = 1;
  if (ctx->flags & 9223372036854775808ULL) {
    flags = ctx->flags;
    if (flags & 1ULL) {
      ctx->flags = 0;
      ascon_aead128_update(ctx, ((void *)0), &pad, 1);
      do {
        do {
          do {
            ctx->state[2] ^= 180ULL;
          } while (0);
          do {
            uint64_t q0;
            uint64_t q1;
            ctx->state[0] ^= ctx->state[4];
            ctx->state[4] ^= ctx->state[3];
            ctx->state[2] ^= ctx->state[1];
            q0 = ctx->state[0] & (~ctx->state[4]);
            q1 = ctx->state[2] & (~ctx->state[1]);
            ctx->state[0] ^= q1;
            q1 = ctx->state[4] & (~ctx->state[3]);
            ctx->state[2] ^= q1;
            q1 = ctx->state[1] & (~ctx->state[0]);
            ctx->state[4] ^= q1;
            q1 = ctx->state[3] & (~ctx->state[2]);
            ctx->state[1] ^= q1;
            ctx->state[3] ^= q0;
            ctx->state[1] ^= ctx->state[0];
            ctx->state[3] ^= ctx->state[2];
            ctx->state[0] ^= ctx->state[4];
            ctx->state[2] = ~ctx->state[2];
          } while (0);
          do {
            ctx->state[0] ^= ((ctx->state[0] << (64 - 19)) | (ctx->state[0] >> 19)) ^ ((ctx->state[0] << (64 - 28)) | (ctx->state[0] >> 28));
            ctx->state[1] ^= ((ctx->state[1] << (64 - 61)) | (ctx->state[1] >> 61)) ^ ((ctx->state[1] << (64 - 39)) | (ctx->state[1] >> 39));
            ctx->state[2] ^= ((ctx->state[2] << (64 - 1)) | (ctx->state[2] >> 1)) ^ ((ctx->state[2] << (64 - 6)) | (ctx->state[2] >> 6));
            ctx->state[3] ^= ((ctx->state[3] << (64 - 10)) | (ctx->state[3] >> 10)) ^ ((ctx->state[3] << (64 - 17)) | (ctx->state[3] >> 17));
            ctx->state[4] ^= ((ctx->state[4] << (64 - 7)) | (ctx->state[4] >> 7)) ^ ((ctx->state[4] << (64 - 41)) | (ctx->state[4] >> 41));
          } while (0);
        } while (0);
        do {
          do {
            ctx->state[2] ^= 165ULL;
          } while (0);
          do {
            uint64_t q0;
            uint64_t q1;
            ctx->state[0] ^= ctx->state[4];
            ctx->state[4] ^= ctx->state[3];
            ctx->state[2] ^= ctx->state[1];
            q0 = ctx->state[0] & (~ctx->state[4]);
            q1 = ctx->state[2] & (~ctx->state[1]);
            ctx->state[0] ^= q1;
            q1 = ctx->state[4] & (~ctx->state[3]);
            ctx->state[2] ^= q1;
            q1 = ctx->state[1] & (~ctx->state[0]);
            ctx->state[4] ^= q1;
            q1 = ctx->state[3] & (~ctx->state[2]);
            ctx->state[1] ^= q1;
            ctx->state[3] ^= q0;
            ctx->state[1] ^= ctx->state[0];
            ctx->state[3] ^= ctx->state[2];
            ctx->state[0] ^= ctx->state[4];
            ctx->state[2] = ~ctx->state[2];
          } while (0);
          do {
            ctx->state[0] ^= ((ctx->state[0] << (64 - 19)) | (ctx->state[0] >> 19)) ^ ((ctx->state[0] << (64 - 28)) | (ctx->state[0] >> 28));
            ctx->state[1] ^= ((ctx->state[1] << (64 - 61)) | (ctx->state[1] >> 61)) ^ ((ctx->state[1] << (64 - 39)) | (ctx->state[1] >> 39));
            ctx->state[2] ^= ((ctx->state[2] << (64 - 1)) | (ctx->state[2] >> 1)) ^ ((ctx->state[2] << (64 - 6)) | (ctx->state[2] >> 6));
            ctx->state[3] ^= ((ctx->state[3] << (64 - 10)) | (ctx->state[3] >> 10)) ^ ((ctx->state[3] << (64 - 17)) | (ctx->state[3] >> 17));
            ctx->state[4] ^= ((ctx->state[4] << (64 - 7)) | (ctx->state[4] >> 7)) ^ ((ctx->state[4] << (64 - 41)) | (ctx->state[4] >> 41));
          } while (0);
        } while (0);
        do {
          do {
            ctx->state[2] ^= 150ULL;
          } while (0);
          do {
            uint64_t q0;
            uint64_t q1;
            ctx->state[0] ^= ctx->state[4];
            ctx->state[4] ^= ctx->state[3];
            ctx->state[2] ^= ctx->state[1];
            q0 = ctx->state[0] & (~ctx->state[4]);
            q1 = ctx->state[2] & (~ctx->state[1]);
            ctx->state[0] ^= q1;
            q1 = ctx->state[4] & (~ctx->state[3]);
            ctx->state[2] ^= q1;
            q1 = ctx->state[1] & (~ctx->state[0]);
            ctx->state[4] ^= q1;
            q1 = ctx->state[3] & (~ctx->state[2]);
            ctx->state[1] ^= q1;
            ctx->state[3] ^= q0;
            ctx->state[1] ^= ctx->state[0];
            ctx->state[3] ^= ctx->state[2];
            ctx->state[0] ^= ctx->state[4];
            ctx->state[2] = ~ctx->state[2];
          } while (0);
          do {
            ctx->state[0] ^= ((ctx->state[0] << (64 - 19)) | (ctx->state[0] >> 19)) ^ ((ctx->state[0] << (64 - 28)) | (ctx->state[0] >> 28));
            ctx->state[1] ^= ((ctx->state[1] << (64 - 61)) | (ctx->state[1] >> 61)) ^ ((ctx->state[1] << (64 - 39)) | (ctx->state[1] >> 39));
            ctx->state[2] ^= ((ctx->state[2] << (64 - 1)) | (ctx->state[2] >> 1)) ^ ((ctx->state[2] << (64 - 6)) | (ctx->state[2] >> 6));
            ctx->state[3] ^= ((ctx->state[3] << (64 - 10)) | (ctx->state[3] >> 10)) ^ ((ctx->state[3] << (64 - 17)) | (ctx->state[3] >> 17));
            ctx->state[4] ^= ((ctx->state[4] << (64 - 7)) | (ctx->state[4] >> 7)) ^ ((ctx->state[4] << (64 - 41)) | (ctx->state[4] >> 41));
          } while (0);
        } while (0);
        do {
          do {
            ctx->state[2] ^= 135ULL;
          } while (0);
          do {
            uint64_t q0;
            uint64_t q1;
            ctx->state[0] ^= ctx->state[4];
            ctx->state[4] ^= ctx->state[3];
            ctx->state[2] ^= ctx->state[1];
            q0 = ctx->state[0] & (~ctx->state[4]);
            q1 = ctx->state[2] & (~ctx->state[1]);
            ctx->state[0] ^= q1;
            q1 = ctx->state[4] & (~ctx->state[3]);
            ctx->state[2] ^= q1;
            q1 = ctx->state[1] & (~ctx->state[0]);
            ctx->state[4] ^= q1;
            q1 = ctx->state[3] & (~ctx->state[2]);
            ctx->state[1] ^= q1;
            ctx->state[3] ^= q0;
            ctx->state[1] ^= ctx->state[0];
            ctx->state[3] ^= ctx->state[2];
            ctx->state[0] ^= ctx->state[4];
            ctx->state[2] = ~ctx->state[2];
          } while (0);
          do {
            ctx->state[0] ^= ((ctx->state[0] << (64 - 19)) | (ctx->state[0] >> 19)) ^ ((ctx->state[0] << (64 - 28)) | (ctx->state[0] >> 28));
            ctx->state[1] ^= ((ctx->state[1] << (64 - 61)) | (ctx->state[1] >> 61)) ^ ((ctx->state[1] << (64 - 39)) | (ctx->state[1] >> 39));
            ctx->state[2] ^= ((ctx->state[2] << (64 - 1)) | (ctx->state[2] >> 1)) ^ ((ctx->state[2] << (64 - 6)) | (ctx->state[2] >> 6));
            ctx->state[3] ^= ((ctx->state[3] << (64 - 10)) | (ctx->state[3] >> 10)) ^ ((ctx->state[3] << (64 - 17)) | (ctx->state[3] >> 17));
            ctx->state[4] ^= ((ctx->state[4] << (64 - 7)) | (ctx->state[4] >> 7)) ^ ((ctx->state[4] << (64 - 41)) | (ctx->state[4] >> 41));
          } while (0);
        } while (0);
        do {
          do {
            ctx->state[2] ^= 120ULL;
          } while (0);
          do {
            uint64_t q0;
            uint64_t q1;
            ctx->state[0] ^= ctx->state[4];
            ctx->state[4] ^= ctx->state[3];
            ctx->state[2] ^= ctx->state[1];
            q0 = ctx->state[0] & (~ctx->state[4]);
            q1 = ctx->state[2] & (~ctx->state[1]);
            ctx->state[0] ^= q1;
            q1 = ctx->state[4] & (~ctx->state[3]);
            ctx->state[2] ^= q1;
            q1 = ctx->state[1] & (~ctx->state[0]);
            ctx->state[4] ^= q1;
            q1 = ctx->state[3] & (~ctx->state[2]);
            ctx->state[1] ^= q1;
            ctx->state[3] ^= q0;
            ctx->state[1] ^= ctx->state[0];
            ctx->state[3] ^= ctx->state[2];
            ctx->state[0] ^= ctx->state[4];
            ctx->state[2] = ~ctx->state[2];
          } while (0);
          do {
            ctx->state[0] ^= ((ctx->state[0] << (64 - 19)) | (ctx->state[0] >> 19)) ^ ((ctx->state[0] << (64 - 28)) | (ctx->state[0] >> 28));
            ctx->state[1] ^= ((ctx->state[1] << (64 - 61)) | (ctx->state[1] >> 61)) ^ ((ctx->state[1] << (64 - 39)) | (ctx->state[1] >> 39));
            ctx->state[2] ^= ((ctx->state[2] << (64 - 1)) | (ctx->state[2] >> 1)) ^ ((ctx->state[2] << (64 - 6)) | (ctx->state[2] >> 6));
            ctx->state[3] ^= ((ctx->state[3] << (64 - 10)) | (ctx->state[3] >> 10)) ^ ((ctx->state[3] << (64 - 17)) | (ctx->state[3] >> 17));
            ctx->state[4] ^= ((ctx->state[4] << (64 - 7)) | (ctx->state[4] >> 7)) ^ ((ctx->state[4] << (64 - 41)) | (ctx->state[4] >> 41));
          } while (0);
        } while (0);
        do {
          do {
            ctx->state[2] ^= 105ULL;
          } while (0);
          do {
            uint64_t q0;
            uint64_t q1;
            ctx->state[0] ^= ctx->state[4];
            ctx->state[4] ^= ctx->state[3];
            ctx->state[2] ^= ctx->state[1];
            q0 = ctx->state[0] & (~ctx->state[4]);
            q1 = ctx->state[2] & (~ctx->state[1]);
            ctx->state[0] ^= q1;
            q1 = ctx->state[4] & (~ctx->state[3]);
            ctx->state[2] ^= q1;
            q1 = ctx->state[1] & (~ctx->state[0]);
            ctx->state[4] ^= q1;
            q1 = ctx->state[3] & (~ctx->state[2]);
            ctx->state[1] ^= q1;
            ctx->state[3] ^= q0;
            ctx->state[1] ^= ctx->state[0];
            ctx->state[3] ^= ctx->state[2];
            ctx->state[0] ^= ctx->state[4];
            ctx->state[2] = ~ctx->state[2];
          } while (0);
          do {
            ctx->state[0] ^= ((ctx->state[0] << (64 - 19)) | (ctx->state[0] >> 19)) ^ ((ctx->state[0] << (64 - 28)) | (ctx->state[0] >> 28));
            ctx->state[1] ^= ((ctx->state[1] << (64 - 61)) | (ctx->state[1] >> 61)) ^ ((ctx->state[1] << (64 - 39)) | (ctx->state[1] >> 39));
            ctx->state[2] ^= ((ctx->state[2] << (64 - 1)) | (ctx->state[2] >> 1)) ^ ((ctx->state[2] << (64 - 6)) | (ctx->state[2] >> 6));
            ctx->state[3] ^= ((ctx->state[3] << (64 - 10)) | (ctx->state[3] >> 10)) ^ ((ctx->state[3] << (64 - 17)) | (ctx->state[3] >> 17));
            ctx->state[4] ^= ((ctx->state[4] << (64 - 7)) | (ctx->state[4] >> 7)) ^ ((ctx->state[4] << (64 - 41)) | (ctx->state[4] >> 41));
          } while (0);
        } while (0);
        do {
          do {
            ctx->state[2] ^= 90ULL;
          } while (0);
          do {
            uint64_t q0;
            uint64_t q1;
            ctx->state[0] ^= ctx->state[4];
            ctx->state[4] ^= ctx->state[3];
            ctx->state[2] ^= ctx->state[1];
            q0 = ctx->state[0] & (~ctx->state[4]);
            q1 = ctx->state[2] & (~ctx->state[1]);
            ctx->state[0] ^= q1;
            q1 = ctx->state[4] & (~ctx->state[3]);
            ctx->state[2] ^= q1;
            q1 = ctx->state[1] & (~ctx->state[0]);
            ctx->state[4] ^= q1;
            q1 = ctx->state[3] & (~ctx->state[2]);
            ctx->state[1] ^= q1;
            ctx->state[3] ^= q0;
            ctx->state[1] ^= ctx->state[0];
            ctx->state[3] ^= ctx->state[2];
            ctx->state[0] ^= ctx->state[4];
            ctx->state[2] = ~ctx->state[2];
          } while (0);
          do {
            ctx->state[0] ^= ((ctx->state[0] << (64 - 19)) | (ctx->state[0] >> 19)) ^ ((ctx->state[0] << (64 - 28)) | (ctx->state[0] >> 28));
            ctx->state[1] ^= ((ctx->state[1] << (64 - 61)) | (ctx->state[1] >> 61)) ^ ((ctx->state[1] << (64 - 39)) | (ctx->state[1] >> 39));
            ctx->state[2] ^= ((ctx->state[2] << (64 - 1)) | (ctx->state[2] >> 1)) ^ ((ctx->state[2] << (64 - 6)) | (ctx->state[2] >> 6));
            ctx->state[3] ^= ((ctx->state[3] << (64 - 10)) | (ctx->state[3] >> 10)) ^ ((ctx->state[3] << (64 - 17)) | (ctx->state[3] >> 17));
            ctx->state[4] ^= ((ctx->state[4] << (64 - 7)) | (ctx->state[4] >> 7)) ^ ((ctx->state[4] << (64 - 41)) | (ctx->state[4] >> 41));
          } while (0);
        } while (0);
        do {
          do {
            ctx->state[2] ^= 75ULL;
          } while (0);
          do {
            uint64_t q0;
            uint64_t q1;
            ctx->state[0] ^= ctx->state[4];
            ctx->state[4] ^= ctx->state[3];
            ctx->state[2] ^= ctx->state[1];
            q0 = ctx->state[0] & (~ctx->state[4]);
            q1 = ctx->state[2] & (~ctx->state[1]);
            ctx->state[0] ^= q1;
            q1 = ctx->state[4] & (~ctx->state[3]);
            ctx->state[2] ^= q1;
            q1 = ctx->state[1] & (~ctx->state[0]);
            ctx->state[4] ^= q1;
            q1 = ctx->state[3] & (~ctx->state[2]);
            ctx->state[1] ^= q1;
            ctx->state[3] ^= q0;
            ctx->state[1] ^= ctx->state[0];
            ctx->state[3] ^= ctx->state[2];
            ctx->state[0] ^= ctx->state[4];
            ctx->state[2] = ~ctx->state[2];
          } while (0);
          do {
            ctx->state[0] ^= ((ctx->state[0] << (64 - 19)) | (ctx->state[0] >> 19)) ^ ((ctx->state[0] << (64 - 28)) | (ctx->state[0] >> 28));
            ctx->state[1] ^= ((ctx->state[1] << (64 - 61)) | (ctx->state[1] >> 61)) ^ ((ctx->state[1] << (64 - 39)) | (ctx->state[1] >> 39));
            ctx->state[2] ^= ((ctx->state[2] << (64 - 1)) | (ctx->state[2] >> 1)) ^ ((ctx->state[2] << (64 - 6)) | (ctx->state[2] >> 6));
            ctx->state[3] ^= ((ctx->state[3] << (64 - 10)) | (ctx->state[3] >> 10)) ^ ((ctx->state[3] << (64 - 17)) | (ctx->state[3] >> 17));
            ctx->state[4] ^= ((ctx->state[4] << (64 - 7)) | (ctx->state[4] >> 7)) ^ ((ctx->state[4] << (64 - 41)) | (ctx->state[4] >> 41));
          } while (0);
        } while (0);
      } while (0);
      flags ^= 1ULL;
      ctx->offset = 0;
    }
    ctx->state[4] ^= 9223372036854775808ULL;
    flags ^= 9223372036854775808ULL;
    ctx->flags = flags;
  }
  s0 = ctx->state[0];
  s1 = ctx->state[1];
  s2 = ctx->state[2];
  s3 = ctx->state[3];
  s4 = ctx->state[4];
  while (len.-) {
    unsigned char ob;
    unsigned char ib = *in++;
    if (ctx->offset >= 16) {
      do {
        do {
          do {
            s2 ^= 180ULL;
          } while (0);
          do {
            uint64_t q0;
            uint64_t q1;
            s0 ^= s4;
            s4 ^= s3;
            s2 ^= s1;
            q0 = s0 & (~s4);
            q1 = s2 & (~s1);
            s0 ^= q1;
            q1 = s4 & (~s3);
            s2 ^= q1;
            q1 = s1 & (~s0);
            s4 ^= q1;
            q1 = s3 & (~s2);
            s1 ^= q1;
            s3 ^= q0;
            s1 ^= s0;
            s3 ^= s2;
            s0 ^= s4;
            s2 = ~s2;
          } while (0);
          do {
            s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
            s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
            s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
            s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
            s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
          } while (0);
        } while (0);
        do {
          do {
            s2 ^= 165ULL;
          } while (0);
          do {
            uint64_t q0;
            uint64_t q1;
            s0 ^= s4;
            s4 ^= s3;
            s2 ^= s1;
            q0 = s0 & (~s4);
            q1 = s2 & (~s1);
            s0 ^= q1;
            q1 = s4 & (~s3);
            s2 ^= q1;
            q1 = s1 & (~s0);
            s4 ^= q1;
            q1 = s3 & (~s2);
            s1 ^= q1;
            s3 ^= q0;
            s1 ^= s0;
            s3 ^= s2;
            s0 ^= s4;
            s2 = ~s2;
          } while (0);
          do {
            s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
            s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
            s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
            s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
            s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
          } while (0);
        } while (0);
        do {
          do {
            s2 ^= 150ULL;
          } while (0);
          do {
            uint64_t q0;
            uint64_t q1;
            s0 ^= s4;
            s4 ^= s3;
            s2 ^= s1;
            q0 = s0 & (~s4);
            q1 = s2 & (~s1);
            s0 ^= q1;
            q1 = s4 & (~s3);
            s2 ^= q1;
            q1 = s1 & (~s0);
            s4 ^= q1;
            q1 = s3 & (~s2);
            s1 ^= q1;
            s3 ^= q0;
            s1 ^= s0;
            s3 ^= s2;
            s0 ^= s4;
            s2 = ~s2;
          } while (0);
          do {
            s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
            s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
            s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
            s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
            s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
          } while (0);
        } while (0);
        do {
          do {
            s2 ^= 135ULL;
          } while (0);
          do {
            uint64_t q0;
            uint64_t q1;
            s0 ^= s4;
            s4 ^= s3;
            s2 ^= s1;
            q0 = s0 & (~s4);
            q1 = s2 & (~s1);
            s0 ^= q1;
            q1 = s4 & (~s3);
            s2 ^= q1;
            q1 = s1 & (~s0);
            s4 ^= q1;
            q1 = s3 & (~s2);
            s1 ^= q1;
            s3 ^= q0;
            s1 ^= s0;
            s3 ^= s2;
            s0 ^= s4;
            s2 = ~s2;
          } while (0);
          do {
            s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
            s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
            s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
            s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
            s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
          } while (0);
        } while (0);
        do {
          do {
            s2 ^= 120ULL;
          } while (0);
          do {
            uint64_t q0;
            uint64_t q1;
            s0 ^= s4;
            s4 ^= s3;
            s2 ^= s1;
            q0 = s0 & (~s4);
            q1 = s2 & (~s1);
            s0 ^= q1;
            q1 = s4 & (~s3);
            s2 ^= q1;
            q1 = s1 & (~s0);
            s4 ^= q1;
            q1 = s3 & (~s2);
            s1 ^= q1;
            s3 ^= q0;
            s1 ^= s0;
            s3 ^= s2;
            s0 ^= s4;
            s2 = ~s2;
          } while (0);
          do {
            s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
            s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
            s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
            s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
            s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
          } while (0);
        } while (0);
        do {
          do {
            s2 ^= 105ULL;
          } while (0);
          do {
            uint64_t q0;
            uint64_t q1;
            s0 ^= s4;
            s4 ^= s3;
            s2 ^= s1;
            q0 = s0 & (~s4);
            q1 = s2 & (~s1);
            s0 ^= q1;
            q1 = s4 & (~s3);
            s2 ^= q1;
            q1 = s1 & (~s0);
            s4 ^= q1;
            q1 = s3 & (~s2);
            s1 ^= q1;
            s3 ^= q0;
            s1 ^= s0;
            s3 ^= s2;
            s0 ^= s4;
            s2 = ~s2;
          } while (0);
          do {
            s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
            s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
            s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
            s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
            s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
          } while (0);
        } while (0);
        do {
          do {
            s2 ^= 90ULL;
          } while (0);
          do {
            uint64_t q0;
            uint64_t q1;
            s0 ^= s4;
            s4 ^= s3;
            s2 ^= s1;
            q0 = s0 & (~s4);
            q1 = s2 & (~s1);
            s0 ^= q1;
            q1 = s4 & (~s3);
            s2 ^= q1;
            q1 = s1 & (~s0);
            s4 ^= q1;
            q1 = s3 & (~s2);
            s1 ^= q1;
            s3 ^= q0;
            s1 ^= s0;
            s3 ^= s2;
            s0 ^= s4;
            s2 = ~s2;
          } while (0);
          do {
            s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
            s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
            s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
            s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
            s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
          } while (0);
        } while (0);
        do {
          do {
            s2 ^= 75ULL;
          } while (0);
          do {
            uint64_t q0;
            uint64_t q1;
            s0 ^= s4;
            s4 ^= s3;
            s2 ^= s1;
            q0 = s0 & (~s4);
            q1 = s2 & (~s1);
            s0 ^= q1;
            q1 = s4 & (~s3);
            s2 ^= q1;
            q1 = s1 & (~s0);
            s4 ^= q1;
            q1 = s3 & (~s2);
            s1 ^= q1;
            s3 ^= q0;
            s1 ^= s0;
            s3 ^= s2;
            s0 ^= s4;
            s2 = ~s2;
          } while (0);
          do {
            s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
            s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
            s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
            s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
            s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
          } while (0);
        } while (0);
      } while (0);
      ctx->offset = 0;
    }
    if (ctx->flags & 2ULL) {
      if (ctx->offset >= 8) {
        ob = (unsigned char)(s1 >> 8 * (ctx->offset & 7)) ^ ib;
        s1 ^= (uint64_t)(ob) << 8 * (ctx->offset & 7);
      } else {
        ob = (unsigned char)(s0 >> 8 * ctx->offset) ^ ib;
        s0 ^= (uint64_t)(ob) << 8 * ctx->offset;
      }
    } else {
      if (ctx->offset >= 8) {
        s1 ^= (uint64_t)(ib) << 8 * (ctx->offset & 7);
        ob = (unsigned char)(s1 >> 8 * (ctx->offset & 7));
      } else {
        s0 ^= (uint64_t)(ib) << 8 * ctx->offset;
        ob = (unsigned char)(s0 >> 8 * ctx->offset);
      }
    }
    if (out != ((void *)0))
      *out++ = ob;
    ctx->offset++;
  }
  ctx->state[0] = s0;
  ctx->state[1] = s1;
  ctx->state[2] = s2;
  ctx->state[3] = s3;
  ctx->state[4] = s4;
}

c_fn static void ascon_aead128_encrypt_update(ascon_aead128_ctx * ctx, unsigned char * ct, const unsigned char * pt, size_t len) {
  ascon_aead128_update(ctx, ct, pt, len);
}

c_fn static void ascon_aead128_decrypt_update(ascon_aead128_ctx * ctx, unsigned char * pt, const unsigned char * ct, size_t len) {
  ctx->flags |= 2ULL;
  ascon_aead128_update(ctx, pt, ct, len);
}

c_fn static void ascon_aead128_init(ascon_aead128_ctx * ctx, const unsigned char * k, const unsigned char * n) {
  uint64_t s0;
  uint64_t s1;
  uint64_t s2;
  uint64_t s3;
  uint64_t s4;
  uint64_t k0;
  uint64_t k1;
  OPENSSL_load_u64_le(&s1, k);
  OPENSSL_load_u64_le(&s2, k + 8);
  OPENSSL_load_u64_le(&s3, n);
  OPENSSL_load_u64_le(&s4, n + 8);
  ctx->key[0] = k0 = s1;
  ctx->key[1] = k1 = s2;
  s0 = 17594342703105ULL;
  do {
    do {
      do {
        s2 ^= 240ULL;
      } while (0);
      do {
        uint64_t q0;
        uint64_t q1;
        s0 ^= s4;
        s4 ^= s3;
        s2 ^= s1;
        q0 = s0 & (~s4);
        q1 = s2 & (~s1);
        s0 ^= q1;
        q1 = s4 & (~s3);
        s2 ^= q1;
        q1 = s1 & (~s0);
        s4 ^= q1;
        q1 = s3 & (~s2);
        s1 ^= q1;
        s3 ^= q0;
        s1 ^= s0;
        s3 ^= s2;
        s0 ^= s4;
        s2 = ~s2;
      } while (0);
      do {
        s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
        s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
        s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
        s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
        s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
      } while (0);
    } while (0);
    do {
      do {
        s2 ^= 225ULL;
      } while (0);
      do {
        uint64_t q0;
        uint64_t q1;
        s0 ^= s4;
        s4 ^= s3;
        s2 ^= s1;
        q0 = s0 & (~s4);
        q1 = s2 & (~s1);
        s0 ^= q1;
        q1 = s4 & (~s3);
        s2 ^= q1;
        q1 = s1 & (~s0);
        s4 ^= q1;
        q1 = s3 & (~s2);
        s1 ^= q1;
        s3 ^= q0;
        s1 ^= s0;
        s3 ^= s2;
        s0 ^= s4;
        s2 = ~s2;
      } while (0);
      do {
        s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
        s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
        s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
        s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
        s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
      } while (0);
    } while (0);
    do {
      do {
        s2 ^= 210ULL;
      } while (0);
      do {
        uint64_t q0;
        uint64_t q1;
        s0 ^= s4;
        s4 ^= s3;
        s2 ^= s1;
        q0 = s0 & (~s4);
        q1 = s2 & (~s1);
        s0 ^= q1;
        q1 = s4 & (~s3);
        s2 ^= q1;
        q1 = s1 & (~s0);
        s4 ^= q1;
        q1 = s3 & (~s2);
        s1 ^= q1;
        s3 ^= q0;
        s1 ^= s0;
        s3 ^= s2;
        s0 ^= s4;
        s2 = ~s2;
      } while (0);
      do {
        s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
        s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
        s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
        s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
        s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
      } while (0);
    } while (0);
    do {
      do {
        s2 ^= 195ULL;
      } while (0);
      do {
        uint64_t q0;
        uint64_t q1;
        s0 ^= s4;
        s4 ^= s3;
        s2 ^= s1;
        q0 = s0 & (~s4);
        q1 = s2 & (~s1);
        s0 ^= q1;
        q1 = s4 & (~s3);
        s2 ^= q1;
        q1 = s1 & (~s0);
        s4 ^= q1;
        q1 = s3 & (~s2);
        s1 ^= q1;
        s3 ^= q0;
        s1 ^= s0;
        s3 ^= s2;
        s0 ^= s4;
        s2 = ~s2;
      } while (0);
      do {
        s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
        s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
        s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
        s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
        s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
      } while (0);
    } while (0);
    do {
      do {
        do {
          s2 ^= 180ULL;
        } while (0);
        do {
          uint64_t q0;
          uint64_t q1;
          s0 ^= s4;
          s4 ^= s3;
          s2 ^= s1;
          q0 = s0 & (~s4);
          q1 = s2 & (~s1);
          s0 ^= q1;
          q1 = s4 & (~s3);
          s2 ^= q1;
          q1 = s1 & (~s0);
          s4 ^= q1;
          q1 = s3 & (~s2);
          s1 ^= q1;
          s3 ^= q0;
          s1 ^= s0;
          s3 ^= s2;
          s0 ^= s4;
          s2 = ~s2;
        } while (0);
        do {
          s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
          s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
          s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
          s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
          s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
        } while (0);
      } while (0);
      do {
        do {
          s2 ^= 165ULL;
        } while (0);
        do {
          uint64_t q0;
          uint64_t q1;
          s0 ^= s4;
          s4 ^= s3;
          s2 ^= s1;
          q0 = s0 & (~s4);
          q1 = s2 & (~s1);
          s0 ^= q1;
          q1 = s4 & (~s3);
          s2 ^= q1;
          q1 = s1 & (~s0);
          s4 ^= q1;
          q1 = s3 & (~s2);
          s1 ^= q1;
          s3 ^= q0;
          s1 ^= s0;
          s3 ^= s2;
          s0 ^= s4;
          s2 = ~s2;
        } while (0);
        do {
          s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
          s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
          s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
          s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
          s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
        } while (0);
      } while (0);
      do {
        do {
          s2 ^= 150ULL;
        } while (0);
        do {
          uint64_t q0;
          uint64_t q1;
          s0 ^= s4;
          s4 ^= s3;
          s2 ^= s1;
          q0 = s0 & (~s4);
          q1 = s2 & (~s1);
          s0 ^= q1;
          q1 = s4 & (~s3);
          s2 ^= q1;
          q1 = s1 & (~s0);
          s4 ^= q1;
          q1 = s3 & (~s2);
          s1 ^= q1;
          s3 ^= q0;
          s1 ^= s0;
          s3 ^= s2;
          s0 ^= s4;
          s2 = ~s2;
        } while (0);
        do {
          s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
          s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
          s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
          s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
          s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
        } while (0);
      } while (0);
      do {
        do {
          s2 ^= 135ULL;
        } while (0);
        do {
          uint64_t q0;
          uint64_t q1;
          s0 ^= s4;
          s4 ^= s3;
          s2 ^= s1;
          q0 = s0 & (~s4);
          q1 = s2 & (~s1);
          s0 ^= q1;
          q1 = s4 & (~s3);
          s2 ^= q1;
          q1 = s1 & (~s0);
          s4 ^= q1;
          q1 = s3 & (~s2);
          s1 ^= q1;
          s3 ^= q0;
          s1 ^= s0;
          s3 ^= s2;
          s0 ^= s4;
          s2 = ~s2;
        } while (0);
        do {
          s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
          s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
          s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
          s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
          s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
        } while (0);
      } while (0);
      do {
        do {
          s2 ^= 120ULL;
        } while (0);
        do {
          uint64_t q0;
          uint64_t q1;
          s0 ^= s4;
          s4 ^= s3;
          s2 ^= s1;
          q0 = s0 & (~s4);
          q1 = s2 & (~s1);
          s0 ^= q1;
          q1 = s4 & (~s3);
          s2 ^= q1;
          q1 = s1 & (~s0);
          s4 ^= q1;
          q1 = s3 & (~s2);
          s1 ^= q1;
          s3 ^= q0;
          s1 ^= s0;
          s3 ^= s2;
          s0 ^= s4;
          s2 = ~s2;
        } while (0);
        do {
          s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
          s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
          s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
          s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
          s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
        } while (0);
      } while (0);
      do {
        do {
          s2 ^= 105ULL;
        } while (0);
        do {
          uint64_t q0;
          uint64_t q1;
          s0 ^= s4;
          s4 ^= s3;
          s2 ^= s1;
          q0 = s0 & (~s4);
          q1 = s2 & (~s1);
          s0 ^= q1;
          q1 = s4 & (~s3);
          s2 ^= q1;
          q1 = s1 & (~s0);
          s4 ^= q1;
          q1 = s3 & (~s2);
          s1 ^= q1;
          s3 ^= q0;
          s1 ^= s0;
          s3 ^= s2;
          s0 ^= s4;
          s2 = ~s2;
        } while (0);
        do {
          s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
          s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
          s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
          s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
          s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
        } while (0);
      } while (0);
      do {
        do {
          s2 ^= 90ULL;
        } while (0);
        do {
          uint64_t q0;
          uint64_t q1;
          s0 ^= s4;
          s4 ^= s3;
          s2 ^= s1;
          q0 = s0 & (~s4);
          q1 = s2 & (~s1);
          s0 ^= q1;
          q1 = s4 & (~s3);
          s2 ^= q1;
          q1 = s1 & (~s0);
          s4 ^= q1;
          q1 = s3 & (~s2);
          s1 ^= q1;
          s3 ^= q0;
          s1 ^= s0;
          s3 ^= s2;
          s0 ^= s4;
          s2 = ~s2;
        } while (0);
        do {
          s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
          s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
          s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
          s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
          s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
        } while (0);
      } while (0);
      do {
        do {
          s2 ^= 75ULL;
        } while (0);
        do {
          uint64_t q0;
          uint64_t q1;
          s0 ^= s4;
          s4 ^= s3;
          s2 ^= s1;
          q0 = s0 & (~s4);
          q1 = s2 & (~s1);
          s0 ^= q1;
          q1 = s4 & (~s3);
          s2 ^= q1;
          q1 = s1 & (~s0);
          s4 ^= q1;
          q1 = s3 & (~s2);
          s1 ^= q1;
          s3 ^= q0;
          s1 ^= s0;
          s3 ^= s2;
          s0 ^= s4;
          s2 = ~s2;
        } while (0);
        do {
          s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
          s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
          s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
          s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
          s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
        } while (0);
      } while (0);
    } while (0);
  } while (0);
  s3 ^= k0;
  s4 ^= k1;
  ctx->state[0] = s0;
  ctx->state[1] = s1;
  ctx->state[2] = s2;
  ctx->state[3] = s3;
  ctx->state[4] = s4;
  ctx->offset = 0;
  ctx->flags = 9223372036854775808ULL;
}

c_fn static void ascon_aead128_aad_update(ascon_aead128_ctx * ctx, const unsigned char * in, size_t len) {
  uint64_t flags;
  flags = ctx->flags;
  ctx->flags = 0;
  ascon_aead128_update(ctx, ((void *)0), in, len);
  ctx->flags = (len > 0) ? flags |= 1ULL : flags;
}

c_fn static void ascon_aead128_final(ascon_aead128_ctx * ctx, unsigned char * tag) {
  uint64_t s0;
  uint64_t s1;
  uint64_t s2;
  uint64_t s3;
  uint64_t s4;
  uint64_t k0;
  uint64_t k1;
  unsigned char pad = 1;
  ascon_aead128_update(ctx, ((void *)0), ((void *)0), 0);
  ctx->flags = 0;
  ascon_aead128_update(ctx, ((void *)0), &pad, 1);
  k0 = ctx->key[0];
  k1 = ctx->key[1];
  s0 = ctx->state[0];
  s1 = ctx->state[1];
  s2 = ctx->state[2] ^ k0;
  s3 = ctx->state[3] ^ k1;
  s4 = ctx->state[4];
  do {
    do {
      do {
        s2 ^= 240ULL;
      } while (0);
      do {
        uint64_t q0;
        uint64_t q1;
        s0 ^= s4;
        s4 ^= s3;
        s2 ^= s1;
        q0 = s0 & (~s4);
        q1 = s2 & (~s1);
        s0 ^= q1;
        q1 = s4 & (~s3);
        s2 ^= q1;
        q1 = s1 & (~s0);
        s4 ^= q1;
        q1 = s3 & (~s2);
        s1 ^= q1;
        s3 ^= q0;
        s1 ^= s0;
        s3 ^= s2;
        s0 ^= s4;
        s2 = ~s2;
      } while (0);
      do {
        s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
        s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
        s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
        s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
        s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
      } while (0);
    } while (0);
    do {
      do {
        s2 ^= 225ULL;
      } while (0);
      do {
        uint64_t q0;
        uint64_t q1;
        s0 ^= s4;
        s4 ^= s3;
        s2 ^= s1;
        q0 = s0 & (~s4);
        q1 = s2 & (~s1);
        s0 ^= q1;
        q1 = s4 & (~s3);
        s2 ^= q1;
        q1 = s1 & (~s0);
        s4 ^= q1;
        q1 = s3 & (~s2);
        s1 ^= q1;
        s3 ^= q0;
        s1 ^= s0;
        s3 ^= s2;
        s0 ^= s4;
        s2 = ~s2;
      } while (0);
      do {
        s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
        s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
        s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
        s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
        s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
      } while (0);
    } while (0);
    do {
      do {
        s2 ^= 210ULL;
      } while (0);
      do {
        uint64_t q0;
        uint64_t q1;
        s0 ^= s4;
        s4 ^= s3;
        s2 ^= s1;
        q0 = s0 & (~s4);
        q1 = s2 & (~s1);
        s0 ^= q1;
        q1 = s4 & (~s3);
        s2 ^= q1;
        q1 = s1 & (~s0);
        s4 ^= q1;
        q1 = s3 & (~s2);
        s1 ^= q1;
        s3 ^= q0;
        s1 ^= s0;
        s3 ^= s2;
        s0 ^= s4;
        s2 = ~s2;
      } while (0);
      do {
        s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
        s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
        s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
        s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
        s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
      } while (0);
    } while (0);
    do {
      do {
        s2 ^= 195ULL;
      } while (0);
      do {
        uint64_t q0;
        uint64_t q1;
        s0 ^= s4;
        s4 ^= s3;
        s2 ^= s1;
        q0 = s0 & (~s4);
        q1 = s2 & (~s1);
        s0 ^= q1;
        q1 = s4 & (~s3);
        s2 ^= q1;
        q1 = s1 & (~s0);
        s4 ^= q1;
        q1 = s3 & (~s2);
        s1 ^= q1;
        s3 ^= q0;
        s1 ^= s0;
        s3 ^= s2;
        s0 ^= s4;
        s2 = ~s2;
      } while (0);
      do {
        s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
        s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
        s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
        s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
        s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
      } while (0);
    } while (0);
    do {
      do {
        do {
          s2 ^= 180ULL;
        } while (0);
        do {
          uint64_t q0;
          uint64_t q1;
          s0 ^= s4;
          s4 ^= s3;
          s2 ^= s1;
          q0 = s0 & (~s4);
          q1 = s2 & (~s1);
          s0 ^= q1;
          q1 = s4 & (~s3);
          s2 ^= q1;
          q1 = s1 & (~s0);
          s4 ^= q1;
          q1 = s3 & (~s2);
          s1 ^= q1;
          s3 ^= q0;
          s1 ^= s0;
          s3 ^= s2;
          s0 ^= s4;
          s2 = ~s2;
        } while (0);
        do {
          s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
          s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
          s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
          s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
          s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
        } while (0);
      } while (0);
      do {
        do {
          s2 ^= 165ULL;
        } while (0);
        do {
          uint64_t q0;
          uint64_t q1;
          s0 ^= s4;
          s4 ^= s3;
          s2 ^= s1;
          q0 = s0 & (~s4);
          q1 = s2 & (~s1);
          s0 ^= q1;
          q1 = s4 & (~s3);
          s2 ^= q1;
          q1 = s1 & (~s0);
          s4 ^= q1;
          q1 = s3 & (~s2);
          s1 ^= q1;
          s3 ^= q0;
          s1 ^= s0;
          s3 ^= s2;
          s0 ^= s4;
          s2 = ~s2;
        } while (0);
        do {
          s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
          s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
          s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
          s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
          s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
        } while (0);
      } while (0);
      do {
        do {
          s2 ^= 150ULL;
        } while (0);
        do {
          uint64_t q0;
          uint64_t q1;
          s0 ^= s4;
          s4 ^= s3;
          s2 ^= s1;
          q0 = s0 & (~s4);
          q1 = s2 & (~s1);
          s0 ^= q1;
          q1 = s4 & (~s3);
          s2 ^= q1;
          q1 = s1 & (~s0);
          s4 ^= q1;
          q1 = s3 & (~s2);
          s1 ^= q1;
          s3 ^= q0;
          s1 ^= s0;
          s3 ^= s2;
          s0 ^= s4;
          s2 = ~s2;
        } while (0);
        do {
          s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
          s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
          s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
          s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
          s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
        } while (0);
      } while (0);
      do {
        do {
          s2 ^= 135ULL;
        } while (0);
        do {
          uint64_t q0;
          uint64_t q1;
          s0 ^= s4;
          s4 ^= s3;
          s2 ^= s1;
          q0 = s0 & (~s4);
          q1 = s2 & (~s1);
          s0 ^= q1;
          q1 = s4 & (~s3);
          s2 ^= q1;
          q1 = s1 & (~s0);
          s4 ^= q1;
          q1 = s3 & (~s2);
          s1 ^= q1;
          s3 ^= q0;
          s1 ^= s0;
          s3 ^= s2;
          s0 ^= s4;
          s2 = ~s2;
        } while (0);
        do {
          s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
          s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
          s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
          s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
          s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
        } while (0);
      } while (0);
      do {
        do {
          s2 ^= 120ULL;
        } while (0);
        do {
          uint64_t q0;
          uint64_t q1;
          s0 ^= s4;
          s4 ^= s3;
          s2 ^= s1;
          q0 = s0 & (~s4);
          q1 = s2 & (~s1);
          s0 ^= q1;
          q1 = s4 & (~s3);
          s2 ^= q1;
          q1 = s1 & (~s0);
          s4 ^= q1;
          q1 = s3 & (~s2);
          s1 ^= q1;
          s3 ^= q0;
          s1 ^= s0;
          s3 ^= s2;
          s0 ^= s4;
          s2 = ~s2;
        } while (0);
        do {
          s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
          s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
          s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
          s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
          s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
        } while (0);
      } while (0);
      do {
        do {
          s2 ^= 105ULL;
        } while (0);
        do {
          uint64_t q0;
          uint64_t q1;
          s0 ^= s4;
          s4 ^= s3;
          s2 ^= s1;
          q0 = s0 & (~s4);
          q1 = s2 & (~s1);
          s0 ^= q1;
          q1 = s4 & (~s3);
          s2 ^= q1;
          q1 = s1 & (~s0);
          s4 ^= q1;
          q1 = s3 & (~s2);
          s1 ^= q1;
          s3 ^= q0;
          s1 ^= s0;
          s3 ^= s2;
          s0 ^= s4;
          s2 = ~s2;
        } while (0);
        do {
          s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
          s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
          s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
          s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
          s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
        } while (0);
      } while (0);
      do {
        do {
          s2 ^= 90ULL;
        } while (0);
        do {
          uint64_t q0;
          uint64_t q1;
          s0 ^= s4;
          s4 ^= s3;
          s2 ^= s1;
          q0 = s0 & (~s4);
          q1 = s2 & (~s1);
          s0 ^= q1;
          q1 = s4 & (~s3);
          s2 ^= q1;
          q1 = s1 & (~s0);
          s4 ^= q1;
          q1 = s3 & (~s2);
          s1 ^= q1;
          s3 ^= q0;
          s1 ^= s0;
          s3 ^= s2;
          s0 ^= s4;
          s2 = ~s2;
        } while (0);
        do {
          s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
          s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
          s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
          s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
          s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
        } while (0);
      } while (0);
      do {
        do {
          s2 ^= 75ULL;
        } while (0);
        do {
          uint64_t q0;
          uint64_t q1;
          s0 ^= s4;
          s4 ^= s3;
          s2 ^= s1;
          q0 = s0 & (~s4);
          q1 = s2 & (~s1);
          s0 ^= q1;
          q1 = s4 & (~s3);
          s2 ^= q1;
          q1 = s1 & (~s0);
          s4 ^= q1;
          q1 = s3 & (~s2);
          s1 ^= q1;
          s3 ^= q0;
          s1 ^= s0;
          s3 ^= s2;
          s0 ^= s4;
          s2 = ~s2;
        } while (0);
        do {
          s0 ^= ((s0 << (64 - 19)) | (s0 >> 19)) ^ ((s0 << (64 - 28)) | (s0 >> 28));
          s1 ^= ((s1 << (64 - 61)) | (s1 >> 61)) ^ ((s1 << (64 - 39)) | (s1 >> 39));
          s2 ^= ((s2 << (64 - 1)) | (s2 >> 1)) ^ ((s2 << (64 - 6)) | (s2 >> 6));
          s3 ^= ((s3 << (64 - 10)) | (s3 >> 10)) ^ ((s3 << (64 - 17)) | (s3 >> 17));
          s4 ^= ((s4 << (64 - 7)) | (s4 >> 7)) ^ ((s4 << (64 - 41)) | (s4 >> 41));
        } while (0);
      } while (0);
    } while (0);
  } while (0);
  s3 ^= k0;
  s4 ^= k1;
  OPENSSL_store_u64_le(tag, s3);
  OPENSSL_store_u64_le(tag + 8, s4);
}

c_fn void ossl_ascon_aead128_init(ASCON_AEAD_CTX * ctx, const unsigned char * k, const unsigned char * n) {
  ascon_aead128_init(ctx, k, n);
}

c_fn void ossl_ascon_aead128_assoc_data_update(ASCON_AEAD_CTX * ctx, const unsigned char * in, size_t inl) {
  ascon_aead128_aad_update(ctx, in, inl);
}

c_fn size_t ossl_ascon_aead128_encrypt_update(ASCON_AEAD_CTX * ctx, unsigned char * out, const unsigned char * in, size_t inl) {
  ascon_aead128_encrypt_update(ctx, out, in, inl);
  return inl;
}

c_fn size_t ossl_ascon_aead128_decrypt_update(ASCON_AEAD_CTX * ctx, unsigned char * out, const unsigned char * in, size_t inl) {
  ascon_aead128_decrypt_update(ctx, out, in, inl);
  return inl;
}

c_fn size_t ossl_ascon_aead128_encrypt_final(ASCON_AEAD_CTX * ctx, unsigned char * out, unsigned char * tag, size_t tag_len) {
  unsigned char computed_tag[16];
  ascon_aead128_final(ctx, computed_tag);
  if (tag != ((void *)0) && tag_len >= 16)
    memcpy(tag, computed_tag, 16);
  if (out != ((void *)0)) {
  }
  return 0;
}

c_fn size_t ossl_ascon_aead128_decrypt_final(ASCON_AEAD_CTX * ctx, unsigned char * out, int * is_tag_valid, const unsigned char * tag, size_t tag_len) {
  unsigned char computed_tag[16];
  ascon_aead128_final(ctx, computed_tag);
  if (is_tag_valid != ((void *)0) && tag != ((void *)0) && tag_len >= 16) {
    *is_tag_valid = (CRYPTO_memcmp(computed_tag, tag, 16) == 0);
  } else
    if (is_tag_valid != ((void *)0)) {
      *is_tag_valid = 0;
    }
  return 0;
}

c_fn void ossl_ascon_aead_cleanup(ASCON_AEAD_CTX * ctx) {
  if (ctx != ((void *)0))
    OPENSSL_cleanse(ctx, (sizeof(ASCON_AEAD_CTX)));
}

c_tu_end sourceTU

end OpenSSL.CryptoAscon.AsconAead128
