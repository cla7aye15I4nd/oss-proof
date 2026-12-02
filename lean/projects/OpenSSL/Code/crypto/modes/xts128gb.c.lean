import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoModes.Xts128gb

open C99

c_tu_begin sourceTU "crypto/modes/xts128gb.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_fwd struct xts128_context;

c_typedef struct xts128_context XTS128_CONTEXT;

c_struct xts128_context {
  void * key1;
  void * key2;
  block128_f block1;
  block128_f block2;
};

c_typedef __c_aligned(1) uint64_t u64_a1;

c_union c2lean_anon_1 {
  uint64_t u[2];
  uint32_t d[4];
  uint8_t c[16];
};

c_union c2lean_anon_2 {
  uint64_t u[2];
  uint8_t c[16];
};

c_fn int ossl_crypto_xts128gb_encrypt(const XTS128_CONTEXT * ctx, const unsigned char * iv, const unsigned char * inp, unsigned char * out, size_t len, int enc) {
  const int ossl_is_little_endian = 1234 == 1234;
  union c2lean_anon_1 tweak;
  union c2lean_anon_1 scratch;
  unsigned int i;
  if (len < 16)
    return -1;
  memcpy(tweak.c, iv, 16);
  (*ctx->block2)(tweak.c, tweak.c, ctx->key2);
  if (!enc && (len % 16))
    len -= 16;
  while (len >= 16) {
    scratch.u[0] = ((u64_a1 *)inp)[0] ^ tweak.u[0];
    scratch.u[1] = ((u64_a1 *)inp)[1] ^ tweak.u[1];
    (*ctx->block1)(scratch.c, scratch.c, ctx->key1);
    ((u64_a1 *)out)[0] = scratch.u[0] ^= tweak.u[0];
    ((u64_a1 *)out)[1] = scratch.u[1] ^= tweak.u[1];
    inp += 16;
    out += 16;
    len -= 16;
    if (len == 0)
      return 0;
    if ((ossl_is_little_endian)) {
      uint8_t res;
      uint64_t hi;
      uint64_t lo;
      hi = __c_stmt_expr({ uint64_t ret_ = (tweak.u[0]); __asm__("bswapq %0" : "+r"(ret_) : ); ret_; });
      lo = __c_stmt_expr({ uint64_t ret_ = (tweak.u[1]); __asm__("bswapq %0" : "+r"(ret_) : ); ret_; });
      res = (uint8_t)lo & 1;
      tweak.u[0] = (lo >> 1) | (hi << 63);
      tweak.u[1] = hi >> 1;
      if (res)
        tweak.c[15] ^= 225;
      hi = __c_stmt_expr({ uint64_t ret_ = (tweak.u[0]); __asm__("bswapq %0" : "+r"(ret_) : ); ret_; });
      lo = __c_stmt_expr({ uint64_t ret_ = (tweak.u[1]); __asm__("bswapq %0" : "+r"(ret_) : ); ret_; });
      tweak.u[0] = lo;
      tweak.u[1] = hi;
    } else {
      uint8_t carry;
      uint8_t res = 0;
      carry = 0;
      for (i = 0; i < 16; ++i) {
        res = (tweak.c[i] << 7) & 128;
        tweak.c[i] = ((tweak.c[i] >> 1) + carry) & 255;
        carry = res;
      }
      if (res)
        tweak.c[0] ^= 225;
    }
  }
  if (enc) {
    for (i = 0; i < len; ++i) {
      uint8_t c = inp[i];
      out[i] = scratch.c[i];
      scratch.c[i] = c;
    }
    scratch.u[0] ^= tweak.u[0];
    scratch.u[1] ^= tweak.u[1];
    (*ctx->block1)(scratch.c, scratch.c, ctx->key1);
    scratch.u[0] ^= tweak.u[0];
    scratch.u[1] ^= tweak.u[1];
    memcpy(out - 16, scratch.c, 16);
  } else {
    union c2lean_anon_2 tweak1;
    if ((ossl_is_little_endian)) {
      uint8_t res;
      uint64_t hi;
      uint64_t lo;
      hi = __c_stmt_expr({ uint64_t ret_ = (tweak.u[0]); __asm__("bswapq %0" : "+r"(ret_) : ); ret_; });
      lo = __c_stmt_expr({ uint64_t ret_ = (tweak.u[1]); __asm__("bswapq %0" : "+r"(ret_) : ); ret_; });
      res = (uint8_t)lo & 1;
      tweak1.u[0] = (lo >> 1) | (hi << 63);
      tweak1.u[1] = hi >> 1;
      if (res)
        tweak1.c[15] ^= 225;
      hi = __c_stmt_expr({ uint64_t ret_ = (tweak1.u[0]); __asm__("bswapq %0" : "+r"(ret_) : ); ret_; });
      lo = __c_stmt_expr({ uint64_t ret_ = (tweak1.u[1]); __asm__("bswapq %0" : "+r"(ret_) : ); ret_; });
      tweak1.u[0] = lo;
      tweak1.u[1] = hi;
    } else {
      uint8_t carry;
      uint8_t res = 0;
      carry = 0;
      for (i = 0; i < 16; ++i) {
        res = (tweak.c[i] << 7) & 128;
        tweak1.c[i] = ((tweak.c[i] >> 1) + carry) & 255;
        carry = res;
      }
      if (res)
        tweak1.c[0] ^= 225;
    }
    scratch.u[0] = ((u64_a1 *)inp)[0] ^ tweak1.u[0];
    scratch.u[1] = ((u64_a1 *)inp)[1] ^ tweak1.u[1];
    (*ctx->block1)(scratch.c, scratch.c, ctx->key1);
    scratch.u[0] ^= tweak1.u[0];
    scratch.u[1] ^= tweak1.u[1];
    for (i = 0; i < len; ++i) {
      uint8_t c = inp[16 + i];
      out[16 + i] = scratch.c[i];
      scratch.c[i] = c;
    }
    scratch.u[0] ^= tweak.u[0];
    scratch.u[1] ^= tweak.u[1];
    (*ctx->block1)(scratch.c, scratch.c, ctx->key1);
    ((u64_a1 *)out)[0] = scratch.u[0] ^ tweak.u[0];
    ((u64_a1 *)out)[1] = scratch.u[1] ^ tweak.u[1];
  }
  return 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoModes.Xts128gb
