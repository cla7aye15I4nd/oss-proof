import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEcCurve448.Scalar

open C99

c_tu_begin sourceTU "crypto/ec/curve448/scalar.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_typedef __int128 int128_t;

c_typedef unsigned __int128 uint128_t;

c_typedef uint64_t c448_word_t;

c_typedef uint64_t c448_bool_t;

c_typedef uint128_t c448_dword_t;

c_typedef int128_t c448_dsword_t;

c_typedef enum { C448_SUCCESS = -1, C448_FAILURE = 0 } c448_error_t;

c_fn static inline c448_error_t c448_succeed_if(c448_bool_t x) {
  return (c448_error_t)x;
}

c_proto static inline uint64_t constant_time_msb_64(uint64_t a);

c_fn static inline uint64_t constant_time_msb_64(uint64_t a) {
  return 0 - (a >> 63);
}

c_fn static inline uint64_t constant_time_is_zero_64(uint64_t a) {
  return constant_time_msb_64(~a & (a - 1));
}

c_fn static inline uint64_t value_barrier_64(uint64_t a) {
  uint64_t r;
  __asm__("" : "=r"(r) : "0"(a));
  return r;
}

c_typedef uint64_t word_t;

c_struct gf_s {
  word_t limb[8];
} c_aligned(16);

c_pp "static inline void gf_weak_reduce(struct gf_s *) __attribute__((always_inline));"
c_proto static inline void gf_weak_reduce(struct gf_s * inout);

c_pp "static inline void gf_add_RAW(struct gf_s *, const struct gf_s *, const struct gf_s *) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void gf_add_RAW(struct gf_s * out, const struct gf_s * a, const struct gf_s * b) {
  unsigned int i;
  for (i = 0; i < (64 / (sizeof(word_t))); i++)
    out->limb[i] = a->limb[i] + b->limb[i];
  gf_weak_reduce(out);
}

c_pp "static inline void gf_sub_RAW(struct gf_s *, const struct gf_s *, const struct gf_s *) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void gf_sub_RAW(struct gf_s * out, const struct gf_s * a, const struct gf_s * b) {
  uint64_t co1 = ((1ULL << 56) - 1) * 2;
  uint64_t co2 = co1 - 2;
  unsigned int i;
  for (i = 0; i < (64 / (sizeof(word_t))); i++)
    out->limb[i] = a->limb[i] - b->limb[i] + ((i == (64 / (sizeof(word_t))) / 2) ? co2 : co1);
  gf_weak_reduce(out);
}

c_pp "static inline void gf_bias(struct gf_s *, int) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void gf_bias(struct gf_s * a, int amt) {
}

c_pp "__attribute__((unused))"
c_fn static inline void gf_weak_reduce(struct gf_s * a) {
  uint64_t mask = (1ULL << 56) - 1;
  uint64_t tmp = a->limb[(64 / (sizeof(word_t))) - 1] >> 56;
  unsigned int i;
  a->limb[(64 / (sizeof(word_t))) / 2] += tmp;
  for (i = (64 / (sizeof(word_t))) - 1; i > 0; i.-)
    a->limb[i] = (a->limb[i] & mask) + (a->limb[i - 1] >> 56);
  a->limb[0] = (a->limb[0] & mask) + tmp;
}

c_struct curve448_scalar_s {
  c448_word_t limb[7];
};

c_typedef struct curve448_scalar_s curve448_scalar_t[1];

c_global extern const curve448_scalar_t ossl_curve448_scalar_one;

c_global extern const curve448_scalar_t ossl_curve448_scalar_zero;

c_proto c448_error_t ossl_curve448_scalar_decode(struct curve448_scalar_s * out, const unsigned char * ser);

c_proto void ossl_curve448_scalar_add(struct curve448_scalar_s * out, const struct curve448_scalar_s * a, const struct curve448_scalar_s * b);

c_proto void ossl_curve448_scalar_mul(struct curve448_scalar_s * out, const struct curve448_scalar_s * a, const struct curve448_scalar_s * b);

c_fn static inline void curve448_scalar_copy(struct curve448_scalar_s * out, const struct curve448_scalar_s * a) {
  *out = *a;
}

c_proto void ossl_curve448_scalar_destroy(struct curve448_scalar_s * scalar);

c_global static const c448_word_t MONTGOMERY_FACTOR = (c448_word_t)269446386856070085ULL;

c_global static const curve448_scalar_t sc_p = { { { (2556006723728458995ULL), (2408513697996967765ULL), (14145484589129676432ULL), (18446744071508206569ULL), (18446744073709551615ULL), (18446744073709551615ULL), (4611686018427387903ULL) } } };

c_global static const curve448_scalar_t sc_r2 = { { { (16380597172113742688ULL), (8859473595851707865ULL), (965703414319814745ULL), (12544723377189083192ULL), (1917620071967259716ULL), (2329131455307870383ULL), (3747743906366994217ULL) } } };

c_global const curve448_scalar_t ossl_curve448_scalar_one = { { { 1 } } };

c_global const curve448_scalar_t ossl_curve448_scalar_zero = { { { 0 } } };

c_fn static void sc_subx(struct curve448_scalar_s * out, const c448_word_t * accum, const struct curve448_scalar_s * sub, const struct curve448_scalar_s * p, c448_word_t extra) {
  c448_dsword_t chain = 0;
  unsigned int i;
  c448_word_t borrow;
  for (i = 0; i < ((446 - 1) / 64 + 1); i++) {
    chain = (chain + accum[i]) - sub->limb[i];
    out->limb[i] = (c448_word_t)chain;
    chain >>= 64;
  }
  borrow = (c448_word_t)chain + extra;
  chain = 0;
  for (i = 0; i < ((446 - 1) / 64 + 1); i++) {
    chain = (chain + out->limb[i]) + (p->limb[i] & borrow);
    out->limb[i] = (c448_word_t)chain;
    chain >>= 64;
  }
}

c_fn static void sc_montmul(struct curve448_scalar_s * out, const struct curve448_scalar_s * a, const struct curve448_scalar_s * b) {
  unsigned int i;
  unsigned int j;
  c448_word_t accum[8] = { 0 };
  c448_word_t hi_carry = 0;
  for (i = 0; i < ((446 - 1) / 64 + 1); i++) {
    c448_word_t mand = a->limb[i];
    const c448_word_t * mier = b->limb;
    c448_dword_t chain = 0;
    for (j = 0; j < ((446 - 1) / 64 + 1); j++) {
      chain += ((c448_dword_t)mand) * mier[j] + accum[j];
      accum[j] = (c448_word_t)chain;
      chain >>= 64;
    }
    accum[j] = (c448_word_t)chain;
    mand = accum[0] * MONTGOMERY_FACTOR;
    chain = 0;
    mier = sc_p->limb;
    for (j = 0; j < ((446 - 1) / 64 + 1); j++) {
      chain += (c448_dword_t)mand * mier[j] + accum[j];
      if (j)
        accum[j - 1] = (c448_word_t)chain;
      chain >>= 64;
    }
    chain += accum[j];
    chain += hi_carry;
    accum[j - 1] = (c448_word_t)chain;
    hi_carry = chain >> 64;
  }
  sc_subx(out, accum, sc_p, sc_p, hi_carry);
}

c_fn void ossl_curve448_scalar_mul(struct curve448_scalar_s * out, const struct curve448_scalar_s * a, const struct curve448_scalar_s * b) {
  sc_montmul(out, a, b);
  sc_montmul(out, out, sc_r2);
}

c_fn void ossl_curve448_scalar_sub(struct curve448_scalar_s * out, const struct curve448_scalar_s * a, const struct curve448_scalar_s * b) {
  sc_subx(out, a->limb, b, sc_p, 0);
}

c_fn void ossl_curve448_scalar_add(struct curve448_scalar_s * out, const struct curve448_scalar_s * a, const struct curve448_scalar_s * b) {
  c448_dword_t chain = 0;
  unsigned int i;
  for (i = 0; i < ((446 - 1) / 64 + 1); i++) {
    chain = (chain + a->limb[i]) + b->limb[i];
    out->limb[i] = (c448_word_t)chain;
    chain >>= 64;
  }
  sc_subx(out, out->limb, sc_p, sc_p, (c448_word_t)chain);
}

c_fn static inline void scalar_decode_short(struct curve448_scalar_s * s, const unsigned char * ser, size_t nbytes) {
  size_t i;
  size_t j;
  size_t k = 0;
  for (i = 0; i < ((446 - 1) / 64 + 1); i++) {
    c448_word_t out = 0;
    for (j = 0; j < (sizeof(c448_word_t)) && k < nbytes; j++, k++)
      out |= ((c448_word_t)ser[k]) << (8 * j);
    s->limb[i] = out;
  }
}

c_fn c448_error_t ossl_curve448_scalar_decode(struct curve448_scalar_s * s, const unsigned char * ser) {
  unsigned int i;
  c448_dsword_t accum = 0;
  scalar_decode_short(s, ser, 56);
  for (i = 0; i < ((446 - 1) / 64 + 1); i++)
    accum = (accum + s->limb[i] - sc_p->limb[i]) >> 64;
  ossl_curve448_scalar_mul(s, s, ossl_curve448_scalar_one);
  return c448_succeed_if(~constant_time_is_zero_64((uint32_t)accum));
}

c_fn void ossl_curve448_scalar_destroy(struct curve448_scalar_s * scalar) {
  OPENSSL_cleanse(scalar, (sizeof(curve448_scalar_t)));
}

c_fn void ossl_curve448_scalar_decode_long(struct curve448_scalar_s * s, const unsigned char * ser, size_t ser_len) {
  size_t i;
  curve448_scalar_t t1;
  curve448_scalar_t t2;
  if (ser_len == 0) {
    curve448_scalar_copy(s, ossl_curve448_scalar_zero);
    return;
  }
  i = ser_len - (ser_len % 56);
  if (i == ser_len)
    i -= 56;
  scalar_decode_short(t1, &ser[i], ser_len - i);
  if (ser_len == (sizeof(curve448_scalar_t))) {
    ((void)(0));
    ossl_curve448_scalar_mul(s, t1, ossl_curve448_scalar_one);
    ossl_curve448_scalar_destroy(t1);
    return;
  }
  while (i) {
    i -= 56;
    sc_montmul(t1, t1, sc_r2);
    (void)ossl_curve448_scalar_decode(t2, ser + i);
    ossl_curve448_scalar_add(t1, t1, t2);
  }
  curve448_scalar_copy(s, t1);
  ossl_curve448_scalar_destroy(t1);
  ossl_curve448_scalar_destroy(t2);
}

c_fn void ossl_curve448_scalar_encode(unsigned char * ser, const struct curve448_scalar_s * s) {
  unsigned int i;
  unsigned int j;
  unsigned int k = 0;
  for (i = 0; i < ((446 - 1) / 64 + 1); i++) {
    for (j = 0; j < (sizeof(c448_word_t)); j++, k++)
      ser[k] = s->limb[i] >> (8 * j);
  }
}

c_fn void ossl_curve448_scalar_halve(struct curve448_scalar_s * out, const struct curve448_scalar_s * a) {
  c448_word_t mask = 0 - (a->limb[0] & 1);
  c448_dword_t chain = 0;
  unsigned int i;
  mask = value_barrier_64(mask);
  for (i = 0; i < ((446 - 1) / 64 + 1); i++) {
    chain = (chain + a->limb[i]) + (sc_p->limb[i] & mask);
    out->limb[i] = (c448_word_t)chain;
    chain >>= 64;
  }
  for (i = 0; i < ((446 - 1) / 64 + 1) - 1; i++)
    out->limb[i] = out->limb[i] >> 1 | out->limb[i + 1] << (64 - 1);
  out->limb[i] = out->limb[i] >> 1 | (c448_word_t)(chain << (64 - 1));
}

c_tu_end sourceTU

end OpenSSL.CryptoEcCurve448.Scalar
