import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEcCurve448.FGeneric

open C99

c_tu_begin sourceTU "crypto/ec/curve448/f_generic.c"

c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_proto static inline uint64_t constant_time_msb_64(uint64_t a);

c_fn static inline uint64_t constant_time_msb_64(uint64_t a) {
  return 0 - (a >> 63);
}

c_fn static inline uint64_t constant_time_is_zero_64(uint64_t a) {
  return constant_time_msb_64(~a & (a - 1));
}

c_typedef __int128 int128_t;

c_typedef unsigned __int128 uint128_t;

c_typedef uint64_t word_t;

c_typedef uint64_t mask_t;

c_typedef uint128_t dword_t;

c_typedef int128_t dsword_t;

c_struct gf_s {
  word_t limb[8];
} c_aligned(16);

c_typedef struct gf_s gf_s;

c_typedef struct gf_s gf[1];

c_pp "static inline void gf_copy(struct gf_s *, const struct gf_s *) __attribute__((always_inline));"
c_pp "__attribute__((unused))"
c_fn static inline void gf_copy(struct gf_s * out, const struct gf_s * a) {
  *out = *a;
}

c_pp "static inline void gf_add_RAW(struct gf_s *, const struct gf_s *, const struct gf_s *) __attribute__((always_inline));"
c_proto static inline void gf_add_RAW(struct gf_s * out, const struct gf_s * a, const struct gf_s * b);

c_pp "static inline void gf_sub_RAW(struct gf_s *, const struct gf_s *, const struct gf_s *) __attribute__((always_inline));"
c_proto static inline void gf_sub_RAW(struct gf_s * out, const struct gf_s * a, const struct gf_s * b);

c_pp "static inline void gf_bias(struct gf_s *, int) __attribute__((always_inline));"
c_proto static inline void gf_bias(struct gf_s * inout, int amount);

c_pp "static inline void gf_weak_reduce(struct gf_s *) __attribute__((always_inline));"
c_proto static inline void gf_weak_reduce(struct gf_s * inout);

c_proto void gf_strong_reduce(struct gf_s * inout);

c_proto void gf_add(struct gf_s * out, const struct gf_s * a, const struct gf_s * b);

c_proto void gf_sub(struct gf_s * out, const struct gf_s * a, const struct gf_s * b);

c_proto void ossl_gf_mul(gf_s * out, const struct gf_s * a, const struct gf_s * b);

c_proto void ossl_gf_sqr(gf_s * out, const struct gf_s * a);

c_proto mask_t gf_eq(const struct gf_s * x, const struct gf_s * y);

c_proto mask_t gf_hibit(const struct gf_s * x);

c_pp "__attribute__((unused))"
c_fn static inline void gf_add_RAW(struct gf_s * out, const struct gf_s * a, const struct gf_s * b) {
  unsigned int i;
  for (i = 0; i < (64 / (sizeof(word_t))); i++)
    out->limb[i] = a->limb[i] + b->limb[i];
  gf_weak_reduce(out);
}

c_pp "__attribute__((unused))"
c_fn static inline void gf_sub_RAW(struct gf_s * out, const struct gf_s * a, const struct gf_s * b) {
  uint64_t co1 = ((1ULL << 56) - 1) * 2;
  uint64_t co2 = co1 - 2;
  unsigned int i;
  for (i = 0; i < (64 / (sizeof(word_t))); i++)
    out->limb[i] = a->limb[i] - b->limb[i] + ((i == (64 / (sizeof(word_t))) / 2) ? co2 : co1);
  gf_weak_reduce(out);
}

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

c_global static const gf ONE = { { { 1 } } };

c_fn static inline void gf_sqrn(gf_s * restrict y, const struct gf_s * x, int n) {
  gf tmp;
  ((void)(0));
  if (n & 1) {
    ossl_gf_sqr(y, x);
    n.-;
  } else {
    ossl_gf_sqr(tmp, x);
    ossl_gf_sqr(y, tmp);
    n -= 2;
  }
  for (; n; n -= 2) {
    ossl_gf_sqr(tmp, y);
    ossl_gf_sqr(y, tmp);
  }
}

c_global static const gf MODULUS = { { { 72057594037927935ULL, 72057594037927935ULL, 72057594037927935ULL, 72057594037927935ULL, 72057594037927934ULL, 72057594037927935ULL, 72057594037927935ULL, 72057594037927935ULL } } };

c_fn void gf_serialize(uint8_t * serial, const struct gf_s * x, int with_hibit) {
  unsigned int j = 0;
  unsigned int fill = 0;
  dword_t buffer = 0;
  int i;
  gf red;
  gf_copy(red, x);
  gf_strong_reduce(red);
  if (!with_hibit)
    ((void)(0));
  for (i = 0; i < (with_hibit ? 56 : 56); i++) {
    if (fill < 8 && j < (64 / (sizeof(word_t)))) {
      buffer |= ((dword_t)red->limb[(j)]) << fill;
      fill += 56;
      j++;
    }
    serial[i] = (uint8_t)buffer;
    fill -= 8;
    buffer >>= 8;
  }
}

c_fn mask_t gf_hibit(const struct gf_s * x) {
  gf y;
  gf_add(y, x, x);
  gf_strong_reduce(y);
  return 0 - (y->limb[0] & 1);
}

c_fn mask_t gf_lobit(const struct gf_s * x) {
  gf y;
  gf_copy(y, x);
  gf_strong_reduce(y);
  return 0 - (y->limb[0] & 1);
}

c_fn mask_t gf_deserialize(struct gf_s * x, const uint8_t * serial, int with_hibit, uint8_t hi_nmask) {
  unsigned int j = 0;
  unsigned int fill = 0;
  dword_t buffer = 0;
  dsword_t scarry = 0;
  const unsigned int nbytes = with_hibit ? 56 : 56;
  unsigned int i;
  mask_t succ;
  for (i = 0; i < (64 / (sizeof(word_t))); i++) {
    while (fill < 56 && j < nbytes) {
      uint8_t sj;
      sj = serial[j];
      if (j == nbytes - 1)
        sj &= ~hi_nmask;
      buffer |= ((dword_t)sj) << fill;
      fill += 8;
      j++;
    }
    x->limb[(i)] = (word_t)((i < (64 / (sizeof(word_t))) - 1) ? buffer & (((1ULL) << 56) - 1) : buffer);
    fill -= 56;
    buffer >>= 56;
    scarry = (scarry + x->limb[(i)] - MODULUS->limb[(i)]) >> (8 * (sizeof(word_t)));
  }
  succ = with_hibit ? 0 - (mask_t)1 : ~gf_hibit(x);
  return succ & constant_time_is_zero_64((word_t)buffer) & ~constant_time_is_zero_64((word_t)scarry);
}

c_fn void gf_strong_reduce(struct gf_s * a) {
  dsword_t scarry;
  word_t scarry_0;
  dword_t carry = 0;
  unsigned int i;
  gf_weak_reduce(a);
  scarry = 0;
  for (i = 0; i < (64 / (sizeof(word_t))); i++) {
    scarry = scarry + a->limb[(i)] - MODULUS->limb[(i)];
    a->limb[(i)] = scarry & (((1ULL) << 56) - 1);
    scarry >>= 56;
  }
  ((void)(0));
  scarry_0 = (word_t)scarry;
  for (i = 0; i < (64 / (sizeof(word_t))); i++) {
    carry = carry + a->limb[(i)] + (scarry_0 & MODULUS->limb[(i)]);
    a->limb[(i)] = carry & (((1ULL) << 56) - 1);
    carry >>= 56;
  }
  ((void)(0));
}

c_fn void gf_sub(struct gf_s * d, const struct gf_s * a, const struct gf_s * b) {
  gf_sub_RAW(d, a, b);
  gf_bias(d, 2);
  gf_weak_reduce(d);
}

c_fn void gf_add(struct gf_s * d, const struct gf_s * a, const struct gf_s * b) {
  gf_add_RAW(d, a, b);
  gf_weak_reduce(d);
}

c_fn mask_t gf_eq(const struct gf_s * a, const struct gf_s * b) {
  gf c;
  mask_t ret = 0;
  unsigned int i;
  gf_sub(c, a, b);
  gf_strong_reduce(c);
  for (i = 0; i < (64 / (sizeof(word_t))); i++)
    ret |= c->limb[(i)];
  return constant_time_is_zero_64(ret);
}

c_fn mask_t gf_isr(struct gf_s * a, const struct gf_s * x) {
  gf L0;
  gf L1;
  gf L2;
  ossl_gf_sqr(L1, x);
  ossl_gf_mul(L2, x, L1);
  ossl_gf_sqr(L1, L2);
  ossl_gf_mul(L2, x, L1);
  gf_sqrn(L1, L2, 3);
  ossl_gf_mul(L0, L2, L1);
  gf_sqrn(L1, L0, 3);
  ossl_gf_mul(L0, L2, L1);
  gf_sqrn(L2, L0, 9);
  ossl_gf_mul(L1, L0, L2);
  ossl_gf_sqr(L0, L1);
  ossl_gf_mul(L2, x, L0);
  gf_sqrn(L0, L2, 18);
  ossl_gf_mul(L2, L1, L0);
  gf_sqrn(L0, L2, 37);
  ossl_gf_mul(L1, L2, L0);
  gf_sqrn(L0, L1, 37);
  ossl_gf_mul(L1, L2, L0);
  gf_sqrn(L0, L1, 111);
  ossl_gf_mul(L2, L1, L0);
  ossl_gf_sqr(L0, L2);
  ossl_gf_mul(L1, x, L0);
  gf_sqrn(L0, L1, 223);
  ossl_gf_mul(L1, L2, L0);
  ossl_gf_sqr(L2, L1);
  ossl_gf_mul(L0, L2, x);
  gf_copy(a, L1);
  return gf_eq(L0, ONE);
}

c_tu_end sourceTU

end OpenSSL.CryptoEcCurve448.FGeneric
