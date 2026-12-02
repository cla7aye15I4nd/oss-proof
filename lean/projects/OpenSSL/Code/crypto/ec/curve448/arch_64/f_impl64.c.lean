import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEcCurve448Arch64.FImpl64

open C99

c_tu_begin sourceTU "crypto/ec/curve448/arch_64/f_impl64.c"

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned __int128 uint128_t;

c_fn static inline uint128_t widemul(uint64_t a, uint64_t b) {
  return ((uint128_t)a) * b;
}

c_typedef uint64_t word_t;

c_struct gf_s {
  word_t limb[8];
} c_aligned(16);

c_typedef struct gf_s gf_s;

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

c_fn void ossl_gf_mul(gf_s * restrict cs, const struct gf_s * as, const struct gf_s * bs) {
  const uint64_t * a = as->limb;
  const uint64_t * b = bs->limb;
  uint64_t * c = cs->limb;
  uint128_t accum0 = 0;
  uint128_t accum1 = 0;
  uint128_t accum2;
  uint64_t mask = (1ULL << 56) - 1;
  uint64_t aa[4];
  uint64_t bb[4];
  uint64_t bbb[4];
  unsigned int i;
  unsigned int j;
  for (i = 0; i < 4; i++) {
    aa[i] = a[i] + a[i + 4];
    bb[i] = b[i] + b[i + 4];
    bbb[i] = bb[i] + b[i + 4];
  }
  for (i = 0; i < 4; i++) {
    accum2 = 0;
    for (j = 0; j <= i; j++) {
      accum2 += widemul(a[j], b[i - j]);
      accum1 += widemul(aa[j], bb[i - j]);
      accum0 += widemul(a[j + 4], b[i - j + 4]);
    }
    for (; j < 4; j++) {
      accum2 += widemul(a[j], b[i + 8 - j]);
      accum1 += widemul(aa[j], bbb[i + 4 - j]);
      accum0 += widemul(a[j + 4], bb[i + 4 - j]);
    }
    accum1 -= accum2;
    accum0 += accum2;
    c[i] = ((uint64_t)(accum0)) & mask;
    c[i + 4] = ((uint64_t)(accum1)) & mask;
    accum0 >>= 56;
    accum1 >>= 56;
  }
  accum0 += accum1;
  accum0 += c[4];
  accum1 += c[0];
  c[4] = ((uint64_t)(accum0)) & mask;
  c[0] = ((uint64_t)(accum1)) & mask;
  accum0 >>= 56;
  accum1 >>= 56;
  c[5] += ((uint64_t)(accum0));
  c[1] += ((uint64_t)(accum1));
}

c_fn void ossl_gf_mulw_unsigned(gf_s * restrict cs, const struct gf_s * as, uint32_t b) {
  const uint64_t * a = as->limb;
  uint64_t * c = cs->limb;
  uint128_t accum0 = 0;
  uint128_t accum4 = 0;
  uint64_t mask = (1ULL << 56) - 1;
  int i;
  for (i = 0; i < 4; i++) {
    accum0 += widemul(b, a[i]);
    accum4 += widemul(b, a[i + 4]);
    c[i] = accum0 & mask;
    accum0 >>= 56;
    c[i + 4] = accum4 & mask;
    accum4 >>= 56;
  }
  accum0 += accum4 + c[4];
  c[4] = accum0 & mask;
  c[5] += accum0 >> 56;
  accum4 += c[0];
  c[0] = accum4 & mask;
  c[1] += accum4 >> 56;
}

c_fn void ossl_gf_sqr(gf_s * restrict cs, const struct gf_s * as) {
  const uint64_t * a = as->limb;
  uint64_t * c = cs->limb;
  uint128_t accum0 = 0;
  uint128_t accum1 = 0;
  uint128_t accum2;
  uint64_t mask = (1ULL << 56) - 1;
  uint64_t aa[4];
  unsigned int i;
  for (i = 0; i < 4; i++)
    aa[i] = a[i] + a[i + 4];
  accum2 = widemul(a[0], a[3]);
  accum0 = widemul(aa[0], aa[3]);
  accum1 = widemul(a[4], a[7]);
  accum2 += widemul(a[1], a[2]);
  accum0 += widemul(aa[1], aa[2]);
  accum1 += widemul(a[5], a[6]);
  accum0 -= accum2;
  accum1 += accum2;
  c[3] = ((uint64_t)(accum1)) << 1 & mask;
  c[7] = ((uint64_t)(accum0)) << 1 & mask;
  accum0 >>= 55;
  accum1 >>= 55;
  accum0 += widemul(2 * aa[1], aa[3]);
  accum1 += widemul(2 * a[5], a[7]);
  accum0 += widemul(aa[2], aa[2]);
  accum1 += accum0;
  accum0 -= widemul(2 * a[1], a[3]);
  accum1 += widemul(a[6], a[6]);
  accum2 = widemul(a[0], a[0]);
  accum1 -= accum2;
  accum0 += accum2;
  accum0 -= widemul(a[2], a[2]);
  accum1 += widemul(aa[0], aa[0]);
  accum0 += widemul(a[4], a[4]);
  c[0] = ((uint64_t)(accum0)) & mask;
  c[4] = ((uint64_t)(accum1)) & mask;
  accum0 >>= 56;
  accum1 >>= 56;
  accum2 = widemul(2 * aa[2], aa[3]);
  accum0 -= widemul(2 * a[2], a[3]);
  accum1 += widemul(2 * a[6], a[7]);
  accum1 += accum2;
  accum0 += accum2;
  accum2 = widemul(2 * a[0], a[1]);
  accum1 += widemul(2 * aa[0], aa[1]);
  accum0 += widemul(2 * a[4], a[5]);
  accum1 -= accum2;
  accum0 += accum2;
  c[1] = ((uint64_t)(accum0)) & mask;
  c[5] = ((uint64_t)(accum1)) & mask;
  accum0 >>= 56;
  accum1 >>= 56;
  accum2 = widemul(aa[3], aa[3]);
  accum0 -= widemul(a[3], a[3]);
  accum1 += widemul(a[7], a[7]);
  accum1 += accum2;
  accum0 += accum2;
  accum2 = widemul(2 * a[0], a[2]);
  accum1 += widemul(2 * aa[0], aa[2]);
  accum0 += widemul(2 * a[4], a[6]);
  accum2 += widemul(a[1], a[1]);
  accum1 += widemul(aa[1], aa[1]);
  accum0 += widemul(a[5], a[5]);
  accum1 -= accum2;
  accum0 += accum2;
  c[2] = ((uint64_t)(accum0)) & mask;
  c[6] = ((uint64_t)(accum1)) & mask;
  accum0 >>= 56;
  accum1 >>= 56;
  accum0 += c[3];
  accum1 += c[7];
  c[3] = ((uint64_t)(accum0)) & mask;
  c[7] = ((uint64_t)(accum1)) & mask;
  accum0 >>= 56;
  accum1 >>= 56;
  c[4] += ((uint64_t)(accum0)) + ((uint64_t)(accum1));
  c[0] += ((uint64_t)(accum1));
}

c_tu_end sourceTU

end OpenSSL.CryptoEcCurve448Arch64.FImpl64
