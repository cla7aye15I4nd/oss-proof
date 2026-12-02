import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoMlDsa.MlDsaKeyCompress

open C99

c_tu_begin sourceTU "crypto/ml_dsa/ml_dsa_key_compress.c"

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef __int32_t int32_t;

c_typedef __uint32_t uint32_t;

c_proto static inline unsigned int constant_time_msb(unsigned int a);

c_proto static inline unsigned int constant_time_lt(unsigned int a, unsigned int b);

c_proto static inline unsigned int constant_time_select(unsigned int mask, unsigned int a, unsigned int b);

c_proto static inline int constant_time_select_int(unsigned int mask, int a, int b);

c_fn static inline unsigned int constant_time_msb(unsigned int a) {
  return 0 - (a >> ((sizeof((a))) * 8 - 1));
}

c_fn static inline unsigned int constant_time_lt(unsigned int a, unsigned int b) {
  return constant_time_msb(a ^ ((a ^ b) | ((a - b) ^ b)));
}

c_fn static inline unsigned int value_barrier(unsigned int a) {
  unsigned int r;
  __asm__("" : "=r"(r) : "0"(a));
  return r;
}

c_fn static inline unsigned int constant_time_select(unsigned int mask, unsigned int a, unsigned int b) {
  return (value_barrier(mask) & a) | (value_barrier(~mask) & b);
}

c_fn static inline int constant_time_select_int(unsigned int mask, int a, int b) {
  return (int)constant_time_select(mask, (unsigned int)(a), (unsigned int)(b));
}

c_proto uint32_t ossl_ml_dsa_key_compress_high_bits(uint32_t r, uint32_t gamma2);

c_proto void ossl_ml_dsa_key_compress_decompose(uint32_t r, uint32_t gamma2, uint32_t * r1, int32_t * r0);

c_pp "__attribute__((unused))"
c_fn static inline uint32_t reduce_once(uint32_t x) {
  const uint32_t subtracted = x - 8380417;
  uint32_t mask = (0U - (subtracted >> 31));
  return (mask & x) | (~mask & subtracted);
}

c_pp "__attribute__((unused))"
c_fn static inline uint32_t mod_sub(uint32_t a, uint32_t b) {
  return reduce_once(8380417 + a - b);
}

c_fn void ossl_ml_dsa_key_compress_power2_round(uint32_t r, uint32_t * r1, uint32_t * r0) {
  unsigned int mask;
  uint32_t r0_adjusted;
  uint32_t r1_adjusted;
  *r1 = r >> 13;
  *r0 = r - (*r1 << 13);
  r0_adjusted = mod_sub(*r0, 1 << 13);
  r1_adjusted = *r1 + 1;
  mask = constant_time_lt((uint32_t)(1 << (13 - 1)), *r0);
  *r0 = constant_time_select_int(mask, r0_adjusted, *r0);
  *r1 = constant_time_select_int(mask, r1_adjusted, *r1);
}

c_fn uint32_t ossl_ml_dsa_key_compress_high_bits(uint32_t r, uint32_t gamma2) {
  int32_t r1 = (r + 127) >> 7;
  if (gamma2 == ((8380417 - 1) / 32)) {
    r1 = (r1 * 1025 + (1 << 21)) >> 22;
    r1 &= 15;
    return r1;
  } else {
    r1 = (r1 * 11275 + (1 << 23)) >> 24;
    r1 ^= ((43 - r1) >> 31) & r1;
    return r1;
  }
}

c_fn void ossl_ml_dsa_key_compress_decompose(uint32_t r, uint32_t gamma2, uint32_t * r1, int32_t * r0) {
  *r1 = ossl_ml_dsa_key_compress_high_bits(r, gamma2);
  *r0 = r - *r1 * 2 * (int32_t)gamma2;
  *r0 -= (((int32_t)((8380417 - 1) / 2) - *r0) >> 31) & (int32_t)8380417;
}

c_fn int32_t ossl_ml_dsa_key_compress_low_bits(uint32_t r, uint32_t gamma2) {
  uint32_t r1;
  int32_t r0;
  ossl_ml_dsa_key_compress_decompose(r, gamma2, &r1, &r0);
  return r0;
}

c_fn int32_t ossl_ml_dsa_key_compress_make_hint(uint32_t ct0, uint32_t cs2, uint32_t gamma2, uint32_t w) {
  uint32_t r_plus_z = mod_sub(w, cs2);
  uint32_t r = reduce_once(r_plus_z + ct0);
  return ossl_ml_dsa_key_compress_high_bits(r, gamma2) != ossl_ml_dsa_key_compress_high_bits(r_plus_z, gamma2);
}

c_fn uint32_t ossl_ml_dsa_key_compress_use_hint(uint32_t hint, uint32_t r, uint32_t gamma2) {
  uint32_t r1;
  int32_t r0;
  ossl_ml_dsa_key_compress_decompose(r, gamma2, &r1, &r0);
  if (hint == 0)
    return r1;
  if (gamma2 == ((8380417 - 1) / 32)) {
    return r0 > 0 ? (r1 + 1) & 15 : (r1 - 1) & 15;
  } else {
    if (r0 > 0)
      return (r1 == 43) ? 0 : r1 + 1;
    else
      return (r1 == 0) ? 43 : r1 - 1;
  }
}

c_tu_end sourceTU

end OpenSSL.CryptoMlDsa.MlDsaKeyCompress
