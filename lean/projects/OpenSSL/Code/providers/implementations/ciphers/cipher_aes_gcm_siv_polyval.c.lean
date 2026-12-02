import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherAesGcmSivPolyval

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_aes_gcm_siv_polyval.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int64_t int64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_typedef struct {
  uint64_t hi;
  uint64_t lo;
} u128;

c_proto void ossl_gcm_init_4bit(u128 * Htable, const uint64_t * H);

c_proto void ossl_gcm_ghash_4bit(uint64_t * Xi, const u128 * Htable, const uint8_t * inp, size_t len);

c_fn static inline uint32_t GSWAP4(uint32_t n) {
  return (((n & 255) << 24) | ((n & 65280) << 8) | ((n & 16711680) >> 8) | ((n & 4278190080U) >> 24));
}

c_fn static inline uint64_t GSWAP8(uint64_t n) {
  uint64_t result;
  result = GSWAP4(n & 4294967295U);
  result <<= 32;
  return result | GSWAP4(n >> 32);
}

c_fn static inline void mulx_ghash(uint64_t * a) {
  uint64_t t[2];
  uint64_t mask;
  const int ossl_is_little_endian = 1234 == 1234;
  if ((ossl_is_little_endian)) {
    t[0] = GSWAP8(a[0]);
    t[1] = GSWAP8(a[1]);
  } else {
    t[0] = a[0];
    t[1] = a[1];
  }
  mask = -(int64_t)(t[1] & 1) & 225;
  mask <<= 56;
  if ((ossl_is_little_endian)) {
    a[1] = GSWAP8((t[1] >> 1) ^ (t[0] << 63));
    a[0] = GSWAP8((t[0] >> 1) ^ mask);
  } else {
    a[1] = (t[1] >> 1) ^ (t[0] << 63);
    a[0] = (t[0] >> 1) ^ mask;
  }
}

c_fn static inline void byte_reverse16(uint8_t * out, const uint8_t * in) {
  if ((((uintptr_t)out & 7) == 0) && (((uintptr_t)in & 7) == 0)) {
    ((uint64_t *)out)[0] = GSWAP8(((uint64_t *)in)[1]);
    ((uint64_t *)out)[1] = GSWAP8(((uint64_t *)in)[0]);
  } else {
    int i;
    for (i = 0; i < 16; i++)
      out[i] = in[15 - i];
  }
}

c_fn void ossl_polyval_ghash_init(u128 * Htable, const uint64_t * H) {
  uint64_t tmp[2];
  const int ossl_is_little_endian = 1234 == 1234;
  byte_reverse16((uint8_t *)tmp, (const uint8_t *)H);
  mulx_ghash(tmp);
  if ((ossl_is_little_endian)) {
    tmp[0] = GSWAP8(tmp[0]);
    tmp[1] = GSWAP8(tmp[1]);
  }
  ossl_gcm_init_4bit(Htable, (uint64_t *)tmp);
}

c_fn void ossl_polyval_ghash_hash(const u128 * Htable, uint8_t * tag, const uint8_t * inp, size_t len) {
  uint64_t out[2];
  uint64_t tmp[2];
  size_t i;
  byte_reverse16((uint8_t *)out, (uint8_t *)tag);
  for (i = 0; i < len; i += 16) {
    byte_reverse16((uint8_t *)tmp, &inp[i]);
    ossl_gcm_ghash_4bit((uint64_t *)out, Htable, (uint8_t *)tmp, 16);
  }
  byte_reverse16(tag, (uint8_t *)out);
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherAesGcmSivPolyval
