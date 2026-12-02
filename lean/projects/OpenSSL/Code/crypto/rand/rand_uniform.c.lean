import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRand.RandUniform

open C99

c_tu_begin sourceTU "crypto/rand/rand_uniform.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_proto uint32_t ossl_rand_uniform_uint32(OSSL_LIB_CTX * ctx, uint32_t upper, int * err);

c_fn uint32_t ossl_rand_uniform_uint32(OSSL_LIB_CTX * ctx, uint32_t upper, int * err) {
  uint32_t i;
  uint32_t f;
  uint32_t f2;
  uint32_t rand;
  uint64_t prod;
  const int max_followup_iterations = 10;
  int j;
  if (!__builtin_expect(!!((upper > 0) != 0), 1)) {
    *err = 0;
    return 0;
  }
  if (__builtin_expect(!!(upper == 1), 0))
    return 0;
  if (RAND_bytes_ex(ctx, (unsigned char *)&rand, (sizeof((rand))), 0) <= 0) {
    *err = 1;
    return 0;
  }
  prod = (uint64_t)upper * rand;
  i = prod >> 32;
  f = prod & 4294967295U;
  if (__builtin_expect(!!(f <= 1 + ~upper), 1))
    return i;
  for (j = 0; j < max_followup_iterations; j++) {
    if (RAND_bytes_ex(ctx, (unsigned char *)&rand, (sizeof((rand))), 0) <= 0) {
      *err = 1;
      return 0;
    }
    prod = (uint64_t)upper * rand;
    f2 = prod >> 32;
    f += f2;
    if (f < f2)
      return i + 1;
    if (__builtin_expect(!!(f != 4294967295U), 1))
      return i;
    f = prod & 4294967295U;
  }
  return i;
}

c_fn uint32_t ossl_rand_range_uint32(OSSL_LIB_CTX * ctx, uint32_t lower, uint32_t upper, int * err) {
  if (!__builtin_expect(!!((lower < upper) != 0), 1)) {
    *err = 1;
    return 0;
  }
  return lower + ossl_rand_uniform_uint32(ctx, upper - lower, err);
}

c_tu_end sourceTU

end OpenSSL.CryptoRand.RandUniform
