import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoSha.Sha3X4Avx512vl

open C99

c_tu_begin sourceTU "crypto/sha/sha3_x4_avx512vl.c"


c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_typedef struct {
  uint64_t A[101];
  size_t rate;
  unsigned int finalized;
} KECCAK1600_X4_AVX512VL_CTX;

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_proto extern void SHA3_shake128_x4_inc_absorb_avx512vl(uint64_t * state, const void * in0, const void * in1, const void * in2, const void * in3, size_t inlen);

c_proto extern void SHA3_shake256_x4_inc_absorb_avx512vl(uint64_t * state, const void * in0, const void * in1, const void * in2, const void * in3, size_t inlen);

c_proto extern void SHA3_shake128_x4_inc_finalize_avx512vl(uint64_t * state);

c_proto extern void SHA3_shake256_x4_inc_finalize_avx512vl(uint64_t * state);

c_proto extern void SHA3_shake128_x4_inc_squeeze_avx512vl(void * out0, void * out1, void * out2, void * out3, size_t outlen, uint64_t * state);

c_proto extern void SHA3_shake256_x4_inc_squeeze_avx512vl(void * out0, void * out1, void * out2, void * out3, size_t outlen, uint64_t * state);

c_proto extern void SHA3_shake128_x4_avx512vl(void * out0, void * out1, void * out2, void * out3, size_t outlen, const void * in0, const void * in1, const void * in2, const void * in3, size_t inlen);

c_proto extern void SHA3_shake256_x4_avx512vl(void * out0, void * out1, void * out2, void * out3, size_t outlen, const void * in0, const void * in1, const void * in2, const void * in3, size_t inlen);

c_fn void ossl_sha3_shake128_x4_inc_init_avx512vl(KECCAK1600_X4_AVX512VL_CTX * ctx) {
  memset(ctx->A, 0, (sizeof((ctx->A))));
  ctx->rate = (1600 - 128 * 2) / 8;
  ctx->finalized = 0;
}

c_fn void ossl_sha3_shake128_x4_inc_absorb_avx512vl(KECCAK1600_X4_AVX512VL_CTX * ctx, const void * in0, const void * in1, const void * in2, const void * in3, size_t inlen) {
  if (ctx->finalized) {
    return;
  }
  SHA3_shake128_x4_inc_absorb_avx512vl(ctx->A, in0, in1, in2, in3, inlen);
}

c_fn void ossl_sha3_shake128_x4_inc_cleanup_avx512vl(KECCAK1600_X4_AVX512VL_CTX * ctx) {
  OPENSSL_cleanse(ctx, (sizeof((*ctx))));
}

c_fn static void ossl_sha3_shake128_x4_inc_finalize_avx512vl(KECCAK1600_X4_AVX512VL_CTX * ctx) {
  if (ctx->finalized) {
    return;
  }
  SHA3_shake128_x4_inc_finalize_avx512vl(ctx->A);
  ctx->finalized = 1;
}

c_fn void ossl_sha3_shake128_x4_inc_squeeze_avx512vl(void * out0, void * out1, void * out2, void * out3, size_t outlen, KECCAK1600_X4_AVX512VL_CTX * ctx) {
  if (!ctx->finalized) {
    ossl_sha3_shake128_x4_inc_finalize_avx512vl(ctx);
  }
  SHA3_shake128_x4_inc_squeeze_avx512vl(out0, out1, out2, out3, outlen, ctx->A);
}

c_fn void ossl_sha3_shake256_x4_inc_init_avx512vl(KECCAK1600_X4_AVX512VL_CTX * ctx) {
  memset(ctx->A, 0, (sizeof((ctx->A))));
  ctx->rate = (1600 - 256 * 2) / 8;
  ctx->finalized = 0;
}

c_fn void ossl_sha3_shake256_x4_inc_absorb_avx512vl(KECCAK1600_X4_AVX512VL_CTX * ctx, const void * in0, const void * in1, const void * in2, const void * in3, size_t inlen) {
  if (ctx->finalized) {
    return;
  }
  SHA3_shake256_x4_inc_absorb_avx512vl(ctx->A, in0, in1, in2, in3, inlen);
}

c_fn void ossl_sha3_shake256_x4_inc_cleanup_avx512vl(KECCAK1600_X4_AVX512VL_CTX * ctx) {
  OPENSSL_cleanse(ctx, (sizeof((*ctx))));
}

c_fn static void ossl_sha3_shake256_x4_inc_finalize_avx512vl(KECCAK1600_X4_AVX512VL_CTX * ctx) {
  if (ctx->finalized) {
    return;
  }
  SHA3_shake256_x4_inc_finalize_avx512vl(ctx->A);
  ctx->finalized = 1;
}

c_fn void ossl_sha3_shake256_x4_inc_squeeze_avx512vl(void * out0, void * out1, void * out2, void * out3, size_t outlen, KECCAK1600_X4_AVX512VL_CTX * ctx) {
  if (!ctx->finalized) {
    ossl_sha3_shake256_x4_inc_finalize_avx512vl(ctx);
  }
  SHA3_shake256_x4_inc_squeeze_avx512vl(out0, out1, out2, out3, outlen, ctx->A);
}

c_fn void ossl_sha3_shake128_x4_avx512vl(void * out0, void * out1, void * out2, void * out3, size_t outlen, const void * in0, const void * in1, const void * in2, const void * in3, size_t inlen) {
  SHA3_shake128_x4_avx512vl(out0, out1, out2, out3, outlen, in0, in1, in2, in3, inlen);
}

c_fn void ossl_sha3_shake256_x4_avx512vl(void * out0, void * out1, void * out2, void * out3, size_t outlen, const void * in0, const void * in1, const void * in2, const void * in3, size_t inlen) {
  SHA3_shake256_x4_avx512vl(out0, out1, out2, out3, outlen, in0, in1, in2, in3, inlen);
}

c_tu_end sourceTU

end OpenSSL.CryptoSha.Sha3X4Avx512vl
