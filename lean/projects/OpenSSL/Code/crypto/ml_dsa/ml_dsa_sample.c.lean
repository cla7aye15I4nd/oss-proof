import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoMlDsa.MlDsaSample

open C99

c_tu_begin sourceTU "crypto/ml_dsa/ml_dsa_sample.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_fn static inline __uint64_t __uint64_identity(__uint64_t __x) {
  return __x;
}

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "__attribute__((unused))"
c_fn static inline const unsigned char * OPENSSL_load_u64_le(uint64_t * val, const unsigned char * in) {
  uint64_t t;
  memcpy((unsigned char *)&t, in, 8);
  *val = __uint64_identity(t);
  return in + 8;
}

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_fn static inline uint32_t value_barrier_32(uint32_t a) {
  uint32_t r;
  __asm__("" : "=r"(r) : "0"(a));
  return r;
}

c_fwd struct poly_st;

c_typedef struct poly_st POLY;

c_fwd struct vector_st;

c_typedef struct vector_st VECTOR;

c_fwd struct matrix_st;

c_typedef struct matrix_st MATRIX;

c_typedef_fn int ML_DSA_MATRIX_EXPAND_A_FN(EVP_MD_CTX *, const EVP_MD *, const uint8_t *, MATRIX *);

c_typedef_fn int ML_DSA_VECTOR_EXPAND_S_FN(EVP_MD_CTX *, const EVP_MD *, int, const uint8_t *, VECTOR *, VECTOR *);

c_typedef_fn void ML_DSA_VECTOR_EXPAND_MASK_FN(VECTOR *, const uint8_t *, uint32_t, uint32_t, EVP_MD_CTX *, const EVP_MD *);

c_struct ossl_ml_dsa_sample_ops_st {
  ML_DSA_MATRIX_EXPAND_A_FN * matrix_expand_A;
  ML_DSA_VECTOR_EXPAND_S_FN * vector_expand_S;
  ML_DSA_VECTOR_EXPAND_MASK_FN * vector_expand_mask;
};

c_typedef struct ossl_ml_dsa_sample_ops_st OSSL_ML_DSA_SAMPLE_OPS;

c_proto int ossl_ml_dsa_poly_expand_mask(POLY * out, const uint8_t * seed, size_t seed_len, uint32_t gamma1, EVP_MD_CTX * h_ctx, const EVP_MD * md);

c_proto int ossl_ml_dsa_poly_decode_expand_mask(POLY * out, const uint8_t * in, size_t in_len, uint32_t gamma1);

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

c_struct poly_st {
  uint32_t coeff[256];
};

c_pp "__attribute__((unused))"
c_fn static inline void poly_zero(POLY * p) {
  memset(p->coeff, 0, (sizeof((*p))));
}

c_pp "__attribute__((unused))"
c_fn static inline int poly_expand_mask(POLY * out, const uint8_t * seed, size_t seed_len, uint32_t gamma1, EVP_MD_CTX * h_ctx, const EVP_MD * md) {
  return ossl_ml_dsa_poly_expand_mask(out, seed, seed_len, gamma1, h_ctx, md);
}

c_struct vector_st {
  POLY * poly;
  size_t num_poly;
};

c_struct matrix_st {
  POLY * m_poly;
  size_t k;
  size_t l;
};

c_proto int EVP_DigestInit_ex2(EVP_MD_CTX * ctx, const EVP_MD * type, const OSSL_PARAM * params);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestSqueeze(EVP_MD_CTX * ctx, unsigned char * out, size_t outlen);

c_pp "__attribute__((unused))"
c_fn static inline int shake_xof(EVP_MD_CTX * ctx, const EVP_MD * md, const uint8_t * in, size_t in_len, uint8_t * out, size_t out_len) {
  return (EVP_DigestInit_ex2(ctx, md, ((void *)0)) == 1 && EVP_DigestUpdate(ctx, in, in_len) == 1 && EVP_DigestSqueeze(ctx, out, out_len) == 1);
}

c_proto int SHA3_avx512vl_capable(void);

c_typedef struct {
  uint64_t A[101];
  size_t rate;
  unsigned int finalized;
} KECCAK1600_X4_AVX512VL_CTX;

c_proto void ossl_sha3_shake128_x4_inc_init_avx512vl(KECCAK1600_X4_AVX512VL_CTX * ctx);

c_proto void ossl_sha3_shake128_x4_inc_absorb_avx512vl(KECCAK1600_X4_AVX512VL_CTX * ctx, const void * in0, const void * in1, const void * in2, const void * in3, size_t inlen);

c_proto void ossl_sha3_shake128_x4_inc_squeeze_avx512vl(void * out0, void * out1, void * out2, void * out3, size_t outlen, KECCAK1600_X4_AVX512VL_CTX * ctx);

c_proto void ossl_sha3_shake256_x4_inc_init_avx512vl(KECCAK1600_X4_AVX512VL_CTX * ctx);

c_proto void ossl_sha3_shake256_x4_inc_absorb_avx512vl(KECCAK1600_X4_AVX512VL_CTX * ctx, const void * in0, const void * in1, const void * in2, const void * in3, size_t inlen);

c_proto void ossl_sha3_shake256_x4_inc_cleanup_avx512vl(KECCAK1600_X4_AVX512VL_CTX * ctx);

c_proto void ossl_sha3_shake256_x4_inc_squeeze_avx512vl(void * out0, void * out1, void * out2, void * out3, size_t outlen, KECCAK1600_X4_AVX512VL_CTX * ctx);

c_proto void ossl_sha3_shake256_x4_avx512vl(void * out0, void * out1, void * out2, void * out3, size_t outlen, const void * in0, const void * in1, const void * in2, const void * in3, size_t inlen);

c_typedef_fn int COEFF_FROM_NIBBLE_FUNC(uint32_t, uint32_t *);

c_proto static int coeff_from_nibble_4(uint32_t arg0, uint32_t * arg1);

c_proto static int coeff_from_nibble_2(uint32_t arg0, uint32_t * arg1);

c_proto static int matrix_expand_A_scalar(EVP_MD_CTX * arg0, const EVP_MD * arg1, const uint8_t * arg2, MATRIX * arg3);

c_proto static int vector_expand_S_scalar(EVP_MD_CTX * arg0, const EVP_MD * arg1, int arg2, const uint8_t * arg3, VECTOR * arg4, VECTOR * arg5);

c_proto static void vector_expand_mask_scalar(VECTOR * arg0, const uint8_t * arg1, uint32_t arg2, uint32_t arg3, EVP_MD_CTX * arg4, const EVP_MD * arg5);

c_fn static inline int coeff_from_three_bytes(const uint8_t * s, uint32_t * out) {
  *out = (uint32_t)s[0] | ((uint32_t)s[1] << 8) | (((uint32_t)s[2] & 127) << 16);
  return *out < 8380417;
}

c_fn static inline int coeff_from_nibble_4(uint32_t nibble, uint32_t * out) {
  if (value_barrier_32(nibble < 9)) {
    *out = mod_sub(4, nibble);
    return 1;
  }
  return 0;
}

c_fn static inline int coeff_from_nibble_2(uint32_t nibble, uint32_t * out) {
  if (value_barrier_32(nibble < 15)) {
    *out = mod_sub(2, ((nibble) - 5 * (13109 * (nibble) >> 16)));
    return 1;
  }
  return 0;
}

c_fn static int rej_ntt_poly(EVP_MD_CTX * g_ctx, const EVP_MD * md, const uint8_t * seed, size_t seed_len, POLY * out) {
  int j = 0;
  uint8_t blocks[168];
  uint8_t * b;
  uint8_t * end = blocks + (sizeof((blocks)));
  if (!shake_xof(g_ctx, md, seed, seed_len, blocks, (sizeof((blocks)))))
    return 0;
  while (1) {
    for (b = blocks; b < end; b += 3) {
      if (coeff_from_three_bytes(b, &(out->coeff[j]))) {
        if (++j >= 256)
          return 1;
      }
    }
    if (!EVP_DigestSqueeze(g_ctx, blocks, (sizeof((blocks)))))
      return 0;
  }
}

c_fn static int rej_bounded_poly(EVP_MD_CTX * h_ctx, const EVP_MD * md, COEFF_FROM_NIBBLE_FUNC * coef_from_nibble, const uint8_t * seed, size_t seed_len, POLY * out) {
  int ret = 0;
  int j = 0;
  uint32_t z0;
  uint32_t z1;
  uint8_t blocks[136];
  uint8_t * b;
  uint8_t * end = blocks + (sizeof((blocks)));
  if (!shake_xof(h_ctx, md, seed, seed_len, blocks, (sizeof((blocks)))))
    goto err;
  while (1) {
    for (b = blocks; b < end; b++) {
      z0 = *b & 15;
      z1 = *b >> 4;
      if (coef_from_nibble(z0, &out->coeff[j]) && ++j >= 256) {
        ret = 1;
        goto err;
      }
      if (coef_from_nibble(z1, &out->coeff[j]) && ++j >= 256) {
        ret = 1;
        goto err;
      }
    }
    if (!EVP_DigestSqueeze(h_ctx, blocks, (sizeof((blocks)))))
      goto err;
  }
  err:
  OPENSSL_cleanse(blocks, (sizeof((blocks))));
  return ret;
}

c_fn static int matrix_expand_A_scalar(EVP_MD_CTX * g_ctx, const EVP_MD * md, const uint8_t * rho, MATRIX * out) {
  int ret = 0;
  size_t i;
  size_t j;
  uint8_t derived_seed[34];
  POLY * poly = out->m_poly;
  memcpy(derived_seed, rho, 32);
  for (i = 0; i < out->k; i++) {
    for (j = 0; j < out->l; j++) {
      derived_seed[32 + 1] = (uint8_t)i;
      derived_seed[32] = (uint8_t)j;
      if (!rej_ntt_poly(g_ctx, md, derived_seed, (sizeof((derived_seed))), poly++))
        goto err;
    }
  }
  ret = 1;
  err:
  return ret;
}

c_fn static int vector_expand_S_scalar(EVP_MD_CTX * h_ctx, const EVP_MD * md, int eta, const uint8_t * seed, VECTOR * s1, VECTOR * s2) {
  int ret = 0;
  size_t i;
  size_t l = s1->num_poly;
  size_t k = s2->num_poly;
  uint8_t derived_seed[66];
  COEFF_FROM_NIBBLE_FUNC * coef_from_nibble_fn;
  coef_from_nibble_fn = (eta == 4) ? coeff_from_nibble_4 : coeff_from_nibble_2;
  memcpy(derived_seed, seed, 64);
  derived_seed[64] = 0;
  derived_seed[64 + 1] = 0;
  for (i = 0; i < l; i++) {
    if (!rej_bounded_poly(h_ctx, md, coef_from_nibble_fn, derived_seed, (sizeof((derived_seed))), &s1->poly[i]))
      goto err;
    ++derived_seed[64];
  }
  for (i = 0; i < k; i++) {
    if (!rej_bounded_poly(h_ctx, md, coef_from_nibble_fn, derived_seed, (sizeof((derived_seed))), &s2->poly[i]))
      goto err;
    ++derived_seed[64];
  }
  ret = 1;
  err:
  OPENSSL_cleanse(derived_seed, (sizeof((derived_seed))));
  return ret;
}

c_fn int ossl_ml_dsa_poly_expand_mask(POLY * out, const uint8_t * seed, size_t seed_len, uint32_t gamma1, EVP_MD_CTX * h_ctx, const EVP_MD * md) {
  uint8_t buf[640];
  size_t buf_len = 32 * (gamma1 == (1 << 19) ? 20 : 18);
  int ret = shake_xof(h_ctx, md, seed, seed_len, buf, buf_len) && ossl_ml_dsa_poly_decode_expand_mask(out, buf, buf_len, gamma1);
  OPENSSL_cleanse(buf, (sizeof((buf))));
  return ret;
}

c_fn int ossl_ml_dsa_poly_sample_in_ball(POLY * out_c, const uint8_t * seed, int seed_len, EVP_MD_CTX * h_ctx, const EVP_MD * md, uint32_t tau) {
  uint8_t block[136];
  uint64_t signs;
  int offset = 8;
  size_t end;
  int ret = 0;
  if (!shake_xof(h_ctx, md, seed, seed_len, block, (sizeof((block)))))
    goto err;
  OPENSSL_load_u64_le(&signs, block);
  ;
  poly_zero(out_c);
  for (end = 256 - tau; end < 256; end++) {
    size_t index;
    for (; ; ) {
      if (offset == (sizeof((block)))) {
        if (!EVP_DigestSqueeze(h_ctx, block, (sizeof((block)))))
          goto err;
        ;
        offset = 0;
      }
      index = block[offset++];
      if (index <= end)
        break;
    }
    out_c->coeff[end] = out_c->coeff[index];
    out_c->coeff[index] = mod_sub(1, 2 * (signs & 1));
    signs >>= 1;
  }
  ret = 1;
  err:
  OPENSSL_cleanse(block, (sizeof((block))));
  return ret;
}

c_fn static void vector_expand_mask_scalar(VECTOR * out, const uint8_t * rho_prime, uint32_t kappa, uint32_t gamma1, EVP_MD_CTX * h_ctx, const EVP_MD * md) {
  size_t i;
  uint8_t derived_seed[66];
  memcpy(derived_seed, rho_prime, 64);
  for (i = 0; i < out->num_poly; i++) {
    size_t index = kappa + i;
    derived_seed[64] = index & 255;
    derived_seed[64 + 1] = (index >> 8) & 255;
    poly_expand_mask(out->poly + i, derived_seed, (sizeof((derived_seed))), gamma1, h_ctx, md);
  }
  OPENSSL_cleanse(derived_seed, (sizeof((derived_seed))));
}

c_global static const OSSL_ML_DSA_SAMPLE_OPS ml_dsa_sample_generic_meth = { matrix_expand_A_scalar, vector_expand_S_scalar, vector_expand_mask_scalar };

c_pp "__attribute__((unused))"
c_fn static int rej_ntt_poly_mb(const uint8_t * * seeds, const size_t seed_len, POLY * * outs, const size_t count) {
  KECCAK1600_X4_AVX512VL_CTX ctx;
  uint8_t blocks[4][168];
  int coeff_idx[4] = { 0, 0, 0, 0 };
  size_t done_mask = 0;
  size_t lane;
  for (lane = count; lane < 4; lane++)
    done_mask |= ((size_t)1 << lane);
  ossl_sha3_shake128_x4_inc_init_avx512vl(&ctx);
  ossl_sha3_shake128_x4_inc_absorb_avx512vl(&ctx, seeds[0], seeds[1], seeds[2], seeds[3], seed_len);
  while (done_mask != ((1 << 4) - 1)) {
    ossl_sha3_shake128_x4_inc_squeeze_avx512vl(blocks[0], blocks[1], blocks[2], blocks[3], (1600 - 128 * 2) / 8, &ctx);
    for (lane = 0; lane < 4; lane++) {
      if (done_mask & ((size_t)1 << lane))
        continue;
      const uint8_t * b = blocks[lane];
      const uint8_t * end = b + (1600 - 128 * 2) / 8;
      for (; b < end && coeff_idx[lane] < 256; b += 3) {
        uint32_t * coeff_ptr = &(outs[lane]->coeff[coeff_idx[lane]]);
        if (coeff_from_three_bytes(b, coeff_ptr))
          coeff_idx[lane]++;
      }
      if (coeff_idx[lane] >= 256)
        done_mask |= ((size_t)1 << lane);
    }
  }
  return 1;
}

c_fn static void vector_expand_mask_mb(VECTOR * out, const uint8_t * rho_prime, const uint32_t kappa, const uint32_t gamma1, EVP_MD_CTX * h_ctx, const EVP_MD * md) {
  size_t i;
  const size_t num_polys = out->num_poly;
  uint8_t derived_seeds[4][66];
  const size_t seed_len = (sizeof((derived_seeds[0])));
  const size_t buf_size = ((gamma1) == (1 << 19) ? (32 * 20) : (32 * 18));
  uint8_t buffers[4][640];
  (void)h_ctx;
  (void)md;
  for (i = 0; i < 4; i++)
    memcpy(derived_seeds[i], rho_prime, 64);
  for (i = 0; i + (4 - 1) < num_polys; i += 4) {
    size_t b;
    for (b = 0; b < 4; b++) {
      const size_t index = kappa + i + b;
      derived_seeds[b][64] = index & 255;
      derived_seeds[b][64 + 1] = (index >> 8) & 255;
    }
    ossl_sha3_shake256_x4_avx512vl(buffers[0], buffers[1], buffers[2], buffers[3], buf_size, derived_seeds[0], derived_seeds[1], derived_seeds[2], derived_seeds[3], seed_len);
    ossl_ml_dsa_poly_decode_expand_mask(&out->poly[i + 0], buffers[0], buf_size, gamma1);
    ossl_ml_dsa_poly_decode_expand_mask(&out->poly[i + 1], buffers[1], buf_size, gamma1);
    ossl_ml_dsa_poly_decode_expand_mask(&out->poly[i + 2], buffers[2], buf_size, gamma1);
    ossl_ml_dsa_poly_decode_expand_mask(&out->poly[i + 3], buffers[3], buf_size, gamma1);
  }
  if (i < num_polys) {
    const size_t left = num_polys - i;
    size_t b;
    for (b = 0; b < left; b++) {
      const size_t index = kappa + i + b;
      derived_seeds[b][64] = (uint8_t)index;
      derived_seeds[b][64 + 1] = (uint8_t)(index >> 8);
    }
    ossl_sha3_shake256_x4_avx512vl(buffers[0], buffers[1], buffers[2], buffers[3], buf_size, derived_seeds[0], derived_seeds[1], derived_seeds[2], derived_seeds[3], seed_len);
    ossl_ml_dsa_poly_decode_expand_mask(&out->poly[i + 0], buffers[0], buf_size, gamma1);
    if ((i + 1) < num_polys)
      ossl_ml_dsa_poly_decode_expand_mask(&out->poly[i + 1], buffers[1], buf_size, gamma1);
    if ((i + 2) < num_polys)
      ossl_ml_dsa_poly_decode_expand_mask(&out->poly[i + 2], buffers[2], buf_size, gamma1);
  }
  OPENSSL_cleanse(buffers, (sizeof((buffers))));
  OPENSSL_cleanse(derived_seeds, (sizeof((derived_seeds))));
}

c_pp "__attribute__((unused))"
c_fn static int rej_bounded_poly_mb(COEFF_FROM_NIBBLE_FUNC * coef_from_nibble, const uint8_t * * seeds, const size_t seed_len, POLY * * outs, const size_t count) {
  KECCAK1600_X4_AVX512VL_CTX ctx;
  uint8_t blocks[4][136];
  int coeff_idx[4] = { 0, 0, 0, 0 };
  size_t done_mask = 0;
  size_t lane;
  for (lane = count; lane < 4; lane++)
    done_mask |= ((size_t)1 << lane);
  ossl_sha3_shake256_x4_inc_init_avx512vl(&ctx);
  ossl_sha3_shake256_x4_inc_absorb_avx512vl(&ctx, seeds[0], seeds[1], seeds[2], seeds[3], seed_len);
  while (done_mask != ((1 << 4) - 1)) {
    ossl_sha3_shake256_x4_inc_squeeze_avx512vl(blocks[0], blocks[1], blocks[2], blocks[3], (1600 - 256 * 2) / 8, &ctx);
    for (lane = 0; lane < 4; lane++) {
      if (done_mask & ((size_t)1 << lane))
        continue;
      const uint8_t * b = blocks[lane];
      const uint8_t * end = b + (1600 - 256 * 2) / 8;
      for (; b < end && coeff_idx[lane] < 256; b++) {
        uint32_t z0 = *b & 15;
        uint32_t z1 = *b >> 4;
        if (coef_from_nibble(z0, &outs[lane]->coeff[coeff_idx[lane]]))
          coeff_idx[lane]++;
        if (coeff_idx[lane] >= 256) {
          done_mask |= ((size_t)1 << lane);
          break;
        }
        if (coef_from_nibble(z1, &outs[lane]->coeff[coeff_idx[lane]]))
          coeff_idx[lane]++;
        if (coeff_idx[lane] >= 256) {
          done_mask |= ((size_t)1 << lane);
          break;
        }
      }
    }
  }
  OPENSSL_cleanse(blocks, (sizeof((blocks))));
  ossl_sha3_shake256_x4_inc_cleanup_avx512vl(&ctx);
  return 1;
}

c_fn static int matrix_expand_A_mb(EVP_MD_CTX * g_ctx, const EVP_MD * md, const uint8_t * rho, MATRIX * out) {
  size_t b;
  size_t idx;
  uint8_t derived_seeds[4][34];
  const size_t seed_len = (sizeof((derived_seeds[0])));
  const uint8_t * seeds[4];
  POLY * polys[4];
  POLY * poly = out->m_poly;
  for (b = 0; b < 4; b++) {
    memcpy(derived_seeds[b], rho, 32);
    seeds[b] = derived_seeds[b];
  }
  for (idx = 0; (idx + 4 - 1) < (out->k * out->l); idx += 4) {
    for (b = 0; b < 4; b++) {
      const size_t row = (idx + b) / out->l;
      const size_t col = (idx + b) % out->l;
      derived_seeds[b][32] = (uint8_t)col;
      derived_seeds[b][32 + 1] = (uint8_t)row;
      polys[b] = &poly[idx + b];
    }
    if (!rej_ntt_poly_mb(seeds, seed_len, polys, 4))
      return 0;
  }
  if (idx < (out->k * out->l)) {
    const size_t left = (out->k * out->l) - idx;
    for (b = 0; b < left; b++) {
      const size_t row = (idx + b) / out->l;
      const size_t col = (idx + b) % out->l;
      derived_seeds[b][32] = (uint8_t)col;
      derived_seeds[b][32 + 1] = (uint8_t)row;
      polys[b] = &poly[idx + b];
    }
    if (!rej_ntt_poly_mb(seeds, seed_len, polys, left))
      return 0;
  }
  return 1;
}

c_fn static int vector_expand_S_mb(EVP_MD_CTX * h_ctx, const EVP_MD * md, const int eta, const uint8_t * seed, VECTOR * s1, VECTOR * s2) {
  int ret = 0;
  size_t b;
  size_t idx;
  const size_t l = s1->num_poly;
  const size_t total = l + s2->num_poly;
  uint8_t derived_seeds[4][66];
  const uint8_t * seeds[4];
  const size_t seed_len = (sizeof((derived_seeds[0])));
  POLY * polys[4];
  COEFF_FROM_NIBBLE_FUNC * coef_from_nibble_fn = (eta == 4) ? coeff_from_nibble_4 : coeff_from_nibble_2;
  for (b = 0; b < 4; b++) {
    memcpy(derived_seeds[b], seed, 64);
    seeds[b] = derived_seeds[b];
  }
  for (idx = 0; (idx + 4 - 1) < total; idx += 4) {
    for (b = 0; b < 4; b++) {
      const size_t poly_idx = idx + b;
      derived_seeds[b][64] = (uint8_t)(poly_idx);
      derived_seeds[b][64 + 1] = (uint8_t)(poly_idx >> 8);
      if (poly_idx < l)
        polys[b] = &s1->poly[poly_idx];
      else
        polys[b] = &s2->poly[poly_idx - l];
    }
    if (!rej_bounded_poly_mb(coef_from_nibble_fn, seeds, seed_len, polys, 4))
      goto err;
  }
  if (idx < total) {
    const size_t batch_count = total - idx;
    for (b = 0; b < batch_count; b++) {
      const size_t poly_idx = idx + b;
      derived_seeds[b][64] = (uint8_t)(poly_idx);
      derived_seeds[b][64 + 1] = (uint8_t)(poly_idx >> 8);
      if (poly_idx < l)
        polys[b] = &s1->poly[poly_idx];
      else
        polys[b] = &s2->poly[poly_idx - l];
    }
    if (!rej_bounded_poly_mb(coef_from_nibble_fn, seeds, seed_len, polys, batch_count))
      goto err;
  }
  ret = 1;
  err:
  OPENSSL_cleanse(derived_seeds, (sizeof((derived_seeds))));
  return ret;
}

c_global static const OSSL_ML_DSA_SAMPLE_OPS ml_dsa_sample_x86_64 = { matrix_expand_A_mb, vector_expand_S_mb, vector_expand_mask_mb };

c_fn const OSSL_ML_DSA_SAMPLE_OPS * ossl_ml_dsa_sample_ops(void) {
  if (SHA3_avx512vl_capable())
    return &ml_dsa_sample_x86_64;
  return &ml_dsa_sample_generic_meth;
}

c_tu_end sourceTU

end OpenSSL.CryptoMlDsa.MlDsaSample
