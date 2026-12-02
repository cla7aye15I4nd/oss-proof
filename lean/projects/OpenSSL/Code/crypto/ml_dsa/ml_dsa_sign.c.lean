import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoMlDsa.MlDsaSign

open C99

c_tu_begin sourceTU "crypto/ml_dsa/ml_dsa_sign.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef __int32_t int32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_aligned_alloc(size_t, size_t, void **, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_aligned_alloc(size_t num, size_t align, void * * freeptr, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestInit_ex2(EVP_MD_CTX * ctx, const EVP_MD * type, const OSSL_PARAM * params);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestSqueeze(EVP_MD_CTX * ctx, unsigned char * out, size_t outlen);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto static inline unsigned int constant_time_msb(unsigned int a);

c_proto static inline unsigned int constant_time_lt(unsigned int a, unsigned int b);

c_proto static inline unsigned int constant_time_ge(unsigned int a, unsigned int b);

c_proto static inline unsigned int constant_time_select(unsigned int mask, unsigned int a, unsigned int b);

c_proto static inline uint32_t constant_time_select_32(uint32_t mask, uint32_t a, uint32_t b);

c_proto static inline int constant_time_select_int(unsigned int mask, int a, int b);

c_fn static inline unsigned int constant_time_msb(unsigned int a) {
  return 0 - (a >> ((sizeof((a))) * 8 - 1));
}

c_fn static inline unsigned int constant_time_lt(unsigned int a, unsigned int b) {
  return constant_time_msb(a ^ ((a ^ b) | ((a - b) ^ b)));
}

c_fn static inline unsigned int constant_time_ge(unsigned int a, unsigned int b) {
  return ~constant_time_lt(a, b);
}

c_fn static inline unsigned int value_barrier(unsigned int a) {
  unsigned int r;
  __asm__("" : "=r"(r) : "0"(a));
  return r;
}

c_fn static inline uint32_t value_barrier_32(uint32_t a) {
  uint32_t r;
  __asm__("" : "=r"(r) : "0"(a));
  return r;
}

c_fn static inline unsigned int constant_time_select(unsigned int mask, unsigned int a, unsigned int b) {
  return (value_barrier(mask) & a) | (value_barrier(~mask) & b);
}

c_fn static inline int constant_time_select_int(unsigned int mask, int a, int b) {
  return (int)constant_time_select(mask, (unsigned int)(a), (unsigned int)(b));
}

c_fn static inline uint32_t constant_time_select_32(uint32_t mask, uint32_t a, uint32_t b) {
  return (value_barrier_32(mask) & a) | (value_barrier_32(~mask) & b);
}

c_fn static inline uint32_t constant_time_declassify_u32(uint32_t v) {
  ;
  return value_barrier_32(v);
}

c_struct ml_dsa_params_st {
  const char * alg;
  int evp_type;
  int tau;
  int bit_strength;
  int gamma1;
  int gamma2;
  size_t k;
  size_t l;
  int eta;
  int beta;
  int omega;
  int security_category;
  size_t sk_len;
  size_t pk_len;
  size_t sig_len;
};

c_typedef struct ml_dsa_params_st ML_DSA_PARAMS;

c_fwd struct ml_dsa_key_st;

c_typedef struct ml_dsa_key_st ML_DSA_KEY;

c_proto const uint8_t * ossl_ml_dsa_key_get_pub(const ML_DSA_KEY * key);

c_proto const uint8_t * ossl_ml_dsa_key_get_priv(const ML_DSA_KEY * key);

c_proto EVP_MD_CTX * ossl_ml_dsa_mu_init(const ML_DSA_KEY * key, int encode, const uint8_t * ctx, size_t ctx_len);

c_proto EVP_MD_CTX * ossl_ml_dsa_mu_init_int(EVP_MD * shake256_md, const uint8_t * tr, size_t tr_len, int encode, int prehash, const uint8_t * ctx, size_t ctx_len);

c_proto int ossl_ml_dsa_mu_update(EVP_MD_CTX * md_ctx, const uint8_t * msg, size_t msg_len);

c_proto int ossl_ml_dsa_mu_finalize(EVP_MD_CTX * md_ctx, uint8_t * mu, size_t mu_len);

c_fwd struct poly_st;

c_typedef struct poly_st POLY;

c_fwd struct vector_st;

c_typedef struct vector_st VECTOR;

c_fwd struct matrix_st;

c_typedef struct matrix_st MATRIX;

c_fwd struct ml_dsa_sig_st;

c_typedef struct ml_dsa_sig_st ML_DSA_SIG;

c_typedef_fn int ML_DSA_MATRIX_EXPAND_A_FN(EVP_MD_CTX *, const EVP_MD *, const uint8_t *, MATRIX *);

c_typedef_fn int ML_DSA_VECTOR_EXPAND_S_FN(EVP_MD_CTX *, const EVP_MD *, int, const uint8_t *, VECTOR *, VECTOR *);

c_typedef_fn void ML_DSA_VECTOR_EXPAND_MASK_FN(VECTOR *, const uint8_t *, uint32_t, uint32_t, EVP_MD_CTX *, const EVP_MD *);

c_struct ossl_ml_dsa_sample_ops_st {
  ML_DSA_MATRIX_EXPAND_A_FN * matrix_expand_A;
  ML_DSA_VECTOR_EXPAND_S_FN * vector_expand_S;
  ML_DSA_VECTOR_EXPAND_MASK_FN * vector_expand_mask;
};

c_typedef struct ossl_ml_dsa_sample_ops_st OSSL_ML_DSA_SAMPLE_OPS;

c_proto const OSSL_ML_DSA_SAMPLE_OPS * ossl_ml_dsa_sample_ops(void);

c_proto void ossl_ml_dsa_matrix_mult_vector(const MATRIX * matrix_kl, const VECTOR * vl, VECTOR * vk);

c_proto int ossl_ml_dsa_poly_sample_in_ball(POLY * out_c, const uint8_t * seed, int seed_len, EVP_MD_CTX * h_ctx, const EVP_MD * md, uint32_t tau);

c_proto void ossl_ml_dsa_poly_ntt(POLY * s);

c_proto void ossl_ml_dsa_poly_ntt_inverse(POLY * s);

c_proto void ossl_ml_dsa_poly_ntt_mult(const POLY * lhs, const POLY * rhs, POLY * out);

c_proto uint32_t ossl_ml_dsa_key_compress_high_bits(uint32_t r, uint32_t gamma2);

c_proto int32_t ossl_ml_dsa_key_compress_low_bits(uint32_t r, uint32_t gamma2);

c_proto int32_t ossl_ml_dsa_key_compress_make_hint(uint32_t ct0, uint32_t cs2, uint32_t gamma2, uint32_t w);

c_proto uint32_t ossl_ml_dsa_key_compress_use_hint(uint32_t hint, uint32_t r, uint32_t gamma2);

c_proto int ossl_ml_dsa_sig_encode(const ML_DSA_SIG * sig, const ML_DSA_PARAMS * params, uint8_t * out);

c_proto int ossl_ml_dsa_sig_decode(ML_DSA_SIG * sig, const uint8_t * in, size_t in_len, const ML_DSA_PARAMS * params);

c_proto int ossl_ml_dsa_w1_encode(const VECTOR * w1, uint32_t gamma2, uint8_t * out, size_t out_len);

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

c_pp "__attribute__((unused))"
c_fn static inline uint32_t abs_signed(uint32_t x) {
  uint32_t mask = 0U - (x >> 31);
  return constant_time_select_32(mask, 0U - x, x);
}

c_pp "__attribute__((unused))"
c_fn static inline uint32_t abs_mod_prime(uint32_t x) {
  uint32_t mask = x - ((8380417 - 1) / 2);
  mask = 0U - (mask >> 31);
  return constant_time_select_32(mask, x, 8380417 - x);
}

c_pp "__attribute__((unused))"
c_fn static inline uint32_t maximum(uint32_t x, uint32_t y) {
  uint32_t mask = x - y;
  mask = 0U - (mask >> 31);
  return constant_time_select_int(mask, y, x);
}

c_struct poly_st {
  uint32_t coeff[256];
};

c_pp "__attribute__((unused))"
c_fn static inline void poly_add(const POLY * lhs, const POLY * rhs, POLY * out) {
  int i;
  for (i = 0; i < 256; i++)
    out->coeff[i] = reduce_once(lhs->coeff[i] + rhs->coeff[i]);
}

c_pp "__attribute__((unused))"
c_fn static inline void poly_sub(const POLY * lhs, const POLY * rhs, POLY * out) {
  int i;
  for (i = 0; i < 256; i++)
    out->coeff[i] = mod_sub(lhs->coeff[i], rhs->coeff[i]);
}

c_pp "__attribute__((unused))"
c_fn static inline void poly_ntt(POLY * p) {
  ossl_ml_dsa_poly_ntt(p);
}

c_pp "__attribute__((unused))"
c_fn static inline int poly_sample_in_ball_ntt(POLY * out, const uint8_t * seed, int seed_len, EVP_MD_CTX * h_ctx, const EVP_MD * md, uint32_t tau) {
  if (!ossl_ml_dsa_poly_sample_in_ball(out, seed, seed_len, h_ctx, md, tau))
    return 0;
  poly_ntt(out);
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline void poly_scale_power2_round(POLY * in, POLY * out) {
  int i;
  for (i = 0; i < 256; i++)
    out->coeff[i] = (in->coeff[i] << 13);
}

c_pp "__attribute__((unused))"
c_fn static inline void poly_high_bits(const POLY * in, uint32_t gamma2, POLY * out) {
  int i;
  for (i = 0; i < 256; i++)
    out->coeff[i] = ossl_ml_dsa_key_compress_high_bits(in->coeff[i], gamma2);
}

c_pp "__attribute__((unused))"
c_fn static inline void poly_low_bits(const POLY * in, uint32_t gamma2, POLY * out) {
  int i;
  for (i = 0; i < 256; i++)
    out->coeff[i] = ossl_ml_dsa_key_compress_low_bits(in->coeff[i], gamma2);
}

c_pp "__attribute__((unused))"
c_fn static inline void poly_make_hint(const POLY * ct0, const POLY * cs2, const POLY * w, uint32_t gamma2, POLY * out) {
  int i;
  for (i = 0; i < 256; i++)
    out->coeff[i] = ossl_ml_dsa_key_compress_make_hint(ct0->coeff[i], cs2->coeff[i], gamma2, w->coeff[i]);
}

c_pp "__attribute__((unused))"
c_fn static inline void poly_use_hint(const POLY * h, const POLY * r, uint32_t gamma2, POLY * out) {
  int i;
  for (i = 0; i < 256; i++)
    out->coeff[i] = ossl_ml_dsa_key_compress_use_hint(h->coeff[i], r->coeff[i], gamma2);
}

c_pp "__attribute__((unused))"
c_fn static inline void poly_max(const POLY * p, uint32_t * mx) {
  int i;
  for (i = 0; i < 256; i++) {
    uint32_t c = p->coeff[i];
    uint32_t abs = abs_mod_prime(c);
    *mx = maximum(*mx, abs);
  }
}

c_pp "__attribute__((unused))"
c_fn static inline void poly_max_signed(const POLY * p, uint32_t * mx) {
  int i;
  for (i = 0; i < 256; i++) {
    uint32_t c = p->coeff[i];
    uint32_t abs = abs_signed(c);
    *mx = maximum(*mx, abs);
  }
}

c_struct vector_st {
  POLY * poly;
  size_t num_poly;
};

c_pp "__attribute__((unused))"
c_fn static inline void vector_init(VECTOR * v, POLY * polys, size_t num_polys) {
  v->poly = polys;
  v->num_poly = num_polys;
}

c_pp "__attribute__((unused))"
c_fn static inline void vector_copy(VECTOR * dst, const VECTOR * src) {
  ((void)(0));
  memcpy(dst->poly, src->poly, src->num_poly * (sizeof((src->poly[0]))));
}

c_pp "__attribute__((unused))"
c_fn static inline void vector_add(const VECTOR * lhs, const VECTOR * rhs, VECTOR * out) {
  size_t i;
  for (i = 0; i < lhs->num_poly; i++)
    poly_add(lhs->poly + i, rhs->poly + i, out->poly + i);
}

c_pp "__attribute__((unused))"
c_fn static inline void vector_sub(const VECTOR * lhs, const VECTOR * rhs, VECTOR * out) {
  size_t i;
  for (i = 0; i < lhs->num_poly; i++)
    poly_sub(lhs->poly + i, rhs->poly + i, out->poly + i);
}

c_pp "__attribute__((unused))"
c_fn static inline void vector_ntt(VECTOR * va) {
  size_t i;
  for (i = 0; i < va->num_poly; i++)
    ossl_ml_dsa_poly_ntt(va->poly + i);
}

c_pp "__attribute__((unused))"
c_fn static inline void vector_ntt_inverse(VECTOR * va) {
  size_t i;
  for (i = 0; i < va->num_poly; i++)
    ossl_ml_dsa_poly_ntt_inverse(va->poly + i);
}

c_pp "__attribute__((unused))"
c_fn static inline void vector_mult_scalar(const VECTOR * lhs, const POLY * rhs, VECTOR * out) {
  size_t i;
  for (i = 0; i < lhs->num_poly; i++)
    ossl_ml_dsa_poly_ntt_mult(lhs->poly + i, rhs, out->poly + i);
}

c_pp "__attribute__((unused))"
c_fn static inline void vector_scale_power2_round_ntt(const VECTOR * in, VECTOR * out) {
  size_t i;
  for (i = 0; i < in->num_poly; i++)
    poly_scale_power2_round(in->poly + i, out->poly + i);
  vector_ntt(out);
}

c_pp "__attribute__((unused))"
c_fn static inline void vector_high_bits(const VECTOR * in, uint32_t gamma2, VECTOR * out) {
  size_t i;
  for (i = 0; i < out->num_poly; i++)
    poly_high_bits(in->poly + i, gamma2, out->poly + i);
}

c_pp "__attribute__((unused))"
c_fn static inline void vector_low_bits(const VECTOR * in, uint32_t gamma2, VECTOR * out) {
  size_t i;
  for (i = 0; i < out->num_poly; i++)
    poly_low_bits(in->poly + i, gamma2, out->poly + i);
}

c_pp "__attribute__((unused))"
c_fn static inline uint32_t vector_max(const VECTOR * v) {
  size_t i;
  uint32_t mx = 0;
  for (i = 0; i < v->num_poly; i++)
    poly_max(v->poly + i, &mx);
  return mx;
}

c_pp "__attribute__((unused))"
c_fn static inline uint32_t vector_max_signed(const VECTOR * v) {
  size_t i;
  uint32_t mx = 0;
  for (i = 0; i < v->num_poly; i++)
    poly_max_signed(v->poly + i, &mx);
  return mx;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t vector_count_ones(const VECTOR * v) {
  int j;
  size_t i;
  size_t count = 0;
  for (i = 0; i < v->num_poly; i++)
    for (j = 0; j < 256; j++)
      count += v->poly[i].coeff[j];
  return count;
}

c_pp "__attribute__((unused))"
c_fn static inline void vector_make_hint(const VECTOR * ct0, const VECTOR * cs2, const VECTOR * w, uint32_t gamma2, VECTOR * out) {
  size_t i;
  for (i = 0; i < out->num_poly; i++)
    poly_make_hint(ct0->poly + i, cs2->poly + i, w->poly + i, gamma2, out->poly + i);
}

c_pp "__attribute__((unused))"
c_fn static inline void vector_use_hint(const VECTOR * h, const VECTOR * r, uint32_t gamma2, VECTOR * out) {
  size_t i;
  for (i = 0; i < out->num_poly; i++)
    poly_use_hint(h->poly + i, r->poly + i, gamma2, out->poly + i);
}

c_struct ml_dsa_key_st {
  OSSL_LIB_CTX * libctx;
  const ML_DSA_PARAMS * params;
  EVP_MD * shake128_md;
  EVP_MD * shake256_md;
  uint8_t rho[32];
  uint8_t tr[64];
  uint8_t K[32];
  uint8_t * pub_encoding;
  uint8_t * priv_encoding;
  uint8_t * seed;
  int prov_flags;
  VECTOR t1;
  VECTOR t0;
  VECTOR s2;
  VECTOR s1;
};

c_struct matrix_st {
  POLY * m_poly;
  size_t k;
  size_t l;
};

c_pp "__attribute__((unused))"
c_fn static inline void matrix_init(MATRIX * m, POLY * polys, size_t k, size_t l) {
  m->k = k;
  m->l = l;
  m->m_poly = polys;
}

c_pp "__attribute__((unused))"
c_fn static inline void matrix_mult_vector(const MATRIX * a, const VECTOR * s, VECTOR * t) {
  ossl_ml_dsa_matrix_mult_vector(a, s, t);
}

c_struct ml_dsa_sig_st {
  VECTOR z;
  VECTOR hint;
  uint8_t * c_tilde;
  size_t c_tilde_len;
};

c_pp "__attribute__((unused))"
c_fn static inline int shake_xof_2(EVP_MD_CTX * ctx, const EVP_MD * md, const uint8_t * in1, size_t in1_len, const uint8_t * in2, size_t in2_len, uint8_t * out, size_t out_len) {
  return EVP_DigestInit_ex2(ctx, md, ((void *)0)) && EVP_DigestUpdate(ctx, in1, in1_len) && EVP_DigestUpdate(ctx, in2, in2_len) && EVP_DigestSqueeze(ctx, out, out_len);
}

c_pp "__attribute__((unused))"
c_fn static inline int shake_xof_3(EVP_MD_CTX * ctx, const EVP_MD * md, const uint8_t * in1, size_t in1_len, const uint8_t * in2, size_t in2_len, const uint8_t * in3, size_t in3_len, uint8_t * out, size_t out_len) {
  return EVP_DigestInit_ex2(ctx, md, ((void *)0)) && EVP_DigestUpdate(ctx, in1, in1_len) && EVP_DigestUpdate(ctx, in2, in2_len) && EVP_DigestUpdate(ctx, in3, in3_len) && EVP_DigestSqueeze(ctx, out, out_len);
}

c_fn static void signature_init(ML_DSA_SIG * sig, POLY * hint, uint32_t k, POLY * z, uint32_t l, uint8_t * c_tilde, size_t c_tilde_len) {
  vector_init(&sig->z, z, l);
  vector_init(&sig->hint, hint, k);
  sig->c_tilde = c_tilde;
  sig->c_tilde_len = c_tilde_len;
}

c_fn EVP_MD_CTX * ossl_ml_dsa_mu_init_int(EVP_MD * shake256_md, const uint8_t * tr, size_t tr_len, int encode, int prehash, const uint8_t * ctx, size_t ctx_len) {
  EVP_MD_CTX * md_ctx;
  uint8_t itb[2];
  md_ctx = EVP_MD_CTX_new();
  if (md_ctx == ((void *)0))
    return ((void *)0);
  if (!EVP_DigestInit_ex2(md_ctx, shake256_md, ((void *)0)))
    goto err;
  if (!EVP_DigestUpdate(md_ctx, tr, tr_len))
    goto err;
  if (encode) {
    if (ctx_len > 255)
      goto err;
    itb[0] = prehash ? 1 : 0;
    itb[1] = (uint8_t)ctx_len;
    if (!EVP_DigestUpdate(md_ctx, itb, 2))
      goto err;
    if (!EVP_DigestUpdate(md_ctx, ctx, ctx_len))
      goto err;
  }
  return md_ctx;
  err:
  EVP_MD_CTX_free(md_ctx);
  return ((void *)0);
}

c_fn EVP_MD_CTX * ossl_ml_dsa_mu_init(const ML_DSA_KEY * key, int encode, const uint8_t * ctx, size_t ctx_len) {
  if (key == ((void *)0))
    return ((void *)0);
  return ossl_ml_dsa_mu_init_int(key->shake256_md, key->tr, (sizeof((key->tr))), encode, 0, ctx, ctx_len);
}

c_fn int ossl_ml_dsa_mu_update(EVP_MD_CTX * md_ctx, const uint8_t * msg, size_t msg_len) {
  return EVP_DigestUpdate(md_ctx, msg, msg_len);
}

c_fn int ossl_ml_dsa_mu_finalize(EVP_MD_CTX * md_ctx, uint8_t * mu, size_t mu_len) {
  if (!__builtin_expect(!!((mu_len == 64) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/ml_dsa/ml_dsa_sign.c", 142, __func__), ERR_set_error)((57), (142), ((void *)0));
    return 0;
  }
  return EVP_DigestSqueeze(md_ctx, mu, mu_len);
}

c_fn static int ml_dsa_sign_internal(const ML_DSA_KEY * priv, const uint8_t * mu, size_t mu_len, const uint8_t * rnd, size_t rnd_len, uint8_t * out_sig) {
  int ret = 0;
  const OSSL_ML_DSA_SAMPLE_OPS * sample_ops = ossl_ml_dsa_sample_ops();
  const ML_DSA_PARAMS * params = priv->params;
  EVP_MD_CTX * md_ctx = ((void *)0);
  uint32_t k = (uint32_t)params->k;
  uint32_t l = (uint32_t)params->l;
  uint32_t gamma1 = params->gamma1;
  uint32_t gamma2 = params->gamma2;
  uint8_t * alloc = ((void *)0);
  uint8_t * w1_encoded = ((void *)0);
  void * alloc_freeptr = ((void *)0);
  size_t alloc_len;
  size_t w1_encoded_len;
  size_t num_polys_sig_k = 2 * k;
  size_t num_polys_k = 5 * k;
  size_t num_polys_l = 3 * l;
  size_t num_polys_k_by_l = k * l;
  size_t poly_count;
  POLY * p;
  POLY * c_ntt;
  VECTOR s1_ntt;
  VECTOR s2_ntt;
  VECTOR t0_ntt;
  VECTOR w;
  VECTOR w1;
  VECTOR cs1;
  VECTOR cs2;
  VECTOR y;
  MATRIX a_ntt;
  ML_DSA_SIG sig;
  uint8_t rho_prime[64];
  uint8_t c_tilde[64];
  size_t c_tilde_len = params->bit_strength >> 2;
  size_t kappa;
  if (mu_len != 64) {
    (ERR_new(), ERR_set_debug("crypto/ml_dsa/ml_dsa_sign.c", 190, __func__), ERR_set_error)((57), (142), ((void *)0));
    return 0;
  }
  w1_encoded_len = k * (gamma2 == ((8380417 - 1) / 88) ? 192 : 128);
  w1_encoded = CRYPTO_malloc(w1_encoded_len, "crypto/ml_dsa/ml_dsa_sign.c", 196);
  if (w1_encoded == ((void *)0))
    return 0;
  poly_count = 1 + num_polys_k + num_polys_l + num_polys_k_by_l + num_polys_sig_k;
  alloc_len = (sizeof((*p))) * poly_count;
  alloc = CRYPTO_aligned_alloc(alloc_len, 16, &alloc_freeptr, "crypto/ml_dsa/ml_dsa_sign.c", 203);
  if (alloc == ((void *)0))
    goto err;
  md_ctx = EVP_MD_CTX_new();
  if (md_ctx == ((void *)0))
    goto err;
  p = (POLY *)alloc;
  c_ntt = p++;
  matrix_init(&a_ntt, p, k, l);
  p += num_polys_k_by_l;
  vector_init(&s2_ntt, p, k);
  vector_init(&t0_ntt, s2_ntt.poly + k, k);
  vector_init(&w, t0_ntt.poly + k, k);
  vector_init(&w1, w.poly + k, k);
  vector_init(&cs2, w1.poly + k, k);
  p += num_polys_k;
  vector_init(&s1_ntt, p, l);
  vector_init(&y, p + l, l);
  vector_init(&cs1, p + 2 * l, l);
  p += num_polys_l;
  signature_init(&sig, p, k, p + k, l, c_tilde, c_tilde_len);
  ;
  ;
  ;
  ;
  ;
  ;
  ;
  if (!sample_ops->matrix_expand_A(md_ctx, priv->shake128_md, priv->rho, &a_ntt))
    goto err;
  if (!shake_xof_3(md_ctx, priv->shake256_md, priv->K, (sizeof((priv->K))), rnd, rnd_len, mu, mu_len, rho_prime, (sizeof((rho_prime)))))
    goto err;
  vector_copy(&s1_ntt, &priv->s1);
  vector_ntt(&s1_ntt);
  vector_copy(&s2_ntt, &priv->s2);
  vector_ntt(&s2_ntt);
  vector_copy(&t0_ntt, &priv->t0);
  vector_ntt(&t0_ntt);
  for (kappa = 0; ; kappa += l) {
    VECTOR * y_ntt = &cs1;
    VECTOR * r0 = &w1;
    VECTOR * ct0 = &w1;
    uint32_t z_max;
    uint32_t r0_max;
    uint32_t ct0_max;
    uint32_t h_ones;
    sample_ops->vector_expand_mask(&y, rho_prime, (uint32_t)kappa, gamma1, md_ctx, priv->shake256_md);
    vector_copy(y_ntt, &y);
    vector_ntt(y_ntt);
    matrix_mult_vector(&a_ntt, y_ntt, &w);
    vector_ntt_inverse(&w);
    vector_high_bits(&w, gamma2, &w1);
    ossl_ml_dsa_w1_encode(&w1, gamma2, w1_encoded, w1_encoded_len);
    if (!shake_xof_2(md_ctx, priv->shake256_md, mu, mu_len, w1_encoded, w1_encoded_len, c_tilde, c_tilde_len))
      break;
    if (!poly_sample_in_ball_ntt(c_ntt, c_tilde, (int)c_tilde_len, md_ctx, priv->shake256_md, params->tau))
      break;
    vector_mult_scalar(&s1_ntt, c_ntt, &cs1);
    vector_ntt_inverse(&cs1);
    vector_mult_scalar(&s2_ntt, c_ntt, &cs2);
    vector_ntt_inverse(&cs2);
    vector_add(&y, &cs1, &sig.z);
    vector_sub(&w, &cs2, r0);
    vector_low_bits(r0, gamma2, r0);
    z_max = vector_max(&sig.z);
    r0_max = vector_max_signed(r0);
    if (constant_time_declassify_u32(constant_time_ge(z_max, gamma1 - params->beta) | constant_time_ge(r0_max, gamma2 - params->beta)))
      continue;
    vector_mult_scalar(&t0_ntt, c_ntt, ct0);
    vector_ntt_inverse(ct0);
    vector_make_hint(ct0, &cs2, &w, gamma2, &sig.hint);
    ct0_max = vector_max(ct0);
    h_ones = (uint32_t)vector_count_ones(&sig.hint);
    if (constant_time_declassify_u32(constant_time_ge(ct0_max, gamma2) | constant_time_lt(params->omega, h_ones)))
      continue;
    ;
    ;
    ;
    ;
    ;
    ret = ossl_ml_dsa_sig_encode(&sig, params, out_sig);
    break;
  }
  err:
  EVP_MD_CTX_free(md_ctx);
  if (alloc_freeptr != ((void *)0)) {
    if (alloc != ((void *)0))
      OPENSSL_cleanse(alloc, alloc_len);
    CRYPTO_free(alloc_freeptr, "crypto/ml_dsa/ml_dsa_sign.c", 358);
  }
  if (w1_encoded != ((void *)0))
    CRYPTO_clear_free(w1_encoded, w1_encoded_len, "crypto/ml_dsa/ml_dsa_sign.c", 361);
  OPENSSL_cleanse(rho_prime, (sizeof((rho_prime))));
  OPENSSL_cleanse(c_tilde, (sizeof((c_tilde))));
  ;
  ;
  ;
  ;
  ;
  ;
  ;
  return ret;
}

c_fn static int ml_dsa_verify_internal(const ML_DSA_KEY * pub, const uint8_t * mu, size_t mu_len, const uint8_t * sig_enc, size_t sig_enc_len) {
  int ret = 0;
  const OSSL_ML_DSA_SAMPLE_OPS * sample_ops = ossl_ml_dsa_sample_ops();
  uint8_t * alloc = ((void *)0);
  uint8_t * w1_encoded = ((void *)0);
  void * alloc_freeptr = ((void *)0);
  POLY * p;
  POLY * c_ntt;
  MATRIX a_ntt;
  VECTOR az_ntt;
  VECTOR ct1_ntt;
  VECTOR * z_ntt;
  VECTOR * w1;
  VECTOR * w_approx;
  ML_DSA_SIG sig;
  const ML_DSA_PARAMS * params = pub->params;
  uint32_t k = (uint32_t)pub->params->k;
  uint32_t l = (uint32_t)pub->params->l;
  uint32_t gamma2 = params->gamma2;
  size_t w1_encoded_len;
  size_t num_polys_sig = k + l;
  size_t num_polys_k = 2 * k;
  size_t num_polys_l = 1 * l;
  size_t num_polys_k_by_l = k * l;
  size_t poly_count;
  size_t alloc_len;
  uint8_t c_tilde[64];
  uint8_t c_tilde_sig[64];
  EVP_MD_CTX * md_ctx = ((void *)0);
  size_t c_tilde_len = params->bit_strength >> 2;
  uint32_t z_max;
  if (mu_len != 64 || sig_enc_len != params->sig_len) {
    (ERR_new(), ERR_set_debug("crypto/ml_dsa/ml_dsa_sign.c", 422, __func__), ERR_set_error)((57), (142), ((void *)0));
    return 0;
  }
  w1_encoded_len = k * (gamma2 == ((8380417 - 1) / 88) ? 192 : 128);
  w1_encoded = CRYPTO_malloc(w1_encoded_len, "crypto/ml_dsa/ml_dsa_sign.c", 428);
  if (w1_encoded == ((void *)0))
    return 0;
  poly_count = 1 + num_polys_k + num_polys_l + num_polys_k_by_l + num_polys_sig;
  alloc_len = (sizeof((*p))) * poly_count;
  alloc = CRYPTO_aligned_alloc(alloc_len, 16, &alloc_freeptr, "crypto/ml_dsa/ml_dsa_sign.c", 435);
  if (alloc == ((void *)0))
    goto err;
  md_ctx = EVP_MD_CTX_new();
  if (md_ctx == ((void *)0))
    goto err;
  p = (POLY *)alloc;
  c_ntt = p++;
  matrix_init(&a_ntt, p, k, l);
  p += num_polys_k_by_l;
  signature_init(&sig, p, k, p + k, l, c_tilde_sig, c_tilde_len);
  p += num_polys_sig;
  vector_init(&az_ntt, p, k);
  vector_init(&ct1_ntt, p + k, k);
  if (!ossl_ml_dsa_sig_decode(&sig, sig_enc, sig_enc_len, pub->params) || !sample_ops->matrix_expand_A(md_ctx, pub->shake128_md, pub->rho, &a_ntt))
    goto err;
  if (!poly_sample_in_ball_ntt(c_ntt, c_tilde_sig, (int)c_tilde_len, md_ctx, pub->shake256_md, params->tau))
    goto err;
  vector_scale_power2_round_ntt(&pub->t1, &ct1_ntt);
  vector_mult_scalar(&ct1_ntt, c_ntt, &ct1_ntt);
  z_max = vector_max(&sig.z);
  z_ntt = &sig.z;
  vector_ntt(z_ntt);
  matrix_mult_vector(&a_ntt, z_ntt, &az_ntt);
  w_approx = &az_ntt;
  vector_sub(&az_ntt, &ct1_ntt, w_approx);
  vector_ntt_inverse(w_approx);
  w1 = w_approx;
  vector_use_hint(&sig.hint, w_approx, gamma2, w1);
  ossl_ml_dsa_w1_encode(w1, gamma2, w1_encoded, w1_encoded_len);
  if (!shake_xof_3(md_ctx, pub->shake256_md, mu, mu_len, w1_encoded, w1_encoded_len, ((void *)0), 0, c_tilde, c_tilde_len))
    goto err;
  ret = (z_max < (uint32_t)(params->gamma1 - params->beta)) && memcmp(c_tilde, sig.c_tilde, c_tilde_len) == 0;
  err:
  if (alloc_freeptr != ((void *)0))
    CRYPTO_free(alloc_freeptr, "crypto/ml_dsa/ml_dsa_sign.c", 490);
  CRYPTO_free(w1_encoded, "crypto/ml_dsa/ml_dsa_sign.c", 491);
  EVP_MD_CTX_free(md_ctx);
  return ret;
}

c_fn int ossl_ml_dsa_sign(const ML_DSA_KEY * priv, int msg_is_mu, const uint8_t * msg, size_t msg_len, const uint8_t * context, size_t context_len, const uint8_t * rand, size_t rand_len, int encode, unsigned char * sig, size_t * sig_len, size_t sig_size) {
  EVP_MD_CTX * md_ctx = ((void *)0);
  uint8_t mu[64];
  const uint8_t * mu_ptr = mu;
  size_t mu_len = (sizeof((mu)));
  int ret = 0;
  if (ossl_ml_dsa_key_get_priv(priv) == ((void *)0))
    return 0;
  if (sig_len != ((void *)0))
    *sig_len = priv->params->sig_len;
  if (sig == ((void *)0))
    return (sig_len != ((void *)0)) ? 1 : 0;
  if (sig_size < priv->params->sig_len)
    return 0;
  if (msg_is_mu) {
    mu_ptr = msg;
    mu_len = msg_len;
  } else {
    md_ctx = ossl_ml_dsa_mu_init(priv, encode, context, context_len);
    if (md_ctx == ((void *)0))
      return 0;
    if (!ossl_ml_dsa_mu_update(md_ctx, msg, msg_len))
      goto err;
    if (!ossl_ml_dsa_mu_finalize(md_ctx, mu, mu_len))
      goto err;
  }
  ret = ml_dsa_sign_internal(priv, mu_ptr, mu_len, rand, rand_len, sig);
  err:
  EVP_MD_CTX_free(md_ctx);
  OPENSSL_cleanse(mu, (sizeof((mu))));
  return ret;
}

c_fn int ossl_ml_dsa_verify(const ML_DSA_KEY * pub, int msg_is_mu, const uint8_t * msg, size_t msg_len, const uint8_t * context, size_t context_len, int encode, const uint8_t * sig, size_t sig_len) {
  EVP_MD_CTX * md_ctx = ((void *)0);
  uint8_t mu[64];
  const uint8_t * mu_ptr = mu;
  size_t mu_len = (sizeof((mu)));
  int ret = 0;
  if (ossl_ml_dsa_key_get_pub(pub) == ((void *)0))
    return 0;
  if (msg_is_mu) {
    mu_ptr = msg;
    mu_len = msg_len;
  } else {
    md_ctx = ossl_ml_dsa_mu_init(pub, encode, context, context_len);
    if (md_ctx == ((void *)0))
      return 0;
    if (!ossl_ml_dsa_mu_update(md_ctx, msg, msg_len))
      goto err;
    if (!ossl_ml_dsa_mu_finalize(md_ctx, mu, mu_len))
      goto err;
  }
  ret = ml_dsa_verify_internal(pub, mu_ptr, mu_len, sig, sig_len);
  err:
  EVP_MD_CTX_free(md_ctx);
  OPENSSL_cleanse(mu, (sizeof((mu))));
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoMlDsa.MlDsaSign
