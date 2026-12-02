import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoMlDsa.MlDsaKey

open C99

c_tu_begin sourceTU "crypto/ml_dsa/ml_dsa_key.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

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

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_malloc_array(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc_array(size_t num, size_t size, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "void * CRYPTO_secure_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_secure_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_secure_malloc_array(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_secure_malloc_array(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_secure_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_secure_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int CRYPTO_memcmp(const void * in_a, const void * in_b, size_t len);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestInit_ex2(EVP_MD_CTX * ctx, const EVP_MD * type, const OSSL_PARAM * params);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestSqueeze(EVP_MD_CTX * ctx, unsigned char * out, size_t outlen);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto int EVP_MD_up_ref(EVP_MD * md);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto int RAND_priv_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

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

c_proto const ML_DSA_PARAMS * ossl_ml_dsa_params_get(int evp_type);

c_proto void ossl_ml_dsa_key_reset(ML_DSA_KEY * key);

c_proto int ossl_ml_dsa_key_fetch_digests(ML_DSA_KEY * key, const char * propq);

c_proto int ossl_ml_dsa_key_pub_alloc(ML_DSA_KEY * key);

c_proto int ossl_ml_dsa_key_priv_alloc(ML_DSA_KEY * key);

c_proto void ossl_ml_dsa_key_free(ML_DSA_KEY * key);

c_proto const uint8_t * ossl_ml_dsa_key_get_pub(const ML_DSA_KEY * key);

c_proto const uint8_t * ossl_ml_dsa_key_get_priv(const ML_DSA_KEY * key);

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

c_proto const OSSL_ML_DSA_SAMPLE_OPS * ossl_ml_dsa_sample_ops(void);

c_proto void ossl_ml_dsa_matrix_mult_vector(const MATRIX * matrix_kl, const VECTOR * vl, VECTOR * vk);

c_proto void ossl_ml_dsa_poly_ntt(POLY * s);

c_proto void ossl_ml_dsa_poly_ntt_inverse(POLY * s);

c_proto void ossl_ml_dsa_key_compress_power2_round(uint32_t r, uint32_t * r1, uint32_t * r0);

c_proto int ossl_ml_dsa_pk_encode(ML_DSA_KEY * key);

c_proto int ossl_ml_dsa_sk_encode(ML_DSA_KEY * key);

c_pp "__attribute__((unused))"
c_fn static inline uint32_t reduce_once(uint32_t x) {
  const uint32_t subtracted = x - 8380417;
  uint32_t mask = (0U - (subtracted >> 31));
  return (mask & x) | (~mask & subtracted);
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
c_fn static inline int poly_equal(const POLY * a, const POLY * b) {
  return CRYPTO_memcmp(a, b, (sizeof((*a)))) == 0;
}

c_pp "__attribute__((unused))"
c_fn static inline void poly_power2_round(const POLY * t, POLY * t1, POLY * t0) {
  int i;
  for (i = 0; i < 256; i++)
    ossl_ml_dsa_key_compress_power2_round(t->coeff[i], t1->coeff + i, t0->coeff + i);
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
c_fn static inline int vector_alloc(VECTOR * v, size_t num_polys) {
  v->poly = CRYPTO_malloc_array(num_polys, (sizeof(POLY)), "crypto/ml_dsa/ml_dsa_vector.h", 123);
  if (v->poly == ((void *)0))
    return 0;
  v->num_poly = num_polys;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int vector_secure_alloc(VECTOR * v, size_t num_polys) {
  v->poly = CRYPTO_secure_malloc_array(num_polys, (sizeof(POLY)), "crypto/ml_dsa/ml_dsa_vector.h", 132);
  if (v->poly == ((void *)0))
    return 0;
  v->num_poly = num_polys;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline void vector_free(VECTOR * v) {
  CRYPTO_free(v->poly, "crypto/ml_dsa/ml_dsa_vector.h", 141);
  v->poly = ((void *)0);
  v->num_poly = 0;
}

c_pp "__attribute__((unused))"
c_fn static inline void vector_secure_free(VECTOR * v, size_t rank) {
  CRYPTO_secure_clear_free(v->poly, rank * (sizeof(POLY)), "crypto/ml_dsa/ml_dsa_vector.h", 148);
  v->poly = ((void *)0);
  v->num_poly = 0;
}

c_pp "__attribute__((unused))"
c_fn static inline void vector_zero(VECTOR * va) {
  if (va->poly != ((void *)0))
    memset(va->poly, 0, va->num_poly * (sizeof((va->poly[0]))));
}

c_pp "__attribute__((unused))"
c_fn static inline void vector_copy(VECTOR * dst, const VECTOR * src) {
  ((void)(0));
  memcpy(dst->poly, src->poly, src->num_poly * (sizeof((src->poly[0]))));
}

c_pp "__attribute__((unused))"
c_fn static inline int vector_equal(const VECTOR * a, const VECTOR * b) {
  size_t i;
  if (a->num_poly != b->num_poly)
    return 0;
  for (i = 0; i < a->num_poly; ++i) {
    if (!poly_equal(a->poly + i, b->poly + i))
      return 0;
  }
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline void vector_add(const VECTOR * lhs, const VECTOR * rhs, VECTOR * out) {
  size_t i;
  for (i = 0; i < lhs->num_poly; i++)
    poly_add(lhs->poly + i, rhs->poly + i, out->poly + i);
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
c_fn static inline void vector_power2_round(const VECTOR * t, VECTOR * t1, VECTOR * t0) {
  size_t i;
  for (i = 0; i < t->num_poly; i++)
    poly_power2_round(t->poly + i, t1->poly + i, t0->poly + i);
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

c_pp "__attribute__((unused))"
c_fn static inline int shake_xof(EVP_MD_CTX * ctx, const EVP_MD * md, const uint8_t * in, size_t in_len, uint8_t * out, size_t out_len) {
  return (EVP_DigestInit_ex2(ctx, md, ((void *)0)) == 1 && EVP_DigestUpdate(ctx, in, in_len) == 1 && EVP_DigestSqueeze(ctx, out, out_len) == 1);
}

c_fn const ML_DSA_PARAMS * ossl_ml_dsa_key_params(const ML_DSA_KEY * key) {
  return key->params;
}

c_fn const uint8_t * ossl_ml_dsa_key_get_seed(const ML_DSA_KEY * key) {
  return key->seed;
}

c_fn int ossl_ml_dsa_key_get_prov_flags(const ML_DSA_KEY * key) {
  return key->prov_flags;
}

c_fn int ossl_ml_dsa_set_prekey(ML_DSA_KEY * key, int flags_set, int flags_clr, const uint8_t * seed, size_t seed_len, const uint8_t * sk, size_t sk_len) {
  int ret = 0;
  if (key == ((void *)0) || key->pub_encoding != ((void *)0) || key->priv_encoding != ((void *)0) || (sk != ((void *)0) && sk_len != key->params->sk_len) || (seed != ((void *)0) && seed_len != 32) || key->seed != ((void *)0))
    return 0;
  if (sk != ((void *)0)) {
    key->priv_encoding = CRYPTO_secure_malloc(sk_len, "crypto/ml_dsa/ml_dsa_key.c", 52);
    if (key->priv_encoding == ((void *)0))
      goto end;
    memcpy(key->priv_encoding, sk, sk_len);
  }
  if (seed != ((void *)0)) {
    if ((key->seed = CRYPTO_secure_malloc(seed_len, "crypto/ml_dsa/ml_dsa_key.c", 59)) == ((void *)0))
      goto end;
    memcpy(key->seed, seed, seed_len);
  }
  key->prov_flags |= flags_set;
  key->prov_flags &= ~flags_clr;
  ret = 1;
  end:
  if (!ret) {
    CRYPTO_secure_clear_free(key->priv_encoding, sk_len, "crypto/ml_dsa/ml_dsa_key.c", 69);
    CRYPTO_secure_clear_free(key->seed, seed_len, "crypto/ml_dsa/ml_dsa_key.c", 70);
    key->priv_encoding = key->seed = ((void *)0);
  }
  return ret;
}

c_fn int ossl_ml_dsa_key_fetch_digests(ML_DSA_KEY * key, const char * propq) {
  EVP_MD_free(key->shake128_md);
  EVP_MD_free(key->shake256_md);
  key->shake128_md = EVP_MD_fetch(key->libctx, "SHAKE-128", propq);
  key->shake256_md = EVP_MD_fetch(key->libctx, "SHAKE-256", propq);
  return (key->shake128_md != ((void *)0) && key->shake256_md != ((void *)0));
}

c_fn ML_DSA_KEY * ossl_ml_dsa_key_new(OSSL_LIB_CTX * libctx, const char * propq, int evp_type) {
  ML_DSA_KEY * ret;
  const ML_DSA_PARAMS * params = ossl_ml_dsa_params_get(evp_type);
  if (params == ((void *)0))
    return ((void *)0);
  ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/ml_dsa/ml_dsa_key.c", 107);
  if (ret != ((void *)0)) {
    ret->libctx = libctx;
    ret->params = params;
    ret->prov_flags = ((1 << 0) | (1 << 1));
    if (!ossl_ml_dsa_key_fetch_digests(ret, propq))
      goto err;
  }
  return ret;
  err:
  ossl_ml_dsa_key_free(ret);
  return ((void *)0);
}

c_fn int ossl_ml_dsa_key_pub_alloc(ML_DSA_KEY * key) {
  if (key->t1.poly != ((void *)0))
    return 0;
  return vector_alloc(&key->t1, key->params->k);
}

c_fn int ossl_ml_dsa_key_priv_alloc(ML_DSA_KEY * key) {
  size_t k = key->params->k;
  size_t l = key->params->l;
  POLY * poly;
  if (key->s1.poly != ((void *)0))
    return 0;
  if (!vector_secure_alloc(&key->s1, l + 2 * k))
    return 0;
  poly = key->s1.poly;
  key->s1.num_poly = l;
  vector_init(&key->s2, poly + l, k);
  vector_init(&key->t0, poly + l + k, k);
  return 1;
}

c_fn void ossl_ml_dsa_key_free(ML_DSA_KEY * key) {
  if (key == ((void *)0))
    return;
  EVP_MD_free(key->shake128_md);
  EVP_MD_free(key->shake256_md);
  ossl_ml_dsa_key_reset(key);
  CRYPTO_free(key, "crypto/ml_dsa/ml_dsa_key.c", 156);
}

c_fn void ossl_ml_dsa_key_reset(ML_DSA_KEY * key) {
  if (key->s1.poly != ((void *)0)) {
    const ML_DSA_PARAMS * params = key->params;
    size_t k = params->k;
    size_t l = params->l;
    vector_secure_free(&key->s1, l + 2 * k);
    vector_init(&key->s2, ((void *)0), 0);
    vector_init(&key->t0, ((void *)0), 0);
  }
  vector_free(&key->t1);
  OPENSSL_cleanse(key->K, (sizeof((key->K))));
  CRYPTO_free(key->pub_encoding, "crypto/ml_dsa/ml_dsa_key.c", 179);
  key->pub_encoding = ((void *)0);
  if (key->priv_encoding != ((void *)0))
    CRYPTO_secure_clear_free(key->priv_encoding, key->params->sk_len, "crypto/ml_dsa/ml_dsa_key.c", 182);
  key->priv_encoding = ((void *)0);
  if (key->seed != ((void *)0))
    CRYPTO_secure_clear_free(key->seed, 32, "crypto/ml_dsa/ml_dsa_key.c", 185);
  key->seed = ((void *)0);
}

c_fn ML_DSA_KEY * ossl_ml_dsa_key_dup(const ML_DSA_KEY * src, int selection) {
  ML_DSA_KEY * ret = ((void *)0);
  if (src == ((void *)0))
    return ((void *)0);
  if (src->pub_encoding == ((void *)0) && (src->priv_encoding != ((void *)0) || src->seed != ((void *)0)))
    return ((void *)0);
  ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/ml_dsa/ml_dsa_key.c", 209);
  if (ret != ((void *)0)) {
    ret->libctx = src->libctx;
    ret->params = src->params;
    ret->prov_flags = src->prov_flags;
    if ((selection & (1 | 2)) != 0) {
      if (src->pub_encoding != ((void *)0)) {
        memcpy(ret->rho, src->rho, (sizeof((src->rho))));
        memcpy(ret->tr, src->tr, (sizeof((src->tr))));
        if (src->t1.poly != ((void *)0)) {
          if (!ossl_ml_dsa_key_pub_alloc(ret))
            goto err;
          vector_copy(&ret->t1, &src->t1);
        }
        if ((ret->pub_encoding = CRYPTO_memdup((src->pub_encoding), src->params->pk_len, "crypto/ml_dsa/ml_dsa_key.c", 225)) == ((void *)0))
          goto err;
      }
      if ((selection & 1) != 0) {
        if (src->priv_encoding != ((void *)0)) {
          memcpy(ret->K, src->K, (sizeof((src->K))));
          if (src->s1.poly != ((void *)0)) {
            if (!ossl_ml_dsa_key_priv_alloc(ret))
              goto err;
            vector_copy(&ret->s1, &src->s1);
            vector_copy(&ret->s2, &src->s2);
            vector_copy(&ret->t0, &src->t0);
          }
          ret->priv_encoding = CRYPTO_secure_malloc(src->params->sk_len, "crypto/ml_dsa/ml_dsa_key.c", 239);
          if (ret->priv_encoding == ((void *)0))
            goto err;
          memcpy(ret->priv_encoding, src->priv_encoding, src->params->sk_len);
        }
        if (src->seed != ((void *)0)) {
          ret->seed = CRYPTO_secure_malloc(32, "crypto/ml_dsa/ml_dsa_key.c", 245);
          if (ret->seed == ((void *)0))
            goto err;
          memcpy(ret->seed, src->seed, 32);
        }
      }
    }
    EVP_MD_up_ref(src->shake128_md);
    EVP_MD_up_ref(src->shake256_md);
    ret->shake128_md = src->shake128_md;
    ret->shake256_md = src->shake256_md;
  }
  return ret;
  err:
  ossl_ml_dsa_key_free(ret);
  return ((void *)0);
}

c_fn int ossl_ml_dsa_key_equal(const ML_DSA_KEY * key1, const ML_DSA_KEY * key2, int selection) {
  int key_checked = 0;
  if (key1->params != key2->params)
    return 0;
  if ((selection & (1 | 2)) != 0) {
    if ((selection & 2) != 0) {
      if (key1->pub_encoding != ((void *)0) && key2->pub_encoding != ((void *)0)) {
        if (memcmp(key1->pub_encoding, key2->pub_encoding, key1->params->pk_len) != 0)
          return 0;
        key_checked = 1;
      }
    }
    if (!key_checked && (selection & 1) != 0) {
      if (key1->priv_encoding != ((void *)0) && key2->priv_encoding != ((void *)0)) {
        if (CRYPTO_memcmp(key1->priv_encoding, key2->priv_encoding, key1->params->sk_len) != 0)
          return 0;
        key_checked = 1;
      }
    }
    return key_checked;
  }
  return 1;
}

c_fn int ossl_ml_dsa_key_has(const ML_DSA_KEY * key, int selection) {
  if ((selection & (1 | 2)) != 0) {
    if (ossl_ml_dsa_key_get_pub(key) == ((void *)0))
      return 0;
    if ((selection & 1) != 0 && ossl_ml_dsa_key_get_priv(key) == ((void *)0))
      return 0;
    return 1;
  }
  return 0;
}

c_fn static int public_from_private(const ML_DSA_KEY * key, EVP_MD_CTX * md_ctx, const OSSL_ML_DSA_SAMPLE_OPS * sample_ops, VECTOR * t1, VECTOR * t0) {
  int ret = 0;
  const ML_DSA_PARAMS * params = key->params;
  uint32_t k = (uint32_t)params->k;
  uint32_t l = (uint32_t)params->l;
  POLY * polys;
  void * polys_freeptr;
  MATRIX a_ntt;
  VECTOR s1_ntt;
  VECTOR t;
  polys = CRYPTO_malloc_array(k + l + (size_t)k * l, (sizeof((*polys))), "crypto/ml_dsa/ml_dsa_key.c", 361);
  polys_freeptr = polys;
  if (polys == ((void *)0))
    return 0;
  vector_init(&t, polys, k);
  vector_init(&s1_ntt, t.poly + k, l);
  matrix_init(&a_ntt, s1_ntt.poly + l, k, l);
  if (!sample_ops->matrix_expand_A(md_ctx, key->shake128_md, key->rho, &a_ntt))
    goto err;
  vector_copy(&s1_ntt, &key->s1);
  vector_ntt(&s1_ntt);
  matrix_mult_vector(&a_ntt, &s1_ntt, &t);
  vector_ntt_inverse(&t);
  vector_add(&t, &key->s2, &t);
  vector_power2_round(&t, t1, t0);
  ret = 1;
  err:
  OPENSSL_cleanse(polys, (k + l) * (sizeof((*polys))));
  CRYPTO_free(polys_freeptr, "crypto/ml_dsa/ml_dsa_key.c", 395);
  return ret;
}

c_fn int ossl_ml_dsa_key_public_from_private(ML_DSA_KEY * key) {
  int ret = 0;
  const OSSL_ML_DSA_SAMPLE_OPS * sample_ops = ossl_ml_dsa_sample_ops();
  VECTOR t0;
  EVP_MD_CTX * md_ctx = ((void *)0);
  if (!vector_alloc(&t0, key->params->k))
    return 0;
  ret = ((md_ctx = EVP_MD_CTX_new()) != ((void *)0)) && ossl_ml_dsa_key_pub_alloc(key) && public_from_private(key, md_ctx, sample_ops, &key->t1, &t0) && vector_equal(&t0, &key->t0) && ossl_ml_dsa_pk_encode(key) && shake_xof(md_ctx, key->shake256_md, key->pub_encoding, key->params->pk_len, key->tr, (sizeof((key->tr))));
  vector_zero(&t0);
  vector_free(&t0);
  EVP_MD_CTX_free(md_ctx);
  return ret;
}

c_fn int ossl_ml_dsa_key_pairwise_check(const ML_DSA_KEY * key) {
  int ret = 0;
  const OSSL_ML_DSA_SAMPLE_OPS * sample_ops = ossl_ml_dsa_sample_ops();
  VECTOR t1;
  VECTOR t0;
  POLY * polys = ((void *)0);
  void * polys_freeptr = ((void *)0);
  uint32_t k = (uint32_t)key->params->k;
  EVP_MD_CTX * md_ctx = ((void *)0);
  if (key->pub_encoding == ((void *)0) || key->priv_encoding == 0)
    return 0;
  polys = CRYPTO_malloc_array(2 * k, (sizeof((*polys))), "crypto/ml_dsa/ml_dsa_key.c", 453);
  polys_freeptr = polys;
  if (polys == ((void *)0))
    return 0;
  md_ctx = EVP_MD_CTX_new();
  if (md_ctx == ((void *)0))
    goto err;
  vector_init(&t1, polys, k);
  vector_init(&t0, polys + k, k);
  if (!public_from_private(key, md_ctx, sample_ops, &t1, &t0))
    goto err;
  ret = vector_equal(&t1, &key->t1) && vector_equal(&t0, &key->t0);
  err:
  EVP_MD_CTX_free(md_ctx);
  OPENSSL_cleanse(polys, 2 * k * (sizeof((*polys))));
  CRYPTO_free(polys_freeptr, "crypto/ml_dsa/ml_dsa_key.c", 472);
  return ret;
}

c_fn static int keygen_internal(ML_DSA_KEY * out) {
  int ret = 0;
  const OSSL_ML_DSA_SAMPLE_OPS * sample_ops = ossl_ml_dsa_sample_ops();
  uint8_t augmented_seed[34];
  uint8_t expanded_seed[128];
  const uint8_t *const rho = expanded_seed;
  const uint8_t *const priv_seed = expanded_seed + 32;
  const uint8_t *const K = priv_seed + 64;
  const ML_DSA_PARAMS * params = out->params;
  EVP_MD_CTX * md_ctx = ((void *)0);
  if (out->seed == ((void *)0) || (md_ctx = EVP_MD_CTX_new()) == ((void *)0) || !ossl_ml_dsa_key_pub_alloc(out) || !ossl_ml_dsa_key_priv_alloc(out))
    goto err;
  memcpy(augmented_seed, out->seed, 32);
  augmented_seed[32] = (uint8_t)params->k;
  augmented_seed[32 + 1] = (uint8_t)params->l;
  if (!shake_xof(md_ctx, out->shake256_md, augmented_seed, (sizeof((augmented_seed))), expanded_seed, (sizeof((expanded_seed)))))
    goto err;
  memcpy(out->rho, rho, (sizeof((out->rho))));
  memcpy(out->K, K, (sizeof((out->K))));
  ret = sample_ops->vector_expand_S(md_ctx, out->shake256_md, params->eta, priv_seed, &out->s1, &out->s2) && public_from_private(out, md_ctx, sample_ops, &out->t1, &out->t0) && ossl_ml_dsa_pk_encode(out) && shake_xof(md_ctx, out->shake256_md, out->pub_encoding, out->params->pk_len, out->tr, (sizeof((out->tr)))) && ossl_ml_dsa_sk_encode(out);
  err:
  EVP_MD_CTX_free(md_ctx);
  OPENSSL_cleanse(augmented_seed, (sizeof((augmented_seed))));
  OPENSSL_cleanse(expanded_seed, (sizeof((expanded_seed))));
  return ret;
}

c_fn int ossl_ml_dsa_generate_key(ML_DSA_KEY * out) {
  size_t seed_len = 32;
  uint8_t * sk;
  int ret;
  if (out->seed == ((void *)0)) {
    if ((out->seed = CRYPTO_secure_malloc(seed_len, "crypto/ml_dsa/ml_dsa_key.c", 536)) == ((void *)0))
      return 0;
    if (RAND_priv_bytes_ex(out->libctx, out->seed, seed_len, 0) <= 0) {
      CRYPTO_secure_free(out->seed, "crypto/ml_dsa/ml_dsa_key.c", 539);
      out->seed = ((void *)0);
      return 0;
    }
  }
  sk = out->priv_encoding;
  out->priv_encoding = ((void *)0);
  if (sk == ((void *)0)) {
    ret = keygen_internal(out);
  } else {
    if ((ret = keygen_internal(out)) != 0 && memcmp(out->priv_encoding, sk, out->params->sk_len) != 0) {
      ret = 0;
      ossl_ml_dsa_key_reset(out);
      (ERR_new(), ERR_set_debug("crypto/ml_dsa/ml_dsa_key.c", 559, __func__), ERR_set_error)(57, 158, "explicit %s private key does not match seed", out->params->alg);
    }
    CRYPTO_secure_clear_free(sk, out->params->sk_len, "crypto/ml_dsa/ml_dsa_key.c", 563);
  }
  return ret;
}

c_fn int ossl_ml_dsa_key_matches(const ML_DSA_KEY * key, int evp_type) {
  return (key->params->evp_type == evp_type);
}

c_fn const uint8_t * ossl_ml_dsa_key_get_pub(const ML_DSA_KEY * key) {
  return key->pub_encoding;
}

c_fn size_t ossl_ml_dsa_key_get_pub_len(const ML_DSA_KEY * key) {
  return key->params->pk_len;
}

c_fn size_t ossl_ml_dsa_key_get_collision_strength_bits(const ML_DSA_KEY * key) {
  return key->params->bit_strength;
}

c_fn int ossl_ml_dsa_key_get_security_category(const ML_DSA_KEY * key) {
  return key->params->security_category;
}

c_fn const uint8_t * ossl_ml_dsa_key_get_priv(const ML_DSA_KEY * key) {
  return key->priv_encoding;
}

c_fn size_t ossl_ml_dsa_key_get_priv_len(const ML_DSA_KEY * key) {
  return key->params->sk_len;
}

c_fn size_t ossl_ml_dsa_key_get_sig_len(const ML_DSA_KEY * key) {
  return key->params->sig_len;
}

c_fn OSSL_LIB_CTX * ossl_ml_dsa_key_get0_libctx(const ML_DSA_KEY * key) {
  return key != ((void *)0) ? key->libctx : ((void *)0);
}

c_fn const char * ossl_ml_dsa_key_get_name(const ML_DSA_KEY * key) {
  return key->params->alg;
}

c_tu_end sourceTU

end OpenSSL.CryptoMlDsa.MlDsaKey
