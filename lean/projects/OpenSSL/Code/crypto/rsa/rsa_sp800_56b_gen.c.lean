import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRsa.RsaSp80056bGen

open C99

c_tu_begin sourceTU "crypto/rsa/rsa_sp800_56b_gen.c"

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef __int32_t int32_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct bn_mont_ctx_st;

c_typedef struct bn_mont_ctx_st BN_MONT_CTX;

c_fwd struct bn_gencb_st;

c_typedef struct bn_gencb_st BN_GENCB;

c_fwd struct evp_rand_ctx_st;

c_typedef struct evp_rand_ctx_st EVP_RAND_CTX;

c_fwd struct rsa_st;

c_typedef struct rsa_st RSA;

c_fwd struct rsa_meth_st;

c_typedef struct rsa_meth_st RSA_METHOD;

c_fwd struct rsa_pss_params_st;

c_typedef struct rsa_pss_params_st RSA_PSS_PARAMS;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef unsigned long BN_ULONG;

c_proto void BN_set_flags(BIGNUM * b, int n);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto BIGNUM * BN_secure_new(void);

c_proto void BN_clear_free(BIGNUM * a);

c_proto int BN_mul(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto int BN_div(BIGNUM * dv, BIGNUM * rem, const BIGNUM * m, const BIGNUM * d, BN_CTX * ctx);

c_proto int BN_set_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_mod_exp(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx);

c_proto void BN_clear(BIGNUM * a);

c_proto BIGNUM * BN_dup(const BIGNUM * a);

c_proto BIGNUM * BN_mod_inverse(BIGNUM * ret, const BIGNUM * a, const BIGNUM * n, BN_CTX * ctx);

c_proto EVP_RAND_CTX * RAND_get0_private(OSSL_LIB_CTX * ctx);

c_proto int ossl_bn_rsa_fips186_5_gen_prob_primes(BIGNUM * p, BIGNUM * Xpout, BIGNUM * p1, BIGNUM * p2, const BIGNUM * Xp, const BIGNUM * Xp1, const BIGNUM * Xp2, int nlen, const BIGNUM * e, BN_CTX * ctx, BN_GENCB * cb, uint32_t c);

c_proto uint16_t ossl_ifc_ffc_compute_security_bits(int n);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct rsa_pss_params_st {
  X509_ALGOR * hashAlgorithm;
  X509_ALGOR * maskGenAlgorithm;
  ASN1_INTEGER * saltLength;
  ASN1_INTEGER * trailerField;
  X509_ALGOR * maskHash;
};

c_struct rsa_pss_params_30_st {
  int hash_algorithm_nid;
  struct {
    int algorithm_nid;
    int hash_algorithm_nid;
  } mask_gen;
  int salt_len;
  int trailer_field;
};

c_typedef struct rsa_pss_params_30_st RSA_PSS_PARAMS_30;

c_typedef void RSA_ACVP_TEST;

c_fwd struct stack_st_RSA_PRIME_INFO;

c_struct rsa_st {
  int dummy_zero;
  OSSL_LIB_CTX * libctx;
  int32_t version;
  const RSA_METHOD * meth;
  BIGNUM * n;
  BIGNUM * e;
  BIGNUM * d;
  BIGNUM * p;
  BIGNUM * q;
  BIGNUM * dmp1;
  BIGNUM * dmq1;
  BIGNUM * iqmp;
  RSA_PSS_PARAMS_30 pss_params;
  RSA_PSS_PARAMS * pss;
  struct stack_st_RSA_PRIME_INFO * prime_infos;
  CRYPTO_EX_DATA ex_data;
  CRYPTO_REF_COUNT references;
  int flags;
  BN_MONT_CTX * _method_mod_n;
  BN_MONT_CTX * _method_mod_p;
  BN_MONT_CTX * _method_mod_q;
  void * blindings_sa;
  CRYPTO_RWLOCK * lock;
  int dirty_cnt;
};

c_struct rsa_meth_st {
  char * name;
  int (*rsa_pub_enc)(int, const unsigned char *, unsigned char *, RSA *, int);
  int (*rsa_pub_dec)(int, const unsigned char *, unsigned char *, RSA *, int);
  int (*rsa_priv_enc)(int, const unsigned char *, unsigned char *, RSA *, int);
  int (*rsa_priv_dec)(int, const unsigned char *, unsigned char *, RSA *, int);
  int (*rsa_mod_exp)(BIGNUM *, const BIGNUM *, RSA *, BN_CTX *);
  int (*bn_mod_exp)(BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *, BN_MONT_CTX *);
  int (*init)(RSA *);
  int (*finish)(RSA *);
  int flags;
  char * app_data;
  int (*rsa_sign)(int, const unsigned char *, unsigned int, unsigned char *, unsigned int *, const RSA *);
  int (*rsa_verify)(int, const unsigned char *, unsigned int, const unsigned char *, unsigned int, const RSA *);
  int (*rsa_keygen)(RSA *, int, BIGNUM *, BN_GENCB *);
  int (*rsa_multi_prime_keygen)(RSA *, int, int, BIGNUM *, BN_GENCB *);
};

c_proto int ossl_rsa_sp800_56b_validate_strength(int nbits, int strength);

c_proto int ossl_rsa_check_pminusq_diff(BIGNUM * diff, const BIGNUM * p, const BIGNUM * q, int nbits);

c_proto int ossl_rsa_get_lcm(BN_CTX * ctx, const BIGNUM * p, const BIGNUM * q, BIGNUM * lcm, BIGNUM * gcd, BIGNUM * p1, BIGNUM * q1, BIGNUM * p1q1);

c_proto int ossl_rsa_check_public_exponent(const BIGNUM * e);

c_proto int ossl_rsa_sp800_56b_pairwise_test(RSA * rsa, BN_CTX * ctx);

c_proto int ossl_rsa_sp800_56b_derive_params_from_pq(RSA * rsa, int nbits, const BIGNUM * e, BN_CTX * ctx);

c_proto int ossl_rsa_fips186_5_gen_prob_primes(RSA * rsa, RSA_ACVP_TEST * test, int nbits, const BIGNUM * e, BN_CTX * ctx, BN_GENCB * cb, uint32_t a, uint32_t b);

c_fn int ossl_rsa_fips186_5_gen_prob_primes(RSA * rsa, RSA_ACVP_TEST * test, int nbits, const BIGNUM * e, BN_CTX * ctx, BN_GENCB * cb, uint32_t a, uint32_t b) {
  int ret = 0;
  int ok;
  BIGNUM * Xpo = ((void *)0);
  BIGNUM * Xqo = ((void *)0);
  BIGNUM * tmp = ((void *)0);
  BIGNUM * p1 = ((void *)0);
  BIGNUM * p2 = ((void *)0);
  BIGNUM * q1 = ((void *)0);
  BIGNUM * q2 = ((void *)0);
  BIGNUM * Xp = ((void *)0);
  BIGNUM * Xp1 = ((void *)0);
  BIGNUM * Xp2 = ((void *)0);
  BIGNUM * Xq = ((void *)0);
  BIGNUM * Xq1 = ((void *)0);
  BIGNUM * Xq2 = ((void *)0);
  if (nbits < 2048) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_sp800_56b_gen.c", 97, __func__), ERR_set_error)((4), (120), ((void *)0));
    return 0;
  }
  if (!ossl_rsa_check_public_exponent(e)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_sp800_56b_gen.c", 103, __func__), ERR_set_error)((4), (178), ((void *)0));
    return 0;
  }
  BN_CTX_start(ctx);
  tmp = BN_CTX_get(ctx);
  Xpo = BN_CTX_get(ctx);
  Xqo = BN_CTX_get(ctx);
  if (tmp == ((void *)0) || Xpo == ((void *)0) || Xqo == ((void *)0))
    goto err;
  BN_set_flags(Xpo, 4);
  BN_set_flags(Xqo, 4);
  if (rsa->p == ((void *)0))
    rsa->p = BN_secure_new();
  if (rsa->q == ((void *)0))
    rsa->q = BN_secure_new();
  if (rsa->p == ((void *)0) || rsa->q == ((void *)0))
    goto err;
  BN_set_flags(rsa->p, 4);
  BN_set_flags(rsa->q, 4);
  if (!ossl_bn_rsa_fips186_5_gen_prob_primes(rsa->p, Xpo, p1, p2, Xp, Xp1, Xp2, nbits, e, ctx, cb, a))
    goto err;
  for (; ; ) {
    if (!ossl_bn_rsa_fips186_5_gen_prob_primes(rsa->q, Xqo, q1, q2, Xq, Xq1, Xq2, nbits, e, ctx, cb, b))
      goto err;
    ok = ossl_rsa_check_pminusq_diff(tmp, Xpo, Xqo, nbits);
    if (ok < 0)
      goto err;
    if (ok == 0)
      continue;
    ok = ossl_rsa_check_pminusq_diff(tmp, rsa->p, rsa->q, nbits);
    if (ok < 0)
      goto err;
    if (ok == 0)
      continue;
    break;
  }
  rsa->dirty_cnt++;
  ret = 1;
  err:
  BN_clear(Xpo);
  BN_clear(Xqo);
  BN_clear(tmp);
  if (ret != 1) {
    BN_clear_free(rsa->p);
    rsa->p = ((void *)0);
    BN_clear_free(rsa->q);
    rsa->q = ((void *)0);
  }
  BN_CTX_end(ctx);
  return ret;
}

c_fn int ossl_rsa_sp800_56b_validate_strength(int nbits, int strength) {
  int s = (int)ossl_ifc_ffc_compute_security_bits(nbits);
  if (strength != -1 && s != strength) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_sp800_56b_gen.c", 195, __func__), ERR_set_error)((4), (176), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static int rsa_validate_rng_strength(EVP_RAND_CTX * rng, int nbits) {
  if (rng == ((void *)0))
    return 0;
  return 1;
}

c_fn int ossl_rsa_sp800_56b_derive_params_from_pq(RSA * rsa, int nbits, const BIGNUM * e, BN_CTX * ctx) {
  int ret = -1;
  BIGNUM * p1;
  BIGNUM * q1;
  BIGNUM * lcm;
  BIGNUM * p1q1;
  BIGNUM * gcd;
  BN_CTX_start(ctx);
  p1 = BN_CTX_get(ctx);
  q1 = BN_CTX_get(ctx);
  lcm = BN_CTX_get(ctx);
  p1q1 = BN_CTX_get(ctx);
  gcd = BN_CTX_get(ctx);
  if (gcd == ((void *)0))
    goto err;
  BN_set_flags(p1, 4);
  BN_set_flags(q1, 4);
  BN_set_flags(lcm, 4);
  BN_set_flags(p1q1, 4);
  BN_set_flags(gcd, 4);
  if (ossl_rsa_get_lcm(ctx, rsa->p, rsa->q, lcm, gcd, p1, q1, p1q1) != 1)
    goto err;
  if (e != ((void *)0)) {
    BN_free(rsa->e);
    rsa->e = BN_dup(e);
    if (rsa->e == ((void *)0))
      goto err;
    BN_clear_free(rsa->d);
    rsa->d = BN_secure_new();
    if (rsa->d == ((void *)0))
      goto err;
    BN_set_flags(rsa->d, 4);
    if (BN_mod_inverse(rsa->d, e, lcm, ctx) == ((void *)0))
      goto err;
    if (BN_num_bits(rsa->d) <= (nbits >> 1)) {
      ret = 0;
      goto err;
    }
    if (rsa->n == ((void *)0))
      rsa->n = BN_new();
    if (rsa->n == ((void *)0) || !BN_mul(rsa->n, rsa->p, rsa->q, ctx))
      goto err;
  }
  if (rsa->dmp1 == ((void *)0))
    rsa->dmp1 = BN_secure_new();
  if (rsa->dmp1 == ((void *)0))
    goto err;
  BN_set_flags(rsa->dmp1, 4);
  if (!BN_div(((void *)0), (rsa->dmp1), (rsa->d), (p1), (ctx)))
    goto err;
  if (rsa->dmq1 == ((void *)0))
    rsa->dmq1 = BN_secure_new();
  if (rsa->dmq1 == ((void *)0))
    goto err;
  BN_set_flags(rsa->dmq1, 4);
  if (!BN_div(((void *)0), (rsa->dmq1), (rsa->d), (q1), (ctx)))
    goto err;
  BN_free(rsa->iqmp);
  rsa->iqmp = BN_secure_new();
  if (rsa->iqmp == ((void *)0))
    goto err;
  BN_set_flags(rsa->iqmp, 4);
  if (BN_mod_inverse(rsa->iqmp, rsa->q, rsa->p, ctx) == ((void *)0))
    goto err;
  rsa->dirty_cnt++;
  ret = 1;
  err:
  if (ret != 1) {
    BN_free(rsa->e);
    rsa->e = ((void *)0);
    BN_free(rsa->d);
    rsa->d = ((void *)0);
    BN_free(rsa->n);
    rsa->n = ((void *)0);
    BN_free(rsa->iqmp);
    rsa->iqmp = ((void *)0);
    BN_free(rsa->dmq1);
    rsa->dmq1 = ((void *)0);
    BN_free(rsa->dmp1);
    rsa->dmp1 = ((void *)0);
  }
  BN_clear(p1);
  BN_clear(q1);
  BN_clear(lcm);
  BN_clear(p1q1);
  BN_clear(gcd);
  BN_CTX_end(ctx);
  return ret;
}

c_fn int ossl_rsa_sp800_56b_generate_key(RSA * rsa, int nbits, const BIGNUM * efixed, BN_GENCB * cb, uint32_t a, uint32_t b) {
  int ret = 0;
  int ok;
  BN_CTX * ctx = ((void *)0);
  BIGNUM * e = ((void *)0);
  RSA_ACVP_TEST * info = ((void *)0);
  BIGNUM * tmp;
  if (!ossl_rsa_sp800_56b_validate_strength(nbits, -1))
    return 0;
  if (!rsa_validate_rng_strength(RAND_get0_private(rsa->libctx), nbits))
    return 0;
  ctx = BN_CTX_new_ex(rsa->libctx);
  if (ctx == ((void *)0))
    return 0;
  if (efixed == ((void *)0)) {
    e = BN_new();
    if (e == ((void *)0) || !BN_set_word(e, 65537))
      goto err;
  } else {
    e = (BIGNUM *)efixed;
  }
  for (; ; ) {
    if (!ossl_rsa_fips186_5_gen_prob_primes(rsa, info, nbits, e, ctx, cb, a, b))
      goto err;
    if (info == ((void *)0) && BN_cmp(rsa->p, rsa->q) < 0) {
      tmp = rsa->p;
      rsa->p = rsa->q;
      rsa->q = tmp;
    }
    ok = ossl_rsa_sp800_56b_derive_params_from_pq(rsa, nbits, e, ctx);
    if (ok < 0)
      goto err;
    if (ok > 0)
      break;
  }
  ret = ossl_rsa_sp800_56b_pairwise_test(rsa, ctx);
  err:
  if (efixed == ((void *)0))
    BN_free(e);
  BN_CTX_free(ctx);
  return ret;
}

c_fn int ossl_rsa_sp800_56b_pairwise_test(RSA * rsa, BN_CTX * ctx) {
  int ret = 0;
  BIGNUM * k;
  BIGNUM * tmp;
  BN_CTX_start(ctx);
  tmp = BN_CTX_get(ctx);
  k = BN_CTX_get(ctx);
  if (k == ((void *)0))
    goto err;
  BN_set_flags(k, 4);
  ret = (BN_set_word(k, 2) && BN_mod_exp(tmp, k, rsa->e, rsa->n, ctx) && BN_mod_exp(tmp, tmp, rsa->d, rsa->n, ctx) && BN_cmp(k, tmp) == 0);
  if (ret == 0)
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_sp800_56b_gen.c", 470, __func__), ERR_set_error)((4), (177), ((void *)0));
  err:
  BN_CTX_end(ctx);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoRsa.RsaSp80056bGen
