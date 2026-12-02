import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRsa.RsaSp80056bCheck

open C99

c_tu_begin sourceTU "crypto/rsa/rsa_sp800_56b_check.c"

c_typedef int __int32_t;

c_typedef __int32_t int32_t;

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

c_proto int BN_is_zero(const BIGNUM * a);

c_proto int BN_is_one(const BIGNUM * a);

c_proto int BN_is_odd(const BIGNUM * a);

c_proto const BIGNUM * BN_value_one(void);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_proto int BN_sub(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_mul(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto void BN_set_negative(BIGNUM * b, int n);

c_proto int BN_div(BIGNUM * dv, BIGNUM * rem, const BIGNUM * m, const BIGNUM * d, BN_CTX * ctx);

c_proto int BN_mod_mul(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_sub_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_lshift(BIGNUM * r, const BIGNUM * a, int n);

c_proto int BN_rshift(BIGNUM * r, const BIGNUM * a, int n);

c_proto void BN_clear(BIGNUM * a);

c_proto int BN_gcd(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto int BN_check_prime(const BIGNUM * p, BN_CTX * ctx, BN_GENCB * cb);

c_proto int ossl_bn_miller_rabin_is_prime(const BIGNUM * w, int iterations, BN_CTX * ctx, BN_GENCB * cb, int enhanced, int * status);

c_proto const BIGNUM * ossl_bn_get0_small_factors(void);

c_global extern const BIGNUM ossl_bn_inv_sqrt_2;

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

c_proto int ossl_rsa_check_private_exponent(const RSA * rsa, int nbits, BN_CTX * ctx);

c_proto int ossl_rsa_check_prime_factor(BIGNUM * p, BIGNUM * e, int nbits, BN_CTX * ctx);

c_proto int ossl_rsa_check_prime_factor_range(const BIGNUM * p, int nbits, BN_CTX * ctx);

c_proto int ossl_rsa_check_crt_components(const RSA * rsa, BN_CTX * ctx);

c_fn int ossl_rsa_check_crt_components(const RSA * rsa, BN_CTX * ctx) {
  int ret = 0;
  BIGNUM * r = ((void *)0);
  BIGNUM * p1 = ((void *)0);
  BIGNUM * q1 = ((void *)0);
  if (rsa->dmp1 == ((void *)0) || rsa->dmq1 == ((void *)0) || rsa->iqmp == ((void *)0)) {
    if (rsa->dmp1 != ((void *)0) || rsa->dmq1 != ((void *)0) || rsa->iqmp != ((void *)0))
      return 0;
    return 1;
  }
  BN_CTX_start(ctx);
  r = BN_CTX_get(ctx);
  p1 = BN_CTX_get(ctx);
  q1 = BN_CTX_get(ctx);
  if (q1 != ((void *)0)) {
    BN_set_flags(r, 4);
    BN_set_flags(p1, 4);
    BN_set_flags(q1, 4);
    ret = 1;
  } else {
    ret = 0;
  }
  ret = ret && (BN_copy(p1, rsa->p) != ((void *)0)) && BN_sub_word(p1, 1) && (BN_copy(q1, rsa->q) != ((void *)0)) && BN_sub_word(q1, 1) && (BN_cmp(rsa->dmp1, BN_value_one()) > 0) && (BN_cmp(rsa->dmp1, p1) < 0) && (BN_cmp(rsa->dmq1, BN_value_one()) > 0) && (BN_cmp(rsa->dmq1, q1) < 0) && (BN_cmp(rsa->iqmp, BN_value_one()) > 0) && (BN_cmp(rsa->iqmp, rsa->p) < 0) && BN_mod_mul(r, rsa->dmp1, rsa->e, p1, ctx) && BN_is_one(r) && BN_mod_mul(r, rsa->dmq1, rsa->e, q1, ctx) && BN_is_one(r) && BN_mod_mul(r, rsa->iqmp, rsa->q, rsa->p, ctx) && BN_is_one(r);
  BN_clear(r);
  BN_clear(p1);
  BN_clear(q1);
  BN_CTX_end(ctx);
  return ret;
}

c_fn int ossl_rsa_check_prime_factor_range(const BIGNUM * p, int nbits, BN_CTX * ctx) {
  int ret = 0;
  BIGNUM * low;
  int shift;
  nbits >>= 1;
  shift = nbits - BN_num_bits(&ossl_bn_inv_sqrt_2);
  if (BN_num_bits(p) != nbits)
    return 0;
  BN_CTX_start(ctx);
  low = BN_CTX_get(ctx);
  if (low == ((void *)0))
    goto err;
  if (BN_copy(low, &ossl_bn_inv_sqrt_2) == ((void *)0))
    goto err;
  if (shift >= 0) {
    if (!BN_lshift(low, low, shift))
      goto err;
  } else
    if (!BN_rshift(low, low, -shift)) {
      goto err;
    }
  if (BN_cmp(p, low) <= 0)
    goto err;
  ret = 1;
  err:
  BN_CTX_end(ctx);
  return ret;
}

c_fn int ossl_rsa_check_prime_factor(BIGNUM * p, BIGNUM * e, int nbits, BN_CTX * ctx) {
  int ret = 0;
  BIGNUM * p1 = ((void *)0);
  BIGNUM * gcd = ((void *)0);
  if (BN_check_prime(p, ctx, ((void *)0)) != 1 || ossl_rsa_check_prime_factor_range(p, nbits, ctx) != 1)
    return 0;
  BN_CTX_start(ctx);
  p1 = BN_CTX_get(ctx);
  gcd = BN_CTX_get(ctx);
  if (gcd != ((void *)0)) {
    BN_set_flags(p1, 4);
    BN_set_flags(gcd, 4);
    ret = 1;
  } else {
    ret = 0;
  }
  ret = ret && (BN_copy(p1, p) != ((void *)0)) && BN_sub_word(p1, 1) && BN_gcd(gcd, p1, e, ctx) && BN_is_one(gcd);
  BN_clear(p1);
  BN_CTX_end(ctx);
  return ret;
}

c_fn int ossl_rsa_check_private_exponent(const RSA * rsa, int nbits, BN_CTX * ctx) {
  int ret;
  BIGNUM * r;
  BIGNUM * p1;
  BIGNUM * q1;
  BIGNUM * lcm;
  BIGNUM * p1q1;
  BIGNUM * gcd;
  if (BN_num_bits(rsa->d) <= (nbits >> 1))
    return 0;
  BN_CTX_start(ctx);
  r = BN_CTX_get(ctx);
  p1 = BN_CTX_get(ctx);
  q1 = BN_CTX_get(ctx);
  lcm = BN_CTX_get(ctx);
  p1q1 = BN_CTX_get(ctx);
  gcd = BN_CTX_get(ctx);
  if (gcd != ((void *)0)) {
    BN_set_flags(r, 4);
    BN_set_flags(p1, 4);
    BN_set_flags(q1, 4);
    BN_set_flags(lcm, 4);
    BN_set_flags(p1q1, 4);
    BN_set_flags(gcd, 4);
    ret = 1;
  } else {
    ret = 0;
  }
  ret = (ret && (ossl_rsa_get_lcm(ctx, rsa->p, rsa->q, lcm, gcd, p1, q1, p1q1) == 1) && (BN_cmp(rsa->d, lcm) < 0) && BN_mod_mul(r, rsa->e, rsa->d, lcm, ctx) && BN_is_one(r));
  BN_clear(r);
  BN_clear(p1);
  BN_clear(q1);
  BN_clear(lcm);
  BN_clear(gcd);
  BN_CTX_end(ctx);
  return ret;
}

c_fn int ossl_rsa_check_public_exponent(const BIGNUM * e) {
  return BN_is_odd(e) && BN_cmp(e, BN_value_one()) > 0;
}

c_fn int ossl_rsa_check_pminusq_diff(BIGNUM * diff, const BIGNUM * p, const BIGNUM * q, int nbits) {
  int bitlen = (nbits >> 1) - 100;
  if (!BN_sub(diff, p, q))
    return -1;
  BN_set_negative(diff, 0);
  if (BN_is_zero(diff))
    return 0;
  if (!BN_sub_word(diff, 1))
    return -1;
  return (BN_num_bits(diff) > bitlen);
}

c_fn int ossl_rsa_get_lcm(BN_CTX * ctx, const BIGNUM * p, const BIGNUM * q, BIGNUM * lcm, BIGNUM * gcd, BIGNUM * p1, BIGNUM * q1, BIGNUM * p1q1) {
  return BN_sub(p1, p, BN_value_one()) && BN_sub(q1, q, BN_value_one()) && BN_mul(p1q1, p1, q1, ctx) && BN_gcd(gcd, p1, q1, ctx) && BN_div(lcm, ((void *)0), p1q1, gcd, ctx);
}

c_fn int ossl_rsa_sp800_56b_check_public(const RSA * rsa) {
  int ret = 0;
  int status;
  int nbits;
  BN_CTX * ctx = ((void *)0);
  BIGNUM * gcd = ((void *)0);
  if (rsa->n == ((void *)0) || rsa->e == ((void *)0))
    return 0;
  nbits = BN_num_bits(rsa->n);
  if (nbits > 16384) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_sp800_56b_check.c", 294, __func__), ERR_set_error)((4), (105), ((void *)0));
    return 0;
  }
  if (!BN_is_odd(rsa->n)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_sp800_56b_check.c", 309, __func__), ERR_set_error)((4), (174), ((void *)0));
    return 0;
  }
  if (!ossl_rsa_check_public_exponent(rsa->e)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_sp800_56b_check.c", 314, __func__), ERR_set_error)((4), (178), ((void *)0));
    return 0;
  }
  ctx = BN_CTX_new_ex(rsa->libctx);
  gcd = BN_new();
  if (ctx == ((void *)0) || gcd == ((void *)0))
    goto err;
  if (!BN_gcd(gcd, rsa->n, ossl_bn_get0_small_factors(), ctx) || !BN_is_one(gcd)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_sp800_56b_check.c", 329, __func__), ERR_set_error)((4), (174), ((void *)0));
    goto err;
  }
  ret = ossl_bn_miller_rabin_is_prime(rsa->n, 5, ctx, ((void *)0), 1, &status);
  if (ret != 1 || (status != 2 && (nbits >= 512 || status != 1))) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_sp800_56b_check.c", 340, __func__), ERR_set_error)((4), (174), ((void *)0));
    ret = 0;
    goto err;
  }
  ret = 1;
  err:
  BN_free(gcd);
  BN_CTX_free(ctx);
  return ret;
}

c_fn int ossl_rsa_sp800_56b_check_private(const RSA * rsa) {
  if (rsa->d == ((void *)0) || rsa->n == ((void *)0))
    return 0;
  return BN_cmp(rsa->d, BN_value_one()) >= 0 && BN_cmp(rsa->d, rsa->n) < 0;
}

c_fn int ossl_rsa_sp800_56b_check_keypair(const RSA * rsa, const BIGNUM * efixed, int strength, int nbits) {
  int ret = 0;
  BN_CTX * ctx = ((void *)0);
  BIGNUM * r = ((void *)0);
  if (rsa->p == ((void *)0) || rsa->q == ((void *)0) || rsa->e == ((void *)0) || rsa->d == ((void *)0) || rsa->n == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_sp800_56b_check.c", 385, __func__), ERR_set_error)((4), (175), ((void *)0));
    return 0;
  }
  if (!ossl_rsa_sp800_56b_validate_strength(nbits, strength))
    return 0;
  if (efixed != ((void *)0)) {
    if (BN_cmp(efixed, rsa->e) != 0) {
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_sp800_56b_check.c", 396, __func__), ERR_set_error)((4), (175), ((void *)0));
      return 0;
    }
  }
  if (!ossl_rsa_check_public_exponent(rsa->e)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_sp800_56b_check.c", 403, __func__), ERR_set_error)((4), (178), ((void *)0));
    return 0;
  }
  if (nbits != BN_num_bits(rsa->n)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_sp800_56b_check.c", 408, __func__), ERR_set_error)((4), (171), ((void *)0));
    return 0;
  }
  if (nbits <= 0 || (nbits & 1)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_sp800_56b_check.c", 413, __func__), ERR_set_error)((4), (171), ((void *)0));
    return 0;
  }
  ctx = BN_CTX_new_ex(rsa->libctx);
  if (ctx == ((void *)0))
    return 0;
  BN_CTX_start(ctx);
  r = BN_CTX_get(ctx);
  if (r == ((void *)0) || !BN_mul(r, rsa->p, rsa->q, ctx))
    goto err;
  if (BN_cmp(rsa->n, r) != 0) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_sp800_56b_check.c", 427, __func__), ERR_set_error)((4), (175), ((void *)0));
    goto err;
  }
  ret = ossl_rsa_check_prime_factor(rsa->p, rsa->e, nbits, ctx) && ossl_rsa_check_prime_factor(rsa->q, rsa->e, nbits, ctx) && (ossl_rsa_check_pminusq_diff(r, rsa->p, rsa->q, nbits) > 0) && ossl_rsa_check_private_exponent(rsa, nbits, ctx) && ossl_rsa_check_crt_components(rsa, ctx);
  if (ret != 1)
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_sp800_56b_check.c", 440, __func__), ERR_set_error)((4), (171), ((void *)0));
  err:
  BN_clear(r);
  BN_CTX_end(ctx);
  BN_CTX_free(ctx);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoRsa.RsaSp80056bCheck
