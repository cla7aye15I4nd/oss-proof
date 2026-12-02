import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRsa.RsaChk

open C99

c_tu_begin sourceTU "crypto/rsa/rsa_chk.c"

c_typedef int __int32_t;

c_typedef __int32_t int32_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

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

c_proto int BN_is_one(const BIGNUM * a);

c_proto int BN_is_odd(const BIGNUM * a);

c_proto const BIGNUM * BN_value_one(void);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto int BN_sub(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_mul(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto int BN_div(BIGNUM * dv, BIGNUM * rem, const BIGNUM * m, const BIGNUM * d, BN_CTX * ctx);

c_proto int BN_mod_mul(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_gcd(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto BIGNUM * BN_mod_inverse(BIGNUM * ret, const BIGNUM * a, const BIGNUM * n, BN_CTX * ctx);

c_proto int BN_check_prime(const BIGNUM * p, BN_CTX * ctx, BN_GENCB * cb);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto extern int RSA_check_key_ex(const RSA * arg0, BN_GENCB * cb);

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

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct rsa_prime_info_st {
  BIGNUM * r;
  BIGNUM * d;
  BIGNUM * t;
  BIGNUM * pp;
  BN_MONT_CTX * m;
};

c_typedef struct rsa_prime_info_st RSA_PRIME_INFO;

c_fwd struct stack_st_RSA_PRIME_INFO;

c_pp "__attribute__((unused))"
c_fn static inline int sk_RSA_PRIME_INFO_num(const struct stack_st_RSA_PRIME_INFO * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline RSA_PRIME_INFO * sk_RSA_PRIME_INFO_value(const struct stack_st_RSA_PRIME_INFO * sk, int idx) {
  return (RSA_PRIME_INFO *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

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

c_proto int ossl_rsa_multip_cap(int bits);

c_proto int ossl_rsa_sp800_56b_check_public(const RSA * rsa);

c_proto int ossl_rsa_sp800_56b_check_private(const RSA * rsa);

c_fn static int rsa_validate_keypair_multiprime(const RSA * key, BN_GENCB * cb) {
  BIGNUM * i;
  BIGNUM * j;
  BIGNUM * k;
  BIGNUM * l;
  BIGNUM * m;
  BN_CTX * ctx;
  int ret = 1;
  int ex_primes = 0;
  int idx;
  RSA_PRIME_INFO * pinfo;
  if (key->p == ((void *)0) || key->q == ((void *)0) || key->n == ((void *)0) || key->e == ((void *)0) || key->d == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_chk.c", 31, __func__), ERR_set_error)((4), (147), ((void *)0));
    return 0;
  }
  if (key->version == 1) {
    ex_primes = sk_RSA_PRIME_INFO_num(key->prime_infos);
    if (ex_primes <= 0 || (ex_primes + 2) > ossl_rsa_multip_cap(BN_num_bits(key->n))) {
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_chk.c", 40, __func__), ERR_set_error)((4), (167), ((void *)0));
      return 0;
    }
  }
  i = BN_new();
  j = BN_new();
  k = BN_new();
  l = BN_new();
  m = BN_new();
  ctx = BN_CTX_new_ex(key->libctx);
  if (i == ((void *)0) || j == ((void *)0) || k == ((void *)0) || l == ((void *)0) || m == ((void *)0) || ctx == ((void *)0)) {
    ret = -1;
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_chk.c", 54, __func__), ERR_set_error)((4), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (BN_is_one(key->e)) {
    ret = 0;
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_chk.c", 60, __func__), ERR_set_error)((4), (101), ((void *)0));
  }
  if (!BN_is_odd(key->e)) {
    ret = 0;
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_chk.c", 64, __func__), ERR_set_error)((4), (101), ((void *)0));
  }
  if (BN_check_prime(key->p, ctx, cb) != 1) {
    ret = 0;
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_chk.c", 70, __func__), ERR_set_error)((4), (128), ((void *)0));
  }
  if (BN_check_prime(key->q, ctx, cb) != 1) {
    ret = 0;
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_chk.c", 76, __func__), ERR_set_error)((4), (129), ((void *)0));
  }
  for (idx = 0; idx < ex_primes; idx++) {
    pinfo = sk_RSA_PRIME_INFO_value(key->prime_infos, idx);
    if (BN_check_prime(pinfo->r, ctx, cb) != 1) {
      ret = 0;
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_chk.c", 84, __func__), ERR_set_error)((4), (170), ((void *)0));
    }
  }
  if (!BN_mul(i, key->p, key->q, ctx)) {
    ret = -1;
    goto err;
  }
  for (idx = 0; idx < ex_primes; idx++) {
    pinfo = sk_RSA_PRIME_INFO_value(key->prime_infos, idx);
    if (!BN_mul(i, i, pinfo->r, ctx)) {
      ret = -1;
      goto err;
    }
  }
  if (BN_cmp(i, key->n) != 0) {
    ret = 0;
    if (ex_primes)
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_chk.c", 103, __func__), ERR_set_error)((4), (172), ((void *)0));
    else
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_chk.c", 105, __func__), ERR_set_error)((4), (127), ((void *)0));
  }
  if (!BN_sub(i, key->p, BN_value_one())) {
    ret = -1;
    goto err;
  }
  if (!BN_sub(j, key->q, BN_value_one())) {
    ret = -1;
    goto err;
  }
  if (!BN_mul(l, i, j, ctx)) {
    ret = -1;
    goto err;
  }
  if (!BN_gcd(m, i, j, ctx)) {
    ret = -1;
    goto err;
  }
  if (!BN_div(m, ((void *)0), l, m, ctx)) {
    ret = -1;
    goto err;
  }
  for (idx = 0; idx < ex_primes; idx++) {
    pinfo = sk_RSA_PRIME_INFO_value(key->prime_infos, idx);
    if (!BN_sub(k, pinfo->r, BN_value_one())) {
      ret = -1;
      goto err;
    }
    if (!BN_mul(l, m, k, ctx)) {
      ret = -1;
      goto err;
    }
    if (!BN_gcd(m, m, k, ctx)) {
      ret = -1;
      goto err;
    }
    if (!BN_div(m, ((void *)0), l, m, ctx)) {
      ret = -1;
      goto err;
    }
  }
  if (!BN_mod_mul(i, key->d, key->e, m, ctx)) {
    ret = -1;
    goto err;
  }
  if (!BN_is_one(i)) {
    ret = 0;
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_chk.c", 157, __func__), ERR_set_error)((4), (123), ((void *)0));
  }
  if (key->dmp1 != ((void *)0) && key->dmq1 != ((void *)0) && key->iqmp != ((void *)0)) {
    if (!BN_sub(i, key->p, BN_value_one())) {
      ret = -1;
      goto err;
    }
    if (!BN_div(((void *)0), (j), (key->d), (i), (ctx))) {
      ret = -1;
      goto err;
    }
    if (BN_cmp(j, key->dmp1) != 0) {
      ret = 0;
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_chk.c", 172, __func__), ERR_set_error)((4), (124), ((void *)0));
    }
    if (!BN_sub(i, key->q, BN_value_one())) {
      ret = -1;
      goto err;
    }
    if (!BN_div(((void *)0), (j), (key->d), (i), (ctx))) {
      ret = -1;
      goto err;
    }
    if (BN_cmp(j, key->dmq1) != 0) {
      ret = 0;
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_chk.c", 186, __func__), ERR_set_error)((4), (125), ((void *)0));
    }
    if (!BN_mod_inverse(i, key->q, key->p, ctx)) {
      ret = -1;
      goto err;
    }
    if (BN_cmp(i, key->iqmp) != 0) {
      ret = 0;
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_chk.c", 196, __func__), ERR_set_error)((4), (126), ((void *)0));
    }
  }
  for (idx = 0; idx < ex_primes; idx++) {
    pinfo = sk_RSA_PRIME_INFO_value(key->prime_infos, idx);
    if (!BN_sub(i, pinfo->r, BN_value_one())) {
      ret = -1;
      goto err;
    }
    if (!BN_div(((void *)0), (j), (key->d), (i), (ctx))) {
      ret = -1;
      goto err;
    }
    if (BN_cmp(j, pinfo->d) != 0) {
      ret = 0;
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_chk.c", 213, __func__), ERR_set_error)((4), (169), ((void *)0));
    }
    if (!BN_mod_inverse(i, pinfo->pp, pinfo->r, ctx)) {
      ret = -1;
      goto err;
    }
    if (BN_cmp(i, pinfo->t) != 0) {
      ret = 0;
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_chk.c", 222, __func__), ERR_set_error)((4), (168), ((void *)0));
    }
  }
  err:
  BN_free(i);
  BN_free(j);
  BN_free(k);
  BN_free(l);
  BN_free(m);
  BN_CTX_free(ctx);
  return ret;
}

c_fn int ossl_rsa_validate_public(const RSA * key) {
  return ossl_rsa_sp800_56b_check_public(key);
}

c_fn int ossl_rsa_validate_private(const RSA * key) {
  return ossl_rsa_sp800_56b_check_private(key);
}

c_fn int ossl_rsa_validate_pairwise(const RSA * key) {
  return rsa_validate_keypair_multiprime(key, ((void *)0)) > 0;
}

c_fn int RSA_check_key(const RSA * key) {
  return RSA_check_key_ex(key, ((void *)0));
}

c_fn int RSA_check_key_ex(const RSA * key, BN_GENCB * cb) {
  return rsa_validate_keypair_multiprime(key, cb);
}

c_tu_end sourceTU

end OpenSSL.CryptoRsa.RsaChk
