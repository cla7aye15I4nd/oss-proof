import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRsa.RsaX931g

open C99

c_tu_begin sourceTU "crypto/rsa/rsa_x931g.c"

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

c_proto const BIGNUM * BN_value_one(void);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto BN_CTX * BN_CTX_new(void);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto BIGNUM * BN_new(void);

c_proto int BN_sub(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_mul(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto int BN_div(BIGNUM * dv, BIGNUM * rem, const BIGNUM * m, const BIGNUM * d, BN_CTX * ctx);

c_proto BIGNUM * BN_dup(const BIGNUM * a);

c_proto int BN_gcd(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto BIGNUM * BN_mod_inverse(BIGNUM * ret, const BIGNUM * a, const BIGNUM * n, BN_CTX * ctx);

c_proto extern int BN_X931_generate_Xpq(BIGNUM * Xp, BIGNUM * Xq, int nbits, BN_CTX * ctx);

c_proto extern int BN_X931_derive_prime_ex(BIGNUM * p, BIGNUM * p1, BIGNUM * p2, const BIGNUM * Xp, const BIGNUM * Xp1, const BIGNUM * Xp2, const BIGNUM * e, BN_CTX * ctx, BN_GENCB * cb);

c_proto extern int BN_X931_generate_prime_ex(BIGNUM * p, BIGNUM * p1, BIGNUM * p2, BIGNUM * Xp1, BIGNUM * Xp2, const BIGNUM * Xp, const BIGNUM * e, BN_CTX * ctx, BN_GENCB * cb);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_proto extern int RSA_X931_derive_ex(RSA * rsa, BIGNUM * p1, BIGNUM * p2, BIGNUM * q1, BIGNUM * q2, const BIGNUM * Xp1, const BIGNUM * Xp2, const BIGNUM * Xp, const BIGNUM * Xq1, const BIGNUM * Xq2, const BIGNUM * Xq, const BIGNUM * e, BN_GENCB * cb);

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

c_fn int RSA_X931_derive_ex(RSA * rsa, BIGNUM * p1, BIGNUM * p2, BIGNUM * q1, BIGNUM * q2, const BIGNUM * Xp1, const BIGNUM * Xp2, const BIGNUM * Xp, const BIGNUM * Xq1, const BIGNUM * Xq2, const BIGNUM * Xq, const BIGNUM * e, BN_GENCB * cb) {
  BIGNUM * r0 = ((void *)0);
  BIGNUM * r1 = ((void *)0);
  BIGNUM * r2 = ((void *)0);
  BIGNUM * r3 = ((void *)0);
  BN_CTX * ctx = ((void *)0);
  BN_CTX * ctx2 = ((void *)0);
  int ret = 0;
  if (rsa == ((void *)0))
    goto err;
  ctx = BN_CTX_new_ex(rsa->libctx);
  if (ctx == ((void *)0))
    goto err;
  BN_CTX_start(ctx);
  r0 = BN_CTX_get(ctx);
  r1 = BN_CTX_get(ctx);
  r2 = BN_CTX_get(ctx);
  r3 = BN_CTX_get(ctx);
  if (r3 == ((void *)0))
    goto err;
  if (!rsa->e) {
    rsa->e = BN_dup(e);
    if (!rsa->e)
      goto err;
  } else {
    e = rsa->e;
  }
  if (Xp && rsa->p == ((void *)0)) {
    rsa->p = BN_new();
    if (rsa->p == ((void *)0))
      goto err;
    if (!BN_X931_derive_prime_ex(rsa->p, p1, p2, Xp, Xp1, Xp2, e, ctx, cb))
      goto err;
  }
  if (Xq && rsa->q == ((void *)0)) {
    rsa->q = BN_new();
    if (rsa->q == ((void *)0))
      goto err;
    if (!BN_X931_derive_prime_ex(rsa->q, q1, q2, Xq, Xq1, Xq2, e, ctx, cb))
      goto err;
  }
  if (rsa->p == ((void *)0) || rsa->q == ((void *)0)) {
    BN_CTX_end(ctx);
    BN_CTX_free(ctx);
    return 2;
  }
  rsa->n = BN_new();
  if (rsa->n == ((void *)0))
    goto err;
  if (!BN_mul(rsa->n, rsa->p, rsa->q, ctx))
    goto err;
  if (!BN_sub(r1, rsa->p, BN_value_one()))
    goto err;
  if (!BN_sub(r2, rsa->q, BN_value_one()))
    goto err;
  if (!BN_mul(r0, r1, r2, ctx))
    goto err;
  if (!BN_gcd(r3, r1, r2, ctx))
    goto err;
  if (!BN_div(r0, ((void *)0), r0, r3, ctx))
    goto err;
  ctx2 = BN_CTX_new();
  if (ctx2 == ((void *)0))
    goto err;
  rsa->d = BN_mod_inverse(((void *)0), rsa->e, r0, ctx2);
  if (rsa->d == ((void *)0))
    goto err;
  rsa->dmp1 = BN_new();
  if (rsa->dmp1 == ((void *)0))
    goto err;
  if (!BN_div(((void *)0), (rsa->dmp1), (rsa->d), (r1), (ctx)))
    goto err;
  rsa->dmq1 = BN_new();
  if (rsa->dmq1 == ((void *)0))
    goto err;
  if (!BN_div(((void *)0), (rsa->dmq1), (rsa->d), (r2), (ctx)))
    goto err;
  rsa->iqmp = BN_mod_inverse(((void *)0), rsa->q, rsa->p, ctx2);
  if (rsa->iqmp == ((void *)0))
    goto err;
  rsa->dirty_cnt++;
  ret = 1;
  err:
  BN_CTX_end(ctx);
  BN_CTX_free(ctx);
  BN_CTX_free(ctx2);
  return ret;
}

c_fn int RSA_X931_generate_key_ex(RSA * rsa, int bits, const BIGNUM * e, BN_GENCB * cb) {
  int ok = 0;
  BIGNUM * Xp = ((void *)0);
  BIGNUM * Xq = ((void *)0);
  BN_CTX * ctx = ((void *)0);
  ctx = BN_CTX_new_ex(rsa->libctx);
  if (ctx == ((void *)0))
    goto error;
  BN_CTX_start(ctx);
  Xp = BN_CTX_get(ctx);
  Xq = BN_CTX_get(ctx);
  if (Xq == ((void *)0))
    goto error;
  if (!BN_X931_generate_Xpq(Xp, Xq, bits, ctx))
    goto error;
  rsa->p = BN_new();
  rsa->q = BN_new();
  if (rsa->p == ((void *)0) || rsa->q == ((void *)0))
    goto error;
  if (!BN_X931_generate_prime_ex(rsa->p, ((void *)0), ((void *)0), ((void *)0), ((void *)0), Xp, e, ctx, cb))
    goto error;
  if (!BN_X931_generate_prime_ex(rsa->q, ((void *)0), ((void *)0), ((void *)0), ((void *)0), Xq, e, ctx, cb))
    goto error;
  if (!RSA_X931_derive_ex(rsa, ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0), e, cb))
    goto error;
  rsa->dirty_cnt++;
  ok = 1;
  error:
  BN_CTX_end(ctx);
  BN_CTX_free(ctx);
  if (ok)
    return 1;
  return 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoRsa.RsaX931g
