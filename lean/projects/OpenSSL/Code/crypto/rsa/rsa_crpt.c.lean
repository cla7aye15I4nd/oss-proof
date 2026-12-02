import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRsa.RsaCrpt

open C99

c_tu_begin sourceTU "crypto/rsa/rsa_crpt.c"

c_typedef int __int32_t;

c_typedef __int32_t int32_t;

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct bn_blinding_st;

c_typedef struct bn_blinding_st BN_BLINDING;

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

c_proto void BN_with_flags(BIGNUM * dest, const BIGNUM * b, int flags);

c_proto const BIGNUM * BN_value_one(void);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto int BN_sub(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_mul(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto void BN_free(BIGNUM * a);

c_proto BIGNUM * BN_mod_inverse(BIGNUM * ret, const BIGNUM * a, const BIGNUM * n, BN_CTX * ctx);

c_proto BN_BLINDING * BN_BLINDING_create_param(BN_BLINDING * b, const BIGNUM * e, BIGNUM * m, BN_CTX * ctx, int (*bn_mod_exp)(BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *, BN_MONT_CTX *), BN_MONT_CTX * m_ctx);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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

c_fn int RSA_bits(const RSA * r) {
  return BN_num_bits(r->n);
}

c_fn int RSA_size(const RSA * r) {
  return ((BN_num_bits(r->n) + 7) / 8);
}

c_fn int RSA_public_encrypt(int flen, const unsigned char * from, unsigned char * to, RSA * rsa, int padding) {
  return rsa->meth->rsa_pub_enc(flen, from, to, rsa, padding);
}

c_fn int RSA_private_encrypt(int flen, const unsigned char * from, unsigned char * to, RSA * rsa, int padding) {
  return rsa->meth->rsa_priv_enc(flen, from, to, rsa, padding);
}

c_fn int RSA_private_decrypt(int flen, const unsigned char * from, unsigned char * to, RSA * rsa, int padding) {
  return rsa->meth->rsa_priv_dec(flen, from, to, rsa, padding);
}

c_fn int RSA_public_decrypt(int flen, const unsigned char * from, unsigned char * to, RSA * rsa, int padding) {
  return rsa->meth->rsa_pub_dec(flen, from, to, rsa, padding);
}

c_fn int RSA_flags(const RSA * r) {
  return r == ((void *)0) ? 0 : r->meth->flags;
}

c_fn void RSA_blinding_off(RSA * rsa) {
  rsa->flags &= ~8;
  rsa->flags |= 128;
}

c_fn int RSA_blinding_on(RSA * rsa, BN_CTX * ctx) {
  rsa->flags |= 8;
  rsa->flags &= ~128;
  return 1;
}

c_fn static BIGNUM * rsa_get_public_exp(const BIGNUM * d, const BIGNUM * p, const BIGNUM * q, BN_CTX * ctx) {
  BIGNUM * ret = ((void *)0);
  BIGNUM * r0;
  BIGNUM * r1;
  BIGNUM * r2;
  if (d == ((void *)0) || p == ((void *)0) || q == ((void *)0))
    return ((void *)0);
  BN_CTX_start(ctx);
  r0 = BN_CTX_get(ctx);
  r1 = BN_CTX_get(ctx);
  r2 = BN_CTX_get(ctx);
  if (r2 == ((void *)0))
    goto err;
  if (!BN_sub(r1, p, BN_value_one()))
    goto err;
  if (!BN_sub(r2, q, BN_value_one()))
    goto err;
  if (!BN_mul(r0, r1, r2, ctx))
    goto err;
  ret = BN_mod_inverse(((void *)0), d, r0, ctx);
  err:
  BN_CTX_end(ctx);
  return ret;
}

c_fn BN_BLINDING * RSA_setup_blinding(RSA * rsa, BN_CTX * in_ctx) {
  BIGNUM * e;
  BN_CTX * ctx;
  BN_BLINDING * ret = ((void *)0);
  if (in_ctx == ((void *)0)) {
    if ((ctx = BN_CTX_new_ex(rsa->libctx)) == ((void *)0))
      return 0;
  } else {
    ctx = in_ctx;
  }
  BN_CTX_start(ctx);
  e = BN_CTX_get(ctx);
  if (e == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_crpt.c", 120, __func__), ERR_set_error)((4), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (rsa->e == ((void *)0)) {
    e = rsa_get_public_exp(rsa->d, rsa->p, rsa->q, ctx);
    if (e == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_crpt.c", 127, __func__), ERR_set_error)((4), (140), ((void *)0));
      goto err;
    }
  } else {
    e = rsa->e;
  }
  {
    BIGNUM * n = BN_new();
    if (n == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_crpt.c", 138, __func__), ERR_set_error)((4), ((3 | (2 << 18L))), ((void *)0));
      goto err;
    }
    BN_with_flags(n, rsa->n, 4);
    ret = BN_BLINDING_create_param(((void *)0), e, n, ctx, rsa->meth->bn_mod_exp, rsa->_method_mod_n);
    BN_free(n);
  }
  if (ret == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rsa/rsa_crpt.c", 149, __func__), ERR_set_error)((4), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  err:
  BN_CTX_end(ctx);
  if (ctx != in_ctx)
    BN_CTX_free(ctx);
  if (e != rsa->e)
    BN_free(e);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoRsa.RsaCrpt
