import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRsa.RsaMp

open C99

c_tu_begin sourceTU "crypto/rsa/rsa_mp.c"


c_typedef int __int32_t;

c_typedef __int32_t int32_t;

c_typedef unsigned long size_t;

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

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto BN_CTX * BN_CTX_new(void);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_secure_new(void);

c_proto void BN_clear_free(BIGNUM * a);

c_proto int BN_mul(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto void BN_free(BIGNUM * a);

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

c_proto void ossl_rsa_multip_info_free_ex(RSA_PRIME_INFO * pinfo);

c_fn void ossl_rsa_multip_info_free_ex(RSA_PRIME_INFO * pinfo) {
  BN_clear_free(pinfo->pp);
  CRYPTO_free(pinfo, "crypto/rsa/rsa_mp.c", 19);
}

c_fn void ossl_rsa_multip_info_free(RSA_PRIME_INFO * pinfo) {
  BN_clear_free(pinfo->r);
  BN_clear_free(pinfo->d);
  BN_clear_free(pinfo->t);
  ossl_rsa_multip_info_free_ex(pinfo);
}

c_fn RSA_PRIME_INFO * ossl_rsa_multip_info_new(void) {
  RSA_PRIME_INFO * pinfo;
  if ((pinfo = CRYPTO_zalloc((sizeof(RSA_PRIME_INFO)), "crypto/rsa/rsa_mp.c", 36)) == ((void *)0))
    return ((void *)0);
  if ((pinfo->r = BN_secure_new()) == ((void *)0))
    goto err;
  if ((pinfo->d = BN_secure_new()) == ((void *)0))
    goto err;
  if ((pinfo->t = BN_secure_new()) == ((void *)0))
    goto err;
  if ((pinfo->pp = BN_secure_new()) == ((void *)0))
    goto err;
  return pinfo;
  err:
  BN_free(pinfo->r);
  BN_free(pinfo->d);
  BN_free(pinfo->t);
  BN_free(pinfo->pp);
  CRYPTO_free(pinfo, "crypto/rsa/rsa_mp.c", 54);
  return ((void *)0);
}

c_fn int ossl_rsa_multip_calc_product(RSA * rsa) {
  RSA_PRIME_INFO * pinfo;
  BIGNUM * p1 = ((void *)0);
  BIGNUM * p2 = ((void *)0);
  BN_CTX * ctx = ((void *)0);
  int i;
  int rv = 0;
  int ex_primes;
  if ((ex_primes = sk_RSA_PRIME_INFO_num(rsa->prime_infos)) <= 0) {
    goto err;
  }
  if ((ctx = BN_CTX_new()) == ((void *)0))
    goto err;
  p1 = rsa->p;
  p2 = rsa->q;
  for (i = 0; i < ex_primes; i++) {
    pinfo = sk_RSA_PRIME_INFO_value(rsa->prime_infos, i);
    if (pinfo->pp == ((void *)0)) {
      pinfo->pp = BN_secure_new();
      if (pinfo->pp == ((void *)0))
        goto err;
    }
    if (BN_num_bits(p1) > 16384 || BN_num_bits(p2) > 16384) {
      (ERR_new(), ERR_set_debug("crypto/rsa/rsa_mp.c", 87, __func__), ERR_set_error)((4), (167), ((void *)0));
      goto err;
    }
    if (!BN_mul(pinfo->pp, p1, p2, ctx))
      goto err;
    p1 = pinfo->pp;
    p2 = pinfo->r;
  }
  rv = 1;
  err:
  BN_CTX_free(ctx);
  return rv;
}

c_fn int ossl_rsa_multip_cap(int bits) {
  int cap = 5;
  if (bits < 1024)
    cap = 2;
  else
    if (bits < 4096)
      cap = 3;
    else
      if (bits < 8192)
        cap = 4;
  if (cap > 5)
    cap = 5;
  return cap;
}

c_tu_end sourceTU

end OpenSSL.CryptoRsa.RsaMp
