import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRsa.RsaMeth

open C99

c_tu_begin sourceTU "crypto/rsa/rsa_meth.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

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

c_fn RSA_METHOD * RSA_meth_new(const char * name, int flags) {
  RSA_METHOD * meth = CRYPTO_zalloc((sizeof((*meth))), "crypto/rsa/rsa_meth.c", 22);
  if (meth != ((void *)0)) {
    meth->flags = flags;
    meth->name = CRYPTO_strdup(name, "crypto/rsa/rsa_meth.c", 27);
    if (meth->name != ((void *)0))
      return meth;
    CRYPTO_free(meth, "crypto/rsa/rsa_meth.c", 31);
  }
  return ((void *)0);
}

c_fn void RSA_meth_free(RSA_METHOD * meth) {
  if (meth != ((void *)0)) {
    CRYPTO_free(meth->name, "crypto/rsa/rsa_meth.c", 40);
    CRYPTO_free(meth, "crypto/rsa/rsa_meth.c", 41);
  }
}

c_fn RSA_METHOD * RSA_meth_dup(const RSA_METHOD * meth) {
  RSA_METHOD * ret = CRYPTO_malloc((sizeof((*ret))), "crypto/rsa/rsa_meth.c", 47);
  if (ret != ((void *)0)) {
    memcpy(ret, meth, (sizeof((*meth))));
    ret->name = CRYPTO_strdup(meth->name, "crypto/rsa/rsa_meth.c", 52);
    if (ret->name != ((void *)0))
      return ret;
    CRYPTO_free(ret, "crypto/rsa/rsa_meth.c", 56);
  }
  return ((void *)0);
}

c_fn const char * RSA_meth_get0_name(const RSA_METHOD * meth) {
  return meth->name;
}

c_fn int RSA_meth_set1_name(RSA_METHOD * meth, const char * name) {
  char * tmpname = CRYPTO_strdup(name, "crypto/rsa/rsa_meth.c", 69);
  if (tmpname == ((void *)0))
    return 0;
  CRYPTO_free(meth->name, "crypto/rsa/rsa_meth.c", 74);
  meth->name = tmpname;
  return 1;
}

c_fn int RSA_meth_get_flags(const RSA_METHOD * meth) {
  return meth->flags;
}

c_fn int RSA_meth_set_flags(RSA_METHOD * meth, int flags) {
  meth->flags = flags;
  return 1;
}

c_fn void * RSA_meth_get0_app_data(const RSA_METHOD * meth) {
  return meth->app_data;
}

c_fn int RSA_meth_set0_app_data(RSA_METHOD * meth, void * app_data) {
  meth->app_data = app_data;
  return 1;
}

c_typedef int (*c2lean_fnret_1)(int, const unsigned char *, unsigned char *, RSA *, int);

c_fn c2lean_fnret_1 RSA_meth_get_pub_enc(const RSA_METHOD * meth) {
  return meth->rsa_pub_enc;
}

c_fn int RSA_meth_set_pub_enc(RSA_METHOD * meth, int (*pub_enc)(int, const unsigned char *, unsigned char *, RSA *, int)) {
  meth->rsa_pub_enc = pub_enc;
  return 1;
}

c_fn c2lean_fnret_1 RSA_meth_get_pub_dec(const RSA_METHOD * meth) {
  return meth->rsa_pub_dec;
}

c_fn int RSA_meth_set_pub_dec(RSA_METHOD * meth, int (*pub_dec)(int, const unsigned char *, unsigned char *, RSA *, int)) {
  meth->rsa_pub_dec = pub_dec;
  return 1;
}

c_fn c2lean_fnret_1 RSA_meth_get_priv_enc(const RSA_METHOD * meth) {
  return meth->rsa_priv_enc;
}

c_fn int RSA_meth_set_priv_enc(RSA_METHOD * meth, int (*priv_enc)(int, const unsigned char *, unsigned char *, RSA *, int)) {
  meth->rsa_priv_enc = priv_enc;
  return 1;
}

c_fn c2lean_fnret_1 RSA_meth_get_priv_dec(const RSA_METHOD * meth) {
  return meth->rsa_priv_dec;
}

c_fn int RSA_meth_set_priv_dec(RSA_METHOD * meth, int (*priv_dec)(int, const unsigned char *, unsigned char *, RSA *, int)) {
  meth->rsa_priv_dec = priv_dec;
  return 1;
}

c_typedef int (*c2lean_fnret_2)(BIGNUM *, const BIGNUM *, RSA *, BN_CTX *);

c_fn c2lean_fnret_2 RSA_meth_get_mod_exp(const RSA_METHOD * meth) {
  return meth->rsa_mod_exp;
}

c_fn int RSA_meth_set_mod_exp(RSA_METHOD * meth, int (*mod_exp)(BIGNUM *, const BIGNUM *, RSA *, BN_CTX *)) {
  meth->rsa_mod_exp = mod_exp;
  return 1;
}

c_typedef int (*c2lean_fnret_3)(BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *, BN_MONT_CTX *);

c_fn c2lean_fnret_3 RSA_meth_get_bn_mod_exp(const RSA_METHOD * meth) {
  return meth->bn_mod_exp;
}

c_fn int RSA_meth_set_bn_mod_exp(RSA_METHOD * meth, int (*bn_mod_exp)(BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *, BN_MONT_CTX *)) {
  meth->bn_mod_exp = bn_mod_exp;
  return 1;
}

c_typedef int (*c2lean_fnret_4)(RSA *);

c_fn c2lean_fnret_4 RSA_meth_get_init(const RSA_METHOD * meth) {
  return meth->init;
}

c_fn int RSA_meth_set_init(RSA_METHOD * meth, int (*init)(RSA *)) {
  meth->init = init;
  return 1;
}

c_fn c2lean_fnret_4 RSA_meth_get_finish(const RSA_METHOD * meth) {
  return meth->finish;
}

c_fn int RSA_meth_set_finish(RSA_METHOD * meth, int (*finish)(RSA *)) {
  meth->finish = finish;
  return 1;
}

c_typedef int (*c2lean_fnret_5)(int, const unsigned char *, unsigned int, unsigned char *, unsigned int *, const RSA *);

c_fn c2lean_fnret_5 RSA_meth_get_sign(const RSA_METHOD * meth) {
  return meth->rsa_sign;
}

c_fn int RSA_meth_set_sign(RSA_METHOD * meth, int (*sign)(int, const unsigned char *, unsigned int, unsigned char *, unsigned int *, const RSA *)) {
  meth->rsa_sign = sign;
  return 1;
}

c_typedef int (*c2lean_fnret_6)(int, const unsigned char *, unsigned int, const unsigned char *, unsigned int, const RSA *);

c_fn c2lean_fnret_6 RSA_meth_get_verify(const RSA_METHOD * meth) {
  return meth->rsa_verify;
}

c_fn int RSA_meth_set_verify(RSA_METHOD * meth, int (*verify)(int, const unsigned char *, unsigned int, const unsigned char *, unsigned int, const RSA *)) {
  meth->rsa_verify = verify;
  return 1;
}

c_typedef int (*c2lean_fnret_7)(RSA *, int, BIGNUM *, BN_GENCB *);

c_fn c2lean_fnret_7 RSA_meth_get_keygen(const RSA_METHOD * meth) {
  return meth->rsa_keygen;
}

c_fn int RSA_meth_set_keygen(RSA_METHOD * meth, int (*keygen)(RSA *, int, BIGNUM *, BN_GENCB *)) {
  meth->rsa_keygen = keygen;
  return 1;
}

c_typedef int (*c2lean_fnret_8)(RSA *, int, int, BIGNUM *, BN_GENCB *);

c_fn c2lean_fnret_8 RSA_meth_get_multi_prime_keygen(const RSA_METHOD * meth) {
  return meth->rsa_multi_prime_keygen;
}

c_fn int RSA_meth_set_multi_prime_keygen(RSA_METHOD * meth, int (*keygen)(RSA *, int, int, BIGNUM *, BN_GENCB *)) {
  meth->rsa_multi_prime_keygen = keygen;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoRsa.RsaMeth
