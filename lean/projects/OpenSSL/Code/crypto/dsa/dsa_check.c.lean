import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDsa.DsaCheck

open C99

c_tu_begin sourceTU "crypto/dsa/dsa_check.c"


c_typedef unsigned long size_t;

c_typedef int __int32_t;

c_typedef __int32_t int32_t;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct bn_mont_ctx_st;

c_typedef struct bn_mont_ctx_st BN_MONT_CTX;

c_fwd struct bn_gencb_st;

c_typedef struct bn_gencb_st BN_GENCB;

c_fwd struct dsa_st;

c_typedef struct dsa_st DSA;

c_fwd struct dsa_method;

c_typedef struct dsa_method DSA_METHOD;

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

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto void BN_free(BIGNUM * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_fwd struct DSA_SIG_st;

c_typedef struct DSA_SIG_st DSA_SIG;

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct ffc_params_st {
  BIGNUM * p;
  BIGNUM * q;
  BIGNUM * g;
  BIGNUM * j;
  unsigned char * seed;
  size_t seedlen;
  int pcounter;
  int nid;
  int gindex;
  int h;
  unsigned int flags;
  const char * mdname;
  const char * mdprops;
  int keylength;
};

c_typedef struct ffc_params_st FFC_PARAMS;

c_proto int ossl_ffc_params_simple_validate(OSSL_LIB_CTX * libctx, const FFC_PARAMS * params, int paramstype, int * res);

c_proto int ossl_ffc_params_full_validate(OSSL_LIB_CTX * libctx, const FFC_PARAMS * params, int paramstype, int * res);

c_proto int ossl_ffc_validate_public_key(const FFC_PARAMS * params, const BIGNUM * pub_key, int * ret);

c_proto int ossl_ffc_validate_public_key_partial(const FFC_PARAMS * params, const BIGNUM * pub_key, int * ret);

c_proto int ossl_ffc_validate_private_key(const BIGNUM * upper, const BIGNUM * priv_key, int * ret);

c_struct dsa_st {
  int pad;
  int32_t version;
  FFC_PARAMS params;
  BIGNUM * pub_key;
  BIGNUM * priv_key;
  int flags;
  BN_MONT_CTX * method_mont_p;
  CRYPTO_REF_COUNT references;
  CRYPTO_EX_DATA ex_data;
  const DSA_METHOD * meth;
  CRYPTO_RWLOCK * lock;
  OSSL_LIB_CTX * libctx;
  size_t dirty_cnt;
};

c_struct DSA_SIG_st {
  BIGNUM * r;
  BIGNUM * s;
};

c_struct dsa_method {
  char * name;
  DSA_SIG * (*dsa_do_sign)(const unsigned char *, int, DSA *);
  int (*dsa_sign_setup)(DSA *, BN_CTX *, BIGNUM * *, BIGNUM * *);
  int (*dsa_do_verify)(const unsigned char *, int, DSA_SIG *, DSA *);
  int (*dsa_mod_exp)(DSA *, BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *, BN_MONT_CTX *);
  int (*bn_mod_exp)(DSA *, BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *, BN_MONT_CTX *);
  int (*init)(DSA *);
  int (*finish)(DSA *);
  int flags;
  void * app_data;
  int (*dsa_paramgen)(DSA *, int, const unsigned char *, int, int *, unsigned long *, BN_GENCB *);
  int (*dsa_keygen)(DSA *);
};

c_proto int ossl_dsa_generate_public_key(BN_CTX * ctx, const DSA * dsa, const BIGNUM * priv_key, BIGNUM * pub_key);

c_fn static int dsa_precheck_params(const DSA * dsa, int * ret) {
  if (dsa->params.p == ((void *)0) || dsa->params.q == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dsa/dsa_check.c", 25, __func__), ERR_set_error)((10), (114), ((void *)0));
    *ret = 2048;
    return 0;
  }
  if (BN_num_bits(dsa->params.p) > 10000) {
    (ERR_new(), ERR_set_debug("crypto/dsa/dsa_check.c", 31, __func__), ERR_set_error)((10), (103), ((void *)0));
    *ret = 2048;
    return 0;
  }
  if (BN_num_bits(dsa->params.q) >= BN_num_bits(dsa->params.p)) {
    (ERR_new(), ERR_set_debug("crypto/dsa/dsa_check.c", 37, __func__), ERR_set_error)((10), (102), ((void *)0));
    *ret = 2048;
    return 0;
  }
  return 1;
}

c_fn int ossl_dsa_check_params(const DSA * dsa, int checktype, int * ret) {
  if (!dsa_precheck_params(dsa, ret))
    return 0;
  if (checktype == 1)
    return ossl_ffc_params_simple_validate(dsa->libctx, &dsa->params, 0, ret);
  else
    return ossl_ffc_params_full_validate(dsa->libctx, &dsa->params, 0, ret);
}

c_fn int ossl_dsa_check_pub_key(const DSA * dsa, const BIGNUM * pub_key, int * ret) {
  if (!dsa_precheck_params(dsa, ret))
    return 0;
  return ossl_ffc_validate_public_key(&dsa->params, pub_key, ret) && *ret == 0;
}

c_fn int ossl_dsa_check_pub_key_partial(const DSA * dsa, const BIGNUM * pub_key, int * ret) {
  if (!dsa_precheck_params(dsa, ret))
    return 0;
  return ossl_ffc_validate_public_key_partial(&dsa->params, pub_key, ret) && *ret == 0;
}

c_fn int ossl_dsa_check_priv_key(const DSA * dsa, const BIGNUM * priv_key, int * ret) {
  *ret = 0;
  if (!dsa_precheck_params(dsa, ret))
    return 0;
  return ossl_ffc_validate_private_key(dsa->params.q, priv_key, ret);
}

c_fn int ossl_dsa_check_pairwise(const DSA * dsa) {
  int ret = 0;
  BN_CTX * ctx = ((void *)0);
  BIGNUM * pub_key = ((void *)0);
  if (!dsa_precheck_params(dsa, &ret))
    return 0;
  if (dsa->params.g == ((void *)0) || dsa->priv_key == ((void *)0) || dsa->pub_key == ((void *)0))
    return 0;
  ctx = BN_CTX_new_ex(dsa->libctx);
  if (ctx == ((void *)0))
    goto err;
  pub_key = BN_new();
  if (pub_key == ((void *)0))
    goto err;
  if (!ossl_dsa_generate_public_key(ctx, dsa, dsa->priv_key, pub_key))
    goto err;
  ret = BN_cmp(pub_key, dsa->pub_key) == 0;
  err:
  BN_free(pub_key);
  BN_CTX_free(ctx);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoDsa.DsaCheck
