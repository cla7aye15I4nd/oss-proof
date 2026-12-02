import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDsa.DsaKey

open C99

c_tu_begin sourceTU "crypto/dsa/dsa_key.c"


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

c_proto void BN_with_flags(BIGNUM * dest, const BIGNUM * b, int flags);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto BIGNUM * BN_secure_new(void);

c_proto void BN_clear_free(BIGNUM * a);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_mod_exp(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx);

c_fwd struct DSA_SIG_st;

c_typedef struct DSA_SIG_st DSA_SIG;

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

c_proto int ossl_ffc_generate_private_key(BN_CTX * ctx, const FFC_PARAMS * params, int N, int s, BIGNUM * priv);

c_proto int ossl_dsa_generate_public_key(BN_CTX * ctx, const DSA * dsa, const BIGNUM * priv_key, BIGNUM * pub_key);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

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

c_proto static int dsa_keygen(DSA * dsa);

c_fn int DSA_generate_key(DSA * dsa) {
  if (dsa->meth->dsa_keygen != ((void *)0))
    return dsa->meth->dsa_keygen(dsa);
  return dsa_keygen(dsa);
}

c_fn int ossl_dsa_generate_public_key(BN_CTX * ctx, const DSA * dsa, const BIGNUM * priv_key, BIGNUM * pub_key) {
  int ret = 0;
  BIGNUM * prk = BN_new();
  if (prk == ((void *)0))
    return 0;
  BN_with_flags(prk, priv_key, 4);
  if (!BN_mod_exp(pub_key, dsa->params.g, prk, dsa->params.p, ctx))
    goto err;
  ret = 1;
  err:
  BN_clear_free(prk);
  return ret;
}

c_fn static int dsa_keygen(DSA * dsa) {
  int ok = 0;
  BN_CTX * ctx = ((void *)0);
  BIGNUM * pub_key = ((void *)0);
  BIGNUM * priv_key = ((void *)0);
  if ((ctx = BN_CTX_new_ex(dsa->libctx)) == ((void *)0))
    goto err;
  if (dsa->priv_key == ((void *)0)) {
    if ((priv_key = BN_secure_new()) == ((void *)0))
      goto err;
  } else {
    priv_key = dsa->priv_key;
  }
  if (!ossl_ffc_params_simple_validate(dsa->libctx, &dsa->params, 0, ((void *)0)))
    goto err;
  if (!ossl_ffc_generate_private_key(ctx, &dsa->params, BN_num_bits(dsa->params.q), 80, priv_key))
    goto err;
  if (dsa->pub_key == ((void *)0)) {
    if ((pub_key = BN_new()) == ((void *)0))
      goto err;
  } else {
    pub_key = dsa->pub_key;
  }
  if (!ossl_dsa_generate_public_key(ctx, dsa, priv_key, pub_key))
    goto err;
  dsa->priv_key = priv_key;
  dsa->pub_key = pub_key;
  ok = 1;
  dsa->dirty_cnt++;
  err:
  if (pub_key != dsa->pub_key)
    BN_free(pub_key);
  if (priv_key != dsa->priv_key)
    BN_free(priv_key);
  BN_CTX_free(ctx);
  return ok;
}

c_tu_end sourceTU

end OpenSSL.CryptoDsa.DsaKey
