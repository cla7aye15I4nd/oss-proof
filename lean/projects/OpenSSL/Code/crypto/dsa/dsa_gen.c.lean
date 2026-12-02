import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDsa.DsaGen

open C99

c_tu_begin sourceTU "crypto/dsa/dsa_gen.c"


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

c_proto int ossl_ffc_params_set_validate_params(FFC_PARAMS * params, const unsigned char * seed, size_t seedlen, int counter);

c_proto int ossl_ffc_params_FIPS186_4_generate(OSSL_LIB_CTX * libctx, FFC_PARAMS * params, int type, size_t L, size_t N, int * res, BN_GENCB * cb);

c_proto int ossl_ffc_params_FIPS186_2_generate(OSSL_LIB_CTX * libctx, FFC_PARAMS * params, int type, size_t L, size_t N, int * res, BN_GENCB * cb);

c_proto int ossl_dsa_generate_ffc_parameters(DSA * dsa, int type, int pbits, int qbits, BN_GENCB * cb);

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

c_fn int ossl_dsa_generate_ffc_parameters(DSA * dsa, int type, int pbits, int qbits, BN_GENCB * cb) {
  int ret = 0;
  int res;
  if (type == 1)
    ret = ossl_ffc_params_FIPS186_2_generate(dsa->libctx, &dsa->params, 0, pbits, qbits, &res, cb);
  else
    ret = ossl_ffc_params_FIPS186_4_generate(dsa->libctx, &dsa->params, 0, pbits, qbits, &res, cb);
  if (ret > 0)
    dsa->dirty_cnt++;
  return ret;
}

c_fn int DSA_generate_parameters_ex(DSA * dsa, int bits, const unsigned char * seed_in, int seed_len, int * counter_ret, unsigned long * h_ret, BN_GENCB * cb) {
  if (dsa->meth->dsa_paramgen)
    return dsa->meth->dsa_paramgen(dsa, bits, seed_in, seed_len, counter_ret, h_ret, cb);
  if (seed_in != ((void *)0) && !ossl_ffc_params_set_validate_params(&dsa->params, seed_in, seed_len, -1))
    return 0;
  if (bits < 2048 && seed_len <= 20) {
    if (!ossl_dsa_generate_ffc_parameters(dsa, 1, bits, 160, cb))
      return 0;
  } else {
    if (!ossl_dsa_generate_ffc_parameters(dsa, 0, bits, 0, cb))
      return 0;
  }
  if (counter_ret != ((void *)0))
    *counter_ret = dsa->params.pcounter;
  if (h_ret != ((void *)0))
    *h_ret = dsa->params.h;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoDsa.DsaGen
