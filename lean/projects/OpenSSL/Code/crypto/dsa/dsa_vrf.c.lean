import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDsa.DsaVrf

open C99

c_tu_begin sourceTU "crypto/dsa/dsa_vrf.c"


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

c_fn int DSA_do_verify(const unsigned char * dgst, int dgst_len, DSA_SIG * sig, DSA * dsa) {
  return dsa->meth->dsa_do_verify(dgst, dgst_len, sig, dsa);
}

c_tu_end sourceTU

end OpenSSL.CryptoDsa.DsaVrf
