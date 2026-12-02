import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDh.DhRfc5114

open C99

c_tu_begin sourceTU "crypto/dh/dh_rfc5114.c"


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

c_fwd struct dh_st;

c_typedef struct dh_st DH;

c_fwd struct dh_method;

c_typedef struct dh_method DH_METHOD;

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

c_proto BIGNUM * BN_dup(const BIGNUM * a);

c_proto extern DH * DH_new(void);

c_proto extern void DH_free(DH * dh);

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

c_struct dh_st {
  int pad;
  int version;
  FFC_PARAMS params;
  int32_t length;
  BIGNUM * pub_key;
  BIGNUM * priv_key;
  int flags;
  BN_MONT_CTX * method_mont_p;
  CRYPTO_REF_COUNT references;
  CRYPTO_EX_DATA ex_data;
  OSSL_LIB_CTX * libctx;
  const DH_METHOD * meth;
  CRYPTO_RWLOCK * lock;
  size_t dirty_cnt;
};

c_struct dh_method {
  char * name;
  int (*generate_key)(DH *);
  int (*compute_key)(unsigned char *, const BIGNUM *, DH *);
  int (*bn_mod_exp)(const DH *, BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *, BN_MONT_CTX *);
  int (*init)(DH *);
  int (*finish)(DH *);
  int flags;
  char * app_data;
  int (*generate_params)(DH *, int, int, BN_GENCB *);
};

c_global extern const BIGNUM ossl_bignum_dh1024_160_p;

c_global extern const BIGNUM ossl_bignum_dh1024_160_q;

c_global extern const BIGNUM ossl_bignum_dh1024_160_g;

c_global extern const BIGNUM ossl_bignum_dh2048_224_p;

c_global extern const BIGNUM ossl_bignum_dh2048_224_q;

c_global extern const BIGNUM ossl_bignum_dh2048_224_g;

c_global extern const BIGNUM ossl_bignum_dh2048_256_p;

c_global extern const BIGNUM ossl_bignum_dh2048_256_q;

c_global extern const BIGNUM ossl_bignum_dh2048_256_g;

c_fn DH * DH_get_1024_160(void) {
  DH * dh = DH_new();
  if (dh == ((void *)0))
    return ((void *)0);
  dh->params.p = BN_dup(&ossl_bignum_dh1024_160_p);
  dh->params.g = BN_dup(&ossl_bignum_dh1024_160_g);
  dh->params.q = BN_dup(&ossl_bignum_dh1024_160_q);
  if (dh->params.p == ((void *)0) || dh->params.q == ((void *)0) || dh->params.g == ((void *)0)) {
    DH_free(dh);
    return ((void *)0);
  }
  return dh;
}

c_fn DH * DH_get_2048_224(void) {
  DH * dh = DH_new();
  if (dh == ((void *)0))
    return ((void *)0);
  dh->params.p = BN_dup(&ossl_bignum_dh2048_224_p);
  dh->params.g = BN_dup(&ossl_bignum_dh2048_224_g);
  dh->params.q = BN_dup(&ossl_bignum_dh2048_224_q);
  if (dh->params.p == ((void *)0) || dh->params.q == ((void *)0) || dh->params.g == ((void *)0)) {
    DH_free(dh);
    return ((void *)0);
  }
  return dh;
}

c_fn DH * DH_get_2048_256(void) {
  DH * dh = DH_new();
  if (dh == ((void *)0))
    return ((void *)0);
  dh->params.p = BN_dup(&ossl_bignum_dh2048_256_p);
  dh->params.g = BN_dup(&ossl_bignum_dh2048_256_g);
  dh->params.q = BN_dup(&ossl_bignum_dh2048_256_q);
  if (dh->params.p == ((void *)0) || dh->params.q == ((void *)0) || dh->params.g == ((void *)0)) {
    DH_free(dh);
    return ((void *)0);
  }
  return dh;
}

c_tu_end sourceTU

end OpenSSL.CryptoDh.DhRfc5114
