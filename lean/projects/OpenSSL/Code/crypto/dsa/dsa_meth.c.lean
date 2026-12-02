import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDsa.DsaMeth

open C99

c_tu_begin sourceTU "crypto/dsa/dsa_meth.c"


c_typedef int __int32_t;

c_typedef __int32_t int32_t;

c_typedef unsigned long size_t;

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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd struct DSA_SIG_st;

c_typedef struct DSA_SIG_st DSA_SIG;

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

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

c_fn DSA_METHOD * DSA_meth_new(const char * name, int flags) {
  DSA_METHOD * dsam = CRYPTO_zalloc((sizeof((*dsam))), "crypto/dsa/dsa_meth.c", 23);
  if (dsam != ((void *)0)) {
    dsam->flags = flags;
    dsam->name = CRYPTO_strdup(name, "crypto/dsa/dsa_meth.c", 28);
    if (dsam->name != ((void *)0))
      return dsam;
    CRYPTO_free(dsam, "crypto/dsa/dsa_meth.c", 32);
  }
  return ((void *)0);
}

c_fn void DSA_meth_free(DSA_METHOD * dsam) {
  if (dsam != ((void *)0)) {
    CRYPTO_free(dsam->name, "crypto/dsa/dsa_meth.c", 41);
    CRYPTO_free(dsam, "crypto/dsa/dsa_meth.c", 42);
  }
}

c_fn DSA_METHOD * DSA_meth_dup(const DSA_METHOD * dsam) {
  DSA_METHOD * ret = CRYPTO_malloc((sizeof((*ret))), "crypto/dsa/dsa_meth.c", 48);
  if (ret != ((void *)0)) {
    memcpy(ret, dsam, (sizeof((*dsam))));
    ret->name = CRYPTO_strdup(dsam->name, "crypto/dsa/dsa_meth.c", 53);
    if (ret->name != ((void *)0))
      return ret;
    CRYPTO_free(ret, "crypto/dsa/dsa_meth.c", 57);
  }
  return ((void *)0);
}

c_fn const char * DSA_meth_get0_name(const DSA_METHOD * dsam) {
  return dsam->name;
}

c_fn int DSA_meth_set1_name(DSA_METHOD * dsam, const char * name) {
  char * tmpname = CRYPTO_strdup(name, "crypto/dsa/dsa_meth.c", 70);
  if (tmpname == ((void *)0))
    return 0;
  CRYPTO_free(dsam->name, "crypto/dsa/dsa_meth.c", 75);
  dsam->name = tmpname;
  return 1;
}

c_fn int DSA_meth_get_flags(const DSA_METHOD * dsam) {
  return dsam->flags;
}

c_fn int DSA_meth_set_flags(DSA_METHOD * dsam, int flags) {
  dsam->flags = flags;
  return 1;
}

c_fn void * DSA_meth_get0_app_data(const DSA_METHOD * dsam) {
  return dsam->app_data;
}

c_fn int DSA_meth_set0_app_data(DSA_METHOD * dsam, void * app_data) {
  dsam->app_data = app_data;
  return 1;
}

c_typedef DSA_SIG * (*c2lean_fnret_1)(const unsigned char *, int, DSA *);

c_fn c2lean_fnret_1 DSA_meth_get_sign(const DSA_METHOD * dsam) {
  return dsam->dsa_do_sign;
}

c_fn int DSA_meth_set_sign(DSA_METHOD * dsam, DSA_SIG * (*sign)(const unsigned char *, int, DSA *)) {
  dsam->dsa_do_sign = sign;
  return 1;
}

c_typedef int (*c2lean_fnret_2)(DSA *, BN_CTX *, BIGNUM * *, BIGNUM * *);

c_fn c2lean_fnret_2 DSA_meth_get_sign_setup(const DSA_METHOD * dsam) {
  return dsam->dsa_sign_setup;
}

c_fn int DSA_meth_set_sign_setup(DSA_METHOD * dsam, int (*sign_setup)(DSA *, BN_CTX *, BIGNUM * *, BIGNUM * *)) {
  dsam->dsa_sign_setup = sign_setup;
  return 1;
}

c_typedef int (*c2lean_fnret_3)(const unsigned char *, int, DSA_SIG *, DSA *);

c_fn c2lean_fnret_3 DSA_meth_get_verify(const DSA_METHOD * dsam) {
  return dsam->dsa_do_verify;
}

c_fn int DSA_meth_set_verify(DSA_METHOD * dsam, int (*verify)(const unsigned char *, int, DSA_SIG *, DSA *)) {
  dsam->dsa_do_verify = verify;
  return 1;
}

c_typedef int (*c2lean_fnret_4)(DSA *, BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *, BN_MONT_CTX *);

c_fn c2lean_fnret_4 DSA_meth_get_mod_exp(const DSA_METHOD * dsam) {
  return dsam->dsa_mod_exp;
}

c_fn int DSA_meth_set_mod_exp(DSA_METHOD * dsam, int (*mod_exp)(DSA *, BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *, BN_MONT_CTX *)) {
  dsam->dsa_mod_exp = mod_exp;
  return 1;
}

c_typedef int (*c2lean_fnret_5)(DSA *, BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *, BN_MONT_CTX *);

c_fn c2lean_fnret_5 DSA_meth_get_bn_mod_exp(const DSA_METHOD * dsam) {
  return dsam->bn_mod_exp;
}

c_fn int DSA_meth_set_bn_mod_exp(DSA_METHOD * dsam, int (*bn_mod_exp)(DSA *, BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *, BN_MONT_CTX *)) {
  dsam->bn_mod_exp = bn_mod_exp;
  return 1;
}

c_typedef int (*c2lean_fnret_6)(DSA *);

c_fn c2lean_fnret_6 DSA_meth_get_init(const DSA_METHOD * dsam) {
  return dsam->init;
}

c_fn int DSA_meth_set_init(DSA_METHOD * dsam, int (*init)(DSA *)) {
  dsam->init = init;
  return 1;
}

c_fn c2lean_fnret_6 DSA_meth_get_finish(const DSA_METHOD * dsam) {
  return dsam->finish;
}

c_fn int DSA_meth_set_finish(DSA_METHOD * dsam, int (*finish)(DSA *)) {
  dsam->finish = finish;
  return 1;
}

c_typedef int (*c2lean_fnret_7)(DSA *, int, const unsigned char *, int, int *, unsigned long *, BN_GENCB *);

c_fn c2lean_fnret_7 DSA_meth_get_paramgen(const DSA_METHOD * dsam) {
  return dsam->dsa_paramgen;
}

c_fn int DSA_meth_set_paramgen(DSA_METHOD * dsam, int (*paramgen)(DSA *, int, const unsigned char *, int, int *, unsigned long *, BN_GENCB *)) {
  dsam->dsa_paramgen = paramgen;
  return 1;
}

c_fn c2lean_fnret_6 DSA_meth_get_keygen(const DSA_METHOD * dsam) {
  return dsam->dsa_keygen;
}

c_fn int DSA_meth_set_keygen(DSA_METHOD * dsam, int (*keygen)(DSA *)) {
  dsam->dsa_keygen = keygen;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoDsa.DsaMeth
