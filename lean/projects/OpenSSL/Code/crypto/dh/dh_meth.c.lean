import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDh.DhMeth

open C99

c_tu_begin sourceTU "crypto/dh/dh_meth.c"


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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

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

c_fn DH_METHOD * DH_meth_new(const char * name, int flags) {
  DH_METHOD * dhm = CRYPTO_zalloc((sizeof((*dhm))), "crypto/dh/dh_meth.c", 22);
  if (dhm != ((void *)0)) {
    dhm->flags = flags;
    dhm->name = CRYPTO_strdup(name, "crypto/dh/dh_meth.c", 27);
    if (dhm->name != ((void *)0))
      return dhm;
    CRYPTO_free(dhm, "crypto/dh/dh_meth.c", 31);
  }
  return ((void *)0);
}

c_fn void DH_meth_free(DH_METHOD * dhm) {
  if (dhm != ((void *)0)) {
    CRYPTO_free(dhm->name, "crypto/dh/dh_meth.c", 40);
    CRYPTO_free(dhm, "crypto/dh/dh_meth.c", 41);
  }
}

c_fn DH_METHOD * DH_meth_dup(const DH_METHOD * dhm) {
  DH_METHOD * ret = CRYPTO_malloc((sizeof((*ret))), "crypto/dh/dh_meth.c", 47);
  if (ret != ((void *)0)) {
    memcpy(ret, dhm, (sizeof((*dhm))));
    ret->name = CRYPTO_strdup(dhm->name, "crypto/dh/dh_meth.c", 52);
    if (ret->name != ((void *)0))
      return ret;
    CRYPTO_free(ret, "crypto/dh/dh_meth.c", 56);
  }
  return ((void *)0);
}

c_fn const char * DH_meth_get0_name(const DH_METHOD * dhm) {
  return dhm->name;
}

c_fn int DH_meth_set1_name(DH_METHOD * dhm, const char * name) {
  char * tmpname = CRYPTO_strdup(name, "crypto/dh/dh_meth.c", 69);
  if (tmpname == ((void *)0))
    return 0;
  CRYPTO_free(dhm->name, "crypto/dh/dh_meth.c", 74);
  dhm->name = tmpname;
  return 1;
}

c_fn int DH_meth_get_flags(const DH_METHOD * dhm) {
  return dhm->flags;
}

c_fn int DH_meth_set_flags(DH_METHOD * dhm, int flags) {
  dhm->flags = flags;
  return 1;
}

c_fn void * DH_meth_get0_app_data(const DH_METHOD * dhm) {
  return dhm->app_data;
}

c_fn int DH_meth_set0_app_data(DH_METHOD * dhm, void * app_data) {
  dhm->app_data = app_data;
  return 1;
}

c_typedef int (*c2lean_fnret_1)(DH *);

c_fn c2lean_fnret_1 DH_meth_get_generate_key(const DH_METHOD * dhm) {
  return dhm->generate_key;
}

c_fn int DH_meth_set_generate_key(DH_METHOD * dhm, int (*generate_key)(DH *)) {
  dhm->generate_key = generate_key;
  return 1;
}

c_typedef int (*c2lean_fnret_2)(unsigned char *, const BIGNUM *, DH *);

c_fn c2lean_fnret_2 DH_meth_get_compute_key(const DH_METHOD * dhm) {
  return dhm->compute_key;
}

c_fn int DH_meth_set_compute_key(DH_METHOD * dhm, int (*compute_key)(unsigned char *, const BIGNUM *, DH *)) {
  dhm->compute_key = compute_key;
  return 1;
}

c_typedef int (*c2lean_fnret_3)(const DH *, BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *, BN_MONT_CTX *);

c_fn c2lean_fnret_3 DH_meth_get_bn_mod_exp(const DH_METHOD * dhm) {
  return dhm->bn_mod_exp;
}

c_fn int DH_meth_set_bn_mod_exp(DH_METHOD * dhm, int (*bn_mod_exp)(const DH *, BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *, BN_MONT_CTX *)) {
  dhm->bn_mod_exp = bn_mod_exp;
  return 1;
}

c_fn c2lean_fnret_1 DH_meth_get_init(const DH_METHOD * dhm) {
  return dhm->init;
}

c_fn int DH_meth_set_init(DH_METHOD * dhm, int (*init)(DH *)) {
  dhm->init = init;
  return 1;
}

c_fn c2lean_fnret_1 DH_meth_get_finish(const DH_METHOD * dhm) {
  return dhm->finish;
}

c_fn int DH_meth_set_finish(DH_METHOD * dhm, int (*finish)(DH *)) {
  dhm->finish = finish;
  return 1;
}

c_typedef int (*c2lean_fnret_4)(DH *, int, int, BN_GENCB *);

c_fn c2lean_fnret_4 DH_meth_get_generate_params(const DH_METHOD * dhm) {
  return dhm->generate_params;
}

c_fn int DH_meth_set_generate_params(DH_METHOD * dhm, int (*generate_params)(DH *, int, int, BN_GENCB *)) {
  dhm->generate_params = generate_params;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoDh.DhMeth
