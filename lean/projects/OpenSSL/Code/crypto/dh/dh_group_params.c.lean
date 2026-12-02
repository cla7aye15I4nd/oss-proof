import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDh.DhGroupParams

open C99

c_tu_begin sourceTU "crypto/dh/dh_group_params.c"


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

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto extern int DH_get_nid(const DH * dh);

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

c_fwd struct dh_named_group_st;

c_typedef struct dh_named_group_st DH_NAMED_GROUP;

c_proto const DH_NAMED_GROUP * ossl_ffc_uid_to_dh_named_group(int uid);

c_proto const DH_NAMED_GROUP * ossl_ffc_numbers_to_dh_named_group(const BIGNUM * p, const BIGNUM * q, const BIGNUM * g);

c_proto int ossl_ffc_named_group_get_uid(const DH_NAMED_GROUP * group);

c_proto int ossl_ffc_named_group_get_keylength(const DH_NAMED_GROUP * group);

c_proto const BIGNUM * ossl_ffc_named_group_get_q(const DH_NAMED_GROUP * group);

c_proto int ossl_ffc_named_group_set(FFC_PARAMS * ffc, const DH_NAMED_GROUP * group);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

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

c_proto DH * ossl_dh_new_by_nid_ex(OSSL_LIB_CTX * libctx, int nid);

c_proto DH * ossl_dh_new_ex(OSSL_LIB_CTX * libctx);

c_fn static DH * dh_param_init(OSSL_LIB_CTX * libctx, const DH_NAMED_GROUP * group) {
  DH * dh = ossl_dh_new_ex(libctx);
  if (dh == ((void *)0))
    return ((void *)0);
  ossl_ffc_named_group_set(&dh->params, group);
  dh->params.nid = ossl_ffc_named_group_get_uid(group);
  dh->dirty_cnt++;
  return dh;
}

c_fn DH * ossl_dh_new_by_nid_ex(OSSL_LIB_CTX * libctx, int nid) {
  const DH_NAMED_GROUP * group;
  if ((group = ossl_ffc_uid_to_dh_named_group(nid)) != ((void *)0))
    return dh_param_init(libctx, group);
  (ERR_new(), ERR_set_debug("crypto/dh/dh_group_params.c", 47, __func__), ERR_set_error)((5), (114), ((void *)0));
  return ((void *)0);
}

c_fn DH * DH_new_by_nid(int nid) {
  return ossl_dh_new_by_nid_ex(((void *)0), nid);
}

c_fn void ossl_dh_cache_named_group(DH * dh) {
  const DH_NAMED_GROUP * group;
  if (dh == ((void *)0))
    return;
  dh->params.nid = 0;
  if (dh->params.p == ((void *)0) || dh->params.g == ((void *)0))
    return;
  if ((group = ossl_ffc_numbers_to_dh_named_group(dh->params.p, dh->params.q, dh->params.g)) != ((void *)0)) {
    if (dh->params.q == ((void *)0))
      dh->params.q = (BIGNUM *)ossl_ffc_named_group_get_q(group);
    dh->params.nid = ossl_ffc_named_group_get_uid(group);
    dh->params.keylength = ossl_ffc_named_group_get_keylength(group);
    dh->dirty_cnt++;
  }
}

c_fn int ossl_dh_is_named_safe_prime_group(const DH * dh) {
  int id = DH_get_nid(dh);
  return (id > 3);
}

c_fn int DH_get_nid(const DH * dh) {
  if (dh == ((void *)0))
    return 0;
  return dh->params.nid;
}

c_tu_end sourceTU

end OpenSSL.CryptoDh.DhGroupParams
