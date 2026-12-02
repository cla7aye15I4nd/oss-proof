import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.EcCtrl

open C99

c_tu_begin sourceTU "crypto/evp/ec_ctrl.c"


c_typedef unsigned long size_t;

c_global extern const char *const OSSL_EXCHANGE_PARAM_ec_ecdh_cofactor_mode;

c_global extern const char *const OSSL_EXCHANGE_PARAM_kdf_outlen;

c_global extern const char *const OSSL_EXCHANGE_PARAM_kdf_ukm;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_pkey_asn1_method_st;

c_typedef struct evp_pkey_asn1_method_st EVP_PKEY_ASN1_METHOD;

c_fwd struct evp_pkey_ctx_st;

c_typedef struct evp_pkey_ctx_st EVP_PKEY_CTX;

c_fwd struct evp_keymgmt_st;

c_typedef struct evp_keymgmt_st EVP_KEYMGMT;

c_fwd struct evp_keyexch_st;

c_typedef struct evp_keyexch_st EVP_KEYEXCH;

c_fwd struct evp_signature_st;

c_typedef struct evp_signature_st EVP_SIGNATURE;

c_fwd struct evp_asym_cipher_st;

c_typedef struct evp_asym_cipher_st EVP_ASYM_CIPHER;

c_fwd struct evp_kem_st;

c_typedef struct evp_kem_st EVP_KEM;

c_fwd struct dh_st;

c_fwd struct dsa_st;

c_fwd struct rsa_st;

c_fwd struct ec_key_st;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto OSSL_PARAM OSSL_PARAM_construct_int(const char * key, int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_size_t(const char * key, size_t * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_ptr(const char * key, void * * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_typedef_fn void * OSSL_FUNC_digest_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_digest_init_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_digest_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_digest_squeeze_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_digest_digest_fn(void *, const unsigned char *, size_t, unsigned char *, size_t *, size_t);

c_typedef_fn void OSSL_FUNC_digest_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_digest_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_digest_copyctx_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_digest_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_digest_serialize_fn(void *, unsigned char *, size_t *);

c_typedef_fn int OSSL_FUNC_digest_deserialize_fn(void *, const unsigned char *, size_t);

c_proto int EVP_PKEY_CTX_ctrl(EVP_PKEY_CTX * ctx, int keytype, int optype, int cmd, int p1, void * p2);

c_typedef_fn int EVP_PKEY_gen_cb(EVP_PKEY_CTX *);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fwd struct ecx_key_st;

c_typedef struct ecx_key_st ECX_KEY;

c_typedef enum { ECX_KEY_TYPE_X25519, ECX_KEY_TYPE_X448, ECX_KEY_TYPE_ED25519, ECX_KEY_TYPE_ED448 } ECX_KEY_TYPE;

c_struct ecx_key_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
  unsigned int haspubkey : 1;
  unsigned char pubkey[57];
  unsigned char * privkey;
  size_t keylen;
  ECX_KEY_TYPE type;
  CRYPTO_REF_COUNT references;
};

c_struct evp_pkey_ctx_st {
  int operation;
  OSSL_LIB_CTX * libctx;
  char * propquery;
  const char * keytype;
  EVP_KEYMGMT * keymgmt;
  union {
    struct {
      void * genctx;
    } keymgmt;
    struct {
      EVP_KEYEXCH * exchange;
      void * algctx;
    } kex;
    struct {
      EVP_SIGNATURE * signature;
      void * algctx;
    } sig;
    struct {
      EVP_ASYM_CIPHER * cipher;
      void * algctx;
    } ciph;
    struct {
      EVP_KEM * kem;
      void * algctx;
    } encap;
  } op;
  struct {
    char * dist_id_name;
    void * dist_id;
    size_t dist_id_len;
    unsigned int dist_id_set : 1;
  } cached_parameters;
  void * app_data;
  EVP_PKEY_gen_cb * pkey_gencb;
  int * keygen_info;
  int keygen_info_count;
  int legacy_keytype;
  EVP_PKEY * pkey;
  EVP_PKEY * peerkey;
  void * data;
  BIGNUM * rsa_pubexp;
};

c_struct evp_md_st {
  int type;
  int pkey_type;
  int md_size;
  unsigned long flags;
  int origin;
  int block_size;
  int name_id;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_digest_newctx_fn * newctx;
  OSSL_FUNC_digest_init_fn * dinit;
  OSSL_FUNC_digest_update_fn * dupdate;
  OSSL_FUNC_digest_final_fn * dfinal;
  OSSL_FUNC_digest_squeeze_fn * dsqueeze;
  OSSL_FUNC_digest_digest_fn * digest;
  OSSL_FUNC_digest_freectx_fn * freectx;
  OSSL_FUNC_digest_copyctx_fn * copyctx;
  OSSL_FUNC_digest_dupctx_fn * dupctx;
  OSSL_FUNC_digest_get_params_fn * get_params;
  OSSL_FUNC_digest_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_digest_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_digest_gettable_params_fn * gettable_params;
  OSSL_FUNC_digest_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_digest_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_digest_serialize_fn * serialize;
  OSSL_FUNC_digest_deserialize_fn * deserialize;
};

c_fwd struct stack_st_OP_CACHE_ELEM;

c_union legacy_pkey_st {
  void * ptr;
  struct rsa_st * rsa;
  struct dsa_st * dsa;
  struct dh_st * dh;
  struct ec_key_st * ec;
  ECX_KEY * ecx;
};

c_fwd struct stack_st_X509_ATTRIBUTE;

c_struct evp_pkey_st {
  int type;
  int save_type;
  const EVP_PKEY_ASN1_METHOD * ameth;
  union legacy_pkey_st pkey;
  union legacy_pkey_st legacy_cache_pkey;
  CRYPTO_REF_COUNT references;
  CRYPTO_RWLOCK * lock;
  struct stack_st_X509_ATTRIBUTE * attributes;
  int save_parameters;
  CRYPTO_EX_DATA ex_data;
  EVP_KEYMGMT * keymgmt;
  void * keydata;
  size_t dirty_cnt;
  struct stack_st_OP_CACHE_ELEM * operation_cache;
  size_t dirty_cnt_copy;
  struct {
    int bits;
    int security_bits;
    int security_category;
    int size;
  } cache;
};

c_proto int evp_pkey_ctx_set_params_strict(EVP_PKEY_CTX * ctx, OSSL_PARAM * params);

c_proto int evp_pkey_ctx_get_params_strict(EVP_PKEY_CTX * ctx, OSSL_PARAM * params);

c_fn static inline int evp_pkey_ctx_getset_ecdh_param_checks(const EVP_PKEY_CTX * ctx) {
  if (ctx == ((void *)0) || !(((ctx)->operation & ((1 << 11))) != 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/ec_ctrl.c", 26, __func__), ERR_set_error)((6), (147), ((void *)0));
    return -2;
  }
  if (((ctx)->keymgmt == ((void *)0)) && ctx->legacy_keytype != 408)
    return -1;
  return 1;
}

c_fn int EVP_PKEY_CTX_set_ecdh_cofactor_mode(EVP_PKEY_CTX * ctx, int cofactor_mode) {
  int ret;
  OSSL_PARAM params[2];
  OSSL_PARAM * p = params;
  ret = evp_pkey_ctx_getset_ecdh_param_checks(ctx);
  if (ret != 1)
    return ret;
  if (cofactor_mode < -1 || cofactor_mode > 1) {
    return -2;
  }
  *p++ = OSSL_PARAM_construct_int(OSSL_EXCHANGE_PARAM_ec_ecdh_cofactor_mode, &cofactor_mode);
  *p++ = OSSL_PARAM_construct_end();
  ret = evp_pkey_ctx_set_params_strict(ctx, params);
  if (ret == -2)
    (ERR_new(), ERR_set_debug("crypto/evp/ec_ctrl.c", 65, __func__), ERR_set_error)((6), (147), ((void *)0));
  return ret;
}

c_fn int EVP_PKEY_CTX_get_ecdh_cofactor_mode(EVP_PKEY_CTX * ctx) {
  int ret;
  int mode;
  OSSL_PARAM params[2];
  OSSL_PARAM * p = params;
  ret = evp_pkey_ctx_getset_ecdh_param_checks(ctx);
  if (ret != 1)
    return ret;
  *p++ = OSSL_PARAM_construct_int(OSSL_EXCHANGE_PARAM_ec_ecdh_cofactor_mode, &mode);
  *p++ = OSSL_PARAM_construct_end();
  ret = evp_pkey_ctx_get_params_strict(ctx, params);
  switch (ret) {
  case -2:
    (ERR_new(), ERR_set_debug("crypto/evp/ec_ctrl.c", 86, __func__), ERR_set_error)((6), (147), ((void *)0));
  break;
  case 1:
    ret = mode;
  if (mode < 0 || mode > 1) {
    ret = -1;
  }
  break;
  default:
    ret = -1;
  break;
  }
  return ret;
}

c_fn int EVP_PKEY_CTX_set_ecdh_kdf_type(EVP_PKEY_CTX * ctx, int kdf) {
  return EVP_PKEY_CTX_ctrl(ctx, 408, (1 << 11), (4096 + 4), kdf, ((void *)0));
}

c_fn int EVP_PKEY_CTX_get_ecdh_kdf_type(EVP_PKEY_CTX * ctx) {
  return EVP_PKEY_CTX_ctrl(ctx, 408, (1 << 11), (4096 + 4), -2, ((void *)0));
}

c_fn int EVP_PKEY_CTX_set_ecdh_kdf_md(EVP_PKEY_CTX * ctx, const EVP_MD * md) {
  return EVP_PKEY_CTX_ctrl(ctx, 408, (1 << 11), (4096 + 5), 0, (void *)(md));
}

c_fn int EVP_PKEY_CTX_get_ecdh_kdf_md(EVP_PKEY_CTX * ctx, const EVP_MD * * pmd) {
  return EVP_PKEY_CTX_ctrl(ctx, 408, (1 << 11), (4096 + 6), 0, (void *)(pmd));
}

c_fn int EVP_PKEY_CTX_set_ecdh_kdf_outlen(EVP_PKEY_CTX * ctx, int outlen) {
  int ret;
  size_t len = outlen;
  OSSL_PARAM params[2];
  OSSL_PARAM * p = params;
  ret = evp_pkey_ctx_getset_ecdh_param_checks(ctx);
  if (ret != 1)
    return ret;
  if (outlen <= 0) {
    return -2;
  }
  *p++ = OSSL_PARAM_construct_size_t(OSSL_EXCHANGE_PARAM_kdf_outlen, &len);
  *p++ = OSSL_PARAM_construct_end();
  ret = evp_pkey_ctx_set_params_strict(ctx, params);
  if (ret == -2)
    (ERR_new(), ERR_set_debug("crypto/evp/ec_ctrl.c", 171, __func__), ERR_set_error)((6), (147), ((void *)0));
  return ret;
}

c_fn int EVP_PKEY_CTX_get_ecdh_kdf_outlen(EVP_PKEY_CTX * ctx, int * plen) {
  size_t len = (2147483647 * 2U + 1U);
  int ret;
  OSSL_PARAM params[2];
  OSSL_PARAM * p = params;
  ret = evp_pkey_ctx_getset_ecdh_param_checks(ctx);
  if (ret != 1)
    return ret;
  *p++ = OSSL_PARAM_construct_size_t(OSSL_EXCHANGE_PARAM_kdf_outlen, &len);
  *p++ = OSSL_PARAM_construct_end();
  ret = evp_pkey_ctx_get_params_strict(ctx, params);
  switch (ret) {
  case -2:
    (ERR_new(), ERR_set_debug("crypto/evp/ec_ctrl.c", 193, __func__), ERR_set_error)((6), (147), ((void *)0));
  break;
  case 1:
    if (len <= 2147483647)
      *plen = (int)len;
    else
      ret = -1;
  break;
  default:
    ret = -1;
  break;
  }
  return ret;
}

c_fn int EVP_PKEY_CTX_set0_ecdh_kdf_ukm(EVP_PKEY_CTX * ctx, unsigned char * ukm, int len) {
  int ret;
  OSSL_PARAM params[2];
  OSSL_PARAM * p = params;
  ret = evp_pkey_ctx_getset_ecdh_param_checks(ctx);
  if (ret != 1)
    return ret;
  *p++ = OSSL_PARAM_construct_octet_string(OSSL_EXCHANGE_PARAM_kdf_ukm, (void *)ukm, (size_t)len);
  *p++ = OSSL_PARAM_construct_end();
  ret = evp_pkey_ctx_set_params_strict(ctx, params);
  switch (ret) {
  case -2:
    (ERR_new(), ERR_set_debug("crypto/evp/ec_ctrl.c", 231, __func__), ERR_set_error)((6), (147), ((void *)0));
  break;
  case 1:
    CRYPTO_free(ukm, "crypto/evp/ec_ctrl.c", 234);
  break;
  }
  return ret;
}

c_fn int EVP_PKEY_CTX_get0_ecdh_kdf_ukm(EVP_PKEY_CTX * ctx, unsigned char * * pukm) {
  size_t ukmlen;
  int ret;
  OSSL_PARAM params[2];
  OSSL_PARAM * p = params;
  ret = evp_pkey_ctx_getset_ecdh_param_checks(ctx);
  if (ret != 1)
    return ret;
  *p++ = OSSL_PARAM_construct_octet_ptr(OSSL_EXCHANGE_PARAM_kdf_ukm, (void * *)pukm, 0);
  *p++ = OSSL_PARAM_construct_end();
  ret = evp_pkey_ctx_get_params_strict(ctx, params);
  switch (ret) {
  case -2:
    (ERR_new(), ERR_set_debug("crypto/evp/ec_ctrl.c", 260, __func__), ERR_set_error)((6), (147), ((void *)0));
  break;
  case 1:
    ret = -1;
  ukmlen = params[0].return_size;
  if (ukmlen <= 2147483647)
    ret = (int)ukmlen;
  break;
  default:
    ret = -1;
  break;
  }
  return ret;
}

c_fn int EVP_PKEY_CTX_set_ec_paramgen_curve_nid(EVP_PKEY_CTX * ctx, int nid) {
  int keytype = nid == 1172 ? 1172 : 408;
  return EVP_PKEY_CTX_ctrl(ctx, keytype, ((1 << 1) | (1 << 2)), (4096 + 1), nid, ((void *)0));
}

c_fn int EVP_PKEY_CTX_set_ec_param_enc(EVP_PKEY_CTX * ctx, int param_enc) {
  return EVP_PKEY_CTX_ctrl(ctx, 408, ((1 << 1) | (1 << 2)), (4096 + 2), param_enc, ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.EcCtrl
