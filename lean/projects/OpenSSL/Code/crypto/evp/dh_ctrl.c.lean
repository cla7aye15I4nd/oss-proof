import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.DhCtrl

open C99

c_tu_begin sourceTU "crypto/evp/dh_ctrl.c"


c_typedef unsigned long size_t;

c_global extern const char *const OSSL_EXCHANGE_PARAM_kdf_outlen;

c_global extern const char *const OSSL_EXCHANGE_PARAM_kdf_ukm;

c_global extern const char *const OSSL_EXCHANGE_PARAM_pad;

c_global extern const char *const OSSL_PKEY_PARAM_dh_generator;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_gindex;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_pbits;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_qbits;

c_global extern const char *const OSSL_PKEY_PARAM_ffc_seed;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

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

c_proto OSSL_PARAM OSSL_PARAM_construct_int(const char * key, int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_uint(const char * key, unsigned int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_size_t(const char * key, size_t * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_ptr(const char * key, void * * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int EVP_PKEY_CTX_set_dh_rfc5114(EVP_PKEY_CTX * ctx, int gen);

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

c_fn static int dh_paramgen_check(EVP_PKEY_CTX * ctx) {
  if (ctx == ((void *)0) || !(((ctx)->operation & ((1 << 1) | (1 << 2))) != 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/dh_ctrl.c", 22, __func__), ERR_set_error)((6), (147), ((void *)0));
    return -2;
  }
  if (((ctx)->keymgmt == ((void *)0)) && ctx->legacy_keytype != 28 && ctx->legacy_keytype != 920)
    return -1;
  return 1;
}

c_fn static int dh_param_derive_check(EVP_PKEY_CTX * ctx) {
  if (ctx == ((void *)0) || !(((ctx)->operation & ((1 << 11))) != 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/dh_ctrl.c", 37, __func__), ERR_set_error)((6), (147), ((void *)0));
    return -2;
  }
  if (((ctx)->keymgmt == ((void *)0)) && ctx->legacy_keytype != 28 && ctx->legacy_keytype != 920)
    return -1;
  return 1;
}

c_fn int EVP_PKEY_CTX_set_dh_paramgen_gindex(EVP_PKEY_CTX * ctx, int gindex) {
  int ret;
  OSSL_PARAM params[2];
  OSSL_PARAM * p = params;
  if ((ret = dh_paramgen_check(ctx)) <= 0)
    return ret;
  *p++ = OSSL_PARAM_construct_int(OSSL_PKEY_PARAM_ffc_gindex, &gindex);
  *p = OSSL_PARAM_construct_end();
  return evp_pkey_ctx_set_params_strict(ctx, params);
}

c_fn int EVP_PKEY_CTX_set_dh_paramgen_seed(EVP_PKEY_CTX * ctx, const unsigned char * seed, size_t seedlen) {
  int ret;
  OSSL_PARAM params[2];
  OSSL_PARAM * p = params;
  if ((ret = dh_paramgen_check(ctx)) <= 0)
    return ret;
  *p++ = OSSL_PARAM_construct_octet_string(OSSL_PKEY_PARAM_ffc_seed, (void *)seed, seedlen);
  *p = OSSL_PARAM_construct_end();
  return evp_pkey_ctx_set_params_strict(ctx, params);
}

c_fn int EVP_PKEY_CTX_set_dh_paramgen_type(EVP_PKEY_CTX * ctx, int typ) {
  return EVP_PKEY_CTX_ctrl(ctx, 28, (1 << 1), (4096 + 5), typ, ((void *)0));
}

c_fn int EVP_PKEY_CTX_set_dh_paramgen_prime_len(EVP_PKEY_CTX * ctx, int pbits) {
  int ret;
  OSSL_PARAM params[2];
  OSSL_PARAM * p = params;
  size_t bits = pbits;
  if ((ret = dh_paramgen_check(ctx)) <= 0)
    return ret;
  *p++ = OSSL_PARAM_construct_size_t(OSSL_PKEY_PARAM_ffc_pbits, &bits);
  *p = OSSL_PARAM_construct_end();
  return evp_pkey_ctx_set_params_strict(ctx, params);
}

c_fn int EVP_PKEY_CTX_set_dh_paramgen_subprime_len(EVP_PKEY_CTX * ctx, int qbits) {
  int ret;
  OSSL_PARAM params[2];
  OSSL_PARAM * p = params;
  size_t bits2 = qbits;
  if ((ret = dh_paramgen_check(ctx)) <= 0)
    return ret;
  *p++ = OSSL_PARAM_construct_size_t(OSSL_PKEY_PARAM_ffc_qbits, &bits2);
  *p = OSSL_PARAM_construct_end();
  return evp_pkey_ctx_set_params_strict(ctx, params);
}

c_fn int EVP_PKEY_CTX_set_dh_paramgen_generator(EVP_PKEY_CTX * ctx, int gen) {
  int ret;
  OSSL_PARAM params[2];
  OSSL_PARAM * p = params;
  if ((ret = dh_paramgen_check(ctx)) <= 0)
    return ret;
  *p++ = OSSL_PARAM_construct_int(OSSL_PKEY_PARAM_dh_generator, &gen);
  *p = OSSL_PARAM_construct_end();
  return evp_pkey_ctx_set_params_strict(ctx, params);
}

c_fn int EVP_PKEY_CTX_set_dh_rfc5114(EVP_PKEY_CTX * ctx, int gen) {
  return EVP_PKEY_CTX_ctrl(ctx, 920, (1 << 1), (4096 + 3), gen, ((void *)0));
}

c_fn int EVP_PKEY_CTX_set_dhx_rfc5114(EVP_PKEY_CTX * ctx, int gen) {
  return EVP_PKEY_CTX_set_dh_rfc5114(ctx, gen);
}

c_fn int EVP_PKEY_CTX_set_dh_nid(EVP_PKEY_CTX * ctx, int nid) {
  return EVP_PKEY_CTX_ctrl(ctx, 28, (1 << 1) | (1 << 2), (4096 + 15), nid, ((void *)0));
}

c_fn int EVP_PKEY_CTX_set_dh_pad(EVP_PKEY_CTX * ctx, int pad) {
  OSSL_PARAM dh_pad_params[2];
  unsigned int upad = pad;
  if (ctx == ((void *)0) || !(((ctx)->operation & ((1 << 11))) != 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/dh_ctrl.c", 166, __func__), ERR_set_error)((6), (147), ((void *)0));
    return -2;
  }
  dh_pad_params[0] = OSSL_PARAM_construct_uint(OSSL_EXCHANGE_PARAM_pad, &upad);
  dh_pad_params[1] = OSSL_PARAM_construct_end();
  return evp_pkey_ctx_set_params_strict(ctx, dh_pad_params);
}

c_fn int EVP_PKEY_CTX_set_dh_kdf_type(EVP_PKEY_CTX * ctx, int kdf) {
  return EVP_PKEY_CTX_ctrl(ctx, 920, (1 << 11), (4096 + 6), kdf, ((void *)0));
}

c_fn int EVP_PKEY_CTX_get_dh_kdf_type(EVP_PKEY_CTX * ctx) {
  return EVP_PKEY_CTX_ctrl(ctx, 920, (1 << 11), (4096 + 6), -2, ((void *)0));
}

c_fn int EVP_PKEY_CTX_set0_dh_kdf_oid(EVP_PKEY_CTX * ctx, ASN1_OBJECT * oid) {
  return EVP_PKEY_CTX_ctrl(ctx, 920, (1 << 11), (4096 + 13), 0, (void *)(oid));
}

c_fn int EVP_PKEY_CTX_get0_dh_kdf_oid(EVP_PKEY_CTX * ctx, ASN1_OBJECT * * oid) {
  return EVP_PKEY_CTX_ctrl(ctx, 920, (1 << 11), (4096 + 14), 0, (void *)(oid));
}

c_fn int EVP_PKEY_CTX_set_dh_kdf_md(EVP_PKEY_CTX * ctx, const EVP_MD * md) {
  return EVP_PKEY_CTX_ctrl(ctx, 920, (1 << 11), (4096 + 7), 0, (void *)(md));
}

c_fn int EVP_PKEY_CTX_get_dh_kdf_md(EVP_PKEY_CTX * ctx, const EVP_MD * * pmd) {
  return EVP_PKEY_CTX_ctrl(ctx, 920, (1 << 11), (4096 + 8), 0, (void *)(pmd));
}

c_fn int EVP_PKEY_CTX_set_dh_kdf_outlen(EVP_PKEY_CTX * ctx, int outlen) {
  int ret;
  size_t len = outlen;
  OSSL_PARAM params[2];
  OSSL_PARAM * p = params;
  ret = dh_param_derive_check(ctx);
  if (ret != 1)
    return ret;
  if (outlen <= 0) {
    return -2;
  }
  *p++ = OSSL_PARAM_construct_size_t(OSSL_EXCHANGE_PARAM_kdf_outlen, &len);
  *p = OSSL_PARAM_construct_end();
  ret = evp_pkey_ctx_set_params_strict(ctx, params);
  if (ret == -2)
    (ERR_new(), ERR_set_debug("crypto/evp/dh_ctrl.c", 261, __func__), ERR_set_error)((6), (147), ((void *)0));
  return ret;
}

c_fn int EVP_PKEY_CTX_get_dh_kdf_outlen(EVP_PKEY_CTX * ctx, int * plen) {
  int ret;
  size_t len = (2147483647 * 2U + 1U);
  OSSL_PARAM params[2];
  OSSL_PARAM * p = params;
  ret = dh_param_derive_check(ctx);
  if (ret != 1)
    return ret;
  *p++ = OSSL_PARAM_construct_size_t(OSSL_EXCHANGE_PARAM_kdf_outlen, &len);
  *p = OSSL_PARAM_construct_end();
  ret = evp_pkey_ctx_get_params_strict(ctx, params);
  if (ret == -2)
    (ERR_new(), ERR_set_debug("crypto/evp/dh_ctrl.c", 281, __func__), ERR_set_error)((6), (147), ((void *)0));
  if (ret != 1 || len > 2147483647)
    return -1;
  *plen = (int)len;
  return 1;
}

c_fn int EVP_PKEY_CTX_set0_dh_kdf_ukm(EVP_PKEY_CTX * ctx, unsigned char * ukm, int len) {
  int ret;
  OSSL_PARAM params[2];
  OSSL_PARAM * p = params;
  if (len < 0)
    return -1;
  ret = dh_param_derive_check(ctx);
  if (ret != 1)
    return ret;
  *p++ = OSSL_PARAM_construct_octet_string(OSSL_EXCHANGE_PARAM_kdf_ukm, (void *)ukm, (size_t)len);
  *p = OSSL_PARAM_construct_end();
  ret = evp_pkey_ctx_set_params_strict(ctx, params);
  if (ret == -2)
    (ERR_new(), ERR_set_debug("crypto/evp/dh_ctrl.c", 313, __func__), ERR_set_error)((6), (147), ((void *)0));
  if (ret == 1)
    CRYPTO_free(ukm, "crypto/evp/dh_ctrl.c", 315);
  return ret;
}

c_fn int EVP_PKEY_CTX_get0_dh_kdf_ukm(EVP_PKEY_CTX * ctx, unsigned char * * pukm) {
  int ret;
  size_t ukmlen;
  OSSL_PARAM params[2];
  OSSL_PARAM * p = params;
  ret = dh_param_derive_check(ctx);
  if (ret != 1)
    return ret;
  *p++ = OSSL_PARAM_construct_octet_ptr(OSSL_EXCHANGE_PARAM_kdf_ukm, (void * *)pukm, 0);
  *p = OSSL_PARAM_construct_end();
  ret = evp_pkey_ctx_get_params_strict(ctx, params);
  if (ret == -2)
    (ERR_new(), ERR_set_debug("crypto/evp/dh_ctrl.c", 336, __func__), ERR_set_error)((6), (147), ((void *)0));
  if (ret != 1)
    return -1;
  ukmlen = params[0].return_size;
  if (ukmlen > 2147483647)
    return -1;
  return (int)ukmlen;
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.DhCtrl
