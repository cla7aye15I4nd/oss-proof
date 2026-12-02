import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.AVerify

open C99

c_tu_begin sourceTU "crypto/asn1/a_verify.c"


c_typedef unsigned long size_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_typedef struct asn1_string_st ASN1_ENUMERATED;

c_typedef struct asn1_string_st ASN1_BIT_STRING;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

c_typedef struct asn1_string_st ASN1_PRINTABLESTRING;

c_typedef struct asn1_string_st ASN1_T61STRING;

c_typedef struct asn1_string_st ASN1_IA5STRING;

c_typedef struct asn1_string_st ASN1_GENERALSTRING;

c_typedef struct asn1_string_st ASN1_UNIVERSALSTRING;

c_typedef struct asn1_string_st ASN1_BMPSTRING;

c_typedef struct asn1_string_st ASN1_UTCTIME;

c_typedef struct asn1_string_st ASN1_GENERALIZEDTIME;

c_typedef struct asn1_string_st ASN1_VISIBLESTRING;

c_typedef struct asn1_string_st ASN1_UTF8STRING;

c_typedef struct asn1_string_st ASN1_STRING;

c_typedef int ASN1_BOOLEAN;

c_fwd struct asn1_type_st;

c_typedef struct asn1_type_st ASN1_TYPE;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct asn1_pctx_st;

c_typedef struct asn1_pctx_st ASN1_PCTX;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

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

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct x509_sig_info_st;

c_typedef struct x509_sig_info_st X509_SIG_INFO;

c_fwd struct pkcs8_priv_key_info_st;

c_typedef struct pkcs8_priv_key_info_st PKCS8_PRIV_KEY_INFO;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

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

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn int i2d_of_void(const void *, unsigned char * *);

c_struct asn1_type_st {
  int type;
  union {
    char * ptr;
    ASN1_BOOLEAN boolean;
    ASN1_STRING * asn1_string;
    ASN1_OBJECT * object;
    ASN1_INTEGER * integer;
    ASN1_ENUMERATED * enumerated;
    ASN1_BIT_STRING * bit_string;
    ASN1_OCTET_STRING * octet_string;
    ASN1_PRINTABLESTRING * printablestring;
    ASN1_T61STRING * t61string;
    ASN1_IA5STRING * ia5string;
    ASN1_GENERALSTRING * generalstring;
    ASN1_BMPSTRING * bmpstring;
    ASN1_UNIVERSALSTRING * universalstring;
    ASN1_UTCTIME * utctime;
    ASN1_GENERALIZEDTIME * generalizedtime;
    ASN1_VISIBLESTRING * visiblestring;
    ASN1_UTF8STRING * utf8string;
    ASN1_STRING * set;
    ASN1_STRING * sequence;
    ASN1_VALUE * asn1_value;
  } value;
};

c_proto int ASN1_item_verify_ex(const ASN1_ITEM * it, const X509_ALGOR * alg, const ASN1_BIT_STRING * signature, const void * data, const ASN1_OCTET_STRING * id, EVP_PKEY * pkey, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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

c_typedef_fn int OSSL_FUNC_keymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_proto const char * OBJ_nid2sn(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_find_sigid_algs(int signid, int * pdig_nid, int * ppkey_nid);

c_proto EVP_PKEY_CTX * EVP_MD_CTX_get_pkey_ctx(const EVP_MD_CTX * ctx);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto int EVP_VerifyFinal(EVP_MD_CTX * ctx, const unsigned char * sigbuf, unsigned int siglen, EVP_PKEY * pkey);

c_proto int EVP_DigestVerify(EVP_MD_CTX * ctx, const unsigned char * sigret, size_t siglen, const unsigned char * tbs, size_t tbslen);

c_proto int EVP_DigestVerifyInit(EVP_MD_CTX * ctx, EVP_PKEY_CTX * * pctx, const EVP_MD * type, ENGINE * e, EVP_PKEY * pkey);

c_proto int EVP_PKEY_is_a(const EVP_PKEY * pkey, const char * name);

c_proto void EVP_PKEY_CTX_free(EVP_PKEY_CTX * ctx);

c_proto EVP_PKEY * EVP_PKEY_CTX_get0_pkey(EVP_PKEY_CTX * ctx);

c_typedef_fn int EVP_PKEY_gen_cb(EVP_PKEY_CTX *);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_ATTRIBUTE;

c_struct asn1_string_st {
  int length;
  int type;
  unsigned char * data;
  long flags;
};

c_struct evp_pkey_asn1_method_st {
  int pkey_id;
  int pkey_base_id;
  unsigned long pkey_flags;
  char * pem_str;
  char * info;
  int (*pub_decode)(EVP_PKEY *, const X509_PUBKEY *);
  int (*pub_encode)(X509_PUBKEY *, const EVP_PKEY *);
  int (*pub_cmp)(const EVP_PKEY *, const EVP_PKEY *);
  int (*pub_print)(BIO *, const EVP_PKEY *, int, ASN1_PCTX *);
  int (*priv_decode)(EVP_PKEY *, const PKCS8_PRIV_KEY_INFO *);
  int (*priv_encode)(PKCS8_PRIV_KEY_INFO *, const EVP_PKEY *);
  int (*priv_print)(BIO *, const EVP_PKEY *, int, ASN1_PCTX *);
  int (*pkey_size)(const EVP_PKEY *);
  int (*pkey_bits)(const EVP_PKEY *);
  int (*pkey_security_bits)(const EVP_PKEY *);
  int (*param_decode)(EVP_PKEY *, const unsigned char * *, int);
  int (*param_encode)(const EVP_PKEY *, unsigned char * *);
  int (*param_missing)(const EVP_PKEY *);
  int (*param_copy)(EVP_PKEY *, const EVP_PKEY *);
  int (*param_cmp)(const EVP_PKEY *, const EVP_PKEY *);
  int (*param_print)(BIO *, const EVP_PKEY *, int, ASN1_PCTX *);
  int (*sig_print)(BIO *, const X509_ALGOR *, const ASN1_STRING *, int, ASN1_PCTX *);
  void (*pkey_free)(EVP_PKEY *);
  int (*pkey_ctrl)(EVP_PKEY *, int, long, void *);
  int (*old_priv_decode)(EVP_PKEY *, const unsigned char * *, int);
  int (*old_priv_encode)(const EVP_PKEY *, unsigned char * *);
  int (*item_verify)(EVP_MD_CTX *, const ASN1_ITEM *, const void *, const X509_ALGOR *, const ASN1_BIT_STRING *, EVP_PKEY *);
  int (*item_sign)(EVP_MD_CTX *, const ASN1_ITEM *, const void *, X509_ALGOR *, X509_ALGOR *, ASN1_BIT_STRING *);
  int (*siginf_set)(X509_SIG_INFO *, const X509_ALGOR *, const ASN1_STRING *);
  int (*pkey_check)(const EVP_PKEY *);
  int (*pkey_public_check)(const EVP_PKEY *);
  int (*pkey_param_check)(const EVP_PKEY *);
  int (*set_priv_key)(EVP_PKEY *, const unsigned char *, size_t);
  int (*set_pub_key)(EVP_PKEY *, const unsigned char *, size_t);
  int (*get_priv_key)(const EVP_PKEY *, unsigned char *, size_t *);
  int (*get_pub_key)(const EVP_PKEY *, unsigned char *, size_t *);
  size_t (*dirty_cnt)(const EVP_PKEY *);
  int (*export_to)(const EVP_PKEY *, void *, OSSL_FUNC_keymgmt_import_fn *, OSSL_LIB_CTX *, const char *);
  OSSL_CALLBACK * import_from;
  int (*copy)(EVP_PKEY *, EVP_PKEY *);
  int (*priv_decode_ex)(EVP_PKEY *, const PKCS8_PRIV_KEY_INFO *, OSSL_LIB_CTX *, const char *);
};

c_struct asn1_object_st {
  const char * sn;
  const char * ln;
  int nid;
  int length;
  const unsigned char * data;
  int flags;
};

c_struct asn1_pctx_st {
  unsigned long flags;
  unsigned long nm_flags;
  unsigned long cert_flags;
  unsigned long oid_flags;
  unsigned long str_flags;
};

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

c_proto EVP_MD_CTX * evp_md_ctx_new_ex(EVP_PKEY * pkey, const ASN1_OCTET_STRING * id, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ossl_rsa_pss_to_ctx(EVP_MD_CTX * ctx, EVP_PKEY_CTX * pkctx, const X509_ALGOR * sigalg, EVP_PKEY * pkey);

c_fn int ASN1_verify(i2d_of_void * i2d, X509_ALGOR * a, ASN1_BIT_STRING * signature, char * data, EVP_PKEY * pkey) {
  EVP_MD_CTX * ctx = EVP_MD_CTX_new();
  EVP_MD * type = ((void *)0);
  unsigned char * p;
  unsigned char * buf_in = ((void *)0);
  int ret = -1;
  int i;
  int inl;
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_verify.c", 36, __func__), ERR_set_error)((13), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  i = OBJ_obj2nid(a->algorithm);
  type = EVP_MD_fetch(((void *)0), OBJ_nid2sn(i), ((void *)0));
  if (type == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_verify.c", 42, __func__), ERR_set_error)((13), (161), ((void *)0));
    goto err;
  }
  if (signature->type == 3 && signature->flags & 7) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_verify.c", 47, __func__), ERR_set_error)((13), (220), ((void *)0));
    goto err;
  }
  inl = i2d(data, ((void *)0));
  if (inl <= 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_verify.c", 53, __func__), ERR_set_error)((13), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  buf_in = CRYPTO_malloc((unsigned int)inl, "crypto/asn1/a_verify.c", 56);
  if (buf_in == ((void *)0))
    goto err;
  p = buf_in;
  i2d(data, &p);
  ret = EVP_DigestInit_ex(ctx, type, ((void *)0)) && EVP_DigestUpdate(ctx, (unsigned char *)buf_in, inl);
  CRYPTO_clear_free(buf_in, (unsigned int)inl, "crypto/asn1/a_verify.c", 65);
  if (!ret) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_verify.c", 68, __func__), ERR_set_error)((13), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ret = -1;
  if (EVP_VerifyFinal(ctx, (unsigned char *)signature->data, (unsigned int)signature->length, pkey) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_verify.c", 76, __func__), ERR_set_error)((13), ((6 | (2 << 18L))), ((void *)0));
    ret = 0;
    goto err;
  }
  ret = 1;
  err:
  EVP_MD_free(type);
  EVP_MD_CTX_free(ctx);
  return ret;
}

c_fn static int item_verify(const ASN1_ITEM * it, const X509_ALGOR * alg, const ASN1_BIT_STRING * signature, const void * data, EVP_MD_CTX * ctx, OSSL_LIB_CTX * libctx, const char * propq) {
  EVP_PKEY_CTX * pctx;
  EVP_PKEY * pkey;
  EVP_MD * type = ((void *)0);
  unsigned char * buf_in = ((void *)0);
  int ret = -1;
  int inl = 0;
  int mdnid;
  int pknid;
  size_t inll = 0;
  pctx = EVP_MD_CTX_get_pkey_ctx(ctx);
  if (pctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_verify.c", 104, __func__), ERR_set_error)((13), (217), ((void *)0));
    return -1;
  }
  pkey = EVP_PKEY_CTX_get0_pkey(pctx);
  if (pkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_verify.c", 111, __func__), ERR_set_error)((13), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  if (signature->type == 3 && signature->flags & 7) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_verify.c", 116, __func__), ERR_set_error)((13), (220), ((void *)0));
    return -1;
  }
  if (!OBJ_find_sigid_algs(OBJ_obj2nid(alg->algorithm), &mdnid, &pknid)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_verify.c", 122, __func__), ERR_set_error)((13), (199), ((void *)0));
    goto err;
  }
  if (mdnid == 0 && ((pkey)->type != 0 && (pkey)->keymgmt == ((void *)0))) {
    if (pkey->ameth == ((void *)0) || pkey->ameth->item_verify == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/asn1/a_verify.c", 128, __func__), ERR_set_error)((13), (199), ((void *)0));
      goto err;
    }
    ret = pkey->ameth->item_verify(ctx, it, data, alg, signature, pkey);
    if (ret <= 0)
      (ERR_new(), ERR_set_debug("crypto/asn1/a_verify.c", 139, __func__), ERR_set_error)((13), ((6 | (2 << 18L))), ((void *)0));
    if (ret <= 1)
      goto err;
  } else {
    if (mdnid == 0 && pknid == 912) {
      if (!EVP_PKEY_is_a(pkey, "RSA") && !EVP_PKEY_is_a(pkey, "RSA-PSS")) {
        (ERR_new(), ERR_set_debug("crypto/asn1/a_verify.c", 151, __func__), ERR_set_error)((13), (200), ((void *)0));
        goto err;
      }
      if (ossl_rsa_pss_to_ctx(ctx, ((void *)0), alg, pkey) <= 0) {
        (ERR_new(), ERR_set_debug("crypto/asn1/a_verify.c", 156, __func__), ERR_set_error)((13), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
    } else {
      if (!EVP_PKEY_is_a(pkey, OBJ_nid2sn(pknid))) {
        (ERR_new(), ERR_set_debug("crypto/asn1/a_verify.c", 162, __func__), ERR_set_error)((13), (200), ((void *)0));
        goto err;
      }
      if (mdnid != 0) {
        type = EVP_MD_fetch(libctx, OBJ_nid2sn(mdnid), propq);
        if (type == ((void *)0)) {
          (ERR_new(), ERR_set_debug("crypto/asn1/a_verify.c", 169, __func__), ERR_set_error)(13, 161, "nid=0x%x", mdnid);
          goto err;
        }
      }
      if (!EVP_DigestVerifyInit(ctx, ((void *)0), type, ((void *)0), pkey)) {
        (ERR_new(), ERR_set_debug("crypto/asn1/a_verify.c", 181, __func__), ERR_set_error)((13), ((6 | (2 << 18L))), ((void *)0));
        ret = 0;
        goto err;
      }
    }
  }
  inl = ASN1_item_i2d(data, &buf_in, it);
  if (inl <= 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_verify.c", 190, __func__), ERR_set_error)((13), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    ret = -1;
    goto err;
  }
  if (buf_in == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_verify.c", 195, __func__), ERR_set_error)((13), ((13 | (2 << 18L))), ((void *)0));
    ret = -1;
    goto err;
  }
  inll = inl;
  ret = EVP_DigestVerify(ctx, signature->data, (size_t)signature->length, buf_in, inl);
  if (ret <= 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_verify.c", 204, __func__), ERR_set_error)((13), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ret = 1;
  err:
  EVP_MD_free(type);
  CRYPTO_clear_free(buf_in, inll, "crypto/asn1/a_verify.c", 210);
  return ret;
}

c_fn int ASN1_item_verify(const ASN1_ITEM * it, const X509_ALGOR * alg, const ASN1_BIT_STRING * signature, const void * data, EVP_PKEY * pkey) {
  return ASN1_item_verify_ex(it, alg, signature, data, ((void *)0), pkey, ((void *)0), ((void *)0));
}

c_fn int ASN1_item_verify_ex(const ASN1_ITEM * it, const X509_ALGOR * alg, const ASN1_BIT_STRING * signature, const void * data, const ASN1_OCTET_STRING * id, EVP_PKEY * pkey, OSSL_LIB_CTX * libctx, const char * propq) {
  EVP_MD_CTX * ctx;
  int rv = -1;
  if ((ctx = evp_md_ctx_new_ex(pkey, id, libctx, propq)) != ((void *)0)) {
    rv = item_verify(it, alg, signature, data, ctx, libctx, propq);
    EVP_PKEY_CTX_free(EVP_MD_CTX_get_pkey_ctx(ctx));
    EVP_MD_CTX_free(ctx);
  }
  return rv;
}

c_fn int ASN1_item_verify_ctx(const ASN1_ITEM * it, const X509_ALGOR * alg, const ASN1_BIT_STRING * signature, const void * data, EVP_MD_CTX * ctx) {
  return item_verify(it, alg, signature, data, ctx, ((void *)0), ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.AVerify
