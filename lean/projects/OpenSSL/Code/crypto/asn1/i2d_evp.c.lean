import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.I2dEvp

open C99

c_tu_begin sourceTU "crypto/asn1/i2d_evp.c"


c_typedef unsigned long size_t;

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

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_pkey_asn1_method_st;

c_typedef struct evp_pkey_asn1_method_st EVP_PKEY_ASN1_METHOD;

c_fwd struct evp_keymgmt_st;

c_typedef struct evp_keymgmt_st EVP_KEYMGMT;

c_fwd struct dh_st;

c_fwd struct dsa_st;

c_typedef struct dsa_st DSA;

c_fwd struct rsa_st;

c_typedef struct rsa_st RSA;

c_fwd struct ec_key_st;

c_typedef struct ec_key_st EC_KEY;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_pubkey_st;

c_typedef struct X509_pubkey_st X509_PUBKEY;

c_fwd struct x509_sig_info_st;

c_typedef struct x509_sig_info_st X509_SIG_INFO;

c_fwd struct pkcs8_priv_key_info_st;

c_typedef struct pkcs8_priv_key_info_st PKCS8_PRIV_KEY_INFO;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_encoder_ctx_st;

c_typedef struct ossl_encoder_ctx_st OSSL_ENCODER_CTX;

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

c_proto int ASN1_i2d_bio(i2d_of_void * i2d, BIO * out, const void * x);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef_fn int OSSL_FUNC_keymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_proto int EVP_PKEY_get_base_id(const EVP_PKEY * pkey);

c_proto extern const struct rsa_st * EVP_PKEY_get0_RSA(const EVP_PKEY * pkey);

c_proto extern const struct dsa_st * EVP_PKEY_get0_DSA(const EVP_PKEY * pkey);

c_proto extern const struct ec_key_st * EVP_PKEY_get0_EC_KEY(const EVP_PKEY * pkey);

c_proto int i2d_KeyParams(const EVP_PKEY * a, unsigned char * * pp);

c_proto void OSSL_ENCODER_CTX_free(OSSL_ENCODER_CTX * ctx);

c_proto int OSSL_ENCODER_to_data(OSSL_ENCODER_CTX * ctx, unsigned char * * pdata, size_t * pdata_len);

c_proto OSSL_ENCODER_CTX * OSSL_ENCODER_CTX_new_for_pkey(const EVP_PKEY * pkey, int selection, const char * output_type, const char * output_struct, const char * propquery);

c_proto extern int i2o_ECPublicKey(const EC_KEY * key, unsigned char * * out);

c_proto extern int i2d_RSAPublicKey(const RSA * a, unsigned char * * out);

c_proto extern int i2d_DSAPublicKey(const DSA * a, unsigned char * * out);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_ATTRIBUTE;

c_proto extern void PKCS8_PRIV_KEY_INFO_free(PKCS8_PRIV_KEY_INFO * a);

c_proto extern int i2d_PKCS8_PRIV_KEY_INFO(const PKCS8_PRIV_KEY_INFO * a, unsigned char * * out);

c_proto PKCS8_PRIV_KEY_INFO * EVP_PKEY2PKCS8(const EVP_PKEY * pkey);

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

c_struct type_and_structure_st {
  const char * output_type;
  const char * output_structure;
};

c_fn static int i2d_provided(const EVP_PKEY * a, int selection, const struct type_and_structure_st * output_info, unsigned char * * pp) {
  int ret;
  for (ret = -1; ret == -1 && output_info->output_type != ((void *)0); output_info++) {
    size_t len = 2147483647;
    int pp_was_NULL = (pp == ((void *)0) || *pp == ((void *)0));
    OSSL_ENCODER_CTX * ctx;
    ctx = OSSL_ENCODER_CTX_new_for_pkey(a, selection, output_info->output_type, output_info->output_structure, ((void *)0));
    if (ctx == ((void *)0))
      return -1;
    if (OSSL_ENCODER_to_data(ctx, pp, &len)) {
      if (pp_was_NULL)
        ret = (int)len;
      else
        ret = 2147483647 - (int)len;
    }
    OSSL_ENCODER_CTX_free(ctx);
  }
  if (ret == -1)
    (ERR_new(), ERR_set_debug("crypto/asn1/i2d_evp.c", 69, __func__), ERR_set_error)((13), (196), ((void *)0));
  return ret;
}

c_fn int i2d_KeyParams(const EVP_PKEY * a, unsigned char * * pp) {
  if (((a)->keymgmt != ((void *)0))) {
    static const struct type_and_structure_st output_info[2] = { { "DER", "type-specific" }, { ((void *)0) } };
    return i2d_provided(a, ((4 | 128)), output_info, pp);
  }
  if (a->ameth != ((void *)0) && a->ameth->param_encode != ((void *)0))
    return a->ameth->param_encode(a, pp);
  (ERR_new(), ERR_set_debug("crypto/asn1/i2d_evp.c", 87, __func__), ERR_set_error)((13), (196), ((void *)0));
  return -1;
}

c_fn static int i2d_keyparams_void(const void * a, unsigned char * * pp) {
  return i2d_KeyParams(a, pp);
}

c_fn int i2d_KeyParams_bio(BIO * bp, const EVP_PKEY * pkey) {
  return ASN1_i2d_bio(i2d_keyparams_void, bp, pkey);
}

c_fn static int i2d_PrivateKey_impl(const EVP_PKEY * a, unsigned char * * pp, int traditional) {
  if (((a)->keymgmt != ((void *)0))) {
    static const struct type_and_structure_st trad_output_info[3] = { { "DER", "type-specific" }, { "DER", "PrivateKeyInfo" }, { ((void *)0) } };
    const struct type_and_structure_st * oi = trad_output_info;
    if (!traditional)
      ++oi;
    return i2d_provided(a, ((((4 | 128)) | 2) | 1), oi, pp);
  }
  if (traditional && a->ameth != ((void *)0) && a->ameth->old_priv_encode != ((void *)0))
    return a->ameth->old_priv_encode(a, pp);
  if (a->ameth != ((void *)0) && a->ameth->priv_encode != ((void *)0)) {
    PKCS8_PRIV_KEY_INFO * p8 = EVP_PKEY2PKCS8(a);
    int ret = 0;
    if (p8 != ((void *)0)) {
      ret = i2d_PKCS8_PRIV_KEY_INFO(p8, pp);
      PKCS8_PRIV_KEY_INFO_free(p8);
    }
    return ret;
  }
  (ERR_new(), ERR_set_debug("crypto/asn1/i2d_evp.c", 132, __func__), ERR_set_error)((13), (167), ((void *)0));
  return -1;
}

c_fn int i2d_PrivateKey(const EVP_PKEY * a, unsigned char * * pp) {
  return i2d_PrivateKey_impl(a, pp, 1);
}

c_fn int i2d_PKCS8PrivateKey(const EVP_PKEY * a, unsigned char * * pp) {
  return i2d_PrivateKey_impl(a, pp, 0);
}

c_fn int i2d_PublicKey(const EVP_PKEY * a, unsigned char * * pp) {
  if (((a)->keymgmt != ((void *)0))) {
    static const struct type_and_structure_st output_info[3] = { { "DER", "type-specific" }, { "blob", ((void *)0) }, { ((void *)0) } };
    return i2d_provided(a, (((4 | 128)) | 2), output_info, pp);
  }
  switch (EVP_PKEY_get_base_id(a)) {
  case 6:
    return i2d_RSAPublicKey(EVP_PKEY_get0_RSA(a), pp);
  case 116:
    return i2d_DSAPublicKey(EVP_PKEY_get0_DSA(a), pp);
  case 408:
    return i2o_ECPublicKey(EVP_PKEY_get0_EC_KEY(a), pp);
  default:
    (ERR_new(), ERR_set_debug("crypto/asn1/i2d_evp.c", 171, __func__), ERR_set_error)((13), (167), ((void *)0));
  return -1;
  }
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.I2dEvp
