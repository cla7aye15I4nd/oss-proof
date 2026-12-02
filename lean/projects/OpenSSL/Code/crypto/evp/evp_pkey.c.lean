import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.EvpPkey

open C99

c_tu_begin sourceTU "crypto/evp/evp_pkey.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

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

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_encoder_ctx_st;

c_typedef struct ossl_encoder_ctx_st OSSL_ENCODER_CTX;

c_fwd struct ossl_decoder_ctx_st;

c_typedef struct ossl_decoder_ctx_st OSSL_DECODER_CTX;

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

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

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

c_proto int i2t_ASN1_OBJECT(char * buf, int buf_len, const ASN1_OBJECT * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef_fn int OSSL_FUNC_keymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

c_proto int EVP_PKEY_set_type(EVP_PKEY * pkey, int type);

c_proto EVP_PKEY * EVP_PKEY_new(void);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto const OSSL_PROVIDER * EVP_KEYMGMT_get0_provider(const EVP_KEYMGMT * keymgmt);

c_proto const char * EVP_KEYMGMT_get0_name(const EVP_KEYMGMT * keymgmt);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct x509_attributes_st;

c_typedef struct x509_attributes_st X509_ATTRIBUTE;

c_fwd struct stack_st_X509_ATTRIBUTE;

c_proto int X509at_get_attr_count(const struct stack_st_X509_ATTRIBUTE * x);

c_proto int X509at_get_attr_by_NID(const struct stack_st_X509_ATTRIBUTE * x, int nid, int lastpos);

c_proto int X509at_get_attr_by_OBJ(const struct stack_st_X509_ATTRIBUTE * sk, const ASN1_OBJECT * obj, int lastpos);

c_proto X509_ATTRIBUTE * X509at_get_attr(const struct stack_st_X509_ATTRIBUTE * x, int loc);

c_proto X509_ATTRIBUTE * X509at_delete_attr(struct stack_st_X509_ATTRIBUTE * x, int loc);

c_proto struct stack_st_X509_ATTRIBUTE * X509at_add1_attr(struct stack_st_X509_ATTRIBUTE * * x, X509_ATTRIBUTE * attr);

c_proto struct stack_st_X509_ATTRIBUTE * X509at_add1_attr_by_OBJ(struct stack_st_X509_ATTRIBUTE * * x, const ASN1_OBJECT * obj, int type, const unsigned char * bytes, int len);

c_proto struct stack_st_X509_ATTRIBUTE * X509at_add1_attr_by_NID(struct stack_st_X509_ATTRIBUTE * * x, int nid, int type, const unsigned char * bytes, int len);

c_proto struct stack_st_X509_ATTRIBUTE * X509at_add1_attr_by_txt(struct stack_st_X509_ATTRIBUTE * * x, const char * attrname, int type, const unsigned char * bytes, int len);

c_proto extern PKCS8_PRIV_KEY_INFO * PKCS8_PRIV_KEY_INFO_new(void);

c_proto extern void PKCS8_PRIV_KEY_INFO_free(PKCS8_PRIV_KEY_INFO * a);

c_proto extern PKCS8_PRIV_KEY_INFO * d2i_PKCS8_PRIV_KEY_INFO(PKCS8_PRIV_KEY_INFO * * a, const unsigned char * * in, long len);

c_proto extern int i2d_PKCS8_PRIV_KEY_INFO(const PKCS8_PRIV_KEY_INFO * a, unsigned char * * out);

c_proto EVP_PKEY * EVP_PKCS82PKEY_ex(const PKCS8_PRIV_KEY_INFO * p8, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int PKCS8_pkey_get0(const ASN1_OBJECT * * ppkalg, const unsigned char * * pk, int * ppklen, const X509_ALGOR * * pa, const PKCS8_PRIV_KEY_INFO * p8);

c_proto void OSSL_ENCODER_CTX_free(OSSL_ENCODER_CTX * ctx);

c_proto int OSSL_ENCODER_to_data(OSSL_ENCODER_CTX * ctx, unsigned char * * pdata, size_t * pdata_len);

c_proto OSSL_ENCODER_CTX * OSSL_ENCODER_CTX_new_for_pkey(const EVP_PKEY * pkey, int selection, const char * output_type, const char * output_struct, const char * propquery);

c_proto void OSSL_DECODER_CTX_free(OSSL_DECODER_CTX * ctx);

c_proto int OSSL_DECODER_CTX_get_num_decoders(OSSL_DECODER_CTX * ctx);

c_proto int OSSL_DECODER_from_data(OSSL_DECODER_CTX * ctx, const unsigned char * * pdata, size_t * pdata_len);

c_proto OSSL_DECODER_CTX * OSSL_DECODER_CTX_new_for_pkey(EVP_PKEY * * pkey, const char * input_type, const char * input_struct, const char * keytype, int selection, OSSL_LIB_CTX * libctx, const char * propquery);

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

c_proto EVP_PKEY * evp_pkcs82pkey_legacy(const PKCS8_PRIV_KEY_INFO * p8inf, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int evp_pkey_asn1_get0_info(int * ppkey_id, int * ppkey_base_id, int * ppkey_flags, const char * * pinfo, const char * * ppem_str, const EVP_PKEY_ASN1_METHOD * ameth);

c_proto const EVP_PKEY_ASN1_METHOD * evp_pkey_get0_asn1(const EVP_PKEY * pkey);

c_struct x509_sig_info_st {
  int mdnid;
  int pknid;
  int secbits;
  uint32_t flags;
};

c_struct pkcs8_priv_key_info_st {
  ASN1_INTEGER * version;
  X509_ALGOR * pkeyalg;
  ASN1_OCTET_STRING * pkey;
  struct stack_st_X509_ATTRIBUTE * attributes;
  ASN1_OCTET_STRING * kpub;
};

c_fn EVP_PKEY * evp_pkcs82pkey_legacy(const PKCS8_PRIV_KEY_INFO * p8, OSSL_LIB_CTX * libctx, const char * propq) {
  EVP_PKEY * pkey = ((void *)0);
  const ASN1_OBJECT * algoid;
  char obj_tmp[80];
  if (!PKCS8_pkey_get0(&algoid, ((void *)0), ((void *)0), ((void *)0), p8))
    return ((void *)0);
  if ((pkey = EVP_PKEY_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_pkey.c", 36, __func__), ERR_set_error)((6), ((6 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if (!EVP_PKEY_set_type(pkey, OBJ_obj2nid(algoid))) {
    i2t_ASN1_OBJECT(obj_tmp, 80, algoid);
    (ERR_new(), ERR_set_debug("crypto/evp/evp_pkey.c", 42, __func__), ERR_set_error)(6, 118, "TYPE=%s", obj_tmp);
    goto error;
  }
  if (pkey->ameth->priv_decode_ex != ((void *)0)) {
    if (!pkey->ameth->priv_decode_ex(pkey, p8, libctx, propq))
      goto error;
  } else
    if (pkey->ameth->priv_decode != ((void *)0)) {
      if (!pkey->ameth->priv_decode(pkey, p8)) {
        (ERR_new(), ERR_set_debug("crypto/evp/evp_pkey.c", 52, __func__), ERR_set_error)((6), (145), ((void *)0));
        goto error;
      }
    } else {
      (ERR_new(), ERR_set_debug("crypto/evp/evp_pkey.c", 56, __func__), ERR_set_error)((6), (144), ((void *)0));
      goto error;
    }
  return pkey;
  error:
  EVP_PKEY_free(pkey);
  return ((void *)0);
}

c_fn EVP_PKEY * EVP_PKCS82PKEY_ex(const PKCS8_PRIV_KEY_INFO * p8, OSSL_LIB_CTX * libctx, const char * propq) {
  EVP_PKEY * pkey = ((void *)0);
  const unsigned char * p8_data = ((void *)0);
  unsigned char * encoded_data = ((void *)0);
  int encoded_len;
  int selection;
  size_t len;
  OSSL_DECODER_CTX * dctx = ((void *)0);
  const ASN1_OBJECT * algoid = ((void *)0);
  char keytype[50];
  if (p8 == ((void *)0) || !PKCS8_pkey_get0(&algoid, ((void *)0), ((void *)0), ((void *)0), p8) || !OBJ_obj2txt(keytype, (sizeof((keytype))), algoid, 0))
    return ((void *)0);
  if ((encoded_len = i2d_PKCS8_PRIV_KEY_INFO(p8, &encoded_data)) <= 0 || encoded_data == ((void *)0))
    return ((void *)0);
  p8_data = encoded_data;
  len = encoded_len;
  selection = ((((4 | 128)) | 2) | 1) | ((4 | 128));
  dctx = OSSL_DECODER_CTX_new_for_pkey(&pkey, "DER", "PrivateKeyInfo", keytype, selection, libctx, propq);
  if (dctx != ((void *)0) && OSSL_DECODER_CTX_get_num_decoders(dctx) == 0) {
    OSSL_DECODER_CTX_free(dctx);
    dctx = OSSL_DECODER_CTX_new_for_pkey(&pkey, "DER", "PrivateKeyInfo", ((void *)0), selection, libctx, propq);
  }
  if (dctx == ((void *)0) || !OSSL_DECODER_from_data(dctx, &p8_data, &len))
    pkey = evp_pkcs82pkey_legacy(p8, libctx, propq);
  CRYPTO_clear_free(encoded_data, encoded_len, "crypto/evp/evp_pkey.c", 112);
  OSSL_DECODER_CTX_free(dctx);
  return pkey;
}

c_fn EVP_PKEY * EVP_PKCS82PKEY(const PKCS8_PRIV_KEY_INFO * p8) {
  return EVP_PKCS82PKEY_ex(p8, ((void *)0), ((void *)0));
}

c_fn PKCS8_PRIV_KEY_INFO * EVP_PKEY2PKCS8(const EVP_PKEY * pkey) {
  PKCS8_PRIV_KEY_INFO * p8 = ((void *)0);
  OSSL_ENCODER_CTX * ctx = ((void *)0);
  if (((pkey)->keymgmt != ((void *)0))) {
    int selection = ((1 | 2) | (4 | 128));
    unsigned char * der = ((void *)0);
    size_t derlen = 0;
    const unsigned char * pp;
    if ((ctx = OSSL_ENCODER_CTX_new_for_pkey(pkey, selection, "DER", "PrivateKeyInfo", ((void *)0))) == ((void *)0) || !OSSL_ENCODER_to_data(ctx, &der, &derlen))
      goto error;
    pp = der;
    p8 = d2i_PKCS8_PRIV_KEY_INFO(((void *)0), &pp, (long)derlen);
    CRYPTO_free(der, "crypto/evp/evp_pkey.c", 149);
    if (p8 == ((void *)0))
      goto error;
  } else {
    p8 = PKCS8_PRIV_KEY_INFO_new();
    if (p8 == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/evp_pkey.c", 155, __func__), ERR_set_error)((6), ((13 | (2 << 18L))), ((void *)0));
      return ((void *)0);
    }
    if (pkey->ameth != ((void *)0)) {
      if (pkey->ameth->priv_encode != ((void *)0)) {
        if (!pkey->ameth->priv_encode(p8, pkey)) {
          (ERR_new(), ERR_set_debug("crypto/evp/evp_pkey.c", 162, __func__), ERR_set_error)((6), (146), ((void *)0));
          goto error;
        }
      } else {
        (ERR_new(), ERR_set_debug("crypto/evp/evp_pkey.c", 166, __func__), ERR_set_error)((6), (144), ((void *)0));
        goto error;
      }
    } else {
      (ERR_new(), ERR_set_debug("crypto/evp/evp_pkey.c", 170, __func__), ERR_set_error)((6), (118), ((void *)0));
      goto error;
    }
  }
  goto end;
  error:
  PKCS8_PRIV_KEY_INFO_free(p8);
  p8 = ((void *)0);
  end:
  OSSL_ENCODER_CTX_free(ctx);
  return p8;
}

c_fn int EVP_PKEY_get_attr_count(const EVP_PKEY * key) {
  return X509at_get_attr_count(key->attributes);
}

c_fn int EVP_PKEY_get_attr_by_NID(const EVP_PKEY * key, int nid, int lastpos) {
  return X509at_get_attr_by_NID(key->attributes, nid, lastpos);
}

c_fn int EVP_PKEY_get_attr_by_OBJ(const EVP_PKEY * key, const ASN1_OBJECT * obj, int lastpos) {
  return X509at_get_attr_by_OBJ(key->attributes, obj, lastpos);
}

c_fn X509_ATTRIBUTE * EVP_PKEY_get_attr(const EVP_PKEY * key, int loc) {
  return X509at_get_attr(key->attributes, loc);
}

c_fn X509_ATTRIBUTE * EVP_PKEY_delete_attr(EVP_PKEY * key, int loc) {
  return X509at_delete_attr(key->attributes, loc);
}

c_fn int EVP_PKEY_add1_attr(EVP_PKEY * key, X509_ATTRIBUTE * attr) {
  if (X509at_add1_attr(&key->attributes, attr))
    return 1;
  return 0;
}

c_fn int EVP_PKEY_add1_attr_by_OBJ(EVP_PKEY * key, const ASN1_OBJECT * obj, int type, const unsigned char * bytes, int len) {
  if (X509at_add1_attr_by_OBJ(&key->attributes, obj, type, bytes, len))
    return 1;
  return 0;
}

c_fn int EVP_PKEY_add1_attr_by_NID(EVP_PKEY * key, int nid, int type, const unsigned char * bytes, int len) {
  if (X509at_add1_attr_by_NID(&key->attributes, nid, type, bytes, len))
    return 1;
  return 0;
}

c_fn int EVP_PKEY_add1_attr_by_txt(EVP_PKEY * key, const char * attrname, int type, const unsigned char * bytes, int len) {
  if (X509at_add1_attr_by_txt(&key->attributes, attrname, type, bytes, len))
    return 1;
  return 0;
}

c_fn const char * EVP_PKEY_get0_type_name(const EVP_PKEY * key) {
  const EVP_PKEY_ASN1_METHOD * ameth;
  const char * name = ((void *)0);
  if (key->keymgmt != ((void *)0))
    return EVP_KEYMGMT_get0_name(key->keymgmt);
  ameth = evp_pkey_get0_asn1(key);
  if (ameth != ((void *)0))
    evp_pkey_asn1_get0_info(((void *)0), ((void *)0), ((void *)0), ((void *)0), &name, ameth);
  return name;
}

c_fn const OSSL_PROVIDER * EVP_PKEY_get0_provider(const EVP_PKEY * key) {
  if (((key)->keymgmt != ((void *)0)))
    return EVP_KEYMGMT_get0_provider(key->keymgmt);
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.EvpPkey
