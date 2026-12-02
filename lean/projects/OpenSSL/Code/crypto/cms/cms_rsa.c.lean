import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCms.CmsRsa

open C99

c_tu_begin sourceTU "crypto/cms/cms_rsa.c"


c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef __int32_t int32_t;

c_typedef __uint32_t uint32_t;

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

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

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

c_fwd struct rsa_oaep_params_st;

c_typedef struct rsa_oaep_params_st RSA_OAEP_PARAMS;

c_fwd struct ec_key_st;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_algor_st;

c_typedef struct X509_algor_st X509_ALGOR;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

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

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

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

c_typedef_fn int OSSL_FUNC_keymgmt_import_fn(void *, int, const OSSL_PARAM *);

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

c_proto void * ASN1_TYPE_unpack_sequence(const ASN1_ITEM * it, const ASN1_TYPE * t);

c_proto void ASN1_STRING_free(ASN1_STRING * a);

c_proto size_t ASN1_STRING_get_length(const ASN1_STRING * x);

c_proto const unsigned char * ASN1_STRING_get0_data(const ASN1_STRING * x);

c_proto extern ASN1_OCTET_STRING * ASN1_OCTET_STRING_new(void);

c_proto extern void ASN1_OCTET_STRING_free(ASN1_OCTET_STRING * a);

c_proto int ASN1_OCTET_STRING_set(ASN1_OCTET_STRING * str, const unsigned char * data, int len);

c_proto ASN1_STRING * ASN1_item_pack(void * obj, const ASN1_ITEM * it, ASN1_OCTET_STRING * * oct);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_find_sigid_algs(int signid, int * pdig_nid, int * ppkey_nid);

c_proto int EVP_PKEY_is_a(const EVP_PKEY * pkey, const char * name);

c_proto int EVP_PKEY_CTX_get_params(EVP_PKEY_CTX * ctx, OSSL_PARAM * params);

c_proto EVP_PKEY * EVP_PKEY_CTX_get0_pkey(EVP_PKEY_CTX * ctx);

c_typedef_fn int EVP_PKEY_gen_cb(EVP_PKEY_CTX *);

c_proto int EVP_PKEY_CTX_set_rsa_padding(EVP_PKEY_CTX * ctx, int pad_mode);

c_proto int EVP_PKEY_CTX_get_rsa_padding(EVP_PKEY_CTX * ctx, int * pad_mode);

c_proto int EVP_PKEY_CTX_set_rsa_mgf1_md(EVP_PKEY_CTX * ctx, const EVP_MD * md);

c_proto int EVP_PKEY_CTX_get_rsa_mgf1_md(EVP_PKEY_CTX * ctx, const EVP_MD * * md);

c_proto int EVP_PKEY_CTX_set_rsa_oaep_md(EVP_PKEY_CTX * ctx, const EVP_MD * md);

c_proto int EVP_PKEY_CTX_get_rsa_oaep_md(EVP_PKEY_CTX * ctx, const EVP_MD * * md);

c_proto int EVP_PKEY_CTX_set0_rsa_oaep_label(EVP_PKEY_CTX * ctx, void * label, int llen);

c_proto int EVP_PKEY_CTX_get0_rsa_oaep_label(EVP_PKEY_CTX * ctx, unsigned char * * label);

c_struct rsa_oaep_params_st {
  X509_ALGOR * hashFunc;
  X509_ALGOR * maskGenFunc;
  X509_ALGOR * pSourceFunc;
  X509_ALGOR * maskHash;
};

c_proto extern RSA_OAEP_PARAMS * RSA_OAEP_PARAMS_new(void);

c_proto extern void RSA_OAEP_PARAMS_free(RSA_OAEP_PARAMS * a);

c_proto extern const ASN1_ITEM * RSA_OAEP_PARAMS_it(void);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_ATTRIBUTE;

c_proto int X509_ALGOR_set0(X509_ALGOR * alg, ASN1_OBJECT * aobj, int ptype, void * pval);

c_proto void X509_ALGOR_get0(const ASN1_OBJECT * * paobj, int * pptype, const void * * ppval, const X509_ALGOR * algor);

c_proto extern X509_ALGOR * d2i_X509_ALGOR(X509_ALGOR * * a, const unsigned char * * in, long len);

c_fwd struct CMS_SignerInfo_st;

c_typedef struct CMS_SignerInfo_st CMS_SignerInfo;

c_fwd struct CMS_RecipientInfo_st;

c_typedef struct CMS_RecipientInfo_st CMS_RecipientInfo;

c_fwd struct CMS_OtherKeyAttribute_st;

c_typedef struct CMS_OtherKeyAttribute_st CMS_OtherKeyAttribute;

c_fwd struct stack_st_CMS_RecipientEncryptedKey;

c_proto EVP_PKEY_CTX * CMS_RecipientInfo_get0_pkey_ctx(CMS_RecipientInfo * ri);

c_proto int CMS_RecipientInfo_ktri_get0_algs(CMS_RecipientInfo * ri, EVP_PKEY * * pk, X509 * * recip, X509_ALGOR * * palg);

c_proto EVP_PKEY_CTX * CMS_SignerInfo_get0_pkey_ctx(CMS_SignerInfo * si);

c_proto void CMS_SignerInfo_get0_algs(CMS_SignerInfo * si, EVP_PKEY * * pk, X509 * * signer, X509_ALGOR * * pdig, X509_ALGOR * * psig);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_global extern const char *const OSSL_SIGNATURE_PARAM_algorithm_id;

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

c_proto int ossl_x509_algor_new_from_md(X509_ALGOR * * palg, const EVP_MD * md);

c_proto const EVP_MD * ossl_x509_algor_get_md(X509_ALGOR * alg);

c_proto X509_ALGOR * ossl_x509_algor_mgf1_decode(X509_ALGOR * alg);

c_proto int ossl_x509_algor_md_to_mgf1(X509_ALGOR * * palg, const EVP_MD * mgf1md);

c_proto X509_ALGOR * ossl_X509_ALGOR_from_nid(int nid, int ptype, void * pval);

c_fwd struct ecx_key_st;

c_typedef struct ecx_key_st ECX_KEY;

c_proto ASN1_STRING * ossl_rsa_ctx_to_pss_string(EVP_PKEY_CTX * pkctx);

c_proto int ossl_rsa_pss_to_ctx(EVP_MD_CTX * ctx, EVP_PKEY_CTX * pkctx, const X509_ALGOR * sigalg, EVP_PKEY * pkey);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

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

c_fwd struct CMS_IssuerAndSerialNumber_st;

c_typedef struct CMS_IssuerAndSerialNumber_st CMS_IssuerAndSerialNumber;

c_fwd struct CMS_SignerIdentifier_st;

c_typedef struct CMS_SignerIdentifier_st CMS_SignerIdentifier;

c_fwd struct CMS_KeyTransRecipientInfo_st;

c_typedef struct CMS_KeyTransRecipientInfo_st CMS_KeyTransRecipientInfo;

c_fwd struct CMS_OriginatorPublicKey_st;

c_typedef struct CMS_OriginatorPublicKey_st CMS_OriginatorPublicKey;

c_fwd struct CMS_OriginatorIdentifierOrKey_st;

c_typedef struct CMS_OriginatorIdentifierOrKey_st CMS_OriginatorIdentifierOrKey;

c_fwd struct CMS_KeyAgreeRecipientInfo_st;

c_typedef struct CMS_KeyAgreeRecipientInfo_st CMS_KeyAgreeRecipientInfo;

c_fwd struct CMS_KEKIdentifier_st;

c_typedef struct CMS_KEKIdentifier_st CMS_KEKIdentifier;

c_fwd struct CMS_KEKRecipientInfo_st;

c_typedef struct CMS_KEKRecipientInfo_st CMS_KEKRecipientInfo;

c_fwd struct CMS_PasswordRecipientInfo_st;

c_typedef struct CMS_PasswordRecipientInfo_st CMS_PasswordRecipientInfo;

c_fwd struct CMS_OtherRecipientInfo_st;

c_typedef struct CMS_OtherRecipientInfo_st CMS_OtherRecipientInfo;

c_fwd struct CMS_KEMRecipientInfo_st;

c_typedef struct CMS_KEMRecipientInfo_st CMS_KEMRecipientInfo;

c_fwd struct CMS_CTX_st;

c_typedef struct CMS_CTX_st CMS_CTX;

c_struct CMS_CTX_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_struct CMS_SignerInfo_st {
  int32_t version;
  CMS_SignerIdentifier * sid;
  X509_ALGOR * digestAlgorithm;
  struct stack_st_X509_ATTRIBUTE * signedAttrs;
  X509_ALGOR * signatureAlgorithm;
  ASN1_OCTET_STRING * signature;
  struct stack_st_X509_ATTRIBUTE * unsignedAttrs;
  X509 * signer;
  EVP_PKEY * pkey;
  EVP_MD_CTX * mctx;
  EVP_PKEY_CTX * pctx;
  const CMS_CTX * cms_ctx;
  int omit_signing_time;
  int verify_result;
  int cert_verified;
  int attr_verified;
  int content_verified;
};

c_struct CMS_SignerIdentifier_st {
  int type;
  union {
    CMS_IssuerAndSerialNumber * issuerAndSerialNumber;
    ASN1_OCTET_STRING * subjectKeyIdentifier;
  } d;
};

c_struct CMS_RecipientInfo_st {
  int encoded_type;
  union {
    CMS_KeyTransRecipientInfo * ktri;
    CMS_KeyAgreeRecipientInfo * kari;
    CMS_KEKRecipientInfo * kekri;
    CMS_PasswordRecipientInfo * pwri;
    CMS_OtherRecipientInfo * ori;
  } d;
  int type;
};

c_typedef CMS_SignerIdentifier CMS_RecipientIdentifier;

c_struct CMS_KeyTransRecipientInfo_st {
  int32_t version;
  CMS_RecipientIdentifier * rid;
  X509_ALGOR * keyEncryptionAlgorithm;
  ASN1_OCTET_STRING * encryptedKey;
  X509 * recip;
  EVP_PKEY * pkey;
  EVP_PKEY_CTX * pctx;
  const CMS_CTX * cms_ctx;
};

c_struct CMS_KeyAgreeRecipientInfo_st {
  int32_t version;
  CMS_OriginatorIdentifierOrKey * originator;
  ASN1_OCTET_STRING * ukm;
  X509_ALGOR * keyEncryptionAlgorithm;
  struct stack_st_CMS_RecipientEncryptedKey * recipientEncryptedKeys;
  EVP_PKEY_CTX * pctx;
  EVP_CIPHER_CTX * ctx;
  const CMS_CTX * cms_ctx;
};

c_struct CMS_OriginatorIdentifierOrKey_st {
  int type;
  union {
    CMS_IssuerAndSerialNumber * issuerAndSerialNumber;
    ASN1_OCTET_STRING * subjectKeyIdentifier;
    CMS_OriginatorPublicKey * originatorKey;
  } d;
};

c_struct CMS_OriginatorPublicKey_st {
  X509_ALGOR * algorithm;
  ASN1_BIT_STRING * publicKey;
};

c_struct CMS_KEKRecipientInfo_st {
  int32_t version;
  CMS_KEKIdentifier * kekid;
  X509_ALGOR * keyEncryptionAlgorithm;
  ASN1_OCTET_STRING * encryptedKey;
  unsigned char * key;
  size_t keylen;
  const CMS_CTX * cms_ctx;
};

c_struct CMS_KEKIdentifier_st {
  ASN1_OCTET_STRING * keyIdentifier;
  ASN1_GENERALIZEDTIME * date;
  CMS_OtherKeyAttribute * other;
};

c_struct CMS_PasswordRecipientInfo_st {
  int32_t version;
  X509_ALGOR * keyDerivationAlgorithm;
  X509_ALGOR * keyEncryptionAlgorithm;
  ASN1_OCTET_STRING * encryptedKey;
  unsigned char * pass;
  size_t passlen;
  const CMS_CTX * cms_ctx;
};

c_struct CMS_OtherRecipientInfo_st {
  ASN1_OBJECT * oriType;
  union {
    CMS_KEMRecipientInfo * kemri;
    ASN1_TYPE * other;
  } d;
};

c_struct CMS_KEMRecipientInfo_st {
  int32_t version;
  CMS_RecipientIdentifier * rid;
  X509_ALGOR * kem;
  ASN1_OCTET_STRING * kemct;
  X509_ALGOR * kdf;
  uint32_t kekLength;
  ASN1_OCTET_STRING * ukm;
  X509_ALGOR * wrap;
  ASN1_OCTET_STRING * encryptedKey;
  EVP_PKEY_CTX * pctx;
  EVP_CIPHER_CTX * ctx;
  const CMS_CTX * cms_ctx;
};

c_struct CMS_IssuerAndSerialNumber_st {
  X509_NAME * issuer;
  ASN1_INTEGER * serialNumber;
};

c_struct CMS_OtherKeyAttribute_st {
  ASN1_OBJECT * keyAttrId;
  ASN1_TYPE * keyAttr;
};

c_fn static RSA_OAEP_PARAMS * rsa_oaep_decode(const X509_ALGOR * alg) {
  RSA_OAEP_PARAMS * oaep;
  oaep = ASN1_TYPE_unpack_sequence((RSA_OAEP_PARAMS_it()), alg->parameter);
  if (oaep == ((void *)0))
    return ((void *)0);
  if (oaep->maskGenFunc != ((void *)0)) {
    oaep->maskHash = ossl_x509_algor_mgf1_decode(oaep->maskGenFunc);
    if (oaep->maskHash == ((void *)0)) {
      RSA_OAEP_PARAMS_free(oaep);
      return ((void *)0);
    }
  }
  return oaep;
}

c_fn static int rsa_cms_decrypt(CMS_RecipientInfo * ri) {
  EVP_PKEY_CTX * pkctx;
  X509_ALGOR * cmsalg;
  int nid;
  int rv = -1;
  const unsigned char * label = ((void *)0);
  size_t labellen = 0;
  const EVP_MD * mgf1md = ((void *)0);
  const EVP_MD * md = ((void *)0);
  RSA_OAEP_PARAMS * oaep;
  const ASN1_OBJECT * aoid;
  const void * parameter = ((void *)0);
  int ptype = 0;
  pkctx = CMS_RecipientInfo_get0_pkey_ctx(ri);
  if (pkctx == ((void *)0))
    return 0;
  if (!CMS_RecipientInfo_ktri_get0_algs(ri, ((void *)0), ((void *)0), &cmsalg))
    return -1;
  nid = OBJ_obj2nid(cmsalg->algorithm);
  if (nid == 6)
    return 1;
  if (nid != 919) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_rsa.c", 62, __func__), ERR_set_error)((46), (192), ((void *)0));
    return -1;
  }
  oaep = rsa_oaep_decode(cmsalg);
  if (oaep == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_rsa.c", 69, __func__), ERR_set_error)((46), (191), ((void *)0));
    goto err;
  }
  mgf1md = ossl_x509_algor_get_md(oaep->maskHash);
  if (mgf1md == ((void *)0))
    goto err;
  md = ossl_x509_algor_get_md(oaep->hashFunc);
  if (md == ((void *)0))
    goto err;
  if (oaep->pSourceFunc != ((void *)0)) {
    X509_ALGOR_get0(&aoid, &ptype, &parameter, oaep->pSourceFunc);
    if (OBJ_obj2nid(aoid) != 935) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_rsa.c", 84, __func__), ERR_set_error)((46), (193), ((void *)0));
      goto err;
    }
    if (ptype != 4) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_rsa.c", 88, __func__), ERR_set_error)((46), (190), ((void *)0));
      goto err;
    }
    label = ASN1_STRING_get0_data(parameter);
    labellen = ASN1_STRING_get_length(parameter);
    if (labellen > 2147483647)
      goto err;
  }
  if (EVP_PKEY_CTX_set_rsa_padding(pkctx, 4) <= 0)
    goto err;
  if (EVP_PKEY_CTX_set_rsa_oaep_md(pkctx, md) <= 0)
    goto err;
  if (EVP_PKEY_CTX_set_rsa_mgf1_md(pkctx, mgf1md) <= 0)
    goto err;
  if (label != ((void *)0)) {
    unsigned char * dup_label = CRYPTO_memdup((label), labellen, "crypto/cms/cms_rsa.c", 105);
    if (dup_label == ((void *)0))
      goto err;
    if (EVP_PKEY_CTX_set0_rsa_oaep_label(pkctx, dup_label, (int)labellen) <= 0) {
      CRYPTO_free(dup_label, "crypto/cms/cms_rsa.c", 111);
      goto err;
    }
  }
  rv = 1;
  err:
  RSA_OAEP_PARAMS_free(oaep);
  return rv;
}

c_fn static int rsa_cms_encrypt(CMS_RecipientInfo * ri) {
  const EVP_MD * md;
  const EVP_MD * mgf1md;
  RSA_OAEP_PARAMS * oaep = ((void *)0);
  ASN1_STRING * os = ((void *)0);
  ASN1_OCTET_STRING * los = ((void *)0);
  X509_ALGOR * alg;
  EVP_PKEY_CTX * pkctx = CMS_RecipientInfo_get0_pkey_ctx(ri);
  int pad_mode = 1;
  int rv = 0;
  int labellen;
  unsigned char * label;
  if (CMS_RecipientInfo_ktri_get0_algs(ri, ((void *)0), ((void *)0), &alg) <= 0)
    return 0;
  if (pkctx != ((void *)0)) {
    if (EVP_PKEY_CTX_get_rsa_padding(pkctx, &pad_mode) <= 0)
      return 0;
  }
  if (pad_mode == 1)
    return X509_ALGOR_set0(alg, OBJ_nid2obj(6), 5, ((void *)0));
  if (pad_mode != 4)
    return 0;
  if (EVP_PKEY_CTX_get_rsa_oaep_md(pkctx, &md) <= 0)
    goto err;
  if (EVP_PKEY_CTX_get_rsa_mgf1_md(pkctx, &mgf1md) <= 0)
    goto err;
  labellen = EVP_PKEY_CTX_get0_rsa_oaep_label(pkctx, &label);
  if (labellen < 0)
    goto err;
  oaep = RSA_OAEP_PARAMS_new();
  if (oaep == ((void *)0))
    goto err;
  if (!ossl_x509_algor_new_from_md(&oaep->hashFunc, md))
    goto err;
  if (!ossl_x509_algor_md_to_mgf1(&oaep->maskGenFunc, mgf1md))
    goto err;
  if (labellen > 0) {
    los = ASN1_OCTET_STRING_new();
    if (los == ((void *)0))
      goto err;
    if (!ASN1_OCTET_STRING_set(los, label, labellen))
      goto err;
    oaep->pSourceFunc = ossl_X509_ALGOR_from_nid(935, 4, los);
    if (oaep->pSourceFunc == ((void *)0))
      goto err;
    los = ((void *)0);
  }
  if (!ASN1_item_pack(oaep, (RSA_OAEP_PARAMS_it()), &os))
    goto err;
  if (!X509_ALGOR_set0(alg, OBJ_nid2obj(919), 16, os))
    goto err;
  os = ((void *)0);
  rv = 1;
  err:
  RSA_OAEP_PARAMS_free(oaep);
  ASN1_STRING_free(os);
  ASN1_OCTET_STRING_free(los);
  return rv;
}

c_fn int ossl_cms_rsa_envelope(CMS_RecipientInfo * ri, int decrypt) {
  ((void)(0));
  if (decrypt == 1)
    return rsa_cms_decrypt(ri);
  if (decrypt == 0)
    return rsa_cms_encrypt(ri);
  (ERR_new(), ERR_set_debug("crypto/cms/cms_rsa.c", 200, __func__), ERR_set_error)((46), (125), ((void *)0));
  return 0;
}

c_fn static int rsa_cms_sign(CMS_SignerInfo * si) {
  int pad_mode = 1;
  X509_ALGOR * alg;
  EVP_PKEY_CTX * pkctx = CMS_SignerInfo_get0_pkey_ctx(si);
  unsigned char aid[128];
  const unsigned char * pp = aid;
  size_t aid_len = 0;
  OSSL_PARAM params[2];
  CMS_SignerInfo_get0_algs(si, ((void *)0), ((void *)0), ((void *)0), &alg);
  if (pkctx != ((void *)0)) {
    if (EVP_PKEY_CTX_get_rsa_padding(pkctx, &pad_mode) <= 0)
      return 0;
  }
  if (pad_mode == 1)
    return X509_ALGOR_set0(alg, OBJ_nid2obj(6), 5, ((void *)0));
  if (pad_mode != 6)
    return 0;
  if ((pkctx)->keymgmt == ((void *)0)) {
    ASN1_STRING * os = ((void *)0);
    os = ossl_rsa_ctx_to_pss_string(pkctx);
    if (os == ((void *)0))
      return 0;
    if (X509_ALGOR_set0(alg, OBJ_nid2obj(912), 16, os))
      return 1;
    ASN1_STRING_free(os);
    return 0;
  }
  params[0] = OSSL_PARAM_construct_octet_string(OSSL_SIGNATURE_PARAM_algorithm_id, aid, (sizeof((aid))));
  params[1] = OSSL_PARAM_construct_end();
  if (EVP_PKEY_CTX_get_params(pkctx, params) <= 0)
    return 0;
  if ((aid_len = params[0].return_size) == 0)
    return 0;
  if (d2i_X509_ALGOR(&alg, &pp, (long)aid_len) == ((void *)0))
    return 0;
  return 1;
}

c_fn static int rsa_cms_verify(CMS_SignerInfo * si) {
  int nid;
  int nid2;
  X509_ALGOR * alg;
  EVP_PKEY_CTX * pkctx = CMS_SignerInfo_get0_pkey_ctx(si);
  EVP_PKEY * pkey = EVP_PKEY_CTX_get0_pkey(pkctx);
  CMS_SignerInfo_get0_algs(si, ((void *)0), ((void *)0), ((void *)0), &alg);
  nid = OBJ_obj2nid(alg->algorithm);
  if (nid == 912)
    return ossl_rsa_pss_to_ctx(((void *)0), pkctx, alg, ((void *)0)) > 0;
  if (EVP_PKEY_is_a(pkey, "RSA-PSS")) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_rsa.c", 266, __func__), ERR_set_error)((4), (144), ((void *)0));
    return 0;
  }
  if (nid == 6)
    return 1;
  if (OBJ_find_sigid_algs(nid, ((void *)0), &nid2)) {
    if (nid2 == 6)
      return 1;
  }
  return 0;
}

c_fn int ossl_cms_rsa_sign(CMS_SignerInfo * si, int verify) {
  ((void)(0));
  if (verify == 1)
    return rsa_cms_verify(si);
  if (verify == 0)
    return rsa_cms_sign(si);
  (ERR_new(), ERR_set_debug("crypto/cms/cms_rsa.c", 289, __func__), ERR_set_error)((46), (125), ((void *)0));
  return 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoCms.CmsRsa
