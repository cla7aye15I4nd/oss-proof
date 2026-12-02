import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCms.CmsEc

open C99

c_tu_begin sourceTU "crypto/cms/cms_ec.c"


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

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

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

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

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

c_typedef_fn void * OSSL_FUNC_cipher_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_update_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_cipher_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_encrypt_init_fn(void *, const unsigned char *, size_t, size_t, const unsigned char * *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_decrypt_init_fn(void *, const unsigned char *, size_t, size_t, const unsigned char * *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_update_fn(void *, size_t, unsigned char * *, size_t *, const size_t *, const unsigned char * *, const size_t *);

c_typedef_fn int OSSL_FUNC_cipher_pipeline_final_fn(void *, size_t, unsigned char * *, size_t *, const size_t *);

c_typedef_fn void OSSL_FUNC_cipher_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_cipher_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_skey_init_fn(void *, void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_skey_init_fn(void *, void *, const unsigned char *, size_t, const OSSL_PARAM *);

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

c_proto extern ASN1_TYPE * ASN1_TYPE_new(void);

c_proto extern void ASN1_TYPE_free(ASN1_TYPE * a);

c_proto int ASN1_TYPE_get(const ASN1_TYPE * a);

c_proto ASN1_STRING * ASN1_STRING_new(void);

c_proto void ASN1_STRING_free(ASN1_STRING * a);

c_proto void ASN1_STRING_set0(ASN1_STRING * str, void * data, int len);

c_proto size_t ASN1_STRING_get_length(const ASN1_STRING * x);

c_proto const unsigned char * ASN1_STRING_get0_data(const ASN1_STRING * x);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto const char * OBJ_nid2sn(int n);

c_proto int OBJ_obj2nid(const ASN1_OBJECT * o);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

c_proto int OBJ_find_sigid_algs(int signid, int * pdig_nid, int * ppkey_nid);

c_proto int OBJ_find_sigid_by_algs(int * psignid, int dig_nid, int pkey_nid);

c_proto int EVP_MD_get_type(const EVP_MD * md);

c_proto int EVP_CIPHER_get_mode(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_get_type(const EVP_CIPHER * cipher);

c_proto EVP_CIPHER * EVP_CIPHER_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_CIPHER_free(EVP_CIPHER * cipher);

c_proto const EVP_CIPHER * EVP_CIPHER_CTX_get0_cipher(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_get_key_length(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_EncryptInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv);

c_proto const EVP_MD * EVP_sha1(void);

c_proto const EVP_MD * EVP_get_digestbyname(const char * name);

c_proto EVP_PKEY * EVP_PKEY_new(void);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto int EVP_PKEY_copy_parameters(EVP_PKEY * to, const EVP_PKEY * from);

c_proto int EVP_PKEY_set1_encoded_public_key(EVP_PKEY * pkey, const unsigned char * pub, size_t publen);

c_proto size_t EVP_PKEY_get1_encoded_public_key(EVP_PKEY * pkey, unsigned char * * ppub);

c_proto int EVP_CIPHER_param_to_asn1(EVP_CIPHER_CTX * c, ASN1_TYPE * type);

c_proto int EVP_CIPHER_asn1_to_param(EVP_CIPHER_CTX * c, ASN1_TYPE * type);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_new_from_name(OSSL_LIB_CTX * libctx, const char * name, const char * propquery);

c_proto void EVP_PKEY_CTX_free(EVP_PKEY_CTX * ctx);

c_proto EVP_PKEY * EVP_PKEY_CTX_get0_pkey(EVP_PKEY_CTX * ctx);

c_proto EVP_PKEY * EVP_PKEY_CTX_get0_peerkey(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_derive_set_peer(EVP_PKEY_CTX * ctx, EVP_PKEY * peer);

c_typedef_fn int EVP_PKEY_gen_cb(EVP_PKEY_CTX *);

c_proto int EVP_PKEY_paramgen_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_paramgen(EVP_PKEY_CTX * ctx, EVP_PKEY * * ppkey);

c_proto int EVP_PKEY_CTX_set_group_name(EVP_PKEY_CTX * ctx, const char * name);

c_proto OSSL_LIB_CTX * EVP_PKEY_CTX_get0_libctx(EVP_PKEY_CTX * ctx);

c_proto const char * EVP_PKEY_CTX_get0_propq(const EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_CTX_set_ecdh_cofactor_mode(EVP_PKEY_CTX * ctx, int cofactor_mode);

c_proto int EVP_PKEY_CTX_get_ecdh_cofactor_mode(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_CTX_set_ecdh_kdf_type(EVP_PKEY_CTX * ctx, int kdf);

c_proto int EVP_PKEY_CTX_get_ecdh_kdf_type(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_CTX_set_ecdh_kdf_md(EVP_PKEY_CTX * ctx, const EVP_MD * md);

c_proto int EVP_PKEY_CTX_get_ecdh_kdf_md(EVP_PKEY_CTX * ctx, const EVP_MD * * md);

c_proto int EVP_PKEY_CTX_set_ecdh_kdf_outlen(EVP_PKEY_CTX * ctx, int len);

c_proto int EVP_PKEY_CTX_set0_ecdh_kdf_ukm(EVP_PKEY_CTX * ctx, unsigned char * ukm, int len);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_ATTRIBUTE;

c_proto int X509_ALGOR_set0(X509_ALGOR * alg, ASN1_OBJECT * aobj, int ptype, void * pval);

c_proto void X509_ALGOR_get0(const ASN1_OBJECT * * paobj, int * pptype, const void * * ppval, const X509_ALGOR * algor);

c_proto extern X509_ALGOR * X509_ALGOR_new(void);

c_proto extern void X509_ALGOR_free(X509_ALGOR * a);

c_proto extern X509_ALGOR * d2i_X509_ALGOR(X509_ALGOR * * a, const unsigned char * * in, long len);

c_proto extern int i2d_X509_ALGOR(const X509_ALGOR * a, unsigned char * * out);

c_fwd struct CMS_RecipientInfo_st;

c_typedef struct CMS_RecipientInfo_st CMS_RecipientInfo;

c_fwd struct CMS_OtherKeyAttribute_st;

c_typedef struct CMS_OtherKeyAttribute_st CMS_OtherKeyAttribute;

c_fwd struct stack_st_CMS_RecipientEncryptedKey;

c_proto EVP_PKEY_CTX * CMS_RecipientInfo_get0_pkey_ctx(CMS_RecipientInfo * ri);

c_proto int CMS_RecipientInfo_kari_get0_alg(CMS_RecipientInfo * ri, X509_ALGOR * * palg, ASN1_OCTET_STRING * * pukm);

c_proto int CMS_RecipientInfo_kari_get0_orig_id(CMS_RecipientInfo * ri, X509_ALGOR * * pubalg, ASN1_BIT_STRING * * pubkey, ASN1_OCTET_STRING * * keyid, X509_NAME * * issuer, ASN1_INTEGER * * sno);

c_proto EVP_CIPHER_CTX * CMS_RecipientInfo_kari_get0_ctx(CMS_RecipientInfo * ri);

c_proto int CMS_SharedInfo_encode(unsigned char * * pder, X509_ALGOR * kekalg, ASN1_OCTET_STRING * ukm, int keylen);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void OSSL_DECODER_CTX_free(OSSL_DECODER_CTX * ctx);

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

c_proto void ossl_asn1_bit_string_set_unused_bits(ASN1_STRING * str, unsigned int num);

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

c_struct evp_cipher_st {
  int nid;
  int block_size;
  int key_len;
  int iv_len;
  unsigned long flags;
  int origin;
  int name_id;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_cipher_newctx_fn * newctx;
  OSSL_FUNC_cipher_encrypt_init_fn * einit;
  OSSL_FUNC_cipher_decrypt_init_fn * dinit;
  OSSL_FUNC_cipher_update_fn * cupdate;
  OSSL_FUNC_cipher_final_fn * cfinal;
  OSSL_FUNC_cipher_cipher_fn * ccipher;
  OSSL_FUNC_cipher_pipeline_encrypt_init_fn * p_einit;
  OSSL_FUNC_cipher_pipeline_decrypt_init_fn * p_dinit;
  OSSL_FUNC_cipher_pipeline_update_fn * p_cupdate;
  OSSL_FUNC_cipher_pipeline_final_fn * p_cfinal;
  OSSL_FUNC_cipher_freectx_fn * freectx;
  OSSL_FUNC_cipher_dupctx_fn * dupctx;
  OSSL_FUNC_cipher_get_params_fn * get_params;
  OSSL_FUNC_cipher_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_cipher_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_cipher_gettable_params_fn * gettable_params;
  OSSL_FUNC_cipher_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_cipher_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_cipher_encrypt_skey_init_fn * einit_skey;
  OSSL_FUNC_cipher_decrypt_skey_init_fn * dinit_skey;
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

c_fn static EVP_PKEY * pkey_type2param(int ptype, const void * pval, OSSL_LIB_CTX * libctx, const char * propq) {
  EVP_PKEY * pkey = ((void *)0);
  EVP_PKEY_CTX * pctx = ((void *)0);
  OSSL_DECODER_CTX * ctx = ((void *)0);
  if (ptype == 16) {
    const ASN1_STRING * pstr = pval;
    const unsigned char * pm = pstr->data;
    size_t pmlen = (size_t)pstr->length;
    int selection = (4 | 128);
    ctx = OSSL_DECODER_CTX_new_for_pkey(&pkey, "DER", ((void *)0), "EC", selection, libctx, propq);
    if (ctx == ((void *)0))
      goto err;
    if (!OSSL_DECODER_from_data(ctx, &pm, &pmlen)) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_ec.c", 39, __func__), ERR_set_error)((46), (187), ((void *)0));
      goto err;
    }
    OSSL_DECODER_CTX_free(ctx);
    return pkey;
  } else
    if (ptype == 6) {
      const ASN1_OBJECT * poid = pval;
      char groupname[50];
      pctx = EVP_PKEY_CTX_new_from_name(libctx, "EC", propq);
      if (pctx == ((void *)0) || EVP_PKEY_paramgen_init(pctx) <= 0)
        goto err;
      if (OBJ_obj2txt(groupname, (sizeof((groupname))), poid, 0) <= 0 || EVP_PKEY_CTX_set_group_name(pctx, groupname) <= 0) {
        (ERR_new(), ERR_set_debug("crypto/cms/cms_ec.c", 54, __func__), ERR_set_error)((46), (187), ((void *)0));
        goto err;
      }
      if (EVP_PKEY_paramgen(pctx, &pkey) <= 0)
        goto err;
      EVP_PKEY_CTX_free(pctx);
      return pkey;
    }
  (ERR_new(), ERR_set_debug("crypto/cms/cms_ec.c", 63, __func__), ERR_set_error)((46), (187), ((void *)0));
  return ((void *)0);
  err:
  EVP_PKEY_free(pkey);
  EVP_PKEY_CTX_free(pctx);
  OSSL_DECODER_CTX_free(ctx);
  return ((void *)0);
}

c_fn static int ecdh_cms_set_peerkey(EVP_PKEY_CTX * pctx, X509_ALGOR * alg, ASN1_BIT_STRING * pubkey) {
  const ASN1_OBJECT * aoid;
  int atype;
  const void * aval;
  int rv = 0;
  EVP_PKEY * pkpeer = ((void *)0);
  const unsigned char * p;
  size_t plen;
  X509_ALGOR_get0(&aoid, &atype, &aval, alg);
  if (OBJ_obj2nid(aoid) != 408)
    goto err;
  if (atype == -1 || atype == 5) {
    EVP_PKEY * pk;
    pk = EVP_PKEY_CTX_get0_pkey(pctx);
    if (pk == ((void *)0))
      goto err;
    pkpeer = EVP_PKEY_new();
    if (pkpeer == ((void *)0))
      goto err;
    if (!EVP_PKEY_copy_parameters(pkpeer, pk))
      goto err;
  } else {
    pkpeer = pkey_type2param(atype, aval, EVP_PKEY_CTX_get0_libctx(pctx), EVP_PKEY_CTX_get0_propq(pctx));
    if (pkpeer == ((void *)0))
      goto err;
  }
  plen = ASN1_STRING_get_length(pubkey);
  if (plen > 2147483647)
    goto err;
  p = ASN1_STRING_get0_data(pubkey);
  if (p == ((void *)0) || plen == 0)
    goto err;
  if (EVP_PKEY_set1_encoded_public_key(pkpeer, p, (int)plen) <= 0)
    goto err;
  if (EVP_PKEY_derive_set_peer(pctx, pkpeer) > 0)
    rv = 1;
  err:
  EVP_PKEY_free(pkpeer);
  return rv;
}

c_fn static int ecdh_cms_set_kdf_param(EVP_PKEY_CTX * pctx, int eckdf_nid) {
  int kdf_nid;
  int kdfmd_nid;
  int cofactor;
  const EVP_MD * kdf_md;
  if (eckdf_nid == 0)
    return 0;
  if (!OBJ_find_sigid_algs(eckdf_nid, &kdfmd_nid, &kdf_nid))
    return 0;
  if (kdf_nid == 946)
    cofactor = 0;
  else
    if (kdf_nid == 947)
      cofactor = 1;
    else
      return 0;
  if (EVP_PKEY_CTX_set_ecdh_cofactor_mode(pctx, cofactor) <= 0)
    return 0;
  if (EVP_PKEY_CTX_set_ecdh_kdf_type(pctx, 2) <= 0)
    return 0;
  kdf_md = EVP_get_digestbyname(OBJ_nid2sn(kdfmd_nid));
  if (!kdf_md)
    return 0;
  if (EVP_PKEY_CTX_set_ecdh_kdf_md(pctx, kdf_md) <= 0)
    return 0;
  return 1;
}

c_fn static int ecdh_cms_set_shared_info(EVP_PKEY_CTX * pctx, CMS_RecipientInfo * ri) {
  int rv = 0;
  X509_ALGOR * alg;
  X509_ALGOR * kekalg = ((void *)0);
  ASN1_OCTET_STRING * ukm;
  const unsigned char * p;
  unsigned char * der = ((void *)0);
  int keylen;
  int plen_i;
  size_t plen;
  EVP_CIPHER * kekcipher = ((void *)0);
  EVP_CIPHER_CTX * kekctx;
  const ASN1_OBJECT * aoid = ((void *)0);
  int ptype = 0;
  const void * parameter = ((void *)0);
  char name[50];
  if (!CMS_RecipientInfo_kari_get0_alg(ri, &alg, &ukm))
    return 0;
  X509_ALGOR_get0(&aoid, &ptype, &parameter, alg);
  if (!ecdh_cms_set_kdf_param(pctx, OBJ_obj2nid(aoid))) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_ec.c", 184, __func__), ERR_set_error)((46), (186), ((void *)0));
    return 0;
  }
  if (ptype != 16)
    return 0;
  p = ASN1_STRING_get0_data(parameter);
  plen = ASN1_STRING_get_length(parameter);
  if (plen > 2147483647)
    goto err;
  kekalg = d2i_X509_ALGOR(((void *)0), &p, (int)plen);
  if (kekalg == ((void *)0))
    goto err;
  kekctx = CMS_RecipientInfo_kari_get0_ctx(ri);
  if (kekctx == ((void *)0))
    goto err;
  OBJ_obj2txt(name, (sizeof((name))), kekalg->algorithm, 0);
  kekcipher = EVP_CIPHER_fetch(pctx->libctx, name, pctx->propquery);
  if (kekcipher == ((void *)0) || EVP_CIPHER_get_mode(kekcipher) != 65538)
    goto err;
  if (!EVP_EncryptInit_ex(kekctx, kekcipher, ((void *)0), ((void *)0), ((void *)0)))
    goto err;
  if (EVP_CIPHER_asn1_to_param(kekctx, kekalg->parameter) <= 0)
    goto err;
  keylen = EVP_CIPHER_CTX_get_key_length(kekctx);
  if (EVP_PKEY_CTX_set_ecdh_kdf_outlen(pctx, keylen) <= 0)
    goto err;
  plen_i = CMS_SharedInfo_encode(&der, kekalg, ukm, keylen);
  if (plen_i <= 0)
    goto err;
  if (EVP_PKEY_CTX_set0_ecdh_kdf_ukm(pctx, der, plen_i) <= 0)
    goto err;
  der = ((void *)0);
  rv = 1;
  err:
  EVP_CIPHER_free(kekcipher);
  X509_ALGOR_free(kekalg);
  CRYPTO_free(der, "crypto/cms/cms_ec.c", 227);
  return rv;
}

c_fn static int ecdh_cms_decrypt(CMS_RecipientInfo * ri) {
  EVP_PKEY_CTX * pctx;
  pctx = CMS_RecipientInfo_get0_pkey_ctx(ri);
  if (pctx == ((void *)0))
    return 0;
  if (!EVP_PKEY_CTX_get0_peerkey(pctx)) {
    X509_ALGOR * alg;
    ASN1_BIT_STRING * pubkey;
    if (!CMS_RecipientInfo_kari_get0_orig_id(ri, &alg, &pubkey, ((void *)0), ((void *)0), ((void *)0)))
      return 0;
    if (alg == ((void *)0) || pubkey == ((void *)0))
      return 0;
    if (!ecdh_cms_set_peerkey(pctx, alg, pubkey)) {
      (ERR_new(), ERR_set_debug("crypto/cms/cms_ec.c", 249, __func__), ERR_set_error)((46), (188), ((void *)0));
      return 0;
    }
  }
  if (!ecdh_cms_set_shared_info(pctx, ri)) {
    (ERR_new(), ERR_set_debug("crypto/cms/cms_ec.c", 255, __func__), ERR_set_error)((46), (189), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static int ecdh_cms_encrypt(CMS_RecipientInfo * ri) {
  EVP_PKEY_CTX * pctx;
  EVP_PKEY * pkey;
  EVP_CIPHER_CTX * ctx;
  int keylen;
  X509_ALGOR * talg;
  X509_ALGOR * wrap_alg = ((void *)0);
  const ASN1_OBJECT * aoid;
  ASN1_BIT_STRING * pubkey;
  ASN1_STRING * wrap_str;
  ASN1_OCTET_STRING * ukm;
  unsigned char * penc = ((void *)0);
  int penclen;
  int rv = 0;
  int ecdh_nid;
  int kdf_type;
  int kdf_nid;
  int wrap_nid;
  const EVP_MD * kdf_md;
  pctx = CMS_RecipientInfo_get0_pkey_ctx(ri);
  if (pctx == ((void *)0))
    return 0;
  pkey = EVP_PKEY_CTX_get0_pkey(pctx);
  if (!CMS_RecipientInfo_kari_get0_orig_id(ri, &talg, &pubkey, ((void *)0), ((void *)0), ((void *)0)))
    goto err;
  X509_ALGOR_get0(&aoid, ((void *)0), ((void *)0), talg);
  if (aoid == OBJ_nid2obj(0)) {
    size_t enckeylen;
    enckeylen = EVP_PKEY_get1_encoded_public_key(pkey, &penc);
    if (enckeylen > 2147483647 || enckeylen == 0)
      goto err;
    ASN1_STRING_set0(pubkey, penc, (int)enckeylen);
    ossl_asn1_bit_string_set_unused_bits(pubkey, 0);
    penc = ((void *)0);
    (void)X509_ALGOR_set0(talg, OBJ_nid2obj(408), -1, ((void *)0));
  }
  kdf_type = EVP_PKEY_CTX_get_ecdh_kdf_type(pctx);
  if (kdf_type <= 0)
    goto err;
  if (EVP_PKEY_CTX_get_ecdh_kdf_md(pctx, &kdf_md) <= 0)
    goto err;
  ecdh_nid = EVP_PKEY_CTX_get_ecdh_cofactor_mode(pctx);
  if (ecdh_nid < 0)
    goto err;
  else
    if (ecdh_nid == 0)
      ecdh_nid = 946;
    else
      if (ecdh_nid == 1)
        ecdh_nid = 947;
  if (kdf_type == 1) {
    kdf_type = 2;
    if (EVP_PKEY_CTX_set_ecdh_kdf_type(pctx, kdf_type) <= 0)
      goto err;
  } else
    goto err;
  if (kdf_md == ((void *)0)) {
    kdf_md = EVP_sha1();
    if (EVP_PKEY_CTX_set_ecdh_kdf_md(pctx, kdf_md) <= 0)
      goto err;
  }
  if (!CMS_RecipientInfo_kari_get0_alg(ri, &talg, &ukm))
    goto err;
  if (!OBJ_find_sigid_by_algs(&kdf_nid, EVP_MD_get_type(kdf_md), ecdh_nid))
    goto err;
  ctx = CMS_RecipientInfo_kari_get0_ctx(ri);
  wrap_nid = EVP_CIPHER_get_type(EVP_CIPHER_CTX_get0_cipher(ctx));
  keylen = EVP_CIPHER_CTX_get_key_length(ctx);
  wrap_alg = X509_ALGOR_new();
  if (wrap_alg == ((void *)0))
    goto err;
  wrap_alg->algorithm = OBJ_nid2obj(wrap_nid);
  wrap_alg->parameter = ASN1_TYPE_new();
  if (wrap_alg->parameter == ((void *)0))
    goto err;
  if (EVP_CIPHER_param_to_asn1(ctx, wrap_alg->parameter) <= 0)
    goto err;
  if (ASN1_TYPE_get(wrap_alg->parameter) == 0) {
    ASN1_TYPE_free(wrap_alg->parameter);
    wrap_alg->parameter = ((void *)0);
  }
  if (EVP_PKEY_CTX_set_ecdh_kdf_outlen(pctx, keylen) <= 0)
    goto err;
  penclen = CMS_SharedInfo_encode(&penc, wrap_alg, ukm, keylen);
  if (penclen <= 0)
    goto err;
  if (EVP_PKEY_CTX_set0_ecdh_kdf_ukm(pctx, penc, penclen) <= 0)
    goto err;
  penc = ((void *)0);
  penclen = i2d_X509_ALGOR(wrap_alg, &penc);
  if (penclen <= 0)
    goto err;
  wrap_str = ASN1_STRING_new();
  if (wrap_str == ((void *)0))
    goto err;
  ASN1_STRING_set0(wrap_str, penc, penclen);
  penc = ((void *)0);
  rv = X509_ALGOR_set0(talg, OBJ_nid2obj(kdf_nid), 16, wrap_str);
  if (!rv)
    ASN1_STRING_free(wrap_str);
  err:
  CRYPTO_free(penc, "crypto/cms/cms_ec.c", 388);
  X509_ALGOR_free(wrap_alg);
  return rv;
}

c_fn int ossl_cms_ecdh_envelope(CMS_RecipientInfo * ri, int decrypt) {
  ((void)(0));
  if (decrypt == 1)
    return ecdh_cms_decrypt(ri);
  if (decrypt == 0)
    return ecdh_cms_encrypt(ri);
  (ERR_new(), ERR_set_debug("crypto/cms/cms_ec.c", 403, __func__), ERR_set_error)((46), (125), ((void *)0));
  return 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoCms.CmsEc
