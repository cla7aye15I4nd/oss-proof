import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.EvpLib

open C99

c_tu_begin sourceTU "crypto/evp/evp_lib.c"

c_include "stdarg.h"


c_typedef unsigned long size_t;

c_fwd struct __va_list_tag;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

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

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "void OPENSSL_die(const char *, const char *, int) __attribute__((noreturn));"
c_proto void OPENSSL_die(const char * assertion, const char * file, int line);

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

c_proto extern ASN1_TYPE * d2i_ASN1_TYPE(ASN1_TYPE * * a, const unsigned char * * in, long len);

c_proto extern int i2d_ASN1_TYPE(const ASN1_TYPE * a, unsigned char * * out);

c_proto void ASN1_TYPE_set(ASN1_TYPE * a, int type, void * value);

c_proto void ASN1_OBJECT_free(ASN1_OBJECT * a);

c_proto int ASN1_TYPE_set_octetstring(ASN1_TYPE * a, unsigned char * data, int len);

c_proto int ASN1_TYPE_get_octetstring(const ASN1_TYPE * a, unsigned char * data, int max_len);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto const OSSL_PARAM * OSSL_PARAM_locate_const(const OSSL_PARAM * p, const char * key);

c_proto OSSL_PARAM OSSL_PARAM_construct_int(const char * key, int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_uint(const char * key, unsigned int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_size_t(const char * key, size_t * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_ptr(const char * key, void * * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto int OSSL_PARAM_get_int(const OSSL_PARAM * p, int * val);

c_proto int OSSL_PARAM_modified(const OSSL_PARAM * p);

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

c_typedef_fn void * OSSL_FUNC_skeymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_keymgmt_new_fn(void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_new_ex_fn(void *, const OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_keymgmt_gen_init_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_keymgmt_gen_set_template_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_keymgmt_gen_set_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_gen_settable_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_keymgmt_gen_get_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_gen_gettable_params_fn(void *, void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_gen_fn(void *, OSSL_CALLBACK *, void *);

c_typedef_fn void OSSL_FUNC_keymgmt_gen_cleanup_fn(void *);

c_typedef_fn void * OSSL_FUNC_keymgmt_load_fn(const void *, size_t);

c_typedef_fn void OSSL_FUNC_keymgmt_free_fn(void *);

c_typedef_fn int OSSL_FUNC_keymgmt_get_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_gettable_params_fn(void *);

c_typedef_fn int OSSL_FUNC_keymgmt_set_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_settable_params_fn(void *);

c_typedef_fn const char * OSSL_FUNC_keymgmt_query_operation_name_fn(int);

c_typedef_fn int OSSL_FUNC_keymgmt_has_fn(const void *, int);

c_typedef_fn int OSSL_FUNC_keymgmt_validate_fn(const void *, int, int);

c_typedef_fn int OSSL_FUNC_keymgmt_match_fn(const void *, const void *, int);

c_typedef_fn int OSSL_FUNC_keymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_import_types_fn(int);

c_typedef_fn int OSSL_FUNC_keymgmt_export_fn(void *, int, OSSL_CALLBACK *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_export_types_fn(int);

c_typedef_fn void * OSSL_FUNC_keymgmt_dup_fn(const void *, int);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_import_types_ex_fn(void *, int);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_export_types_ex_fn(void *, int);

c_typedef_fn void * OSSL_FUNC_keyexch_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_keyexch_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_keyexch_derive_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_keyexch_set_peer_fn(void *, void *);

c_typedef_fn void OSSL_FUNC_keyexch_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_keyexch_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_keyexch_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keyexch_settable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_keyexch_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keyexch_gettable_ctx_params_fn(void *, void *);

c_typedef_fn void * OSSL_FUNC_keyexch_derive_skey_fn(void *, const char *, void *, OSSL_FUNC_skeymgmt_import_fn *, size_t, const OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_signature_newctx_fn(void *, const char *);

c_typedef_fn int OSSL_FUNC_signature_sign_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_signature_sign_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_sign_message_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_signature_sign_message_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_sign_message_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_signature_verify_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_signature_verify_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_verify_message_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_signature_verify_message_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_verify_message_final_fn(void *);

c_typedef_fn int OSSL_FUNC_signature_verify_recover_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_signature_verify_recover_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_digest_sign_init_fn(void *, const char *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_signature_digest_sign_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_digest_sign_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_signature_digest_sign_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_digest_verify_init_fn(void *, const char *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_signature_digest_verify_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_digest_verify_final_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_digest_verify_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t);

c_typedef_fn void OSSL_FUNC_signature_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_signature_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_signature_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_signature_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_signature_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_signature_settable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_signature_get_ctx_md_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_signature_gettable_ctx_md_params_fn(void *);

c_typedef_fn int OSSL_FUNC_signature_set_ctx_md_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_signature_settable_ctx_md_params_fn(void *);

c_typedef_fn const char * * OSSL_FUNC_signature_query_key_types_fn(void);

c_typedef_fn void * OSSL_FUNC_asym_cipher_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_asym_cipher_encrypt_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_asym_cipher_encrypt_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_asym_cipher_decrypt_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_asym_cipher_decrypt_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn void OSSL_FUNC_asym_cipher_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_asym_cipher_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_asym_cipher_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_asym_cipher_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_asym_cipher_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_asym_cipher_settable_ctx_params_fn(void *, void *);

c_typedef_fn void * OSSL_FUNC_kem_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_kem_encapsulate_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kem_auth_encapsulate_init_fn(void *, void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kem_encapsulate_fn(void *, unsigned char *, size_t *, unsigned char *, size_t *);

c_typedef_fn int OSSL_FUNC_kem_decapsulate_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kem_auth_decapsulate_init_fn(void *, void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kem_decapsulate_fn(void *, unsigned char *, size_t *, const unsigned char *, size_t);

c_typedef_fn void OSSL_FUNC_kem_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_kem_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_kem_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kem_gettable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_kem_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kem_settable_ctx_params_fn(void *, void *);

c_proto ASN1_OBJECT * OBJ_nid2obj(int n);

c_proto const char * OBJ_nid2ln(int n);

c_proto const char * OBJ_nid2sn(int n);

c_proto const unsigned char * OBJ_get0_data(const ASN1_OBJECT * obj);

c_proto int EVP_MD_get_type(const EVP_MD * md);

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto unsigned long EVP_MD_get_flags(const EVP_MD * md);

c_proto const EVP_MD * EVP_MD_CTX_get0_md(const EVP_MD_CTX * ctx);

c_proto int EVP_CIPHER_get_nid(const EVP_CIPHER * cipher);

c_proto const char * EVP_CIPHER_get0_name(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_is_a(const EVP_CIPHER * cipher, const char * name);

c_proto int EVP_CIPHER_get_block_size(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_get_iv_length(const EVP_CIPHER * cipher);

c_proto unsigned long EVP_CIPHER_get_flags(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_get_mode(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_up_ref(EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_CTX_get_block_size(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_get_iv_length(const EVP_CIPHER_CTX * ctx);

c_proto extern const unsigned char * EVP_CIPHER_CTX_original_iv(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_MD_CTX_get_params(EVP_MD_CTX * ctx, OSSL_PARAM * params);

c_proto const OSSL_PARAM * EVP_MD_CTX_gettable_params(EVP_MD_CTX * ctx);

c_proto void EVP_MD_CTX_set_flags(EVP_MD_CTX * ctx, int flags);

c_proto void EVP_MD_CTX_clear_flags(EVP_MD_CTX * ctx, int flags);

c_proto int EVP_MD_CTX_test_flags(const EVP_MD_CTX * ctx, int flags);

c_proto int EVP_MD_up_ref(EVP_MD * md);

c_proto int EVP_CipherInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv, int enc);

c_proto int EVP_CIPHER_CTX_ctrl(EVP_CIPHER_CTX * ctx, int type, int arg, void * ptr);

c_proto int EVP_CIPHER_CTX_set_params(EVP_CIPHER_CTX * ctx, const OSSL_PARAM * params);

c_proto int EVP_CIPHER_CTX_get_params(EVP_CIPHER_CTX * ctx, OSSL_PARAM * params);

c_proto const OSSL_PARAM * EVP_CIPHER_gettable_ctx_params(const EVP_CIPHER * cipher);

c_proto int EVP_CIPHER_CTX_set_algor_params(EVP_CIPHER_CTX * ctx, const X509_ALGOR * alg);

c_proto int EVP_CIPHER_CTX_get_algor_params(EVP_CIPHER_CTX * ctx, X509_ALGOR * alg);

c_proto int EVP_CIPHER_set_asn1_iv(EVP_CIPHER_CTX * c, ASN1_TYPE * type);

c_proto int EVP_CIPHER_get_asn1_iv(EVP_CIPHER_CTX * c, ASN1_TYPE * type);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_new_from_name(OSSL_LIB_CTX * libctx, const char * name, const char * propquery);

c_proto void EVP_PKEY_CTX_free(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_CTX_get_params(EVP_PKEY_CTX * ctx, OSSL_PARAM * params);

c_proto int EVP_PKEY_CTX_set_params(EVP_PKEY_CTX * ctx, const OSSL_PARAM * params);

c_typedef_fn int EVP_PKEY_gen_cb(EVP_PKEY_CTX *);

c_proto int EVP_PKEY_keygen_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_generate(EVP_PKEY_CTX * ctx, EVP_PKEY * * ppkey);

c_struct X509_algor_st {
  ASN1_OBJECT * algorithm;
  ASN1_TYPE * parameter;
};

c_fwd struct stack_st_X509_ATTRIBUTE;

c_proto extern X509_ALGOR * d2i_X509_ALGOR(X509_ALGOR * * a, const unsigned char * * in, long len);

c_global extern const char *const OSSL_CIPHER_PARAM_aead;

c_global extern const char *const OSSL_CIPHER_PARAM_aead_taglen;

c_global extern const char *const OSSL_CIPHER_PARAM_algorithm_id_params;

c_global extern const char *const OSSL_CIPHER_PARAM_algorithm_id_params_old;

c_global extern const char *const OSSL_CIPHER_PARAM_block_size;

c_global extern const char *const OSSL_CIPHER_PARAM_cts;

c_global extern const char *const OSSL_CIPHER_PARAM_custom_iv;

c_global extern const char *const OSSL_CIPHER_PARAM_encrypt_then_mac;

c_global extern const char *const OSSL_CIPHER_PARAM_has_rand_key;

c_global extern const char *const OSSL_CIPHER_PARAM_iv;

c_global extern const char *const OSSL_CIPHER_PARAM_ivlen;

c_global extern const char *const OSSL_CIPHER_PARAM_keylen;

c_global extern const char *const OSSL_CIPHER_PARAM_mode;

c_global extern const char *const OSSL_CIPHER_PARAM_num;

c_global extern const char *const OSSL_CIPHER_PARAM_tls1_multiblock;

c_global extern const char *const OSSL_CIPHER_PARAM_updated_iv;

c_global extern const char *const OSSL_CIPHER_PARAM_use_bits;

c_global extern const char *const OSSL_DIGEST_PARAM_size;

c_global extern const char *const OSSL_PKEY_PARAM_algorithm_id_params;

c_global extern const char *const OSSL_PKEY_PARAM_group_name;

c_global extern const char *const OSSL_PKEY_PARAM_rsa_bits;

c_global extern const char *const OSSL_SIGNATURE_PARAM_algorithm_id;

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

c_typedef struct {
  unsigned char iv[16];
  unsigned int iv_len;
  unsigned int tag_len;
} evp_cipher_aead_asn1_params;

c_proto int evp_cipher_param_to_asn1_ex(EVP_CIPHER_CTX * c, ASN1_TYPE * type, evp_cipher_aead_asn1_params * params);

c_proto int evp_cipher_asn1_to_param_ex(EVP_CIPHER_CTX * c, ASN1_TYPE * type, evp_cipher_aead_asn1_params * params);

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

c_struct evp_md_ctx_st {
  const EVP_MD * reqdigest;
  const EVP_MD * digest;
  unsigned long flags;
  EVP_PKEY_CTX * pctx;
  void * algctx;
  EVP_MD * fetched_digest;
};

c_struct evp_cipher_ctx_st {
  const EVP_CIPHER * cipher;
  int encrypt;
  int buf_len;
  unsigned char oiv[16];
  unsigned char iv[16];
  unsigned char buf[32];
  int num;
  void * app_data;
  int key_len;
  int iv_len;
  unsigned long flags;
  void * cipher_data;
  int final_used;
  int block_mask;
  unsigned char final[32];
  size_t numpipes;
  void * algctx;
  EVP_CIPHER * fetched_cipher;
};

c_struct evp_keymgmt_st {
  int id;
  int name_id;
  int no_store;
  int legacy_alg;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_keymgmt_new_fn * new;
  OSSL_FUNC_keymgmt_new_ex_fn * new_ex;
  OSSL_FUNC_keymgmt_free_fn * free;
  OSSL_FUNC_keymgmt_get_params_fn * get_params;
  OSSL_FUNC_keymgmt_gettable_params_fn * gettable_params;
  OSSL_FUNC_keymgmt_set_params_fn * set_params;
  OSSL_FUNC_keymgmt_settable_params_fn * settable_params;
  OSSL_FUNC_keymgmt_gen_init_fn * gen_init;
  OSSL_FUNC_keymgmt_gen_set_template_fn * gen_set_template;
  OSSL_FUNC_keymgmt_gen_get_params_fn * gen_get_params;
  OSSL_FUNC_keymgmt_gen_gettable_params_fn * gen_gettable_params;
  OSSL_FUNC_keymgmt_gen_set_params_fn * gen_set_params;
  OSSL_FUNC_keymgmt_gen_settable_params_fn * gen_settable_params;
  OSSL_FUNC_keymgmt_gen_fn * gen;
  OSSL_FUNC_keymgmt_gen_cleanup_fn * gen_cleanup;
  OSSL_FUNC_keymgmt_load_fn * load;
  OSSL_FUNC_keymgmt_query_operation_name_fn * query_operation_name;
  OSSL_FUNC_keymgmt_has_fn * has;
  OSSL_FUNC_keymgmt_validate_fn * validate;
  OSSL_FUNC_keymgmt_match_fn * match;
  OSSL_FUNC_keymgmt_import_fn * import;
  OSSL_FUNC_keymgmt_import_types_fn * import_types;
  OSSL_FUNC_keymgmt_import_types_ex_fn * import_types_ex;
  OSSL_FUNC_keymgmt_export_fn * export;
  OSSL_FUNC_keymgmt_export_types_fn * export_types;
  OSSL_FUNC_keymgmt_export_types_ex_fn * export_types_ex;
  OSSL_FUNC_keymgmt_dup_fn * dup;
};

c_struct evp_keyexch_st {
  int name_id;
  int no_store;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_keyexch_newctx_fn * newctx;
  OSSL_FUNC_keyexch_init_fn * init;
  OSSL_FUNC_keyexch_set_peer_fn * set_peer;
  OSSL_FUNC_keyexch_derive_fn * derive;
  OSSL_FUNC_keyexch_freectx_fn * freectx;
  OSSL_FUNC_keyexch_dupctx_fn * dupctx;
  OSSL_FUNC_keyexch_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_keyexch_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_keyexch_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_keyexch_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_keyexch_derive_skey_fn * derive_skey;
};

c_struct evp_signature_st {
  int name_id;
  int no_store;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_signature_newctx_fn * newctx;
  OSSL_FUNC_signature_sign_init_fn * sign_init;
  OSSL_FUNC_signature_sign_fn * sign;
  OSSL_FUNC_signature_sign_message_init_fn * sign_message_init;
  OSSL_FUNC_signature_sign_message_update_fn * sign_message_update;
  OSSL_FUNC_signature_sign_message_final_fn * sign_message_final;
  OSSL_FUNC_signature_verify_init_fn * verify_init;
  OSSL_FUNC_signature_verify_fn * verify;
  OSSL_FUNC_signature_verify_message_init_fn * verify_message_init;
  OSSL_FUNC_signature_verify_message_update_fn * verify_message_update;
  OSSL_FUNC_signature_verify_message_final_fn * verify_message_final;
  OSSL_FUNC_signature_verify_recover_init_fn * verify_recover_init;
  OSSL_FUNC_signature_verify_recover_fn * verify_recover;
  OSSL_FUNC_signature_digest_sign_init_fn * digest_sign_init;
  OSSL_FUNC_signature_digest_sign_update_fn * digest_sign_update;
  OSSL_FUNC_signature_digest_sign_final_fn * digest_sign_final;
  OSSL_FUNC_signature_digest_sign_fn * digest_sign;
  OSSL_FUNC_signature_digest_verify_init_fn * digest_verify_init;
  OSSL_FUNC_signature_digest_verify_update_fn * digest_verify_update;
  OSSL_FUNC_signature_digest_verify_final_fn * digest_verify_final;
  OSSL_FUNC_signature_digest_verify_fn * digest_verify;
  OSSL_FUNC_signature_freectx_fn * freectx;
  OSSL_FUNC_signature_dupctx_fn * dupctx;
  OSSL_FUNC_signature_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_signature_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_signature_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_signature_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_signature_get_ctx_md_params_fn * get_ctx_md_params;
  OSSL_FUNC_signature_gettable_ctx_md_params_fn * gettable_ctx_md_params;
  OSSL_FUNC_signature_set_ctx_md_params_fn * set_ctx_md_params;
  OSSL_FUNC_signature_settable_ctx_md_params_fn * settable_ctx_md_params;
  OSSL_FUNC_signature_query_key_types_fn * query_key_types;
};

c_struct evp_asym_cipher_st {
  int name_id;
  int no_store;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_asym_cipher_newctx_fn * newctx;
  OSSL_FUNC_asym_cipher_encrypt_init_fn * encrypt_init;
  OSSL_FUNC_asym_cipher_encrypt_fn * encrypt;
  OSSL_FUNC_asym_cipher_decrypt_init_fn * decrypt_init;
  OSSL_FUNC_asym_cipher_decrypt_fn * decrypt;
  OSSL_FUNC_asym_cipher_freectx_fn * freectx;
  OSSL_FUNC_asym_cipher_dupctx_fn * dupctx;
  OSSL_FUNC_asym_cipher_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_asym_cipher_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_asym_cipher_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_asym_cipher_settable_ctx_params_fn * settable_ctx_params;
};

c_struct evp_kem_st {
  int name_id;
  int no_store;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_kem_newctx_fn * newctx;
  OSSL_FUNC_kem_encapsulate_init_fn * encapsulate_init;
  OSSL_FUNC_kem_encapsulate_fn * encapsulate;
  OSSL_FUNC_kem_decapsulate_init_fn * decapsulate_init;
  OSSL_FUNC_kem_decapsulate_fn * decapsulate;
  OSSL_FUNC_kem_freectx_fn * freectx;
  OSSL_FUNC_kem_dupctx_fn * dupctx;
  OSSL_FUNC_kem_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_kem_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_kem_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_kem_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_kem_auth_encapsulate_init_fn * auth_encapsulate_init;
  OSSL_FUNC_kem_auth_decapsulate_init_fn * auth_decapsulate_init;
};

c_proto int evp_cipher_get_asn1_aead_params(EVP_CIPHER_CTX * c, ASN1_TYPE * type, evp_cipher_aead_asn1_params * asn1_params);

c_proto int evp_cipher_set_asn1_aead_params(EVP_CIPHER_CTX * c, ASN1_TYPE * type, evp_cipher_aead_asn1_params * asn1_params);

c_proto int evp_do_ciph_getparams(const EVP_CIPHER * ciph, OSSL_PARAM * params);

c_proto int evp_do_ciph_ctx_getparams(const EVP_CIPHER * ciph, void * provctx, OSSL_PARAM * params);

c_proto int evp_do_ciph_ctx_setparams(const EVP_CIPHER * ciph, void * provctx, OSSL_PARAM * params);

c_proto int evp_is_a(OSSL_PROVIDER * prov, int number, const char * legacy_name, const char * name);

c_proto int evp_names_do_all(OSSL_PROVIDER * prov, int number, void (*fn)(const char *, void *), void * data);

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

c_proto int ossl_asn1_type_set_octetstring_int(ASN1_TYPE * a, long num, unsigned char * data, int len);

c_proto int ossl_asn1_type_get_octetstring_int(const ASN1_TYPE * a, long * num, unsigned char * data, int max_len);

c_fn int EVP_CIPHER_param_to_asn1(EVP_CIPHER_CTX * c, ASN1_TYPE * type) {
  return evp_cipher_param_to_asn1_ex(c, type, ((void *)0));
}

c_fn int EVP_CIPHER_asn1_to_param(EVP_CIPHER_CTX * c, ASN1_TYPE * type) {
  return evp_cipher_asn1_to_param_ex(c, type, ((void *)0));
}

c_fn int EVP_CIPHER_get_asn1_iv(EVP_CIPHER_CTX * ctx, ASN1_TYPE * type) {
  int i = 0;
  unsigned int l;
  if (type != ((void *)0)) {
    unsigned char iv[16];
    l = EVP_CIPHER_CTX_get_iv_length(ctx);
    if (!__builtin_expect(!!((l <= (sizeof((iv)))) != 0), 1))
      return -1;
    i = ASN1_TYPE_get_octetstring(type, iv, l);
    if (i != (int)l)
      return -1;
    if (!EVP_CipherInit_ex(ctx, ((void *)0), ((void *)0), ((void *)0), iv, -1))
      return -1;
  }
  return i;
}

c_fn int EVP_CIPHER_set_asn1_iv(EVP_CIPHER_CTX * c, ASN1_TYPE * type) {
  int i = 0;
  unsigned int j;
  unsigned char * oiv = ((void *)0);
  if (type != ((void *)0)) {
    oiv = (unsigned char *)EVP_CIPHER_CTX_original_iv(c);
    j = EVP_CIPHER_CTX_get_iv_length(c);
    (void)((j <= (sizeof((c->iv)))) ? 0 : (OPENSSL_die("assertion failed: j <= sizeof(c->iv)", "crypto/evp/evp_lib.c", 75), 1));
    i = ASN1_TYPE_set_octetstring(type, oiv, j);
  }
  return i;
}

c_fn int evp_cipher_param_to_asn1_ex(EVP_CIPHER_CTX * c, ASN1_TYPE * type, evp_cipher_aead_asn1_params * asn1_params) {
  int ret = -1;
  const EVP_CIPHER * cipher;
  if (c == ((void *)0) || c->cipher == ((void *)0))
    goto err;
  cipher = c->cipher;
  if ((EVP_CIPHER_get_flags(cipher) & 16777216) == 0) {
    switch (EVP_CIPHER_get_mode(cipher)) {
    case 65538:
      if (EVP_CIPHER_is_a(cipher, "id-smime-alg-CMS3DESwrap"))
        ASN1_TYPE_set(type, 5, ((void *)0));
    ret = 1;
    break;
    case 6:
      ret = evp_cipher_set_asn1_aead_params(c, type, asn1_params);
    break;
    case 7:
    case 65537:
    case 65539:
      ret = -2;
    break;
    default:
      ret = EVP_CIPHER_set_asn1_iv(c, type);
    }
  } else
    if (cipher->prov != ((void *)0)) {
      X509_ALGOR alg;
      alg.algorithm = ((void *)0);
      alg.parameter = type;
      ret = EVP_CIPHER_CTX_get_algor_params(c, &alg);
    } else {
      ret = -2;
    }
  err:
  if (ret == -2)
    (ERR_new(), ERR_set_debug("crypto/evp/evp_lib.c", 137, __func__), ERR_set_error)((6), (107), ((void *)0));
  else
    if (ret <= 0)
      (ERR_new(), ERR_set_debug("crypto/evp/evp_lib.c", 139, __func__), ERR_set_error)((6), (122), ((void *)0));
  if (ret < -1)
    ret = -1;
  return ret;
}

c_fn int evp_cipher_asn1_to_param_ex(EVP_CIPHER_CTX * c, ASN1_TYPE * type, evp_cipher_aead_asn1_params * asn1_params) {
  int ret = -1;
  const EVP_CIPHER * cipher;
  if (c == ((void *)0) || c->cipher == ((void *)0))
    goto err;
  cipher = c->cipher;
  if ((EVP_CIPHER_get_flags(cipher) & 16777216) == 0) {
    switch (EVP_CIPHER_get_mode(cipher)) {
    case 65538:
      ret = 1;
    break;
    case 6:
      ret = evp_cipher_get_asn1_aead_params(c, type, asn1_params);
    break;
    case 7:
    case 65537:
    case 65539:
      ret = -2;
    break;
    default:
      ret = EVP_CIPHER_get_asn1_iv(c, type);
    if (ret == 0 && EVP_CIPHER_CTX_get_iv_length(c) == 0)
      ret = 1;
    }
  } else
    if (cipher->prov != ((void *)0)) {
      X509_ALGOR alg;
      alg.algorithm = ((void *)0);
      alg.parameter = type;
      ret = EVP_CIPHER_CTX_set_algor_params(c, &alg);
    } else {
      ret = -2;
    }
  err:
  if (ret == -2)
    (ERR_new(), ERR_set_debug("crypto/evp/evp_lib.c", 201, __func__), ERR_set_error)((6), (107), ((void *)0));
  else
    if (ret <= 0)
      (ERR_new(), ERR_set_debug("crypto/evp/evp_lib.c", 203, __func__), ERR_set_error)((6), (122), ((void *)0));
  if (ret < -1)
    ret = -1;
  return ret;
}

c_fn int evp_cipher_get_asn1_aead_params(EVP_CIPHER_CTX * c, ASN1_TYPE * type, evp_cipher_aead_asn1_params * asn1_params) {
  int i = 0;
  long tl;
  unsigned char iv[16];
  if (type == ((void *)0) || asn1_params == ((void *)0))
    return 0;
  i = ossl_asn1_type_get_octetstring_int(type, &tl, iv, 16);
  if (i <= 0 || i > 16)
    return -1;
  memcpy(asn1_params->iv, iv, i);
  asn1_params->iv_len = i;
  return i;
}

c_fn int evp_cipher_set_asn1_aead_params(EVP_CIPHER_CTX * c, ASN1_TYPE * type, evp_cipher_aead_asn1_params * asn1_params) {
  if (type == ((void *)0) || asn1_params == ((void *)0))
    return 0;
  return ossl_asn1_type_set_octetstring_int(type, asn1_params->tag_len, asn1_params->iv, asn1_params->iv_len);
}

c_fn int EVP_CIPHER_get_type(const EVP_CIPHER * cipher) {
  int nid;
  nid = EVP_CIPHER_get_nid(cipher);
  switch (nid) {
  case 37:
  case 166:
  case 98:
    return 37;
  case 5:
  case 97:
    return 5;
  case 421:
  case 653:
  case 650:
    return 421;
  case 425:
  case 654:
  case 651:
    return 425;
  case 429:
  case 655:
  case 652:
    return 429;
  case 30:
  case 657:
  case 656:
    return 30;
  case 61:
  case 659:
  case 658:
    return 61;
  default:
    {
      ASN1_OBJECT * otmp = OBJ_nid2obj(nid);
      if (OBJ_get0_data(otmp) == ((void *)0))
        nid = 0;
      ASN1_OBJECT_free(otmp);
      return nid;
    }
  }
}

c_fn int evp_cipher_cache_constants(EVP_CIPHER * cipher) {
  int ok;
  int aead = 0;
  int custom_iv = 0;
  int cts = 0;
  int multiblock = 0;
  int randkey = 0;
  int encrypt_then_mac = 0;
  size_t ivlen = 0;
  size_t blksz = 0;
  size_t keylen = 0;
  unsigned int mode = 0;
  int no_store = cipher->flags & 536870912;
  OSSL_PARAM params[11];
  params[0] = OSSL_PARAM_construct_size_t(OSSL_CIPHER_PARAM_block_size, &blksz);
  params[1] = OSSL_PARAM_construct_size_t(OSSL_CIPHER_PARAM_ivlen, &ivlen);
  params[2] = OSSL_PARAM_construct_size_t(OSSL_CIPHER_PARAM_keylen, &keylen);
  params[3] = OSSL_PARAM_construct_uint(OSSL_CIPHER_PARAM_mode, &mode);
  params[4] = OSSL_PARAM_construct_int(OSSL_CIPHER_PARAM_aead, &aead);
  params[5] = OSSL_PARAM_construct_int(OSSL_CIPHER_PARAM_custom_iv, &custom_iv);
  params[6] = OSSL_PARAM_construct_int(OSSL_CIPHER_PARAM_cts, &cts);
  params[7] = OSSL_PARAM_construct_int(OSSL_CIPHER_PARAM_tls1_multiblock, &multiblock);
  params[8] = OSSL_PARAM_construct_int(OSSL_CIPHER_PARAM_has_rand_key, &randkey);
  params[9] = OSSL_PARAM_construct_int(OSSL_CIPHER_PARAM_encrypt_then_mac, &encrypt_then_mac);
  params[10] = OSSL_PARAM_construct_end();
  ok = evp_do_ciph_getparams(cipher, params) > 0;
  if (ok) {
    cipher->block_size = (int)blksz;
    cipher->iv_len = (int)ivlen;
    cipher->key_len = (int)keylen;
    cipher->flags = mode | no_store;
    if (aead)
      cipher->flags |= 2097152;
    if (custom_iv)
      cipher->flags |= 16;
    if (cts)
      cipher->flags |= 16384;
    if (multiblock)
      cipher->flags |= 4194304;
    if (cipher->ccipher != ((void *)0))
      cipher->flags |= 1048576;
    if (randkey)
      cipher->flags |= 512;
    if (encrypt_then_mac)
      cipher->flags |= 268435456;
    if (OSSL_PARAM_locate_const(EVP_CIPHER_gettable_ctx_params(cipher), "algorithm-id-params"))
      cipher->flags |= 16777216;
  }
  return ok;
}

c_fn int EVP_CIPHER_get_block_size(const EVP_CIPHER * cipher) {
  return (cipher == ((void *)0)) ? 0 : cipher->block_size;
}

c_fn int EVP_CIPHER_CTX_get_block_size(const EVP_CIPHER_CTX * ctx) {
  return (ctx == ((void *)0)) ? 0 : EVP_CIPHER_get_block_size(ctx->cipher);
}

c_fn int EVP_CIPHER_impl_ctx_size(const EVP_CIPHER * e) {
  return 0;
}

c_fn int EVP_Cipher(EVP_CIPHER_CTX * ctx, unsigned char * out, const unsigned char * in, unsigned int inl) {
  if (ctx == ((void *)0) || ctx->cipher == ((void *)0) || ctx->cipher->prov == ((void *)0))
    return 0;
  int ret = -1;
  size_t outl = 0;
  size_t blocksize = EVP_CIPHER_CTX_get_block_size(ctx);
  if (blocksize == 0)
    return 0;
  if (ctx->cipher->ccipher != ((void *)0))
    ret = ctx->cipher->ccipher(ctx->algctx, out, &outl, inl + (blocksize == 1 ? 0 : blocksize), in, (size_t)inl) ? (int)outl : -1;
  else
    if (in != ((void *)0))
      ret = ctx->cipher->cupdate(ctx->algctx, out, &outl, inl + (blocksize == 1 ? 0 : blocksize), in, (size_t)inl);
    else
      ret = ctx->cipher->cfinal(ctx->algctx, out, &outl, blocksize == 1 ? 0 : blocksize);
  return ret;
}

c_fn const EVP_CIPHER * EVP_CIPHER_CTX_cipher(const EVP_CIPHER_CTX * ctx) {
  if (ctx == ((void *)0))
    return ((void *)0);
  return ctx->cipher;
}

c_fn const EVP_CIPHER * EVP_CIPHER_CTX_get0_cipher(const EVP_CIPHER_CTX * ctx) {
  if (ctx == ((void *)0))
    return ((void *)0);
  return ctx->cipher;
}

c_fn EVP_CIPHER * EVP_CIPHER_CTX_get1_cipher(EVP_CIPHER_CTX * ctx) {
  EVP_CIPHER * cipher;
  if (ctx == ((void *)0) || ctx->cipher == ((void *)0))
    return ((void *)0);
  cipher = (EVP_CIPHER *)ctx->cipher;
  if (!EVP_CIPHER_up_ref(cipher))
    return ((void *)0);
  return cipher;
}

c_fn int EVP_CIPHER_CTX_is_encrypting(const EVP_CIPHER_CTX * ctx) {
  return ctx->encrypt;
}

c_fn unsigned long EVP_CIPHER_get_flags(const EVP_CIPHER * cipher) {
  return cipher == ((void *)0) ? 0 : cipher->flags;
}

c_fn void * EVP_CIPHER_CTX_get_app_data(const EVP_CIPHER_CTX * ctx) {
  return ctx->app_data;
}

c_fn void EVP_CIPHER_CTX_set_app_data(EVP_CIPHER_CTX * ctx, void * data) {
  ctx->app_data = data;
}

c_fn void * EVP_CIPHER_CTX_get_cipher_data(const EVP_CIPHER_CTX * ctx) {
  return ctx->cipher_data;
}

c_fn void * EVP_CIPHER_CTX_set_cipher_data(EVP_CIPHER_CTX * ctx, void * cipher_data) {
  void * old_cipher_data;
  old_cipher_data = ctx->cipher_data;
  ctx->cipher_data = cipher_data;
  return old_cipher_data;
}

c_fn int EVP_CIPHER_get_iv_length(const EVP_CIPHER * cipher) {
  return (cipher == ((void *)0)) ? 0 : cipher->iv_len;
}

c_fn int EVP_CIPHER_CTX_get_iv_length(const EVP_CIPHER_CTX * ctx) {
  if (ctx->cipher == ((void *)0))
    return 0;
  if (ctx->iv_len < 0) {
    int rv;
    int len = EVP_CIPHER_get_iv_length(ctx->cipher);
    size_t v = len;
    OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
    if (ctx->cipher->get_ctx_params != ((void *)0)) {
      params[0] = OSSL_PARAM_construct_size_t(OSSL_CIPHER_PARAM_ivlen, &v);
      rv = evp_do_ciph_ctx_getparams(ctx->cipher, ctx->algctx, params);
      if (rv > 0) {
        if (OSSL_PARAM_modified(params) && !OSSL_PARAM_get_int(params, &len))
          return -1;
      } else
        if (rv != -1) {
          return -1;
        }
    } else
      if ((EVP_CIPHER_get_flags(ctx->cipher) & 2048) != 0) {
        rv = EVP_CIPHER_CTX_ctrl((EVP_CIPHER_CTX *)ctx, 37, 0, &len);
        if (rv <= 0)
          return -1;
      }
    ((EVP_CIPHER_CTX *)ctx)->iv_len = len;
  }
  return ctx->iv_len;
}

c_fn int EVP_CIPHER_CTX_get_tag_length(const EVP_CIPHER_CTX * ctx) {
  int ret;
  size_t v = 0;
  OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  params[0] = OSSL_PARAM_construct_size_t(OSSL_CIPHER_PARAM_aead_taglen, &v);
  ret = evp_do_ciph_ctx_getparams(ctx->cipher, ctx->algctx, params);
  return ret == 1 ? (int)v : 0;
}

c_fn const unsigned char * EVP_CIPHER_CTX_original_iv(const EVP_CIPHER_CTX * ctx) {
  int ok;
  const unsigned char * v = ctx->oiv;
  OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  params[0] = OSSL_PARAM_construct_octet_ptr(OSSL_CIPHER_PARAM_iv, (void * *)&v, (sizeof((ctx->oiv))));
  ok = evp_do_ciph_ctx_getparams(ctx->cipher, ctx->algctx, params);
  return ok != 0 ? v : ((void *)0);
}

c_fn const unsigned char * EVP_CIPHER_CTX_iv(const EVP_CIPHER_CTX * ctx) {
  int ok;
  const unsigned char * v = ctx->iv;
  OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  params[0] = OSSL_PARAM_construct_octet_ptr(OSSL_CIPHER_PARAM_updated_iv, (void * *)&v, (sizeof((ctx->iv))));
  ok = evp_do_ciph_ctx_getparams(ctx->cipher, ctx->algctx, params);
  return ok != 0 ? v : ((void *)0);
}

c_fn unsigned char * EVP_CIPHER_CTX_iv_noconst(EVP_CIPHER_CTX * ctx) {
  int ok;
  unsigned char * v = ctx->iv;
  OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  params[0] = OSSL_PARAM_construct_octet_ptr(OSSL_CIPHER_PARAM_updated_iv, (void * *)&v, (sizeof((ctx->iv))));
  ok = evp_do_ciph_ctx_getparams(ctx->cipher, ctx->algctx, params);
  return ok != 0 ? v : ((void *)0);
}

c_fn int EVP_CIPHER_CTX_get_updated_iv(EVP_CIPHER_CTX * ctx, void * buf, size_t len) {
  OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  params[0] = OSSL_PARAM_construct_octet_string(OSSL_CIPHER_PARAM_updated_iv, buf, len);
  return evp_do_ciph_ctx_getparams(ctx->cipher, ctx->algctx, params) > 0;
}

c_fn int EVP_CIPHER_CTX_get_original_iv(EVP_CIPHER_CTX * ctx, void * buf, size_t len) {
  OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  params[0] = OSSL_PARAM_construct_octet_string(OSSL_CIPHER_PARAM_iv, buf, len);
  return evp_do_ciph_ctx_getparams(ctx->cipher, ctx->algctx, params) > 0;
}

c_fn unsigned char * EVP_CIPHER_CTX_buf_noconst(EVP_CIPHER_CTX * ctx) {
  return ctx->buf;
}

c_fn int EVP_CIPHER_CTX_get_num(const EVP_CIPHER_CTX * ctx) {
  int ok;
  unsigned int v = (unsigned int)ctx->num;
  OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  params[0] = OSSL_PARAM_construct_uint(OSSL_CIPHER_PARAM_num, &v);
  ok = evp_do_ciph_ctx_getparams(ctx->cipher, ctx->algctx, params);
  return ok != 0 ? (int)v : -1;
}

c_fn int EVP_CIPHER_CTX_set_num(EVP_CIPHER_CTX * ctx, int num) {
  int ok;
  unsigned int n = (unsigned int)num;
  OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  params[0] = OSSL_PARAM_construct_uint(OSSL_CIPHER_PARAM_num, &n);
  ok = evp_do_ciph_ctx_setparams(ctx->cipher, ctx->algctx, params);
  if (ok != 0)
    ctx->num = (int)n;
  return ok != 0;
}

c_fn int EVP_CIPHER_get_key_length(const EVP_CIPHER * cipher) {
  return cipher->key_len;
}

c_fn int EVP_CIPHER_CTX_get_key_length(const EVP_CIPHER_CTX * ctx) {
  if (ctx->cipher == ((void *)0))
    return 0;
  if (ctx->key_len <= 0 && ctx->cipher->prov != ((void *)0)) {
    int ok;
    OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
    size_t len;
    params[0] = OSSL_PARAM_construct_size_t(OSSL_CIPHER_PARAM_keylen, &len);
    ok = evp_do_ciph_ctx_getparams(ctx->cipher, ctx->algctx, params);
    if (ok <= 0)
      return -1;
    if (!OSSL_PARAM_get_int(params, &((EVP_CIPHER_CTX *)ctx)->key_len))
      return -1;
    ((EVP_CIPHER_CTX *)ctx)->key_len = (int)len;
  }
  return ctx->key_len;
}

c_fn int EVP_CIPHER_get_nid(const EVP_CIPHER * cipher) {
  return (cipher == ((void *)0)) ? 0 : cipher->nid;
}

c_fn int EVP_CIPHER_CTX_get_nid(const EVP_CIPHER_CTX * ctx) {
  return EVP_CIPHER_get_nid(ctx->cipher);
}

c_fn int EVP_CIPHER_is_a(const EVP_CIPHER * cipher, const char * name) {
  if (cipher == ((void *)0))
    return 0;
  if (cipher->prov != ((void *)0))
    return evp_is_a(cipher->prov, cipher->name_id, ((void *)0), name);
  return evp_is_a(((void *)0), 0, EVP_CIPHER_get0_name(cipher), name);
}

c_fn int evp_cipher_get_number(const EVP_CIPHER * cipher) {
  return cipher->name_id;
}

c_fn const char * EVP_CIPHER_get0_name(const EVP_CIPHER * cipher) {
  if (cipher->type_name != ((void *)0))
    return cipher->type_name;
  return OBJ_nid2sn(EVP_CIPHER_get_nid(cipher));
}

c_fn const char * EVP_CIPHER_get0_description(const EVP_CIPHER * cipher) {
  if (cipher->description != ((void *)0))
    return cipher->description;
  return OBJ_nid2ln(EVP_CIPHER_get_nid(cipher));
}

c_fn int EVP_CIPHER_names_do_all(const EVP_CIPHER * cipher, void (*fn)(const char *, void *), void * data) {
  if (cipher->prov != ((void *)0))
    return evp_names_do_all(cipher->prov, cipher->name_id, fn, data);
  return 1;
}

c_fn const OSSL_PROVIDER * EVP_CIPHER_get0_provider(const EVP_CIPHER * cipher) {
  return cipher->prov;
}

c_fn int EVP_CIPHER_get_mode(const EVP_CIPHER * cipher) {
  return EVP_CIPHER_get_flags(cipher) & 983047;
}

c_fn int EVP_MD_is_a(const EVP_MD * md, const char * name) {
  if (md == ((void *)0))
    return 0;
  if (md->prov != ((void *)0))
    return evp_is_a(md->prov, md->name_id, ((void *)0), name);
  return evp_is_a(((void *)0), 0, EVP_MD_get0_name(md), name);
}

c_fn int evp_md_get_number(const EVP_MD * md) {
  return md->name_id;
}

c_fn const char * EVP_MD_get0_description(const EVP_MD * md) {
  if (md->description != ((void *)0))
    return md->description;
  return OBJ_nid2ln(EVP_MD_get_type(md));
}

c_fn const char * EVP_MD_get0_name(const EVP_MD * md) {
  if (md == ((void *)0))
    return ((void *)0);
  if (md->type_name != ((void *)0))
    return md->type_name;
  return OBJ_nid2sn(EVP_MD_get_type(md));
}

c_fn int EVP_MD_names_do_all(const EVP_MD * md, void (*fn)(const char *, void *), void * data) {
  if (md->prov != ((void *)0))
    return evp_names_do_all(md->prov, md->name_id, fn, data);
  return 1;
}

c_fn const OSSL_PROVIDER * EVP_MD_get0_provider(const EVP_MD * md) {
  return md->prov;
}

c_fn int EVP_MD_get_type(const EVP_MD * md) {
  return md->type;
}

c_fn int EVP_MD_get_pkey_type(const EVP_MD * md) {
  return md->pkey_type;
}

c_fn int EVP_MD_get_block_size(const EVP_MD * md) {
  if (md == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_lib.c", 790, __func__), ERR_set_error)((6), (159), ((void *)0));
    return -1;
  }
  return md->block_size;
}

c_fn int EVP_MD_get_size(const EVP_MD * md) {
  if (md == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_lib.c", 799, __func__), ERR_set_error)((6), (159), ((void *)0));
    return -1;
  }
  return md->md_size;
}

c_fn int EVP_MD_xof(const EVP_MD * md) {
  return md != ((void *)0) && ((EVP_MD_get_flags(md) & 2) != 0);
}

c_fn unsigned long EVP_MD_get_flags(const EVP_MD * md) {
  return md->flags;
}

c_fn const EVP_MD * EVP_MD_CTX_md(const EVP_MD_CTX * ctx) {
  if (ctx == ((void *)0))
    return ((void *)0);
  return ctx->reqdigest;
}

c_fn const EVP_MD * EVP_MD_CTX_get0_md(const EVP_MD_CTX * ctx) {
  if (ctx == ((void *)0))
    return ((void *)0);
  return ctx->reqdigest;
}

c_fn EVP_MD * EVP_MD_CTX_get1_md(EVP_MD_CTX * ctx) {
  EVP_MD * md;
  if (ctx == ((void *)0))
    return ((void *)0);
  md = (EVP_MD *)ctx->reqdigest;
  if (md == ((void *)0) || !EVP_MD_up_ref(md))
    return ((void *)0);
  return md;
}

c_fn int EVP_MD_CTX_get_size_ex(const EVP_MD_CTX * ctx) {
  EVP_MD_CTX * c = (EVP_MD_CTX *)ctx;
  const OSSL_PARAM * gettables;
  gettables = EVP_MD_CTX_gettable_params(c);
  if (gettables != ((void *)0) && OSSL_PARAM_locate_const(gettables, "size") != ((void *)0)) {
    OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
    size_t sz = 0;
    params[0] = OSSL_PARAM_construct_size_t(OSSL_DIGEST_PARAM_size, &sz);
    if (EVP_MD_CTX_get_params(c, params) != 1 || sz > 2147483647 || sz == 0)
      return -1;
    return (int)sz;
  }
  return EVP_MD_get_size(EVP_MD_CTX_get0_md(ctx));
}

c_fn EVP_PKEY_CTX * EVP_MD_CTX_get_pkey_ctx(const EVP_MD_CTX * ctx) {
  return ctx->pctx;
}

c_fn void EVP_MD_CTX_set_pkey_ctx(EVP_MD_CTX * ctx, EVP_PKEY_CTX * pctx) {
  if (!EVP_MD_CTX_test_flags(ctx, 1024))
    EVP_PKEY_CTX_free(ctx->pctx);
  ctx->pctx = pctx;
  if (pctx != ((void *)0)) {
    EVP_MD_CTX_set_flags(ctx, 1024);
  } else {
    EVP_MD_CTX_clear_flags(ctx, 1024);
  }
}

c_fn void * EVP_MD_CTX_get0_md_data(const EVP_MD_CTX * ctx) {
  return ((void *)0);
}

c_fn void EVP_MD_CTX_set_flags(EVP_MD_CTX * ctx, int flags) {
  ctx->flags |= flags;
}

c_fn void EVP_MD_CTX_clear_flags(EVP_MD_CTX * ctx, int flags) {
  ctx->flags &= ~flags;
}

c_fn int EVP_MD_CTX_test_flags(const EVP_MD_CTX * ctx, int flags) {
  return (ctx->flags & flags);
}

c_fn static int evp_cipher_ctx_enable_use_bits(EVP_CIPHER_CTX * ctx, unsigned int enable) {
  OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  params[0] = OSSL_PARAM_construct_uint(OSSL_CIPHER_PARAM_use_bits, &enable);
  return EVP_CIPHER_CTX_set_params(ctx, params);
}

c_fn void EVP_CIPHER_CTX_set_flags(EVP_CIPHER_CTX * ctx, int flags) {
  int oldflags = ctx->flags;
  ctx->flags |= flags;
  if (((oldflags ^ ctx->flags) & 8192) != 0)
    evp_cipher_ctx_enable_use_bits(ctx, 1);
}

c_fn void EVP_CIPHER_CTX_clear_flags(EVP_CIPHER_CTX * ctx, int flags) {
  int oldflags = ctx->flags;
  ctx->flags &= ~flags;
  if (((oldflags ^ ctx->flags) & 8192) != 0)
    evp_cipher_ctx_enable_use_bits(ctx, 0);
}

c_fn int EVP_CIPHER_CTX_test_flags(const EVP_CIPHER_CTX * ctx, int flags) {
  return (ctx->flags & flags);
}

c_fn int EVP_PKEY_CTX_set_group_name(EVP_PKEY_CTX * ctx, const char * name) {
  OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  if (ctx == ((void *)0) || !(((ctx)->operation & ((1 << 1) | (1 << 2))) != 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_lib.c", 959, __func__), ERR_set_error)((6), (147), ((void *)0));
    return -2;
  }
  if (name == ((void *)0))
    return -1;
  params[0] = OSSL_PARAM_construct_utf8_string(OSSL_PKEY_PARAM_group_name, (char *)name, 0);
  return EVP_PKEY_CTX_set_params(ctx, params);
}

c_fn int EVP_PKEY_CTX_get_group_name(EVP_PKEY_CTX * ctx, char * name, size_t namelen) {
  OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  OSSL_PARAM * p = params;
  if (ctx == ((void *)0) || !(((ctx)->operation & ((1 << 1) | (1 << 2))) != 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_lib.c", 979, __func__), ERR_set_error)((6), (147), ((void *)0));
    return -2;
  }
  if (name == ((void *)0))
    return -1;
  *p++ = OSSL_PARAM_construct_utf8_string(OSSL_PKEY_PARAM_group_name, name, namelen);
  if (!EVP_PKEY_CTX_get_params(ctx, params))
    return -1;
  return 1;
}

c_fn static EVP_PKEY * evp_pkey_keygen(OSSL_LIB_CTX * libctx, const char * name, const char * propq, const OSSL_PARAM * params) {
  EVP_PKEY * pkey = ((void *)0);
  EVP_PKEY_CTX * ctx = EVP_PKEY_CTX_new_from_name(libctx, name, propq);
  if (ctx != ((void *)0) && EVP_PKEY_keygen_init(ctx) > 0 && EVP_PKEY_CTX_set_params(ctx, params))
    (void)EVP_PKEY_generate(ctx, &pkey);
  EVP_PKEY_CTX_free(ctx);
  return pkey;
}

c_fn EVP_PKEY * EVP_PKEY_Q_keygen(OSSL_LIB_CTX * libctx, const char * propq, const char * type, ...) {
  va_list args;
  size_t bits;
  char * name;
  OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  EVP_PKEY * ret = ((void *)0);
  __builtin_va_start(args, type);
  if (OPENSSL_strcasecmp(type, "RSA") == 0) {
    bits = va_arg(args, size_t);
    params[0] = OSSL_PARAM_construct_size_t(OSSL_PKEY_PARAM_rsa_bits, &bits);
  } else
    if (OPENSSL_strcasecmp(type, "EC") == 0) {
      name = va_arg(args, char *);
      if (name == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/evp/evp_lib.c", 1036, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto end;
      }
      params[0] = OSSL_PARAM_construct_utf8_string(OSSL_PKEY_PARAM_group_name, name, 0);
    }
  ret = evp_pkey_keygen(libctx, type, propq, params);
  end:
  __builtin_va_end(args);
  return ret;
}

c_fn int EVP_CIPHER_CTX_set_algor_params(EVP_CIPHER_CTX * ctx, const X509_ALGOR * alg) {
  int ret = -1;
  unsigned char * der = ((void *)0);
  int derl = -1;
  if ((derl = i2d_ASN1_TYPE(alg->parameter, &der)) >= 0) {
    const char * k_old = OSSL_CIPHER_PARAM_algorithm_id_params_old;
    const char * k_new = OSSL_CIPHER_PARAM_algorithm_id_params;
    OSSL_PARAM params[3];
    params[0] = OSSL_PARAM_construct_octet_string(k_old, der, (size_t)derl);
    params[1] = OSSL_PARAM_construct_octet_string(k_new, der, (size_t)derl);
    params[2] = OSSL_PARAM_construct_end();
    ret = EVP_CIPHER_CTX_set_params(ctx, params);
  }
  CRYPTO_free(der, "crypto/evp/evp_lib.c", 1071);
  return ret;
}

c_fn int EVP_CIPHER_CTX_get_algor_params(EVP_CIPHER_CTX * ctx, X509_ALGOR * alg) {
  int ret = -1;
  unsigned char * der = ((void *)0);
  size_t derl;
  ASN1_TYPE * type = ((void *)0);
  int i = -1;
  const char * k_old = OSSL_CIPHER_PARAM_algorithm_id_params_old;
  const char * k_new = OSSL_CIPHER_PARAM_algorithm_id_params;
  const char * derk;
  OSSL_PARAM params[3];
  params[0] = OSSL_PARAM_construct_octet_string(k_old, ((void *)0), 0);
  params[1] = OSSL_PARAM_construct_octet_string(k_new, ((void *)0), 0);
  params[2] = OSSL_PARAM_construct_end();
  if (!EVP_CIPHER_CTX_get_params(ctx, params))
    goto err;
  if (OSSL_PARAM_modified(&params[0]) && params[0].return_size != 0)
    i = 0;
  if (OSSL_PARAM_modified(&params[1]) && params[1].return_size != 0)
    i = 1;
  if (i < 0)
    goto err;
  type = alg->parameter;
  derk = params[i].key;
  derl = params[i].return_size;
  if ((der = CRYPTO_malloc(derl, "crypto/evp/evp_lib.c", 1120)) != ((void *)0)) {
    unsigned char * derp = der;
    params[i] = OSSL_PARAM_construct_octet_string(derk, der, derl);
    if (EVP_CIPHER_CTX_get_params(ctx, params) && OSSL_PARAM_modified(&params[i]) && d2i_ASN1_TYPE(&type, (const unsigned char * *)&derp, (int)derl) != ((void *)0)) {
      alg->parameter = type;
      ret = 1;
    }
  }
  err:
  CRYPTO_free(der, "crypto/evp/evp_lib.c", 1138);
  return ret;
}

c_fn int EVP_CIPHER_CTX_get_algor(EVP_CIPHER_CTX * ctx, X509_ALGOR * * alg) {
  int ret = -1;
  OSSL_PARAM params[2];
  size_t aid_len = 0;
  const char * k_aid = OSSL_SIGNATURE_PARAM_algorithm_id;
  params[0] = OSSL_PARAM_construct_octet_string(k_aid, ((void *)0), 0);
  params[1] = OSSL_PARAM_construct_end();
  if (EVP_CIPHER_CTX_get_params(ctx, params) <= 0)
    goto err;
  if (OSSL_PARAM_modified(&params[0]))
    aid_len = params[0].return_size;
  if (aid_len == 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_lib.c", 1158, __func__), ERR_set_error)((6), (229), ((void *)0));
    ret = -2;
    goto err;
  }
  if (alg != ((void *)0) && aid_len <= 9223372036854775807L) {
    unsigned char * aid = ((void *)0);
    const unsigned char * pp = ((void *)0);
    if ((aid = CRYPTO_malloc(aid_len, "crypto/evp/evp_lib.c", 1166)) != ((void *)0)) {
      params[0] = OSSL_PARAM_construct_octet_string(k_aid, aid, aid_len);
      pp = aid;
      if (EVP_CIPHER_CTX_get_params(ctx, params) && OSSL_PARAM_modified(&params[0]) && d2i_X509_ALGOR(alg, &pp, (long)aid_len) != ((void *)0))
        ret = 1;
    }
    CRYPTO_free(aid, "crypto/evp/evp_lib.c", 1174);
  }
  err:
  return ret;
}

c_fn int EVP_PKEY_CTX_set_algor_params(EVP_PKEY_CTX * ctx, const X509_ALGOR * alg) {
  int ret = -1;
  unsigned char * der = ((void *)0);
  int derl = -1;
  if ((derl = i2d_ASN1_TYPE(alg->parameter, &der)) >= 0) {
    const char * k = OSSL_PKEY_PARAM_algorithm_id_params;
    OSSL_PARAM params[2];
    params[0] = OSSL_PARAM_construct_octet_string(k, der, (size_t)derl);
    params[1] = OSSL_PARAM_construct_end();
    ret = EVP_PKEY_CTX_set_params(ctx, params);
  }
  CRYPTO_free(der, "crypto/evp/evp_lib.c", 1198);
  return ret;
}

c_fn int EVP_PKEY_CTX_get_algor_params(EVP_PKEY_CTX * ctx, X509_ALGOR * alg) {
  int ret = -1;
  OSSL_PARAM params[2];
  unsigned char * der = ((void *)0);
  size_t derl;
  ASN1_TYPE * type = ((void *)0);
  const char * k = OSSL_PKEY_PARAM_algorithm_id_params;
  params[0] = OSSL_PARAM_construct_octet_string(k, ((void *)0), 0);
  params[1] = OSSL_PARAM_construct_end();
  if (!EVP_PKEY_CTX_get_params(ctx, params))
    goto err;
  type = alg->parameter;
  derl = params[0].return_size;
  if (OSSL_PARAM_modified(&params[0]) && derl != 0 && derl <= 9223372036854775807L && (der = CRYPTO_malloc(derl, "crypto/evp/evp_lib.c", 1238)) != ((void *)0)) {
    unsigned char * derp = der;
    params[0] = OSSL_PARAM_construct_octet_string(k, der, derl);
    if (EVP_PKEY_CTX_get_params(ctx, params) && OSSL_PARAM_modified(&params[0]) && d2i_ASN1_TYPE(&type, (const unsigned char * *)&derp, (long)derl) != ((void *)0)) {
      alg->parameter = type;
      ret = 1;
    }
  }
  err:
  CRYPTO_free(der, "crypto/evp/evp_lib.c", 1256);
  return ret;
}

c_fn int EVP_PKEY_CTX_get_algor(EVP_PKEY_CTX * ctx, X509_ALGOR * * alg) {
  int ret = -1;
  OSSL_PARAM params[2];
  size_t aid_len = 0;
  const char * k_aid = OSSL_SIGNATURE_PARAM_algorithm_id;
  params[0] = OSSL_PARAM_construct_octet_string(k_aid, ((void *)0), 0);
  params[1] = OSSL_PARAM_construct_end();
  if (EVP_PKEY_CTX_get_params(ctx, params) <= 0)
    goto err;
  if (OSSL_PARAM_modified(&params[0]))
    aid_len = params[0].return_size;
  if (aid_len == 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_lib.c", 1276, __func__), ERR_set_error)((6), (229), ((void *)0));
    ret = -2;
    goto err;
  }
  if (alg != ((void *)0) && aid_len <= 9223372036854775807L) {
    unsigned char * aid = ((void *)0);
    const unsigned char * pp = ((void *)0);
    if ((aid = CRYPTO_malloc(aid_len, "crypto/evp/evp_lib.c", 1284)) != ((void *)0)) {
      params[0] = OSSL_PARAM_construct_octet_string(k_aid, aid, aid_len);
      pp = aid;
      if (EVP_PKEY_CTX_get_params(ctx, params) && OSSL_PARAM_modified(&params[0]) && d2i_X509_ALGOR(alg, &pp, (long)aid_len) != ((void *)0))
        ret = 1;
    }
    CRYPTO_free(aid, "crypto/evp/evp_lib.c", 1292);
  }
  err:
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.EvpLib
