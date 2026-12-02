import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.PmethLib

open C99

c_tu_begin sourceTU "crypto/evp/pmeth_lib.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef __uint64_t uint64_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_BIT_STRING;

c_typedef struct asn1_string_st ASN1_STRING;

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

c_proto unsigned char * OPENSSL_hexstr2buf(const char * str, long * buflen);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void BN_free(BIGNUM * a);

c_proto const OSSL_PARAM * OSSL_PARAM_locate_const(const OSSL_PARAM * p, const char * key);

c_proto OSSL_PARAM OSSL_PARAM_construct_int(const char * key, int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_uint64(const char * key, uint64_t * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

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

c_proto const char * OBJ_nid2sn(int n);

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto const EVP_MD * EVP_get_digestbyname(const char * name);

c_proto int EVP_PKEY_up_ref(EVP_PKEY * pkey);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto EVP_KEYMGMT * EVP_KEYMGMT_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto int EVP_KEYMGMT_up_ref(EVP_KEYMGMT * keymgmt);

c_proto void EVP_KEYMGMT_free(EVP_KEYMGMT * keymgmt);

c_proto const OSSL_PROVIDER * EVP_KEYMGMT_get0_provider(const EVP_KEYMGMT * keymgmt);

c_proto const char * EVP_KEYMGMT_get0_name(const EVP_KEYMGMT * keymgmt);

c_proto int EVP_KEYMGMT_is_a(const EVP_KEYMGMT * keymgmt, const char * name);

c_proto void EVP_PKEY_CTX_free(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_CTX_get_params(EVP_PKEY_CTX * ctx, OSSL_PARAM * params);

c_proto const OSSL_PARAM * EVP_PKEY_CTX_gettable_params(const EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_CTX_set_params(EVP_PKEY_CTX * ctx, const OSSL_PARAM * params);

c_proto const OSSL_PARAM * EVP_PKEY_CTX_settable_params(const EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_CTX_ctrl(EVP_PKEY_CTX * ctx, int keytype, int optype, int cmd, int p1, void * p2);

c_proto int EVP_PKEY_CTX_ctrl_uint64(EVP_PKEY_CTX * ctx, int keytype, int optype, int cmd, uint64_t value);

c_proto void EVP_SIGNATURE_free(EVP_SIGNATURE * signature);

c_proto int EVP_SIGNATURE_up_ref(EVP_SIGNATURE * signature);

c_proto OSSL_PROVIDER * EVP_SIGNATURE_get0_provider(const EVP_SIGNATURE * signature);

c_proto void EVP_ASYM_CIPHER_free(EVP_ASYM_CIPHER * cipher);

c_proto int EVP_ASYM_CIPHER_up_ref(EVP_ASYM_CIPHER * cipher);

c_proto OSSL_PROVIDER * EVP_ASYM_CIPHER_get0_provider(const EVP_ASYM_CIPHER * cipher);

c_proto void EVP_KEM_free(EVP_KEM * wrap);

c_proto int EVP_KEM_up_ref(EVP_KEM * wrap);

c_proto OSSL_PROVIDER * EVP_KEM_get0_provider(const EVP_KEM * wrap);

c_typedef_fn int EVP_PKEY_gen_cb(EVP_PKEY_CTX *);

c_proto void EVP_KEYEXCH_free(EVP_KEYEXCH * exchange);

c_proto int EVP_KEYEXCH_up_ref(EVP_KEYEXCH * exchange);

c_proto OSSL_PROVIDER * EVP_KEYEXCH_get0_provider(const EVP_KEYEXCH * exchange);

c_global extern const char *const OSSL_KDF_PARAM_digest;

c_global extern const char *const OSSL_KDF_PARAM_info;

c_global extern const char *const OSSL_KDF_PARAM_key;

c_global extern const char *const OSSL_KDF_PARAM_mode;

c_global extern const char *const OSSL_KDF_PARAM_password;

c_global extern const char *const OSSL_KDF_PARAM_salt;

c_global extern const char *const OSSL_KDF_PARAM_scrypt_maxmem;

c_global extern const char *const OSSL_KDF_PARAM_scrypt_n;

c_global extern const char *const OSSL_KDF_PARAM_scrypt_p;

c_global extern const char *const OSSL_KDF_PARAM_scrypt_r;

c_global extern const char *const OSSL_KDF_PARAM_secret;

c_global extern const char *const OSSL_KDF_PARAM_seed;

c_global extern const char *const OSSL_KEM_PARAM_operation;

c_global extern const char *const OSSL_PKEY_PARAM_priv_key;

c_global extern const char *const OSSL_SIGNATURE_PARAM_digest;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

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

c_proto void * evp_pkey_export_to_provider(EVP_PKEY * pk, OSSL_LIB_CTX * libctx, EVP_KEYMGMT * * keymgmt, const char * propquery);

c_proto int evp_keymgmt_gen_set_params(const EVP_KEYMGMT * keymgmt, void * genctx, const OSSL_PARAM * params);

c_proto int evp_keymgmt_gen_get_params(const EVP_KEYMGMT * keymgmt, void * genctx, OSSL_PARAM * params);

c_proto void evp_keymgmt_gen_cleanup(const EVP_KEYMGMT * keymgmt, void * genctx);

c_proto const EVP_MD * evp_get_digestbyname_ex(OSSL_LIB_CTX * libctx, const char * name);

c_proto int evp_pkey_name2type(const char * name);

c_proto const char * evp_pkey_type2name(int type);

c_proto int evp_pkey_ctx_state(const EVP_PKEY_CTX * ctx);

c_proto int evp_pkey_ctx_ctrl_to_param(EVP_PKEY_CTX * ctx, int keytype, int optype, int cmd, int p1, void * p2);

c_proto int evp_pkey_ctx_ctrl_str_to_param(EVP_PKEY_CTX * ctx, const char * name, const char * value);

c_proto int evp_pkey_ctx_set_params_to_ctrl(EVP_PKEY_CTX * ctx, const OSSL_PARAM * params);

c_proto int evp_pkey_ctx_get_params_to_ctrl(EVP_PKEY_CTX * ctx, OSSL_PARAM * params);

c_proto int evp_keymgmt_get_legacy_alg(const EVP_KEYMGMT * keymgmt);

c_proto void * ossl_provider_ctx(const OSSL_PROVIDER * prov);

c_struct evp_md_ctx_st {
  const EVP_MD * reqdigest;
  const EVP_MD * digest;
  unsigned long flags;
  EVP_PKEY_CTX * pctx;
  void * algctx;
  EVP_MD * fetched_digest;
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

c_proto void evp_pkey_ctx_free_old_ops(EVP_PKEY_CTX * ctx);

c_proto static int evp_pkey_ctx_store_cached_data(EVP_PKEY_CTX * ctx, int keytype, int optype, int cmd, const char * name, const void * data, size_t data_len);

c_proto static void evp_pkey_ctx_free_cached_data(EVP_PKEY_CTX * ctx, int cmd, const char * name);

c_proto static void evp_pkey_ctx_free_all_cached_data(EVP_PKEY_CTX * ctx);

c_fn int evp_pkey_ctx_state(const EVP_PKEY_CTX * ctx) {
  if (ctx->operation == 0)
    return 0;
  if (((((ctx)->operation & ((1 << 11))) != 0) && ctx->op.kex.algctx != ((void *)0)) || ((((ctx)->operation & ((1 << 4) | (1 << 14) | (1 << 5) | (1 << 15) | (1 << 6) | (1 << 7) | (1 << 8))) != 0) && ctx->op.sig.algctx != ((void *)0)) || ((((ctx)->operation & ((1 << 9) | (1 << 10))) != 0) && ctx->op.ciph.algctx != ((void *)0)) || ((((ctx)->operation & ((1 << 1) | (1 << 2))) != 0) && ctx->op.keymgmt.genctx != ((void *)0)) || ((((ctx)->operation & ((1 << 12) | (1 << 13))) != 0) && ctx->op.encap.algctx != ((void *)0)))
    return 2;
  return 1;
}

c_fn static EVP_PKEY_CTX * int_ctx_new(OSSL_LIB_CTX * libctx, EVP_PKEY * pkey, const char * keytype, const char * propquery, int id) {
  EVP_PKEY_CTX * ret = ((void *)0);
  EVP_KEYMGMT * keymgmt = ((void *)0);
  if (id == -1) {
    if (pkey != ((void *)0) && !((pkey)->keymgmt != ((void *)0))) {
      id = pkey->type;
    } else {
      if (pkey != ((void *)0)) {
        keytype = EVP_KEYMGMT_get0_name(pkey->keymgmt);
      }
      if (keytype != ((void *)0)) {
        id = evp_pkey_name2type(keytype);
        if (id == 0)
          id = -1;
      }
    }
  }
  if (id != -1)
    keytype = OBJ_nid2sn(id);
  if (keytype != ((void *)0)) {
    if (pkey != ((void *)0) && pkey->keymgmt != ((void *)0)) {
      if (!EVP_KEYMGMT_up_ref(pkey->keymgmt))
        (ERR_new(), ERR_set_debug("crypto/evp/pmeth_lib.c", 117, __func__), ERR_set_error)((6), (134), ((void *)0));
      else
        keymgmt = pkey->keymgmt;
    } else {
      keymgmt = EVP_KEYMGMT_fetch(libctx, keytype, propquery);
    }
    if (keymgmt == ((void *)0))
      return ((void *)0);
    if (keymgmt != ((void *)0)) {
      int tmp_id = evp_keymgmt_get_legacy_alg(keymgmt);
      if (tmp_id != 0) {
        if (id == -1) {
          id = tmp_id;
        } else {
          if (!__builtin_expect(!!((id == tmp_id) != 0), 1)) {
            (ERR_new(), ERR_set_debug("crypto/evp/pmeth_lib.c", 146, __func__), ERR_set_error)((6), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
            EVP_KEYMGMT_free(keymgmt);
            return ((void *)0);
          }
        }
      }
    }
  }
  if (keymgmt == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/pmeth_lib.c", 157, __func__), ERR_set_error)((6), (156), ((void *)0));
  } else {
    ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/evp/pmeth_lib.c", 159);
  }
  if (ret == ((void *)0)) {
    EVP_KEYMGMT_free(keymgmt);
    return ((void *)0);
  }
  if (propquery != ((void *)0)) {
    ret->propquery = CRYPTO_strdup(propquery, "crypto/evp/pmeth_lib.c", 167);
    if (ret->propquery == ((void *)0)) {
      CRYPTO_free(ret, "crypto/evp/pmeth_lib.c", 169);
      EVP_KEYMGMT_free(keymgmt);
      return ((void *)0);
    }
  }
  ret->libctx = libctx;
  ret->keytype = keytype;
  ret->keymgmt = keymgmt;
  ret->legacy_keytype = id;
  ret->operation = 0;
  if (pkey != ((void *)0) && !EVP_PKEY_up_ref(pkey)) {
    EVP_PKEY_CTX_free(ret);
    return ((void *)0);
  }
  ret->pkey = pkey;
  return ret;
}

c_fn EVP_PKEY_CTX * EVP_PKEY_CTX_new_from_name(OSSL_LIB_CTX * libctx, const char * name, const char * propquery) {
  return int_ctx_new(libctx, ((void *)0), name, propquery, -1);
}

c_fn EVP_PKEY_CTX * EVP_PKEY_CTX_new_from_pkey(OSSL_LIB_CTX * libctx, EVP_PKEY * pkey, const char * propquery) {
  return int_ctx_new(libctx, pkey, ((void *)0), propquery, -1);
}

c_fn void evp_pkey_ctx_free_old_ops(EVP_PKEY_CTX * ctx) {
  if ((((ctx)->operation & ((1 << 4) | (1 << 14) | (1 << 5) | (1 << 15) | (1 << 6) | (1 << 7) | (1 << 8))) != 0)) {
    if (ctx->op.sig.algctx != ((void *)0) && ctx->op.sig.signature != ((void *)0))
      ctx->op.sig.signature->freectx(ctx->op.sig.algctx);
    EVP_SIGNATURE_free(ctx->op.sig.signature);
    ctx->op.sig.algctx = ((void *)0);
    ctx->op.sig.signature = ((void *)0);
  } else
    if ((((ctx)->operation & ((1 << 11))) != 0)) {
      if (ctx->op.kex.algctx != ((void *)0) && ctx->op.kex.exchange != ((void *)0)) {
        ;
        ctx->op.kex.exchange->freectx(ctx->op.kex.algctx);
      }
      EVP_KEYEXCH_free(ctx->op.kex.exchange);
      ctx->op.kex.algctx = ((void *)0);
      ctx->op.kex.exchange = ((void *)0);
    } else
      if ((((ctx)->operation & ((1 << 12) | (1 << 13))) != 0)) {
        if (ctx->op.encap.algctx != ((void *)0) && ctx->op.encap.kem != ((void *)0)) {
          ;
          ctx->op.encap.kem->freectx(ctx->op.encap.algctx);
        }
        EVP_KEM_free(ctx->op.encap.kem);
        ctx->op.encap.algctx = ((void *)0);
        ctx->op.encap.kem = ((void *)0);
      } else
        if ((((ctx)->operation & ((1 << 9) | (1 << 10))) != 0)) {
          if (ctx->op.ciph.algctx != ((void *)0) && ctx->op.ciph.cipher != ((void *)0))
            ctx->op.ciph.cipher->freectx(ctx->op.ciph.algctx);
          EVP_ASYM_CIPHER_free(ctx->op.ciph.cipher);
          ctx->op.ciph.algctx = ((void *)0);
          ctx->op.ciph.cipher = ((void *)0);
        } else
          if ((((ctx)->operation & ((1 << 1) | (1 << 2))) != 0)) {
            if (ctx->op.keymgmt.genctx != ((void *)0) && ctx->keymgmt != ((void *)0))
              evp_keymgmt_gen_cleanup(ctx->keymgmt, ctx->op.keymgmt.genctx);
            ctx->op.keymgmt.genctx = ((void *)0);
          }
}

c_fn void EVP_PKEY_CTX_free(EVP_PKEY_CTX * ctx) {
  if (ctx == ((void *)0))
    return;
  evp_pkey_ctx_free_old_ops(ctx);
  evp_pkey_ctx_free_all_cached_data(ctx);
  EVP_KEYMGMT_free(ctx->keymgmt);
  CRYPTO_free(ctx->propquery, "crypto/evp/pmeth_lib.c", 253);
  EVP_PKEY_free(ctx->pkey);
  EVP_PKEY_free(ctx->peerkey);
  BN_free(ctx->rsa_pubexp);
  CRYPTO_free(ctx, "crypto/evp/pmeth_lib.c", 257);
}

c_fn EVP_PKEY_CTX * EVP_PKEY_CTX_new(EVP_PKEY * pkey, ENGINE * e) {
  if (!__builtin_expect(!!((e == ((void *)0)) != 0), 1))
    return ((void *)0);
  return int_ctx_new(((void *)0), pkey, ((void *)0), ((void *)0), -1);
}

c_fn EVP_PKEY_CTX * EVP_PKEY_CTX_new_id(int id, ENGINE * e) {
  if (!__builtin_expect(!!((e == ((void *)0)) != 0), 1))
    return ((void *)0);
  return int_ctx_new(((void *)0), ((void *)0), ((void *)0), ((void *)0), id);
}

c_fn EVP_PKEY_CTX * EVP_PKEY_CTX_dup(const EVP_PKEY_CTX * pctx) {
  EVP_PKEY_CTX * rctx;
  rctx = CRYPTO_zalloc((sizeof((*rctx))), "crypto/evp/pmeth_lib.c", 279);
  if (rctx == ((void *)0))
    return ((void *)0);
  if (pctx->pkey != ((void *)0) && !EVP_PKEY_up_ref(pctx->pkey))
    goto err;
  rctx->pkey = pctx->pkey;
  rctx->operation = pctx->operation;
  rctx->libctx = pctx->libctx;
  rctx->keytype = pctx->keytype;
  rctx->propquery = ((void *)0);
  if (pctx->propquery != ((void *)0)) {
    rctx->propquery = CRYPTO_strdup(pctx->propquery, "crypto/evp/pmeth_lib.c", 292);
    if (rctx->propquery == ((void *)0))
      goto err;
  }
  rctx->legacy_keytype = pctx->legacy_keytype;
  if (pctx->keymgmt != ((void *)0)) {
    if (!EVP_KEYMGMT_up_ref(pctx->keymgmt))
      goto err;
    rctx->keymgmt = pctx->keymgmt;
  }
  if ((((pctx)->operation & ((1 << 11))) != 0)) {
    if (pctx->op.kex.exchange != ((void *)0)) {
      rctx->op.kex.exchange = pctx->op.kex.exchange;
      if (!EVP_KEYEXCH_up_ref(rctx->op.kex.exchange))
        goto err;
    }
    if (pctx->op.kex.algctx != ((void *)0)) {
      if (!__builtin_expect(!!((pctx->op.kex.exchange != ((void *)0)) != 0), 1))
        goto err;
      if (pctx->op.kex.exchange->dupctx != ((void *)0))
        rctx->op.kex.algctx = pctx->op.kex.exchange->dupctx(pctx->op.kex.algctx);
      if (rctx->op.kex.algctx == ((void *)0)) {
        EVP_KEYEXCH_free(rctx->op.kex.exchange);
        rctx->op.kex.exchange = ((void *)0);
        goto err;
      }
      return rctx;
    }
  } else
    if ((((pctx)->operation & ((1 << 4) | (1 << 14) | (1 << 5) | (1 << 15) | (1 << 6) | (1 << 7) | (1 << 8))) != 0)) {
      if (pctx->op.sig.signature != ((void *)0)) {
        rctx->op.sig.signature = pctx->op.sig.signature;
        if (!EVP_SIGNATURE_up_ref(rctx->op.sig.signature))
          goto err;
      }
      if (pctx->op.sig.algctx != ((void *)0)) {
        if (!__builtin_expect(!!((pctx->op.sig.signature != ((void *)0)) != 0), 1))
          goto err;
        if (pctx->op.sig.signature->dupctx != ((void *)0))
          rctx->op.sig.algctx = pctx->op.sig.signature->dupctx(pctx->op.sig.algctx);
        if (rctx->op.sig.algctx == ((void *)0)) {
          EVP_SIGNATURE_free(rctx->op.sig.signature);
          rctx->op.sig.signature = ((void *)0);
          goto err;
        }
        return rctx;
      }
    } else
      if ((((pctx)->operation & ((1 << 9) | (1 << 10))) != 0)) {
        if (pctx->op.ciph.cipher != ((void *)0)) {
          rctx->op.ciph.cipher = pctx->op.ciph.cipher;
          if (!EVP_ASYM_CIPHER_up_ref(rctx->op.ciph.cipher))
            goto err;
        }
        if (pctx->op.ciph.algctx != ((void *)0)) {
          if (!__builtin_expect(!!((pctx->op.ciph.cipher != ((void *)0)) != 0), 1))
            goto err;
          if (pctx->op.ciph.cipher->dupctx != ((void *)0))
            rctx->op.ciph.algctx = pctx->op.ciph.cipher->dupctx(pctx->op.ciph.algctx);
          if (rctx->op.ciph.algctx == ((void *)0)) {
            EVP_ASYM_CIPHER_free(rctx->op.ciph.cipher);
            rctx->op.ciph.cipher = ((void *)0);
            goto err;
          }
          return rctx;
        }
      } else
        if ((((pctx)->operation & ((1 << 12) | (1 << 13))) != 0)) {
          if (pctx->op.encap.kem != ((void *)0)) {
            rctx->op.encap.kem = pctx->op.encap.kem;
            if (!EVP_KEM_up_ref(rctx->op.encap.kem))
              goto err;
          }
          if (pctx->op.encap.algctx != ((void *)0)) {
            if (!__builtin_expect(!!((pctx->op.encap.kem != ((void *)0)) != 0), 1))
              goto err;
            if (pctx->op.encap.kem->dupctx != ((void *)0))
              rctx->op.encap.algctx = pctx->op.encap.kem->dupctx(pctx->op.encap.algctx);
            if (rctx->op.encap.algctx == ((void *)0)) {
              EVP_KEM_free(rctx->op.encap.kem);
              rctx->op.encap.kem = ((void *)0);
              goto err;
            }
            return rctx;
          }
        } else
          if ((((pctx)->operation & ((1 << 1) | (1 << 2))) != 0)) {
            goto err;
          }
  if (pctx->peerkey != ((void *)0) && !EVP_PKEY_up_ref(pctx->peerkey))
    goto err;
  rctx->peerkey = pctx->peerkey;
  if (rctx->operation == 0) {
    EVP_KEYMGMT * tmp_keymgmt = pctx->keymgmt;
    void * provkey;
    if (pctx->pkey == ((void *)0))
      return rctx;
    provkey = evp_pkey_export_to_provider(pctx->pkey, pctx->libctx, &tmp_keymgmt, pctx->propquery);
    if (provkey == ((void *)0))
      goto err;
    if (!EVP_KEYMGMT_up_ref(tmp_keymgmt))
      goto err;
    EVP_KEYMGMT_free(rctx->keymgmt);
    rctx->keymgmt = tmp_keymgmt;
    return rctx;
  }
  err:
  EVP_PKEY_CTX_free(rctx);
  return ((void *)0);
}

c_fn int EVP_PKEY_CTX_is_a(EVP_PKEY_CTX * ctx, const char * keytype) {
  if ((ctx)->keymgmt == ((void *)0))
    return (ctx->legacy_keytype == evp_pkey_name2type(keytype));
  return EVP_KEYMGMT_is_a(ctx->keymgmt, keytype);
}

c_fn int EVP_PKEY_CTX_set_params(EVP_PKEY_CTX * ctx, const OSSL_PARAM * params) {
  switch (evp_pkey_ctx_state(ctx)) {
  case 2:
    if ((((ctx)->operation & ((1 << 11))) != 0) && ctx->op.kex.exchange != ((void *)0) && ctx->op.kex.exchange->set_ctx_params != ((void *)0))
      return ctx->op.kex.exchange->set_ctx_params(ctx->op.kex.algctx, params);
  if ((((ctx)->operation & ((1 << 4) | (1 << 14) | (1 << 5) | (1 << 15) | (1 << 6) | (1 << 7) | (1 << 8))) != 0) && ctx->op.sig.signature != ((void *)0) && ctx->op.sig.signature->set_ctx_params != ((void *)0))
    return ctx->op.sig.signature->set_ctx_params(ctx->op.sig.algctx, params);
  if ((((ctx)->operation & ((1 << 9) | (1 << 10))) != 0) && ctx->op.ciph.cipher != ((void *)0) && ctx->op.ciph.cipher->set_ctx_params != ((void *)0))
    return ctx->op.ciph.cipher->set_ctx_params(ctx->op.ciph.algctx, params);
  if ((((ctx)->operation & ((1 << 1) | (1 << 2))) != 0) && ctx->keymgmt != ((void *)0) && ctx->keymgmt->gen_set_params != ((void *)0))
    return evp_keymgmt_gen_set_params(ctx->keymgmt, ctx->op.keymgmt.genctx, params);
  if ((((ctx)->operation & ((1 << 12) | (1 << 13))) != 0) && ctx->op.encap.kem != ((void *)0) && ctx->op.encap.kem->set_ctx_params != ((void *)0))
    return ctx->op.encap.kem->set_ctx_params(ctx->op.encap.algctx, params);
  break;
  case 0:
    break;
  case 1:
    return evp_pkey_ctx_set_params_to_ctrl(ctx, params);
  }
  return 0;
}

c_fn int EVP_PKEY_CTX_get_params(EVP_PKEY_CTX * ctx, OSSL_PARAM * params) {
  switch (evp_pkey_ctx_state(ctx)) {
  case 2:
    if ((((ctx)->operation & ((1 << 11))) != 0) && ctx->op.kex.exchange != ((void *)0) && ctx->op.kex.exchange->get_ctx_params != ((void *)0))
      return ctx->op.kex.exchange->get_ctx_params(ctx->op.kex.algctx, params);
  if ((((ctx)->operation & ((1 << 4) | (1 << 14) | (1 << 5) | (1 << 15) | (1 << 6) | (1 << 7) | (1 << 8))) != 0) && ctx->op.sig.signature != ((void *)0) && ctx->op.sig.signature->get_ctx_params != ((void *)0))
    return ctx->op.sig.signature->get_ctx_params(ctx->op.sig.algctx, params);
  if ((((ctx)->operation & ((1 << 9) | (1 << 10))) != 0) && ctx->op.ciph.cipher != ((void *)0) && ctx->op.ciph.cipher->get_ctx_params != ((void *)0))
    return ctx->op.ciph.cipher->get_ctx_params(ctx->op.ciph.algctx, params);
  if ((((ctx)->operation & ((1 << 12) | (1 << 13))) != 0) && ctx->op.encap.kem != ((void *)0) && ctx->op.encap.kem->get_ctx_params != ((void *)0))
    return ctx->op.encap.kem->get_ctx_params(ctx->op.encap.algctx, params);
  if ((((ctx)->operation & ((1 << 1) | (1 << 2))) != 0) && ctx->keymgmt != ((void *)0) && ctx->keymgmt->gen_get_params != ((void *)0))
    return evp_keymgmt_gen_get_params(ctx->keymgmt, ctx->op.keymgmt.genctx, params);
  break;
  case 0:
    break;
  case 1:
    return evp_pkey_ctx_get_params_to_ctrl(ctx, params);
  }
  (ERR_new(), ERR_set_debug("crypto/evp/pmeth_lib.c", 507, __func__), ERR_set_error)(6, 238, "EVP_PKEY_OP=0x%x", ctx->operation);
  return 0;
}

c_fn const OSSL_PARAM * EVP_PKEY_CTX_gettable_params(const EVP_PKEY_CTX * ctx) {
  void * provctx;
  if ((((ctx)->operation & ((1 << 11))) != 0) && ctx->op.kex.exchange != ((void *)0) && ctx->op.kex.exchange->gettable_ctx_params != ((void *)0)) {
    provctx = ossl_provider_ctx(EVP_KEYEXCH_get0_provider(ctx->op.kex.exchange));
    return ctx->op.kex.exchange->gettable_ctx_params(ctx->op.kex.algctx, provctx);
  }
  if ((((ctx)->operation & ((1 << 4) | (1 << 14) | (1 << 5) | (1 << 15) | (1 << 6) | (1 << 7) | (1 << 8))) != 0) && ctx->op.sig.signature != ((void *)0) && ctx->op.sig.signature->gettable_ctx_params != ((void *)0)) {
    provctx = ossl_provider_ctx(EVP_SIGNATURE_get0_provider(ctx->op.sig.signature));
    return ctx->op.sig.signature->gettable_ctx_params(ctx->op.sig.algctx, provctx);
  }
  if ((((ctx)->operation & ((1 << 9) | (1 << 10))) != 0) && ctx->op.ciph.cipher != ((void *)0) && ctx->op.ciph.cipher->gettable_ctx_params != ((void *)0)) {
    provctx = ossl_provider_ctx(EVP_ASYM_CIPHER_get0_provider(ctx->op.ciph.cipher));
    return ctx->op.ciph.cipher->gettable_ctx_params(ctx->op.ciph.algctx, provctx);
  }
  if ((((ctx)->operation & ((1 << 12) | (1 << 13))) != 0) && ctx->op.encap.kem != ((void *)0) && ctx->op.encap.kem->gettable_ctx_params != ((void *)0)) {
    provctx = ossl_provider_ctx(EVP_KEM_get0_provider(ctx->op.encap.kem));
    return ctx->op.encap.kem->gettable_ctx_params(ctx->op.encap.algctx, provctx);
  }
  if ((((ctx)->operation & ((1 << 1) | (1 << 2))) != 0) && ctx->keymgmt != ((void *)0) && ctx->keymgmt->gen_gettable_params != ((void *)0)) {
    provctx = ossl_provider_ctx(EVP_KEYMGMT_get0_provider(ctx->keymgmt));
    return ctx->keymgmt->gen_gettable_params(ctx->op.keymgmt.genctx, provctx);
  }
  return ((void *)0);
}

c_fn const OSSL_PARAM * EVP_PKEY_CTX_settable_params(const EVP_PKEY_CTX * ctx) {
  void * provctx;
  if ((((ctx)->operation & ((1 << 11))) != 0) && ctx->op.kex.exchange != ((void *)0) && ctx->op.kex.exchange->settable_ctx_params != ((void *)0)) {
    provctx = ossl_provider_ctx(EVP_KEYEXCH_get0_provider(ctx->op.kex.exchange));
    return ctx->op.kex.exchange->settable_ctx_params(ctx->op.kex.algctx, provctx);
  }
  if ((((ctx)->operation & ((1 << 4) | (1 << 14) | (1 << 5) | (1 << 15) | (1 << 6) | (1 << 7) | (1 << 8))) != 0) && ctx->op.sig.signature != ((void *)0) && ctx->op.sig.signature->settable_ctx_params != ((void *)0)) {
    provctx = ossl_provider_ctx(EVP_SIGNATURE_get0_provider(ctx->op.sig.signature));
    return ctx->op.sig.signature->settable_ctx_params(ctx->op.sig.algctx, provctx);
  }
  if ((((ctx)->operation & ((1 << 9) | (1 << 10))) != 0) && ctx->op.ciph.cipher != ((void *)0) && ctx->op.ciph.cipher->settable_ctx_params != ((void *)0)) {
    provctx = ossl_provider_ctx(EVP_ASYM_CIPHER_get0_provider(ctx->op.ciph.cipher));
    return ctx->op.ciph.cipher->settable_ctx_params(ctx->op.ciph.algctx, provctx);
  }
  if ((((ctx)->operation & ((1 << 1) | (1 << 2))) != 0) && ctx->keymgmt != ((void *)0) && ctx->keymgmt->gen_settable_params != ((void *)0)) {
    provctx = ossl_provider_ctx(EVP_KEYMGMT_get0_provider(ctx->keymgmt));
    return ctx->keymgmt->gen_settable_params(ctx->op.keymgmt.genctx, provctx);
  }
  if ((((ctx)->operation & ((1 << 12) | (1 << 13))) != 0) && ctx->op.encap.kem != ((void *)0) && ctx->op.encap.kem->settable_ctx_params != ((void *)0)) {
    provctx = ossl_provider_ctx(EVP_KEM_get0_provider(ctx->op.encap.kem));
    return ctx->op.encap.kem->settable_ctx_params(ctx->op.encap.algctx, provctx);
  }
  return ((void *)0);
}

c_fn int evp_pkey_ctx_set_params_strict(EVP_PKEY_CTX * ctx, OSSL_PARAM * params) {
  if (ctx == ((void *)0) || params == ((void *)0))
    return 0;
  if ((!((ctx)->keymgmt == ((void *)0)))) {
    const OSSL_PARAM * settable = EVP_PKEY_CTX_settable_params(ctx);
    const OSSL_PARAM * p;
    for (p = params; p->key != ((void *)0); p++) {
      if (OSSL_PARAM_locate_const(settable, p->key) == ((void *)0))
        return -2;
    }
  }
  return EVP_PKEY_CTX_set_params(ctx, params);
}

c_fn int evp_pkey_ctx_get_params_strict(EVP_PKEY_CTX * ctx, OSSL_PARAM * params) {
  if (ctx == ((void *)0) || params == ((void *)0))
    return 0;
  if ((!((ctx)->keymgmt == ((void *)0)))) {
    const OSSL_PARAM * gettable = EVP_PKEY_CTX_gettable_params(ctx);
    const OSSL_PARAM * p;
    for (p = params; p->key != ((void *)0); p++) {
      if (OSSL_PARAM_locate_const(gettable, p->key) == ((void *)0))
        return -2;
    }
  }
  return EVP_PKEY_CTX_get_params(ctx, params);
}

c_fn int EVP_PKEY_CTX_get_signature_md(EVP_PKEY_CTX * ctx, const EVP_MD * * md) {
  OSSL_PARAM sig_md_params[2];
  OSSL_PARAM * p = sig_md_params;
  char name[80] = "";
  const EVP_MD * tmp;
  if (ctx == ((void *)0) || !(((ctx)->operation & ((1 << 4) | (1 << 14) | (1 << 5) | (1 << 15) | (1 << 6) | (1 << 7) | (1 << 8))) != 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/pmeth_lib.c", 671, __func__), ERR_set_error)((6), (147), ((void *)0));
    return -2;
  }
  if (ctx->op.sig.algctx == ((void *)0))
    return EVP_PKEY_CTX_ctrl(ctx, -1, ((1 << 4) | (1 << 14) | (1 << 5) | (1 << 15) | (1 << 6) | (1 << 7) | (1 << 8)), 13, 0, (void *)(md));
  *p++ = OSSL_PARAM_construct_utf8_string(OSSL_SIGNATURE_PARAM_digest, name, (sizeof((name))));
  *p = OSSL_PARAM_construct_end();
  if (!EVP_PKEY_CTX_get_params(ctx, sig_md_params))
    return 0;
  tmp = evp_get_digestbyname_ex(ctx->libctx, name);
  if (tmp == ((void *)0))
    return 0;
  *md = tmp;
  return 1;
}

c_fn static int evp_pkey_ctx_set_md(EVP_PKEY_CTX * ctx, const EVP_MD * md, int fallback, const char * param, int op, int ctrl) {
  OSSL_PARAM md_params[2];
  OSSL_PARAM * p = md_params;
  const char * name;
  if (ctx == ((void *)0) || (ctx->operation & op) == 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/pmeth_lib.c", 705, __func__), ERR_set_error)((6), (147), ((void *)0));
    return -2;
  }
  if (fallback)
    return EVP_PKEY_CTX_ctrl(ctx, -1, op, ctrl, 0, (void *)(md));
  if (md == ((void *)0)) {
    name = "";
  } else {
    name = EVP_MD_get0_name(md);
  }
  *p++ = OSSL_PARAM_construct_utf8_string(param, (char *)name, 0);
  *p = OSSL_PARAM_construct_end();
  return EVP_PKEY_CTX_set_params(ctx, md_params);
}

c_fn int EVP_PKEY_CTX_set_signature_md(EVP_PKEY_CTX * ctx, const EVP_MD * md) {
  return evp_pkey_ctx_set_md(ctx, md, ctx->op.sig.algctx == ((void *)0), OSSL_SIGNATURE_PARAM_digest, ((1 << 4) | (1 << 14) | (1 << 5) | (1 << 15) | (1 << 6) | (1 << 7) | (1 << 8)), 1);
}

c_fn int EVP_PKEY_CTX_set_tls1_prf_md(EVP_PKEY_CTX * ctx, const EVP_MD * md) {
  return evp_pkey_ctx_set_md(ctx, md, ctx->op.kex.algctx == ((void *)0), OSSL_KDF_PARAM_digest, (1 << 11), (4096));
}

c_fn static int evp_pkey_ctx_set1_octet_string(EVP_PKEY_CTX * ctx, int fallback, const char * param, int op, int ctrl, const unsigned char * data, int datalen) {
  OSSL_PARAM octet_string_params[2];
  OSSL_PARAM * p = octet_string_params;
  if (ctx == ((void *)0) || (ctx->operation & op) == 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/pmeth_lib.c", 752, __func__), ERR_set_error)((6), (147), ((void *)0));
    return -2;
  }
  if (fallback)
    return EVP_PKEY_CTX_ctrl(ctx, -1, op, ctrl, datalen, (void *)(data));
  if (datalen < 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/pmeth_lib.c", 763, __func__), ERR_set_error)((6), (221), ((void *)0));
    return 0;
  }
  *p++ = OSSL_PARAM_construct_octet_string(param, (unsigned char *)data, (size_t)datalen);
  *p = OSSL_PARAM_construct_end();
  return EVP_PKEY_CTX_set_params(ctx, octet_string_params);
}

c_fn static int evp_pkey_ctx_add1_octet_string(EVP_PKEY_CTX * ctx, int fallback, const char * param, int op, int ctrl, const unsigned char * data, int datalen) {
  OSSL_PARAM os_params[2];
  const OSSL_PARAM * gettables;
  unsigned char * info = ((void *)0);
  size_t info_len = 0;
  size_t info_alloc = 0;
  int ret = 0;
  if (ctx == ((void *)0) || (ctx->operation & op) == 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/pmeth_lib.c", 792, __func__), ERR_set_error)((6), (147), ((void *)0));
    return -2;
  }
  if (fallback)
    return EVP_PKEY_CTX_ctrl(ctx, -1, op, ctrl, datalen, (void *)(data));
  if (datalen < 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/pmeth_lib.c", 803, __func__), ERR_set_error)((6), (221), ((void *)0));
    return 0;
  } else
    if (datalen == 0) {
      return 1;
    }
  gettables = EVP_PKEY_CTX_gettable_params(ctx);
  if (gettables == ((void *)0) || OSSL_PARAM_locate_const(gettables, param) == ((void *)0))
    return evp_pkey_ctx_set1_octet_string(ctx, fallback, param, op, ctrl, data, datalen);
  os_params[0] = OSSL_PARAM_construct_octet_string(param, ((void *)0), 0);
  os_params[1] = OSSL_PARAM_construct_end();
  if (!EVP_PKEY_CTX_get_params(ctx, os_params))
    return 0;
  if (os_params[0].return_size == ((size_t)-1))
    return 0;
  info_alloc = os_params[0].return_size + datalen;
  if (info_alloc == 0)
    return 0;
  info = CRYPTO_zalloc(info_alloc, "crypto/evp/pmeth_lib.c", 829);
  if (info == ((void *)0))
    return 0;
  info_len = os_params[0].return_size;
  os_params[0] = OSSL_PARAM_construct_octet_string(param, info, info_alloc);
  if (info_len > 0) {
    if (!EVP_PKEY_CTX_get_params(ctx, os_params))
      goto error;
  }
  memcpy(&info[info_len], data, datalen);
  ret = EVP_PKEY_CTX_set_params(ctx, os_params);
  error:
  CRYPTO_clear_free(info, info_alloc, "crypto/evp/pmeth_lib.c", 847);
  return ret;
}

c_fn int EVP_PKEY_CTX_set1_tls1_prf_secret(EVP_PKEY_CTX * ctx, const unsigned char * sec, int seclen) {
  return evp_pkey_ctx_set1_octet_string(ctx, ctx->op.kex.algctx == ((void *)0), OSSL_KDF_PARAM_secret, (1 << 11), (4096 + 1), sec, seclen);
}

c_fn int EVP_PKEY_CTX_add1_tls1_prf_seed(EVP_PKEY_CTX * ctx, const unsigned char * seed, int seedlen) {
  return evp_pkey_ctx_set1_octet_string(ctx, ctx->op.kex.algctx == ((void *)0), OSSL_KDF_PARAM_seed, (1 << 11), (4096 + 2), seed, seedlen);
}

c_fn int EVP_PKEY_CTX_set_hkdf_md(EVP_PKEY_CTX * ctx, const EVP_MD * md) {
  return evp_pkey_ctx_set_md(ctx, md, ctx->op.kex.algctx == ((void *)0), OSSL_KDF_PARAM_digest, (1 << 11), (4096 + 3));
}

c_fn int EVP_PKEY_CTX_set1_hkdf_salt(EVP_PKEY_CTX * ctx, const unsigned char * salt, int saltlen) {
  return evp_pkey_ctx_set1_octet_string(ctx, ctx->op.kex.algctx == ((void *)0), OSSL_KDF_PARAM_salt, (1 << 11), (4096 + 4), salt, saltlen);
}

c_fn int EVP_PKEY_CTX_set1_hkdf_key(EVP_PKEY_CTX * ctx, const unsigned char * key, int keylen) {
  return evp_pkey_ctx_set1_octet_string(ctx, ctx->op.kex.algctx == ((void *)0), OSSL_KDF_PARAM_key, (1 << 11), (4096 + 5), key, keylen);
}

c_fn int EVP_PKEY_CTX_add1_hkdf_info(EVP_PKEY_CTX * ctx, const unsigned char * info, int infolen) {
  return evp_pkey_ctx_add1_octet_string(ctx, ctx->op.kex.algctx == ((void *)0), OSSL_KDF_PARAM_info, (1 << 11), (4096 + 6), info, infolen);
}

c_fn int EVP_PKEY_CTX_set_hkdf_mode(EVP_PKEY_CTX * ctx, int mode) {
  OSSL_PARAM int_params[2];
  OSSL_PARAM * p = int_params;
  if (ctx == ((void *)0) || !(((ctx)->operation & ((1 << 11))) != 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/pmeth_lib.c", 913, __func__), ERR_set_error)((6), (147), ((void *)0));
    return -2;
  }
  if (ctx->op.kex.algctx == ((void *)0))
    return EVP_PKEY_CTX_ctrl(ctx, -1, (1 << 11), (4096 + 7), mode, ((void *)0));
  if (mode < 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/pmeth_lib.c", 925, __func__), ERR_set_error)((6), (222), ((void *)0));
    return 0;
  }
  *p++ = OSSL_PARAM_construct_int(OSSL_KDF_PARAM_mode, &mode);
  *p = OSSL_PARAM_construct_end();
  return EVP_PKEY_CTX_set_params(ctx, int_params);
}

c_fn int EVP_PKEY_CTX_set1_pbe_pass(EVP_PKEY_CTX * ctx, const char * pass, int passlen) {
  return evp_pkey_ctx_set1_octet_string(ctx, ctx->op.kex.algctx == ((void *)0), OSSL_KDF_PARAM_password, (1 << 11), (4096 + 8), (const unsigned char *)pass, passlen);
}

c_fn int EVP_PKEY_CTX_set1_scrypt_salt(EVP_PKEY_CTX * ctx, const unsigned char * salt, int saltlen) {
  return evp_pkey_ctx_set1_octet_string(ctx, ctx->op.kex.algctx == ((void *)0), OSSL_KDF_PARAM_salt, (1 << 11), (4096 + 9), salt, saltlen);
}

c_fn static int evp_pkey_ctx_set_uint64(EVP_PKEY_CTX * ctx, const char * param, int op, int ctrl, uint64_t val) {
  OSSL_PARAM uint64_params[2];
  OSSL_PARAM * p = uint64_params;
  if (ctx == ((void *)0) || !(((ctx)->operation & ((1 << 11))) != 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/pmeth_lib.c", 961, __func__), ERR_set_error)((6), (147), ((void *)0));
    return -2;
  }
  if (ctx->op.kex.algctx == ((void *)0))
    return EVP_PKEY_CTX_ctrl_uint64(ctx, -1, op, ctrl, val);
  *p++ = OSSL_PARAM_construct_uint64(param, &val);
  *p = OSSL_PARAM_construct_end();
  return EVP_PKEY_CTX_set_params(ctx, uint64_params);
}

c_fn int EVP_PKEY_CTX_set_scrypt_N(EVP_PKEY_CTX * ctx, uint64_t n) {
  return evp_pkey_ctx_set_uint64(ctx, OSSL_KDF_PARAM_scrypt_n, (1 << 11), (4096 + 10), n);
}

c_fn int EVP_PKEY_CTX_set_scrypt_r(EVP_PKEY_CTX * ctx, uint64_t r) {
  return evp_pkey_ctx_set_uint64(ctx, OSSL_KDF_PARAM_scrypt_r, (1 << 11), (4096 + 11), r);
}

c_fn int EVP_PKEY_CTX_set_scrypt_p(EVP_PKEY_CTX * ctx, uint64_t p) {
  return evp_pkey_ctx_set_uint64(ctx, OSSL_KDF_PARAM_scrypt_p, (1 << 11), (4096 + 12), p);
}

c_fn int EVP_PKEY_CTX_set_scrypt_maxmem_bytes(EVP_PKEY_CTX * ctx, uint64_t maxmem_bytes) {
  return evp_pkey_ctx_set_uint64(ctx, OSSL_KDF_PARAM_scrypt_maxmem, (1 << 11), (4096 + 13), maxmem_bytes);
}

c_fn int EVP_PKEY_CTX_set_mac_key(EVP_PKEY_CTX * ctx, const unsigned char * key, int keylen) {
  return evp_pkey_ctx_set1_octet_string(ctx, ctx->op.keymgmt.genctx == ((void *)0), OSSL_PKEY_PARAM_priv_key, (1 << 2), 6, key, keylen);
}

c_fn int EVP_PKEY_CTX_set_kem_op(EVP_PKEY_CTX * ctx, const char * op) {
  OSSL_PARAM params[2];
  OSSL_PARAM * p = params;
  if (ctx == ((void *)0) || op == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/pmeth_lib.c", 1022, __func__), ERR_set_error)((6), (222), ((void *)0));
    return 0;
  }
  if (!(((ctx)->operation & ((1 << 12) | (1 << 13))) != 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/pmeth_lib.c", 1026, __func__), ERR_set_error)((6), (147), ((void *)0));
    return -2;
  }
  *p++ = OSSL_PARAM_construct_utf8_string(OSSL_KEM_PARAM_operation, (char *)op, 0);
  *p = OSSL_PARAM_construct_end();
  return EVP_PKEY_CTX_set_params(ctx, params);
}

c_fn int EVP_PKEY_CTX_set1_id(EVP_PKEY_CTX * ctx, const void * id, int len) {
  return EVP_PKEY_CTX_ctrl(ctx, -1, -1, 15, (int)len, (void *)(id));
}

c_fn int EVP_PKEY_CTX_get1_id(EVP_PKEY_CTX * ctx, void * id) {
  return EVP_PKEY_CTX_ctrl(ctx, -1, -1, 16, 0, (void *)id);
}

c_fn int EVP_PKEY_CTX_get1_id_len(EVP_PKEY_CTX * ctx, size_t * id_len) {
  return EVP_PKEY_CTX_ctrl(ctx, -1, -1, 17, 0, (void *)id_len);
}

c_fn static int evp_pkey_ctx_ctrl_int(EVP_PKEY_CTX * ctx, int keytype, int optype, int cmd, int p1, void * p2) {
  int ret = 0;
  if (ctx->operation == 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/pmeth_lib.c", 1058, __func__), ERR_set_error)((6), (149), ((void *)0));
    return -1;
  }
  if ((optype != -1) && !(ctx->operation & optype)) {
    (ERR_new(), ERR_set_debug("crypto/evp/pmeth_lib.c", 1063, __func__), ERR_set_error)((6), (148), ((void *)0));
    return -1;
  }
  switch (evp_pkey_ctx_state(ctx)) {
  case 2:
    return evp_pkey_ctx_ctrl_to_param(ctx, keytype, optype, cmd, p1, p2);
  case 0:
  case 1:
    (ERR_new(), ERR_set_debug("crypto/evp/pmeth_lib.c", 1072, __func__), ERR_set_error)((6), (147), ((void *)0));
  return -2;
  }
  return ret;
}

c_fn int EVP_PKEY_CTX_ctrl(EVP_PKEY_CTX * ctx, int keytype, int optype, int cmd, int p1, void * p2) {
  int ret = 0;
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/pmeth_lib.c", 1084, __func__), ERR_set_error)((6), (147), ((void *)0));
    return -2;
  }
  ERR_set_mark();
  ret = evp_pkey_ctx_store_cached_data(ctx, keytype, optype, cmd, ((void *)0), p2, p1);
  if (ret == -2) {
    ERR_pop_to_mark();
  } else {
    ERR_clear_last_mark();
    if (ret < 1 || ctx->operation == 0)
      return ret;
  }
  return evp_pkey_ctx_ctrl_int(ctx, keytype, optype, cmd, p1, p2);
}

c_fn int EVP_PKEY_CTX_ctrl_uint64(EVP_PKEY_CTX * ctx, int keytype, int optype, int cmd, uint64_t value) {
  return EVP_PKEY_CTX_ctrl(ctx, keytype, optype, cmd, 0, &value);
}

c_fn static int evp_pkey_ctx_ctrl_str_int(EVP_PKEY_CTX * ctx, const char * name, const char * value) {
  int ret = 0;
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/pmeth_lib.c", 1118, __func__), ERR_set_error)((6), (147), ((void *)0));
    return -2;
  }
  switch (evp_pkey_ctx_state(ctx)) {
  case 2:
    return evp_pkey_ctx_ctrl_str_to_param(ctx, name, value);
  case 0:
  case 1:
    (ERR_new(), ERR_set_debug("crypto/evp/pmeth_lib.c", 1127, __func__), ERR_set_error)((6), (147), ((void *)0));
  return -2;
  }
  return ret;
}

c_fn int EVP_PKEY_CTX_ctrl_str(EVP_PKEY_CTX * ctx, const char * name, const char * value) {
  int ret = 0;
  ERR_set_mark();
  ret = evp_pkey_ctx_store_cached_data(ctx, -1, -1, -1, name, value, strlen(value) + 1);
  if (ret == -2) {
    ERR_pop_to_mark();
  } else {
    ERR_clear_last_mark();
    if (ret < 1 || ctx->operation == 0)
      return ret;
  }
  return evp_pkey_ctx_ctrl_str_int(ctx, name, value);
}

c_fn static int decode_cmd(int cmd, const char * name) {
  if (cmd == -1) {
    if (__builtin_expect(!!((name != ((void *)0)) != 0), 1))
      if (strcmp(name, "distid") == 0 || strcmp(name, "hexdistid") == 0)
        cmd = 15;
  }
  return cmd;
}

c_fn static int evp_pkey_ctx_store_cached_data(EVP_PKEY_CTX * ctx, int keytype, int optype, int cmd, const char * name, const void * data, size_t data_len) {
  switch (cmd = decode_cmd(cmd, name)) {
  case 15:
    break;
  default:
    (ERR_new(), ERR_set_debug("crypto/evp/pmeth_lib.c", 1189, __func__), ERR_set_error)((6), (147), ((void *)0));
  return -2;
  }
  if (keytype != -1) {
    switch (evp_pkey_ctx_state(ctx)) {
    case 2:
      if (ctx->keymgmt == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/evp/pmeth_lib.c", 1197, __func__), ERR_set_error)((6), (147), ((void *)0));
        return -2;
      }
    if (!EVP_KEYMGMT_is_a(ctx->keymgmt, evp_pkey_type2name(keytype))) {
      (ERR_new(), ERR_set_debug("crypto/evp/pmeth_lib.c", 1202, __func__), ERR_set_error)((6), (148), ((void *)0));
      return -1;
    }
    break;
    case 0:
    case 1:
      (ERR_new(), ERR_set_debug("crypto/evp/pmeth_lib.c", 1208, __func__), ERR_set_error)((6), (147), ((void *)0));
    return -2;
    }
  }
  if (optype != -1 && (ctx->operation & optype) == 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/pmeth_lib.c", 1213, __func__), ERR_set_error)((6), (148), ((void *)0));
    return -1;
  }
  switch (cmd) {
  case 15:
    evp_pkey_ctx_free_cached_data(ctx, cmd, name);
  if (name != ((void *)0)) {
    ctx->cached_parameters.dist_id_name = CRYPTO_strdup(name, "crypto/evp/pmeth_lib.c", 1221);
    if (ctx->cached_parameters.dist_id_name == ((void *)0))
      return 0;
  }
  if (data != ((void *)0)) {
    ctx->cached_parameters.dist_id = CRYPTO_memdup((data), data_len, "crypto/evp/pmeth_lib.c", 1226);
    if (ctx->cached_parameters.dist_id == ((void *)0))
      return 0;
  }
  ctx->cached_parameters.dist_id_set = 1;
  ctx->cached_parameters.dist_id_len = data_len;
  break;
  }
  return 1;
}

c_fn static void evp_pkey_ctx_free_cached_data(EVP_PKEY_CTX * ctx, int cmd, const char * name) {
  cmd = decode_cmd(cmd, name);
  switch (cmd) {
  case 15:
    CRYPTO_free(ctx->cached_parameters.dist_id, "crypto/evp/pmeth_lib.c", 1243);
  CRYPTO_free(ctx->cached_parameters.dist_id_name, "crypto/evp/pmeth_lib.c", 1244);
  ctx->cached_parameters.dist_id = ((void *)0);
  ctx->cached_parameters.dist_id_name = ((void *)0);
  break;
  }
}

c_fn static void evp_pkey_ctx_free_all_cached_data(EVP_PKEY_CTX * ctx) {
  evp_pkey_ctx_free_cached_data(ctx, 15, ((void *)0));
}

c_fn int evp_pkey_ctx_use_cached_data(EVP_PKEY_CTX * ctx) {
  int ret = 1;
  if (ret && ctx->cached_parameters.dist_id_set) {
    const char * name = ctx->cached_parameters.dist_id_name;
    const void * val = ctx->cached_parameters.dist_id;
    size_t len = ctx->cached_parameters.dist_id_len;
    if (name != ((void *)0))
      ret = evp_pkey_ctx_ctrl_str_int(ctx, name, val);
    else
      ret = evp_pkey_ctx_ctrl_int(ctx, -1, ctx->operation, 15, (int)len, (void *)val);
  }
  return ret;
}

c_fn OSSL_LIB_CTX * EVP_PKEY_CTX_get0_libctx(EVP_PKEY_CTX * ctx) {
  return ctx->libctx;
}

c_fn const char * EVP_PKEY_CTX_get0_propq(const EVP_PKEY_CTX * ctx) {
  return ctx->propquery;
}

c_fn const OSSL_PROVIDER * EVP_PKEY_CTX_get0_provider(const EVP_PKEY_CTX * ctx) {
  if ((((ctx)->operation & ((1 << 4) | (1 << 14) | (1 << 5) | (1 << 15) | (1 << 6) | (1 << 7) | (1 << 8))) != 0)) {
    if (ctx->op.sig.signature != ((void *)0))
      return EVP_SIGNATURE_get0_provider(ctx->op.sig.signature);
  } else
    if ((((ctx)->operation & ((1 << 11))) != 0)) {
      if (ctx->op.kex.exchange != ((void *)0))
        return EVP_KEYEXCH_get0_provider(ctx->op.kex.exchange);
    } else
      if ((((ctx)->operation & ((1 << 12) | (1 << 13))) != 0)) {
        if (ctx->op.encap.kem != ((void *)0))
          return EVP_KEM_get0_provider(ctx->op.encap.kem);
      } else
        if ((((ctx)->operation & ((1 << 9) | (1 << 10))) != 0)) {
          if (ctx->op.ciph.cipher != ((void *)0))
            return EVP_ASYM_CIPHER_get0_provider(ctx->op.ciph.cipher);
        } else
          if ((((ctx)->operation & ((1 << 1) | (1 << 2))) != 0)) {
            if (ctx->keymgmt != ((void *)0))
              return EVP_KEYMGMT_get0_provider(ctx->keymgmt);
          }
  return ((void *)0);
}

c_fn int EVP_PKEY_CTX_str2ctrl(EVP_PKEY_CTX * ctx, int cmd, const char * str) {
  size_t len;
  len = strlen(str);
  if (len > 2147483647)
    return -1;
  return EVP_PKEY_CTX_ctrl(ctx, -1, -1, cmd, (int)len, (void *)str);
}

c_fn int EVP_PKEY_CTX_hex2ctrl(EVP_PKEY_CTX * ctx, int cmd, const char * hex) {
  unsigned char * bin;
  long binlen;
  int rv = -1;
  bin = OPENSSL_hexstr2buf(hex, &binlen);
  if (bin == ((void *)0))
    return 0;
  if (binlen <= 2147483647)
    rv = EVP_PKEY_CTX_ctrl(ctx, -1, -1, cmd, binlen, bin);
  CRYPTO_free(bin, "crypto/evp/pmeth_lib.c", 1331);
  return rv;
}

c_fn int EVP_PKEY_CTX_md(EVP_PKEY_CTX * ctx, int optype, int cmd, const char * md) {
  const EVP_MD * m;
  if (md == ((void *)0) || (m = EVP_get_digestbyname(md)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/pmeth_lib.c", 1341, __func__), ERR_set_error)((6), (152), ((void *)0));
    return 0;
  }
  return EVP_PKEY_CTX_ctrl(ctx, -1, optype, cmd, 0, (void *)m);
}

c_fn int EVP_PKEY_CTX_get_operation(EVP_PKEY_CTX * ctx) {
  return ctx->operation;
}

c_fn void EVP_PKEY_CTX_set0_keygen_info(EVP_PKEY_CTX * ctx, int * dat, int datlen) {
  ctx->keygen_info = dat;
  ctx->keygen_info_count = datlen;
}

c_fn void EVP_PKEY_CTX_set_data(EVP_PKEY_CTX * ctx, void * data) {
  ctx->data = data;
}

c_fn void * EVP_PKEY_CTX_get_data(const EVP_PKEY_CTX * ctx) {
  return ctx->data;
}

c_fn EVP_PKEY * EVP_PKEY_CTX_get0_pkey(EVP_PKEY_CTX * ctx) {
  return ctx->pkey;
}

c_fn EVP_PKEY * EVP_PKEY_CTX_get0_peerkey(EVP_PKEY_CTX * ctx) {
  return ctx->peerkey;
}

c_fn void EVP_PKEY_CTX_set_app_data(EVP_PKEY_CTX * ctx, void * data) {
  ctx->app_data = data;
}

c_fn void * EVP_PKEY_CTX_get_app_data(EVP_PKEY_CTX * ctx) {
  return ctx->app_data;
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.PmethLib
