import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.Digest

open C99

c_tu_begin sourceTU "crypto/evp/digest.c"


c_typedef unsigned long size_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_BIT_STRING;

c_typedef struct asn1_string_st ASN1_OCTET_STRING;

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

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_algorithm_st;

c_typedef struct ossl_algorithm_st OSSL_ALGORITHM;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_dispatch_st {
  int function_id;
  void (*function)(void);
};

c_struct ossl_algorithm_st {
  const char * algorithm_names;
  const char * property_definition;
  const OSSL_DISPATCH * implementation;
  const char * algorithm_description;
};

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

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto const char * OBJ_NAME_get(const char * name, int type);

c_proto const char * OBJ_nid2sn(int n);

c_proto OSSL_PARAM OSSL_PARAM_construct_int(const char * key, int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_size_t(const char * key, size_t * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_typedef_fn void * OSSL_FUNC_digest_newctx_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_digest_newctx_fn * OSSL_FUNC_digest_newctx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_digest_newctx_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_digest_init_fn(void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_digest_init_fn * OSSL_FUNC_digest_init(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_digest_init_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_digest_update_fn(void *, const unsigned char *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_digest_update_fn * OSSL_FUNC_digest_update(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_digest_update_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_digest_final_fn(void *, unsigned char *, size_t *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_digest_final_fn * OSSL_FUNC_digest_final(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_digest_final_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_digest_squeeze_fn(void *, unsigned char *, size_t *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_digest_squeeze_fn * OSSL_FUNC_digest_squeeze(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_digest_squeeze_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_digest_digest_fn(void *, const unsigned char *, size_t, unsigned char *, size_t *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_digest_digest_fn * OSSL_FUNC_digest_digest(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_digest_digest_fn *)opf->function;
}

c_typedef_fn void OSSL_FUNC_digest_freectx_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_digest_freectx_fn * OSSL_FUNC_digest_freectx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_digest_freectx_fn *)opf->function;
}

c_typedef_fn void * OSSL_FUNC_digest_dupctx_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_digest_dupctx_fn * OSSL_FUNC_digest_dupctx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_digest_dupctx_fn *)opf->function;
}

c_typedef_fn void OSSL_FUNC_digest_copyctx_fn(void *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_digest_copyctx_fn * OSSL_FUNC_digest_copyctx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_digest_copyctx_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_digest_get_params_fn(OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_digest_get_params_fn * OSSL_FUNC_digest_get_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_digest_get_params_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_digest_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_digest_set_ctx_params_fn * OSSL_FUNC_digest_set_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_digest_set_ctx_params_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_digest_get_ctx_params_fn(void *, OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_digest_get_ctx_params_fn * OSSL_FUNC_digest_get_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_digest_get_ctx_params_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_gettable_params_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_digest_gettable_params_fn * OSSL_FUNC_digest_gettable_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_digest_gettable_params_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_settable_ctx_params_fn(void *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_digest_settable_ctx_params_fn * OSSL_FUNC_digest_settable_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_digest_settable_ctx_params_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_gettable_ctx_params_fn(void *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_digest_gettable_ctx_params_fn * OSSL_FUNC_digest_gettable_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_digest_gettable_ctx_params_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_digest_serialize_fn(void *, unsigned char *, size_t *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_digest_serialize_fn * OSSL_FUNC_digest_serialize(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_digest_serialize_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_digest_deserialize_fn(void *, const unsigned char *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_digest_deserialize_fn * OSSL_FUNC_digest_deserialize(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_digest_deserialize_fn *)opf->function;
}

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

c_proto int EVP_MD_get_type(const EVP_MD * md);

c_proto const OSSL_PROVIDER * EVP_MD_get0_provider(const EVP_MD * md);

c_proto int EVP_MD_CTX_get_size_ex(const EVP_MD_CTX * ctx);

c_proto void EVP_MD_CTX_set_pkey_ctx(EVP_MD_CTX * ctx, EVP_PKEY_CTX * pctx);

c_proto int EVP_MD_CTX_set_params(EVP_MD_CTX * ctx, const OSSL_PARAM * params);

c_proto int EVP_MD_CTX_get_params(EVP_MD_CTX * ctx, OSSL_PARAM * params);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto int EVP_MD_CTX_reset(EVP_MD_CTX * ctx);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_MD_CTX_copy_ex(EVP_MD_CTX * out, const EVP_MD_CTX * in);

c_proto void EVP_MD_CTX_set_flags(EVP_MD_CTX * ctx, int flags);

c_proto void EVP_MD_CTX_clear_flags(EVP_MD_CTX * ctx, int flags);

c_proto int EVP_MD_CTX_test_flags(const EVP_MD_CTX * ctx, int flags);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_proto int EVP_Digest(const void * data, size_t count, unsigned char * md, unsigned int * size, const EVP_MD * type, ENGINE * impl);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto int EVP_MD_up_ref(EVP_MD * md);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto int EVP_DigestSignInit(EVP_MD_CTX * ctx, EVP_PKEY_CTX * * pctx, const EVP_MD * type, ENGINE * e, EVP_PKEY * pkey);

c_proto int EVP_DigestSignUpdate(EVP_MD_CTX * ctx, const void * data, size_t dsize);

c_proto int EVP_DigestVerifyInit(EVP_MD_CTX * ctx, EVP_PKEY_CTX * * pctx, const EVP_MD * type, ENGINE * e, EVP_PKEY * pkey);

c_proto int EVP_DigestVerifyUpdate(EVP_MD_CTX * ctx, const void * data, size_t dsize);

c_proto int EVP_PKEY_CTX_set1_id(EVP_PKEY_CTX * ctx, const void * id, int len);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_new_from_pkey(OSSL_LIB_CTX * libctx, EVP_PKEY * pkey, const char * propquery);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_dup(const EVP_PKEY_CTX * ctx);

c_proto void EVP_PKEY_CTX_free(EVP_PKEY_CTX * ctx);

c_typedef_fn int EVP_PKEY_gen_cb(EVP_PKEY_CTX *);

c_global extern const char *const OSSL_DIGEST_PARAM_algid_absent;

c_global extern const char *const OSSL_DIGEST_PARAM_block_size;

c_global extern const char *const OSSL_DIGEST_PARAM_micalg;

c_global extern const char *const OSSL_DIGEST_PARAM_size;

c_global extern const char *const OSSL_DIGEST_PARAM_ssl3_ms;

c_global extern const char *const OSSL_DIGEST_PARAM_xof;

c_global extern const char *const OSSL_DIGEST_PARAM_xoflen;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ossl_provider_up_ref(OSSL_PROVIDER * prov);

c_proto void ossl_provider_free(OSSL_PROVIDER * prov);

c_proto void * ossl_provider_ctx(const OSSL_PROVIDER * prov);

c_proto char * ossl_algorithm_get1_first_name(const OSSL_ALGORITHM * algo);

c_enum memory_order {
  memory_order_relaxed = 0,
  memory_order_consume = 1,
  memory_order_acquire = 2,
  memory_order_release = 3,
  memory_order_acq_rel = 4,
  memory_order_seq_cst = 5
};

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fn static inline _Bool CRYPTO_UP_REF(CRYPTO_REF_COUNT * refcnt, int * ret) {
  *ret = __c11_atomic_fetch_add(&refcnt->val, 1, memory_order_relaxed) + 1;
  return 1;
}

c_fn static inline int CRYPTO_DOWN_REF(CRYPTO_REF_COUNT * refcnt, int * ret) {
  *ret = __c11_atomic_fetch_sub(&refcnt->val, 1, memory_order_release) - 1;
  if (*ret == 0)
    __c11_atomic_thread_fence(memory_order_acquire);
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int CRYPTO_NEW_REF(CRYPTO_REF_COUNT * refcnt, int n) {
  refcnt->val = n;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline void CRYPTO_FREE_REF(CRYPTO_REF_COUNT * refcnt) {
}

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

c_proto void evp_md_ctx_clear_digest(EVP_MD_CTX * ctx, int force, int keep_digest);

c_proto int evp_md_ctx_free_algctx(EVP_MD_CTX * ctx);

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

c_proto void * evp_generic_fetch(OSSL_LIB_CTX * ctx, int operation_id, const char * name, const char * properties, void * (*new_method)(int, const OSSL_ALGORITHM *, OSSL_PROVIDER *, int), int (*up_ref_method)(void *), void (*free_method)(void *));

c_proto void * evp_generic_fetch_from_prov(OSSL_PROVIDER * prov, int operation_id, const char * name, const char * properties, void * (*new_method)(int, const OSSL_ALGORITHM *, OSSL_PROVIDER *, int), int (*up_ref_method)(void *), void (*free_method)(void *));

c_proto void evp_generic_do_all(OSSL_LIB_CTX * libctx, int operation_id, void (*user_fn)(void *, void *), void * user_arg, void * (*new_method)(int, const OSSL_ALGORITHM *, OSSL_PROVIDER *, int), int (*up_ref_method)(void *), void (*free_method)(void *));

c_proto EVP_MD * evp_md_new(void);

c_proto int evp_do_md_getparams(const EVP_MD * md, OSSL_PARAM * params);

c_proto int evp_names_do_all(OSSL_PROVIDER * prov, int number, void (*fn)(const char *, void *), void * data);

c_struct EVP_MD_do_all_provided_thunk {
  void (*fn)(EVP_MD *, void *);
  void * arg;
};

c_pp "__attribute__((unused))"
c_fn static inline void EVP_MD_do_all_provided_thunk(void * method, void * arg) {
  struct EVP_MD_do_all_provided_thunk * t = arg;
  (*t->fn)((EVP_MD *)method, t->arg);
}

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

c_proto static void evp_md_free(void * m);

c_fn void evp_md_ctx_clear_digest(EVP_MD_CTX * ctx, int force, int keep_fetched) {
  if (ctx->algctx != ((void *)0)) {
    if (ctx->digest != ((void *)0) && ctx->digest->freectx != ((void *)0))
      ctx->digest->freectx(ctx->algctx);
    ctx->algctx = ((void *)0);
    EVP_MD_CTX_set_flags(ctx, 2);
  }
  if (force)
    ctx->digest = ((void *)0);
  if (!keep_fetched) {
    EVP_MD_free(ctx->fetched_digest);
    ctx->fetched_digest = ((void *)0);
    ctx->reqdigest = ((void *)0);
  }
}

c_fn static int evp_md_ctx_reset_ex(EVP_MD_CTX * ctx, int keep_fetched) {
  if (ctx == ((void *)0))
    return 1;
  if (!EVP_MD_CTX_test_flags(ctx, 1024)) {
    EVP_PKEY_CTX_free(ctx->pctx);
    ctx->pctx = ((void *)0);
  }
  evp_md_ctx_clear_digest(ctx, 0, keep_fetched);
  if (!keep_fetched)
    OPENSSL_cleanse(ctx, (sizeof((*ctx))));
  return 1;
}

c_fn int EVP_MD_CTX_reset(EVP_MD_CTX * ctx) {
  return evp_md_ctx_reset_ex(ctx, 0);
}

c_fn EVP_MD_CTX * evp_md_ctx_new_ex(EVP_PKEY * pkey, const ASN1_OCTET_STRING * id, OSSL_LIB_CTX * libctx, const char * propq) {
  EVP_MD_CTX * ctx;
  EVP_PKEY_CTX * pctx = ((void *)0);
  if ((ctx = EVP_MD_CTX_new()) == ((void *)0) || (pctx = EVP_PKEY_CTX_new_from_pkey(libctx, pkey, propq)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 90, __func__), ERR_set_error)((13), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (id != ((void *)0) && EVP_PKEY_CTX_set1_id(pctx, id->data, id->length) <= 0)
    goto err;
  EVP_MD_CTX_set_pkey_ctx(ctx, pctx);
  return ctx;
  err:
  EVP_PKEY_CTX_free(pctx);
  EVP_MD_CTX_free(ctx);
  return ((void *)0);
}

c_fn EVP_MD_CTX * EVP_MD_CTX_new(void) {
  return CRYPTO_zalloc((sizeof(EVP_MD_CTX)), "crypto/evp/digest.c", 109);
}

c_fn void EVP_MD_CTX_free(EVP_MD_CTX * ctx) {
  if (ctx == ((void *)0))
    return;
  EVP_MD_CTX_reset(ctx);
  CRYPTO_free(ctx, "crypto/evp/digest.c", 118);
}

c_fn int evp_md_ctx_free_algctx(EVP_MD_CTX * ctx) {
  if (ctx->algctx != ((void *)0)) {
    if (!__builtin_expect(!!((ctx->digest != ((void *)0)) != 0), 1)) {
      (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 125, __func__), ERR_set_error)((6), (134), ((void *)0));
      return 0;
    }
    if (ctx->digest->freectx != ((void *)0))
      ctx->digest->freectx(ctx->algctx);
    ctx->algctx = ((void *)0);
  }
  return 1;
}

c_fn static int evp_md_init_internal(EVP_MD_CTX * ctx, const EVP_MD * type, const OSSL_PARAM * params) {
  if (ctx->pctx != ((void *)0) && (((ctx->pctx)->operation & ((1 << 4) | (1 << 14) | (1 << 5) | (1 << 15) | (1 << 6) | (1 << 7) | (1 << 8))) != 0) && ctx->pctx->op.sig.algctx != ((void *)0)) {
    if (ctx->pctx->operation == (1 << 7))
      return EVP_DigestSignInit(ctx, ((void *)0), type, ((void *)0), ((void *)0));
    if (ctx->pctx->operation == (1 << 8))
      return EVP_DigestVerifyInit(ctx, ((void *)0), type, ((void *)0), ((void *)0));
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 152, __func__), ERR_set_error)((6), (189), ((void *)0));
    return 0;
  }
  EVP_MD_CTX_clear_flags(ctx, 2 | 2048);
  if (type != ((void *)0)) {
    ctx->reqdigest = type;
  } else {
    if (__builtin_expect(!!(ctx->digest == ((void *)0)), 0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 163, __func__), ERR_set_error)((6), (139), ((void *)0));
      return 0;
    }
    type = ctx->digest;
  }
  if (__builtin_expect(!!(ctx->digest == type), 1)) {
    if (__builtin_expect(!!(!__builtin_expect(!!((type->prov != ((void *)0)) != 0), 1)), 0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 171, __func__), ERR_set_error)((6), (134), ((void *)0));
      return 0;
    }
  } else {
    if (!evp_md_ctx_free_algctx(ctx))
      return 0;
  }
  if (__builtin_expect(!!(type->prov == ((void *)0)), 0)) {
    EVP_MD * provmd = EVP_MD_fetch(((void *)0), type->type != 0 ? OBJ_nid2sn(type->type) : "NULL", "");
    if (provmd == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 192, __func__), ERR_set_error)((6), (134), ((void *)0));
      return 0;
    }
    type = provmd;
    EVP_MD_free(ctx->fetched_digest);
    ctx->fetched_digest = provmd;
  }
  if (__builtin_expect(!!(type->prov != ((void *)0) && ctx->fetched_digest != type), 0)) {
    if (__builtin_expect(!!(!EVP_MD_up_ref((EVP_MD *)type)), 0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 203, __func__), ERR_set_error)((6), (134), ((void *)0));
      return 0;
    }
    EVP_MD_free(ctx->fetched_digest);
    ctx->fetched_digest = (EVP_MD *)type;
  }
  ctx->digest = type;
  if (ctx->algctx == ((void *)0)) {
    ctx->algctx = ctx->digest->newctx(ossl_provider_ctx(type->prov));
    if (ctx->algctx == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 213, __func__), ERR_set_error)((6), (134), ((void *)0));
      return 0;
    }
  }
  if (ctx->digest->dinit == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 219, __func__), ERR_set_error)((6), (134), ((void *)0));
    return 0;
  }
  return ctx->digest->dinit(ctx->algctx, params);
}

c_fn int EVP_DigestInit_ex2(EVP_MD_CTX * ctx, const EVP_MD * type, const OSSL_PARAM * params) {
  return evp_md_init_internal(ctx, type, params);
}

c_fn int EVP_DigestInit(EVP_MD_CTX * ctx, const EVP_MD * type) {
  EVP_MD_CTX_reset(ctx);
  return evp_md_init_internal(ctx, type, ((void *)0));
}

c_fn int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl) {
  if (!__builtin_expect(!!((impl == ((void *)0)) != 0), 1))
    return 0;
  return evp_md_init_internal(ctx, type, ((void *)0));
}

c_fn int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * data, size_t count) {
  if (__builtin_expect(!!(count == 0), 0))
    return 1;
  if (__builtin_expect(!!((ctx->flags & 2048) != 0), 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 251, __func__), ERR_set_error)((6), (189), ((void *)0));
    return 0;
  }
  if (__builtin_expect(!!(ctx->pctx != ((void *)0)), 0) && (((ctx->pctx)->operation & ((1 << 4) | (1 << 14) | (1 << 5) | (1 << 15) | (1 << 6) | (1 << 7) | (1 << 8))) != 0) && ctx->pctx->op.sig.algctx != ((void *)0)) {
    if (ctx->pctx->operation == (1 << 7))
      return EVP_DigestSignUpdate(ctx, data, count);
    if (ctx->pctx->operation == (1 << 8))
      return EVP_DigestVerifyUpdate(ctx, data, count);
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 272, __func__), ERR_set_error)((6), (189), ((void *)0));
    return 0;
  }
  if (ctx->digest == ((void *)0) || ctx->digest->prov == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 277, __func__), ERR_set_error)((6), (189), ((void *)0));
    return 0;
  }
  if (__builtin_expect(!!(ctx->digest->dupdate == ((void *)0)), 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 282, __func__), ERR_set_error)((6), (189), ((void *)0));
    return 0;
  }
  return ctx->digest->dupdate(ctx->algctx, data, count);
}

c_fn int EVP_DigestFinal(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * size) {
  int ret;
  ret = EVP_DigestFinal_ex(ctx, md, size);
  EVP_MD_CTX_reset(ctx);
  return ret;
}

c_fn int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * isize) {
  int ret;
  int sz;
  size_t size = 0;
  size_t mdsize = 0;
  if (__builtin_expect(!!(ctx->digest == ((void *)0)), 0))
    return 0;
  sz = EVP_MD_CTX_get_size_ex(ctx);
  if (__builtin_expect(!!(sz < 0), 0))
    return 0;
  mdsize = sz;
  if (__builtin_expect(!!(ctx->digest->prov == ((void *)0)), 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 312, __func__), ERR_set_error)((6), (188), ((void *)0));
    return 0;
  }
  if (__builtin_expect(!!(ctx->digest->dfinal == ((void *)0)), 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 317, __func__), ERR_set_error)((6), (188), ((void *)0));
    return 0;
  }
  if (__builtin_expect(!!((ctx->flags & 2048) != 0), 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 322, __func__), ERR_set_error)((6), (188), ((void *)0));
    return 0;
  }
  ret = ctx->digest->dfinal(ctx->algctx, md, &size, mdsize);
  ctx->flags |= 2048;
  if (isize != ((void *)0)) {
    if (__builtin_expect(!!(size <= (2147483647 * 2U + 1U)), 1)) {
      *isize = (unsigned int)size;
    } else {
      (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 334, __func__), ERR_set_error)((6), (188), ((void *)0));
      ret = 0;
    }
  }
  return ret;
}

c_fn int EVP_DigestFinalXOF(EVP_MD_CTX * ctx, unsigned char * md, size_t size) {
  int ret = 0;
  OSSL_PARAM params[2];
  size_t i = 0;
  if (__builtin_expect(!!(ctx->digest == ((void *)0)), 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 350, __func__), ERR_set_error)((6), (218), ((void *)0));
    return 0;
  }
  if (__builtin_expect(!!(ctx->digest->prov == ((void *)0)), 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 355, __func__), ERR_set_error)((6), (188), ((void *)0));
    return 0;
  }
  if (__builtin_expect(!!(ctx->digest->dfinal == ((void *)0)), 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 360, __func__), ERR_set_error)((6), (188), ((void *)0));
    return 0;
  }
  if (__builtin_expect(!!((ctx->flags & 2048) != 0), 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 365, __func__), ERR_set_error)((6), (188), ((void *)0));
    return 0;
  }
  params[i++] = OSSL_PARAM_construct_size_t(OSSL_DIGEST_PARAM_xoflen, &size);
  params[i++] = OSSL_PARAM_construct_end();
  if (__builtin_expect(!!(EVP_MD_CTX_set_params(ctx, params) >= 0), 1))
    ret = ctx->digest->dfinal(ctx->algctx, md, &size, size);
  ctx->flags |= 2048;
  return ret;
}

c_fn int EVP_DigestSqueeze(EVP_MD_CTX * ctx, unsigned char * md, size_t size) {
  if (ctx->digest == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 389, __func__), ERR_set_error)((6), (218), ((void *)0));
    return 0;
  }
  if (ctx->digest->prov == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 394, __func__), ERR_set_error)((6), (148), ((void *)0));
    return 0;
  }
  if (ctx->digest->dsqueeze == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 399, __func__), ERR_set_error)((6), (144), ((void *)0));
    return 0;
  }
  return ctx->digest->dsqueeze(ctx->algctx, md, &size, size);
}

c_fn int EVP_MD_CTX_serialize(EVP_MD_CTX * ctx, unsigned char * out, size_t * outlen) {
  if (ctx->digest == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 409, __func__), ERR_set_error)((6), (218), ((void *)0));
    return 0;
  }
  if (ctx->digest->prov == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 414, __func__), ERR_set_error)((6), (148), ((void *)0));
    return 0;
  }
  if (ctx->digest->serialize == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 419, __func__), ERR_set_error)((6), (144), ((void *)0));
    return 0;
  }
  if (__builtin_expect(!!((ctx->flags & 2048) != 0), 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 424, __func__), ERR_set_error)((6), (239), ((void *)0));
    return 0;
  }
  return ctx->digest->serialize(ctx->algctx, out, outlen);
}

c_fn int EVP_MD_CTX_deserialize(EVP_MD_CTX * ctx, const unsigned char * in, size_t inlen) {
  if (ctx->digest == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 435, __func__), ERR_set_error)((6), (218), ((void *)0));
    return 0;
  }
  if (ctx->digest->prov == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 440, __func__), ERR_set_error)((6), (148), ((void *)0));
    return 0;
  }
  if (ctx->digest->deserialize == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 445, __func__), ERR_set_error)((6), (144), ((void *)0));
    return 0;
  }
  if (__builtin_expect(!!((ctx->flags & 2048) != 0), 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 450, __func__), ERR_set_error)((6), (239), ((void *)0));
    return 0;
  }
  return ctx->digest->deserialize(ctx->algctx, in, inlen);
}

c_fn EVP_MD_CTX * EVP_MD_CTX_dup(const EVP_MD_CTX * in) {
  EVP_MD_CTX * out = EVP_MD_CTX_new();
  if (out != ((void *)0) && !EVP_MD_CTX_copy_ex(out, in)) {
    EVP_MD_CTX_free(out);
    out = ((void *)0);
  }
  return out;
}

c_fn int EVP_MD_CTX_copy(EVP_MD_CTX * out, const EVP_MD_CTX * in) {
  EVP_MD_CTX_reset(out);
  return EVP_MD_CTX_copy_ex(out, in);
}

c_fn int EVP_MD_CTX_copy_ex(EVP_MD_CTX * out, const EVP_MD_CTX * in) {
  int digest_change = 0;
  if (in == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 479, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (in->digest == ((void *)0)) {
    EVP_MD_CTX_reset(out);
    if (out->fetched_digest != ((void *)0))
      EVP_MD_free(out->fetched_digest);
    *out = *in;
    goto clone_pkey;
  }
  if (in->digest->prov == ((void *)0) || in->digest->dupctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 493, __func__), ERR_set_error)((6), (190), ((void *)0));
    return 0;
  }
  if (out->digest == in->digest && in->digest->copyctx != ((void *)0) && out->algctx != ((void *)0) && in->algctx != ((void *)0)) {
    in->digest->copyctx(out->algctx, in->algctx);
    EVP_PKEY_CTX_free(out->pctx);
    out->pctx = ((void *)0);
    out->flags = in->flags;
  } else {
    evp_md_ctx_reset_ex(out, 1);
    digest_change = (out->fetched_digest != in->fetched_digest);
    if (digest_change && in->fetched_digest != ((void *)0) && !EVP_MD_up_ref(in->fetched_digest))
      return 0;
    if (digest_change && out->fetched_digest != ((void *)0))
      EVP_MD_free(out->fetched_digest);
    *out = *in;
    out->pctx = ((void *)0);
    out->algctx = ((void *)0);
    if (in->algctx != ((void *)0)) {
      out->algctx = in->digest->dupctx(in->algctx);
      if (out->algctx == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 523, __func__), ERR_set_error)((6), (190), ((void *)0));
        return 0;
      }
    }
  }
  clone_pkey:
  EVP_MD_CTX_clear_flags(out, 1024);
  if (in->pctx != ((void *)0)) {
    out->pctx = EVP_PKEY_CTX_dup(in->pctx);
    if (out->pctx == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 536, __func__), ERR_set_error)((6), (190), ((void *)0));
      EVP_MD_CTX_reset(out);
      return 0;
    }
  }
  return 1;
}

c_fn int EVP_Digest(const void * data, size_t count, unsigned char * md, unsigned int * size, const EVP_MD * type, ENGINE * impl) {
  EVP_MD_CTX * ctx;
  int ret;
  if (!__builtin_expect(!!((impl == ((void *)0)) != 0), 1))
    return 0;
  ctx = EVP_MD_CTX_new();
  if (ctx == ((void *)0))
    return 0;
  EVP_MD_CTX_set_flags(ctx, 1);
  ret = EVP_DigestInit_ex(ctx, type, ((void *)0)) && EVP_DigestUpdate(ctx, data, count) && EVP_DigestFinal_ex(ctx, md, size);
  EVP_MD_CTX_free(ctx);
  return ret;
}

c_fn int EVP_Q_digest(OSSL_LIB_CTX * libctx, const char * name, const char * propq, const void * data, size_t datalen, unsigned char * md, size_t * mdlen) {
  EVP_MD * digest = EVP_MD_fetch(libctx, name, propq);
  unsigned int temp = 0;
  int ret = 0;
  if (digest != ((void *)0)) {
    ret = EVP_Digest(data, datalen, md, &temp, digest, ((void *)0));
    EVP_MD_free(digest);
  }
  if (mdlen != ((void *)0))
    *mdlen = temp;
  return ret;
}

c_fn int EVP_MD_get_params(const EVP_MD * digest, OSSL_PARAM * params) {
  if (digest != ((void *)0) && digest->get_params != ((void *)0))
    return digest->get_params(params);
  return 0;
}

c_fn const OSSL_PARAM * EVP_MD_gettable_params(const EVP_MD * digest) {
  if (digest != ((void *)0) && digest->gettable_params != ((void *)0))
    return digest->gettable_params(ossl_provider_ctx(EVP_MD_get0_provider(digest)));
  return ((void *)0);
}

c_fn int EVP_MD_CTX_set_params(EVP_MD_CTX * ctx, const OSSL_PARAM * params) {
  EVP_PKEY_CTX * pctx = ctx->pctx;
  if (__builtin_expect(!!(pctx != ((void *)0)), 0) && (pctx->operation == (1 << 8) || pctx->operation == (1 << 7)) && pctx->op.sig.algctx != ((void *)0) && pctx->op.sig.signature->set_ctx_md_params != ((void *)0))
    return pctx->op.sig.signature->set_ctx_md_params(pctx->op.sig.algctx, params);
  if (__builtin_expect(!!(ctx->digest != ((void *)0) && ctx->digest->set_ctx_params != ((void *)0)), 1))
    return ctx->digest->set_ctx_params(ctx->algctx, params);
  return 0;
}

c_fn const OSSL_PARAM * EVP_MD_settable_ctx_params(const EVP_MD * md) {
  void * provctx;
  if (md != ((void *)0) && md->settable_ctx_params != ((void *)0)) {
    provctx = ossl_provider_ctx(EVP_MD_get0_provider(md));
    return md->settable_ctx_params(((void *)0), provctx);
  }
  return ((void *)0);
}

c_fn const OSSL_PARAM * EVP_MD_CTX_settable_params(EVP_MD_CTX * ctx) {
  EVP_PKEY_CTX * pctx;
  void * alg;
  if (ctx == ((void *)0))
    return ((void *)0);
  pctx = ctx->pctx;
  if (pctx != ((void *)0) && (pctx->operation == (1 << 8) || pctx->operation == (1 << 7)) && pctx->op.sig.algctx != ((void *)0) && pctx->op.sig.signature->settable_ctx_md_params != ((void *)0))
    return pctx->op.sig.signature->settable_ctx_md_params(pctx->op.sig.algctx);
  if (ctx->digest != ((void *)0) && ctx->digest->settable_ctx_params != ((void *)0)) {
    alg = ossl_provider_ctx(EVP_MD_get0_provider(ctx->digest));
    return ctx->digest->settable_ctx_params(ctx->algctx, alg);
  }
  return ((void *)0);
}

c_fn int EVP_MD_CTX_get_params(EVP_MD_CTX * ctx, OSSL_PARAM * params) {
  EVP_PKEY_CTX * pctx = ctx->pctx;
  if (pctx != ((void *)0) && (pctx->operation == (1 << 8) || pctx->operation == (1 << 7)) && pctx->op.sig.algctx != ((void *)0) && pctx->op.sig.signature->get_ctx_md_params != ((void *)0))
    return pctx->op.sig.signature->get_ctx_md_params(pctx->op.sig.algctx, params);
  if (ctx->digest != ((void *)0) && ctx->digest->get_ctx_params != ((void *)0))
    return ctx->digest->get_ctx_params(ctx->algctx, params);
  return 0;
}

c_fn const OSSL_PARAM * EVP_MD_gettable_ctx_params(const EVP_MD * md) {
  void * provctx;
  if (md != ((void *)0) && md->gettable_ctx_params != ((void *)0)) {
    provctx = ossl_provider_ctx(EVP_MD_get0_provider(md));
    return md->gettable_ctx_params(((void *)0), provctx);
  }
  return ((void *)0);
}

c_fn const OSSL_PARAM * EVP_MD_CTX_gettable_params(EVP_MD_CTX * ctx) {
  EVP_PKEY_CTX * pctx;
  void * provctx;
  if (__builtin_expect(!!(ctx == ((void *)0)), 0))
    return ((void *)0);
  pctx = ctx->pctx;
  if (__builtin_expect(!!(pctx != ((void *)0)), 0) && (pctx->operation == (1 << 8) || pctx->operation == (1 << 7)) && pctx->op.sig.signature != ((void *)0) && pctx->op.sig.signature->gettable_ctx_md_params != ((void *)0) && pctx->op.sig.algctx != ((void *)0))
    return pctx->op.sig.signature->gettable_ctx_md_params(pctx->op.sig.algctx);
  if (__builtin_expect(!!(ctx->digest != ((void *)0) && ctx->digest->gettable_ctx_params != ((void *)0)), 0)) {
    provctx = ossl_provider_ctx(EVP_MD_get0_provider(ctx->digest));
    return ctx->digest->gettable_ctx_params(ctx->algctx, provctx);
  }
  return ((void *)0);
}

c_fn int EVP_MD_CTX_ctrl(EVP_MD_CTX * ctx, int cmd, int p1, void * p2) {
  int ret = -1;
  int set_params = 1;
  size_t sz;
  OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 721, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ctx->digest != ((void *)0) && ctx->digest->prov == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 726, __func__), ERR_set_error)((6), (132), ((void *)0));
    return 0;
  }
  switch (cmd) {
  case 3:
    sz = (size_t)p1;
  params[0] = OSSL_PARAM_construct_size_t(OSSL_DIGEST_PARAM_xoflen, &sz);
  break;
  case 2:
    set_params = 0;
  params[0] = OSSL_PARAM_construct_utf8_string(OSSL_DIGEST_PARAM_micalg, p2, p1 ? p1 : 9999);
  break;
  case 29:
    params[0] = OSSL_PARAM_construct_octet_string(OSSL_DIGEST_PARAM_ssl3_ms, p2, p1);
  break;
  default:
    goto conclude;
  }
  if (set_params)
    ret = EVP_MD_CTX_set_params(ctx, params);
  else
    ret = EVP_MD_CTX_get_params(ctx, params);
  conclude:
  if (ret <= 0)
    return 0;
  return ret;
}

c_fn EVP_MD * evp_md_new(void) {
  EVP_MD * md = CRYPTO_zalloc((sizeof((*md))), "crypto/evp/digest.c", 761);
  if (md != ((void *)0) && !CRYPTO_NEW_REF(&md->refcnt, 1)) {
    CRYPTO_free(md, "crypto/evp/digest.c", 764);
    return ((void *)0);
  }
  return md;
}

c_fn static void set_legacy_nid(const char * name, void * vlegacy_nid) {
  int nid;
  int * legacy_nid = vlegacy_nid;
  const void * legacy_method = OBJ_NAME_get(name, 1);
  if (*legacy_nid == -1)
    return;
  if (legacy_method == ((void *)0))
    return;
  nid = EVP_MD_get_type(legacy_method);
  if (*legacy_nid != 0 && *legacy_nid != nid) {
    *legacy_nid = -1;
    return;
  }
  *legacy_nid = nid;
}

c_fn static int evp_md_cache_constants(EVP_MD * md) {
  int ok;
  int xof = 0;
  int algid_absent = 0;
  size_t blksz = 0;
  size_t mdsize = 0;
  OSSL_PARAM params[5];
  params[0] = OSSL_PARAM_construct_size_t(OSSL_DIGEST_PARAM_block_size, &blksz);
  params[1] = OSSL_PARAM_construct_size_t(OSSL_DIGEST_PARAM_size, &mdsize);
  params[2] = OSSL_PARAM_construct_int(OSSL_DIGEST_PARAM_xof, &xof);
  params[3] = OSSL_PARAM_construct_int(OSSL_DIGEST_PARAM_algid_absent, &algid_absent);
  params[4] = OSSL_PARAM_construct_end();
  ok = evp_do_md_getparams(md, params) > 0;
  if ((mdsize > 64) || (blksz > 2147483647))
    ok = 0;
  if (ok) {
    md->block_size = (int)blksz;
    md->md_size = (int)mdsize;
    if (xof)
      md->flags |= 2;
    if (algid_absent)
      md->flags |= 8;
  }
  return ok;
}

c_fn static void * evp_md_from_algorithm(int name_id, const OSSL_ALGORITHM * algodef, OSSL_PROVIDER * prov, int no_store) {
  const OSSL_DISPATCH * fns = algodef->implementation;
  EVP_MD * md = ((void *)0);
  int fncnt = 0;
  if ((md = evp_md_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 843, __func__), ERR_set_error)((6), ((6 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if (no_store != 0)
    md->flags |= 2048;
  md->type = 0;
  if (!evp_names_do_all(prov, name_id, set_legacy_nid, &md->type) || md->type == -1) {
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 854, __func__), ERR_set_error)((6), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  md->name_id = name_id;
  if ((md->type_name = ossl_algorithm_get1_first_name(algodef)) == ((void *)0))
    goto err;
  md->description = algodef->algorithm_description;
  for (; fns->function_id != 0; fns++) {
    switch (fns->function_id) {
    case 1:
      if (md->newctx == ((void *)0)) {
        md->newctx = OSSL_FUNC_digest_newctx(fns);
        fncnt++;
      }
    break;
    case 2:
      if (md->dinit == ((void *)0)) {
        md->dinit = OSSL_FUNC_digest_init(fns);
        fncnt++;
      }
    break;
    case 3:
      if (md->dupdate == ((void *)0)) {
        md->dupdate = OSSL_FUNC_digest_update(fns);
        fncnt++;
      }
    break;
    case 4:
      if (md->dfinal == ((void *)0)) {
        md->dfinal = OSSL_FUNC_digest_final(fns);
        fncnt++;
      }
    break;
    case 14:
      if (md->dsqueeze == ((void *)0)) {
        md->dsqueeze = OSSL_FUNC_digest_squeeze(fns);
        fncnt++;
      }
    break;
    case 5:
      if (md->digest == ((void *)0))
        md->digest = OSSL_FUNC_digest_digest(fns);
    break;
    case 6:
      if (md->freectx == ((void *)0)) {
        md->freectx = OSSL_FUNC_digest_freectx(fns);
        fncnt++;
      }
    break;
    case 7:
      if (md->dupctx == ((void *)0))
        md->dupctx = OSSL_FUNC_digest_dupctx(fns);
    break;
    case 8:
      if (md->get_params == ((void *)0))
        md->get_params = OSSL_FUNC_digest_get_params(fns);
    break;
    case 9:
      if (md->set_ctx_params == ((void *)0))
        md->set_ctx_params = OSSL_FUNC_digest_set_ctx_params(fns);
    break;
    case 10:
      if (md->get_ctx_params == ((void *)0))
        md->get_ctx_params = OSSL_FUNC_digest_get_ctx_params(fns);
    break;
    case 11:
      if (md->gettable_params == ((void *)0))
        md->gettable_params = OSSL_FUNC_digest_gettable_params(fns);
    break;
    case 12:
      if (md->settable_ctx_params == ((void *)0))
        md->settable_ctx_params = OSSL_FUNC_digest_settable_ctx_params(fns);
    break;
    case 13:
      if (md->gettable_ctx_params == ((void *)0))
        md->gettable_ctx_params = OSSL_FUNC_digest_gettable_ctx_params(fns);
    break;
    case 15:
      if (md->copyctx == ((void *)0))
        md->copyctx = OSSL_FUNC_digest_copyctx(fns);
    break;
    case 16:
      if (md->serialize == ((void *)0))
        md->serialize = OSSL_FUNC_digest_serialize(fns);
    break;
    case 17:
      if (md->deserialize == ((void *)0))
        md->deserialize = OSSL_FUNC_digest_deserialize(fns);
    break;
    }
  }
  if ((fncnt != 0 && fncnt != 5 && fncnt != 6) || (fncnt == 0 && md->digest == ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 958, __func__), ERR_set_error)((6), (193), ((void *)0));
    goto err;
  }
  if (prov != ((void *)0) && !ossl_provider_up_ref(prov))
    goto err;
  md->prov = prov;
  if (!evp_md_cache_constants(md)) {
    (ERR_new(), ERR_set_debug("crypto/evp/digest.c", 967, __func__), ERR_set_error)((6), (225), ((void *)0));
    goto err;
  }
  return md;
  err:
  evp_md_free(md);
  return ((void *)0);
}

c_fn static int evp_md_up_ref(void * m) {
  EVP_MD * md = (EVP_MD *)m;
  int ref = 0;
  if (md->origin == 0)
    return CRYPTO_UP_REF(&md->refcnt, &ref);
  return 1;
}

c_fn static void evp_md_free(void * m) {
  EVP_MD * md = (EVP_MD *)m;
  int i;
  if (md == ((void *)0) || md->origin != 0)
    return;
  CRYPTO_DOWN_REF(&md->refcnt, &i);
  if (i > 0)
    return;
  CRYPTO_free(md->type_name, "crypto/evp/digest.c", 1000);
  ossl_provider_free(md->prov);
  CRYPTO_FREE_REF(&md->refcnt);
  CRYPTO_free(md, "crypto/evp/digest.c", 1003);
}

c_fn EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties) {
  EVP_MD * md = evp_generic_fetch(ctx, 1, algorithm, properties, evp_md_from_algorithm, evp_md_up_ref, evp_md_free);
  return md;
}

c_fn int EVP_MD_up_ref(EVP_MD * md) {
  if (md->flags & 2048)
    return evp_md_up_ref(md);
  return 1;
}

c_fn void EVP_MD_free(EVP_MD * md) {
  if (md != ((void *)0) && (md->flags & 2048))
    evp_md_free(md);
  return;
}

c_fn void EVP_MD_do_all_provided(OSSL_LIB_CTX * libctx, void (*fn)(EVP_MD *, void *), void * arg) {
  struct EVP_MD_do_all_provided_thunk t;
  t.fn = fn;
  t.arg = arg;
  evp_generic_do_all(libctx, 1, EVP_MD_do_all_provided_thunk, &t, evp_md_from_algorithm, evp_md_up_ref, evp_md_free);
}

c_fn EVP_MD * evp_digest_fetch_from_prov(OSSL_PROVIDER * prov, const char * algorithm, const char * properties) {
  return evp_generic_fetch_from_prov(prov, 1, algorithm, properties, evp_md_from_algorithm, evp_md_up_ref, evp_md_free);
}

c_typedef struct {
  int md_nid;
  int hmac_nid;
} ossl_hmacmd_pair;

c_global static const ossl_hmacmd_pair ossl_hmacmd_pairs[15] = {
  { 64, 163 }, { 4, 797 }, { 675, 798 }, { 672, 799 }, { 673, 800 }, { 674, 801 }, { 809, 810 }, { 982, 988 },
  { 983, 989 }, { 1096, 1102 }, { 1097, 1103 }, { 1098, 1104 }, { 1099, 1105 }, { 1094, 1193 }, { 1095, 1194 }
};

c_fn int ossl_hmac2mdnid(int hmac_nid) {
  int md_nid = 0;
  size_t i;
  for (i = 0; i < ((sizeof((ossl_hmacmd_pairs))) / (sizeof(((ossl_hmacmd_pairs)[0])))); i++) {
    if (ossl_hmacmd_pairs[i].hmac_nid == hmac_nid) {
      md_nid = ossl_hmacmd_pairs[i].md_nid;
      break;
    }
  }
  return md_nid;
}

c_fn int ossl_md2hmacnid(int md_nid) {
  int hmac_nid = 0;
  size_t i;
  for (i = 0; i < ((sizeof((ossl_hmacmd_pairs))) / (sizeof(((ossl_hmacmd_pairs)[0])))); i++) {
    if (ossl_hmacmd_pairs[i].md_nid == md_nid) {
      hmac_nid = ossl_hmacmd_pairs[i].hmac_nid;
      break;
    }
  }
  return hmac_nid;
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.Digest
