import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.EvpFetch

open C99

c_tu_begin sourceTU "crypto/evp/evp_fetch.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_mac_st;

c_typedef struct evp_mac_st EVP_MAC;

c_fwd struct evp_keymgmt_st;

c_typedef struct evp_keymgmt_st EVP_KEYMGMT;

c_fwd struct evp_kdf_st;

c_typedef struct evp_kdf_st EVP_KDF;

c_fwd struct evp_rand_st;

c_typedef struct evp_rand_st EVP_RAND;

c_fwd struct evp_keyexch_st;

c_typedef struct evp_keyexch_st EVP_KEYEXCH;

c_fwd struct evp_signature_st;

c_typedef struct evp_signature_st EVP_SIGNATURE;

c_fwd struct evp_skeymgmt_st;

c_typedef struct evp_skeymgmt_st EVP_SKEYMGMT;

c_fwd struct evp_asym_cipher_st;

c_typedef struct evp_asym_cipher_st EVP_ASYM_CIPHER;

c_fwd struct evp_kem_st;

c_typedef struct evp_kem_st EVP_KEM;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_algorithm_st;

c_typedef struct ossl_algorithm_st OSSL_ALGORITHM;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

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

c_typedef_fn void * OSSL_FUNC_mac_newctx_fn(void *);

c_typedef_fn void * OSSL_FUNC_mac_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_mac_freectx_fn(void *);

c_typedef_fn int OSSL_FUNC_mac_init_fn(void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_mac_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_mac_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_mac_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_mac_gettable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_mac_settable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_mac_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_mac_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_mac_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_mac_init_skey_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn void OSSL_FUNC_skeymgmt_free_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_skeymgmt_imp_settable_params_fn(void *);

c_typedef_fn void * OSSL_FUNC_skeymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_skeymgmt_export_fn(void *, int, OSSL_CALLBACK *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_skeymgmt_gen_settable_params_fn(void *);

c_typedef_fn void * OSSL_FUNC_skeymgmt_generate_fn(void *, const OSSL_PARAM *);

c_typedef_fn const char * OSSL_FUNC_skeymgmt_get_key_id_fn(void *);

c_typedef_fn int OSSL_FUNC_skeymgmt_get_local_keyid_fn(void *, const unsigned char * *, size_t *);

c_typedef_fn int OSSL_FUNC_skeymgmt_get_algorithm_id_fn(void *, const unsigned char * *, size_t *, const unsigned char * *, size_t *);

c_typedef_fn void * OSSL_FUNC_kdf_newctx_fn(void *);

c_typedef_fn void * OSSL_FUNC_kdf_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_kdf_freectx_fn(void *);

c_typedef_fn void OSSL_FUNC_kdf_reset_fn(void *);

c_typedef_fn int OSSL_FUNC_kdf_derive_fn(void *, unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kdf_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kdf_gettable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kdf_settable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_kdf_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kdf_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kdf_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kdf_set_skey_fn(void *, void *, const char *);

c_typedef_fn void * OSSL_FUNC_kdf_derive_skey_fn(void *, const char *, void *, OSSL_FUNC_skeymgmt_import_fn *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kdf_derive_multi_fn(void *, const OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_kdf_get_skey_fn(void *, const char *, void *, OSSL_FUNC_skeymgmt_import_fn *);

c_typedef_fn int OSSL_FUNC_kdf_get_iv_fn(void *, const char *, const unsigned char * *, size_t *);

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

c_proto int EVP_CIPHER_up_ref(EVP_CIPHER * cipher);

c_proto int EVP_MD_up_ref(EVP_MD * md);

c_proto int EVP_MAC_up_ref(EVP_MAC * mac);

c_proto int EVP_RAND_up_ref(EVP_RAND * rand);

c_proto int EVP_KEYMGMT_up_ref(EVP_KEYMGMT * keymgmt);

c_proto int EVP_SKEYMGMT_up_ref(EVP_SKEYMGMT * keymgmt);

c_proto int EVP_SIGNATURE_up_ref(EVP_SIGNATURE * signature);

c_proto int EVP_ASYM_CIPHER_up_ref(EVP_ASYM_CIPHER * cipher);

c_proto int EVP_KEM_up_ref(EVP_KEM * wrap);

c_proto int EVP_KEYEXCH_up_ref(EVP_KEYEXCH * exchange);

c_proto int EVP_KDF_up_ref(EVP_KDF * kdf);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ossl_lib_ctx_is_global_default(OSSL_LIB_CTX * ctx);

c_proto void * ossl_lib_ctx_get_data(OSSL_LIB_CTX * arg0, int arg1);

c_proto const char * ossl_lib_ctx_get_descriptor(OSSL_LIB_CTX * libctx);

c_fwd struct ossl_method_store_st;

c_typedef struct ossl_method_store_st OSSL_METHOD_STORE;

c_fwd struct ossl_property_list_st;

c_typedef struct ossl_property_list_st OSSL_PROPERTY_LIST;

c_proto OSSL_PROPERTY_LIST * ossl_parse_query(OSSL_LIB_CTX * ctx, const char * s, int create_values);

c_proto int ossl_property_is_enabled(OSSL_LIB_CTX * ctx, const char * property_name, const OSSL_PROPERTY_LIST * prop_list);

c_proto void ossl_property_free(OSSL_PROPERTY_LIST * p);

c_proto OSSL_METHOD_STORE * ossl_method_store_new(OSSL_LIB_CTX * ctx);

c_proto void ossl_method_store_free(OSSL_METHOD_STORE * store);

c_proto int ossl_method_lock_store(OSSL_METHOD_STORE * store);

c_proto int ossl_method_unlock_store(OSSL_METHOD_STORE * store);

c_proto int ossl_method_store_add(OSSL_METHOD_STORE * store, const OSSL_PROVIDER * prov, int nid, const char * properties, void * method, int (*method_up_ref)(void *), void (*method_destruct)(void *));

c_proto void ossl_method_store_do_all(OSSL_METHOD_STORE * store, void (*fn)(int, void *, void *), void * fnarg);

c_proto int ossl_method_store_fetch(OSSL_METHOD_STORE * store, int nid, const char * prop_query, const OSSL_PROVIDER * * prov, void * * method);

c_proto int ossl_method_store_remove_all_provided(OSSL_METHOD_STORE * store, const OSSL_PROVIDER * prov);

c_proto OSSL_PROPERTY_LIST * * ossl_ctx_global_properties(OSSL_LIB_CTX * ctx, int loadconfig);

c_proto int ossl_method_store_cache_get(OSSL_METHOD_STORE * store, OSSL_PROVIDER * prov, int nid, const char * prop_query, void * * result);

c_proto int ossl_method_store_cache_set(OSSL_METHOD_STORE * store, OSSL_PROVIDER * prov, int nid, const char * prop_query, void * result, int (*method_up_ref)(void *), void (*method_destruct)(void *));

c_proto int ossl_method_store_cache_flush_all(OSSL_METHOD_STORE * store);

c_proto OSSL_PROPERTY_LIST * ossl_property_merge(const OSSL_PROPERTY_LIST * a, const OSSL_PROPERTY_LIST * b);

c_proto size_t ossl_property_list_to_string(OSSL_LIB_CTX * ctx, const OSSL_PROPERTY_LIST * list, char * buf, size_t bufsize);

c_proto int ossl_global_properties_no_mirrored(OSSL_LIB_CTX * libctx);

c_proto void ossl_global_properties_stop_mirroring(OSSL_LIB_CTX * libctx);

c_struct ossl_method_construct_method_st {
  void * (*get_tmp_store)(void *);
  int (*lock_store)(void *, void *);
  int (*unlock_store)(void *, void *);
  void * (*get)(void *, const OSSL_PROVIDER * *, void *);
  int (*put)(void *, void *, const OSSL_PROVIDER *, const char *, const char *, void *);
  void * (*construct)(const OSSL_ALGORITHM *, OSSL_PROVIDER *, void *, int);
  void (*destruct)(void *, void *);
};

c_typedef struct ossl_method_construct_method_st OSSL_METHOD_CONSTRUCT_METHOD;

c_proto void * ossl_method_construct(OSSL_LIB_CTX * ctx, int operation_id, OSSL_PROVIDER * * provider_rw, int force_cache, OSSL_METHOD_CONSTRUCT_METHOD * mcm, void * mcm_data);

c_proto int ossl_provider_default_props_update(OSSL_LIB_CTX * libctx, const char * props);

c_proto OSSL_LIB_CTX * ossl_provider_libctx(const OSSL_PROVIDER * prov);

c_fwd struct ossl_namemap_st;

c_typedef struct ossl_namemap_st OSSL_NAMEMAP;

c_proto OSSL_NAMEMAP * ossl_namemap_stored(OSSL_LIB_CTX * libctx);

c_proto int ossl_namemap_name2num(const OSSL_NAMEMAP * namemap, const char * name);

c_proto int ossl_namemap_name2num_n(const OSSL_NAMEMAP * namemap, const char * name, size_t name_len);

c_proto const char * ossl_namemap_num2name(const OSSL_NAMEMAP * namemap, int number, int idx);

c_proto int ossl_namemap_doall_names(const OSSL_NAMEMAP * namemap, int number, void (*fn)(const char *, void *), void * data);

c_proto int ossl_namemap_add_names(OSSL_NAMEMAP * namemap, int number, const char * names, const char separator);

c_proto int ossl_decoder_cache_flush(OSSL_LIB_CTX * libctx);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct evp_mac_st {
  OSSL_PROVIDER * prov;
  int name_id;
  int no_store;
  char * type_name;
  const char * description;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_mac_newctx_fn * newctx;
  OSSL_FUNC_mac_dupctx_fn * dupctx;
  OSSL_FUNC_mac_freectx_fn * freectx;
  OSSL_FUNC_mac_init_fn * init;
  OSSL_FUNC_mac_update_fn * update;
  OSSL_FUNC_mac_final_fn * final;
  OSSL_FUNC_mac_gettable_params_fn * gettable_params;
  OSSL_FUNC_mac_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_mac_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_mac_get_params_fn * get_params;
  OSSL_FUNC_mac_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_mac_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_mac_init_skey_fn * init_skey;
};

c_struct evp_kdf_st {
  OSSL_PROVIDER * prov;
  int name_id;
  int no_store;
  char * type_name;
  const char * description;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_kdf_newctx_fn * newctx;
  OSSL_FUNC_kdf_dupctx_fn * dupctx;
  OSSL_FUNC_kdf_freectx_fn * freectx;
  OSSL_FUNC_kdf_reset_fn * reset;
  OSSL_FUNC_kdf_derive_fn * derive;
  OSSL_FUNC_kdf_gettable_params_fn * gettable_params;
  OSSL_FUNC_kdf_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_kdf_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_kdf_get_params_fn * get_params;
  OSSL_FUNC_kdf_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_kdf_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_kdf_set_skey_fn * set_skey;
  OSSL_FUNC_kdf_derive_skey_fn * derive_skey;
  OSSL_FUNC_kdf_derive_multi_fn * derive_multi;
  OSSL_FUNC_kdf_get_skey_fn * get_skey;
  OSSL_FUNC_kdf_get_iv_fn * get_iv;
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

c_proto int evp_default_properties_enable_fips_int(OSSL_LIB_CTX * libctx, int enable, int loadconfig);

c_proto int evp_set_default_properties_int(OSSL_LIB_CTX * libctx, const char * propq, int loadconfig, int mirrored);

c_proto char * evp_get_global_properties_str(OSSL_LIB_CTX * libctx, int loadconfig);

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

c_struct evp_skeymgmt_st {
  int name_id;
  int no_store;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_skeymgmt_imp_settable_params_fn * imp_params;
  OSSL_FUNC_skeymgmt_import_fn * import;
  OSSL_FUNC_skeymgmt_export_fn * export;
  OSSL_FUNC_skeymgmt_gen_settable_params_fn * gen_params;
  OSSL_FUNC_skeymgmt_generate_fn * generate;
  OSSL_FUNC_skeymgmt_get_key_id_fn * get_key_id;
  OSSL_FUNC_skeymgmt_get_local_keyid_fn * get_local_keyid;
  OSSL_FUNC_skeymgmt_get_algorithm_id_fn * get_algorithm_id;
  OSSL_FUNC_skeymgmt_free_fn * free;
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

c_struct evp_method_data_st {
  OSSL_LIB_CTX * libctx;
  int operation_id;
  int name_id;
  const char * names;
  const char * propquery;
  OSSL_METHOD_STORE * tmp_store;
  unsigned int flag_construct_error_occurred : 1;
  void * (*method_from_algorithm)(int, const OSSL_ALGORITHM *, OSSL_PROVIDER *, int);
  int (*refcnt_up_method)(void *);
  void (*destruct_method)(void *);
};

c_fn static void * get_tmp_evp_method_store(void * data) {
  struct evp_method_data_st * methdata = data;
  if (methdata->tmp_store == ((void *)0)) {
    methdata->tmp_store = ossl_method_store_new(methdata->libctx);
    ((void)0);
  } else {
    ((void)0);
  }
  return methdata->tmp_store;
}

c_fn static void dealloc_tmp_evp_method_store(void * store) {
  ((void)0);
  if (store != ((void *)0))
    ossl_method_store_free(store);
}

c_fn static OSSL_METHOD_STORE * get_evp_method_store(OSSL_LIB_CTX * libctx) {
  return ossl_lib_ctx_get_data(libctx, 0);
}

c_fn static int reserve_evp_method_store(void * store, void * data) {
  struct evp_method_data_st * methdata = data;
  if (store == ((void *)0) && (store = get_evp_method_store(methdata->libctx)) == ((void *)0))
    return 0;
  return ossl_method_lock_store(store);
}

c_fn static int unreserve_evp_method_store(void * store, void * data) {
  struct evp_method_data_st * methdata = data;
  if (store == ((void *)0) && (store = get_evp_method_store(methdata->libctx)) == ((void *)0))
    return 0;
  return ossl_method_unlock_store(store);
}

c_fn static uint32_t evp_method_id(int name_id, unsigned int operation_id) {
  if (!__builtin_expect(!!((name_id > 0 && name_id <= ((1 << 23) - 1)) != 0), 1) || !__builtin_expect(!!((operation_id > 0 && operation_id <= ((1 << 8) - 1)) != 0), 1))
    return 0;
  return (((name_id << 8) & 2147483392) | (operation_id & 255));
}

c_fn static void * get_evp_method_from_store(void * store, const OSSL_PROVIDER * * prov, void * data) {
  struct evp_method_data_st * methdata = data;
  void * method = ((void *)0);
  int name_id;
  uint32_t meth_id;
  if ((name_id = methdata->name_id) == 0 && methdata->names != ((void *)0)) {
    OSSL_NAMEMAP * namemap = ossl_namemap_stored(methdata->libctx);
    const char * names = methdata->names;
    const char * q = strchr(names, ':');
    size_t l = (q == ((void *)0) ? strlen(names) : (size_t)(q - names));
    if (namemap == 0)
      return ((void *)0);
    name_id = ossl_namemap_name2num_n(namemap, names, l);
  }
  if (name_id == 0 || (meth_id = evp_method_id(name_id, methdata->operation_id)) == 0)
    return ((void *)0);
  if (store == ((void *)0) && (store = get_evp_method_store(methdata->libctx)) == ((void *)0))
    return ((void *)0);
  if (!ossl_method_store_fetch(store, meth_id, methdata->propquery, prov, &method))
    return ((void *)0);
  return method;
}

c_fn static int put_evp_method_in_store(void * store, void * method, const OSSL_PROVIDER * prov, const char * names, const char * propdef, void * data) {
  struct evp_method_data_st * methdata = data;
  OSSL_NAMEMAP * namemap;
  int name_id;
  uint32_t meth_id;
  size_t l = 0;
  if (names != ((void *)0)) {
    const char * q = strchr(names, ':');
    l = (q == ((void *)0) ? strlen(names) : (size_t)(q - names));
  }
  if ((namemap = ossl_namemap_stored(methdata->libctx)) == ((void *)0) || (name_id = ossl_namemap_name2num_n(namemap, names, l)) == 0 || (meth_id = evp_method_id(name_id, methdata->operation_id)) == 0)
    return 0;
  ((void)0);
  if (store == ((void *)0) && (store = get_evp_method_store(methdata->libctx)) == ((void *)0))
    return 0;
  ((void)0);
  return ossl_method_store_add(store, prov, meth_id, propdef, method, methdata->refcnt_up_method, methdata->destruct_method);
}

c_fn static void * construct_evp_method(const OSSL_ALGORITHM * algodef, OSSL_PROVIDER * prov, void * data, int no_store) {
  struct evp_method_data_st * methdata = data;
  OSSL_LIB_CTX * libctx = ossl_provider_libctx(prov);
  OSSL_NAMEMAP * namemap = ossl_namemap_stored(libctx);
  const char * names = algodef->algorithm_names;
  int name_id = ossl_namemap_add_names(namemap, 0, names, ':');
  void * method;
  if (name_id == 0)
    return ((void *)0);
  method = methdata->method_from_algorithm(name_id, algodef, prov, no_store);
  if (method == ((void *)0))
    methdata->flag_construct_error_occurred = 1;
  return method;
}

c_fn static void destruct_evp_method(void * method, void * data) {
  struct evp_method_data_st * methdata = data;
  methdata->destruct_method(method);
}

c_fn static void * inner_evp_generic_fetch(struct evp_method_data_st * methdata, OSSL_PROVIDER * prov, int operation_id, const char * name, const char * properties, void * (*new_method)(int, const OSSL_ALGORITHM *, OSSL_PROVIDER *, int), int (*up_ref_method)(void *), void (*free_method)(void *)) {
  OSSL_METHOD_STORE * store = get_evp_method_store(methdata->libctx);
  OSSL_NAMEMAP * namemap = ossl_namemap_stored(methdata->libctx);
  const char *const propq = properties != ((void *)0) ? properties : "";
  uint32_t meth_id = 0;
  void * method = ((void *)0);
  int unsupported;
  int name_id;
  int set_in_cache = 1;
  void * tmp_method;
  const OSSL_PROVIDER * tmp_prov = prov;
  if (store == ((void *)0) || namemap == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_fetch.c", 282, __func__), ERR_set_error)((6), ((262 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if (!__builtin_expect(!!((operation_id > 0) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_fetch.c", 291, __func__), ERR_set_error)((6), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  name_id = ossl_namemap_name2num(namemap, name);
  if (name_id != 0 && (meth_id = evp_method_id(name_id, operation_id)) == 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_fetch.c", 307, __func__), ERR_set_error)((6), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  unsupported = name_id == 0;
  if (meth_id == 0 || !ossl_method_store_cache_get(store, prov, meth_id, propq, &method)) {
    OSSL_METHOD_CONSTRUCT_METHOD mcm = { get_tmp_evp_method_store, reserve_evp_method_store, unreserve_evp_method_store, get_evp_method_from_store, put_evp_method_in_store, construct_evp_method, destruct_evp_method };
    methdata->operation_id = operation_id;
    methdata->name_id = name_id;
    methdata->names = name;
    methdata->propquery = propq;
    methdata->method_from_algorithm = new_method;
    methdata->refcnt_up_method = up_ref_method;
    methdata->destruct_method = free_method;
    methdata->flag_construct_error_occurred = 0;
    if ((method = ossl_method_construct(methdata->libctx, operation_id, &prov, 0, &mcm, methdata)) != ((void *)0)) {
      if (name_id == 0)
        name_id = ossl_namemap_name2num(namemap, name);
      if (name_id == 0) {
        (ERR_new(), ERR_set_debug("crypto/evp/evp_fetch.c", 356, __func__), ERR_set_error)(6, (269 | (2 << 18L)), "Algorithm %s cannot be found", name != ((void *)0) ? name : "<null>");
        method = ((void *)0);
      } else {
        meth_id = evp_method_id(name_id, operation_id);
        if (meth_id != 0) {
          if (!ossl_method_store_fetch(methdata->tmp_store, meth_id, propq, &tmp_prov, &tmp_method)) {
            set_in_cache = 1;
          } else {
            if (tmp_method == method) {
              set_in_cache = 0;
            } else {
              set_in_cache = 1;
            }
          }
        }
        if (set_in_cache == 1) {
          ossl_method_store_cache_set(store, prov, meth_id, propq, method, up_ref_method, free_method);
        } else {
          switch (operation_id) {
          case 1:
            EVP_MD_up_ref((EVP_MD *)method);
          break;
          case 2:
            EVP_CIPHER_up_ref((EVP_CIPHER *)method);
          break;
          case 3:
            EVP_MAC_up_ref((EVP_MAC *)method);
          break;
          case 4:
            EVP_KDF_up_ref((EVP_KDF *)method);
          break;
          case 5:
            EVP_RAND_up_ref((EVP_RAND *)method);
          break;
          case 10:
            EVP_KEYMGMT_up_ref((EVP_KEYMGMT *)method);
          break;
          case 11:
            EVP_KEYEXCH_up_ref((EVP_KEYEXCH *)method);
          break;
          case 12:
            EVP_SIGNATURE_up_ref((EVP_SIGNATURE *)method);
          break;
          case 13:
            EVP_ASYM_CIPHER_up_ref((EVP_ASYM_CIPHER *)method);
          break;
          case 14:
            EVP_KEM_up_ref((EVP_KEM *)method);
          break;
          case 15:
            EVP_SKEYMGMT_up_ref((EVP_SKEYMGMT *)method);
          break;
          default:
            break;
          }
        }
      }
    }
    unsupported = !methdata->flag_construct_error_occurred;
  }
  if ((name_id != 0 || name != ((void *)0)) && method == ((void *)0)) {
    int code = unsupported ? (268 | (2 << 18L)) : (269 | (2 << 18L));
    if (name == ((void *)0))
      name = ossl_namemap_num2name(namemap, name_id, 0);
    (ERR_new(), ERR_set_debug("crypto/evp/evp_fetch.c", 476, __func__), ERR_set_error)(6, code, "%s, Algorithm (%s : %d), Properties (%s)", ossl_lib_ctx_get_descriptor(methdata->libctx), name == ((void *)0) ? "<null>" : name, name_id, properties == ((void *)0) ? "<null>" : properties);
  } else {
    ((void)0);
  }
  return method;
}

c_fn void * evp_generic_fetch(OSSL_LIB_CTX * libctx, int operation_id, const char * name, const char * properties, void * (*new_method)(int, const OSSL_ALGORITHM *, OSSL_PROVIDER *, int), int (*up_ref_method)(void *), void (*free_method)(void *)) {
  struct evp_method_data_st methdata;
  void * method;
  methdata.libctx = libctx;
  methdata.tmp_store = ((void *)0);
  method = inner_evp_generic_fetch(&methdata, ((void *)0), operation_id, name, properties, new_method, up_ref_method, free_method);
  dealloc_tmp_evp_method_store(methdata.tmp_store);
  return method;
}

c_fn void * evp_generic_fetch_from_prov(OSSL_PROVIDER * prov, int operation_id, const char * name, const char * properties, void * (*new_method)(int, const OSSL_ALGORITHM *, OSSL_PROVIDER *, int), int (*up_ref_method)(void *), void (*free_method)(void *)) {
  struct evp_method_data_st methdata;
  void * method;
  methdata.libctx = ossl_provider_libctx(prov);
  methdata.tmp_store = ((void *)0);
  method = inner_evp_generic_fetch(&methdata, prov, operation_id, name, properties, new_method, up_ref_method, free_method);
  dealloc_tmp_evp_method_store(methdata.tmp_store);
  return method;
}

c_fn int evp_method_store_cache_flush(OSSL_LIB_CTX * libctx) {
  OSSL_METHOD_STORE * store = get_evp_method_store(libctx);
  if (store != ((void *)0))
    return ossl_method_store_cache_flush_all(store);
  return 1;
}

c_fn int evp_method_store_remove_all_provided(const OSSL_PROVIDER * prov) {
  OSSL_LIB_CTX * libctx = ossl_provider_libctx(prov);
  OSSL_METHOD_STORE * store = get_evp_method_store(libctx);
  if (store != ((void *)0))
    return ossl_method_store_remove_all_provided(store, prov);
  return 1;
}

c_fn static int evp_set_parsed_default_properties(OSSL_LIB_CTX * libctx, OSSL_PROPERTY_LIST * def_prop, int loadconfig, int mirrored) {
  OSSL_METHOD_STORE * store = get_evp_method_store(libctx);
  OSSL_PROPERTY_LIST * * plp = ossl_ctx_global_properties(libctx, loadconfig);
  if (plp != ((void *)0) && store != ((void *)0)) {
    int ret;
    char * propstr = ((void *)0);
    size_t strsz;
    if (mirrored) {
      if (ossl_global_properties_no_mirrored(libctx))
        return 0;
    } else {
      ossl_global_properties_stop_mirroring(libctx);
    }
    strsz = ossl_property_list_to_string(libctx, def_prop, ((void *)0), 0);
    if (strsz > 0)
      propstr = CRYPTO_malloc(strsz, "crypto/evp/evp_fetch.c", 583);
    if (propstr == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/evp_fetch.c", 585, __func__), ERR_set_error)((6), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    if (ossl_property_list_to_string(libctx, def_prop, propstr, strsz) == 0) {
      CRYPTO_free(propstr, "crypto/evp/evp_fetch.c", 591);
      (ERR_new(), ERR_set_debug("crypto/evp/evp_fetch.c", 592, __func__), ERR_set_error)((6), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    ossl_provider_default_props_update(libctx, propstr);
    CRYPTO_free(propstr, "crypto/evp/evp_fetch.c", 596);
    ossl_property_free(*plp);
    *plp = def_prop;
    ret = ossl_method_store_cache_flush_all(store);
    ossl_decoder_cache_flush(libctx);
    return ret;
  }
  (ERR_new(), ERR_set_debug("crypto/evp/evp_fetch.c", 607, __func__), ERR_set_error)((6), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  return 0;
}

c_fn int evp_set_default_properties_int(OSSL_LIB_CTX * libctx, const char * propq, int loadconfig, int mirrored) {
  OSSL_PROPERTY_LIST * pl = ((void *)0);
  if (propq != ((void *)0) && (pl = ossl_parse_query(libctx, propq, 1)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_fetch.c", 617, __func__), ERR_set_error)((6), (210), ((void *)0));
    return 0;
  }
  if (!evp_set_parsed_default_properties(libctx, pl, loadconfig, mirrored)) {
    ossl_property_free(pl);
    return 0;
  }
  return 1;
}

c_fn int EVP_set_default_properties(OSSL_LIB_CTX * libctx, const char * propq) {
  return evp_set_default_properties_int(libctx, propq, 1, 0);
}

c_fn static int evp_default_properties_merge(OSSL_LIB_CTX * libctx, const char * propq, int loadconfig) {
  OSSL_PROPERTY_LIST * * plp = ossl_ctx_global_properties(libctx, loadconfig);
  OSSL_PROPERTY_LIST * pl1;
  OSSL_PROPERTY_LIST * pl2;
  if (propq == ((void *)0))
    return 1;
  if (plp == ((void *)0) || *plp == ((void *)0))
    return evp_set_default_properties_int(libctx, propq, 0, 0);
  if ((pl1 = ossl_parse_query(libctx, propq, 1)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_fetch.c", 643, __func__), ERR_set_error)((6), (210), ((void *)0));
    return 0;
  }
  pl2 = ossl_property_merge(pl1, *plp);
  ossl_property_free(pl1);
  if (pl2 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_fetch.c", 649, __func__), ERR_set_error)((6), ((15 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (!evp_set_parsed_default_properties(libctx, pl2, 0, 0)) {
    ossl_property_free(pl2);
    return 0;
  }
  return 1;
}

c_fn static int evp_default_property_is_enabled(OSSL_LIB_CTX * libctx, const char * prop_name) {
  OSSL_PROPERTY_LIST * * plp = ossl_ctx_global_properties(libctx, 1);
  return plp != ((void *)0) && ossl_property_is_enabled(libctx, prop_name, *plp);
}

c_fn int EVP_default_properties_is_fips_enabled(OSSL_LIB_CTX * libctx) {
  return evp_default_property_is_enabled(libctx, "fips");
}

c_fn int evp_default_properties_enable_fips_int(OSSL_LIB_CTX * libctx, int enable, int loadconfig) {
  const char * query = (enable != 0) ? "fips=yes" : "-fips";
  return evp_default_properties_merge(libctx, query, loadconfig);
}

c_fn int EVP_default_properties_enable_fips(OSSL_LIB_CTX * libctx, int enable) {
  return evp_default_properties_enable_fips_int(libctx, enable, 1);
}

c_fn char * evp_get_global_properties_str(OSSL_LIB_CTX * libctx, int loadconfig) {
  OSSL_PROPERTY_LIST * * plp = ossl_ctx_global_properties(libctx, loadconfig);
  char * propstr = ((void *)0);
  size_t sz;
  if (plp == ((void *)0))
    return CRYPTO_strdup("", "crypto/evp/evp_fetch.c", 692);
  sz = ossl_property_list_to_string(libctx, *plp, ((void *)0), 0);
  if (sz == 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_fetch.c", 696, __func__), ERR_set_error)((6), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  propstr = CRYPTO_malloc(sz, "crypto/evp/evp_fetch.c", 700);
  if (propstr == ((void *)0))
    return ((void *)0);
  if (ossl_property_list_to_string(libctx, *plp, propstr, sz) == 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_fetch.c", 704, __func__), ERR_set_error)((6), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    CRYPTO_free(propstr, "crypto/evp/evp_fetch.c", 705);
    return ((void *)0);
  }
  return propstr;
}

c_fn char * EVP_get1_default_properties(OSSL_LIB_CTX * libctx) {
  return evp_get_global_properties_str(libctx, ossl_lib_ctx_is_global_default(libctx));
}

c_struct filter_data_st {
  int operation_id;
  void (*user_fn)(void *, void *);
  void * user_arg;
};

c_fn static void filter_on_operation_id(int id, void * method, void * arg) {
  struct filter_data_st * data = arg;
  if ((id & 255) == data->operation_id)
    data->user_fn(method, data->user_arg);
}

c_fn void evp_generic_do_all(OSSL_LIB_CTX * libctx, int operation_id, void (*user_fn)(void *, void *), void * user_arg, void * (*new_method)(int, const OSSL_ALGORITHM *, OSSL_PROVIDER *, int), int (*up_ref_method)(void *), void (*free_method)(void *)) {
  struct evp_method_data_st methdata;
  struct filter_data_st data;
  methdata.libctx = libctx;
  methdata.tmp_store = ((void *)0);
  (void)inner_evp_generic_fetch(&methdata, ((void *)0), operation_id, ((void *)0), ((void *)0), new_method, up_ref_method, free_method);
  data.operation_id = operation_id;
  data.user_fn = user_fn;
  data.user_arg = user_arg;
  if (methdata.tmp_store != ((void *)0))
    ossl_method_store_do_all(methdata.tmp_store, &filter_on_operation_id, &data);
  ossl_method_store_do_all(get_evp_method_store(libctx), &filter_on_operation_id, &data);
  dealloc_tmp_evp_method_store(methdata.tmp_store);
}

c_fn int evp_is_a(OSSL_PROVIDER * prov, int number, const char * legacy_name, const char * name) {
  OSSL_LIB_CTX * libctx = ossl_provider_libctx(prov);
  OSSL_NAMEMAP * namemap = ossl_namemap_stored(libctx);
  if (prov == ((void *)0))
    number = ossl_namemap_name2num(namemap, legacy_name);
  return ossl_namemap_name2num(namemap, name) == number;
}

c_fn int evp_names_do_all(OSSL_PROVIDER * prov, int number, void (*fn)(const char *, void *), void * data) {
  OSSL_LIB_CTX * libctx = ossl_provider_libctx(prov);
  OSSL_NAMEMAP * namemap = ossl_namemap_stored(libctx);
  return ossl_namemap_doall_names(namemap, number, fn, data);
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.EvpFetch
