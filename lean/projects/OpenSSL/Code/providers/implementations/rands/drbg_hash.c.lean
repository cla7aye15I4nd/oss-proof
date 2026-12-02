import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsRands.DrbgHash

open C99

c_tu_begin sourceTU "providers/implementations/rands/drbg_hash.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef long __time_t;

c_typedef __time_t time_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef __uint64_t uint64_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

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

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_core_handle_st;

c_typedef struct ossl_core_handle_st OSSL_CORE_HANDLE;

c_struct ossl_dispatch_st {
  int function_id;
  void (*function)(void);
};

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_typedef_fn int OSSL_INOUT_CALLBACK(const OSSL_PARAM *, OSSL_PARAM *, void *);

c_typedef void CRYPTO_RWLOCK;

c_proto int CRYPTO_THREAD_read_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_secure_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_secure_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_secure_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_set_utf8_string(OSSL_PARAM * p, const char * val);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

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

c_typedef_fn void * OSSL_FUNC_rand_newctx_fn(void *, void *, const OSSL_DISPATCH *);

c_typedef_fn void OSSL_FUNC_rand_freectx_fn(void *);

c_typedef_fn int OSSL_FUNC_rand_instantiate_fn(void *, unsigned int, int, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_rand_uninstantiate_fn(void *);

c_typedef_fn int OSSL_FUNC_rand_generate_fn(void *, unsigned char *, size_t, unsigned int, int, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_rand_reseed_fn(void *, int, const unsigned char *, size_t, const unsigned char *, size_t);

c_typedef_fn size_t OSSL_FUNC_rand_nonce_fn(void *, unsigned char *, unsigned int, size_t, size_t);

c_typedef_fn int OSSL_FUNC_rand_enable_locking_fn(void *);

c_typedef_fn int OSSL_FUNC_rand_lock_fn(void *);

c_typedef_fn void OSSL_FUNC_rand_unlock_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_rand_gettable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_rand_settable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_rand_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_rand_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_rand_verify_zeroization_fn(void *);

c_typedef_fn size_t OSSL_FUNC_rand_get_seed_fn(void *, unsigned char * *, int, size_t, size_t, int, const unsigned char *, size_t);

c_typedef_fn void OSSL_FUNC_rand_clear_seed_fn(void *, unsigned char *, size_t);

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

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestFinal(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_typedef_fn int EVP_PKEY_gen_cb(EVP_PKEY_CTX *);

c_proto int ossl_prov_is_running(void);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_typedef struct {
  const EVP_MD * md;
  EVP_MD * alloc_md;
} PROV_DIGEST;

c_proto int ossl_prov_digest_load(PROV_DIGEST * pd, const OSSL_PARAM * digest, const OSSL_PARAM * propq, OSSL_LIB_CTX * ctx);

c_proto void ossl_prov_digest_reset(PROV_DIGEST * pd);

c_proto const EVP_MD * ossl_prov_digest_md(const PROV_DIGEST * pd);

c_proto void ossl_prov_digest_set_md(PROV_DIGEST * pd, EVP_MD * md);

c_global extern const char *const OSSL_DRBG_PARAM_digest;

c_global extern const char *const OSSL_DRBG_PARAM_max_adinlen;

c_global extern const char *const OSSL_DRBG_PARAM_max_entropylen;

c_global extern const char *const OSSL_DRBG_PARAM_max_noncelen;

c_global extern const char *const OSSL_DRBG_PARAM_max_perslen;

c_global extern const char *const OSSL_DRBG_PARAM_min_entropylen;

c_global extern const char *const OSSL_DRBG_PARAM_min_noncelen;

c_global extern const char *const OSSL_DRBG_PARAM_properties;

c_global extern const char *const OSSL_DRBG_PARAM_reseed_counter;

c_global extern const char *const OSSL_DRBG_PARAM_reseed_requests;

c_global extern const char *const OSSL_DRBG_PARAM_reseed_time;

c_global extern const char *const OSSL_DRBG_PARAM_reseed_time_interval;

c_global extern const char *const OSSL_PROV_PARAM_core_prov_name;

c_global extern const char *const OSSL_RAND_PARAM_max_request;

c_global extern const char *const OSSL_RAND_PARAM_state;

c_global extern const char *const OSSL_RAND_PARAM_strength;

c_fwd struct ecx_key_st;

c_typedef struct ecx_key_st ECX_KEY;

c_fwd struct prov_drbg_st;

c_typedef struct prov_drbg_st PROV_DRBG;

c_struct prov_drbg_st {
  CRYPTO_RWLOCK * lock;
  PROV_CTX * provctx;
  int (*instantiate)(PROV_DRBG *, const unsigned char *, size_t, const unsigned char *, size_t, const unsigned char *, size_t);
  int (*uninstantiate)(PROV_DRBG *);
  int (*reseed)(PROV_DRBG *, const unsigned char *, size_t, const unsigned char *, size_t);
  int (*generate)(PROV_DRBG *, unsigned char *, size_t, const unsigned char *, size_t);
  void * parent;
  OSSL_FUNC_rand_enable_locking_fn * parent_enable_locking;
  OSSL_FUNC_rand_lock_fn * parent_lock;
  OSSL_FUNC_rand_unlock_fn * parent_unlock;
  OSSL_FUNC_rand_get_ctx_params_fn * parent_get_ctx_params;
  OSSL_FUNC_rand_nonce_fn * parent_nonce;
  OSSL_FUNC_rand_get_seed_fn * parent_get_seed;
  OSSL_FUNC_rand_clear_seed_fn * parent_clear_seed;
  int fork_id;
  unsigned short flags;
  unsigned int strength;
  size_t max_request;
  size_t min_entropylen;
  size_t max_entropylen;
  size_t min_noncelen;
  size_t max_noncelen;
  size_t max_perslen;
  size_t max_adinlen;
  unsigned int generate_counter;
  unsigned int reseed_interval;
  time_t reseed_time;
  time_t reseed_time_interval;
  _Atomic(unsigned int) reseed_counter;
  unsigned int reseed_next_counter;
  unsigned int parent_reseed_counter;
  size_t seedlen;
  int state;
  void * data;
  void * callback_arg;
  OSSL_INOUT_CALLBACK * get_entropy_fn;
  OSSL_CALLBACK * cleanup_entropy_fn;
  OSSL_INOUT_CALLBACK * get_nonce_fn;
  OSSL_CALLBACK * cleanup_nonce_fn;
};

c_proto PROV_DRBG * ossl_rand_drbg_new(void * provctx, void * parent, const OSSL_DISPATCH * parent_dispatch, int (*dnew)(PROV_DRBG *), void (*dfree)(void *), int (*instantiate)(PROV_DRBG *, const unsigned char *, size_t, const unsigned char *, size_t, const unsigned char *, size_t), int (*uninstantiate)(PROV_DRBG *), int (*reseed)(PROV_DRBG *, const unsigned char *, size_t, const unsigned char *, size_t), int (*generate)(PROV_DRBG *, unsigned char *, size_t, const unsigned char *, size_t));

c_proto void ossl_rand_drbg_free(PROV_DRBG * drbg);

c_proto int ossl_prov_drbg_instantiate(PROV_DRBG * drbg, unsigned int strength, int prediction_resistance, const unsigned char * pers, size_t perslen);

c_proto int ossl_prov_drbg_uninstantiate(PROV_DRBG * drbg);

c_proto int ossl_prov_drbg_reseed(PROV_DRBG * drbg, int prediction_resistance, const unsigned char * ent, size_t ent_len, const unsigned char * adin, size_t adinlen);

c_proto int ossl_prov_drbg_generate(PROV_DRBG * drbg, unsigned char * out, size_t outlen, unsigned int strength, int prediction_resistance, const unsigned char * adin, size_t adinlen);

c_proto size_t ossl_drbg_get_seed(void * arg0, unsigned char * * arg1, int arg2, size_t arg3, size_t arg4, int arg5, const unsigned char * arg6, size_t arg7);

c_proto void ossl_drbg_clear_seed(void * arg0, unsigned char * arg1, size_t arg2);

c_proto int ossl_drbg_enable_locking(void * arg0);

c_proto int ossl_drbg_lock(void * arg0);

c_proto void ossl_drbg_unlock(void * arg0);

c_struct drbg_get_ctx_params_st {
  OSSL_PARAM * state;
  OSSL_PARAM * str;
  OSSL_PARAM * maxreq;
  OSSL_PARAM * minentlen;
  OSSL_PARAM * maxentlen;
  OSSL_PARAM * minnonlen;
  OSSL_PARAM * maxnonlen;
  OSSL_PARAM * maxperlen;
  OSSL_PARAM * maxadlen;
  OSSL_PARAM * reseed_cnt;
  OSSL_PARAM * reseed_time;
  OSSL_PARAM * reseed_req;
  OSSL_PARAM * reseed_int;
  OSSL_PARAM * ind;
  OSSL_PARAM * cipher;
  OSSL_PARAM * df;
  OSSL_PARAM * digest;
};

c_proto int ossl_drbg_get_ctx_params(PROV_DRBG * drbg, const struct drbg_get_ctx_params_st * p);

c_proto int ossl_drbg_get_ctx_params_no_lock(PROV_DRBG * drbg, const struct drbg_get_ctx_params_st * p, const OSSL_PARAM * params, int * complete);

c_struct drbg_set_ctx_params_st {
  OSSL_PARAM * propq;
  OSSL_PARAM * cipher;
  OSSL_PARAM * df;
  OSSL_PARAM * digest;
  OSSL_PARAM * ind_d;
  OSSL_PARAM * prov;
  OSSL_PARAM * reseed_req;
  OSSL_PARAM * reseed_time;
};

c_proto int ossl_drbg_set_ctx_params(PROV_DRBG * drbg, const struct drbg_set_ctx_params_st * p);

c_proto int ossl_drbg_verify_digest(PROV_DRBG * drbg, OSSL_LIB_CTX * libctx, const EVP_MD * md);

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

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM drbg_hash_get_ctx_params_list[15] = {
  { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("state")), (1), ((((void *)0))), ((sizeof(int))), ((size_t)-1) }, { (("strength")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("max_request")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("min_entropylen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("max_entropylen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("min_noncelen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("max_noncelen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) },
  { (("max_perslen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("max_adinlen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("reseed_counter")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("reseed_time")), (1), ((((void *)0))), ((sizeof(time_t))), ((size_t)-1) }, { (("reseed_requests")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("reseed_time_interval")), (2), ((((void *)0))), ((sizeof(uint64_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 }
};

c_pp "__attribute__((unused))"
c_fn static int drbg_hash_get_ctx_params_decoder(const OSSL_PARAM * p, struct drbg_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_DRBG_PARAM_digest ? 1366 : s == OSSL_DRBG_PARAM_max_adinlen ? 2840 : s == OSSL_DRBG_PARAM_max_entropylen ? 1878 : s == OSSL_DRBG_PARAM_max_noncelen ? 2624 : s == OSSL_DRBG_PARAM_max_perslen ? 2852 : s == OSSL_DRBG_PARAM_min_entropylen ? 1893 : s == OSSL_DRBG_PARAM_min_noncelen ? 2637 : s == OSSL_DRBG_PARAM_reseed_counter ? 1908 : s == OSSL_DRBG_PARAM_reseed_requests ? 1642 : s == OSSL_DRBG_PARAM_reseed_time ? 2876 : s == OSSL_DRBG_PARAM_reseed_time_interval ? 542 : s == OSSL_RAND_PARAM_max_request ? 3092 : s == OSSL_RAND_PARAM_state ? 4001 : s == OSSL_RAND_PARAM_strength ? 3672 : -1) {
        default:
          break;
        case 1366:
          goto ossl_drbg_param_digest;
        case 2840:
          goto ossl_drbg_param_max_adinlen;
        case 1878:
          goto ossl_drbg_param_max_entropylen;
        case 2624:
          goto ossl_drbg_param_max_noncelen;
        case 2852:
          goto ossl_drbg_param_max_perslen;
        case 1893:
          goto ossl_drbg_param_min_entropylen;
        case 2637:
          goto ossl_drbg_param_min_noncelen;
        case 1908:
          goto ossl_drbg_param_reseed_counter;
        case 1642:
          goto ossl_drbg_param_reseed_requests;
        case 2876:
          goto ossl_drbg_param_reseed_time;
        case 542:
          goto ossl_drbg_param_reseed_time_interval;
        case 3092:
          goto ossl_rand_param_max_request;
        case 4001:
          goto ossl_rand_param_state;
        case 3672:
          goto ossl_rand_param_strength;
        }
      switch (s[0]) {
      default:
        break;
      case 'd':
        if (__builtin_expect(!!(strcmp("igest", s + 1) == 0), 1)) {
          ossl_drbg_param_digest:
          if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_hash.inc", 137, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->digest = (OSSL_PARAM *)p;
        }
      break;
      case 'f':
        break;
      case 'm':
        switch (s[1]) {
        default:
          break;
        case 'a':
          switch (s[2]) {
          default:
            break;
          case 'x':
            switch (s[3]) {
            default:
              break;
            case '_':
              switch (s[4]) {
              default:
                break;
              case 'a':
                if (__builtin_expect(!!(strcmp("dinlen", s + 5) == 0), 1)) {
                  ossl_drbg_param_max_adinlen:
                  if (__builtin_expect(!!(r->maxadlen != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_hash.inc", 179, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->maxadlen = (OSSL_PARAM *)p;
                }
              break;
              case 'e':
                if (__builtin_expect(!!(strcmp("ntropylen", s + 5) == 0), 1)) {
                  ossl_drbg_param_max_entropylen:
                  if (__builtin_expect(!!(r->maxentlen != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_hash.inc", 191, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->maxentlen = (OSSL_PARAM *)p;
                }
              break;
              case 'n':
                if (__builtin_expect(!!(strcmp("oncelen", s + 5) == 0), 1)) {
                  ossl_drbg_param_max_noncelen:
                  if (__builtin_expect(!!(r->maxnonlen != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_hash.inc", 203, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->maxnonlen = (OSSL_PARAM *)p;
                }
              break;
              case 'p':
                if (__builtin_expect(!!(strcmp("erslen", s + 5) == 0), 1)) {
                  ossl_drbg_param_max_perslen:
                  if (__builtin_expect(!!(r->maxperlen != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_hash.inc", 215, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->maxperlen = (OSSL_PARAM *)p;
                }
              break;
              case 'r':
                if (__builtin_expect(!!(strcmp("equest", s + 5) == 0), 1)) {
                  ossl_rand_param_max_request:
                  if (__builtin_expect(!!(r->maxreq != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_hash.inc", 227, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->maxreq = (OSSL_PARAM *)p;
                }
              }
            }
          }
        break;
        case 'i':
          switch (s[2]) {
          default:
            break;
          case 'n':
            switch (s[3]) {
            default:
              break;
            case '_':
              switch (s[4]) {
              default:
                break;
              case 'e':
                if (__builtin_expect(!!(strcmp("ntropylen", s + 5) == 0), 1)) {
                  ossl_drbg_param_min_entropylen:
                  if (__builtin_expect(!!(r->minentlen != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_hash.inc", 254, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->minentlen = (OSSL_PARAM *)p;
                }
              break;
              case 'n':
                if (__builtin_expect(!!(strcmp("oncelen", s + 5) == 0), 1)) {
                  ossl_drbg_param_min_noncelen:
                  if (__builtin_expect(!!(r->minnonlen != ((void *)0)), 0)) {
                    (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_hash.inc", 266, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                    return 0;
                  }
                  r->minnonlen = (OSSL_PARAM *)p;
                }
              }
            }
          }
        }
      break;
      case 'r':
        switch (s[1]) {
        default:
          break;
        case 'e':
          switch (s[2]) {
          default:
            break;
          case 's':
            switch (s[3]) {
            default:
              break;
            case 'e':
              switch (s[4]) {
              default:
                break;
              case 'e':
                switch (s[5]) {
                default:
                  break;
                case 'd':
                  switch (s[6]) {
                  default:
                    break;
                  case '_':
                    switch (s[7]) {
                    default:
                      break;
                    case 'c':
                      if (__builtin_expect(!!(strcmp("ounter", s + 8) == 0), 1)) {
                        ossl_drbg_param_reseed_counter:
                        if (__builtin_expect(!!(r->reseed_cnt != ((void *)0)), 0)) {
                          (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_hash.inc", 310, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                          return 0;
                        }
                        r->reseed_cnt = (OSSL_PARAM *)p;
                      }
                    break;
                    case 'r':
                      if (__builtin_expect(!!(strcmp("equests", s + 8) == 0), 1)) {
                        ossl_drbg_param_reseed_requests:
                        if (__builtin_expect(!!(r->reseed_req != ((void *)0)), 0)) {
                          (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_hash.inc", 322, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                          return 0;
                        }
                        r->reseed_req = (OSSL_PARAM *)p;
                      }
                    break;
                    case 't':
                      switch (s[8]) {
                      default:
                        break;
                      case 'i':
                        switch (s[9]) {
                        default:
                          break;
                        case 'm':
                          switch (s[10]) {
                          default:
                            break;
                          case 'e':
                            switch (s[11]) {
                            default:
                              break;
                            case '_':
                              if (__builtin_expect(!!(strcmp("interval", s + 12) == 0), 1)) {
                                ossl_drbg_param_reseed_time_interval:
                                if (__builtin_expect(!!(r->reseed_int != ((void *)0)), 0)) {
                                  (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_hash.inc", 350, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                  return 0;
                                }
                                r->reseed_int = (OSSL_PARAM *)p;
                              }
                            break;
                            case '\x00':
                              ossl_drbg_param_reseed_time:
                              if (__builtin_expect(!!(r->reseed_time != ((void *)0)), 0)) {
                                (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_hash.inc", 361, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                                return 0;
                              }
                            r->reseed_time = (OSSL_PARAM *)p;
                            }
                          }
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      break;
      case 's':
        switch (s[1]) {
        default:
          break;
        case 't':
          switch (s[2]) {
          default:
            break;
          case 'a':
            if (__builtin_expect(!!(strcmp("te", s + 3) == 0), 1)) {
              ossl_rand_param_state:
              if (__builtin_expect(!!(r->state != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_hash.inc", 391, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->state = (OSSL_PARAM *)p;
            }
          break;
          case 'r':
            if (__builtin_expect(!!(strcmp("ength", s + 3) == 0), 1)) {
              ossl_rand_param_strength:
              if (__builtin_expect(!!(r->str != ((void *)0)), 0)) {
                (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_hash.inc", 403, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                return 0;
              }
              r->str = (OSSL_PARAM *)p;
            }
          }
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM drbg_hash_set_ctx_params_list[6] = { { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("provider-name")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("reseed_requests")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("reseed_time_interval")), (2), ((((void *)0))), ((sizeof(uint64_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_pp "__attribute__((unused))"
c_fn static int drbg_hash_set_ctx_params_decoder(const OSSL_PARAM * p, struct drbg_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_DRBG_PARAM_digest ? 1366 : s == OSSL_DRBG_PARAM_properties ? 1599 : s == OSSL_DRBG_PARAM_reseed_requests ? 1642 : s == OSSL_DRBG_PARAM_reseed_time_interval ? 542 : s == OSSL_PROV_PARAM_core_prov_name ? 2453 : -1) {
        default:
          break;
        case 1366:
          goto ossl_drbg_param_digest;
        case 1599:
          goto ossl_drbg_param_properties;
        case 1642:
          goto ossl_drbg_param_reseed_requests;
        case 542:
          goto ossl_drbg_param_reseed_time_interval;
        case 2453:
          goto ossl_prov_param_core_prov_name;
        }
      switch (s[0]) {
      default:
        break;
      case 'd':
        switch (s[1]) {
        default:
          break;
        case 'i':
          switch (s[2]) {
          default:
            break;
          case 'g':
            switch (s[3]) {
            default:
              break;
            case 'e':
              switch (s[4]) {
              default:
                break;
              case 's':
                switch (s[5]) {
                default:
                  break;
                case 't':
                  switch (s[6]) {
                  default:
                    break;
                  case '-':
                    break;
                  case '\x00':
                    ossl_drbg_param_digest:
                    if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_hash.inc", 527, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                      return 0;
                    }
                  r->digest = (OSSL_PARAM *)p;
                  }
                }
              }
            }
          }
        }
      break;
      case 'p':
        switch (s[1]) {
        default:
          break;
        case 'r':
          switch (s[2]) {
          default:
            break;
          case 'o':
            switch (s[3]) {
            default:
              break;
            case 'p':
              if (__builtin_expect(!!(strcmp("erties", s + 4) == 0), 1)) {
                ossl_drbg_param_properties:
                if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
                  (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_hash.inc", 556, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
                r->propq = (OSSL_PARAM *)p;
              }
            break;
            case 'v':
              if (__builtin_expect(!!(strcmp("ider-name", s + 4) == 0), 1)) {
                ossl_prov_param_core_prov_name:
                if (__builtin_expect(!!(r->prov != ((void *)0)), 0)) {
                  (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_hash.inc", 568, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                  return 0;
                }
                r->prov = (OSSL_PARAM *)p;
              }
            }
          }
        }
      break;
      case 'r':
        switch (s[1]) {
        default:
          break;
        case 'e':
          switch (s[2]) {
          default:
            break;
          case 's':
            switch (s[3]) {
            default:
              break;
            case 'e':
              switch (s[4]) {
              default:
                break;
              case 'e':
                switch (s[5]) {
                default:
                  break;
                case 'd':
                  switch (s[6]) {
                  default:
                    break;
                  case '_':
                    switch (s[7]) {
                    default:
                      break;
                    case 'r':
                      if (__builtin_expect(!!(strcmp("equests", s + 8) == 0), 1)) {
                        ossl_drbg_param_reseed_requests:
                        if (__builtin_expect(!!(r->reseed_req != ((void *)0)), 0)) {
                          (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_hash.inc", 611, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                          return 0;
                        }
                        r->reseed_req = (OSSL_PARAM *)p;
                      }
                    break;
                    case 't':
                      if (__builtin_expect(!!(strcmp("ime_interval", s + 8) == 0), 1)) {
                        ossl_drbg_param_reseed_time_interval:
                        if (__builtin_expect(!!(r->reseed_time != ((void *)0)), 0)) {
                          (ERR_new(), ERR_set_debug("./providers/implementations/rands/drbg_hash.inc", 623, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
                          return 0;
                        }
                        r->reseed_time = (OSSL_PARAM *)p;
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
    }
  return 1;
}

c_proto static void * drbg_hash_new_wrapper(void * arg0, void * arg1, const OSSL_DISPATCH * arg2);

c_proto static void drbg_hash_free(void * arg0);

c_proto static int drbg_hash_instantiate_wrapper(void * arg0, unsigned int arg1, int arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto static int drbg_hash_uninstantiate_wrapper(void * arg0);

c_proto static int drbg_hash_generate_wrapper(void * arg0, unsigned char * arg1, size_t arg2, unsigned int arg3, int arg4, const unsigned char * arg5, size_t arg6);

c_proto static int drbg_hash_reseed_wrapper(void * arg0, int arg1, const unsigned char * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto static const OSSL_PARAM * drbg_hash_settable_ctx_params(void * arg0, void * arg1);

c_proto static int drbg_hash_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * drbg_hash_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int drbg_hash_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static int drbg_hash_verify_zeroization(void * arg0);

c_proto static int drbg_hash_set_ctx_params_locked(PROV_DRBG * drbg, const struct drbg_set_ctx_params_st * p);

c_struct rand_drbg_hash_st {
  PROV_DIGEST digest;
  EVP_MD_CTX * ctx;
  size_t blocklen;
  unsigned char V[111];
  unsigned char C[111];
  unsigned char vtmp[111];
};

c_typedef struct rand_drbg_hash_st PROV_DRBG_HASH;

c_fn static int hash_df(PROV_DRBG * drbg, unsigned char * out, const unsigned char inbyte, const unsigned char * in, size_t inlen, const unsigned char * in2, size_t in2len, const unsigned char * in3, size_t in3len) {
  PROV_DRBG_HASH * hash = (PROV_DRBG_HASH *)drbg->data;
  EVP_MD_CTX * ctx = hash->ctx;
  unsigned char * vtmp = hash->vtmp;
  unsigned char tmp[6];
  int tmp_sz = 0;
  size_t outlen = drbg->seedlen;
  size_t num_bits_returned = outlen * 8;
  tmp[tmp_sz++] = 1;
  tmp[tmp_sz++] = (unsigned char)((num_bits_returned >> 24) & 255);
  tmp[tmp_sz++] = (unsigned char)((num_bits_returned >> 16) & 255);
  tmp[tmp_sz++] = (unsigned char)((num_bits_returned >> 8) & 255);
  tmp[tmp_sz++] = (unsigned char)(num_bits_returned & 255);
  if (inbyte != ((unsigned char)255))
    tmp[tmp_sz++] = inbyte;
  for (; ; ) {
    if (!(EVP_DigestInit_ex(ctx, ossl_prov_digest_md(&hash->digest), ((void *)0)) && EVP_DigestUpdate(ctx, tmp, tmp_sz) && EVP_DigestUpdate(ctx, in, inlen) && (in2 == ((void *)0) || EVP_DigestUpdate(ctx, in2, in2len)) && (in3 == ((void *)0) || EVP_DigestUpdate(ctx, in3, in3len))))
      return 0;
    if (outlen < hash->blocklen) {
      if (!EVP_DigestFinal(ctx, vtmp, ((void *)0)))
        return 0;
      memcpy(out, vtmp, outlen);
      OPENSSL_cleanse(vtmp, hash->blocklen);
      break;
    } else
      if (!EVP_DigestFinal(ctx, out, ((void *)0))) {
        return 0;
      }
    outlen -= hash->blocklen;
    if (outlen == 0)
      break;
    tmp[0]++;
    out += hash->blocklen;
  }
  return 1;
}

c_fn static int hash_df1(PROV_DRBG * drbg, unsigned char * out, const unsigned char in_byte, const unsigned char * in1, size_t in1len) {
  return hash_df(drbg, out, in_byte, in1, in1len, ((void *)0), 0, ((void *)0), 0);
}

c_fn static int add_bytes(PROV_DRBG * drbg, unsigned char * dst, unsigned char * in, size_t inlen) {
  size_t i;
  int result;
  const unsigned char * add;
  unsigned char carry = 0;
  unsigned char * d;
  ((void)(0));
  d = &dst[drbg->seedlen - 1];
  add = &in[inlen - 1];
  for (i = inlen; i > 0; i.-, d.-, add.-) {
    result = *d + *add + carry;
    carry = (unsigned char)(result >> 8);
    *d = (unsigned char)(result & 255);
  }
  if (carry != 0) {
    for (i = drbg->seedlen - inlen; i > 0; .-i, d.-) {
      *d += 1;
      if (*d != 0)
        break;
    }
  }
  return 1;
}

c_fn static int add_hash_to_v(PROV_DRBG * drbg, unsigned char inbyte, const unsigned char * adin, size_t adinlen) {
  PROV_DRBG_HASH * hash = (PROV_DRBG_HASH *)drbg->data;
  EVP_MD_CTX * ctx = hash->ctx;
  return EVP_DigestInit_ex(ctx, ossl_prov_digest_md(&hash->digest), ((void *)0)) && EVP_DigestUpdate(ctx, &inbyte, 1) && EVP_DigestUpdate(ctx, hash->V, drbg->seedlen) && (adin == ((void *)0) || EVP_DigestUpdate(ctx, adin, adinlen)) && EVP_DigestFinal(ctx, hash->vtmp, ((void *)0)) && add_bytes(drbg, hash->V, hash->vtmp, hash->blocklen);
}

c_fn static int hash_gen(PROV_DRBG * drbg, unsigned char * out, size_t outlen) {
  PROV_DRBG_HASH * hash = (PROV_DRBG_HASH *)drbg->data;
  unsigned char one = 1;
  if (outlen == 0)
    return 1;
  memcpy(hash->vtmp, hash->V, drbg->seedlen);
  for (; ; ) {
    if (!EVP_DigestInit_ex(hash->ctx, ossl_prov_digest_md(&hash->digest), ((void *)0)) || !EVP_DigestUpdate(hash->ctx, hash->vtmp, drbg->seedlen))
      return 0;
    if (outlen < hash->blocklen) {
      if (!EVP_DigestFinal(hash->ctx, hash->vtmp, ((void *)0)))
        return 0;
      memcpy(out, hash->vtmp, outlen);
      return 1;
    } else {
      if (!EVP_DigestFinal(hash->ctx, out, ((void *)0)))
        return 0;
      outlen -= hash->blocklen;
      if (outlen == 0)
        break;
      out += hash->blocklen;
    }
    add_bytes(drbg, hash->vtmp, &one, 1);
  }
  return 1;
}

c_fn static int drbg_hash_instantiate(PROV_DRBG * drbg, const unsigned char * ent, size_t ent_len, const unsigned char * nonce, size_t nonce_len, const unsigned char * pstr, size_t pstr_len) {
  PROV_DRBG_HASH * hash = (PROV_DRBG_HASH *)drbg->data;
  EVP_MD_CTX_free(hash->ctx);
  hash->ctx = EVP_MD_CTX_new();
  return hash->ctx != ((void *)0) && hash_df(drbg, hash->V, ((unsigned char)255), ent, ent_len, nonce, nonce_len, pstr, pstr_len) && hash_df1(drbg, hash->C, 0, hash->V, drbg->seedlen);
}

c_fn static int drbg_hash_instantiate_wrapper(void * vdrbg, unsigned int strength, int prediction_resistance, const unsigned char * pstr, size_t pstr_len, const OSSL_PARAM * params) {
  PROV_DRBG * drbg = (PROV_DRBG *)vdrbg;
  struct drbg_set_ctx_params_st p;
  int ret = 0;
  if (drbg == ((void *)0) || !drbg_hash_set_ctx_params_decoder(params, &p))
    return 0;
  if (drbg->lock != ((void *)0) && !CRYPTO_THREAD_write_lock(drbg->lock))
    return 0;
  if (!ossl_prov_is_running() || !drbg_hash_set_ctx_params_locked(drbg, &p))
    goto err;
  ret = ossl_prov_drbg_instantiate(drbg, strength, prediction_resistance, pstr, pstr_len);
  err:
  if (drbg->lock != ((void *)0))
    CRYPTO_THREAD_unlock(drbg->lock);
  return ret;
}

c_fn static int drbg_hash_reseed(PROV_DRBG * drbg, const unsigned char * ent, size_t ent_len, const unsigned char * adin, size_t adin_len) {
  PROV_DRBG_HASH * hash = (PROV_DRBG_HASH *)drbg->data;
  if (!hash_df(drbg, hash->C, 1, hash->V, drbg->seedlen, ent, ent_len, adin, adin_len))
    return 0;
  memcpy(hash->V, hash->C, drbg->seedlen);
  return hash_df1(drbg, hash->C, 0, hash->V, drbg->seedlen);
}

c_fn static int drbg_hash_reseed_wrapper(void * vdrbg, int prediction_resistance, const unsigned char * ent, size_t ent_len, const unsigned char * adin, size_t adin_len) {
  PROV_DRBG * drbg = (PROV_DRBG *)vdrbg;
  return ossl_prov_drbg_reseed(drbg, prediction_resistance, ent, ent_len, adin, adin_len);
}

c_fn static int drbg_hash_generate(PROV_DRBG * drbg, unsigned char * out, size_t outlen, const unsigned char * adin, size_t adin_len) {
  PROV_DRBG_HASH * hash = (PROV_DRBG_HASH *)drbg->data;
  unsigned char counter[4];
  int reseed_counter = drbg->generate_counter;
  counter[0] = (unsigned char)((reseed_counter >> 24) & 255);
  counter[1] = (unsigned char)((reseed_counter >> 16) & 255);
  counter[2] = (unsigned char)((reseed_counter >> 8) & 255);
  counter[3] = (unsigned char)(reseed_counter & 255);
  return hash->ctx != ((void *)0) && (adin == ((void *)0) || adin_len == 0 || add_hash_to_v(drbg, 2, adin, adin_len)) && hash_gen(drbg, out, outlen) && add_hash_to_v(drbg, 3, ((void *)0), 0) && add_bytes(drbg, hash->V, hash->C, drbg->seedlen) && add_bytes(drbg, hash->V, counter, 4);
}

c_fn static int drbg_hash_generate_wrapper(void * vdrbg, unsigned char * out, size_t outlen, unsigned int strength, int prediction_resistance, const unsigned char * adin, size_t adin_len) {
  PROV_DRBG * drbg = (PROV_DRBG *)vdrbg;
  return ossl_prov_drbg_generate(drbg, out, outlen, strength, prediction_resistance, adin, adin_len);
}

c_fn static int drbg_hash_uninstantiate(PROV_DRBG * drbg) {
  PROV_DRBG_HASH * hash = (PROV_DRBG_HASH *)drbg->data;
  OPENSSL_cleanse(hash->V, (sizeof((hash->V))));
  OPENSSL_cleanse(hash->C, (sizeof((hash->C))));
  OPENSSL_cleanse(hash->vtmp, (sizeof((hash->vtmp))));
  return ossl_prov_drbg_uninstantiate(drbg);
}

c_fn static int drbg_hash_uninstantiate_wrapper(void * vdrbg) {
  PROV_DRBG * drbg = (PROV_DRBG *)vdrbg;
  int ret;
  if (drbg->lock != ((void *)0) && !CRYPTO_THREAD_write_lock(drbg->lock))
    return 0;
  ret = drbg_hash_uninstantiate(drbg);
  if (drbg->lock != ((void *)0))
    CRYPTO_THREAD_unlock(drbg->lock);
  return ret;
}

c_fn static int drbg_hash_verify_zeroization(void * vdrbg) {
  PROV_DRBG * drbg = (PROV_DRBG *)vdrbg;
  PROV_DRBG_HASH * hash = (PROV_DRBG_HASH *)drbg->data;
  int ret = 0;
  if (drbg->lock != ((void *)0) && !CRYPTO_THREAD_read_lock(drbg->lock))
    return 0;
  {
    size_t i;
    for (i = 0; i < ((sizeof((hash->V))) / (sizeof(((hash->V)[0])))); i++)
      if ((hash->V)[i] != 0)
        goto err;
  }
  ;
  {
    size_t i;
    for (i = 0; i < ((sizeof((hash->C))) / (sizeof(((hash->C)[0])))); i++)
      if ((hash->C)[i] != 0)
        goto err;
  }
  ;
  {
    size_t i;
    for (i = 0; i < ((sizeof((hash->vtmp))) / (sizeof(((hash->vtmp)[0])))); i++)
      if ((hash->vtmp)[i] != 0)
        goto err;
  }
  ;
  ret = 1;
  err:
  if (drbg->lock != ((void *)0))
    CRYPTO_THREAD_unlock(drbg->lock);
  return ret;
}

c_fn static int drbg_hash_new(PROV_DRBG * ctx) {
  PROV_DRBG_HASH * hash;
  hash = CRYPTO_secure_zalloc((sizeof((*hash))), "providers/implementations/rands/drbg_hash.c", 437);
  if (hash == ((void *)0))
    return 0;
  ctx->data = hash;
  ctx->seedlen = (888 / 8);
  ctx->max_entropylen = (2147483647);
  ctx->max_noncelen = (2147483647);
  ctx->max_perslen = (2147483647);
  ctx->max_adinlen = (2147483647);
  ctx->max_request = 1 << 16;
  return 1;
}

c_fn static void * drbg_hash_new_wrapper(void * provctx, void * parent, const OSSL_DISPATCH * parent_dispatch) {
  return ossl_rand_drbg_new(provctx, parent, parent_dispatch, &drbg_hash_new, &drbg_hash_free, &drbg_hash_instantiate, &drbg_hash_uninstantiate, &drbg_hash_reseed, &drbg_hash_generate);
}

c_fn static void drbg_hash_free(void * vdrbg) {
  PROV_DRBG * drbg = (PROV_DRBG *)vdrbg;
  PROV_DRBG_HASH * hash;
  if (drbg != ((void *)0) && (hash = (PROV_DRBG_HASH *)drbg->data) != ((void *)0)) {
    EVP_MD_CTX_free(hash->ctx);
    ossl_prov_digest_reset(&hash->digest);
    CRYPTO_secure_clear_free(hash, (sizeof((*hash))), "providers/implementations/rands/drbg_hash.c", 478);
  }
  ossl_rand_drbg_free(drbg);
}

c_fn static int drbg_hash_get_ctx_params(void * vdrbg, OSSL_PARAM * params) {
  PROV_DRBG * drbg = (PROV_DRBG *)vdrbg;
  PROV_DRBG_HASH * hash;
  const EVP_MD * md;
  struct drbg_get_ctx_params_st p;
  int ret = 0;
  int complete = 0;
  if (drbg == ((void *)0) || !drbg_hash_get_ctx_params_decoder(params, &p))
    return 0;
  if (!ossl_drbg_get_ctx_params_no_lock(drbg, &p, params, &complete))
    return 0;
  if (complete)
    return 1;
  hash = (PROV_DRBG_HASH *)drbg->data;
  if (drbg->lock != ((void *)0) && !CRYPTO_THREAD_read_lock(drbg->lock))
    return 0;
  if (p.digest != ((void *)0)) {
    md = ossl_prov_digest_md(&hash->digest);
    if (md == ((void *)0) || !OSSL_PARAM_set_utf8_string(p.digest, EVP_MD_get0_name(md)))
      goto err;
  }
  ret = ossl_drbg_get_ctx_params(drbg, &p);
  err:
  if (drbg->lock != ((void *)0))
    CRYPTO_THREAD_unlock(drbg->lock);
  return ret;
}

c_fn static const OSSL_PARAM * drbg_hash_gettable_ctx_params(void * vctx, void * p_ctx) {
  return drbg_hash_get_ctx_params_list;
}

c_fn static int drbg_fetch_digest_from_prov(const struct drbg_set_ctx_params_st * p, OSSL_LIB_CTX * libctx, EVP_MD * * digest, const char * propq) {
  EVP_MD * md = ((void *)0);
  int ret = 0;
  const char * propquery = ((void *)0);
  if (propq == ((void *)0))
    propquery = "provider=default";
  else
    propquery = propq;
  if (digest == ((void *)0))
    return 0;
  if (p->digest == ((void *)0)) {
    ret = 1;
    goto done;
  }
  if (p->digest->data_type != 4)
    goto done;
  md = EVP_MD_fetch(libctx, p->digest->data, propquery);
  if (md) {
    EVP_MD_free(*digest);
    *digest = md;
    ret = 1;
  }
  done:
  return ret;
}

c_fn static int drbg_hash_set_ctx_params_locked(PROV_DRBG * ctx, const struct drbg_set_ctx_params_st * p) {
  PROV_DRBG_HASH * hash = (PROV_DRBG_HASH *)ctx->data;
  OSSL_LIB_CTX * libctx = ossl_prov_ctx_get0_libctx((ctx->provctx));
  EVP_MD * prov_md = ((void *)0);
  const EVP_MD * md;
  int md_size;
  if (!1)
    return 0;
  (void)ERR_set_mark();
  if (!drbg_fetch_digest_from_prov(p, libctx, &prov_md, (p->propq != ((void *)0) && p->propq->data_type == 4) ? p->propq->data : ((void *)0))) {
    (void)ERR_pop_to_mark();
    if (!ossl_prov_digest_load(&hash->digest, p->digest, p->propq, libctx))
      return 0;
  } else {
    (void)ERR_clear_last_mark();
    if (prov_md)
      ossl_prov_digest_set_md(&hash->digest, prov_md);
  }
  md = ossl_prov_digest_md(&hash->digest);
  if (md != ((void *)0)) {
    if (!ossl_drbg_verify_digest(ctx, libctx, md))
      return 0;
    md_size = EVP_MD_get_size(md);
    if (md_size <= 0)
      return 0;
    hash->blocklen = md_size;
    ctx->strength = (unsigned int)(64 * (hash->blocklen >> 3));
    if (ctx->strength > 256)
      ctx->strength = 256;
    if (hash->blocklen > (256 / 8))
      ctx->seedlen = (888 / 8);
    else
      ctx->seedlen = (440 / 8);
    ctx->min_entropylen = ctx->strength / 8;
    ctx->min_noncelen = ctx->min_entropylen / 2;
  }
  return ossl_drbg_set_ctx_params(ctx, p);
}

c_fn static int drbg_hash_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  PROV_DRBG * drbg = (PROV_DRBG *)vctx;
  struct drbg_set_ctx_params_st p;
  int ret;
  if (drbg == ((void *)0) || !drbg_hash_set_ctx_params_decoder(params, &p))
    return 0;
  if (drbg->lock != ((void *)0) && !CRYPTO_THREAD_write_lock(drbg->lock))
    return 0;
  ret = drbg_hash_set_ctx_params_locked(drbg, &p);
  if (drbg->lock != ((void *)0))
    CRYPTO_THREAD_unlock(drbg->lock);
  return ret;
}

c_fn static const OSSL_PARAM * drbg_hash_settable_ctx_params(void * vctx, void * p_ctx) {
  return drbg_hash_set_ctx_params_list;
}

c_global const OSSL_DISPATCH ossl_drbg_hash_functions[17] = {
  { 1, (void (*)(void))drbg_hash_new_wrapper }, { 2, (void (*)(void))drbg_hash_free }, { 3, (void (*)(void))drbg_hash_instantiate_wrapper }, { 4, (void (*)(void))drbg_hash_uninstantiate_wrapper }, { 5, (void (*)(void))drbg_hash_generate_wrapper }, { 6, (void (*)(void))drbg_hash_reseed_wrapper }, { 8, (void (*)(void))ossl_drbg_enable_locking }, { 9, (void (*)(void))ossl_drbg_lock },
  { 10, (void (*)(void))ossl_drbg_unlock }, { 13, (void (*)(void))drbg_hash_settable_ctx_params }, { 16, (void (*)(void))drbg_hash_set_ctx_params }, { 12, (void (*)(void))drbg_hash_gettable_ctx_params }, { 15, (void (*)(void))drbg_hash_get_ctx_params }, { 17, (void (*)(void))drbg_hash_verify_zeroization }, { 18, (void (*)(void))ossl_drbg_get_seed }, { 19, (void (*)(void))ossl_drbg_clear_seed },
  { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsRands.DrbgHash
