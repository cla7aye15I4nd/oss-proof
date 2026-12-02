import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.Signature

open C99

c_tu_begin sourceTU "crypto/evp/signature.c"


c_typedef unsigned long size_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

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

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

c_global extern const char *const OSSL_SIGNATURE_PARAM_signature;

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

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

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_newctx_fn * OSSL_FUNC_signature_newctx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_newctx_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_signature_sign_init_fn(void *, void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_sign_init_fn * OSSL_FUNC_signature_sign_init(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_sign_init_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_signature_sign_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_sign_fn * OSSL_FUNC_signature_sign(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_sign_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_signature_sign_message_init_fn(void *, void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_sign_message_init_fn * OSSL_FUNC_signature_sign_message_init(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_sign_message_init_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_signature_sign_message_update_fn(void *, const unsigned char *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_sign_message_update_fn * OSSL_FUNC_signature_sign_message_update(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_sign_message_update_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_signature_sign_message_final_fn(void *, unsigned char *, size_t *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_sign_message_final_fn * OSSL_FUNC_signature_sign_message_final(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_sign_message_final_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_signature_verify_init_fn(void *, void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_verify_init_fn * OSSL_FUNC_signature_verify_init(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_verify_init_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_signature_verify_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_verify_fn * OSSL_FUNC_signature_verify(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_verify_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_signature_verify_message_init_fn(void *, void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_verify_message_init_fn * OSSL_FUNC_signature_verify_message_init(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_verify_message_init_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_signature_verify_message_update_fn(void *, const unsigned char *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_verify_message_update_fn * OSSL_FUNC_signature_verify_message_update(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_verify_message_update_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_signature_verify_message_final_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_verify_message_final_fn * OSSL_FUNC_signature_verify_message_final(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_verify_message_final_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_signature_verify_recover_init_fn(void *, void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_verify_recover_init_fn * OSSL_FUNC_signature_verify_recover_init(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_verify_recover_init_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_signature_verify_recover_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_verify_recover_fn * OSSL_FUNC_signature_verify_recover(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_verify_recover_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_signature_digest_sign_init_fn(void *, const char *, void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_digest_sign_init_fn * OSSL_FUNC_signature_digest_sign_init(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_digest_sign_init_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_signature_digest_sign_update_fn(void *, const unsigned char *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_digest_sign_update_fn * OSSL_FUNC_signature_digest_sign_update(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_digest_sign_update_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_signature_digest_sign_final_fn(void *, unsigned char *, size_t *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_digest_sign_final_fn * OSSL_FUNC_signature_digest_sign_final(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_digest_sign_final_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_signature_digest_sign_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_digest_sign_fn * OSSL_FUNC_signature_digest_sign(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_digest_sign_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_signature_digest_verify_init_fn(void *, const char *, void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_digest_verify_init_fn * OSSL_FUNC_signature_digest_verify_init(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_digest_verify_init_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_signature_digest_verify_update_fn(void *, const unsigned char *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_digest_verify_update_fn * OSSL_FUNC_signature_digest_verify_update(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_digest_verify_update_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_signature_digest_verify_final_fn(void *, const unsigned char *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_digest_verify_final_fn * OSSL_FUNC_signature_digest_verify_final(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_digest_verify_final_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_signature_digest_verify_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_digest_verify_fn * OSSL_FUNC_signature_digest_verify(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_digest_verify_fn *)opf->function;
}

c_typedef_fn void OSSL_FUNC_signature_freectx_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_freectx_fn * OSSL_FUNC_signature_freectx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_freectx_fn *)opf->function;
}

c_typedef_fn void * OSSL_FUNC_signature_dupctx_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_dupctx_fn * OSSL_FUNC_signature_dupctx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_dupctx_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_signature_get_ctx_params_fn(void *, OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_get_ctx_params_fn * OSSL_FUNC_signature_get_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_get_ctx_params_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_signature_gettable_ctx_params_fn(void *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_gettable_ctx_params_fn * OSSL_FUNC_signature_gettable_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_gettable_ctx_params_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_signature_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_set_ctx_params_fn * OSSL_FUNC_signature_set_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_set_ctx_params_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_signature_settable_ctx_params_fn(void *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_settable_ctx_params_fn * OSSL_FUNC_signature_settable_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_settable_ctx_params_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_signature_get_ctx_md_params_fn(void *, OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_get_ctx_md_params_fn * OSSL_FUNC_signature_get_ctx_md_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_get_ctx_md_params_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_signature_gettable_ctx_md_params_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_gettable_ctx_md_params_fn * OSSL_FUNC_signature_gettable_ctx_md_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_gettable_ctx_md_params_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_signature_set_ctx_md_params_fn(void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_set_ctx_md_params_fn * OSSL_FUNC_signature_set_ctx_md_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_set_ctx_md_params_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_signature_settable_ctx_md_params_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_settable_ctx_md_params_fn * OSSL_FUNC_signature_settable_ctx_md_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_settable_ctx_md_params_fn *)opf->function;
}

c_typedef_fn const char * * OSSL_FUNC_signature_query_key_types_fn(void);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_signature_query_key_types_fn * OSSL_FUNC_signature_query_key_types(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_signature_query_key_types_fn *)opf->function;
}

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

c_proto void EVP_KEYMGMT_free(EVP_KEYMGMT * keymgmt);

c_proto const OSSL_PROVIDER * EVP_KEYMGMT_get0_provider(const EVP_KEYMGMT * keymgmt);

c_proto const char * EVP_KEYMGMT_get0_name(const EVP_KEYMGMT * keymgmt);

c_proto int EVP_PKEY_CTX_is_a(EVP_PKEY_CTX * ctx, const char * keytype);

c_proto int EVP_PKEY_CTX_set_params(EVP_PKEY_CTX * ctx, const OSSL_PARAM * params);

c_proto void EVP_SIGNATURE_free(EVP_SIGNATURE * signature);

c_proto int EVP_SIGNATURE_up_ref(EVP_SIGNATURE * signature);

c_proto OSSL_PROVIDER * EVP_SIGNATURE_get0_provider(const EVP_SIGNATURE * signature);

c_proto EVP_SIGNATURE * EVP_SIGNATURE_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto int EVP_SIGNATURE_is_a(const EVP_SIGNATURE * signature, const char * name);

c_typedef_fn int EVP_PKEY_gen_cb(EVP_PKEY_CTX *);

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

c_proto const char * evp_keymgmt_util_query_operation_name(EVP_KEYMGMT * keymgmt, int op_id);

c_proto EVP_KEYMGMT * evp_keymgmt_fetch_from_prov(OSSL_PROVIDER * prov, const char * name, const char * properties);

c_proto int evp_pkey_ctx_use_cached_data(EVP_PKEY_CTX * ctx);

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

c_proto EVP_SIGNATURE * evp_signature_fetch_from_prov(OSSL_PROVIDER * prov, const char * name, const char * properties);

c_proto void evp_pkey_ctx_free_old_ops(EVP_PKEY_CTX * ctx);

c_proto int evp_is_a(OSSL_PROVIDER * prov, int number, const char * legacy_name, const char * name);

c_proto int evp_names_do_all(OSSL_PROVIDER * prov, int number, void (*fn)(const char *, void *), void * data);

c_struct EVP_SIGNATURE_do_all_provided_thunk {
  void (*fn)(EVP_SIGNATURE *, void *);
  void * arg;
};

c_pp "__attribute__((unused))"
c_fn static inline void EVP_SIGNATURE_do_all_provided_thunk(void * method, void * arg) {
  struct EVP_SIGNATURE_do_all_provided_thunk * t = arg;
  (*t->fn)((EVP_SIGNATURE *)method, t->arg);
}

c_fn static void evp_signature_free(void * data) {
  EVP_SIGNATURE * signature = (EVP_SIGNATURE *)data;
  int i;
  if (signature == ((void *)0))
    return;
  CRYPTO_DOWN_REF(&signature->refcnt, &i);
  if (i > 0)
    return;
  CRYPTO_free(signature->type_name, "crypto/evp/signature.c", 33);
  ossl_provider_free(signature->prov);
  CRYPTO_FREE_REF(&signature->refcnt);
  CRYPTO_free(signature, "crypto/evp/signature.c", 36);
}

c_fn static int evp_signature_up_ref(void * data) {
  EVP_SIGNATURE * signature = (EVP_SIGNATURE *)data;
  int ref = 0;
  return CRYPTO_UP_REF(&signature->refcnt, &ref);
}

c_fn static EVP_SIGNATURE * evp_signature_new(OSSL_PROVIDER * prov) {
  EVP_SIGNATURE * signature = CRYPTO_zalloc((sizeof(EVP_SIGNATURE)), "crypto/evp/signature.c", 49);
  if (signature == ((void *)0))
    return ((void *)0);
  if (!CRYPTO_NEW_REF(&signature->refcnt, 1) || !ossl_provider_up_ref(prov)) {
    CRYPTO_FREE_REF(&signature->refcnt);
    CRYPTO_free(signature, "crypto/evp/signature.c", 57);
    return ((void *)0);
  }
  signature->prov = prov;
  return signature;
}

c_fn static void * evp_signature_from_algorithm(int name_id, const OSSL_ALGORITHM * algodef, OSSL_PROVIDER * prov, int no_store) {
  const OSSL_DISPATCH * fns = algodef->implementation;
  EVP_SIGNATURE * signature = ((void *)0);
  const char * desc;
  int ctxfncnt = 0;
  int initfncnt = 0;
  int gparamfncnt = 0;
  int sparamfncnt = 0;
  int gmdparamfncnt = 0;
  int smdparamfncnt = 0;
  int valid = 0;
  if ((signature = evp_signature_new(prov)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 82, __func__), ERR_set_error)((6), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  signature->name_id = name_id;
  signature->no_store = no_store;
  if ((signature->type_name = ossl_algorithm_get1_first_name(algodef)) == ((void *)0))
    goto err;
  signature->description = algodef->algorithm_description;
  desc = signature->description != ((void *)0) ? signature->description : "";
  for (; fns->function_id != 0; fns++) {
    switch (fns->function_id) {
    case 1:
      if (signature->newctx != ((void *)0))
        break;
    signature->newctx = OSSL_FUNC_signature_newctx(fns);
    ctxfncnt++;
    break;
    case 2:
      if (signature->sign_init != ((void *)0))
        break;
    signature->sign_init = OSSL_FUNC_signature_sign_init(fns);
    initfncnt++;
    break;
    case 3:
      if (signature->sign != ((void *)0))
        break;
    signature->sign = OSSL_FUNC_signature_sign(fns);
    break;
    case 27:
      if (signature->sign_message_init != ((void *)0))
        break;
    signature->sign_message_init = OSSL_FUNC_signature_sign_message_init(fns);
    initfncnt++;
    break;
    case 28:
      if (signature->sign_message_update != ((void *)0))
        break;
    signature->sign_message_update = OSSL_FUNC_signature_sign_message_update(fns);
    break;
    case 29:
      if (signature->sign_message_final != ((void *)0))
        break;
    signature->sign_message_final = OSSL_FUNC_signature_sign_message_final(fns);
    break;
    case 4:
      if (signature->verify_init != ((void *)0))
        break;
    signature->verify_init = OSSL_FUNC_signature_verify_init(fns);
    initfncnt++;
    break;
    case 5:
      if (signature->verify != ((void *)0))
        break;
    signature->verify = OSSL_FUNC_signature_verify(fns);
    break;
    case 30:
      if (signature->verify_message_init != ((void *)0))
        break;
    signature->verify_message_init = OSSL_FUNC_signature_verify_message_init(fns);
    initfncnt++;
    break;
    case 31:
      if (signature->verify_message_update != ((void *)0))
        break;
    signature->verify_message_update = OSSL_FUNC_signature_verify_message_update(fns);
    break;
    case 32:
      if (signature->verify_message_final != ((void *)0))
        break;
    signature->verify_message_final = OSSL_FUNC_signature_verify_message_final(fns);
    break;
    case 6:
      if (signature->verify_recover_init != ((void *)0))
        break;
    signature->verify_recover_init = OSSL_FUNC_signature_verify_recover_init(fns);
    initfncnt++;
    break;
    case 7:
      if (signature->verify_recover != ((void *)0))
        break;
    signature->verify_recover = OSSL_FUNC_signature_verify_recover(fns);
    break;
    case 8:
      if (signature->digest_sign_init != ((void *)0))
        break;
    signature->digest_sign_init = OSSL_FUNC_signature_digest_sign_init(fns);
    initfncnt++;
    break;
    case 9:
      if (signature->digest_sign_update != ((void *)0))
        break;
    signature->digest_sign_update = OSSL_FUNC_signature_digest_sign_update(fns);
    break;
    case 10:
      if (signature->digest_sign_final != ((void *)0))
        break;
    signature->digest_sign_final = OSSL_FUNC_signature_digest_sign_final(fns);
    break;
    case 11:
      if (signature->digest_sign != ((void *)0))
        break;
    signature->digest_sign = OSSL_FUNC_signature_digest_sign(fns);
    break;
    case 12:
      if (signature->digest_verify_init != ((void *)0))
        break;
    signature->digest_verify_init = OSSL_FUNC_signature_digest_verify_init(fns);
    initfncnt++;
    break;
    case 13:
      if (signature->digest_verify_update != ((void *)0))
        break;
    signature->digest_verify_update = OSSL_FUNC_signature_digest_verify_update(fns);
    break;
    case 14:
      if (signature->digest_verify_final != ((void *)0))
        break;
    signature->digest_verify_final = OSSL_FUNC_signature_digest_verify_final(fns);
    break;
    case 15:
      if (signature->digest_verify != ((void *)0))
        break;
    signature->digest_verify = OSSL_FUNC_signature_digest_verify(fns);
    break;
    case 16:
      if (signature->freectx != ((void *)0))
        break;
    signature->freectx = OSSL_FUNC_signature_freectx(fns);
    ctxfncnt++;
    break;
    case 17:
      if (signature->dupctx != ((void *)0))
        break;
    signature->dupctx = OSSL_FUNC_signature_dupctx(fns);
    break;
    case 18:
      if (signature->get_ctx_params != ((void *)0))
        break;
    signature->get_ctx_params = OSSL_FUNC_signature_get_ctx_params(fns);
    gparamfncnt++;
    break;
    case 19:
      if (signature->gettable_ctx_params != ((void *)0))
        break;
    signature->gettable_ctx_params = OSSL_FUNC_signature_gettable_ctx_params(fns);
    gparamfncnt++;
    break;
    case 20:
      if (signature->set_ctx_params != ((void *)0))
        break;
    signature->set_ctx_params = OSSL_FUNC_signature_set_ctx_params(fns);
    sparamfncnt++;
    break;
    case 21:
      if (signature->settable_ctx_params != ((void *)0))
        break;
    signature->settable_ctx_params = OSSL_FUNC_signature_settable_ctx_params(fns);
    sparamfncnt++;
    break;
    case 22:
      if (signature->get_ctx_md_params != ((void *)0))
        break;
    signature->get_ctx_md_params = OSSL_FUNC_signature_get_ctx_md_params(fns);
    gmdparamfncnt++;
    break;
    case 23:
      if (signature->gettable_ctx_md_params != ((void *)0))
        break;
    signature->gettable_ctx_md_params = OSSL_FUNC_signature_gettable_ctx_md_params(fns);
    gmdparamfncnt++;
    break;
    case 24:
      if (signature->set_ctx_md_params != ((void *)0))
        break;
    signature->set_ctx_md_params = OSSL_FUNC_signature_set_ctx_md_params(fns);
    smdparamfncnt++;
    break;
    case 25:
      if (signature->settable_ctx_md_params != ((void *)0))
        break;
    signature->settable_ctx_md_params = OSSL_FUNC_signature_settable_ctx_md_params(fns);
    smdparamfncnt++;
    break;
    case 26:
      if (signature->query_key_types != ((void *)0))
        break;
    signature->query_key_types = OSSL_FUNC_signature_query_key_types(fns);
    break;
    }
  }
  valid = 1;
  if (ctxfncnt != 2) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 311, __func__), ERR_set_error)(6, 193, "missing %s newctx or freectx:%s", signature->type_name, desc);
    valid = 0;
  }
  if (valid && ((gparamfncnt != 0 && gparamfncnt != 2) || (sparamfncnt != 0 && sparamfncnt != 2) || (gmdparamfncnt != 0 && gmdparamfncnt != 2) || (smdparamfncnt != 0 && smdparamfncnt != 2))) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 325, __func__), ERR_set_error)(6, 193, "missing %s params getter or setter:%s", signature->type_name, desc);
    valid = 0;
  }
  if (valid && initfncnt == 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 330, __func__), ERR_set_error)(6, 193, "missing %s init:%s", signature->type_name, desc);
    valid = 0;
  }
  if (valid && ((signature->sign_init != ((void *)0) && signature->sign == ((void *)0)) || (signature->sign_message_init != ((void *)0) && signature->sign == ((void *)0) && (signature->sign_message_update == ((void *)0) || signature->sign_message_final == ((void *)0))))) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 344, __func__), ERR_set_error)(6, 193, "missing %s signing function:%s", signature->type_name, desc);
    valid = 0;
  }
  if (valid && (signature->sign != ((void *)0) || signature->sign_message_update != ((void *)0) || signature->sign_message_final != ((void *)0)) && signature->sign_init == ((void *)0) && signature->sign_message_init == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 355, __func__), ERR_set_error)(6, 193, "missing %s sign_init or sign_message_init:%s", signature->type_name, desc);
    valid = 0;
  }
  if (valid && ((signature->verify_init != ((void *)0) && signature->verify == ((void *)0)) || (signature->verify_message_init != ((void *)0) && signature->verify == ((void *)0) && (signature->verify_message_update == ((void *)0) || signature->verify_message_final == ((void *)0))))) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 368, __func__), ERR_set_error)(6, 193, "missing %s verification function:%s", signature->type_name, desc);
    valid = 0;
  }
  if (valid && (signature->verify != ((void *)0) || signature->verify_message_update != ((void *)0) || signature->verify_message_final != ((void *)0)) && signature->verify_init == ((void *)0) && signature->verify_message_init == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 378, __func__), ERR_set_error)(6, 193, "missing %s verify_init or verify_message_init:%s", signature->type_name, desc);
    valid = 0;
  }
  if (valid && (signature->verify_recover_init != ((void *)0)) && (signature->verify_recover == ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 389, __func__), ERR_set_error)(6, 193, "missing %s verify_recover:%s", signature->type_name, desc);
    valid = 0;
  }
  if (valid && (signature->digest_sign_init != ((void *)0) && signature->digest_sign == ((void *)0) && (signature->digest_sign_update == ((void *)0) || signature->digest_sign_final == ((void *)0)))) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 400, __func__), ERR_set_error)(6, 193, "missing %s digest_sign function:%s", signature->type_name, desc);
    valid = 0;
  }
  if (valid && ((signature->digest_verify_init != ((void *)0) && signature->digest_verify == ((void *)0) && (signature->digest_verify_update == ((void *)0) || signature->digest_verify_final == ((void *)0))))) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 411, __func__), ERR_set_error)(6, 193, "missing %s digest_verify function:%s", signature->type_name, desc);
    valid = 0;
  }
  if (!valid)
    goto err;
  if ((signature->digest_sign != ((void *)0) || signature->digest_sign_update != ((void *)0) || signature->digest_sign_final != ((void *)0)) && signature->digest_sign_init == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 424, __func__), ERR_set_error)(6, 193, "missing %s digest_sign_init:%s", signature->type_name, desc);
    goto err;
  }
  if ((signature->digest_verify != ((void *)0) || signature->digest_verify_update != ((void *)0) || signature->digest_verify_final != ((void *)0)) && signature->digest_verify_init == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 434, __func__), ERR_set_error)(6, 193, "missing %s digest_verify_init:%s", signature->type_name, desc);
    goto err;
  }
  if ((signature->sign_message_update == ((void *)0)) != (signature->sign_message_final == ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 440, __func__), ERR_set_error)(6, 193, "only one of %s message signing update and final available:%s", signature->type_name, desc);
    goto err;
  }
  if ((signature->verify_message_update == ((void *)0)) != (signature->verify_message_final == ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 446, __func__), ERR_set_error)(6, 193, "only one of %s message verification update and final available:%s", signature->type_name, desc);
    goto err;
  }
  if ((signature->digest_sign_update == ((void *)0)) != (signature->digest_sign_final == ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 452, __func__), ERR_set_error)(6, 193, "only one of %s digest signing update and final available:%s", signature->type_name, desc);
    goto err;
  }
  if ((signature->digest_verify_update == ((void *)0)) != (signature->digest_verify_final == ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 458, __func__), ERR_set_error)(6, 193, "only one of %s digest verification update and final available:%s", signature->type_name, desc);
    goto err;
  }
  return signature;
  err:
  evp_signature_free(signature);
  return ((void *)0);
}

c_fn void EVP_SIGNATURE_free(EVP_SIGNATURE * signature) {
  if (signature != ((void *)0) && (signature->no_store != 0))
    evp_signature_free(signature);
}

c_fn int EVP_SIGNATURE_up_ref(EVP_SIGNATURE * signature) {
  if (signature->no_store != 0)
    return evp_signature_up_ref(signature);
  return 1;
}

c_fn OSSL_PROVIDER * EVP_SIGNATURE_get0_provider(const EVP_SIGNATURE * signature) {
  return signature->prov;
}

c_fn EVP_SIGNATURE * EVP_SIGNATURE_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties) {
  return evp_generic_fetch(ctx, 12, algorithm, properties, evp_signature_from_algorithm, evp_signature_up_ref, evp_signature_free);
}

c_fn EVP_SIGNATURE * evp_signature_fetch_from_prov(OSSL_PROVIDER * prov, const char * algorithm, const char * properties) {
  return evp_generic_fetch_from_prov(prov, 12, algorithm, properties, evp_signature_from_algorithm, evp_signature_up_ref, evp_signature_free);
}

c_fn int EVP_SIGNATURE_is_a(const EVP_SIGNATURE * signature, const char * name) {
  return signature != ((void *)0) && evp_is_a(signature->prov, signature->name_id, ((void *)0), name);
}

c_fn int EVP_SIGNATURE_has_message_update(const EVP_SIGNATURE * signature) {
  return signature->verify_message_update != ((void *)0) && signature->sign_message_update != ((void *)0);
}

c_fn int evp_signature_get_number(const EVP_SIGNATURE * signature) {
  return signature->name_id;
}

c_fn const char * EVP_SIGNATURE_get0_name(const EVP_SIGNATURE * signature) {
  return signature->type_name;
}

c_fn const char * EVP_SIGNATURE_get0_description(const EVP_SIGNATURE * signature) {
  return signature->description;
}

c_fn void EVP_SIGNATURE_do_all_provided(OSSL_LIB_CTX * libctx, void (*fn)(EVP_SIGNATURE *, void *), void * arg) {
  struct EVP_SIGNATURE_do_all_provided_thunk t;
  t.fn = fn;
  t.arg = arg;
  evp_generic_do_all(libctx, 12, EVP_SIGNATURE_do_all_provided_thunk, &t, evp_signature_from_algorithm, evp_signature_up_ref, evp_signature_free);
}

c_fn int EVP_SIGNATURE_names_do_all(const EVP_SIGNATURE * signature, void (*fn)(const char *, void *), void * data) {
  if (signature->prov != ((void *)0))
    return evp_names_do_all(signature->prov, signature->name_id, fn, data);
  return 1;
}

c_fn const OSSL_PARAM * EVP_SIGNATURE_gettable_ctx_params(const EVP_SIGNATURE * sig) {
  void * provctx;
  if (sig == ((void *)0) || sig->gettable_ctx_params == ((void *)0))
    return ((void *)0);
  provctx = ossl_provider_ctx(EVP_SIGNATURE_get0_provider(sig));
  return sig->gettable_ctx_params(((void *)0), provctx);
}

c_fn const OSSL_PARAM * EVP_SIGNATURE_settable_ctx_params(const EVP_SIGNATURE * sig) {
  void * provctx;
  if (sig == ((void *)0) || sig->settable_ctx_params == ((void *)0))
    return ((void *)0);
  provctx = ossl_provider_ctx(EVP_SIGNATURE_get0_provider(sig));
  return sig->settable_ctx_params(((void *)0), provctx);
}

c_fn static int evp_pkey_signature_init(EVP_PKEY_CTX * ctx, EVP_SIGNATURE * signature, int operation, const OSSL_PARAM * params) {
  const char * desc;
  int ret = 0;
  void * provkey = ((void *)0);
  EVP_KEYMGMT * tmp_keymgmt = ((void *)0);
  const OSSL_PROVIDER * tmp_prov = ((void *)0);
  const char * supported_sig = ((void *)0);
  int iter;
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 603, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  evp_pkey_ctx_free_old_ops(ctx);
  ctx->operation = operation;
  if (signature != ((void *)0)) {
    EVP_KEYMGMT * tmp_keymgmt_tofree = ((void *)0);
    if (ctx->pkey == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 619, __func__), ERR_set_error)((6), (154), ((void *)0));
      goto err;
    }
    tmp_prov = EVP_SIGNATURE_get0_provider(signature);
    tmp_keymgmt_tofree = tmp_keymgmt = evp_keymgmt_fetch_from_prov((OSSL_PROVIDER *)tmp_prov, EVP_KEYMGMT_get0_name(ctx->keymgmt), ctx->propquery);
    if (tmp_keymgmt != ((void *)0))
      provkey = evp_pkey_export_to_provider(ctx->pkey, ctx->libctx, &tmp_keymgmt, ctx->propquery);
    if (tmp_keymgmt == ((void *)0))
      EVP_KEYMGMT_free(tmp_keymgmt_tofree);
    if (provkey == ((void *)0))
      goto end;
    if (signature->query_key_types != ((void *)0)) {
      const char * * keytypes;
      keytypes = signature->query_key_types();
      for (; *keytypes != ((void *)0); keytypes++)
        if (EVP_PKEY_CTX_is_a(ctx, *keytypes))
          break;
      if (*keytypes == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 660, __func__), ERR_set_error)((6), (228), ((void *)0));
        ret = -2;
        goto end;
      }
    } else {
      const char * keytype = EVP_KEYMGMT_get0_name(ctx->keymgmt);
      int ok = EVP_SIGNATURE_is_a(signature, keytype);
      if (!ok) {
        const char * signame = evp_keymgmt_util_query_operation_name(ctx->keymgmt, 12);
        ok = EVP_SIGNATURE_is_a(signature, signame);
      }
      if (!ok) {
        (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 687, __func__), ERR_set_error)((6), (228), ((void *)0));
        ret = -2;
        goto end;
      }
    }
    if (!EVP_SIGNATURE_up_ref(signature))
      goto err;
  } else {
    ERR_set_mark();
    if ((ctx)->keymgmt == ((void *)0))
      goto notsupported;
    if (ctx->pkey == ((void *)0)) {
      ERR_clear_last_mark();
      (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 704, __func__), ERR_set_error)((6), (154), ((void *)0));
      goto err;
    }
    if (!__builtin_expect(!!((ctx->pkey->keymgmt == ((void *)0) || ctx->pkey->keymgmt == ctx->keymgmt) != 0), 1)) {
      ERR_clear_last_mark();
      (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 714, __func__), ERR_set_error)((6), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    supported_sig = evp_keymgmt_util_query_operation_name(ctx->keymgmt, 12);
    if (supported_sig == ((void *)0)) {
      ERR_clear_last_mark();
      (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 722, __func__), ERR_set_error)((6), (134), ((void *)0));
      goto err;
    }
    for (iter = 1; iter < 3 && provkey == ((void *)0); iter++) {
      EVP_KEYMGMT * tmp_keymgmt_tofree = ((void *)0);
      EVP_SIGNATURE_free(signature);
      signature = ((void *)0);
      EVP_KEYMGMT_free(tmp_keymgmt);
      tmp_keymgmt = ((void *)0);
      switch (iter) {
      case 1:
        signature = EVP_SIGNATURE_fetch(ctx->libctx, supported_sig, ctx->propquery);
      if (signature != ((void *)0))
        tmp_prov = EVP_SIGNATURE_get0_provider(signature);
      break;
      case 2:
        tmp_prov = EVP_KEYMGMT_get0_provider(ctx->keymgmt);
      signature = evp_signature_fetch_from_prov((OSSL_PROVIDER *)tmp_prov, supported_sig, ctx->propquery);
      if (signature == ((void *)0))
        goto notsupported;
      break;
      }
      if (signature == ((void *)0))
        continue;
      tmp_keymgmt_tofree = tmp_keymgmt = evp_keymgmt_fetch_from_prov((OSSL_PROVIDER *)tmp_prov, EVP_KEYMGMT_get0_name(ctx->keymgmt), ctx->propquery);
      if (tmp_keymgmt != ((void *)0))
        provkey = evp_pkey_export_to_provider(ctx->pkey, ctx->libctx, &tmp_keymgmt, ctx->propquery);
      if (tmp_keymgmt == ((void *)0))
        EVP_KEYMGMT_free(tmp_keymgmt_tofree);
    }
    if (provkey == ((void *)0)) {
      EVP_SIGNATURE_free(signature);
      goto notsupported;
    }
    ERR_pop_to_mark();
  }
  ctx->op.sig.signature = signature;
  desc = signature->description != ((void *)0) ? signature->description : "";
  ctx->op.sig.algctx = signature->newctx(ossl_provider_ctx(signature->prov), ctx->propquery);
  if (ctx->op.sig.algctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 809, __func__), ERR_set_error)((6), (134), ((void *)0));
    goto err;
  }
  switch (operation) {
  case (1 << 4):
    if (signature->sign_init == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 816, __func__), ERR_set_error)(6, 237, "%s sign_init:%s", signature->type_name, desc);
      ret = -2;
      goto err;
    }
  ret = signature->sign_init(ctx->op.sig.algctx, provkey, params);
  break;
  case (1 << 14):
    if (signature->sign_message_init == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 825, __func__), ERR_set_error)(6, 237, "%s sign_message_init:%s", signature->type_name, desc);
      ret = -2;
      goto err;
    }
  ret = signature->sign_message_init(ctx->op.sig.algctx, provkey, params);
  break;
  case (1 << 5):
    if (signature->verify_init == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 834, __func__), ERR_set_error)(6, 237, "%s verify_init:%s", signature->type_name, desc);
      ret = -2;
      goto err;
    }
  ret = signature->verify_init(ctx->op.sig.algctx, provkey, params);
  break;
  case (1 << 15):
    if (signature->verify_message_init == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 843, __func__), ERR_set_error)(6, 237, "%s verify_message_init:%s", signature->type_name, desc);
      ret = -2;
      goto err;
    }
  ret = signature->verify_message_init(ctx->op.sig.algctx, provkey, params);
  break;
  case (1 << 6):
    if (signature->verify_recover_init == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 852, __func__), ERR_set_error)(6, 237, "%s verify_recover_init:%s", signature->type_name, desc);
      ret = -2;
      goto err;
    }
  ret = signature->verify_recover_init(ctx->op.sig.algctx, provkey, params);
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 860, __func__), ERR_set_error)((6), (134), ((void *)0));
  goto err;
  }
  if (ret <= 0) {
    signature->freectx(ctx->op.sig.algctx);
    ctx->op.sig.algctx = ((void *)0);
    goto err;
  }
  goto end;
  notsupported:
  ERR_pop_to_mark();
  EVP_KEYMGMT_free(tmp_keymgmt);
  tmp_keymgmt = ((void *)0);
  (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 880, __func__), ERR_set_error)((6), (150), ((void *)0));
  return -2;
  end:
  if (ret > 0)
    ret = evp_pkey_ctx_use_cached_data(ctx);
  EVP_KEYMGMT_free(tmp_keymgmt);
  return ret;
  err:
  evp_pkey_ctx_free_old_ops(ctx);
  ctx->operation = 0;
  EVP_KEYMGMT_free(tmp_keymgmt);
  return ret;
}

c_fn int EVP_PKEY_sign_init(EVP_PKEY_CTX * ctx) {
  return evp_pkey_signature_init(ctx, ((void *)0), (1 << 4), ((void *)0));
}

c_fn int EVP_PKEY_sign_init_ex(EVP_PKEY_CTX * ctx, const OSSL_PARAM * params) {
  return evp_pkey_signature_init(ctx, ((void *)0), (1 << 4), params);
}

c_fn int EVP_PKEY_sign_init_ex2(EVP_PKEY_CTX * ctx, EVP_SIGNATURE * algo, const OSSL_PARAM * params) {
  return evp_pkey_signature_init(ctx, algo, (1 << 4), params);
}

c_fn int EVP_PKEY_sign_message_init(EVP_PKEY_CTX * ctx, EVP_SIGNATURE * algo, const OSSL_PARAM * params) {
  return evp_pkey_signature_init(ctx, algo, (1 << 14), params);
}

c_fn int EVP_PKEY_sign_message_update(EVP_PKEY_CTX * ctx, const unsigned char * in, size_t inlen) {
  EVP_SIGNATURE * signature;
  const char * desc;
  int ret;
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 928, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  if (ctx->operation != (1 << 14)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 933, __func__), ERR_set_error)((6), (151), ((void *)0));
    return -1;
  }
  signature = ctx->op.sig.signature;
  desc = signature->description != ((void *)0) ? signature->description : "";
  if (signature->sign_message_update == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 940, __func__), ERR_set_error)(6, 237, "%s sign_message_update:%s", signature->type_name, desc);
    return -2;
  }
  ret = signature->sign_message_update(ctx->op.sig.algctx, in, inlen);
  if (ret <= 0)
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 947, __func__), ERR_set_error)(6, 234, "%s sign_message_update:%s", signature->type_name, desc);
  return ret;
}

c_fn int EVP_PKEY_sign_message_final(EVP_PKEY_CTX * ctx, unsigned char * sig, size_t * siglen) {
  EVP_SIGNATURE * signature;
  const char * desc;
  int ret;
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 960, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  if (ctx->operation != (1 << 14)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 965, __func__), ERR_set_error)((6), (151), ((void *)0));
    return -1;
  }
  signature = ctx->op.sig.signature;
  desc = signature->description != ((void *)0) ? signature->description : "";
  if (signature->sign_message_final == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 972, __func__), ERR_set_error)(6, 237, "%s sign_message_final:%s", signature->type_name, desc);
    return -2;
  }
  ret = signature->sign_message_final(ctx->op.sig.algctx, sig, siglen, (sig == ((void *)0)) ? 0 : *siglen);
  if (ret <= 0)
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 980, __func__), ERR_set_error)(6, 234, "%s sign_message_final:%s", signature->type_name, desc);
  return ret;
}

c_fn int EVP_PKEY_sign(EVP_PKEY_CTX * ctx, unsigned char * sig, size_t * siglen, const unsigned char * tbs, size_t tbslen) {
  EVP_SIGNATURE * signature;
  const char * desc;
  int ret;
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 994, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  if (ctx->operation != (1 << 4) && ctx->operation != (1 << 14)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 1000, __func__), ERR_set_error)((6), (151), ((void *)0));
    return -1;
  }
  if (ctx->op.sig.algctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 1005, __func__), ERR_set_error)((6), (150), ((void *)0));
    return -2;
  }
  signature = ctx->op.sig.signature;
  desc = signature->description != ((void *)0) ? signature->description : "";
  if (signature->sign == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 1012, __func__), ERR_set_error)(6, 237, "%s sign:%s", signature->type_name, desc);
    return -2;
  }
  ret = signature->sign(ctx->op.sig.algctx, sig, siglen, (sig == ((void *)0)) ? 0 : *siglen, tbs, tbslen);
  if (ret <= 0)
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 1020, __func__), ERR_set_error)(6, 234, "%s sign:%s", signature->type_name, desc);
  return ret;
}

c_fn int EVP_PKEY_verify_init(EVP_PKEY_CTX * ctx) {
  return evp_pkey_signature_init(ctx, ((void *)0), (1 << 5), ((void *)0));
}

c_fn int EVP_PKEY_verify_init_ex(EVP_PKEY_CTX * ctx, const OSSL_PARAM * params) {
  return evp_pkey_signature_init(ctx, ((void *)0), (1 << 5), params);
}

c_fn int EVP_PKEY_verify_init_ex2(EVP_PKEY_CTX * ctx, EVP_SIGNATURE * algo, const OSSL_PARAM * params) {
  return evp_pkey_signature_init(ctx, algo, (1 << 5), params);
}

c_fn int EVP_PKEY_verify_message_init(EVP_PKEY_CTX * ctx, EVP_SIGNATURE * algo, const OSSL_PARAM * params) {
  return evp_pkey_signature_init(ctx, algo, (1 << 15), params);
}

c_fn int EVP_PKEY_CTX_set_signature(EVP_PKEY_CTX * ctx, const unsigned char * sig, size_t siglen) {
  OSSL_PARAM sig_params[2];
  OSSL_PARAM * p = sig_params;
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 1053, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  *p++ = OSSL_PARAM_construct_octet_string(OSSL_SIGNATURE_PARAM_signature, (char *)sig, siglen);
  *p = OSSL_PARAM_construct_end();
  return EVP_PKEY_CTX_set_params(ctx, sig_params);
}

c_fn int EVP_PKEY_verify_message_update(EVP_PKEY_CTX * ctx, const unsigned char * in, size_t inlen) {
  EVP_SIGNATURE * signature;
  const char * desc;
  int ret;
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 1076, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  if (ctx->operation != (1 << 15)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 1081, __func__), ERR_set_error)((6), (151), ((void *)0));
    return -1;
  }
  signature = ctx->op.sig.signature;
  desc = signature->description != ((void *)0) ? signature->description : "";
  if (signature->verify_message_update == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 1088, __func__), ERR_set_error)(6, 237, "%s verify_message_update:%s", signature->type_name, desc);
    return -2;
  }
  ret = signature->verify_message_update(ctx->op.sig.algctx, in, inlen);
  if (ret <= 0)
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 1095, __func__), ERR_set_error)(6, 234, "%s verify_message_update:%s", signature->type_name, desc);
  return ret;
}

c_fn int EVP_PKEY_verify_message_final(EVP_PKEY_CTX * ctx) {
  EVP_SIGNATURE * signature;
  const char * desc;
  int ret;
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 1107, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  if (ctx->operation != (1 << 15)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 1112, __func__), ERR_set_error)((6), (151), ((void *)0));
    return -1;
  }
  signature = ctx->op.sig.signature;
  desc = signature->description != ((void *)0) ? signature->description : "";
  if (signature->verify_message_final == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 1119, __func__), ERR_set_error)(6, 237, "%s verify_message_final:%s", signature->type_name, desc);
    return -2;
  }
  ret = signature->verify_message_final(ctx->op.sig.algctx);
  if (ret <= 0)
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 1127, __func__), ERR_set_error)(6, 234, "%s verify_message_final:%s", signature->type_name, desc);
  return ret;
}

c_fn int EVP_PKEY_verify(EVP_PKEY_CTX * ctx, const unsigned char * sig, size_t siglen, const unsigned char * tbs, size_t tbslen) {
  EVP_SIGNATURE * signature;
  const char * desc;
  int ret;
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 1141, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  if (ctx->operation != (1 << 5) && ctx->operation != (1 << 15)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 1147, __func__), ERR_set_error)((6), (151), ((void *)0));
    return -1;
  }
  if (ctx->op.sig.algctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 1152, __func__), ERR_set_error)((6), (150), ((void *)0));
    return -2;
  }
  signature = ctx->op.sig.signature;
  desc = signature->description != ((void *)0) ? signature->description : "";
  if (signature->verify == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 1159, __func__), ERR_set_error)(6, 237, "%s verify:%s", signature->type_name, desc);
    return -2;
  }
  ret = ctx->op.sig.signature->verify(ctx->op.sig.algctx, sig, siglen, tbs, tbslen);
  if (ret <= 0)
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 1167, __func__), ERR_set_error)(6, 234, "%s verify:%s", signature->type_name, desc);
  return ret;
}

c_fn int EVP_PKEY_verify_recover_init(EVP_PKEY_CTX * ctx) {
  return evp_pkey_signature_init(ctx, ((void *)0), (1 << 6), ((void *)0));
}

c_fn int EVP_PKEY_verify_recover_init_ex(EVP_PKEY_CTX * ctx, const OSSL_PARAM * params) {
  return evp_pkey_signature_init(ctx, ((void *)0), (1 << 6), params);
}

c_fn int EVP_PKEY_verify_recover_init_ex2(EVP_PKEY_CTX * ctx, EVP_SIGNATURE * algo, const OSSL_PARAM * params) {
  return evp_pkey_signature_init(ctx, algo, (1 << 6), params);
}

c_fn int EVP_PKEY_verify_recover(EVP_PKEY_CTX * ctx, unsigned char * rout, size_t * routlen, const unsigned char * sig, size_t siglen) {
  EVP_SIGNATURE * signature;
  const char * desc;
  int ret;
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 1199, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  if (ctx->operation != (1 << 6)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 1204, __func__), ERR_set_error)((6), (151), ((void *)0));
    return -1;
  }
  if (ctx->op.sig.algctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 1209, __func__), ERR_set_error)((6), (150), ((void *)0));
    return -2;
  }
  signature = ctx->op.sig.signature;
  desc = signature->description != ((void *)0) ? signature->description : "";
  if (signature->verify_recover == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 1216, __func__), ERR_set_error)(6, 237, "%s verify_recover:%s", signature->type_name, desc);
    return -2;
  }
  ret = signature->verify_recover(ctx->op.sig.algctx, rout, routlen, (rout == ((void *)0) ? 0 : *routlen), sig, siglen);
  if (ret <= 0)
    (ERR_new(), ERR_set_debug("crypto/evp/signature.c", 1224, __func__), ERR_set_error)(6, 234, "%s verify_recover:%s", signature->type_name, desc);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.Signature
