import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.Exchange

open C99

c_tu_begin sourceTU "crypto/evp/exchange.c"


c_typedef unsigned long size_t;

c_global extern const char *const OSSL_SKEY_PARAM_raw_bytes;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_skey_st;

c_typedef struct evp_skey_st EVP_SKEY;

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

c_fwd struct evp_skeymgmt_st;

c_typedef struct evp_skeymgmt_st EVP_SKEYMGMT;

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

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_typedef_fn void OSSL_FUNC_skeymgmt_free_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_skeymgmt_imp_settable_params_fn(void *);

c_typedef_fn void * OSSL_FUNC_skeymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_skeymgmt_export_fn(void *, int, OSSL_CALLBACK *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_skeymgmt_gen_settable_params_fn(void *);

c_typedef_fn void * OSSL_FUNC_skeymgmt_generate_fn(void *, const OSSL_PARAM *);

c_typedef_fn const char * OSSL_FUNC_skeymgmt_get_key_id_fn(void *);

c_typedef_fn int OSSL_FUNC_skeymgmt_get_local_keyid_fn(void *, const unsigned char * *, size_t *);

c_typedef_fn int OSSL_FUNC_skeymgmt_get_algorithm_id_fn(void *, const unsigned char * *, size_t *, const unsigned char * *, size_t *);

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

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keyexch_newctx_fn * OSSL_FUNC_keyexch_newctx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keyexch_newctx_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_keyexch_init_fn(void *, void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keyexch_init_fn * OSSL_FUNC_keyexch_init(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keyexch_init_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_keyexch_derive_fn(void *, unsigned char *, size_t *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keyexch_derive_fn * OSSL_FUNC_keyexch_derive(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keyexch_derive_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_keyexch_set_peer_fn(void *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keyexch_set_peer_fn * OSSL_FUNC_keyexch_set_peer(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keyexch_set_peer_fn *)opf->function;
}

c_typedef_fn void OSSL_FUNC_keyexch_freectx_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keyexch_freectx_fn * OSSL_FUNC_keyexch_freectx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keyexch_freectx_fn *)opf->function;
}

c_typedef_fn void * OSSL_FUNC_keyexch_dupctx_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keyexch_dupctx_fn * OSSL_FUNC_keyexch_dupctx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keyexch_dupctx_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_keyexch_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keyexch_set_ctx_params_fn * OSSL_FUNC_keyexch_set_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keyexch_set_ctx_params_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keyexch_settable_ctx_params_fn(void *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keyexch_settable_ctx_params_fn * OSSL_FUNC_keyexch_settable_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keyexch_settable_ctx_params_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_keyexch_get_ctx_params_fn(void *, OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keyexch_get_ctx_params_fn * OSSL_FUNC_keyexch_get_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keyexch_get_ctx_params_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keyexch_gettable_ctx_params_fn(void *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keyexch_gettable_ctx_params_fn * OSSL_FUNC_keyexch_gettable_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keyexch_gettable_ctx_params_fn *)opf->function;
}

c_typedef_fn void * OSSL_FUNC_keyexch_derive_skey_fn(void *, const char *, void *, OSSL_FUNC_skeymgmt_import_fn *, size_t, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keyexch_derive_skey_fn * OSSL_FUNC_keyexch_derive_skey(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keyexch_derive_skey_fn *)opf->function;
}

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

c_proto int EVP_PKEY_set_type_by_keymgmt(EVP_PKEY * pkey, EVP_KEYMGMT * keymgmt);

c_proto EVP_PKEY * EVP_PKEY_new(void);

c_proto int EVP_PKEY_up_ref(EVP_PKEY * pkey);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto void EVP_KEYMGMT_free(EVP_KEYMGMT * keymgmt);

c_proto const OSSL_PROVIDER * EVP_KEYMGMT_get0_provider(const EVP_KEYMGMT * keymgmt);

c_proto const char * EVP_KEYMGMT_get0_name(const EVP_KEYMGMT * keymgmt);

c_proto EVP_SKEYMGMT * EVP_SKEYMGMT_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_SKEYMGMT_free(EVP_SKEYMGMT * keymgmt);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_new_from_pkey(OSSL_LIB_CTX * libctx, EVP_PKEY * pkey, const char * propquery);

c_proto void EVP_PKEY_CTX_free(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_derive_init_ex(EVP_PKEY_CTX * ctx, const OSSL_PARAM * params);

c_proto int EVP_PKEY_derive_set_peer_ex(EVP_PKEY_CTX * ctx, EVP_PKEY * peer, int validate_peer);

c_typedef_fn int EVP_PKEY_gen_cb(EVP_PKEY_CTX *);

c_proto int EVP_PKEY_public_check(EVP_PKEY_CTX * ctx);

c_proto void EVP_KEYEXCH_free(EVP_KEYEXCH * exchange);

c_proto EVP_KEYEXCH * EVP_KEYEXCH_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto OSSL_PROVIDER * EVP_KEYEXCH_get0_provider(const EVP_KEYEXCH * exchange);

c_proto EVP_SKEY * EVP_SKEY_import_SKEYMGMT(OSSL_LIB_CTX * libctx, EVP_SKEYMGMT * skeymgmt, int selection, const OSSL_PARAM * params);

c_proto void EVP_SKEY_free(EVP_SKEY * skey);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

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

c_proto int ossl_provider_up_ref(OSSL_PROVIDER * prov);

c_proto void ossl_provider_free(OSSL_PROVIDER * prov);

c_proto void * ossl_provider_ctx(const OSSL_PROVIDER * prov);

c_proto char * ossl_algorithm_get1_first_name(const OSSL_ALGORITHM * algo);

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

c_struct evp_skey_st {
  CRYPTO_REF_COUNT references;
  CRYPTO_RWLOCK * lock;
  void * keydata;
  EVP_SKEYMGMT * skeymgmt;
};

c_proto void * evp_pkey_export_to_provider(EVP_PKEY * pk, OSSL_LIB_CTX * libctx, EVP_KEYMGMT * * keymgmt, const char * propquery);

c_proto const char * evp_keymgmt_util_query_operation_name(EVP_KEYMGMT * keymgmt, int op_id);

c_proto void * evp_keymgmt_newdata(const EVP_KEYMGMT * keymgmt, const OSSL_PARAM * params);

c_proto EVP_KEYMGMT * evp_keymgmt_fetch_from_prov(OSSL_PROVIDER * prov, const char * name, const char * properties);

c_proto EVP_SKEY * evp_skey_alloc(EVP_SKEYMGMT * skeymgmt);

c_proto EVP_SKEYMGMT * evp_skeymgmt_fetch_from_prov(OSSL_PROVIDER * prov, const char * name, const char * properties);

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

c_proto void * evp_generic_fetch(OSSL_LIB_CTX * ctx, int operation_id, const char * name, const char * properties, void * (*new_method)(int, const OSSL_ALGORITHM *, OSSL_PROVIDER *, int), int (*up_ref_method)(void *), void (*free_method)(void *));

c_proto void * evp_generic_fetch_from_prov(OSSL_PROVIDER * prov, int operation_id, const char * name, const char * properties, void * (*new_method)(int, const OSSL_ALGORITHM *, OSSL_PROVIDER *, int), int (*up_ref_method)(void *), void (*free_method)(void *));

c_proto void evp_generic_do_all(OSSL_LIB_CTX * libctx, int operation_id, void (*user_fn)(void *, void *), void * user_arg, void * (*new_method)(int, const OSSL_ALGORITHM *, OSSL_PROVIDER *, int), int (*up_ref_method)(void *), void (*free_method)(void *));

c_proto EVP_KEYEXCH * evp_keyexch_fetch_from_prov(OSSL_PROVIDER * prov, const char * name, const char * properties);

c_proto void evp_pkey_ctx_free_old_ops(EVP_PKEY_CTX * ctx);

c_proto int evp_is_a(OSSL_PROVIDER * prov, int number, const char * legacy_name, const char * name);

c_proto int evp_names_do_all(OSSL_PROVIDER * prov, int number, void (*fn)(const char *, void *), void * data);

c_struct EVP_KEYEXCH_do_all_provided_thunk {
  void (*fn)(EVP_KEYEXCH *, void *);
  void * arg;
};

c_pp "__attribute__((unused))"
c_fn static inline void EVP_KEYEXCH_do_all_provided_thunk(void * method, void * arg) {
  struct EVP_KEYEXCH_do_all_provided_thunk * t = arg;
  (*t->fn)((EVP_KEYEXCH *)method, t->arg);
}

c_fn static void evp_keyexch_free(void * data) {
  EVP_KEYEXCH * exchange = (EVP_KEYEXCH *)data;
  int i;
  if (exchange == ((void *)0))
    return;
  CRYPTO_DOWN_REF(&exchange->refcnt, &i);
  if (i > 0)
    return;
  CRYPTO_free(exchange->type_name, "crypto/evp/exchange.c", 33);
  ossl_provider_free(exchange->prov);
  CRYPTO_FREE_REF(&exchange->refcnt);
  CRYPTO_free(exchange, "crypto/evp/exchange.c", 36);
}

c_fn static int evp_keyexch_up_ref(void * data) {
  EVP_KEYEXCH * exchange = (EVP_KEYEXCH *)data;
  int ref = 0;
  return CRYPTO_UP_REF(&exchange->refcnt, &ref);
}

c_fn static EVP_KEYEXCH * evp_keyexch_new(OSSL_PROVIDER * prov) {
  EVP_KEYEXCH * exchange = CRYPTO_zalloc((sizeof(EVP_KEYEXCH)), "crypto/evp/exchange.c", 49);
  if (exchange == ((void *)0))
    return ((void *)0);
  if (!CRYPTO_NEW_REF(&exchange->refcnt, 1) || !ossl_provider_up_ref(prov)) {
    CRYPTO_FREE_REF(&exchange->refcnt);
    CRYPTO_free(exchange, "crypto/evp/exchange.c", 57);
    return ((void *)0);
  }
  exchange->prov = prov;
  return exchange;
}

c_fn static void * evp_keyexch_from_algorithm(int name_id, const OSSL_ALGORITHM * algodef, OSSL_PROVIDER * prov, int no_store) {
  const OSSL_DISPATCH * fns = algodef->implementation;
  EVP_KEYEXCH * exchange = ((void *)0);
  int fncnt = 0;
  int sparamfncnt = 0;
  int gparamfncnt = 0;
  int derive_found = 0;
  if ((exchange = evp_keyexch_new(prov)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/exchange.c", 74, __func__), ERR_set_error)((6), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  exchange->name_id = name_id;
  exchange->no_store = no_store;
  if ((exchange->type_name = ossl_algorithm_get1_first_name(algodef)) == ((void *)0))
    goto err;
  exchange->description = algodef->algorithm_description;
  for (; fns->function_id != 0; fns++) {
    switch (fns->function_id) {
    case 1:
      if (exchange->newctx != ((void *)0))
        break;
    exchange->newctx = OSSL_FUNC_keyexch_newctx(fns);
    fncnt++;
    break;
    case 2:
      if (exchange->init != ((void *)0))
        break;
    exchange->init = OSSL_FUNC_keyexch_init(fns);
    fncnt++;
    break;
    case 4:
      if (exchange->set_peer != ((void *)0))
        break;
    exchange->set_peer = OSSL_FUNC_keyexch_set_peer(fns);
    break;
    case 3:
      if (exchange->derive != ((void *)0))
        break;
    exchange->derive = OSSL_FUNC_keyexch_derive(fns);
    derive_found = 1;
    break;
    case 5:
      if (exchange->freectx != ((void *)0))
        break;
    exchange->freectx = OSSL_FUNC_keyexch_freectx(fns);
    fncnt++;
    break;
    case 6:
      if (exchange->dupctx != ((void *)0))
        break;
    exchange->dupctx = OSSL_FUNC_keyexch_dupctx(fns);
    break;
    case 9:
      if (exchange->get_ctx_params != ((void *)0))
        break;
    exchange->get_ctx_params = OSSL_FUNC_keyexch_get_ctx_params(fns);
    gparamfncnt++;
    break;
    case 10:
      if (exchange->gettable_ctx_params != ((void *)0))
        break;
    exchange->gettable_ctx_params = OSSL_FUNC_keyexch_gettable_ctx_params(fns);
    gparamfncnt++;
    break;
    case 7:
      if (exchange->set_ctx_params != ((void *)0))
        break;
    exchange->set_ctx_params = OSSL_FUNC_keyexch_set_ctx_params(fns);
    sparamfncnt++;
    break;
    case 8:
      if (exchange->settable_ctx_params != ((void *)0))
        break;
    exchange->settable_ctx_params = OSSL_FUNC_keyexch_settable_ctx_params(fns);
    sparamfncnt++;
    break;
    case 11:
      if (exchange->derive_skey != ((void *)0))
        break;
    exchange->derive_skey = OSSL_FUNC_keyexch_derive_skey(fns);
    derive_found = 1;
    break;
    }
  }
  fncnt += derive_found;
  if (fncnt != 4 || (gparamfncnt != 0 && gparamfncnt != 2) || (sparamfncnt != 0 && sparamfncnt != 2)) {
    (ERR_new(), ERR_set_debug("crypto/evp/exchange.c", 166, __func__), ERR_set_error)((6), (193), ((void *)0));
    goto err;
  }
  return exchange;
  err:
  evp_keyexch_free(exchange);
  return ((void *)0);
}

c_fn void EVP_KEYEXCH_free(EVP_KEYEXCH * exchange) {
  if (exchange != ((void *)0) && (exchange->no_store != 0))
    evp_keyexch_free(exchange);
}

c_fn int EVP_KEYEXCH_up_ref(EVP_KEYEXCH * exchange) {
  if (exchange->no_store != 0)
    return evp_keyexch_up_ref(exchange);
  return 1;
}

c_fn OSSL_PROVIDER * EVP_KEYEXCH_get0_provider(const EVP_KEYEXCH * exchange) {
  return exchange->prov;
}

c_fn EVP_KEYEXCH * EVP_KEYEXCH_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties) {
  return evp_generic_fetch(ctx, 11, algorithm, properties, evp_keyexch_from_algorithm, evp_keyexch_up_ref, evp_keyexch_free);
}

c_fn EVP_KEYEXCH * evp_keyexch_fetch_from_prov(OSSL_PROVIDER * prov, const char * algorithm, const char * properties) {
  return evp_generic_fetch_from_prov(prov, 11, algorithm, properties, evp_keyexch_from_algorithm, evp_keyexch_up_ref, evp_keyexch_free);
}

c_fn int EVP_PKEY_derive_init(EVP_PKEY_CTX * ctx) {
  return EVP_PKEY_derive_init_ex(ctx, ((void *)0));
}

c_fn int EVP_PKEY_derive_init_ex(EVP_PKEY_CTX * ctx, const OSSL_PARAM * params) {
  int ret;
  void * provkey = ((void *)0);
  EVP_KEYEXCH * exchange = ((void *)0);
  EVP_KEYMGMT * tmp_keymgmt = ((void *)0);
  const OSSL_PROVIDER * tmp_prov = ((void *)0);
  const char * supported_exch = ((void *)0);
  int iter;
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/exchange.c", 239, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -2;
  }
  evp_pkey_ctx_free_old_ops(ctx);
  ctx->operation = (1 << 11);
  ERR_set_mark();
  if ((ctx)->keymgmt == ((void *)0))
    goto err;
  if (ctx->pkey == ((void *)0)) {
    EVP_PKEY * pkey = EVP_PKEY_new();
    if (pkey == ((void *)0) || !EVP_PKEY_set_type_by_keymgmt(pkey, ctx->keymgmt) || (pkey->keydata = evp_keymgmt_newdata(ctx->keymgmt, ((void *)0))) == ((void *)0)) {
      ERR_clear_last_mark();
      EVP_PKEY_free(pkey);
      (ERR_new(), ERR_set_debug("crypto/evp/exchange.c", 263, __func__), ERR_set_error)((6), (134), ((void *)0));
      goto err;
    }
    ctx->pkey = pkey;
  }
  if (!__builtin_expect(!!((ctx->pkey->keymgmt == ((void *)0) || ctx->pkey->keymgmt == ctx->keymgmt) != 0), 1)) {
    ERR_clear_last_mark();
    (ERR_new(), ERR_set_debug("crypto/evp/exchange.c", 275, __func__), ERR_set_error)((6), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  supported_exch = evp_keymgmt_util_query_operation_name(ctx->keymgmt, 11);
  if (supported_exch == ((void *)0)) {
    ERR_clear_last_mark();
    (ERR_new(), ERR_set_debug("crypto/evp/exchange.c", 282, __func__), ERR_set_error)((6), (134), ((void *)0));
    goto err;
  }
  for (iter = 1, provkey = ((void *)0); iter < 3 && provkey == ((void *)0); iter++) {
    EVP_KEYMGMT * tmp_keymgmt_tofree = ((void *)0);
    EVP_KEYEXCH_free(exchange);
    exchange = ((void *)0);
    EVP_KEYMGMT_free(tmp_keymgmt);
    tmp_keymgmt = ((void *)0);
    switch (iter) {
    case 1:
      exchange = EVP_KEYEXCH_fetch(ctx->libctx, supported_exch, ctx->propquery);
    if (exchange != ((void *)0))
      tmp_prov = EVP_KEYEXCH_get0_provider(exchange);
    break;
    case 2:
      tmp_prov = EVP_KEYMGMT_get0_provider(ctx->keymgmt);
    exchange = evp_keyexch_fetch_from_prov((OSSL_PROVIDER *)tmp_prov, supported_exch, ctx->propquery);
    if (exchange == ((void *)0)) {
      ERR_pop_to_mark();
      (ERR_new(), ERR_set_debug("crypto/evp/exchange.c", 328, __func__), ERR_set_error)((6), (150), ((void *)0));
      return -2;
    }
    break;
    }
    if (exchange == ((void *)0))
      continue;
    tmp_keymgmt_tofree = tmp_keymgmt = evp_keymgmt_fetch_from_prov((OSSL_PROVIDER *)tmp_prov, EVP_KEYMGMT_get0_name(ctx->keymgmt), ctx->propquery);
    if (tmp_keymgmt != ((void *)0))
      provkey = evp_pkey_export_to_provider(ctx->pkey, ctx->libctx, &tmp_keymgmt, ctx->propquery);
    if (tmp_keymgmt == ((void *)0))
      EVP_KEYMGMT_free(tmp_keymgmt_tofree);
  }
  if (provkey == ((void *)0)) {
    ERR_pop_to_mark();
    EVP_KEYEXCH_free(exchange);
    (ERR_new(), ERR_set_debug("crypto/evp/exchange.c", 358, __func__), ERR_set_error)((6), (150), ((void *)0));
    return -2;
  }
  ERR_pop_to_mark();
  ctx->op.kex.exchange = exchange;
  ctx->op.kex.algctx = exchange->newctx(ossl_provider_ctx(exchange->prov));
  if (ctx->op.kex.algctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/exchange.c", 372, __func__), ERR_set_error)((6), (134), ((void *)0));
    goto err;
  }
  ;
  ret = exchange->init(ctx->op.kex.algctx, provkey, params);
  EVP_KEYMGMT_free(tmp_keymgmt);
  return ret ? 1 : 0;
  err:
  evp_pkey_ctx_free_old_ops(ctx);
  ctx->operation = 0;
  EVP_KEYMGMT_free(tmp_keymgmt);
  return 0;
}

c_fn int EVP_PKEY_derive_set_peer_ex(EVP_PKEY_CTX * ctx, EVP_PKEY * peer, int validate_peer) {
  int ret = 0;
  int check;
  void * provkey = ((void *)0);
  EVP_PKEY_CTX * check_ctx = ((void *)0);
  EVP_KEYMGMT * tmp_keymgmt = ((void *)0);
  EVP_KEYMGMT * tmp_keymgmt_tofree = ((void *)0);
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/exchange.c", 398, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  if (!(((ctx)->operation & ((1 << 11))) != 0) || ctx->op.kex.algctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/exchange.c", 403, __func__), ERR_set_error)((6), (150), ((void *)0));
    return -2;
  }
  if (ctx->op.kex.exchange->set_peer == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/exchange.c", 408, __func__), ERR_set_error)((6), (150), ((void *)0));
    return -2;
  }
  if (validate_peer) {
    check_ctx = EVP_PKEY_CTX_new_from_pkey(ctx->libctx, peer, ctx->propquery);
    if (check_ctx == ((void *)0))
      return -1;
    check = EVP_PKEY_public_check(check_ctx);
    EVP_PKEY_CTX_free(check_ctx);
    if (check <= 0)
      return -1;
  }
  tmp_keymgmt_tofree = tmp_keymgmt = evp_keymgmt_fetch_from_prov((OSSL_PROVIDER *)EVP_KEYEXCH_get0_provider(ctx->op.kex.exchange), EVP_KEYMGMT_get0_name(ctx->keymgmt), ctx->propquery);
  if (tmp_keymgmt == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/exchange.c", 436, __func__), ERR_set_error)((6), (199), ((void *)0));
    return -1;
  }
  provkey = evp_pkey_export_to_provider(peer, ctx->libctx, &tmp_keymgmt, ctx->propquery);
  EVP_KEYMGMT_free(tmp_keymgmt_tofree);
  if (provkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/exchange.c", 446, __func__), ERR_set_error)((6), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  ret = ctx->op.kex.exchange->set_peer(ctx->op.kex.algctx, provkey);
  if (ret <= 0)
    return ret;
  if (!EVP_PKEY_up_ref(peer))
    return -1;
  EVP_PKEY_free(ctx->peerkey);
  ctx->peerkey = peer;
  return 1;
}

c_fn int EVP_PKEY_derive_set_peer(EVP_PKEY_CTX * ctx, EVP_PKEY * peer) {
  return EVP_PKEY_derive_set_peer_ex(ctx, peer, 1);
}

c_fn int EVP_PKEY_derive(EVP_PKEY_CTX * ctx, unsigned char * key, size_t * pkeylen) {
  int ret;
  if (ctx == ((void *)0) || pkeylen == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/exchange.c", 472, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  if (!(((ctx)->operation & ((1 << 11))) != 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/exchange.c", 477, __func__), ERR_set_error)((6), (151), ((void *)0));
    return -1;
  }
  if (ctx->op.kex.algctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/exchange.c", 482, __func__), ERR_set_error)((6), (150), ((void *)0));
    return -2;
  }
  ret = ctx->op.kex.exchange->derive(ctx->op.kex.algctx, key, pkeylen, key != ((void *)0) ? *pkeylen : 0);
  return ret;
}

c_fn EVP_SKEY * EVP_PKEY_derive_SKEY(EVP_PKEY_CTX * ctx, EVP_SKEYMGMT * mgmt, const char * key_type, const char * propquery, size_t keylen, const OSSL_PARAM * params) {
  EVP_SKEYMGMT * skeymgmt = ((void *)0);
  EVP_SKEY * ret = ((void *)0);
  if (ctx == ((void *)0) || key_type == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/exchange.c", 501, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if (!(((ctx)->operation & ((1 << 11))) != 0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/exchange.c", 506, __func__), ERR_set_error)((6), (151), ((void *)0));
    return ((void *)0);
  }
  if (ctx->op.kex.algctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/exchange.c", 511, __func__), ERR_set_error)(((6 | (2 << 18L))), ((268 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if (mgmt != ((void *)0)) {
    skeymgmt = mgmt;
  } else {
    skeymgmt = evp_skeymgmt_fetch_from_prov(ctx->op.kex.exchange->prov, key_type, propquery);
    if (skeymgmt == ((void *)0)) {
      skeymgmt = EVP_SKEYMGMT_fetch(ctx->libctx, key_type, propquery);
    }
    if (skeymgmt == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/exchange.c", 528, __func__), ERR_set_error)((6), ((269 | (2 << 18L))), ((void *)0));
      return ((void *)0);
    }
  }
  if (skeymgmt->prov != ctx->op.kex.exchange->prov || ctx->op.kex.exchange->derive_skey == ((void *)0)) {
    size_t tmplen = keylen;
    unsigned char * key = ((void *)0);
    OSSL_PARAM import_params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
    if (ctx->op.kex.exchange->derive == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/exchange.c", 540, __func__), ERR_set_error)(((6 | (2 << 18L))), ((268 | (2 << 18L))), ((void *)0));
      goto cleanup;
    }
    key = CRYPTO_zalloc(keylen, "crypto/evp/exchange.c", 544);
    if (key == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/exchange.c", 546, __func__), ERR_set_error)(((6 | (2 << 18L))), ((15 | (2 << 18L))), ((void *)0));
      goto cleanup;
    }
    if (!ctx->op.kex.exchange->derive(ctx->op.kex.algctx, key, &tmplen, tmplen)) {
      CRYPTO_free(key, "crypto/evp/exchange.c", 552);
      goto cleanup;
    }
    if (keylen != tmplen) {
      CRYPTO_free(key, "crypto/evp/exchange.c", 557);
      (ERR_new(), ERR_set_debug("crypto/evp/exchange.c", 558, __func__), ERR_set_error)(((6 | (2 << 18L))), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto cleanup;
    }
    import_params[0] = OSSL_PARAM_construct_octet_string(OSSL_SKEY_PARAM_raw_bytes, key, keylen);
    ret = EVP_SKEY_import_SKEYMGMT(ctx->libctx, skeymgmt, 2, import_params);
    CRYPTO_clear_free(key, keylen, "crypto/evp/exchange.c", 566);
    goto cleanup;
  }
  ret = evp_skey_alloc(skeymgmt);
  if (ret == ((void *)0))
    goto cleanup;
  ret->keydata = ctx->op.kex.exchange->derive_skey(ctx->op.kex.algctx, key_type, ossl_provider_ctx(skeymgmt->prov), skeymgmt->import, keylen, params);
  if (ret->keydata == ((void *)0)) {
    EVP_SKEY_free(ret);
    ret = ((void *)0);
    goto cleanup;
  }
  cleanup:
  if (mgmt != skeymgmt)
    EVP_SKEYMGMT_free(skeymgmt);
  return ret;
}

c_fn int evp_keyexch_get_number(const EVP_KEYEXCH * keyexch) {
  return keyexch->name_id;
}

c_fn const char * EVP_KEYEXCH_get0_name(const EVP_KEYEXCH * keyexch) {
  return keyexch->type_name;
}

c_fn const char * EVP_KEYEXCH_get0_description(const EVP_KEYEXCH * keyexch) {
  return keyexch->description;
}

c_fn int EVP_KEYEXCH_is_a(const EVP_KEYEXCH * keyexch, const char * name) {
  return keyexch != ((void *)0) && evp_is_a(keyexch->prov, keyexch->name_id, ((void *)0), name);
}

c_fn void EVP_KEYEXCH_do_all_provided(OSSL_LIB_CTX * libctx, void (*fn)(EVP_KEYEXCH *, void *), void * arg) {
  struct EVP_KEYEXCH_do_all_provided_thunk t;
  t.fn = fn;
  t.arg = arg;
  evp_generic_do_all(libctx, 11, EVP_KEYEXCH_do_all_provided_thunk, &t, evp_keyexch_from_algorithm, evp_keyexch_up_ref, evp_keyexch_free);
}

c_fn int EVP_KEYEXCH_names_do_all(const EVP_KEYEXCH * keyexch, void (*fn)(const char *, void *), void * data) {
  if (keyexch->prov != ((void *)0))
    return evp_names_do_all(keyexch->prov, keyexch->name_id, fn, data);
  return 1;
}

c_fn const OSSL_PARAM * EVP_KEYEXCH_gettable_ctx_params(const EVP_KEYEXCH * keyexch) {
  void * provctx;
  if (keyexch == ((void *)0) || keyexch->gettable_ctx_params == ((void *)0))
    return ((void *)0);
  provctx = ossl_provider_ctx(EVP_KEYEXCH_get0_provider(keyexch));
  return keyexch->gettable_ctx_params(((void *)0), provctx);
}

c_fn const OSSL_PARAM * EVP_KEYEXCH_settable_ctx_params(const EVP_KEYEXCH * keyexch) {
  void * provctx;
  if (keyexch == ((void *)0) || keyexch->settable_ctx_params == ((void *)0))
    return ((void *)0);
  provctx = ossl_provider_ctx(EVP_KEYEXCH_get0_provider(keyexch));
  return keyexch->settable_ctx_params(((void *)0), provctx);
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.Exchange
