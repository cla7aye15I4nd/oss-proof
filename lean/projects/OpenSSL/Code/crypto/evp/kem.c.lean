import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.Kem

open C99

c_tu_begin sourceTU "crypto/evp/kem.c"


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

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_kem_newctx_fn * OSSL_FUNC_kem_newctx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_kem_newctx_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_kem_encapsulate_init_fn(void *, void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_kem_encapsulate_init_fn * OSSL_FUNC_kem_encapsulate_init(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_kem_encapsulate_init_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_kem_auth_encapsulate_init_fn(void *, void *, void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_kem_auth_encapsulate_init_fn * OSSL_FUNC_kem_auth_encapsulate_init(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_kem_auth_encapsulate_init_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_kem_encapsulate_fn(void *, unsigned char *, size_t *, unsigned char *, size_t *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_kem_encapsulate_fn * OSSL_FUNC_kem_encapsulate(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_kem_encapsulate_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_kem_decapsulate_init_fn(void *, void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_kem_decapsulate_init_fn * OSSL_FUNC_kem_decapsulate_init(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_kem_decapsulate_init_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_kem_auth_decapsulate_init_fn(void *, void *, void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_kem_auth_decapsulate_init_fn * OSSL_FUNC_kem_auth_decapsulate_init(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_kem_auth_decapsulate_init_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_kem_decapsulate_fn(void *, unsigned char *, size_t *, const unsigned char *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_kem_decapsulate_fn * OSSL_FUNC_kem_decapsulate(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_kem_decapsulate_fn *)opf->function;
}

c_typedef_fn void OSSL_FUNC_kem_freectx_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_kem_freectx_fn * OSSL_FUNC_kem_freectx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_kem_freectx_fn *)opf->function;
}

c_typedef_fn void * OSSL_FUNC_kem_dupctx_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_kem_dupctx_fn * OSSL_FUNC_kem_dupctx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_kem_dupctx_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_kem_get_ctx_params_fn(void *, OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_kem_get_ctx_params_fn * OSSL_FUNC_kem_get_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_kem_get_ctx_params_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kem_gettable_ctx_params_fn(void *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_kem_gettable_ctx_params_fn * OSSL_FUNC_kem_gettable_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_kem_gettable_ctx_params_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_kem_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_kem_set_ctx_params_fn * OSSL_FUNC_kem_set_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_kem_set_ctx_params_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kem_settable_ctx_params_fn(void *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_kem_settable_ctx_params_fn * OSSL_FUNC_kem_settable_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_kem_settable_ctx_params_fn *)opf->function;
}

c_proto void EVP_KEYMGMT_free(EVP_KEYMGMT * keymgmt);

c_proto const OSSL_PROVIDER * EVP_KEYMGMT_get0_provider(const EVP_KEYMGMT * keymgmt);

c_proto const char * EVP_KEYMGMT_get0_name(const EVP_KEYMGMT * keymgmt);

c_proto void EVP_KEM_free(EVP_KEM * wrap);

c_proto OSSL_PROVIDER * EVP_KEM_get0_provider(const EVP_KEM * wrap);

c_proto EVP_KEM * EVP_KEM_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_typedef_fn int EVP_PKEY_gen_cb(EVP_PKEY_CTX *);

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

c_proto EVP_KEM * evp_kem_fetch_from_prov(OSSL_PROVIDER * prov, const char * name, const char * properties);

c_proto void evp_pkey_ctx_free_old_ops(EVP_PKEY_CTX * ctx);

c_proto int evp_is_a(OSSL_PROVIDER * prov, int number, const char * legacy_name, const char * name);

c_proto int evp_names_do_all(OSSL_PROVIDER * prov, int number, void (*fn)(const char *, void *), void * data);

c_struct EVP_KEM_do_all_provided_thunk {
  void (*fn)(EVP_KEM *, void *);
  void * arg;
};

c_pp "__attribute__((unused))"
c_fn static inline void EVP_KEM_do_all_provided_thunk(void * method, void * arg) {
  struct EVP_KEM_do_all_provided_thunk * t = arg;
  (*t->fn)((EVP_KEM *)method, t->arg);
}

c_fn static void evp_kem_free(void * data) {
  EVP_KEM * kem = (EVP_KEM *)data;
  int i;
  if (kem == ((void *)0))
    return;
  CRYPTO_DOWN_REF(&kem->refcnt, &i);
  if (i > 0)
    return;
  CRYPTO_free(kem->type_name, "crypto/evp/kem.c", 32);
  ossl_provider_free(kem->prov);
  CRYPTO_FREE_REF(&kem->refcnt);
  CRYPTO_free(kem, "crypto/evp/kem.c", 35);
}

c_fn static int evp_kem_up_ref(void * data) {
  EVP_KEM * kem = (EVP_KEM *)data;
  int ref = 0;
  return CRYPTO_UP_REF(&kem->refcnt, &ref);
}

c_fn static int evp_kem_init(EVP_PKEY_CTX * ctx, int operation, const OSSL_PARAM * params, EVP_PKEY * authkey) {
  int ret = 0;
  EVP_KEM * kem = ((void *)0);
  EVP_KEYMGMT * tmp_keymgmt = ((void *)0);
  const OSSL_PROVIDER * tmp_prov = ((void *)0);
  void * provkey = ((void *)0);
  void * provauthkey = ((void *)0);
  const char * supported_kem = ((void *)0);
  int iter;
  if (ctx == ((void *)0) || ctx->keytype == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/kem.c", 58, __func__), ERR_set_error)((6), (134), ((void *)0));
    return 0;
  }
  evp_pkey_ctx_free_old_ops(ctx);
  ctx->operation = operation;
  if (ctx->pkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/kem.c", 66, __func__), ERR_set_error)((6), (154), ((void *)0));
    goto err;
  }
  if (authkey != ((void *)0) && authkey->type != ctx->pkey->type) {
    (ERR_new(), ERR_set_debug("crypto/evp/kem.c", 70, __func__), ERR_set_error)((6), (101), ((void *)0));
    return 0;
  }
  if (!__builtin_expect(!!((ctx->pkey->keymgmt == ((void *)0) || ctx->pkey->keymgmt == ctx->keymgmt) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/evp/kem.c", 78, __func__), ERR_set_error)((6), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  supported_kem = evp_keymgmt_util_query_operation_name(ctx->keymgmt, 14);
  if (supported_kem == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/kem.c", 84, __func__), ERR_set_error)((6), (134), ((void *)0));
    goto err;
  }
  for (iter = 1, provkey = ((void *)0); iter < 3 && provkey == ((void *)0); iter++) {
    EVP_KEYMGMT * tmp_keymgmt_tofree = ((void *)0);
    EVP_KEM_free(kem);
    kem = ((void *)0);
    EVP_KEYMGMT_free(tmp_keymgmt);
    tmp_keymgmt = ((void *)0);
    switch (iter) {
    case 1:
      kem = EVP_KEM_fetch(ctx->libctx, supported_kem, ctx->propquery);
    if (kem != ((void *)0))
      tmp_prov = EVP_KEM_get0_provider(kem);
    break;
    case 2:
      tmp_prov = EVP_KEYMGMT_get0_provider(ctx->keymgmt);
    kem = evp_kem_fetch_from_prov((OSSL_PROVIDER *)tmp_prov, supported_kem, ctx->propquery);
    if (kem == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/kem.c", 133, __func__), ERR_set_error)((6), (150), ((void *)0));
      ret = -2;
      goto err;
    }
    }
    if (kem == ((void *)0))
      continue;
    tmp_keymgmt_tofree = tmp_keymgmt = evp_keymgmt_fetch_from_prov((OSSL_PROVIDER *)tmp_prov, EVP_KEYMGMT_get0_name(ctx->keymgmt), ctx->propquery);
    if (tmp_keymgmt != ((void *)0)) {
      provkey = evp_pkey_export_to_provider(ctx->pkey, ctx->libctx, &tmp_keymgmt, ctx->propquery);
      if (provkey != ((void *)0) && authkey != ((void *)0)) {
        provauthkey = evp_pkey_export_to_provider(authkey, ctx->libctx, &tmp_keymgmt, ctx->propquery);
        if (provauthkey == ((void *)0)) {
          EVP_KEM_free(kem);
          (ERR_new(), ERR_set_debug("crypto/evp/kem.c", 162, __func__), ERR_set_error)((6), (134), ((void *)0));
          goto err;
        }
      }
    }
    if (tmp_keymgmt == ((void *)0))
      EVP_KEYMGMT_free(tmp_keymgmt_tofree);
  }
  if (provkey == ((void *)0)) {
    EVP_KEM_free(kem);
    (ERR_new(), ERR_set_debug("crypto/evp/kem.c", 173, __func__), ERR_set_error)((6), (134), ((void *)0));
    goto err;
  }
  ctx->op.encap.kem = kem;
  ctx->op.encap.algctx = kem->newctx(ossl_provider_ctx(kem->prov));
  if (ctx->op.encap.algctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/kem.c", 181, __func__), ERR_set_error)((6), (134), ((void *)0));
    goto err;
  }
  ;
  switch (operation) {
  case (1 << 12):
    if (provauthkey != ((void *)0) && kem->auth_encapsulate_init != ((void *)0)) {
      ret = kem->auth_encapsulate_init(ctx->op.encap.algctx, provkey, provauthkey, params);
    } else
      if (provauthkey == ((void *)0) && kem->encapsulate_init != ((void *)0)) {
        ret = kem->encapsulate_init(ctx->op.encap.algctx, provkey, params);
      } else {
        (ERR_new(), ERR_set_debug("crypto/evp/kem.c", 195, __func__), ERR_set_error)((6), (150), ((void *)0));
        ret = -2;
        goto err;
      }
  break;
  case (1 << 13):
    if (provauthkey != ((void *)0) && kem->auth_decapsulate_init != ((void *)0)) {
      ret = kem->auth_decapsulate_init(ctx->op.encap.algctx, provkey, provauthkey, params);
    } else
      if (provauthkey == ((void *)0) && kem->decapsulate_init != ((void *)0)) {
        ret = kem->decapsulate_init(ctx->op.encap.algctx, provkey, params);
      } else {
        (ERR_new(), ERR_set_debug("crypto/evp/kem.c", 207, __func__), ERR_set_error)((6), (150), ((void *)0));
        ret = -2;
        goto err;
      }
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/evp/kem.c", 213, __func__), ERR_set_error)((6), (134), ((void *)0));
  goto err;
  }
  EVP_KEYMGMT_free(tmp_keymgmt);
  tmp_keymgmt = ((void *)0);
  if (ret > 0)
    return 1;
  err:
  if (ret <= 0) {
    evp_pkey_ctx_free_old_ops(ctx);
    ctx->operation = 0;
  }
  EVP_KEYMGMT_free(tmp_keymgmt);
  return ret;
}

c_fn int EVP_PKEY_auth_encapsulate_init(EVP_PKEY_CTX * ctx, EVP_PKEY * authpriv, const OSSL_PARAM * params) {
  if (authpriv == ((void *)0))
    return 0;
  return evp_kem_init(ctx, (1 << 12), params, authpriv);
}

c_fn int EVP_PKEY_encapsulate_init(EVP_PKEY_CTX * ctx, const OSSL_PARAM * params) {
  return evp_kem_init(ctx, (1 << 12), params, ((void *)0));
}

c_fn int EVP_PKEY_encapsulate(EVP_PKEY_CTX * ctx, unsigned char * out, size_t * outlen, unsigned char * secret, size_t * secretlen) {
  if (ctx == ((void *)0))
    return 0;
  if (ctx->operation != (1 << 12)) {
    (ERR_new(), ERR_set_debug("crypto/evp/kem.c", 252, __func__), ERR_set_error)((6), (151), ((void *)0));
    return -1;
  }
  if (ctx->op.encap.algctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/kem.c", 257, __func__), ERR_set_error)((6), (150), ((void *)0));
    return -2;
  }
  if (out != ((void *)0) && secret == ((void *)0))
    return 0;
  return ctx->op.encap.kem->encapsulate(ctx->op.encap.algctx, out, outlen, secret, secretlen);
}

c_fn int EVP_PKEY_decapsulate_init(EVP_PKEY_CTX * ctx, const OSSL_PARAM * params) {
  return evp_kem_init(ctx, (1 << 13), params, ((void *)0));
}

c_fn int EVP_PKEY_auth_decapsulate_init(EVP_PKEY_CTX * ctx, EVP_PKEY * authpub, const OSSL_PARAM * params) {
  if (authpub == ((void *)0))
    return 0;
  return evp_kem_init(ctx, (1 << 13), params, authpub);
}

c_fn int EVP_PKEY_decapsulate(EVP_PKEY_CTX * ctx, unsigned char * secret, size_t * secretlen, const unsigned char * in, size_t inlen) {
  if (ctx == ((void *)0) || (in == ((void *)0) || inlen == 0) || (secret == ((void *)0) && secretlen == ((void *)0)))
    return 0;
  if (ctx->operation != (1 << 13)) {
    (ERR_new(), ERR_set_debug("crypto/evp/kem.c", 291, __func__), ERR_set_error)((6), (151), ((void *)0));
    return -1;
  }
  if (ctx->op.encap.algctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/kem.c", 296, __func__), ERR_set_error)((6), (150), ((void *)0));
    return -2;
  }
  return ctx->op.encap.kem->decapsulate(ctx->op.encap.algctx, secret, secretlen, in, inlen);
}

c_fn static EVP_KEM * evp_kem_new(OSSL_PROVIDER * prov) {
  EVP_KEM * kem = CRYPTO_zalloc((sizeof(EVP_KEM)), "crypto/evp/kem.c", 305);
  if (kem == ((void *)0))
    return ((void *)0);
  if (!CRYPTO_NEW_REF(&kem->refcnt, 1) || !ossl_provider_up_ref(prov)) {
    CRYPTO_FREE_REF(&kem->refcnt);
    CRYPTO_free(kem, "crypto/evp/kem.c", 313);
    return ((void *)0);
  }
  kem->prov = prov;
  return kem;
}

c_fn static void * evp_kem_from_algorithm(int name_id, const OSSL_ALGORITHM * algodef, OSSL_PROVIDER * prov, int no_store) {
  const OSSL_DISPATCH * fns = algodef->implementation;
  EVP_KEM * kem = ((void *)0);
  int ctxfncnt = 0;
  int encfncnt = 0;
  int decfncnt = 0;
  int gparamfncnt = 0;
  int sparamfncnt = 0;
  if ((kem = evp_kem_new(prov)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/kem.c", 330, __func__), ERR_set_error)((6), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  kem->name_id = name_id;
  kem->no_store = no_store;
  if ((kem->type_name = ossl_algorithm_get1_first_name(algodef)) == ((void *)0))
    goto err;
  kem->description = algodef->algorithm_description;
  for (; fns->function_id != 0; fns++) {
    switch (fns->function_id) {
    case 1:
      if (kem->newctx != ((void *)0))
        break;
    kem->newctx = OSSL_FUNC_kem_newctx(fns);
    ctxfncnt++;
    break;
    case 2:
      if (kem->encapsulate_init != ((void *)0))
        break;
    kem->encapsulate_init = OSSL_FUNC_kem_encapsulate_init(fns);
    encfncnt++;
    break;
    case 12:
      if (kem->auth_encapsulate_init != ((void *)0))
        break;
    kem->auth_encapsulate_init = OSSL_FUNC_kem_auth_encapsulate_init(fns);
    encfncnt++;
    break;
    case 3:
      if (kem->encapsulate != ((void *)0))
        break;
    kem->encapsulate = OSSL_FUNC_kem_encapsulate(fns);
    encfncnt++;
    break;
    case 4:
      if (kem->decapsulate_init != ((void *)0))
        break;
    kem->decapsulate_init = OSSL_FUNC_kem_decapsulate_init(fns);
    decfncnt++;
    break;
    case 13:
      if (kem->auth_decapsulate_init != ((void *)0))
        break;
    kem->auth_decapsulate_init = OSSL_FUNC_kem_auth_decapsulate_init(fns);
    decfncnt++;
    break;
    case 5:
      if (kem->decapsulate != ((void *)0))
        break;
    kem->decapsulate = OSSL_FUNC_kem_decapsulate(fns);
    decfncnt++;
    break;
    case 6:
      if (kem->freectx != ((void *)0))
        break;
    kem->freectx = OSSL_FUNC_kem_freectx(fns);
    ctxfncnt++;
    break;
    case 7:
      if (kem->dupctx != ((void *)0))
        break;
    kem->dupctx = OSSL_FUNC_kem_dupctx(fns);
    break;
    case 8:
      if (kem->get_ctx_params != ((void *)0))
        break;
    kem->get_ctx_params = OSSL_FUNC_kem_get_ctx_params(fns);
    gparamfncnt++;
    break;
    case 9:
      if (kem->gettable_ctx_params != ((void *)0))
        break;
    kem->gettable_ctx_params = OSSL_FUNC_kem_gettable_ctx_params(fns);
    gparamfncnt++;
    break;
    case 10:
      if (kem->set_ctx_params != ((void *)0))
        break;
    kem->set_ctx_params = OSSL_FUNC_kem_set_ctx_params(fns);
    sparamfncnt++;
    break;
    case 11:
      if (kem->settable_ctx_params != ((void *)0))
        break;
    kem->settable_ctx_params = OSSL_FUNC_kem_settable_ctx_params(fns);
    sparamfncnt++;
    break;
    }
  }
  if (ctxfncnt != 2 || (encfncnt != 0 && encfncnt != 2 && encfncnt != 3) || (decfncnt != 0 && decfncnt != 2 && decfncnt != 3) || (encfncnt != decfncnt) || (gparamfncnt != 0 && gparamfncnt != 2) || (sparamfncnt != 0 && sparamfncnt != 2)) {
    (ERR_new(), ERR_set_debug("crypto/evp/kem.c", 443, __func__), ERR_set_error)((6), (193), ((void *)0));
    goto err;
  }
  return kem;
  err:
  evp_kem_free(kem);
  return ((void *)0);
}

c_fn void EVP_KEM_free(EVP_KEM * kem) {
  if (kem != ((void *)0) && (kem->no_store != 0))
    evp_kem_free(kem);
}

c_fn int EVP_KEM_up_ref(EVP_KEM * kem) {
  if (kem->no_store != 0)
    return evp_kem_up_ref(kem);
  return 1;
}

c_fn OSSL_PROVIDER * EVP_KEM_get0_provider(const EVP_KEM * kem) {
  return kem->prov;
}

c_fn EVP_KEM * EVP_KEM_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties) {
  return evp_generic_fetch(ctx, 14, algorithm, properties, evp_kem_from_algorithm, evp_kem_up_ref, evp_kem_free);
}

c_fn EVP_KEM * evp_kem_fetch_from_prov(OSSL_PROVIDER * prov, const char * algorithm, const char * properties) {
  return evp_generic_fetch_from_prov(prov, 14, algorithm, properties, evp_kem_from_algorithm, evp_kem_up_ref, evp_kem_free);
}

c_fn int EVP_KEM_is_a(const EVP_KEM * kem, const char * name) {
  return kem != ((void *)0) && evp_is_a(kem->prov, kem->name_id, ((void *)0), name);
}

c_fn int evp_kem_get_number(const EVP_KEM * kem) {
  return kem->name_id;
}

c_fn const char * EVP_KEM_get0_name(const EVP_KEM * kem) {
  return kem->type_name;
}

c_fn const char * EVP_KEM_get0_description(const EVP_KEM * kem) {
  return kem->description;
}

c_fn void EVP_KEM_do_all_provided(OSSL_LIB_CTX * libctx, void (*fn)(EVP_KEM *, void *), void * arg) {
  struct EVP_KEM_do_all_provided_thunk t;
  t.fn = fn;
  t.arg = arg;
  evp_generic_do_all(libctx, 14, EVP_KEM_do_all_provided_thunk, &t, evp_kem_from_algorithm, evp_kem_up_ref, evp_kem_free);
}

c_fn int EVP_KEM_names_do_all(const EVP_KEM * kem, void (*fn)(const char *, void *), void * data) {
  if (kem->prov != ((void *)0))
    return evp_names_do_all(kem->prov, kem->name_id, fn, data);
  return 1;
}

c_fn const OSSL_PARAM * EVP_KEM_gettable_ctx_params(const EVP_KEM * kem) {
  void * provctx;
  if (kem == ((void *)0) || kem->gettable_ctx_params == ((void *)0))
    return ((void *)0);
  provctx = ossl_provider_ctx(EVP_KEM_get0_provider(kem));
  return kem->gettable_ctx_params(((void *)0), provctx);
}

c_fn const OSSL_PARAM * EVP_KEM_settable_ctx_params(const EVP_KEM * kem) {
  void * provctx;
  if (kem == ((void *)0) || kem->settable_ctx_params == ((void *)0))
    return ((void *)0);
  provctx = ossl_provider_ctx(EVP_KEM_get0_provider(kem));
  return kem->settable_ctx_params(((void *)0), provctx);
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.Kem
