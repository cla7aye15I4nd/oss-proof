import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.Asymcipher

open C99

c_tu_begin sourceTU "crypto/evp/asymcipher.c"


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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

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

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_asym_cipher_newctx_fn * OSSL_FUNC_asym_cipher_newctx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_asym_cipher_newctx_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_asym_cipher_encrypt_init_fn(void *, void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_asym_cipher_encrypt_init_fn * OSSL_FUNC_asym_cipher_encrypt_init(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_asym_cipher_encrypt_init_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_asym_cipher_encrypt_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_asym_cipher_encrypt_fn * OSSL_FUNC_asym_cipher_encrypt(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_asym_cipher_encrypt_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_asym_cipher_decrypt_init_fn(void *, void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_asym_cipher_decrypt_init_fn * OSSL_FUNC_asym_cipher_decrypt_init(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_asym_cipher_decrypt_init_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_asym_cipher_decrypt_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_asym_cipher_decrypt_fn * OSSL_FUNC_asym_cipher_decrypt(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_asym_cipher_decrypt_fn *)opf->function;
}

c_typedef_fn void OSSL_FUNC_asym_cipher_freectx_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_asym_cipher_freectx_fn * OSSL_FUNC_asym_cipher_freectx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_asym_cipher_freectx_fn *)opf->function;
}

c_typedef_fn void * OSSL_FUNC_asym_cipher_dupctx_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_asym_cipher_dupctx_fn * OSSL_FUNC_asym_cipher_dupctx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_asym_cipher_dupctx_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_asym_cipher_get_ctx_params_fn(void *, OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_asym_cipher_get_ctx_params_fn * OSSL_FUNC_asym_cipher_get_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_asym_cipher_get_ctx_params_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_asym_cipher_gettable_ctx_params_fn(void *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_asym_cipher_gettable_ctx_params_fn * OSSL_FUNC_asym_cipher_gettable_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_asym_cipher_gettable_ctx_params_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_asym_cipher_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_asym_cipher_set_ctx_params_fn * OSSL_FUNC_asym_cipher_set_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_asym_cipher_set_ctx_params_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_asym_cipher_settable_ctx_params_fn(void *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_asym_cipher_settable_ctx_params_fn * OSSL_FUNC_asym_cipher_settable_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_asym_cipher_settable_ctx_params_fn *)opf->function;
}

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

c_proto void EVP_ASYM_CIPHER_free(EVP_ASYM_CIPHER * cipher);

c_proto OSSL_PROVIDER * EVP_ASYM_CIPHER_get0_provider(const EVP_ASYM_CIPHER * cipher);

c_proto EVP_ASYM_CIPHER * EVP_ASYM_CIPHER_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto int EVP_PKEY_decrypt(EVP_PKEY_CTX * ctx, unsigned char * out, size_t * outlen, const unsigned char * in, size_t inlen);

c_typedef_fn int EVP_PKEY_gen_cb(EVP_PKEY_CTX *);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

c_proto int ERR_count_to_mark(void);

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

c_proto EVP_ASYM_CIPHER * evp_asym_cipher_fetch_from_prov(OSSL_PROVIDER * prov, const char * name, const char * properties);

c_proto void evp_pkey_ctx_free_old_ops(EVP_PKEY_CTX * ctx);

c_proto int evp_is_a(OSSL_PROVIDER * prov, int number, const char * legacy_name, const char * name);

c_proto int evp_names_do_all(OSSL_PROVIDER * prov, int number, void (*fn)(const char *, void *), void * data);

c_struct EVP_ASYM_CIPHER_do_all_provided_thunk {
  void (*fn)(EVP_ASYM_CIPHER *, void *);
  void * arg;
};

c_pp "__attribute__((unused))"
c_fn static inline void EVP_ASYM_CIPHER_do_all_provided_thunk(void * method, void * arg) {
  struct EVP_ASYM_CIPHER_do_all_provided_thunk * t = arg;
  (*t->fn)((EVP_ASYM_CIPHER *)method, t->arg);
}

c_fn static void evp_asym_cipher_free(void * data) {
  EVP_ASYM_CIPHER * cipher = (EVP_ASYM_CIPHER *)data;
  int i;
  if (cipher == ((void *)0))
    return;
  CRYPTO_DOWN_REF(&cipher->refcnt, &i);
  if (i > 0)
    return;
  CRYPTO_free(cipher->type_name, "crypto/evp/asymcipher.c", 30);
  ossl_provider_free(cipher->prov);
  CRYPTO_FREE_REF(&cipher->refcnt);
  CRYPTO_free(cipher, "crypto/evp/asymcipher.c", 33);
}

c_fn static int evp_asym_cipher_up_ref(void * data) {
  EVP_ASYM_CIPHER * cipher = (EVP_ASYM_CIPHER *)data;
  int ref = 0;
  return CRYPTO_UP_REF(&cipher->refcnt, &ref);
}

c_fn static int evp_pkey_asym_cipher_init(EVP_PKEY_CTX * ctx, int operation, const OSSL_PARAM * params) {
  int ret = 0;
  void * provkey = ((void *)0);
  EVP_ASYM_CIPHER * cipher = ((void *)0);
  const char * desc;
  EVP_KEYMGMT * tmp_keymgmt = ((void *)0);
  const OSSL_PROVIDER * tmp_prov = ((void *)0);
  const char * supported_ciph = ((void *)0);
  int iter;
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/asymcipher.c", 57, __func__), ERR_set_error)((6), (150), ((void *)0));
    return -2;
  }
  evp_pkey_ctx_free_old_ops(ctx);
  ctx->operation = operation;
  ERR_set_mark();
  if ((ctx)->keymgmt == ((void *)0))
    goto err;
  if (ctx->pkey == ((void *)0)) {
    ERR_clear_last_mark();
    (ERR_new(), ERR_set_debug("crypto/evp/asymcipher.c", 71, __func__), ERR_set_error)((6), (154), ((void *)0));
    goto err;
  }
  if (!__builtin_expect(!!((ctx->pkey->keymgmt == ((void *)0) || ctx->pkey->keymgmt == ctx->keymgmt) != 0), 1)) {
    ERR_clear_last_mark();
    (ERR_new(), ERR_set_debug("crypto/evp/asymcipher.c", 81, __func__), ERR_set_error)((6), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  supported_ciph = evp_keymgmt_util_query_operation_name(ctx->keymgmt, 13);
  if (supported_ciph == ((void *)0)) {
    ERR_clear_last_mark();
    (ERR_new(), ERR_set_debug("crypto/evp/asymcipher.c", 89, __func__), ERR_set_error)((6), (134), ((void *)0));
    goto err;
  }
  for (iter = 1, provkey = ((void *)0); iter < 3 && provkey == ((void *)0); iter++) {
    EVP_KEYMGMT * tmp_keymgmt_tofree;
    EVP_ASYM_CIPHER_free(cipher);
    cipher = ((void *)0);
    EVP_KEYMGMT_free(tmp_keymgmt);
    tmp_keymgmt = ((void *)0);
    switch (iter) {
    case 1:
      cipher = EVP_ASYM_CIPHER_fetch(ctx->libctx, supported_ciph, ctx->propquery);
    if (cipher != ((void *)0))
      tmp_prov = EVP_ASYM_CIPHER_get0_provider(cipher);
    break;
    case 2:
      tmp_prov = EVP_KEYMGMT_get0_provider(ctx->keymgmt);
    cipher = evp_asym_cipher_fetch_from_prov((OSSL_PROVIDER *)tmp_prov, supported_ciph, ctx->propquery);
    if (cipher == ((void *)0))
      goto err;
    break;
    }
    if (cipher == ((void *)0))
      continue;
    tmp_keymgmt_tofree = tmp_keymgmt = evp_keymgmt_fetch_from_prov((OSSL_PROVIDER *)tmp_prov, EVP_KEYMGMT_get0_name(ctx->keymgmt), ctx->propquery);
    if (tmp_keymgmt != ((void *)0))
      provkey = evp_pkey_export_to_provider(ctx->pkey, ctx->libctx, &tmp_keymgmt, ctx->propquery);
    if (tmp_keymgmt == ((void *)0))
      EVP_KEYMGMT_free(tmp_keymgmt_tofree);
  }
  if (provkey == ((void *)0)) {
    EVP_ASYM_CIPHER_free(cipher);
    goto err;
  }
  ERR_pop_to_mark();
  ctx->op.ciph.cipher = cipher;
  ctx->op.ciph.algctx = cipher->newctx(ossl_provider_ctx(cipher->prov));
  if (ctx->op.ciph.algctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/asymcipher.c", 174, __func__), ERR_set_error)((6), (134), ((void *)0));
    goto err;
  }
  desc = cipher->description != ((void *)0) ? cipher->description : "";
  switch (operation) {
  case (1 << 9):
    if (cipher->encrypt_init == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/asymcipher.c", 182, __func__), ERR_set_error)(6, 235, "%s encrypt_init:%s", cipher->type_name, desc);
      ret = -2;
      goto err;
    }
  ret = cipher->encrypt_init(ctx->op.ciph.algctx, provkey, params);
  break;
  case (1 << 10):
    if (cipher->decrypt_init == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/asymcipher.c", 191, __func__), ERR_set_error)(6, 235, "%s decrypt_init:%s", cipher->type_name, desc);
      ret = -2;
      goto err;
    }
  ret = cipher->decrypt_init(ctx->op.ciph.algctx, provkey, params);
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/evp/asymcipher.c", 199, __func__), ERR_set_error)((6), (134), ((void *)0));
  goto err;
  }
  if (ret <= 0)
    goto err;
  EVP_KEYMGMT_free(tmp_keymgmt);
  return 1;
  err:
  if (ret <= 0) {
    evp_pkey_ctx_free_old_ops(ctx);
    ctx->operation = 0;
  }
  EVP_KEYMGMT_free(tmp_keymgmt);
  return ret;
}

c_fn int EVP_PKEY_encrypt_init(EVP_PKEY_CTX * ctx) {
  return evp_pkey_asym_cipher_init(ctx, (1 << 9), ((void *)0));
}

c_fn int EVP_PKEY_encrypt_init_ex(EVP_PKEY_CTX * ctx, const OSSL_PARAM * params) {
  return evp_pkey_asym_cipher_init(ctx, (1 << 9), params);
}

c_fn int EVP_PKEY_encrypt(EVP_PKEY_CTX * ctx, unsigned char * out, size_t * outlen, const unsigned char * in, size_t inlen) {
  EVP_ASYM_CIPHER * cipher;
  const char * desc;
  int ret;
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/asymcipher.c", 236, __func__), ERR_set_error)((6), (150), ((void *)0));
    return -2;
  }
  if (ctx->operation != (1 << 9)) {
    (ERR_new(), ERR_set_debug("crypto/evp/asymcipher.c", 241, __func__), ERR_set_error)((6), (151), ((void *)0));
    return -1;
  }
  if (ctx->op.ciph.algctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/asymcipher.c", 246, __func__), ERR_set_error)((6), (150), ((void *)0));
    return -2;
  }
  cipher = ctx->op.ciph.cipher;
  desc = cipher->description != ((void *)0) ? cipher->description : "";
  ERR_set_mark();
  ret = cipher->encrypt(ctx->op.ciph.algctx, out, outlen, (out == ((void *)0) ? 0 : *outlen), in, inlen);
  if (ret <= 0 && ERR_count_to_mark() == 0)
    (ERR_new(), ERR_set_debug("crypto/evp/asymcipher.c", 254, __func__), ERR_set_error)(6, 232, "%s encrypt:%s", cipher->type_name, desc);
  ERR_clear_last_mark();
  return ret;
}

c_fn int EVP_PKEY_decrypt_init(EVP_PKEY_CTX * ctx) {
  return evp_pkey_asym_cipher_init(ctx, (1 << 10), ((void *)0));
}

c_fn int EVP_PKEY_decrypt_init_ex(EVP_PKEY_CTX * ctx, const OSSL_PARAM * params) {
  return evp_pkey_asym_cipher_init(ctx, (1 << 10), params);
}

c_fn int EVP_PKEY_decrypt(EVP_PKEY_CTX * ctx, unsigned char * out, size_t * outlen, const unsigned char * in, size_t inlen) {
  EVP_ASYM_CIPHER * cipher;
  const char * desc;
  int ret;
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/asymcipher.c", 279, __func__), ERR_set_error)((6), (150), ((void *)0));
    return -2;
  }
  if (ctx->operation != (1 << 10)) {
    (ERR_new(), ERR_set_debug("crypto/evp/asymcipher.c", 284, __func__), ERR_set_error)((6), (151), ((void *)0));
    return -1;
  }
  if (ctx->op.ciph.algctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/asymcipher.c", 289, __func__), ERR_set_error)((6), (150), ((void *)0));
    return -2;
  }
  cipher = ctx->op.ciph.cipher;
  desc = cipher->description != ((void *)0) ? cipher->description : "";
  ERR_set_mark();
  ret = cipher->decrypt(ctx->op.ciph.algctx, out, outlen, (out == ((void *)0) ? 0 : *outlen), in, inlen);
  if (ret <= 0 && ERR_count_to_mark() == 0)
    (ERR_new(), ERR_set_debug("crypto/evp/asymcipher.c", 298, __func__), ERR_set_error)(6, 232, "%s decrypt:%s", cipher->type_name, desc);
  ERR_clear_last_mark();
  return ret;
}

c_fn int evp_pkey_decrypt_alloc(EVP_PKEY_CTX * ctx, unsigned char * * outp, size_t * outlenp, size_t expected_outlen, const unsigned char * in, size_t inlen) {
  if (EVP_PKEY_decrypt(ctx, ((void *)0), outlenp, in, inlen) <= 0 || (*outp = CRYPTO_malloc(*outlenp, "crypto/evp/asymcipher.c", 311)) == ((void *)0))
    return -1;
  if (EVP_PKEY_decrypt(ctx, *outp, outlenp, in, inlen) <= 0 || *outlenp == 0 || (expected_outlen != 0 && *outlenp != expected_outlen)) {
    (ERR_new(), ERR_set_debug("crypto/evp/asymcipher.c", 316, __func__), ERR_set_error)((6), ((6 | (2 << 18L))), ((void *)0));
    CRYPTO_clear_free(*outp, *outlenp, "crypto/evp/asymcipher.c", 317);
    *outp = ((void *)0);
    return 0;
  }
  return 1;
}

c_fn static EVP_ASYM_CIPHER * evp_asym_cipher_new(OSSL_PROVIDER * prov) {
  EVP_ASYM_CIPHER * cipher = CRYPTO_zalloc((sizeof(EVP_ASYM_CIPHER)), "crypto/evp/asymcipher.c", 326);
  if (cipher == ((void *)0))
    return ((void *)0);
  if (!CRYPTO_NEW_REF(&cipher->refcnt, 1) || !ossl_provider_up_ref(prov)) {
    CRYPTO_FREE_REF(&cipher->refcnt);
    CRYPTO_free(cipher, "crypto/evp/asymcipher.c", 334);
    return ((void *)0);
  }
  cipher->prov = prov;
  return cipher;
}

c_fn static void * evp_asym_cipher_from_algorithm(int name_id, const OSSL_ALGORITHM * algodef, OSSL_PROVIDER * prov, int no_store) {
  const OSSL_DISPATCH * fns = algodef->implementation;
  EVP_ASYM_CIPHER * cipher = ((void *)0);
  int ctxfncnt = 0;
  int encfncnt = 0;
  int decfncnt = 0;
  int gparamfncnt = 0;
  int sparamfncnt = 0;
  if ((cipher = evp_asym_cipher_new(prov)) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/asymcipher.c", 352, __func__), ERR_set_error)((6), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  cipher->name_id = name_id;
  cipher->no_store = no_store;
  if ((cipher->type_name = ossl_algorithm_get1_first_name(algodef)) == ((void *)0))
    goto err;
  cipher->description = algodef->algorithm_description;
  for (; fns->function_id != 0; fns++) {
    switch (fns->function_id) {
    case 1:
      if (cipher->newctx != ((void *)0))
        break;
    cipher->newctx = OSSL_FUNC_asym_cipher_newctx(fns);
    ctxfncnt++;
    break;
    case 2:
      if (cipher->encrypt_init != ((void *)0))
        break;
    cipher->encrypt_init = OSSL_FUNC_asym_cipher_encrypt_init(fns);
    encfncnt++;
    break;
    case 3:
      if (cipher->encrypt != ((void *)0))
        break;
    cipher->encrypt = OSSL_FUNC_asym_cipher_encrypt(fns);
    encfncnt++;
    break;
    case 4:
      if (cipher->decrypt_init != ((void *)0))
        break;
    cipher->decrypt_init = OSSL_FUNC_asym_cipher_decrypt_init(fns);
    decfncnt++;
    break;
    case 5:
      if (cipher->decrypt != ((void *)0))
        break;
    cipher->decrypt = OSSL_FUNC_asym_cipher_decrypt(fns);
    decfncnt++;
    break;
    case 6:
      if (cipher->freectx != ((void *)0))
        break;
    cipher->freectx = OSSL_FUNC_asym_cipher_freectx(fns);
    ctxfncnt++;
    break;
    case 7:
      if (cipher->dupctx != ((void *)0))
        break;
    cipher->dupctx = OSSL_FUNC_asym_cipher_dupctx(fns);
    break;
    case 8:
      if (cipher->get_ctx_params != ((void *)0))
        break;
    cipher->get_ctx_params = OSSL_FUNC_asym_cipher_get_ctx_params(fns);
    gparamfncnt++;
    break;
    case 9:
      if (cipher->gettable_ctx_params != ((void *)0))
        break;
    cipher->gettable_ctx_params = OSSL_FUNC_asym_cipher_gettable_ctx_params(fns);
    gparamfncnt++;
    break;
    case 10:
      if (cipher->set_ctx_params != ((void *)0))
        break;
    cipher->set_ctx_params = OSSL_FUNC_asym_cipher_set_ctx_params(fns);
    sparamfncnt++;
    break;
    case 11:
      if (cipher->settable_ctx_params != ((void *)0))
        break;
    cipher->settable_ctx_params = OSSL_FUNC_asym_cipher_settable_ctx_params(fns);
    sparamfncnt++;
    break;
    }
  }
  if (ctxfncnt != 2 || (encfncnt != 0 && encfncnt != 2) || (decfncnt != 0 && decfncnt != 2) || (encfncnt != 2 && decfncnt != 2) || (gparamfncnt != 0 && gparamfncnt != 2) || (sparamfncnt != 0 && sparamfncnt != 2)) {
    (ERR_new(), ERR_set_debug("crypto/evp/asymcipher.c", 450, __func__), ERR_set_error)((6), (193), ((void *)0));
    goto err;
  }
  return cipher;
  err:
  evp_asym_cipher_free(cipher);
  return ((void *)0);
}

c_fn void EVP_ASYM_CIPHER_free(EVP_ASYM_CIPHER * cipher) {
  if (cipher != ((void *)0) && (cipher->no_store != 0))
    evp_asym_cipher_free(cipher);
}

c_fn int EVP_ASYM_CIPHER_up_ref(EVP_ASYM_CIPHER * cipher) {
  if (cipher->no_store != 0)
    return evp_asym_cipher_up_ref(cipher);
  return 1;
}

c_fn OSSL_PROVIDER * EVP_ASYM_CIPHER_get0_provider(const EVP_ASYM_CIPHER * cipher) {
  return cipher->prov;
}

c_fn EVP_ASYM_CIPHER * EVP_ASYM_CIPHER_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties) {
  return evp_generic_fetch(ctx, 13, algorithm, properties, evp_asym_cipher_from_algorithm, evp_asym_cipher_up_ref, evp_asym_cipher_free);
}

c_fn EVP_ASYM_CIPHER * evp_asym_cipher_fetch_from_prov(OSSL_PROVIDER * prov, const char * algorithm, const char * properties) {
  return evp_generic_fetch_from_prov(prov, 13, algorithm, properties, evp_asym_cipher_from_algorithm, evp_asym_cipher_up_ref, evp_asym_cipher_free);
}

c_fn int EVP_ASYM_CIPHER_is_a(const EVP_ASYM_CIPHER * cipher, const char * name) {
  return evp_is_a(cipher->prov, cipher->name_id, ((void *)0), name);
}

c_fn int evp_asym_cipher_get_number(const EVP_ASYM_CIPHER * cipher) {
  return cipher->name_id;
}

c_fn const char * EVP_ASYM_CIPHER_get0_name(const EVP_ASYM_CIPHER * cipher) {
  return cipher->type_name;
}

c_fn const char * EVP_ASYM_CIPHER_get0_description(const EVP_ASYM_CIPHER * cipher) {
  return cipher->description;
}

c_fn void EVP_ASYM_CIPHER_do_all_provided(OSSL_LIB_CTX * libctx, void (*fn)(EVP_ASYM_CIPHER *, void *), void * arg) {
  struct EVP_ASYM_CIPHER_do_all_provided_thunk t;
  t.fn = fn;
  t.arg = arg;
  evp_generic_do_all(libctx, 13, EVP_ASYM_CIPHER_do_all_provided_thunk, &t, evp_asym_cipher_from_algorithm, evp_asym_cipher_up_ref, evp_asym_cipher_free);
}

c_fn int EVP_ASYM_CIPHER_names_do_all(const EVP_ASYM_CIPHER * cipher, void (*fn)(const char *, void *), void * data) {
  if (cipher->prov != ((void *)0))
    return evp_names_do_all(cipher->prov, cipher->name_id, fn, data);
  return 1;
}

c_fn const OSSL_PARAM * EVP_ASYM_CIPHER_gettable_ctx_params(const EVP_ASYM_CIPHER * cip) {
  void * provctx;
  if (cip == ((void *)0) || cip->gettable_ctx_params == ((void *)0))
    return ((void *)0);
  provctx = ossl_provider_ctx(EVP_ASYM_CIPHER_get0_provider(cip));
  return cip->gettable_ctx_params(((void *)0), provctx);
}

c_fn const OSSL_PARAM * EVP_ASYM_CIPHER_settable_ctx_params(const EVP_ASYM_CIPHER * cip) {
  void * provctx;
  if (cip == ((void *)0) || cip->settable_ctx_params == ((void *)0))
    return ((void *)0);
  provctx = ossl_provider_ctx(EVP_ASYM_CIPHER_get0_provider(cip));
  return cip->settable_ctx_params(((void *)0), provctx);
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.Asymcipher
