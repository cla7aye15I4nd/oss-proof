import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.MSigver

open C99

c_tu_begin sourceTU "crypto/evp/m_sigver.c"


c_typedef unsigned long size_t;

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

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

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

c_proto int ERR_count_to_mark(void);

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

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto void EVP_MD_CTX_clear_flags(EVP_MD_CTX * ctx, int flags);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto int EVP_DigestSignUpdate(EVP_MD_CTX * ctx, const void * data, size_t dsize);

c_proto int EVP_DigestSignFinal(EVP_MD_CTX * ctx, unsigned char * sigret, size_t * siglen);

c_proto int EVP_DigestVerifyUpdate(EVP_MD_CTX * ctx, const void * data, size_t dsize);

c_proto int EVP_DigestVerifyFinal(EVP_MD_CTX * ctx, const unsigned char * sig, size_t siglen);

c_proto const char * EVP_PKEY_get0_type_name(const EVP_PKEY * key);

c_proto void EVP_KEYMGMT_free(EVP_KEYMGMT * keymgmt);

c_proto const OSSL_PROVIDER * EVP_KEYMGMT_get0_provider(const EVP_KEYMGMT * keymgmt);

c_proto const char * EVP_KEYMGMT_get0_name(const EVP_KEYMGMT * keymgmt);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_new_from_pkey(OSSL_LIB_CTX * libctx, EVP_PKEY * pkey, const char * propquery);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_dup(const EVP_PKEY_CTX * ctx);

c_proto void EVP_PKEY_CTX_free(EVP_PKEY_CTX * ctx);

c_proto void EVP_SIGNATURE_free(EVP_SIGNATURE * signature);

c_proto OSSL_PROVIDER * EVP_SIGNATURE_get0_provider(const EVP_SIGNATURE * signature);

c_proto EVP_SIGNATURE * EVP_SIGNATURE_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_typedef_fn int EVP_PKEY_gen_cb(EVP_PKEY_CTX *);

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

c_proto int evp_keymgmt_util_get_deflt_digest_name(EVP_KEYMGMT * keymgmt, void * keydata, char * mdname, size_t mdname_sz);

c_proto const char * evp_keymgmt_util_query_operation_name(EVP_KEYMGMT * keymgmt, int op_id);

c_proto EVP_KEYMGMT * evp_keymgmt_fetch_from_prov(OSSL_PROVIDER * prov, const char * name, const char * properties);

c_proto int evp_pkey_ctx_use_cached_data(EVP_PKEY_CTX * ctx);

c_proto void evp_md_ctx_clear_digest(EVP_MD_CTX * ctx, int force, int keep_digest);

c_proto int evp_md_ctx_free_algctx(EVP_MD_CTX * ctx);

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

c_proto EVP_SIGNATURE * evp_signature_fetch_from_prov(OSSL_PROVIDER * prov, const char * name, const char * properties);

c_proto void evp_pkey_ctx_free_old_ops(EVP_PKEY_CTX * ctx);

c_fn static const char * canon_mdname(const char * mdname) {
  if (mdname != ((void *)0) && strcmp(mdname, "UNDEF") == 0)
    return ((void *)0);
  return mdname;
}

c_fn static int do_sigver_init(EVP_MD_CTX * ctx, EVP_PKEY_CTX * * pctx, const EVP_MD * type, const char * mdname, OSSL_LIB_CTX * libctx, const char * props, EVP_PKEY * pkey, int ver, const OSSL_PARAM * params) {
  EVP_PKEY_CTX * locpctx = ((void *)0);
  EVP_SIGNATURE * signature = ((void *)0);
  const char * desc;
  EVP_KEYMGMT * tmp_keymgmt = ((void *)0);
  const OSSL_PROVIDER * tmp_prov = ((void *)0);
  const char * supported_sig = ((void *)0);
  char locmdname[80] = "";
  void * provkey = ((void *)0);
  int ret;
  int iter;
  int reinit = 1;
  if (!evp_md_ctx_free_algctx(ctx))
    return 0;
  if (ctx->pctx == ((void *)0)) {
    reinit = 0;
    ctx->pctx = EVP_PKEY_CTX_new_from_pkey(libctx, pkey, props);
  }
  if (ctx->pctx == ((void *)0))
    return 0;
  EVP_MD_CTX_clear_flags(ctx, 2048);
  locpctx = ctx->pctx;
  ERR_set_mark();
  if ((locpctx)->keymgmt == ((void *)0))
    goto notsupported;
  if (reinit && (pkey != ((void *)0) || locpctx->operation != (ver ? (1 << 8) : (1 << 7)) || (signature = locpctx->op.sig.signature) == ((void *)0) || locpctx->op.sig.algctx == ((void *)0)))
    reinit = 0;
  if (props == ((void *)0))
    props = locpctx->propquery;
  if (locpctx->pkey == ((void *)0)) {
    ERR_clear_last_mark();
    (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 79, __func__), ERR_set_error)((6), (154), ((void *)0));
    goto err;
  }
  if (!reinit) {
    evp_pkey_ctx_free_old_ops(locpctx);
  } else {
    if (mdname == ((void *)0) && type == ((void *)0))
      mdname = canon_mdname(EVP_MD_get0_name(ctx->reqdigest));
    goto reinitialize;
  }
  if (!__builtin_expect(!!((locpctx->pkey->keymgmt == ((void *)0) || locpctx->pkey->keymgmt == locpctx->keymgmt) != 0), 1)) {
    ERR_clear_last_mark();
    (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 97, __func__), ERR_set_error)((6), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  supported_sig = evp_keymgmt_util_query_operation_name(locpctx->keymgmt, 12);
  if (supported_sig == ((void *)0)) {
    ERR_clear_last_mark();
    (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 104, __func__), ERR_set_error)((6), (134), ((void *)0));
    goto err;
  }
  for (iter = 1, provkey = ((void *)0); iter < 3 && provkey == ((void *)0); iter++) {
    EVP_KEYMGMT * tmp_keymgmt_tofree = ((void *)0);
    EVP_SIGNATURE_free(signature);
    signature = ((void *)0);
    EVP_KEYMGMT_free(tmp_keymgmt);
    tmp_keymgmt = ((void *)0);
    switch (iter) {
    case 1:
      signature = EVP_SIGNATURE_fetch(locpctx->libctx, supported_sig, locpctx->propquery);
    if (signature != ((void *)0))
      tmp_prov = EVP_SIGNATURE_get0_provider(signature);
    break;
    case 2:
      tmp_prov = EVP_KEYMGMT_get0_provider(locpctx->keymgmt);
    signature = evp_signature_fetch_from_prov((OSSL_PROVIDER *)tmp_prov, supported_sig, locpctx->propquery);
    if (signature == ((void *)0))
      goto notsupported;
    break;
    }
    if (signature == ((void *)0))
      continue;
    tmp_keymgmt_tofree = tmp_keymgmt = evp_keymgmt_fetch_from_prov((OSSL_PROVIDER *)tmp_prov, EVP_KEYMGMT_get0_name(locpctx->keymgmt), locpctx->propquery);
    if (tmp_keymgmt != ((void *)0))
      provkey = evp_pkey_export_to_provider(locpctx->pkey, locpctx->libctx, &tmp_keymgmt, locpctx->propquery);
    if (tmp_keymgmt == ((void *)0))
      EVP_KEYMGMT_free(tmp_keymgmt_tofree);
  }
  if (provkey == ((void *)0)) {
    EVP_SIGNATURE_free(signature);
    ERR_clear_last_mark();
    (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 179, __func__), ERR_set_error)((6), (134), ((void *)0));
    goto err;
  }
  ERR_pop_to_mark();
  locpctx->op.sig.signature = signature;
  locpctx->operation = ver ? (1 << 8) : (1 << 7);
  locpctx->op.sig.algctx = signature->newctx(ossl_provider_ctx(signature->prov), props);
  if (locpctx->op.sig.algctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 193, __func__), ERR_set_error)((6), (134), ((void *)0));
    goto err;
  }
  reinitialize:
  if (pctx != ((void *)0))
    *pctx = locpctx;
  if (type != ((void *)0)) {
    ctx->reqdigest = type;
    if (mdname == ((void *)0))
      mdname = canon_mdname(EVP_MD_get0_name(type));
  } else {
    if (mdname == ((void *)0) && !reinit) {
      if (evp_keymgmt_util_get_deflt_digest_name(tmp_keymgmt, provkey, locmdname, (sizeof((locmdname)))) > 0) {
        mdname = canon_mdname(locmdname);
      }
    }
    if (mdname != ((void *)0)) {
      evp_md_ctx_clear_digest(ctx, 1, 0);
      ctx->fetched_digest = EVP_MD_fetch(locpctx->libctx, mdname, props);
      if (ctx->fetched_digest != ((void *)0)) {
        ctx->digest = ctx->reqdigest = ctx->fetched_digest;
        if (ctx->digest == ((void *)0)) {
          (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 233, __func__), ERR_set_error)((6), (134), ((void *)0));
          goto err;
        }
      }
    }
  }
  desc = signature->description != ((void *)0) ? signature->description : "";
  if (ver) {
    if (signature->digest_verify_init == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 243, __func__), ERR_set_error)(6, 237, "%s digest_verify_init:%s", signature->type_name, desc);
      goto err;
    }
    ret = signature->digest_verify_init(locpctx->op.sig.algctx, mdname, provkey, params);
  } else {
    if (signature->digest_sign_init == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 251, __func__), ERR_set_error)(6, 237, "%s digest_sign_init:%s", signature->type_name, desc);
      goto err;
    }
    ret = signature->digest_sign_init(locpctx->op.sig.algctx, mdname, provkey, params);
  }
  if (ret > 0 || mdname != ((void *)0)) {
    if (ret > 0)
      ret = evp_pkey_ctx_use_cached_data(locpctx);
    EVP_KEYMGMT_free(tmp_keymgmt);
    return ret > 0 ? 1 : 0;
  }
  if (type == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 271, __func__), ERR_set_error)((6), (158), ((void *)0));
  (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 272, __func__), ERR_set_error)(6, 234, ver ? "%s digest_verify_init:%s" : "%s digest_sign_init:%s", signature->type_name, desc);
  err:
  evp_pkey_ctx_free_old_ops(locpctx);
  locpctx->operation = 0;
  EVP_KEYMGMT_free(tmp_keymgmt);
  return 0;
  notsupported:
  ERR_pop_to_mark();
  EVP_KEYMGMT_free(tmp_keymgmt);
  (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 286, __func__), ERR_set_error)(6, 150, ver ? "%s digest_verify_init" : "%s digest_sign_init", EVP_PKEY_get0_type_name(locpctx->pkey));
  return 0;
}

c_fn int EVP_DigestSignInit_ex(EVP_MD_CTX * ctx, EVP_PKEY_CTX * * pctx, const char * mdname, OSSL_LIB_CTX * libctx, const char * props, EVP_PKEY * pkey, const OSSL_PARAM * params) {
  return do_sigver_init(ctx, pctx, ((void *)0), mdname, libctx, props, pkey, 0, params);
}

c_fn int EVP_DigestSignInit(EVP_MD_CTX * ctx, EVP_PKEY_CTX * * pctx, const EVP_MD * type, ENGINE * e, EVP_PKEY * pkey) {
  if (!__builtin_expect(!!((e == ((void *)0)) != 0), 1))
    return 0;
  return do_sigver_init(ctx, pctx, type, ((void *)0), ((void *)0), ((void *)0), pkey, 0, ((void *)0));
}

c_fn int EVP_DigestVerifyInit_ex(EVP_MD_CTX * ctx, EVP_PKEY_CTX * * pctx, const char * mdname, OSSL_LIB_CTX * libctx, const char * props, EVP_PKEY * pkey, const OSSL_PARAM * params) {
  return do_sigver_init(ctx, pctx, ((void *)0), mdname, libctx, props, pkey, 1, params);
}

c_fn int EVP_DigestVerifyInit(EVP_MD_CTX * ctx, EVP_PKEY_CTX * * pctx, const EVP_MD * type, ENGINE * e, EVP_PKEY * pkey) {
  if (!__builtin_expect(!!((e == ((void *)0)) != 0), 1))
    return 0;
  return do_sigver_init(ctx, pctx, type, ((void *)0), ((void *)0), ((void *)0), pkey, 1, ((void *)0));
}

c_fn int EVP_DigestSignUpdate(EVP_MD_CTX * ctx, const void * data, size_t dsize) {
  EVP_SIGNATURE * signature;
  const char * desc;
  EVP_PKEY_CTX * pctx = ctx->pctx;
  int ret;
  if ((ctx->flags & 2048) != 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 336, __func__), ERR_set_error)((6), (189), ((void *)0));
    return 0;
  }
  if (pctx == ((void *)0))
    return EVP_DigestUpdate(ctx, data, dsize);
  if (pctx->operation != (1 << 7) || pctx->op.sig.algctx == ((void *)0) || pctx->op.sig.signature == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 346, __func__), ERR_set_error)((6), (134), ((void *)0));
    return 0;
  }
  signature = pctx->op.sig.signature;
  desc = signature->description != ((void *)0) ? signature->description : "";
  if (signature->digest_sign_update == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 353, __func__), ERR_set_error)(6, 237, "%s digest_sign_update:%s", signature->type_name, desc);
    return 0;
  }
  ERR_set_mark();
  ret = signature->digest_sign_update(pctx->op.sig.algctx, data, dsize);
  if (ret <= 0 && ERR_count_to_mark() == 0)
    (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 361, __func__), ERR_set_error)(6, 234, "%s digest_sign_update:%s", signature->type_name, desc);
  ERR_clear_last_mark();
  return ret;
}

c_fn int EVP_DigestVerifyUpdate(EVP_MD_CTX * ctx, const void * data, size_t dsize) {
  EVP_SIGNATURE * signature;
  const char * desc;
  EVP_PKEY_CTX * pctx = ctx->pctx;
  int ret;
  if ((ctx->flags & 2048) != 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 375, __func__), ERR_set_error)((6), (189), ((void *)0));
    return 0;
  }
  if (pctx == ((void *)0) || pctx->operation != (1 << 8) || pctx->op.sig.algctx == ((void *)0) || pctx->op.sig.signature == ((void *)0))
    return EVP_DigestUpdate(ctx, data, dsize);
  signature = pctx->op.sig.signature;
  desc = signature->description != ((void *)0) ? signature->description : "";
  if (signature->digest_verify_update == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 388, __func__), ERR_set_error)(6, 237, "%s digest_verify_update:%s", signature->type_name, desc);
    return 0;
  }
  ERR_set_mark();
  ret = signature->digest_verify_update(pctx->op.sig.algctx, data, dsize);
  if (ret <= 0 && ERR_count_to_mark() == 0)
    (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 396, __func__), ERR_set_error)(6, 234, "%s digest_verify_update:%s", signature->type_name, desc);
  ERR_clear_last_mark();
  return ret;
}

c_fn int EVP_DigestSignFinal(EVP_MD_CTX * ctx, unsigned char * sigret, size_t * siglen) {
  EVP_SIGNATURE * signature;
  const char * desc;
  int r = 0;
  EVP_PKEY_CTX * dctx = ((void *)0);
  EVP_PKEY_CTX * pctx = ctx->pctx;
  if ((ctx->flags & 2048) != 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 411, __func__), ERR_set_error)((6), (188), ((void *)0));
    return 0;
  }
  if (pctx == ((void *)0) || pctx->operation != (1 << 7) || pctx->op.sig.algctx == ((void *)0) || pctx->op.sig.signature == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 419, __func__), ERR_set_error)((6), (134), ((void *)0));
    return 0;
  }
  signature = pctx->op.sig.signature;
  desc = signature->description != ((void *)0) ? signature->description : "";
  if (signature->digest_sign_final == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 426, __func__), ERR_set_error)(6, 237, "%s digest_sign_final:%s", signature->type_name, desc);
    return 0;
  }
  if (sigret != ((void *)0) && (ctx->flags & 512) == 0) {
    dctx = EVP_PKEY_CTX_dup(pctx);
    if (dctx != ((void *)0))
      pctx = dctx;
  }
  ERR_set_mark();
  r = signature->digest_sign_final(pctx->op.sig.algctx, sigret, siglen, sigret == ((void *)0) ? 0 : *siglen);
  if (!r && ERR_count_to_mark() == 0)
    (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 442, __func__), ERR_set_error)(6, 234, "%s digest_sign_final:%s", signature->type_name, desc);
  ERR_clear_last_mark();
  if (dctx == ((void *)0) && sigret != ((void *)0))
    ctx->flags |= 2048;
  else
    EVP_PKEY_CTX_free(dctx);
  return r;
}

c_fn int EVP_DigestSign(EVP_MD_CTX * ctx, unsigned char * sigret, size_t * siglen, const unsigned char * tbs, size_t tbslen) {
  EVP_PKEY_CTX * pctx = ctx->pctx;
  int ret;
  if (pctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 459, __func__), ERR_set_error)((6), (134), ((void *)0));
    return 0;
  }
  if ((ctx->flags & 2048) != 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 464, __func__), ERR_set_error)((6), (188), ((void *)0));
    return 0;
  }
  if (pctx->operation == (1 << 7) && pctx->op.sig.algctx != ((void *)0) && pctx->op.sig.signature != ((void *)0)) {
    EVP_SIGNATURE * signature = pctx->op.sig.signature;
    if (signature->digest_sign != ((void *)0)) {
      const char * desc = signature->description != ((void *)0) ? signature->description : "";
      if (sigret != ((void *)0))
        ctx->flags |= 2048;
      ERR_set_mark();
      ret = signature->digest_sign(pctx->op.sig.algctx, sigret, siglen, sigret == ((void *)0) ? 0 : *siglen, tbs, tbslen);
      if (ret <= 0 && ERR_count_to_mark() == 0)
        (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 482, __func__), ERR_set_error)(6, 234, "%s digest_sign:%s", signature->type_name, desc);
      ERR_clear_last_mark();
      return ret;
    }
  }
  if (sigret != ((void *)0) && EVP_DigestSignUpdate(ctx, tbs, tbslen) <= 0)
    return 0;
  return EVP_DigestSignFinal(ctx, sigret, siglen);
}

c_fn int EVP_DigestVerifyFinal(EVP_MD_CTX * ctx, const unsigned char * sig, size_t siglen) {
  EVP_SIGNATURE * signature;
  const char * desc;
  int r = 0;
  EVP_PKEY_CTX * dctx = ((void *)0);
  EVP_PKEY_CTX * pctx = ctx->pctx;
  if ((ctx->flags & 2048) != 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 503, __func__), ERR_set_error)((6), (188), ((void *)0));
    return 0;
  }
  if (pctx == ((void *)0) || pctx->operation != (1 << 8) || pctx->op.sig.algctx == ((void *)0) || pctx->op.sig.signature == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 511, __func__), ERR_set_error)((6), (134), ((void *)0));
    return 0;
  }
  signature = pctx->op.sig.signature;
  desc = signature->description != ((void *)0) ? signature->description : "";
  if (signature->digest_verify_final == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 518, __func__), ERR_set_error)(6, 237, "%s digest_verify_final:%s", signature->type_name, desc);
    return 0;
  }
  if ((ctx->flags & 512) == 0) {
    dctx = EVP_PKEY_CTX_dup(pctx);
    if (dctx != ((void *)0))
      pctx = dctx;
  }
  ERR_set_mark();
  r = signature->digest_verify_final(pctx->op.sig.algctx, sig, siglen);
  if (!r && ERR_count_to_mark() == 0)
    (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 533, __func__), ERR_set_error)(6, 234, "%s digest_verify_final:%s", signature->type_name, desc);
  ERR_clear_last_mark();
  if (dctx == ((void *)0))
    ctx->flags |= 2048;
  else
    EVP_PKEY_CTX_free(dctx);
  return r;
}

c_fn int EVP_DigestVerify(EVP_MD_CTX * ctx, const unsigned char * sigret, size_t siglen, const unsigned char * tbs, size_t tbslen) {
  EVP_PKEY_CTX * pctx = ctx->pctx;
  if (pctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 549, __func__), ERR_set_error)((6), (134), ((void *)0));
    return -1;
  }
  if ((ctx->flags & 2048) != 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 554, __func__), ERR_set_error)((6), (188), ((void *)0));
    return 0;
  }
  if (pctx->operation == (1 << 8) && pctx->op.sig.algctx != ((void *)0) && pctx->op.sig.signature != ((void *)0)) {
    if (pctx->op.sig.signature->digest_verify != ((void *)0)) {
      EVP_SIGNATURE * signature = pctx->op.sig.signature;
      const char * desc = signature->description != ((void *)0) ? signature->description : "";
      int ret;
      ctx->flags |= 2048;
      ERR_set_mark();
      ret = signature->digest_verify(pctx->op.sig.algctx, sigret, siglen, tbs, tbslen);
      if (ret <= 0 && ERR_count_to_mark() == 0)
        (ERR_new(), ERR_set_debug("crypto/evp/m_sigver.c", 570, __func__), ERR_set_error)(6, 234, "%s digest_verify:%s", signature->type_name, desc);
      ERR_clear_last_mark();
      return ret;
    }
  }
  if (EVP_DigestVerifyUpdate(ctx, tbs, tbslen) <= 0)
    return -1;
  return EVP_DigestVerifyFinal(ctx, sigret, siglen);
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.MSigver
