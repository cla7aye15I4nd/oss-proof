import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEncodeDecode.DecoderPkey

open C99

c_tu_begin sourceTU "crypto/encode_decode/decoder_pkey.c"


c_typedef unsigned long size_t;

c_global extern const char *const OSSL_DECODER_PARAM_properties;

c_global extern const char *const OSSL_OBJECT_PARAM_data_structure;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef int (*OPENSSL_sk_compfunc)(const void *, const void *);

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto void * OPENSSL_sk_set(OPENSSL_STACK * st, int i, const void * data);

c_proto OPENSSL_STACK * OPENSSL_sk_new(OPENSSL_sk_compfunc cmp);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_new_reserve(OPENSSL_sk_compfunc c, int n);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto int OPENSSL_sk_reserve(OPENSSL_STACK * st, int n);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto OPENSSL_STACK * OPENSSL_sk_deep_copy(const OPENSSL_STACK * arg0, OPENSSL_sk_copyfunc c, OPENSSL_sk_freefunc f);

c_proto int OPENSSL_sk_insert(OPENSSL_STACK * sk, const void * data, int where);

c_proto void * OPENSSL_sk_delete(OPENSSL_STACK * st, int loc);

c_proto void * OPENSSL_sk_delete_ptr(OPENSSL_STACK * st, const void * p);

c_proto int OPENSSL_sk_find(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_find_ex(const OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_find_all(const OPENSSL_STACK * st, const void * data, int * pnum);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto int OPENSSL_sk_unshift(OPENSSL_STACK * st, const void * data);

c_proto void * OPENSSL_sk_shift(OPENSSL_STACK * st);

c_proto void * OPENSSL_sk_pop(OPENSSL_STACK * st);

c_proto void OPENSSL_sk_zero(OPENSSL_STACK * st);

c_proto OPENSSL_sk_compfunc OPENSSL_sk_set_cmp_func(OPENSSL_STACK * sk, OPENSSL_sk_compfunc cmp);

c_proto OPENSSL_STACK * OPENSSL_sk_dup(const OPENSSL_STACK * st);

c_proto void OPENSSL_sk_sort(OPENSSL_STACK * st);

c_proto int OPENSSL_sk_is_sorted(const OPENSSL_STACK * st);

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_pkey_asn1_method_st;

c_typedef struct evp_pkey_asn1_method_st EVP_PKEY_ASN1_METHOD;

c_fwd struct evp_keymgmt_st;

c_typedef struct evp_keymgmt_st EVP_KEYMGMT;

c_fwd struct dh_st;

c_fwd struct dsa_st;

c_fwd struct rsa_st;

c_fwd struct ec_key_st;

c_fwd struct ui_method_st;

c_typedef struct ui_method_st UI_METHOD;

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

c_typedef_fn int pem_password_cb(char *, int, int, void *);

c_fwd struct ossl_decoder_st;

c_typedef struct ossl_decoder_st OSSL_DECODER;

c_fwd struct ossl_decoder_ctx_st;

c_typedef struct ossl_decoder_ctx_st OSSL_DECODER_CTX;

c_fwd struct ossl_core_bio_st;

c_typedef struct ossl_core_bio_st OSSL_CORE_BIO;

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

c_typedef_fn int OSSL_PASSPHRASE_CALLBACK(char *, size_t, size_t *, const OSSL_PARAM *, void *);

c_proto void * OSSL_PROVIDER_get0_provider_ctx(const OSSL_PROVIDER * prov);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef void CRYPTO_RWLOCK;

c_proto CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void);

c_proto int CRYPTO_THREAD_read_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_proto void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock);

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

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

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto const OSSL_PARAM * OSSL_PARAM_locate_const(const OSSL_PARAM * p, const char * key);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto int OSSL_PARAM_get_utf8_string(const OSSL_PARAM * p, char * * val, size_t max_len);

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

c_typedef_fn void * OSSL_FUNC_decoder_newctx_fn(void *);

c_typedef_fn void OSSL_FUNC_decoder_freectx_fn(void *);

c_typedef_fn int OSSL_FUNC_decoder_get_params_fn(OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_decoder_gettable_params_fn(void *);

c_typedef_fn int OSSL_FUNC_decoder_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_decoder_settable_ctx_params_fn(void *);

c_typedef_fn int OSSL_FUNC_decoder_does_selection_fn(void *, int);

c_typedef_fn int OSSL_FUNC_decoder_decode_fn(void *, OSSL_CORE_BIO *, int, OSSL_CALLBACK *, void *, OSSL_PASSPHRASE_CALLBACK *, void *);

c_typedef_fn int OSSL_FUNC_decoder_export_object_fn(void *, const void *, size_t, OSSL_CALLBACK *, void *);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_proto EVP_KEYMGMT * EVP_KEYMGMT_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto int EVP_KEYMGMT_up_ref(EVP_KEYMGMT * keymgmt);

c_proto void EVP_KEYMGMT_free(EVP_KEYMGMT * keymgmt);

c_proto const OSSL_PROVIDER * EVP_KEYMGMT_get0_provider(const EVP_KEYMGMT * keymgmt);

c_proto int EVP_KEYMGMT_is_a(const EVP_KEYMGMT * keymgmt, const char * name);

c_proto void EVP_KEYMGMT_do_all_provided(OSSL_LIB_CTX * libctx, void (*fn)(EVP_KEYMGMT *, void *), void * arg);

c_fwd struct stack_st_X509_ATTRIBUTE;

c_typedef int (*OPENSSL_LH_COMPFUNC)(const void *, const void *);

c_typedef int (*OPENSSL_LH_COMPFUNCTHUNK)(const void *, const void *, OPENSSL_LH_COMPFUNC);

c_typedef unsigned long (*OPENSSL_LH_HASHFUNC)(const void *);

c_typedef unsigned long (*OPENSSL_LH_HASHFUNCTHUNK)(const void *, OPENSSL_LH_HASHFUNC);

c_typedef void (*OPENSSL_LH_DOALL_FUNC)(void *);

c_typedef void (*OPENSSL_LH_DOALL_FUNC_THUNK)(void *, OPENSSL_LH_DOALL_FUNC);

c_typedef void (*OPENSSL_LH_DOALL_FUNCARG)(void *, void *);

c_typedef void (*OPENSSL_LH_DOALL_FUNCARG_THUNK)(void *, void *, OPENSSL_LH_DOALL_FUNCARG);

c_fwd struct lhash_st;

c_typedef struct lhash_st OPENSSL_LHASH;

c_proto int OPENSSL_LH_error(OPENSSL_LHASH * lh);

c_proto OPENSSL_LHASH * OPENSSL_LH_new(OPENSSL_LH_HASHFUNC h, OPENSSL_LH_COMPFUNC c);

c_proto OPENSSL_LHASH * OPENSSL_LH_set_thunks(OPENSSL_LHASH * lh, OPENSSL_LH_HASHFUNCTHUNK hw, OPENSSL_LH_COMPFUNCTHUNK cw, OPENSSL_LH_DOALL_FUNC_THUNK daw, OPENSSL_LH_DOALL_FUNCARG_THUNK daaw);

c_proto void OPENSSL_LH_free(OPENSSL_LHASH * lh);

c_proto void OPENSSL_LH_flush(OPENSSL_LHASH * lh);

c_proto void * OPENSSL_LH_insert(OPENSSL_LHASH * lh, void * data);

c_proto void * OPENSSL_LH_delete(OPENSSL_LHASH * lh, const void * data);

c_proto void * OPENSSL_LH_retrieve(OPENSSL_LHASH * lh, const void * data);

c_proto void OPENSSL_LH_doall(OPENSSL_LHASH * lh, OPENSSL_LH_DOALL_FUNC func);

c_proto void OPENSSL_LH_doall_arg(OPENSSL_LHASH * lh, OPENSSL_LH_DOALL_FUNCARG func, void * arg);

c_proto unsigned long OPENSSL_LH_num_items(const OPENSSL_LHASH * lh);

c_proto unsigned long OPENSSL_LH_get_down_load(const OPENSSL_LHASH * lh);

c_proto void OPENSSL_LH_set_down_load(OPENSSL_LHASH * lh, unsigned long down_load);

c_proto const OSSL_PROVIDER * OSSL_DECODER_get0_provider(const OSSL_DECODER * encoder);

c_proto const char * OSSL_DECODER_get0_properties(const OSSL_DECODER * encoder);

c_proto const char * OSSL_DECODER_get0_name(const OSSL_DECODER * decoder);

c_proto const char * OSSL_DECODER_get0_description(const OSSL_DECODER * decoder);

c_proto void OSSL_DECODER_do_all_provided(OSSL_LIB_CTX * libctx, void (*fn)(OSSL_DECODER *, void *), void * arg);

c_proto OSSL_DECODER_CTX * OSSL_DECODER_CTX_new(void);

c_proto int OSSL_DECODER_CTX_set_params(OSSL_DECODER_CTX * ctx, const OSSL_PARAM * params);

c_proto void OSSL_DECODER_CTX_free(OSSL_DECODER_CTX * ctx);

c_proto int OSSL_DECODER_CTX_set_selection(OSSL_DECODER_CTX * ctx, int selection);

c_proto int OSSL_DECODER_CTX_set_input_type(OSSL_DECODER_CTX * ctx, const char * input_type);

c_proto int OSSL_DECODER_CTX_set_input_structure(OSSL_DECODER_CTX * ctx, const char * input_structure);

c_proto int OSSL_DECODER_CTX_add_extra(OSSL_DECODER_CTX * ctx, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int OSSL_DECODER_CTX_get_num_decoders(OSSL_DECODER_CTX * ctx);

c_fwd struct ossl_decoder_instance_st;

c_typedef struct ossl_decoder_instance_st OSSL_DECODER_INSTANCE;

c_proto OSSL_DECODER * OSSL_DECODER_INSTANCE_get_decoder(OSSL_DECODER_INSTANCE * decoder_inst);

c_proto void * OSSL_DECODER_INSTANCE_get_decoder_ctx(OSSL_DECODER_INSTANCE * decoder_inst);

c_typedef_fn int OSSL_DECODER_CONSTRUCT(OSSL_DECODER_INSTANCE *, const OSSL_PARAM *, void *);

c_typedef_fn void OSSL_DECODER_CLEANUP(void *);

c_proto int OSSL_DECODER_CTX_set_construct(OSSL_DECODER_CTX * ctx, OSSL_DECODER_CONSTRUCT * construct);

c_proto int OSSL_DECODER_CTX_set_construct_data(OSSL_DECODER_CTX * ctx, void * construct_data);

c_proto int OSSL_DECODER_CTX_set_cleanup(OSSL_DECODER_CTX * ctx, OSSL_DECODER_CLEANUP * cleanup);

c_proto OSSL_DECODER_CONSTRUCT * OSSL_DECODER_CTX_get_construct(OSSL_DECODER_CTX * ctx);

c_proto void * OSSL_DECODER_CTX_get_construct_data(OSSL_DECODER_CTX * ctx);

c_proto OSSL_DECODER_CLEANUP * OSSL_DECODER_CTX_get_cleanup(OSSL_DECODER_CTX * ctx);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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

c_struct evp_keymgmt_util_try_import_data_st {
  EVP_KEYMGMT * keymgmt;
  void * keydata;
  int selection;
};

c_proto int evp_keymgmt_util_try_import(const OSSL_PARAM * params, void * arg);

c_proto EVP_PKEY * evp_keymgmt_util_make_pkey(EVP_KEYMGMT * keymgmt, void * keydata);

c_proto void evp_keymgmt_freedata(const EVP_KEYMGMT * keymgmt, void * keyddata);

c_proto int evp_keymgmt_has_load(const EVP_KEYMGMT * keymgmt);

c_proto void * evp_keymgmt_load(const EVP_KEYMGMT * keymgmt, const void * objref, size_t objref_sz);

c_proto OSSL_DECODER_INSTANCE * ossl_decoder_instance_new(OSSL_DECODER * decoder, void * decoderctx);

c_proto void ossl_decoder_instance_free(OSSL_DECODER_INSTANCE * decoder_inst);

c_proto void ossl_decoder_ctx_set_harderr(OSSL_DECODER_CTX * ctx);

c_proto OSSL_DECODER_INSTANCE * ossl_decoder_instance_dup(const OSSL_DECODER_INSTANCE * src);

c_proto int ossl_decoder_ctx_add_decoder_inst(OSSL_DECODER_CTX * ctx, OSSL_DECODER_INSTANCE * di);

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

c_proto unsigned long ossl_lh_strcasehash(const char * arg0);

c_proto void * ossl_lib_ctx_get_data(OSSL_LIB_CTX * arg0, int arg1);

c_enum { is_expl_passphrase = 1, is_pem_password, is_ossl_passphrase, is_ui_method };

c_struct ossl_passphrase_data_st {
  unsigned int type;
  union {
    struct {
      char * passphrase_copy;
      size_t passphrase_len;
    } expl_passphrase;
    struct {
      pem_password_cb * password_cb;
      void * password_cbarg;
    } pem_password;
    struct {
      OSSL_PASSPHRASE_CALLBACK * passphrase_cb;
      void * passphrase_cbarg;
    } ossl_passphrase;
    struct {
      const UI_METHOD * ui_method;
      void * ui_method_data;
    } ui_method;
  } _;
  unsigned int flag_cache_passphrase : 1;
  char * cached_passphrase;
  size_t cached_passphrase_len;
};

c_proto int ossl_pw_set_passphrase(struct ossl_passphrase_data_st * data, const unsigned char * passphrase, size_t passphrase_len);

c_proto int ossl_pw_set_pem_password_cb(struct ossl_passphrase_data_st * data, pem_password_cb * cb, void * cbarg);

c_proto int ossl_pw_set_ossl_passphrase_cb(struct ossl_passphrase_data_st * data, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg);

c_proto int ossl_pw_set_ui_method(struct ossl_passphrase_data_st * data, const UI_METHOD * ui_method, void * ui_data);

c_fwd struct ossl_property_list_st;

c_typedef struct ossl_property_list_st OSSL_PROPERTY_LIST;

c_proto OSSL_PROPERTY_LIST * ossl_parse_query(OSSL_LIB_CTX * ctx, const char * s, int create_values);

c_proto int ossl_property_match_count(const OSSL_PROPERTY_LIST * query, const OSSL_PROPERTY_LIST * defn);

c_proto void ossl_property_free(OSSL_PROPERTY_LIST * p);

c_proto OSSL_PROPERTY_LIST * * ossl_ctx_global_properties(OSSL_LIB_CTX * ctx, int loadconfig);

c_proto OSSL_PROPERTY_LIST * ossl_property_merge(const OSSL_PROPERTY_LIST * a, const OSSL_PROPERTY_LIST * b);

c_struct ossl_endecode_base_st {
  OSSL_PROVIDER * prov;
  int id;
  int no_store;
  char * name;
  const OSSL_ALGORITHM * algodef;
  OSSL_PROPERTY_LIST * parsed_propdef;
  CRYPTO_REF_COUNT refcnt;
};

c_struct ossl_decoder_st {
  struct ossl_endecode_base_st base;
  OSSL_FUNC_decoder_newctx_fn * newctx;
  OSSL_FUNC_decoder_freectx_fn * freectx;
  OSSL_FUNC_decoder_get_params_fn * get_params;
  OSSL_FUNC_decoder_gettable_params_fn * gettable_params;
  OSSL_FUNC_decoder_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_decoder_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_decoder_does_selection_fn * does_selection;
  OSSL_FUNC_decoder_decode_fn * decode;
  OSSL_FUNC_decoder_export_object_fn * export_object;
};

c_struct ossl_decoder_instance_st {
  OSSL_DECODER * decoder;
  void * decoderctx;
  const char * input_type;
  const char * input_structure;
  int input_type_id;
  int order;
  int score;
  unsigned int flag_input_structure_was_set : 1;
};

c_fwd struct stack_st_OSSL_DECODER_INSTANCE;

c_typedef void (*sk_OSSL_DECODER_INSTANCE_freefunc)(OSSL_DECODER_INSTANCE *);

c_typedef OSSL_DECODER_INSTANCE * (*sk_OSSL_DECODER_INSTANCE_copyfunc)(const OSSL_DECODER_INSTANCE *);

c_fn static inline void sk_OSSL_DECODER_INSTANCE_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OSSL_DECODER_INSTANCE_freefunc freefunc = (sk_OSSL_DECODER_INSTANCE_freefunc)freefunc_arg;
  freefunc((OSSL_DECODER_INSTANCE *)ptr);
}

c_fn static inline void * sk_OSSL_DECODER_INSTANCE_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OSSL_DECODER_INSTANCE_copyfunc copyfunc = (sk_OSSL_DECODER_INSTANCE_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OSSL_DECODER_INSTANCE *)ptr);
}

c_fn static inline int sk_OSSL_DECODER_INSTANCE_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OSSL_DECODER_INSTANCE *const *, const OSSL_DECODER_INSTANCE *const *) = (int (*)(const OSSL_DECODER_INSTANCE *const *, const OSSL_DECODER_INSTANCE *const *))(cmp);
  const OSSL_DECODER_INSTANCE *const * at = (const OSSL_DECODER_INSTANCE *const *)a;
  const OSSL_DECODER_INSTANCE *const * bt = (const OSSL_DECODER_INSTANCE *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_DECODER_INSTANCE * sk_OSSL_DECODER_INSTANCE_deep_copy(const struct stack_st_OSSL_DECODER_INSTANCE * sk, sk_OSSL_DECODER_INSTANCE_copyfunc copyfunc, sk_OSSL_DECODER_INSTANCE_freefunc freefunc) {
  OPENSSL_STACK * ret = OPENSSL_sk_deep_copy((const OPENSSL_STACK *)sk, (OPENSSL_sk_copyfunc)copyfunc, (OPENSSL_sk_freefunc)freefunc);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_DECODER_INSTANCE_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_DECODER_INSTANCE_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_DECODER_INSTANCE_copyfunc_thunk);
  return (struct stack_st_OSSL_DECODER_INSTANCE *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_struct ossl_decoder_ctx_st {
  const char * start_input_type;
  const char * input_structure;
  int selection;
  struct stack_st_OSSL_DECODER_INSTANCE * decoder_insts;
  OSSL_DECODER_CONSTRUCT * construct;
  OSSL_DECODER_CLEANUP * cleanup;
  void * construct_data;
  struct ossl_passphrase_data_st pwdata;
  int harderr;
  int frozen;
};

c_proto const OSSL_PROPERTY_LIST * ossl_decoder_parsed_properties(const OSSL_DECODER * decoder);

c_fwd struct ossl_namemap_st;

c_typedef struct ossl_namemap_st OSSL_NAMEMAP;

c_proto OSSL_NAMEMAP * ossl_namemap_stored(OSSL_LIB_CTX * libctx);

c_proto int ossl_namemap_name2num(const OSSL_NAMEMAP * namemap, const char * name);

c_fn int OSSL_DECODER_CTX_set_passphrase(OSSL_DECODER_CTX * ctx, const unsigned char * kstr, size_t klen) {
  return ossl_pw_set_passphrase(&ctx->pwdata, kstr, klen);
}

c_fn int OSSL_DECODER_CTX_set_passphrase_ui(OSSL_DECODER_CTX * ctx, const UI_METHOD * ui_method, void * ui_data) {
  return ossl_pw_set_ui_method(&ctx->pwdata, ui_method, ui_data);
}

c_fn int OSSL_DECODER_CTX_set_pem_password_cb(OSSL_DECODER_CTX * ctx, pem_password_cb * cb, void * cbarg) {
  return ossl_pw_set_pem_password_cb(&ctx->pwdata, cb, cbarg);
}

c_fn int OSSL_DECODER_CTX_set_passphrase_cb(OSSL_DECODER_CTX * ctx, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  return ossl_pw_set_ossl_passphrase_cb(&ctx->pwdata, cb, cbarg);
}

c_fwd struct stack_st_EVP_KEYMGMT;

c_typedef int (*sk_EVP_KEYMGMT_compfunc)(const EVP_KEYMGMT *const *, const EVP_KEYMGMT *const *);

c_typedef void (*sk_EVP_KEYMGMT_freefunc)(EVP_KEYMGMT *);

c_typedef EVP_KEYMGMT * (*sk_EVP_KEYMGMT_copyfunc)(const EVP_KEYMGMT *);

c_fn static inline void sk_EVP_KEYMGMT_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_EVP_KEYMGMT_freefunc freefunc = (sk_EVP_KEYMGMT_freefunc)freefunc_arg;
  freefunc((EVP_KEYMGMT *)ptr);
}

c_fn static inline void * sk_EVP_KEYMGMT_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_EVP_KEYMGMT_copyfunc copyfunc = (sk_EVP_KEYMGMT_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const EVP_KEYMGMT *)ptr);
}

c_fn static inline int sk_EVP_KEYMGMT_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const EVP_KEYMGMT *const *, const EVP_KEYMGMT *const *) = (int (*)(const EVP_KEYMGMT *const *, const EVP_KEYMGMT *const *))(cmp);
  const EVP_KEYMGMT *const * at = (const EVP_KEYMGMT *const *)a;
  const EVP_KEYMGMT *const * bt = (const EVP_KEYMGMT *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_EVP_KEYMGMT_num(const struct stack_st_EVP_KEYMGMT * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline EVP_KEYMGMT * sk_EVP_KEYMGMT_value(const struct stack_st_EVP_KEYMGMT * sk, int idx) {
  return (EVP_KEYMGMT *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_EVP_KEYMGMT * sk_EVP_KEYMGMT_new(sk_EVP_KEYMGMT_compfunc compare) {
  OPENSSL_STACK * ret = OPENSSL_sk_new((OPENSSL_sk_compfunc)compare);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_EVP_KEYMGMT_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_EVP_KEYMGMT_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_EVP_KEYMGMT_copyfunc_thunk);
  return (struct stack_st_EVP_KEYMGMT *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_EVP_KEYMGMT * sk_EVP_KEYMGMT_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_EVP_KEYMGMT_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_EVP_KEYMGMT_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_EVP_KEYMGMT_copyfunc_thunk);
  return (struct stack_st_EVP_KEYMGMT *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_EVP_KEYMGMT * sk_EVP_KEYMGMT_new_reserve(sk_EVP_KEYMGMT_compfunc compare, int n) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_reserve((OPENSSL_sk_compfunc)compare, n);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_EVP_KEYMGMT_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_EVP_KEYMGMT_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_EVP_KEYMGMT_copyfunc_thunk);
  return (struct stack_st_EVP_KEYMGMT *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_EVP_KEYMGMT_reserve(struct stack_st_EVP_KEYMGMT * sk, int n) {
  return OPENSSL_sk_reserve((OPENSSL_STACK *)sk, n);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_EVP_KEYMGMT_free(struct stack_st_EVP_KEYMGMT * sk) {
  OPENSSL_sk_free((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_EVP_KEYMGMT_zero(struct stack_st_EVP_KEYMGMT * sk) {
  OPENSSL_sk_zero((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline EVP_KEYMGMT * sk_EVP_KEYMGMT_delete(struct stack_st_EVP_KEYMGMT * sk, int i) {
  return (EVP_KEYMGMT *)OPENSSL_sk_delete((OPENSSL_STACK *)sk, i);
}

c_pp "__attribute__((unused))"
c_fn static inline EVP_KEYMGMT * sk_EVP_KEYMGMT_delete_ptr(struct stack_st_EVP_KEYMGMT * sk, EVP_KEYMGMT * ptr) {
  return (EVP_KEYMGMT *)OPENSSL_sk_delete_ptr((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_EVP_KEYMGMT_push(struct stack_st_EVP_KEYMGMT * sk, EVP_KEYMGMT * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_EVP_KEYMGMT_unshift(struct stack_st_EVP_KEYMGMT * sk, EVP_KEYMGMT * ptr) {
  return OPENSSL_sk_unshift((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline EVP_KEYMGMT * sk_EVP_KEYMGMT_pop(struct stack_st_EVP_KEYMGMT * sk) {
  return (EVP_KEYMGMT *)OPENSSL_sk_pop((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline EVP_KEYMGMT * sk_EVP_KEYMGMT_shift(struct stack_st_EVP_KEYMGMT * sk) {
  return (EVP_KEYMGMT *)OPENSSL_sk_shift((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_EVP_KEYMGMT_pop_free(struct stack_st_EVP_KEYMGMT * sk, sk_EVP_KEYMGMT_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_EVP_KEYMGMT_freefunc_thunk;
  sk = (struct stack_st_EVP_KEYMGMT *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_EVP_KEYMGMT_insert(struct stack_st_EVP_KEYMGMT * sk, EVP_KEYMGMT * ptr, int idx) {
  return OPENSSL_sk_insert((OPENSSL_STACK *)sk, (const void *)ptr, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline EVP_KEYMGMT * sk_EVP_KEYMGMT_set(struct stack_st_EVP_KEYMGMT * sk, int idx, EVP_KEYMGMT * ptr) {
  return (EVP_KEYMGMT *)OPENSSL_sk_set((OPENSSL_STACK *)sk, idx, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_EVP_KEYMGMT_find(const struct stack_st_EVP_KEYMGMT * sk, EVP_KEYMGMT * ptr) {
  return OPENSSL_sk_find((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_EVP_KEYMGMT_find_ex(const struct stack_st_EVP_KEYMGMT * sk, EVP_KEYMGMT * ptr) {
  return OPENSSL_sk_find_ex((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_EVP_KEYMGMT_find_all(const struct stack_st_EVP_KEYMGMT * sk, EVP_KEYMGMT * ptr, int * pnum) {
  return OPENSSL_sk_find_all((const OPENSSL_STACK *)sk, (const void *)ptr, pnum);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_EVP_KEYMGMT_sort(struct stack_st_EVP_KEYMGMT * sk) {
  OPENSSL_sk_sort((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_EVP_KEYMGMT_is_sorted(const struct stack_st_EVP_KEYMGMT * sk) {
  return OPENSSL_sk_is_sorted((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_EVP_KEYMGMT * sk_EVP_KEYMGMT_dup(const struct stack_st_EVP_KEYMGMT * sk) {
  OPENSSL_STACK * ret = OPENSSL_sk_dup((const OPENSSL_STACK *)sk);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_EVP_KEYMGMT_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_EVP_KEYMGMT_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_EVP_KEYMGMT_copyfunc_thunk);
  return (struct stack_st_EVP_KEYMGMT *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_EVP_KEYMGMT * sk_EVP_KEYMGMT_deep_copy(const struct stack_st_EVP_KEYMGMT * sk, sk_EVP_KEYMGMT_copyfunc copyfunc, sk_EVP_KEYMGMT_freefunc freefunc) {
  OPENSSL_STACK * ret = OPENSSL_sk_deep_copy((const OPENSSL_STACK *)sk, (OPENSSL_sk_copyfunc)copyfunc, (OPENSSL_sk_freefunc)freefunc);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_EVP_KEYMGMT_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_EVP_KEYMGMT_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_EVP_KEYMGMT_copyfunc_thunk);
  return (struct stack_st_EVP_KEYMGMT *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline sk_EVP_KEYMGMT_compfunc sk_EVP_KEYMGMT_set_cmp_func(struct stack_st_EVP_KEYMGMT * sk, sk_EVP_KEYMGMT_compfunc compare) {
  return (sk_EVP_KEYMGMT_compfunc)OPENSSL_sk_set_cmp_func((OPENSSL_STACK *)sk, (OPENSSL_sk_compfunc)compare);
}

c_struct decoder_pkey_data_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
  int selection;
  struct stack_st_EVP_KEYMGMT * keymgmts;
  char * object_type;
  void * * object;
  OSSL_DECODER_CTX * ctx;
};

c_fn static int decoder_construct_pkey(OSSL_DECODER_INSTANCE * decoder_inst, const OSSL_PARAM * params, void * construct_data) {
  struct decoder_pkey_data_st * data = construct_data;
  OSSL_DECODER * decoder = OSSL_DECODER_INSTANCE_get_decoder(decoder_inst);
  void * decoderctx = OSSL_DECODER_INSTANCE_get_decoder_ctx(decoder_inst);
  const OSSL_PROVIDER * decoder_prov = OSSL_DECODER_get0_provider(decoder);
  EVP_KEYMGMT * keymgmt = ((void *)0);
  const OSSL_PROVIDER * keymgmt_prov = ((void *)0);
  int i;
  int end;
  void * object_ref = ((void *)0);
  size_t object_ref_sz = 0;
  const OSSL_PARAM * p;
  p = OSSL_PARAM_locate_const(params, "data-type");
  if (p != ((void *)0)) {
    char * object_type = ((void *)0);
    if (!OSSL_PARAM_get_utf8_string(p, &object_type, 0))
      return 0;
    CRYPTO_free(data->object_type, "crypto/encode_decode/decoder_pkey.c", 100);
    data->object_type = object_type;
  }
  p = OSSL_PARAM_locate_const(params, "reference");
  if (p == ((void *)0) || p->data_type != 5)
    return 0;
  object_ref = p->data;
  object_ref_sz = p->data_size;
  end = sk_EVP_KEYMGMT_num(data->keymgmts);
  for (i = 0; i < end; i++) {
    keymgmt = sk_EVP_KEYMGMT_value(data->keymgmts, i);
    keymgmt_prov = EVP_KEYMGMT_get0_provider(keymgmt);
    if (keymgmt_prov == decoder_prov && evp_keymgmt_has_load(keymgmt) && EVP_KEYMGMT_is_a(keymgmt, data->object_type))
      break;
  }
  if (i < end) {
    if (!EVP_KEYMGMT_up_ref(keymgmt))
      return 0;
  } else
    if ((keymgmt = EVP_KEYMGMT_fetch(data->libctx, data->object_type, data->propq)) != ((void *)0)) {
      keymgmt_prov = EVP_KEYMGMT_get0_provider(keymgmt);
    }
  if (keymgmt != ((void *)0)) {
    EVP_PKEY * pkey = ((void *)0);
    void * keydata = ((void *)0);
    if (keymgmt_prov == decoder_prov) {
      keydata = evp_keymgmt_load(keymgmt, object_ref, object_ref_sz);
    } else {
      struct evp_keymgmt_util_try_import_data_st import_data;
      import_data.keymgmt = keymgmt;
      import_data.keydata = ((void *)0);
      if (data->selection == 0)
        import_data.selection = ((1 | 2) | (4 | 128));
      else
        import_data.selection = data->selection;
      (void)decoder->export_object(decoderctx, object_ref, object_ref_sz, &evp_keymgmt_util_try_import, &import_data);
      keydata = import_data.keydata;
      import_data.keydata = ((void *)0);
    }
    if (keydata == ((void *)0))
      ossl_decoder_ctx_set_harderr(data->ctx);
    if (keydata != ((void *)0) && (pkey = evp_keymgmt_util_make_pkey(keymgmt, keydata)) == ((void *)0))
      evp_keymgmt_freedata(keymgmt, keydata);
    *data->object = pkey;
    EVP_KEYMGMT_free(keymgmt);
  }
  return (*data->object != ((void *)0));
}

c_fn static void decoder_clean_pkey_construct_arg(void * construct_data) {
  struct decoder_pkey_data_st * data = construct_data;
  if (data != ((void *)0)) {
    sk_EVP_KEYMGMT_pop_free(data->keymgmts, EVP_KEYMGMT_free);
    CRYPTO_free(data->propq, "crypto/encode_decode/decoder_pkey.c", 210);
    CRYPTO_free(data->object_type, "crypto/encode_decode/decoder_pkey.c", 211);
    CRYPTO_free(data, "crypto/encode_decode/decoder_pkey.c", 212);
  }
}

c_struct collect_data_st {
  OSSL_LIB_CTX * libctx;
  OSSL_DECODER_CTX * ctx;
  const char * keytype;
  int keytype_id;
  int sm2_id;
  int total;
  char error_occurred;
  char keytype_resolved;
  OSSL_PROPERTY_LIST * pq;
  struct stack_st_EVP_KEYMGMT * keymgmts;
};

c_fn static int collect_decoder_keymgmt(EVP_KEYMGMT * keymgmt, OSSL_DECODER * decoder, void * provctx, struct collect_data_st * data) {
  void * decoderctx = ((void *)0);
  OSSL_DECODER_INSTANCE * di = ((void *)0);
  const OSSL_PROPERTY_LIST * props;
  if (keymgmt->name_id != decoder->base.id)
    return 0;
  if ((decoderctx = decoder->newctx(provctx)) == ((void *)0)) {
    data->error_occurred = 1;
    return 0;
  }
  if ((di = ossl_decoder_instance_new(decoder, decoderctx)) == ((void *)0)) {
    decoder->freectx(decoderctx);
    data->error_occurred = 1;
    return 0;
  }
  if (data->ctx->start_input_type != ((void *)0) && di->input_type != ((void *)0) && OPENSSL_strcasecmp(di->input_type, data->ctx->start_input_type) != 0 && (OPENSSL_strcasecmp(di->input_type, "DER") != 0 || OPENSSL_strcasecmp(data->ctx->start_input_type, "PEM") != 0)) {
    ossl_decoder_instance_free(di);
    return 0;
  }
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      BIO_printf(trc_out, "(ctx %p) Checking out decoder %p (%s):\x0a    %s with %s\x0a", (void *)data->ctx, (void *)decoder, OSSL_DECODER_get0_description(decoder), OSSL_DECODER_get0_name(decoder), OSSL_DECODER_get0_properties(decoder));
    }
  } while (0);
  props = ossl_decoder_parsed_properties(decoder);
  if (data->pq != ((void *)0) && props != ((void *)0)) {
    di->score = ossl_property_match_count(data->pq, props);
    if (di->score < 0) {
      ossl_decoder_instance_free(di);
      return 0;
    }
  }
  if (!ossl_decoder_ctx_add_decoder_inst(data->ctx, di)) {
    ossl_decoder_instance_free(di);
    data->error_occurred = 1;
    return 0;
  }
  ++data->total;
  return 1;
}

c_fn static void collect_decoder(OSSL_DECODER * decoder, void * arg) {
  struct collect_data_st * data = arg;
  struct stack_st_EVP_KEYMGMT * keymgmts = data->keymgmts;
  int i;
  int end_i;
  EVP_KEYMGMT * keymgmt;
  const OSSL_PROVIDER * prov;
  void * provctx;
  if (data->error_occurred)
    return;
  prov = OSSL_DECODER_get0_provider(decoder);
  provctx = OSSL_PROVIDER_get0_provider_ctx(prov);
  if (decoder->does_selection != ((void *)0) && !decoder->does_selection(provctx, data->ctx->selection))
    return;
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      BIO_printf(trc_out, "(ctx %p) Checking out decoder %p (%s):\x0a    %s with %s\x0a", (void *)data->ctx, (void *)decoder, OSSL_DECODER_get0_description(decoder), OSSL_DECODER_get0_name(decoder), OSSL_DECODER_get0_properties(decoder));
    }
  } while (0);
  end_i = sk_EVP_KEYMGMT_num(keymgmts);
  for (i = 0; i < end_i; ++i) {
    keymgmt = sk_EVP_KEYMGMT_value(keymgmts, i);
    if (collect_decoder_keymgmt(keymgmt, decoder, provctx, data))
      break;
    if (data->error_occurred)
      return;
  }
}

c_fn static int check_keymgmt(EVP_KEYMGMT * keymgmt, struct collect_data_st * data) {
  if (data->keytype == ((void *)0))
    return 1;
  if (!data->keytype_resolved) {
    OSSL_NAMEMAP * namemap = ossl_namemap_stored(data->libctx);
    data->keytype_id = ossl_namemap_name2num(namemap, data->keytype);
    if (data->keytype_id != 0 && (strcmp(data->keytype, "id-ecPublicKey") == 0 || strcmp(data->keytype, "1.2.840.10045.2.1") == 0))
      data->sm2_id = ossl_namemap_name2num(namemap, "SM2");
    data->keytype_resolved = 1;
  }
  if (data->keytype_id == 0)
    return 0;
  if (keymgmt->name_id != data->keytype_id && keymgmt->name_id != data->sm2_id)
    return 0;
  return 1;
}

c_fn static void collect_keymgmt(EVP_KEYMGMT * keymgmt, void * arg) {
  struct collect_data_st * data = arg;
  if (!check_keymgmt(keymgmt, data))
    return;
  if (!EVP_KEYMGMT_up_ref(keymgmt))
    return;
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      BIO_printf(trc_out, "(Collecting KeyManager %s %s [id %d]:\x0a", keymgmt->description, keymgmt->type_name, keymgmt->id);
    }
  } while (0);
  if (sk_EVP_KEYMGMT_push(data->keymgmts, keymgmt) <= 0) {
    EVP_KEYMGMT_free(keymgmt);
    data->error_occurred = 1;
  }
}

c_fn static int ossl_decoder_ctx_setup_for_pkey(OSSL_DECODER_CTX * ctx, const char * keytype, OSSL_LIB_CTX * libctx, const char * propquery) {
  int ok = 0;
  struct decoder_pkey_data_st * process_data = ((void *)0);
  struct collect_data_st collect_data = { ((void *)0) };
  struct stack_st_EVP_KEYMGMT * keymgmts = ((void *)0);
  OSSL_PROPERTY_LIST * * plp;
  OSSL_PROPERTY_LIST * pq = ((void *)0);
  OSSL_PROPERTY_LIST * p2 = ((void *)0);
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      const char * input_type = ctx->start_input_type;
      const char * input_structure = ctx->input_structure;
      BIO_printf(trc_out, "(ctx %p) Looking for decoders producing %s%s%s%s%s%s\x0a", (void *)ctx, keytype != ((void *)0) ? keytype : "", keytype != ((void *)0) ? " keys" : "keys of any type", input_type != ((void *)0) ? " from " : "", input_type != ((void *)0) ? input_type : "", input_structure != ((void *)0) ? " with " : "", input_structure != ((void *)0) ? input_structure : "");
    }
  } while (0);
  if ((process_data = CRYPTO_zalloc((sizeof((*process_data))), "crypto/encode_decode/decoder_pkey.c", 470)) == ((void *)0))
    goto err;
  if ((propquery != ((void *)0) && (process_data->propq = CRYPTO_strdup(propquery, "crypto/encode_decode/decoder_pkey.c", 473)) == ((void *)0)))
    goto err;
  keymgmts = sk_EVP_KEYMGMT_new_null();
  if (keymgmts == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_pkey.c", 479, __func__), ERR_set_error)((60), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  process_data->object = ((void *)0);
  process_data->libctx = libctx;
  process_data->selection = ctx->selection;
  process_data->keymgmts = keymgmts;
  if (propquery != ((void *)0))
    p2 = pq = ossl_parse_query(libctx, propquery, 1);
  plp = ossl_ctx_global_properties(libctx, 0);
  if (plp != ((void *)0) && *plp != ((void *)0)) {
    if (pq == ((void *)0)) {
      pq = *plp;
    } else {
      p2 = ossl_property_merge(pq, *plp);
      ossl_property_free(pq);
      if (p2 == ((void *)0))
        goto err;
      pq = p2;
    }
  }
  collect_data.ctx = ctx;
  collect_data.libctx = libctx;
  collect_data.keymgmts = keymgmts;
  collect_data.keytype = keytype;
  collect_data.pq = pq;
  EVP_KEYMGMT_do_all_provided(libctx, collect_keymgmt, &collect_data);
  if (collect_data.error_occurred)
    goto err;
  OSSL_DECODER_do_all_provided(libctx, collect_decoder, &collect_data);
  if (collect_data.error_occurred)
    goto err;
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      BIO_printf(trc_out, "(ctx %p) Got %d decoders producing keys\x0a", (void *)ctx, collect_data.total);
    }
  } while (0);
  if (OSSL_DECODER_CTX_get_num_decoders(ctx) != 0) {
    if (!OSSL_DECODER_CTX_set_construct(ctx, decoder_construct_pkey) || !OSSL_DECODER_CTX_set_construct_data(ctx, process_data) || !OSSL_DECODER_CTX_set_cleanup(ctx, decoder_clean_pkey_construct_arg))
      goto err;
    process_data = ((void *)0);
  }
  ok = 1;
  err:
  decoder_clean_pkey_construct_arg(process_data);
  ossl_property_free(p2);
  return ok;
}

c_fn static EVP_KEYMGMT * keymgmt_dup(const EVP_KEYMGMT * keymgmt) {
  if (!EVP_KEYMGMT_up_ref((EVP_KEYMGMT *)keymgmt))
    return ((void *)0);
  return (EVP_KEYMGMT *)keymgmt;
}

c_fn static OSSL_DECODER_CTX * ossl_decoder_ctx_for_pkey_dup(OSSL_DECODER_CTX * src, EVP_PKEY * * pkey, const char * input_type, const char * input_structure) {
  OSSL_DECODER_CTX * dest;
  struct decoder_pkey_data_st * process_data_src;
  struct decoder_pkey_data_st * process_data_dest = ((void *)0);
  if (src == ((void *)0))
    return ((void *)0);
  if ((dest = OSSL_DECODER_CTX_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_pkey.c", 596, __func__), ERR_set_error)((60), ((60 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if (!OSSL_DECODER_CTX_set_input_type(dest, input_type) || !OSSL_DECODER_CTX_set_input_structure(dest, input_structure)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_pkey.c", 602, __func__), ERR_set_error)((60), ((60 | (2 << 18L))), ((void *)0));
    goto err;
  }
  dest->selection = src->selection;
  if (src->decoder_insts != ((void *)0)) {
    dest->decoder_insts = sk_OSSL_DECODER_INSTANCE_deep_copy(src->decoder_insts, ossl_decoder_instance_dup, ossl_decoder_instance_free);
    if (dest->decoder_insts == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_pkey.c", 613, __func__), ERR_set_error)((60), ((60 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  if (!OSSL_DECODER_CTX_set_construct(dest, OSSL_DECODER_CTX_get_construct(src))) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_pkey.c", 620, __func__), ERR_set_error)((60), ((60 | (2 << 18L))), ((void *)0));
    goto err;
  }
  process_data_src = OSSL_DECODER_CTX_get_construct_data(src);
  if (process_data_src != ((void *)0)) {
    process_data_dest = CRYPTO_zalloc((sizeof((*process_data_dest))), "crypto/encode_decode/decoder_pkey.c", 626);
    if (process_data_dest == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_pkey.c", 628, __func__), ERR_set_error)((60), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (process_data_src->propq != ((void *)0)) {
      process_data_dest->propq = CRYPTO_strdup(process_data_src->propq, "crypto/encode_decode/decoder_pkey.c", 632);
      if (process_data_dest->propq == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_pkey.c", 634, __func__), ERR_set_error)((60), ((15 | (2 << 18L))), ((void *)0));
        goto err;
      }
    }
    if (process_data_src->keymgmts != ((void *)0)) {
      process_data_dest->keymgmts = sk_EVP_KEYMGMT_deep_copy(process_data_src->keymgmts, keymgmt_dup, EVP_KEYMGMT_free);
      if (process_data_dest->keymgmts == ((void *)0)) {
        (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_pkey.c", 645, __func__), ERR_set_error)((60), ((6 | (2 << 18L))), ((void *)0));
        goto err;
      }
    }
    process_data_dest->object = (void * *)pkey;
    process_data_dest->libctx = process_data_src->libctx;
    process_data_dest->selection = process_data_src->selection;
    process_data_dest->ctx = dest;
    if (!OSSL_DECODER_CTX_set_construct_data(dest, process_data_dest)) {
      (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_pkey.c", 655, __func__), ERR_set_error)((60), ((60 | (2 << 18L))), ((void *)0));
      goto err;
    }
    process_data_dest = ((void *)0);
  }
  if (!OSSL_DECODER_CTX_set_cleanup(dest, OSSL_DECODER_CTX_get_cleanup(src))) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_pkey.c", 663, __func__), ERR_set_error)((60), ((60 | (2 << 18L))), ((void *)0));
    goto err;
  }
  dest->frozen = src->frozen;
  return dest;
  err:
  decoder_clean_pkey_construct_arg(process_data_dest);
  OSSL_DECODER_CTX_free(dest);
  return ((void *)0);
}

c_typedef struct {
  char * input_type;
  char * input_structure;
  char * keytype;
  int selection;
  char * propquery;
  OSSL_DECODER_CTX * template;
} DECODER_CACHE_ENTRY;

c_fwd union lh_DECODER_CACHE_ENTRY_dummy;

c_union lh_DECODER_CACHE_ENTRY_dummy {
  void * d1;
  unsigned long d2;
  int d3;
};

c_struct lhash_st_DECODER_CACHE_ENTRY {
  union lh_DECODER_CACHE_ENTRY_dummy dummy;
};

c_fn static unsigned long lh_DECODER_CACHE_ENTRY_hfn_thunk(const void * data, OPENSSL_LH_HASHFUNC hfn) {
  unsigned long (*hfn_conv)(const DECODER_CACHE_ENTRY *) = (unsigned long (*)(const DECODER_CACHE_ENTRY *))hfn;
  return hfn_conv((const DECODER_CACHE_ENTRY *)data);
}

c_fn static int lh_DECODER_CACHE_ENTRY_cfn_thunk(const void * da, const void * db, OPENSSL_LH_COMPFUNC cfn) {
  int (*cfn_conv)(const DECODER_CACHE_ENTRY *, const DECODER_CACHE_ENTRY *) = (int (*)(const DECODER_CACHE_ENTRY *, const DECODER_CACHE_ENTRY *))cfn;
  return cfn_conv((const DECODER_CACHE_ENTRY *)da, (const DECODER_CACHE_ENTRY *)db);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_DECODER_CACHE_ENTRY_free(struct lhash_st_DECODER_CACHE_ENTRY * lh) {
  OPENSSL_LH_free((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_DECODER_CACHE_ENTRY_flush(struct lhash_st_DECODER_CACHE_ENTRY * lh) {
  OPENSSL_LH_flush((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline DECODER_CACHE_ENTRY * lh_DECODER_CACHE_ENTRY_insert(struct lhash_st_DECODER_CACHE_ENTRY * lh, DECODER_CACHE_ENTRY * d) {
  return (DECODER_CACHE_ENTRY *)OPENSSL_LH_insert((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline DECODER_CACHE_ENTRY * lh_DECODER_CACHE_ENTRY_delete(struct lhash_st_DECODER_CACHE_ENTRY * lh, const DECODER_CACHE_ENTRY * d) {
  return (DECODER_CACHE_ENTRY *)OPENSSL_LH_delete((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline DECODER_CACHE_ENTRY * lh_DECODER_CACHE_ENTRY_retrieve(struct lhash_st_DECODER_CACHE_ENTRY * lh, const DECODER_CACHE_ENTRY * d) {
  return (DECODER_CACHE_ENTRY *)OPENSSL_LH_retrieve((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline int lh_DECODER_CACHE_ENTRY_error(struct lhash_st_DECODER_CACHE_ENTRY * lh) {
  return OPENSSL_LH_error((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned long lh_DECODER_CACHE_ENTRY_num_items(struct lhash_st_DECODER_CACHE_ENTRY * lh) {
  return OPENSSL_LH_num_items((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned long lh_DECODER_CACHE_ENTRY_get_down_load(struct lhash_st_DECODER_CACHE_ENTRY * lh) {
  return OPENSSL_LH_get_down_load((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_DECODER_CACHE_ENTRY_set_down_load(struct lhash_st_DECODER_CACHE_ENTRY * lh, unsigned long dl) {
  OPENSSL_LH_set_down_load((OPENSSL_LHASH *)lh, dl);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_DECODER_CACHE_ENTRY_doall_thunk(void * node, OPENSSL_LH_DOALL_FUNC doall) {
  void (*doall_conv)(DECODER_CACHE_ENTRY *) = (void (*)(DECODER_CACHE_ENTRY *))doall;
  doall_conv((DECODER_CACHE_ENTRY *)node);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_DECODER_CACHE_ENTRY_doall_arg_thunk(void * node, void * arg, OPENSSL_LH_DOALL_FUNCARG doall) {
  void (*doall_conv)(DECODER_CACHE_ENTRY *, void *) = (void (*)(DECODER_CACHE_ENTRY *, void *))doall;
  doall_conv((DECODER_CACHE_ENTRY *)node, arg);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_DECODER_CACHE_ENTRY_doall(struct lhash_st_DECODER_CACHE_ENTRY * lh, void (*doall)(DECODER_CACHE_ENTRY *)) {
  OPENSSL_LH_doall((OPENSSL_LHASH *)lh, (OPENSSL_LH_DOALL_FUNC)doall);
}

c_pp "__attribute__((unused))"
c_fn static inline struct lhash_st_DECODER_CACHE_ENTRY * lh_DECODER_CACHE_ENTRY_new(unsigned long (*hfn)(const DECODER_CACHE_ENTRY *), int (*cfn)(const DECODER_CACHE_ENTRY *, const DECODER_CACHE_ENTRY *)) {
  return (struct lhash_st_DECODER_CACHE_ENTRY *)OPENSSL_LH_set_thunks(OPENSSL_LH_new((OPENSSL_LH_HASHFUNC)hfn, (OPENSSL_LH_COMPFUNC)cfn), lh_DECODER_CACHE_ENTRY_hfn_thunk, lh_DECODER_CACHE_ENTRY_cfn_thunk, lh_DECODER_CACHE_ENTRY_doall_thunk, lh_DECODER_CACHE_ENTRY_doall_arg_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_DECODER_CACHE_ENTRY_doall_arg(struct lhash_st_DECODER_CACHE_ENTRY * lh, void (*doallarg)(DECODER_CACHE_ENTRY *, void *), void * arg) {
  OPENSSL_LH_doall_arg((OPENSSL_LHASH *)lh, (OPENSSL_LH_DOALL_FUNCARG)doallarg, arg);
}

c_fwd struct lhash_st_DECODER_CACHE_ENTRY;

c_typedef struct {
  CRYPTO_RWLOCK * lock;
  struct lhash_st_DECODER_CACHE_ENTRY * hashtable;
} DECODER_CACHE;

c_fn static void decoder_cache_entry_free(DECODER_CACHE_ENTRY * entry) {
  if (entry == ((void *)0))
    return;
  CRYPTO_free(entry->input_type, "crypto/encode_decode/decoder_pkey.c", 695);
  CRYPTO_free(entry->input_structure, "crypto/encode_decode/decoder_pkey.c", 696);
  CRYPTO_free(entry->keytype, "crypto/encode_decode/decoder_pkey.c", 697);
  CRYPTO_free(entry->propquery, "crypto/encode_decode/decoder_pkey.c", 698);
  OSSL_DECODER_CTX_free(entry->template);
  CRYPTO_free(entry, "crypto/encode_decode/decoder_pkey.c", 700);
}

c_fn static unsigned long decoder_cache_entry_hash(const DECODER_CACHE_ENTRY * cache) {
  unsigned long hash = 17;
  hash = (hash * 23) + (cache->propquery == ((void *)0) ? 0 : ossl_lh_strcasehash(cache->propquery));
  hash = (hash * 23) + (cache->input_structure == ((void *)0) ? 0 : ossl_lh_strcasehash(cache->input_structure));
  hash = (hash * 23) + (cache->input_type == ((void *)0) ? 0 : ossl_lh_strcasehash(cache->input_type));
  hash = (hash * 23) + (cache->keytype == ((void *)0) ? 0 : ossl_lh_strcasehash(cache->keytype));
  hash ^= cache->selection;
  return hash;
}

c_fn static inline int nullstrcmp(const char * a, const char * b, int casecmp) {
  if (a == ((void *)0) || b == ((void *)0)) {
    if (a == ((void *)0)) {
      if (b == ((void *)0))
        return 0;
      else
        return 1;
    } else {
      return -1;
    }
  } else {
    if (casecmp)
      return OPENSSL_strcasecmp(a, b);
    else
      return strcmp(a, b);
  }
}

c_fn static int decoder_cache_entry_cmp(const DECODER_CACHE_ENTRY * a, const DECODER_CACHE_ENTRY * b) {
  int cmp;
  if (a->selection != b->selection)
    return (a->selection < b->selection) ? -1 : 1;
  cmp = nullstrcmp(a->keytype, b->keytype, 1);
  if (cmp != 0)
    return cmp;
  cmp = nullstrcmp(a->input_type, b->input_type, 1);
  if (cmp != 0)
    return cmp;
  cmp = nullstrcmp(a->input_structure, b->input_structure, 1);
  if (cmp != 0)
    return cmp;
  cmp = nullstrcmp(a->propquery, b->propquery, 0);
  return cmp;
}

c_fn void * ossl_decoder_cache_new(OSSL_LIB_CTX * ctx) {
  DECODER_CACHE * cache = CRYPTO_malloc((sizeof((*cache))), "crypto/encode_decode/decoder_pkey.c", 775);
  if (cache == ((void *)0))
    return ((void *)0);
  cache->lock = CRYPTO_THREAD_lock_new();
  if (cache->lock == ((void *)0)) {
    CRYPTO_free(cache, "crypto/encode_decode/decoder_pkey.c", 782);
    return ((void *)0);
  }
  cache->hashtable = lh_DECODER_CACHE_ENTRY_new(decoder_cache_entry_hash, decoder_cache_entry_cmp);
  if (cache->hashtable == ((void *)0)) {
    CRYPTO_THREAD_lock_free(cache->lock);
    CRYPTO_free(cache, "crypto/encode_decode/decoder_pkey.c", 789);
    return ((void *)0);
  }
  return cache;
}

c_fn void ossl_decoder_cache_free(void * vcache) {
  DECODER_CACHE * cache = (DECODER_CACHE *)vcache;
  lh_DECODER_CACHE_ENTRY_doall(cache->hashtable, decoder_cache_entry_free);
  lh_DECODER_CACHE_ENTRY_free(cache->hashtable);
  CRYPTO_THREAD_lock_free(cache->lock);
  CRYPTO_free(cache, "crypto/encode_decode/decoder_pkey.c", 803);
}

c_fn int ossl_decoder_cache_flush(OSSL_LIB_CTX * libctx) {
  DECODER_CACHE * cache = ossl_lib_ctx_get_data(libctx, 20);
  if (cache == ((void *)0))
    return 0;
  if (!CRYPTO_THREAD_write_lock(cache->lock)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_pkey.c", 819, __func__), ERR_set_error)((60), ((60 | (2 << 18L))), ((void *)0));
    return 0;
  }
  lh_DECODER_CACHE_ENTRY_doall(cache->hashtable, decoder_cache_entry_free);
  lh_DECODER_CACHE_ENTRY_flush(cache->hashtable);
  CRYPTO_THREAD_unlock(cache->lock);
  return 1;
}

c_fn OSSL_DECODER_CTX * OSSL_DECODER_CTX_new_for_pkey(EVP_PKEY * * pkey, const char * input_type, const char * input_structure, const char * keytype, int selection, OSSL_LIB_CTX * libctx, const char * propquery) {
  OSSL_DECODER_CTX * ctx = ((void *)0);
  OSSL_PARAM decoder_params[3] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  DECODER_CACHE * cache = ossl_lib_ctx_get_data(libctx, 20);
  DECODER_CACHE_ENTRY cacheent;
  DECODER_CACHE_ENTRY * res;
  DECODER_CACHE_ENTRY * newcache = ((void *)0);
  int i = 0;
  if (cache == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_pkey.c", 849, __func__), ERR_set_error)((60), ((60 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if (input_structure != ((void *)0))
    decoder_params[i++] = OSSL_PARAM_construct_utf8_string(OSSL_OBJECT_PARAM_data_structure, (char *)input_structure, 0);
  if (propquery != ((void *)0))
    decoder_params[i++] = OSSL_PARAM_construct_utf8_string(OSSL_DECODER_PARAM_properties, (char *)propquery, 0);
  cacheent.input_type = (char *)input_type;
  cacheent.input_structure = (char *)input_structure;
  cacheent.keytype = (char *)keytype;
  cacheent.selection = selection;
  cacheent.propquery = (char *)propquery;
  if (!CRYPTO_THREAD_read_lock(cache->lock)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_pkey.c", 867, __func__), ERR_set_error)((60), ((15 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  res = lh_DECODER_CACHE_ENTRY_retrieve(cache->hashtable, &cacheent);
  if (res == ((void *)0)) {
    CRYPTO_THREAD_unlock(cache->lock);
    if ((ctx = OSSL_DECODER_CTX_new()) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_pkey.c", 883, __func__), ERR_set_error)((60), ((60 | (2 << 18L))), ((void *)0));
      return ((void *)0);
    }
    do {
      BIO * trc_out = ((void *)0);
      if (0) {
        BIO_printf(trc_out, "(ctx %p) Looking for %s decoders with selection %d\x0a", (void *)ctx, keytype, selection);
        BIO_printf(trc_out, "    input type: %s, input structure: %s\x0a", input_type, input_structure);
      }
    } while (0);
    if (OSSL_DECODER_CTX_set_input_type(ctx, input_type) && OSSL_DECODER_CTX_set_input_structure(ctx, input_structure) && OSSL_DECODER_CTX_set_selection(ctx, selection) && ossl_decoder_ctx_setup_for_pkey(ctx, keytype, libctx, propquery) && OSSL_DECODER_CTX_add_extra(ctx, libctx, propquery) && (propquery == ((void *)0) || OSSL_DECODER_CTX_set_params(ctx, decoder_params))) {
      ctx->frozen = 1;
      do {
        BIO * trc_out = ((void *)0);
        if (0) {
          BIO_printf(trc_out, "(ctx %p) Got %d decoders\x0a", (void *)ctx, OSSL_DECODER_CTX_get_num_decoders(ctx));
        }
      } while (0);
    } else {
      (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_pkey.c", 912, __func__), ERR_set_error)((60), ((60 | (2 << 18L))), ((void *)0));
      OSSL_DECODER_CTX_free(ctx);
      return ((void *)0);
    }
    newcache = CRYPTO_zalloc((sizeof((*newcache))), "crypto/encode_decode/decoder_pkey.c", 917);
    if (newcache == ((void *)0)) {
      OSSL_DECODER_CTX_free(ctx);
      return ((void *)0);
    }
    if (input_type != ((void *)0)) {
      newcache->input_type = CRYPTO_strdup(input_type, "crypto/encode_decode/decoder_pkey.c", 924);
      if (newcache->input_type == ((void *)0))
        goto err;
    }
    if (input_structure != ((void *)0)) {
      newcache->input_structure = CRYPTO_strdup(input_structure, "crypto/encode_decode/decoder_pkey.c", 929);
      if (newcache->input_structure == ((void *)0))
        goto err;
    }
    if (keytype != ((void *)0)) {
      newcache->keytype = CRYPTO_strdup(keytype, "crypto/encode_decode/decoder_pkey.c", 934);
      if (newcache->keytype == ((void *)0))
        goto err;
    }
    if (propquery != ((void *)0)) {
      newcache->propquery = CRYPTO_strdup(propquery, "crypto/encode_decode/decoder_pkey.c", 939);
      if (newcache->propquery == ((void *)0))
        goto err;
    }
    newcache->selection = selection;
    newcache->template = ctx;
    if (!CRYPTO_THREAD_write_lock(cache->lock)) {
      ctx = ((void *)0);
      (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_pkey.c", 948, __func__), ERR_set_error)((60), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
    res = lh_DECODER_CACHE_ENTRY_retrieve(cache->hashtable, &cacheent);
    if (res == ((void *)0)) {
      (void)lh_DECODER_CACHE_ENTRY_insert(cache->hashtable, newcache);
      if (lh_DECODER_CACHE_ENTRY_error(cache->hashtable)) {
        ctx = ((void *)0);
        CRYPTO_THREAD_unlock(cache->lock);
        (ERR_new(), ERR_set_debug("crypto/encode_decode/decoder_pkey.c", 957, __func__), ERR_set_error)((60), ((15 | (2 << 18L))), ((void *)0));
        goto err;
      }
    } else {
      decoder_cache_entry_free(newcache);
      ctx = res->template;
    }
  } else {
    ctx = res->template;
  }
  ctx = ossl_decoder_ctx_for_pkey_dup(ctx, pkey, input_type, input_structure);
  CRYPTO_THREAD_unlock(cache->lock);
  return ctx;
  err:
  decoder_cache_entry_free(newcache);
  OSSL_DECODER_CTX_free(ctx);
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoEncodeDecode.DecoderPkey
