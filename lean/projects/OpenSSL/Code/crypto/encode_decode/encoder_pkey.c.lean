import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEncodeDecode.EncoderPkey

open C99

c_tu_begin sourceTU "crypto/encode_decode/encoder_pkey.c"


c_typedef unsigned long size_t;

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

c_fwd struct stack_st_OPENSSL_CSTRING;

c_typedef void (*sk_OPENSSL_CSTRING_freefunc)(char *);

c_typedef char * (*sk_OPENSSL_CSTRING_copyfunc)(const char *);

c_fn static inline void sk_OPENSSL_CSTRING_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OPENSSL_CSTRING_freefunc freefunc = (sk_OPENSSL_CSTRING_freefunc)freefunc_arg;
  freefunc((char *)ptr);
}

c_fn static inline void * sk_OPENSSL_CSTRING_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OPENSSL_CSTRING_copyfunc copyfunc = (sk_OPENSSL_CSTRING_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const char *)ptr);
}

c_fn static inline int sk_OPENSSL_CSTRING_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const char *const *, const char *const *) = (int (*)(const char *const *, const char *const *))(cmp);
  const char *const * at = (const char *const *)a;
  const char *const * bt = (const char *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline const char * ossl_check_OPENSSL_CSTRING_type(const char * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_OPENSSL_CSTRING_sk_type(const struct stack_st_OPENSSL_CSTRING * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_OPENSSL_CSTRING_sk_type(struct stack_st_OPENSSL_CSTRING * sk) {
  return (OPENSSL_STACK *)sk;
}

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

c_fwd struct ossl_encoder_st;

c_typedef struct ossl_encoder_st OSSL_ENCODER;

c_fwd struct ossl_encoder_ctx_st;

c_typedef struct ossl_encoder_ctx_st OSSL_ENCODER_CTX;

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

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_malloc_array(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc_array(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto OSSL_PARAM OSSL_PARAM_construct_int(const char * key, int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_typedef_fn void * OSSL_FUNC_encoder_newctx_fn(void *);

c_typedef_fn void OSSL_FUNC_encoder_freectx_fn(void *);

c_typedef_fn int OSSL_FUNC_encoder_get_params_fn(OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_encoder_gettable_params_fn(void *);

c_typedef_fn int OSSL_FUNC_encoder_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_encoder_settable_ctx_params_fn(void *);

c_typedef_fn int OSSL_FUNC_encoder_does_selection_fn(void *, int);

c_typedef_fn int OSSL_FUNC_encoder_encode_fn(void *, OSSL_CORE_BIO *, const void *, const OSSL_PARAM *, int, OSSL_PASSPHRASE_CALLBACK *, void *);

c_typedef_fn void * OSSL_FUNC_encoder_import_object_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn void OSSL_FUNC_encoder_free_object_fn(void *);

c_proto const char * EVP_PKEY_get0_type_name(const EVP_PKEY * key);

c_proto const OSSL_PROVIDER * EVP_KEYMGMT_get0_provider(const EVP_KEYMGMT * keymgmt);

c_proto int EVP_KEYMGMT_names_do_all(const EVP_KEYMGMT * keymgmt, void (*fn)(const char *, void *), void * data);

c_fwd struct stack_st_X509_ATTRIBUTE;

c_proto const OSSL_PROVIDER * OSSL_ENCODER_get0_provider(const OSSL_ENCODER * encoder);

c_proto int OSSL_ENCODER_is_a(const OSSL_ENCODER * encoder, const char * name);

c_proto void OSSL_ENCODER_do_all_provided(OSSL_LIB_CTX * libctx, void (*fn)(OSSL_ENCODER *, void *), void * arg);

c_proto OSSL_ENCODER_CTX * OSSL_ENCODER_CTX_new(void);

c_proto int OSSL_ENCODER_CTX_set_params(OSSL_ENCODER_CTX * ctx, const OSSL_PARAM * params);

c_proto void OSSL_ENCODER_CTX_free(OSSL_ENCODER_CTX * ctx);

c_proto int OSSL_ENCODER_CTX_set_selection(OSSL_ENCODER_CTX * ctx, int selection);

c_proto int OSSL_ENCODER_CTX_set_output_type(OSSL_ENCODER_CTX * ctx, const char * output_type);

c_proto int OSSL_ENCODER_CTX_set_output_structure(OSSL_ENCODER_CTX * ctx, const char * output_structure);

c_proto int OSSL_ENCODER_CTX_add_encoder(OSSL_ENCODER_CTX * ctx, OSSL_ENCODER * encoder);

c_proto int OSSL_ENCODER_CTX_add_extra(OSSL_ENCODER_CTX * ctx, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int OSSL_ENCODER_CTX_get_num_encoders(OSSL_ENCODER_CTX * ctx);

c_fwd struct ossl_encoder_instance_st;

c_typedef struct ossl_encoder_instance_st OSSL_ENCODER_INSTANCE;

c_proto OSSL_ENCODER * OSSL_ENCODER_INSTANCE_get_encoder(OSSL_ENCODER_INSTANCE * encoder_inst);

c_proto void * OSSL_ENCODER_INSTANCE_get_encoder_ctx(OSSL_ENCODER_INSTANCE * encoder_inst);

c_typedef_fn const void * OSSL_ENCODER_CONSTRUCT(OSSL_ENCODER_INSTANCE *, void *);

c_typedef_fn void OSSL_ENCODER_CLEANUP(void *);

c_proto int OSSL_ENCODER_CTX_set_construct(OSSL_ENCODER_CTX * ctx, OSSL_ENCODER_CONSTRUCT * construct);

c_proto int OSSL_ENCODER_CTX_set_construct_data(OSSL_ENCODER_CTX * ctx, void * construct_data);

c_proto int OSSL_ENCODER_CTX_set_cleanup(OSSL_ENCODER_CTX * ctx, OSSL_ENCODER_CLEANUP * cleanup);

c_global extern const char *const OSSL_ENCODER_PARAM_cipher;

c_global extern const char *const OSSL_ENCODER_PARAM_properties;

c_global extern const char *const OSSL_ENCODER_PARAM_save_parameters;

c_proto void * OSSL_PROVIDER_get0_provider_ctx(const OSSL_PROVIDER * prov);

c_proto OSSL_LIB_CTX * ossl_provider_libctx(const OSSL_PROVIDER * prov);

c_fwd struct ossl_property_list_st;

c_typedef struct ossl_property_list_st OSSL_PROPERTY_LIST;

c_fwd struct ossl_namemap_st;

c_typedef struct ossl_namemap_st OSSL_NAMEMAP;

c_proto OSSL_NAMEMAP * ossl_namemap_stored(OSSL_LIB_CTX * libctx);

c_proto int ossl_namemap_name2num(const OSSL_NAMEMAP * namemap, const char * name);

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

c_proto int evp_keymgmt_export(const EVP_KEYMGMT * keymgmt, void * keydata, int selection, OSSL_CALLBACK * param_cb, void * cbarg);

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

c_struct ossl_endecode_base_st {
  OSSL_PROVIDER * prov;
  int id;
  int no_store;
  char * name;
  const OSSL_ALGORITHM * algodef;
  OSSL_PROPERTY_LIST * parsed_propdef;
  CRYPTO_REF_COUNT refcnt;
};

c_struct ossl_encoder_st {
  struct ossl_endecode_base_st base;
  OSSL_FUNC_encoder_newctx_fn * newctx;
  OSSL_FUNC_encoder_freectx_fn * freectx;
  OSSL_FUNC_encoder_get_params_fn * get_params;
  OSSL_FUNC_encoder_gettable_params_fn * gettable_params;
  OSSL_FUNC_encoder_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_encoder_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_encoder_does_selection_fn * does_selection;
  OSSL_FUNC_encoder_encode_fn * encode;
  OSSL_FUNC_encoder_import_object_fn * import_object;
  OSSL_FUNC_encoder_free_object_fn * free_object;
};

c_struct ossl_encoder_instance_st {
  OSSL_ENCODER * encoder;
  void * encoderctx;
  const char * output_type;
  const char * output_structure;
};

c_fwd struct stack_st_OSSL_ENCODER_INSTANCE;

c_struct ossl_encoder_ctx_st {
  int selection;
  const char * output_type;
  const char * output_structure;
  struct stack_st_OSSL_ENCODER_INSTANCE * encoder_insts;
  OSSL_ENCODER_CONSTRUCT * construct;
  OSSL_ENCODER_CLEANUP * cleanup;
  void * construct_data;
  struct ossl_passphrase_data_st pwdata;
  int frozen;
};

c_fwd struct stack_st_OSSL_ENCODER;

c_typedef int (*sk_OSSL_ENCODER_compfunc)(const OSSL_ENCODER *const *, const OSSL_ENCODER *const *);

c_typedef void (*sk_OSSL_ENCODER_freefunc)(OSSL_ENCODER *);

c_typedef OSSL_ENCODER * (*sk_OSSL_ENCODER_copyfunc)(const OSSL_ENCODER *);

c_fn static inline void sk_OSSL_ENCODER_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OSSL_ENCODER_freefunc freefunc = (sk_OSSL_ENCODER_freefunc)freefunc_arg;
  freefunc((OSSL_ENCODER *)ptr);
}

c_fn static inline void * sk_OSSL_ENCODER_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OSSL_ENCODER_copyfunc copyfunc = (sk_OSSL_ENCODER_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OSSL_ENCODER *)ptr);
}

c_fn static inline int sk_OSSL_ENCODER_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OSSL_ENCODER *const *, const OSSL_ENCODER *const *) = (int (*)(const OSSL_ENCODER *const *, const OSSL_ENCODER *const *))(cmp);
  const OSSL_ENCODER *const * at = (const OSSL_ENCODER *const *)a;
  const OSSL_ENCODER *const * bt = (const OSSL_ENCODER *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_ENCODER_num(const struct stack_st_OSSL_ENCODER * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_ENCODER * sk_OSSL_ENCODER_value(const struct stack_st_OSSL_ENCODER * sk, int idx) {
  return (OSSL_ENCODER *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_ENCODER * sk_OSSL_ENCODER_new(sk_OSSL_ENCODER_compfunc compare) {
  OPENSSL_STACK * ret = OPENSSL_sk_new((OPENSSL_sk_compfunc)compare);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_ENCODER_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_ENCODER_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_ENCODER_copyfunc_thunk);
  return (struct stack_st_OSSL_ENCODER *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_ENCODER * sk_OSSL_ENCODER_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_ENCODER_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_ENCODER_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_ENCODER_copyfunc_thunk);
  return (struct stack_st_OSSL_ENCODER *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_ENCODER * sk_OSSL_ENCODER_new_reserve(sk_OSSL_ENCODER_compfunc compare, int n) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_reserve((OPENSSL_sk_compfunc)compare, n);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_ENCODER_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_ENCODER_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_ENCODER_copyfunc_thunk);
  return (struct stack_st_OSSL_ENCODER *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_ENCODER_reserve(struct stack_st_OSSL_ENCODER * sk, int n) {
  return OPENSSL_sk_reserve((OPENSSL_STACK *)sk, n);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_ENCODER_free(struct stack_st_OSSL_ENCODER * sk) {
  OPENSSL_sk_free((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_ENCODER_zero(struct stack_st_OSSL_ENCODER * sk) {
  OPENSSL_sk_zero((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_ENCODER * sk_OSSL_ENCODER_delete(struct stack_st_OSSL_ENCODER * sk, int i) {
  return (OSSL_ENCODER *)OPENSSL_sk_delete((OPENSSL_STACK *)sk, i);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_ENCODER * sk_OSSL_ENCODER_delete_ptr(struct stack_st_OSSL_ENCODER * sk, OSSL_ENCODER * ptr) {
  return (OSSL_ENCODER *)OPENSSL_sk_delete_ptr((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_ENCODER_push(struct stack_st_OSSL_ENCODER * sk, OSSL_ENCODER * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_ENCODER_unshift(struct stack_st_OSSL_ENCODER * sk, OSSL_ENCODER * ptr) {
  return OPENSSL_sk_unshift((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_ENCODER * sk_OSSL_ENCODER_pop(struct stack_st_OSSL_ENCODER * sk) {
  return (OSSL_ENCODER *)OPENSSL_sk_pop((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_ENCODER * sk_OSSL_ENCODER_shift(struct stack_st_OSSL_ENCODER * sk) {
  return (OSSL_ENCODER *)OPENSSL_sk_shift((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_ENCODER_pop_free(struct stack_st_OSSL_ENCODER * sk, sk_OSSL_ENCODER_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_ENCODER_freefunc_thunk;
  sk = (struct stack_st_OSSL_ENCODER *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_ENCODER_insert(struct stack_st_OSSL_ENCODER * sk, OSSL_ENCODER * ptr, int idx) {
  return OPENSSL_sk_insert((OPENSSL_STACK *)sk, (const void *)ptr, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_ENCODER * sk_OSSL_ENCODER_set(struct stack_st_OSSL_ENCODER * sk, int idx, OSSL_ENCODER * ptr) {
  return (OSSL_ENCODER *)OPENSSL_sk_set((OPENSSL_STACK *)sk, idx, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_ENCODER_find(const struct stack_st_OSSL_ENCODER * sk, OSSL_ENCODER * ptr) {
  return OPENSSL_sk_find((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_ENCODER_find_ex(const struct stack_st_OSSL_ENCODER * sk, OSSL_ENCODER * ptr) {
  return OPENSSL_sk_find_ex((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_ENCODER_find_all(const struct stack_st_OSSL_ENCODER * sk, OSSL_ENCODER * ptr, int * pnum) {
  return OPENSSL_sk_find_all((const OPENSSL_STACK *)sk, (const void *)ptr, pnum);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_ENCODER_sort(struct stack_st_OSSL_ENCODER * sk) {
  OPENSSL_sk_sort((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_ENCODER_is_sorted(const struct stack_st_OSSL_ENCODER * sk) {
  return OPENSSL_sk_is_sorted((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_ENCODER * sk_OSSL_ENCODER_dup(const struct stack_st_OSSL_ENCODER * sk) {
  OPENSSL_STACK * ret = OPENSSL_sk_dup((const OPENSSL_STACK *)sk);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_ENCODER_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_ENCODER_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_ENCODER_copyfunc_thunk);
  return (struct stack_st_OSSL_ENCODER *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_ENCODER * sk_OSSL_ENCODER_deep_copy(const struct stack_st_OSSL_ENCODER * sk, sk_OSSL_ENCODER_copyfunc copyfunc, sk_OSSL_ENCODER_freefunc freefunc) {
  OPENSSL_STACK * ret = OPENSSL_sk_deep_copy((const OPENSSL_STACK *)sk, (OPENSSL_sk_copyfunc)copyfunc, (OPENSSL_sk_freefunc)freefunc);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_ENCODER_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_ENCODER_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_ENCODER_copyfunc_thunk);
  return (struct stack_st_OSSL_ENCODER *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline sk_OSSL_ENCODER_compfunc sk_OSSL_ENCODER_set_cmp_func(struct stack_st_OSSL_ENCODER * sk, sk_OSSL_ENCODER_compfunc compare) {
  return (sk_OSSL_ENCODER_compfunc)OPENSSL_sk_set_cmp_func((OPENSSL_STACK *)sk, (OPENSSL_sk_compfunc)compare);
}

c_fn int OSSL_ENCODER_CTX_set_cipher(OSSL_ENCODER_CTX * ctx, const char * cipher_name, const char * propquery) {
  OSSL_PARAM params[3] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  params[0] = OSSL_PARAM_construct_utf8_string(OSSL_ENCODER_PARAM_cipher, (void *)cipher_name, 0);
  params[1] = OSSL_PARAM_construct_utf8_string(OSSL_ENCODER_PARAM_properties, (void *)propquery, 0);
  return OSSL_ENCODER_CTX_set_params(ctx, params);
}

c_fn int OSSL_ENCODER_CTX_set_passphrase(OSSL_ENCODER_CTX * ctx, const unsigned char * kstr, size_t klen) {
  return ossl_pw_set_passphrase(&ctx->pwdata, kstr, klen);
}

c_fn int OSSL_ENCODER_CTX_set_passphrase_ui(OSSL_ENCODER_CTX * ctx, const UI_METHOD * ui_method, void * ui_data) {
  return ossl_pw_set_ui_method(&ctx->pwdata, ui_method, ui_data);
}

c_fn int OSSL_ENCODER_CTX_set_pem_password_cb(OSSL_ENCODER_CTX * ctx, pem_password_cb * cb, void * cbarg) {
  return ossl_pw_set_pem_password_cb(&ctx->pwdata, cb, cbarg);
}

c_fn int OSSL_ENCODER_CTX_set_passphrase_cb(OSSL_ENCODER_CTX * ctx, OSSL_PASSPHRASE_CALLBACK * cb, void * cbarg) {
  return ossl_pw_set_ossl_passphrase_cb(&ctx->pwdata, cb, cbarg);
}

c_struct collected_encoder_st {
  struct stack_st_OPENSSL_CSTRING * names;
  int * id_names;
  const char * output_structure;
  const char * output_type;
  const OSSL_PROVIDER * keymgmt_prov;
  OSSL_ENCODER_CTX * ctx;
  unsigned int flag_find_same_provider : 1;
  int error_occurred;
};

c_fn static void collect_encoder(OSSL_ENCODER * encoder, void * arg) {
  struct collected_encoder_st * data = arg;
  const OSSL_PROVIDER * prov;
  if (data->error_occurred)
    return;
  data->error_occurred = 1;
  prov = OSSL_ENCODER_get0_provider(encoder);
  if ((data->keymgmt_prov == prov) == data->flag_find_same_provider) {
    void * provctx = OSSL_PROVIDER_get0_provider_ctx(prov);
    int i;
    int end_i = OPENSSL_sk_num(ossl_check_const_OPENSSL_CSTRING_sk_type(data->names));
    int match;
    for (i = 0; i < end_i; i++) {
      if (data->flag_find_same_provider)
        match = (data->id_names[i] == encoder->base.id);
      else
        match = OSSL_ENCODER_is_a(encoder, ((const char *)OPENSSL_sk_value(ossl_check_const_OPENSSL_CSTRING_sk_type(data->names), (i))));
      if (!match || (encoder->does_selection != ((void *)0) && !encoder->does_selection(provctx, data->ctx->selection)) || (data->keymgmt_prov != prov && encoder->import_object == ((void *)0)))
        continue;
      if (OSSL_ENCODER_CTX_add_encoder(data->ctx, encoder))
        break;
    }
  }
  data->error_occurred = 0;
}

c_struct collected_names_st {
  struct stack_st_OPENSSL_CSTRING * names;
  unsigned int error_occurred : 1;
};

c_fn static void collect_name(const char * name, void * arg) {
  struct collected_names_st * data = arg;
  if (data->error_occurred)
    return;
  data->error_occurred = 1;
  if (OPENSSL_sk_push(ossl_check_OPENSSL_CSTRING_sk_type(data->names), ossl_check_OPENSSL_CSTRING_type(name)) <= 0)
    return;
  data->error_occurred = 0;
}

c_struct construct_data_st {
  const EVP_PKEY * pk;
  int selection;
  OSSL_ENCODER_INSTANCE * encoder_inst;
  const void * obj;
  void * constructed_obj;
};

c_fn static int encoder_import_cb(const OSSL_PARAM * params, void * arg) {
  struct construct_data_st * construct_data = arg;
  OSSL_ENCODER_INSTANCE * encoder_inst = construct_data->encoder_inst;
  OSSL_ENCODER * encoder = OSSL_ENCODER_INSTANCE_get_encoder(encoder_inst);
  void * encoderctx = OSSL_ENCODER_INSTANCE_get_encoder_ctx(encoder_inst);
  construct_data->constructed_obj = encoder->import_object(encoderctx, construct_data->selection, params);
  return (construct_data->constructed_obj != ((void *)0));
}

c_fn static const void * encoder_construct_pkey(OSSL_ENCODER_INSTANCE * encoder_inst, void * arg) {
  struct construct_data_st * data = arg;
  if (data->obj == ((void *)0)) {
    OSSL_ENCODER * encoder = OSSL_ENCODER_INSTANCE_get_encoder(encoder_inst);
    const EVP_PKEY * pk = data->pk;
    const OSSL_PROVIDER * k_prov = EVP_KEYMGMT_get0_provider(pk->keymgmt);
    const OSSL_PROVIDER * e_prov = OSSL_ENCODER_get0_provider(encoder);
    if (k_prov != e_prov) {
      int selection = data->selection;
      if ((selection & 1) != 0)
        selection |= 2;
      data->encoder_inst = encoder_inst;
      if (!evp_keymgmt_export(pk->keymgmt, pk->keydata, selection, &encoder_import_cb, data))
        return ((void *)0);
      data->obj = data->constructed_obj;
    } else {
      data->obj = pk->keydata;
    }
  }
  return data->obj;
}

c_fn static void encoder_destruct_pkey(void * arg) {
  struct construct_data_st * data = arg;
  int match = (data->obj == data->constructed_obj);
  if (data->encoder_inst != ((void *)0)) {
    OSSL_ENCODER * encoder = OSSL_ENCODER_INSTANCE_get_encoder(data->encoder_inst);
    encoder->free_object(data->constructed_obj);
  }
  data->constructed_obj = ((void *)0);
  if (match)
    data->obj = ((void *)0);
}

c_fn static int ossl_encoder_ctx_setup_for_pkey(OSSL_ENCODER_CTX * ctx, const EVP_PKEY * pkey, int selection, const char * propquery) {
  struct construct_data_st * data = ((void *)0);
  const OSSL_PROVIDER * prov = ((void *)0);
  OSSL_LIB_CTX * libctx = ((void *)0);
  int ok = 0;
  int i;
  int end;
  OSSL_NAMEMAP * namemap;
  if (!__builtin_expect(!!((ctx != ((void *)0)) != 0), 1) || !__builtin_expect(!!((pkey != ((void *)0)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_pkey.c", 239, __func__), ERR_set_error)((59), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (((pkey)->keymgmt != ((void *)0))) {
    prov = EVP_KEYMGMT_get0_provider(pkey->keymgmt);
    libctx = ossl_provider_libctx(prov);
  }
  if (pkey->keymgmt != ((void *)0)) {
    struct collected_encoder_st encoder_data;
    struct collected_names_st keymgmt_data;
    if ((data = CRYPTO_zalloc((sizeof((*data))), "crypto/encode_decode/encoder_pkey.c", 252)) == ((void *)0))
      goto err;
    keymgmt_data.names = ((struct stack_st_OPENSSL_CSTRING *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_OPENSSL_CSTRING_cmpfunc_thunk), sk_OPENSSL_CSTRING_copyfunc_thunk), sk_OPENSSL_CSTRING_freefunc_thunk));
    if (keymgmt_data.names == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_pkey.c", 261, __func__), ERR_set_error)((59), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
    keymgmt_data.error_occurred = 0;
    EVP_KEYMGMT_names_do_all(pkey->keymgmt, collect_name, &keymgmt_data);
    if (keymgmt_data.error_occurred) {
      OPENSSL_sk_free(ossl_check_OPENSSL_CSTRING_sk_type(keymgmt_data.names));
      goto err;
    }
    encoder_data.names = keymgmt_data.names;
    encoder_data.output_type = ctx->output_type;
    encoder_data.output_structure = ctx->output_structure;
    encoder_data.error_occurred = 0;
    encoder_data.keymgmt_prov = prov;
    encoder_data.ctx = ctx;
    encoder_data.id_names = ((void *)0);
    namemap = ossl_namemap_stored(libctx);
    end = OPENSSL_sk_num(ossl_check_const_OPENSSL_CSTRING_sk_type(encoder_data.names));
    if (end > 0) {
      encoder_data.id_names = CRYPTO_malloc_array(end, (sizeof(int)), "crypto/encode_decode/encoder_pkey.c", 288);
      if (encoder_data.id_names == ((void *)0)) {
        OPENSSL_sk_free(ossl_check_OPENSSL_CSTRING_sk_type(keymgmt_data.names));
        goto err;
      }
      for (i = 0; i < end; ++i) {
        const char * name = ((const char *)OPENSSL_sk_value(ossl_check_const_OPENSSL_CSTRING_sk_type(keymgmt_data.names), (i)));
        encoder_data.id_names[i] = ossl_namemap_name2num(namemap, name);
      }
    }
    encoder_data.flag_find_same_provider = 0;
    OSSL_ENCODER_do_all_provided(libctx, collect_encoder, &encoder_data);
    encoder_data.flag_find_same_provider = 1;
    OSSL_ENCODER_do_all_provided(libctx, collect_encoder, &encoder_data);
    CRYPTO_free(encoder_data.id_names, "crypto/encode_decode/encoder_pkey.c", 313);
    OPENSSL_sk_free(ossl_check_OPENSSL_CSTRING_sk_type(keymgmt_data.names));
    if (encoder_data.error_occurred) {
      (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_pkey.c", 316, __func__), ERR_set_error)((59), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  if (data != ((void *)0) && OSSL_ENCODER_CTX_get_num_encoders(ctx) != 0) {
    if (!OSSL_ENCODER_CTX_set_construct(ctx, encoder_construct_pkey) || !OSSL_ENCODER_CTX_set_construct_data(ctx, data) || !OSSL_ENCODER_CTX_set_cleanup(ctx, encoder_destruct_pkey))
      goto err;
    data->pk = pkey;
    data->selection = selection;
    data = ((void *)0);
  }
  ok = 1;
  err:
  if (data != ((void *)0)) {
    OSSL_ENCODER_CTX_set_construct_data(ctx, ((void *)0));
    CRYPTO_free(data, "crypto/encode_decode/encoder_pkey.c", 337);
  }
  return ok;
}

c_fn OSSL_ENCODER_CTX * OSSL_ENCODER_CTX_new_for_pkey(const EVP_PKEY * pkey, int selection, const char * output_type, const char * output_struct, const char * propquery) {
  OSSL_ENCODER_CTX * ctx = ((void *)0);
  OSSL_LIB_CTX * libctx = ((void *)0);
  if (pkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_pkey.c", 352, __func__), ERR_set_error)((59), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if (!((pkey)->pkey.ptr != ((void *)0) || (pkey)->keydata != ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_pkey.c", 357, __func__), ERR_set_error)(59, (262 | (2 << 18L)), "The passed EVP_PKEY must be assigned a key");
    return ((void *)0);
  }
  if ((ctx = OSSL_ENCODER_CTX_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/encode_decode/encoder_pkey.c", 363, __func__), ERR_set_error)((59), ((59 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if (((pkey)->keymgmt != ((void *)0))) {
    const OSSL_PROVIDER * prov = EVP_KEYMGMT_get0_provider(pkey->keymgmt);
    libctx = ossl_provider_libctx(prov);
  }
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      BIO_printf(trc_out, "(ctx %p) Looking for %s encoders with selection %d\x0a", (void *)ctx, EVP_PKEY_get0_type_name(pkey), selection);
      BIO_printf(trc_out, "    output type: %s, output structure: %s\x0a", output_type, output_struct);
    }
  } while (0);
  if (OSSL_ENCODER_CTX_set_output_type(ctx, output_type) && (output_struct == ((void *)0) || OSSL_ENCODER_CTX_set_output_structure(ctx, output_struct)) && OSSL_ENCODER_CTX_set_selection(ctx, selection) && ossl_encoder_ctx_setup_for_pkey(ctx, pkey, selection, propquery) && OSSL_ENCODER_CTX_add_extra(ctx, libctx, propquery)) {
    OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
    int save_parameters = pkey->save_parameters;
    ctx->frozen = 1;
    params[0] = OSSL_PARAM_construct_int(OSSL_ENCODER_PARAM_save_parameters, &save_parameters);
    (void)OSSL_ENCODER_CTX_set_params(ctx, params);
    do {
      BIO * trc_out = ((void *)0);
      if (0) {
        BIO_printf(trc_out, "(ctx %p) Got %d encoders\x0a", (void *)ctx, OSSL_ENCODER_CTX_get_num_encoders(ctx));
      }
    } while (0);
    return ctx;
  }
  OSSL_ENCODER_CTX_free(ctx);
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoEncodeDecode.EncoderPkey
