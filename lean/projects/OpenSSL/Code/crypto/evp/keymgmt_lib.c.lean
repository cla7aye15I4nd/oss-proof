import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.KeymgmtLib

open C99

c_tu_begin sourceTU "crypto/evp/keymgmt_lib.c"


c_typedef unsigned long size_t;

c_global extern const char *const OSSL_PKEY_PARAM_bits;

c_global extern const char *const OSSL_PKEY_PARAM_default_digest;

c_global extern const char *const OSSL_PKEY_PARAM_mandatory_digest;

c_global extern const char *const OSSL_PKEY_PARAM_max_size;

c_global extern const char *const OSSL_PKEY_PARAM_security_bits;

c_global extern const char *const OSSL_PKEY_PARAM_security_category;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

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

c_proto int CRYPTO_THREAD_read_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_proto size_t OPENSSL_strlcpy(char * dst, const char * src, size_t siz);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto OSSL_PARAM OSSL_PARAM_construct_int(const char * key, int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto int OSSL_PARAM_modified(const OSSL_PARAM * p);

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

c_proto int EVP_PKEY_set_type_by_keymgmt(EVP_PKEY * pkey, EVP_KEYMGMT * keymgmt);

c_proto EVP_PKEY * EVP_PKEY_new(void);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto int EVP_KEYMGMT_up_ref(EVP_KEYMGMT * keymgmt);

c_proto void EVP_KEYMGMT_free(EVP_KEYMGMT * keymgmt);

c_proto const char * EVP_KEYMGMT_get0_name(const EVP_KEYMGMT * keymgmt);

c_proto int EVP_KEYMGMT_is_a(const EVP_KEYMGMT * keymgmt, const char * name);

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

c_typedef struct {
  EVP_KEYMGMT * keymgmt;
  void * keydata;
  size_t gen;
  int selection;
} OP_CACHE_ELEM;

c_fwd struct stack_st_OP_CACHE_ELEM;

c_typedef void (*sk_OP_CACHE_ELEM_freefunc)(OP_CACHE_ELEM *);

c_typedef OP_CACHE_ELEM * (*sk_OP_CACHE_ELEM_copyfunc)(const OP_CACHE_ELEM *);

c_fn static inline void sk_OP_CACHE_ELEM_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OP_CACHE_ELEM_freefunc freefunc = (sk_OP_CACHE_ELEM_freefunc)freefunc_arg;
  freefunc((OP_CACHE_ELEM *)ptr);
}

c_fn static inline void * sk_OP_CACHE_ELEM_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OP_CACHE_ELEM_copyfunc copyfunc = (sk_OP_CACHE_ELEM_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OP_CACHE_ELEM *)ptr);
}

c_fn static inline int sk_OP_CACHE_ELEM_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OP_CACHE_ELEM *const *, const OP_CACHE_ELEM *const *) = (int (*)(const OP_CACHE_ELEM *const *, const OP_CACHE_ELEM *const *))(cmp);
  const OP_CACHE_ELEM *const * at = (const OP_CACHE_ELEM *const *)a;
  const OP_CACHE_ELEM *const * bt = (const OP_CACHE_ELEM *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OP_CACHE_ELEM_num(const struct stack_st_OP_CACHE_ELEM * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OP_CACHE_ELEM * sk_OP_CACHE_ELEM_value(const struct stack_st_OP_CACHE_ELEM * sk, int idx) {
  return (OP_CACHE_ELEM *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OP_CACHE_ELEM * sk_OP_CACHE_ELEM_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OP_CACHE_ELEM_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OP_CACHE_ELEM_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OP_CACHE_ELEM_copyfunc_thunk);
  return (struct stack_st_OP_CACHE_ELEM *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OP_CACHE_ELEM_push(struct stack_st_OP_CACHE_ELEM * sk, OP_CACHE_ELEM * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OP_CACHE_ELEM_pop_free(struct stack_st_OP_CACHE_ELEM * sk, sk_OP_CACHE_ELEM_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OP_CACHE_ELEM_freefunc_thunk;
  sk = (struct stack_st_OP_CACHE_ELEM *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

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

c_struct evp_keymgmt_util_try_import_data_st {
  EVP_KEYMGMT * keymgmt;
  void * keydata;
  int selection;
};

c_proto int evp_keymgmt_util_try_import(const OSSL_PARAM * params, void * arg);

c_proto int evp_keymgmt_util_assign_pkey(EVP_PKEY * pkey, EVP_KEYMGMT * keymgmt, void * keydata);

c_proto int evp_keymgmt_util_export(const EVP_PKEY * pk, int selection, OSSL_CALLBACK * export_cb, void * export_cbarg);

c_proto void * evp_keymgmt_util_export_to_provider(EVP_PKEY * pk, EVP_KEYMGMT * keymgmt, int selection);

c_proto OP_CACHE_ELEM * evp_keymgmt_util_find_operation_cache(EVP_PKEY * pk, EVP_KEYMGMT * keymgmt, int selection);

c_proto int evp_keymgmt_util_cache_keydata(EVP_PKEY * pk, EVP_KEYMGMT * keymgmt, void * keydata, int selection);

c_proto void evp_keymgmt_util_cache_keyinfo(EVP_PKEY * pk);

c_proto void * evp_keymgmt_newdata(const EVP_KEYMGMT * keymgmt, const OSSL_PARAM * params);

c_proto void evp_keymgmt_freedata(const EVP_KEYMGMT * keymgmt, void * keyddata);

c_proto int evp_keymgmt_get_params(const EVP_KEYMGMT * keymgmt, void * keydata, OSSL_PARAM * params);

c_proto void * evp_keymgmt_gen(const EVP_KEYMGMT * keymgmt, void * genctx, OSSL_CALLBACK * cb, void * cbarg);

c_proto int evp_keymgmt_has(const EVP_KEYMGMT * keymgmt, void * keyddata, int selection);

c_proto int evp_keymgmt_match(const EVP_KEYMGMT * keymgmt, const void * keydata1, const void * keydata2, int selection);

c_proto int evp_keymgmt_import(const EVP_KEYMGMT * keymgmt, void * keydata, int selection, const OSSL_PARAM * params);

c_proto int evp_keymgmt_export(const EVP_KEYMGMT * keymgmt, void * keydata, int selection, OSSL_CALLBACK * param_cb, void * cbarg);

c_proto void * evp_keymgmt_dup(const EVP_KEYMGMT * keymgmt, const void * keydata_from, int selection);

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

c_fn static int match_type(const EVP_KEYMGMT * keymgmt1, const EVP_KEYMGMT * keymgmt2) {
  const char * name2 = EVP_KEYMGMT_get0_name(keymgmt2);
  return EVP_KEYMGMT_is_a(keymgmt1, name2);
}

c_fn int evp_keymgmt_util_try_import(const OSSL_PARAM * params, void * arg) {
  struct evp_keymgmt_util_try_import_data_st * data = arg;
  int delete_on_error = 0;
  if (data->keydata == ((void *)0)) {
    if ((data->keydata = evp_keymgmt_newdata(data->keymgmt, params)) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/keymgmt_lib.c", 37, __func__), ERR_set_error)((6), ((6 | (2 << 18L))), ((void *)0));
      return 0;
    }
    delete_on_error = 1;
  }
  if (params[0].key == ((void *)0))
    return 1;
  if (evp_keymgmt_import(data->keymgmt, data->keydata, data->selection, params))
    return 1;
  if (delete_on_error) {
    evp_keymgmt_freedata(data->keymgmt, data->keydata);
    data->keydata = ((void *)0);
  }
  return 0;
}

c_fn int evp_keymgmt_util_assign_pkey(EVP_PKEY * pkey, EVP_KEYMGMT * keymgmt, void * keydata) {
  if (pkey == ((void *)0) || keymgmt == ((void *)0) || keydata == ((void *)0) || !EVP_PKEY_set_type_by_keymgmt(pkey, keymgmt)) {
    (ERR_new(), ERR_set_debug("crypto/evp/keymgmt_lib.c", 65, __func__), ERR_set_error)((6), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  pkey->keydata = keydata;
  evp_keymgmt_util_cache_keyinfo(pkey);
  return 1;
}

c_fn EVP_PKEY * evp_keymgmt_util_make_pkey(EVP_KEYMGMT * keymgmt, void * keydata) {
  EVP_PKEY * pkey = ((void *)0);
  if (keymgmt == ((void *)0) || keydata == ((void *)0) || (pkey = EVP_PKEY_new()) == ((void *)0) || !evp_keymgmt_util_assign_pkey(pkey, keymgmt, keydata)) {
    EVP_PKEY_free(pkey);
    return ((void *)0);
  }
  return pkey;
}

c_fn int evp_keymgmt_util_export(const EVP_PKEY * pk, int selection, OSSL_CALLBACK * export_cb, void * export_cbarg) {
  if (pk == ((void *)0) || export_cb == ((void *)0))
    return 0;
  return evp_keymgmt_export(pk->keymgmt, pk->keydata, selection, export_cb, export_cbarg);
}

c_fn void * evp_keymgmt_util_export_to_provider(EVP_PKEY * pk, EVP_KEYMGMT * keymgmt, int selection) {
  struct evp_keymgmt_util_try_import_data_st import_data;
  OP_CACHE_ELEM * op;
  size_t gen;
  if (keymgmt == ((void *)0))
    return ((void *)0);
  if (pk->keydata == ((void *)0))
    return ((void *)0);
  if (pk->keymgmt == keymgmt || (pk->keymgmt->name_id == keymgmt->name_id && pk->keymgmt->prov == keymgmt->prov))
    return pk->keydata;
  retry:
  if (!CRYPTO_THREAD_read_lock(pk->lock))
    return ((void *)0);
  op = evp_keymgmt_util_find_operation_cache(pk, keymgmt, selection);
  if (op != ((void *)0) && op->gen == pk->dirty_cnt) {
    void * ret = op->keydata;
    CRYPTO_THREAD_unlock(pk->lock);
    return ret;
  }
  gen = pk->dirty_cnt;
  CRYPTO_THREAD_unlock(pk->lock);
  if (pk->keymgmt->export == ((void *)0))
    return ((void *)0);
  if (!__builtin_expect(!!((match_type(pk->keymgmt, keymgmt)) != 0), 1))
    return ((void *)0);
  import_data.keydata = ((void *)0);
  import_data.keymgmt = keymgmt;
  import_data.selection = selection;
  if (!evp_keymgmt_util_export(pk, selection, &evp_keymgmt_util_try_import, &import_data))
    return ((void *)0);
  if (!CRYPTO_THREAD_write_lock(pk->lock)) {
    evp_keymgmt_freedata(keymgmt, import_data.keydata);
    return ((void *)0);
  }
  op = evp_keymgmt_util_find_operation_cache(pk, keymgmt, selection);
  if (op != ((void *)0) && op->gen == pk->dirty_cnt) {
    void * ret = op->keydata;
    CRYPTO_THREAD_unlock(pk->lock);
    evp_keymgmt_freedata(keymgmt, import_data.keydata);
    return ret;
  }
  if (gen != pk->dirty_cnt) {
    CRYPTO_THREAD_unlock(pk->lock);
    evp_keymgmt_freedata(keymgmt, import_data.keydata);
    goto retry;
  }
  if (!evp_keymgmt_util_cache_keydata(pk, keymgmt, import_data.keydata, selection)) {
    CRYPTO_THREAD_unlock(pk->lock);
    evp_keymgmt_freedata(keymgmt, import_data.keydata);
    return ((void *)0);
  }
  CRYPTO_THREAD_unlock(pk->lock);
  return import_data.keydata;
}

c_fn static void op_cache_free(OP_CACHE_ELEM * e) {
  evp_keymgmt_freedata(e->keymgmt, e->keydata);
  EVP_KEYMGMT_free(e->keymgmt);
  CRYPTO_free(e, "crypto/evp/keymgmt_lib.c", 225);
}

c_fn void evp_keymgmt_util_clear_operation_cache(EVP_PKEY * pk) {
  if (pk == ((void *)0))
    return;
  sk_OP_CACHE_ELEM_pop_free(pk->operation_cache, op_cache_free);
  pk->operation_cache = ((void *)0);
}

c_fn OP_CACHE_ELEM * evp_keymgmt_util_find_operation_cache(EVP_PKEY * pk, EVP_KEYMGMT * keymgmt, int selection) {
  int i;
  OP_CACHE_ELEM * p;
  for (i = sk_OP_CACHE_ELEM_num(pk->operation_cache) - 1; i >= 0; i.-) {
    p = sk_OP_CACHE_ELEM_value(pk->operation_cache, i);
    if ((p->selection & selection) == selection && (keymgmt == p->keymgmt || (keymgmt->name_id == p->keymgmt->name_id && keymgmt->prov == p->keymgmt->prov)))
      return p;
  }
  return ((void *)0);
}

c_fn int evp_keymgmt_util_cache_keydata(EVP_PKEY * pk, EVP_KEYMGMT * keymgmt, void * keydata, int selection) {
  OP_CACHE_ELEM * p = ((void *)0);
  if (keydata != ((void *)0)) {
    if (pk->operation_cache == ((void *)0)) {
      pk->operation_cache = sk_OP_CACHE_ELEM_new_null();
      if (pk->operation_cache == ((void *)0))
        return 0;
    }
    p = CRYPTO_malloc((sizeof((*p))), "crypto/evp/keymgmt_lib.c", 275);
    if (p == ((void *)0))
      return 0;
    p->keydata = keydata;
    p->keymgmt = keymgmt;
    p->selection = selection;
    p->gen = pk->dirty_cnt;
    if (!EVP_KEYMGMT_up_ref(keymgmt)) {
      CRYPTO_free(p, "crypto/evp/keymgmt_lib.c", 284);
      return 0;
    }
    if (!sk_OP_CACHE_ELEM_push(pk->operation_cache, p)) {
      EVP_KEYMGMT_free(keymgmt);
      CRYPTO_free(p, "crypto/evp/keymgmt_lib.c", 290);
      return 0;
    }
  }
  return 1;
}

c_fn void evp_keymgmt_util_cache_keyinfo(EVP_PKEY * pk) {
  if (pk->keydata != ((void *)0)) {
    int bits = 0;
    int security_bits = 0;
    int security_category = -1;
    int size = 0;
    OSSL_PARAM params[5];
    params[0] = OSSL_PARAM_construct_int(OSSL_PKEY_PARAM_bits, &bits);
    params[1] = OSSL_PARAM_construct_int(OSSL_PKEY_PARAM_security_bits, &security_bits);
    params[2] = OSSL_PARAM_construct_int(OSSL_PKEY_PARAM_security_category, &security_category);
    params[3] = OSSL_PARAM_construct_int(OSSL_PKEY_PARAM_max_size, &size);
    params[4] = OSSL_PARAM_construct_end();
    if (evp_keymgmt_get_params(pk->keymgmt, pk->keydata, params)) {
      pk->cache.size = size;
      pk->cache.bits = bits;
      pk->cache.security_bits = security_bits;
      pk->cache.security_category = security_category;
    }
  }
}

c_fn void * evp_keymgmt_util_fromdata(EVP_PKEY * target, EVP_KEYMGMT * keymgmt, int selection, const OSSL_PARAM * params) {
  void * keydata = ((void *)0);
  if ((keydata = evp_keymgmt_newdata(keymgmt, params)) == ((void *)0) || !evp_keymgmt_import(keymgmt, keydata, selection, params) || !evp_keymgmt_util_assign_pkey(target, keymgmt, keydata)) {
    evp_keymgmt_freedata(keymgmt, keydata);
    keydata = ((void *)0);
  }
  return keydata;
}

c_fn int evp_keymgmt_util_has(EVP_PKEY * pk, int selection) {
  if (pk->keymgmt == ((void *)0))
    return 0;
  return evp_keymgmt_has(pk->keymgmt, pk->keydata, selection);
}

c_fn int evp_keymgmt_util_match(EVP_PKEY * pk1, EVP_PKEY * pk2, int selection) {
  EVP_KEYMGMT * keymgmt1 = ((void *)0);
  EVP_KEYMGMT * keymgmt2 = ((void *)0);
  void * keydata1 = ((void *)0);
  void * keydata2 = ((void *)0);
  if (pk1 == ((void *)0) || pk2 == ((void *)0)) {
    if (pk1 == ((void *)0) && pk2 == ((void *)0))
      return 1;
    return 0;
  }
  keymgmt1 = pk1->keymgmt;
  keydata1 = pk1->keydata;
  keymgmt2 = pk2->keymgmt;
  keydata2 = pk2->keydata;
  if (keymgmt1 != keymgmt2) {
    int ok = 0;
    if (keymgmt1 != ((void *)0) && keymgmt2 != ((void *)0) && !match_type(keymgmt1, keymgmt2)) {
      (ERR_new(), ERR_set_debug("crypto/evp/keymgmt_lib.c", 396, __func__), ERR_set_error)((6), (101), ((void *)0));
      return -1;
    }
    if (keymgmt2 != ((void *)0) && keymgmt2->match != ((void *)0)) {
      void * tmp_keydata = ((void *)0);
      ok = 1;
      if (keydata1 != ((void *)0)) {
        tmp_keydata = evp_keymgmt_util_export_to_provider(pk1, keymgmt2, selection);
        ok = (tmp_keydata != ((void *)0));
      }
      if (ok) {
        keymgmt1 = keymgmt2;
        keydata1 = tmp_keydata;
      }
    }
    if (!ok && keymgmt1 != ((void *)0) && keymgmt1->match != ((void *)0)) {
      void * tmp_keydata = ((void *)0);
      ok = 1;
      if (keydata2 != ((void *)0)) {
        tmp_keydata = evp_keymgmt_util_export_to_provider(pk2, keymgmt1, selection);
        ok = (tmp_keydata != ((void *)0));
      }
      if (ok) {
        keymgmt2 = keymgmt1;
        keydata2 = tmp_keydata;
      }
    }
  }
  if (keymgmt1 != keymgmt2)
    return -2;
  if (keydata1 == ((void *)0) && keydata2 == ((void *)0))
    return 1;
  if (keydata1 == ((void *)0) || keydata2 == ((void *)0))
    return 0;
  return evp_keymgmt_match(keymgmt1, keydata1, keydata2, selection);
}

c_fn int evp_keymgmt_util_copy(EVP_PKEY * to, EVP_PKEY * from, int selection) {
  EVP_KEYMGMT * to_keymgmt = to->keymgmt;
  void * to_keydata = to->keydata;
  void * alloc_keydata = ((void *)0);
  if (from == ((void *)0) || from->keydata == ((void *)0))
    return 0;
  if (to_keymgmt == ((void *)0))
    to_keymgmt = from->keymgmt;
  if (to_keymgmt == from->keymgmt && to_keymgmt->dup != ((void *)0) && to_keydata == ((void *)0)) {
    to_keydata = alloc_keydata = evp_keymgmt_dup(to_keymgmt, from->keydata, selection);
    if (to_keydata == ((void *)0))
      return 0;
  } else
    if (match_type(to_keymgmt, from->keymgmt)) {
      struct evp_keymgmt_util_try_import_data_st import_data;
      import_data.keymgmt = to_keymgmt;
      import_data.keydata = to_keydata;
      import_data.selection = selection;
      if (!evp_keymgmt_util_export(from, selection, &evp_keymgmt_util_try_import, &import_data))
        return 0;
      if (to_keydata == ((void *)0))
        to_keydata = alloc_keydata = import_data.keydata;
    } else {
      (ERR_new(), ERR_set_debug("crypto/evp/keymgmt_lib.c", 499, __func__), ERR_set_error)((6), (101), ((void *)0));
      return 0;
    }
  if (to->keymgmt == ((void *)0) && !EVP_PKEY_set_type_by_keymgmt(to, to_keymgmt)) {
    evp_keymgmt_freedata(to_keymgmt, alloc_keydata);
    return 0;
  }
  to->keydata = to_keydata;
  evp_keymgmt_util_cache_keyinfo(to);
  return 1;
}

c_fn void * evp_keymgmt_util_gen(EVP_PKEY * target, EVP_KEYMGMT * keymgmt, void * genctx, OSSL_CALLBACK * cb, void * cbarg) {
  void * keydata = ((void *)0);
  if ((keydata = evp_keymgmt_gen(keymgmt, genctx, cb, cbarg)) == ((void *)0) || !evp_keymgmt_util_assign_pkey(target, keymgmt, keydata)) {
    evp_keymgmt_freedata(keymgmt, keydata);
    keydata = ((void *)0);
  }
  return keydata;
}

c_fn int evp_keymgmt_util_get_deflt_digest_name(EVP_KEYMGMT * keymgmt, void * keydata, char * mdname, size_t mdname_sz) {
  OSSL_PARAM params[3];
  char mddefault[100] = "";
  char mdmandatory[100] = "";
  char * result = ((void *)0);
  int rv = -2;
  params[0] = OSSL_PARAM_construct_utf8_string(OSSL_PKEY_PARAM_default_digest, mddefault, (sizeof((mddefault))));
  params[1] = OSSL_PARAM_construct_utf8_string(OSSL_PKEY_PARAM_mandatory_digest, mdmandatory, (sizeof((mdmandatory))));
  params[2] = OSSL_PARAM_construct_end();
  if (!evp_keymgmt_get_params(keymgmt, keydata, params))
    return 0;
  if (OSSL_PARAM_modified(params + 1)) {
    if (params[1].return_size <= 1)
      result = "UNDEF";
    else
      result = mdmandatory;
    rv = 2;
  } else
    if (OSSL_PARAM_modified(params)) {
      if (params[0].return_size <= 1)
        result = "UNDEF";
      else
        result = mddefault;
      rv = 1;
    }
  if (rv > 0)
    OPENSSL_strlcpy(mdname, result, mdname_sz);
  return rv;
}

c_fn const char * evp_keymgmt_util_query_operation_name(EVP_KEYMGMT * keymgmt, int op_id) {
  const char * name = ((void *)0);
  if (keymgmt != ((void *)0)) {
    if (keymgmt->query_operation_name != ((void *)0))
      name = keymgmt->query_operation_name(op_id);
    if (name == ((void *)0))
      name = EVP_KEYMGMT_get0_name(keymgmt);
  }
  return name;
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.KeymgmtLib
