import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.KeymgmtMeth

open C99

c_tu_begin sourceTU "crypto/evp/keymgmt_meth.c"


c_typedef unsigned long size_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct evp_keymgmt_st;

c_typedef struct evp_keymgmt_st EVP_KEYMGMT;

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

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef_fn void * OSSL_FUNC_keymgmt_new_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keymgmt_new_fn * OSSL_FUNC_keymgmt_new(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keymgmt_new_fn *)opf->function;
}

c_typedef_fn void * OSSL_FUNC_keymgmt_new_ex_fn(void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keymgmt_new_ex_fn * OSSL_FUNC_keymgmt_new_ex(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keymgmt_new_ex_fn *)opf->function;
}

c_typedef_fn void * OSSL_FUNC_keymgmt_gen_init_fn(void *, int, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keymgmt_gen_init_fn * OSSL_FUNC_keymgmt_gen_init(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keymgmt_gen_init_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_keymgmt_gen_set_template_fn(void *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keymgmt_gen_set_template_fn * OSSL_FUNC_keymgmt_gen_set_template(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keymgmt_gen_set_template_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_keymgmt_gen_set_params_fn(void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keymgmt_gen_set_params_fn * OSSL_FUNC_keymgmt_gen_set_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keymgmt_gen_set_params_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_gen_settable_params_fn(void *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keymgmt_gen_settable_params_fn * OSSL_FUNC_keymgmt_gen_settable_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keymgmt_gen_settable_params_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_keymgmt_gen_get_params_fn(void *, OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keymgmt_gen_get_params_fn * OSSL_FUNC_keymgmt_gen_get_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keymgmt_gen_get_params_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_gen_gettable_params_fn(void *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keymgmt_gen_gettable_params_fn * OSSL_FUNC_keymgmt_gen_gettable_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keymgmt_gen_gettable_params_fn *)opf->function;
}

c_typedef_fn void * OSSL_FUNC_keymgmt_gen_fn(void *, OSSL_CALLBACK *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keymgmt_gen_fn * OSSL_FUNC_keymgmt_gen(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keymgmt_gen_fn *)opf->function;
}

c_typedef_fn void OSSL_FUNC_keymgmt_gen_cleanup_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keymgmt_gen_cleanup_fn * OSSL_FUNC_keymgmt_gen_cleanup(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keymgmt_gen_cleanup_fn *)opf->function;
}

c_typedef_fn void * OSSL_FUNC_keymgmt_load_fn(const void *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keymgmt_load_fn * OSSL_FUNC_keymgmt_load(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keymgmt_load_fn *)opf->function;
}

c_typedef_fn void OSSL_FUNC_keymgmt_free_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keymgmt_free_fn * OSSL_FUNC_keymgmt_free(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keymgmt_free_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_keymgmt_get_params_fn(void *, OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keymgmt_get_params_fn * OSSL_FUNC_keymgmt_get_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keymgmt_get_params_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_gettable_params_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keymgmt_gettable_params_fn * OSSL_FUNC_keymgmt_gettable_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keymgmt_gettable_params_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_keymgmt_set_params_fn(void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keymgmt_set_params_fn * OSSL_FUNC_keymgmt_set_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keymgmt_set_params_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_settable_params_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keymgmt_settable_params_fn * OSSL_FUNC_keymgmt_settable_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keymgmt_settable_params_fn *)opf->function;
}

c_typedef_fn const char * OSSL_FUNC_keymgmt_query_operation_name_fn(int);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keymgmt_query_operation_name_fn * OSSL_FUNC_keymgmt_query_operation_name(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keymgmt_query_operation_name_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_keymgmt_has_fn(const void *, int);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keymgmt_has_fn * OSSL_FUNC_keymgmt_has(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keymgmt_has_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_keymgmt_validate_fn(const void *, int, int);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keymgmt_validate_fn * OSSL_FUNC_keymgmt_validate(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keymgmt_validate_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_keymgmt_match_fn(const void *, const void *, int);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keymgmt_match_fn * OSSL_FUNC_keymgmt_match(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keymgmt_match_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_keymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keymgmt_import_fn * OSSL_FUNC_keymgmt_import(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keymgmt_import_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_import_types_fn(int);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keymgmt_import_types_fn * OSSL_FUNC_keymgmt_import_types(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keymgmt_import_types_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_keymgmt_export_fn(void *, int, OSSL_CALLBACK *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keymgmt_export_fn * OSSL_FUNC_keymgmt_export(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keymgmt_export_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_export_types_fn(int);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keymgmt_export_types_fn * OSSL_FUNC_keymgmt_export_types(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keymgmt_export_types_fn *)opf->function;
}

c_typedef_fn void * OSSL_FUNC_keymgmt_dup_fn(const void *, int);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keymgmt_dup_fn * OSSL_FUNC_keymgmt_dup(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keymgmt_dup_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_import_types_ex_fn(void *, int);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keymgmt_import_types_ex_fn * OSSL_FUNC_keymgmt_import_types_ex(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keymgmt_import_types_ex_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keymgmt_export_types_ex_fn(void *, int);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_keymgmt_export_types_ex_fn * OSSL_FUNC_keymgmt_export_types_ex(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_keymgmt_export_types_ex_fn *)opf->function;
}

c_proto const OSSL_PROVIDER * EVP_KEYMGMT_get0_provider(const EVP_KEYMGMT * keymgmt);

c_proto int EVP_KEYMGMT_names_do_all(const EVP_KEYMGMT * keymgmt, void (*fn)(const char *, void *), void * data);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_clear_last_mark(void);

c_proto int ERR_count_to_mark(void);

c_proto int ossl_provider_up_ref(OSSL_PROVIDER * prov);

c_proto void ossl_provider_free(OSSL_PROVIDER * prov);

c_proto void * ossl_provider_ctx(const OSSL_PROVIDER * prov);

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

c_proto char * ossl_algorithm_get1_first_name(const OSSL_ALGORITHM * algo);

c_proto int evp_keymgmt_has_load(const EVP_KEYMGMT * keymgmt);

c_proto int evp_pkey_name2type(const char * name);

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

c_proto void * evp_generic_fetch(OSSL_LIB_CTX * ctx, int operation_id, const char * name, const char * properties, void * (*new_method)(int, const OSSL_ALGORITHM *, OSSL_PROVIDER *, int), int (*up_ref_method)(void *), void (*free_method)(void *));

c_proto void * evp_generic_fetch_from_prov(OSSL_PROVIDER * prov, int operation_id, const char * name, const char * properties, void * (*new_method)(int, const OSSL_ALGORITHM *, OSSL_PROVIDER *, int), int (*up_ref_method)(void *), void (*free_method)(void *));

c_proto void evp_generic_do_all(OSSL_LIB_CTX * libctx, int operation_id, void (*user_fn)(void *, void *), void * user_arg, void * (*new_method)(int, const OSSL_ALGORITHM *, OSSL_PROVIDER *, int), int (*up_ref_method)(void *), void (*free_method)(void *));

c_proto int evp_is_a(OSSL_PROVIDER * prov, int number, const char * legacy_name, const char * name);

c_proto int evp_names_do_all(OSSL_PROVIDER * prov, int number, void (*fn)(const char *, void *), void * data);

c_struct EVP_KEYMGMT_do_all_provided_thunk {
  void (*fn)(EVP_KEYMGMT *, void *);
  void * arg;
};

c_pp "__attribute__((unused))"
c_fn static inline void EVP_KEYMGMT_do_all_provided_thunk(void * method, void * arg) {
  struct EVP_KEYMGMT_do_all_provided_thunk * t = arg;
  (*t->fn)((EVP_KEYMGMT *)method, t->arg);
}

c_fn static void evp_keymgmt_free(void * data) {
  EVP_KEYMGMT * keymgmt = (EVP_KEYMGMT *)data;
  int ref = 0;
  if (keymgmt == ((void *)0))
    return;
  CRYPTO_DOWN_REF(&keymgmt->refcnt, &ref);
  if (ref > 0)
    return;
  CRYPTO_free(keymgmt->type_name, "crypto/evp/keymgmt_meth.c", 31);
  ossl_provider_free(keymgmt->prov);
  CRYPTO_FREE_REF(&keymgmt->refcnt);
  CRYPTO_free(keymgmt, "crypto/evp/keymgmt_meth.c", 34);
}

c_fn static int evp_keymgmt_up_ref(void * data) {
  EVP_KEYMGMT * keymgmt = (EVP_KEYMGMT *)data;
  int ref = 0;
  return CRYPTO_UP_REF(&keymgmt->refcnt, &ref);
}

c_fn static void * keymgmt_new(void) {
  EVP_KEYMGMT * keymgmt = ((void *)0);
  if ((keymgmt = CRYPTO_zalloc((sizeof((*keymgmt))), "crypto/evp/keymgmt_meth.c", 49)) == ((void *)0))
    return ((void *)0);
  if (!CRYPTO_NEW_REF(&keymgmt->refcnt, 1)) {
    CRYPTO_free(keymgmt, "crypto/evp/keymgmt_meth.c", 52);
    return ((void *)0);
  }
  return keymgmt;
}

c_fn static void help_get_legacy_alg_type_from_keymgmt(const char * keytype, void * arg) {
  int * type = arg;
  if (*type == 0)
    *type = evp_pkey_name2type(keytype);
}

c_fn static int get_legacy_alg_type_from_keymgmt(const EVP_KEYMGMT * keymgmt) {
  int type = 0;
  EVP_KEYMGMT_names_do_all(keymgmt, help_get_legacy_alg_type_from_keymgmt, &type);
  return type;
}

c_fn static void * keymgmt_from_algorithm(int name_id, const OSSL_ALGORITHM * algodef, OSSL_PROVIDER * prov, int no_store) {
  const OSSL_DISPATCH * fns = algodef->implementation;
  EVP_KEYMGMT * keymgmt = ((void *)0);
  int setparamfncnt = 0;
  int getparamfncnt = 0;
  int setgenparamfncnt = 0;
  int importfncnt = 0;
  int exportfncnt = 0;
  int importtypesfncnt = 0;
  int exporttypesfncnt = 0;
  int getgenparamfncnt = 0;
  if ((keymgmt = keymgmt_new()) == ((void *)0))
    return ((void *)0);
  keymgmt->name_id = name_id;
  keymgmt->no_store = no_store;
  if ((keymgmt->type_name = ossl_algorithm_get1_first_name(algodef)) == ((void *)0)) {
    evp_keymgmt_free(keymgmt);
    return ((void *)0);
  }
  keymgmt->description = algodef->algorithm_description;
  for (; fns->function_id != 0; fns++) {
    switch (fns->function_id) {
    case 1:
      if (keymgmt->new == ((void *)0))
        keymgmt->new = OSSL_FUNC_keymgmt_new(fns);
    break;
    case 17:
      if (keymgmt->new_ex == ((void *)0))
        keymgmt->new_ex = OSSL_FUNC_keymgmt_new_ex(fns);
    break;
    case 2:
      if (keymgmt->gen_init == ((void *)0))
        keymgmt->gen_init = OSSL_FUNC_keymgmt_gen_init(fns);
    break;
    case 3:
      if (keymgmt->gen_set_template == ((void *)0))
        keymgmt->gen_set_template = OSSL_FUNC_keymgmt_gen_set_template(fns);
    break;
    case 4:
      if (keymgmt->gen_set_params == ((void *)0)) {
        setgenparamfncnt++;
        keymgmt->gen_set_params = OSSL_FUNC_keymgmt_gen_set_params(fns);
      }
    break;
    case 5:
      if (keymgmt->gen_settable_params == ((void *)0)) {
        setgenparamfncnt++;
        keymgmt->gen_settable_params = OSSL_FUNC_keymgmt_gen_settable_params(fns);
      }
    break;
    case 15:
      if (keymgmt->gen_get_params == ((void *)0)) {
        getgenparamfncnt++;
        keymgmt->gen_get_params = OSSL_FUNC_keymgmt_gen_get_params(fns);
      }
    break;
    case 16:
      if (keymgmt->gen_gettable_params == ((void *)0)) {
        getgenparamfncnt++;
        keymgmt->gen_gettable_params = OSSL_FUNC_keymgmt_gen_gettable_params(fns);
      }
    break;
    case 6:
      if (keymgmt->gen == ((void *)0))
        keymgmt->gen = OSSL_FUNC_keymgmt_gen(fns);
    break;
    case 7:
      if (keymgmt->gen_cleanup == ((void *)0))
        keymgmt->gen_cleanup = OSSL_FUNC_keymgmt_gen_cleanup(fns);
    break;
    case 10:
      if (keymgmt->free == ((void *)0))
        keymgmt->free = OSSL_FUNC_keymgmt_free(fns);
    break;
    case 8:
      if (keymgmt->load == ((void *)0))
        keymgmt->load = OSSL_FUNC_keymgmt_load(fns);
    break;
    case 11:
      if (keymgmt->get_params == ((void *)0)) {
        getparamfncnt++;
        keymgmt->get_params = OSSL_FUNC_keymgmt_get_params(fns);
      }
    break;
    case 12:
      if (keymgmt->gettable_params == ((void *)0)) {
        getparamfncnt++;
        keymgmt->gettable_params = OSSL_FUNC_keymgmt_gettable_params(fns);
      }
    break;
    case 13:
      if (keymgmt->set_params == ((void *)0)) {
        setparamfncnt++;
        keymgmt->set_params = OSSL_FUNC_keymgmt_set_params(fns);
      }
    break;
    case 14:
      if (keymgmt->settable_params == ((void *)0)) {
        setparamfncnt++;
        keymgmt->settable_params = OSSL_FUNC_keymgmt_settable_params(fns);
      }
    break;
    case 20:
      if (keymgmt->query_operation_name == ((void *)0))
        keymgmt->query_operation_name = OSSL_FUNC_keymgmt_query_operation_name(fns);
    break;
    case 21:
      if (keymgmt->has == ((void *)0))
        keymgmt->has = OSSL_FUNC_keymgmt_has(fns);
    break;
    case 44:
      if (keymgmt->dup == ((void *)0))
        keymgmt->dup = OSSL_FUNC_keymgmt_dup(fns);
    break;
    case 22:
      if (keymgmt->validate == ((void *)0))
        keymgmt->validate = OSSL_FUNC_keymgmt_validate(fns);
    break;
    case 23:
      if (keymgmt->match == ((void *)0))
        keymgmt->match = OSSL_FUNC_keymgmt_match(fns);
    break;
    case 40:
      if (keymgmt->import == ((void *)0)) {
        importfncnt++;
        keymgmt->import = OSSL_FUNC_keymgmt_import(fns);
      }
    break;
    case 41:
      if (keymgmt->import_types == ((void *)0)) {
        if (importtypesfncnt == 0)
          importfncnt++;
        importtypesfncnt++;
        keymgmt->import_types = OSSL_FUNC_keymgmt_import_types(fns);
      }
    break;
    case 45:
      if (keymgmt->import_types_ex == ((void *)0)) {
        if (importtypesfncnt == 0)
          importfncnt++;
        importtypesfncnt++;
        keymgmt->import_types_ex = OSSL_FUNC_keymgmt_import_types_ex(fns);
      }
    break;
    case 42:
      if (keymgmt->export == ((void *)0)) {
        exportfncnt++;
        keymgmt->export = OSSL_FUNC_keymgmt_export(fns);
      }
    break;
    case 43:
      if (keymgmt->export_types == ((void *)0)) {
        if (exporttypesfncnt == 0)
          exportfncnt++;
        exporttypesfncnt++;
        keymgmt->export_types = OSSL_FUNC_keymgmt_export_types(fns);
      }
    break;
    case 46:
      if (keymgmt->export_types_ex == ((void *)0)) {
        if (exporttypesfncnt == 0)
          exportfncnt++;
        exporttypesfncnt++;
        keymgmt->export_types_ex = OSSL_FUNC_keymgmt_export_types_ex(fns);
      }
    break;
    }
  }
  if (keymgmt->free == ((void *)0) || (keymgmt->new == ((void *)0) && keymgmt->new_ex == ((void *)0) && keymgmt->gen == ((void *)0) && keymgmt->load == ((void *)0)) || keymgmt->has == ((void *)0) || (getparamfncnt != 0 && getparamfncnt != 2) || (setparamfncnt != 0 && setparamfncnt != 2) || (setgenparamfncnt != 0 && setgenparamfncnt != 2) || (getgenparamfncnt != 0 && getgenparamfncnt != 2) || (importfncnt != 0 && importfncnt != 2) || (exportfncnt != 0 && exportfncnt != 2) || (keymgmt->gen != ((void *)0) && (keymgmt->gen_init == ((void *)0) || keymgmt->gen_cleanup == ((void *)0)))) {
    evp_keymgmt_free(keymgmt);
    (ERR_new(), ERR_set_debug("crypto/evp/keymgmt_meth.c", 274, __func__), ERR_set_error)((6), (193), ((void *)0));
    return ((void *)0);
  }
  keymgmt->prov = prov;
  if (prov != ((void *)0) && !ossl_provider_up_ref(prov)) {
    evp_keymgmt_free(keymgmt);
    (ERR_new(), ERR_set_debug("crypto/evp/keymgmt_meth.c", 280, __func__), ERR_set_error)((6), (134), ((void *)0));
    return ((void *)0);
  }
  keymgmt->legacy_alg = get_legacy_alg_type_from_keymgmt(keymgmt);
  return keymgmt;
}

c_fn EVP_KEYMGMT * evp_keymgmt_fetch_from_prov(OSSL_PROVIDER * prov, const char * name, const char * properties) {
  return evp_generic_fetch_from_prov(prov, 10, name, properties, keymgmt_from_algorithm, evp_keymgmt_up_ref, evp_keymgmt_free);
}

c_fn EVP_KEYMGMT * EVP_KEYMGMT_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties) {
  return evp_generic_fetch(ctx, 10, algorithm, properties, keymgmt_from_algorithm, evp_keymgmt_up_ref, evp_keymgmt_free);
}

c_fn int EVP_KEYMGMT_up_ref(EVP_KEYMGMT * keymgmt) {
  if (keymgmt->no_store != 0)
    return evp_keymgmt_up_ref(keymgmt);
  return 1;
}

c_fn void EVP_KEYMGMT_free(EVP_KEYMGMT * keymgmt) {
  if (keymgmt != ((void *)0) && (keymgmt->no_store != 0))
    evp_keymgmt_free(keymgmt);
}

c_fn const OSSL_PROVIDER * EVP_KEYMGMT_get0_provider(const EVP_KEYMGMT * keymgmt) {
  return keymgmt->prov;
}

c_fn int evp_keymgmt_get_number(const EVP_KEYMGMT * keymgmt) {
  return keymgmt->name_id;
}

c_fn int evp_keymgmt_get_legacy_alg(const EVP_KEYMGMT * keymgmt) {
  return keymgmt->legacy_alg;
}

c_fn const char * EVP_KEYMGMT_get0_description(const EVP_KEYMGMT * keymgmt) {
  return keymgmt->description;
}

c_fn const char * EVP_KEYMGMT_get0_name(const EVP_KEYMGMT * keymgmt) {
  return keymgmt->type_name;
}

c_fn int EVP_KEYMGMT_is_a(const EVP_KEYMGMT * keymgmt, const char * name) {
  return keymgmt != ((void *)0) && evp_is_a(keymgmt->prov, keymgmt->name_id, ((void *)0), name);
}

c_fn void EVP_KEYMGMT_do_all_provided(OSSL_LIB_CTX * libctx, void (*fn)(EVP_KEYMGMT *, void *), void * arg) {
  struct EVP_KEYMGMT_do_all_provided_thunk t;
  t.fn = fn;
  t.arg = arg;
  evp_generic_do_all(libctx, 10, EVP_KEYMGMT_do_all_provided_thunk, &t, keymgmt_from_algorithm, evp_keymgmt_up_ref, evp_keymgmt_free);
}

c_fn int EVP_KEYMGMT_names_do_all(const EVP_KEYMGMT * keymgmt, void (*fn)(const char *, void *), void * data) {
  if (keymgmt->prov != ((void *)0))
    return evp_names_do_all(keymgmt->prov, keymgmt->name_id, fn, data);
  return 1;
}

c_fn void * evp_keymgmt_newdata(const EVP_KEYMGMT * keymgmt, const OSSL_PARAM * params) {
  void * provctx = ossl_provider_ctx(EVP_KEYMGMT_get0_provider(keymgmt));
  if (keymgmt->new_ex == ((void *)0)) {
    if (keymgmt->new == ((void *)0))
      return ((void *)0);
    return keymgmt->new(provctx);
  }
  return keymgmt->new_ex(provctx, params);
}

c_fn void evp_keymgmt_freedata(const EVP_KEYMGMT * keymgmt, void * keydata) {
  keymgmt->free(keydata);
}

c_fn void * evp_keymgmt_gen_init(const EVP_KEYMGMT * keymgmt, int selection, const OSSL_PARAM * params) {
  void * provctx = ossl_provider_ctx(EVP_KEYMGMT_get0_provider(keymgmt));
  if (keymgmt->gen_init == ((void *)0))
    return ((void *)0);
  return keymgmt->gen_init(provctx, selection, params);
}

c_fn int evp_keymgmt_gen_set_template(const EVP_KEYMGMT * keymgmt, void * genctx, void * templ) {
  if (keymgmt->gen_set_template == ((void *)0))
    return 1;
  return keymgmt->gen_set_template(genctx, templ);
}

c_fn int evp_keymgmt_gen_set_params(const EVP_KEYMGMT * keymgmt, void * genctx, const OSSL_PARAM * params) {
  if (keymgmt->gen_set_params == ((void *)0))
    return 0;
  return keymgmt->gen_set_params(genctx, params);
}

c_fn const OSSL_PARAM * EVP_KEYMGMT_gen_settable_params(const EVP_KEYMGMT * keymgmt) {
  void * provctx = ossl_provider_ctx(EVP_KEYMGMT_get0_provider(keymgmt));
  if (keymgmt->gen_settable_params == ((void *)0))
    return ((void *)0);
  return keymgmt->gen_settable_params(((void *)0), provctx);
}

c_fn int evp_keymgmt_gen_get_params(const EVP_KEYMGMT * keymgmt, void * genctx, OSSL_PARAM * params) {
  if (keymgmt->gen_get_params == ((void *)0))
    return 0;
  return keymgmt->gen_get_params(genctx, params);
}

c_fn const OSSL_PARAM * EVP_KEYMGMT_gen_gettable_params(const EVP_KEYMGMT * keymgmt) {
  void * provctx = ossl_provider_ctx(EVP_KEYMGMT_get0_provider(keymgmt));
  if (keymgmt->gen_gettable_params == ((void *)0))
    return ((void *)0);
  return keymgmt->gen_gettable_params(((void *)0), provctx);
}

c_fn void * evp_keymgmt_gen(const EVP_KEYMGMT * keymgmt, void * genctx, OSSL_CALLBACK * cb, void * cbarg) {
  void * ret;
  const char * desc = keymgmt->description != ((void *)0) ? keymgmt->description : "";
  if (keymgmt->gen == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/keymgmt_meth.c", 478, __func__), ERR_set_error)(6, 236, "%s key generation:%s", keymgmt->type_name, desc);
    return ((void *)0);
  }
  ERR_set_mark();
  ret = keymgmt->gen(genctx, cb, cbarg);
  if (ret == ((void *)0) && ERR_count_to_mark() == 0)
    (ERR_new(), ERR_set_debug("crypto/evp/keymgmt_meth.c", 486, __func__), ERR_set_error)(6, 233, "%s key generation:%s", keymgmt->type_name, desc);
  ERR_clear_last_mark();
  return ret;
}

c_fn void evp_keymgmt_gen_cleanup(const EVP_KEYMGMT * keymgmt, void * genctx) {
  if (keymgmt->gen_cleanup != ((void *)0))
    keymgmt->gen_cleanup(genctx);
}

c_fn int evp_keymgmt_has_load(const EVP_KEYMGMT * keymgmt) {
  return keymgmt != ((void *)0) && keymgmt->load != ((void *)0);
}

c_fn void * evp_keymgmt_load(const EVP_KEYMGMT * keymgmt, const void * objref, size_t objref_sz) {
  if (evp_keymgmt_has_load(keymgmt))
    return keymgmt->load(objref, objref_sz);
  return ((void *)0);
}

c_fn int evp_keymgmt_get_params(const EVP_KEYMGMT * keymgmt, void * keydata, OSSL_PARAM * params) {
  if (keymgmt->get_params == ((void *)0))
    return 1;
  return keymgmt->get_params(keydata, params);
}

c_fn const OSSL_PARAM * EVP_KEYMGMT_gettable_params(const EVP_KEYMGMT * keymgmt) {
  void * provctx = ossl_provider_ctx(EVP_KEYMGMT_get0_provider(keymgmt));
  if (keymgmt->gettable_params == ((void *)0))
    return ((void *)0);
  return keymgmt->gettable_params(provctx);
}

c_fn int evp_keymgmt_set_params(const EVP_KEYMGMT * keymgmt, void * keydata, const OSSL_PARAM * params) {
  if (keymgmt->set_params == ((void *)0))
    return 1;
  return keymgmt->set_params(keydata, params);
}

c_fn const OSSL_PARAM * EVP_KEYMGMT_settable_params(const EVP_KEYMGMT * keymgmt) {
  void * provctx = ossl_provider_ctx(EVP_KEYMGMT_get0_provider(keymgmt));
  if (keymgmt->settable_params == ((void *)0))
    return ((void *)0);
  return keymgmt->settable_params(provctx);
}

c_fn int evp_keymgmt_has(const EVP_KEYMGMT * keymgmt, void * keydata, int selection) {
  return keymgmt->has(keydata, selection);
}

c_fn int evp_keymgmt_validate(const EVP_KEYMGMT * keymgmt, void * keydata, int selection, int checktype) {
  if (keymgmt->validate == ((void *)0))
    return 1;
  return keymgmt->validate(keydata, selection, checktype);
}

c_fn int evp_keymgmt_match(const EVP_KEYMGMT * keymgmt, const void * keydata1, const void * keydata2, int selection) {
  if (keymgmt->match == ((void *)0))
    return 0;
  return keymgmt->match(keydata1, keydata2, selection);
}

c_fn int evp_keymgmt_import(const EVP_KEYMGMT * keymgmt, void * keydata, int selection, const OSSL_PARAM * params) {
  if (keymgmt->import == ((void *)0))
    return 0;
  return keymgmt->import(keydata, selection, params);
}

c_fn const OSSL_PARAM * evp_keymgmt_import_types(const EVP_KEYMGMT * keymgmt, int selection) {
  void * provctx = ossl_provider_ctx(EVP_KEYMGMT_get0_provider(keymgmt));
  if (keymgmt->import_types_ex != ((void *)0))
    return keymgmt->import_types_ex(provctx, selection);
  if (keymgmt->import_types == ((void *)0))
    return ((void *)0);
  return keymgmt->import_types(selection);
}

c_fn int evp_keymgmt_export(const EVP_KEYMGMT * keymgmt, void * keydata, int selection, OSSL_CALLBACK * param_cb, void * cbarg) {
  if (keymgmt->export == ((void *)0))
    return 0;
  return keymgmt->export(keydata, selection, param_cb, cbarg);
}

c_fn const OSSL_PARAM * evp_keymgmt_export_types(const EVP_KEYMGMT * keymgmt, int selection) {
  void * provctx = ossl_provider_ctx(EVP_KEYMGMT_get0_provider(keymgmt));
  if (keymgmt->export_types_ex != ((void *)0))
    return keymgmt->export_types_ex(provctx, selection);
  if (keymgmt->export_types == ((void *)0))
    return ((void *)0);
  return keymgmt->export_types(selection);
}

c_fn void * evp_keymgmt_dup(const EVP_KEYMGMT * keymgmt, const void * keydata_from, int selection) {
  if (keymgmt->dup == ((void *)0))
    return ((void *)0);
  return keymgmt->dup(keydata_from, selection);
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.KeymgmtMeth
