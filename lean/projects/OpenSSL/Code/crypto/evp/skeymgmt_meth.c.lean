import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.SkeymgmtMeth

open C99

c_tu_begin sourceTU "crypto/evp/skeymgmt_meth.c"


c_typedef unsigned long size_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct evp_skeymgmt_st;

c_typedef struct evp_skeymgmt_st EVP_SKEYMGMT;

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

c_typedef_fn void OSSL_FUNC_skeymgmt_free_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_skeymgmt_free_fn * OSSL_FUNC_skeymgmt_free(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_skeymgmt_free_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_skeymgmt_imp_settable_params_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_skeymgmt_imp_settable_params_fn * OSSL_FUNC_skeymgmt_imp_settable_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_skeymgmt_imp_settable_params_fn *)opf->function;
}

c_typedef_fn void * OSSL_FUNC_skeymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_skeymgmt_import_fn * OSSL_FUNC_skeymgmt_import(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_skeymgmt_import_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_skeymgmt_export_fn(void *, int, OSSL_CALLBACK *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_skeymgmt_export_fn * OSSL_FUNC_skeymgmt_export(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_skeymgmt_export_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_skeymgmt_gen_settable_params_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_skeymgmt_gen_settable_params_fn * OSSL_FUNC_skeymgmt_gen_settable_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_skeymgmt_gen_settable_params_fn *)opf->function;
}

c_typedef_fn void * OSSL_FUNC_skeymgmt_generate_fn(void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_skeymgmt_generate_fn * OSSL_FUNC_skeymgmt_generate(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_skeymgmt_generate_fn *)opf->function;
}

c_typedef_fn const char * OSSL_FUNC_skeymgmt_get_key_id_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_skeymgmt_get_key_id_fn * OSSL_FUNC_skeymgmt_get_key_id(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_skeymgmt_get_key_id_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_skeymgmt_get_local_keyid_fn(void *, const unsigned char * *, size_t *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_skeymgmt_get_local_keyid_fn * OSSL_FUNC_skeymgmt_get_local_keyid(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_skeymgmt_get_local_keyid_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_skeymgmt_get_algorithm_id_fn(void *, const unsigned char * *, size_t *, const unsigned char * *, size_t *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_skeymgmt_get_algorithm_id_fn * OSSL_FUNC_skeymgmt_get_algorithm_id(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_skeymgmt_get_algorithm_id_fn *)opf->function;
}

c_proto const OSSL_PROVIDER * EVP_SKEYMGMT_get0_provider(const EVP_SKEYMGMT * keymgmt);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto char * ossl_algorithm_get1_first_name(const OSSL_ALGORITHM * algo);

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

c_proto void * evp_generic_fetch(OSSL_LIB_CTX * ctx, int operation_id, const char * name, const char * properties, void * (*new_method)(int, const OSSL_ALGORITHM *, OSSL_PROVIDER *, int), int (*up_ref_method)(void *), void (*free_method)(void *));

c_proto void * evp_generic_fetch_from_prov(OSSL_PROVIDER * prov, int operation_id, const char * name, const char * properties, void * (*new_method)(int, const OSSL_ALGORITHM *, OSSL_PROVIDER *, int), int (*up_ref_method)(void *), void (*free_method)(void *));

c_proto void evp_generic_do_all(OSSL_LIB_CTX * libctx, int operation_id, void (*user_fn)(void *, void *), void * user_arg, void * (*new_method)(int, const OSSL_ALGORITHM *, OSSL_PROVIDER *, int), int (*up_ref_method)(void *), void (*free_method)(void *));

c_proto int evp_is_a(OSSL_PROVIDER * prov, int number, const char * legacy_name, const char * name);

c_proto int evp_names_do_all(OSSL_PROVIDER * prov, int number, void (*fn)(const char *, void *), void * data);

c_struct EVP_SKEYMGMT_do_all_provided_thunk {
  void (*fn)(EVP_SKEYMGMT *, void *);
  void * arg;
};

c_pp "__attribute__((unused))"
c_fn static inline void EVP_SKEYMGMT_do_all_provided_thunk(void * method, void * arg) {
  struct EVP_SKEYMGMT_do_all_provided_thunk * t = arg;
  (*t->fn)((EVP_SKEYMGMT *)method, t->arg);
}

c_proto static void evp_skeymgmt_free(void * s);

c_fn void * evp_skeymgmt_generate(const EVP_SKEYMGMT * skeymgmt, const OSSL_PARAM * params) {
  void * provctx = ossl_provider_ctx(EVP_SKEYMGMT_get0_provider(skeymgmt));
  return (skeymgmt->generate != ((void *)0)) ? skeymgmt->generate(provctx, params) : ((void *)0);
}

c_fn void * evp_skeymgmt_import(const EVP_SKEYMGMT * skeymgmt, int selection, const OSSL_PARAM * params) {
  void * provctx = ossl_provider_ctx(EVP_SKEYMGMT_get0_provider(skeymgmt));
  return skeymgmt->import(provctx, selection, params);
}

c_fn int evp_skeymgmt_export(const EVP_SKEYMGMT * skeymgmt, void * keydata, int selection, OSSL_CALLBACK * param_cb, void * cbarg) {
  return skeymgmt->export(keydata, selection, param_cb, cbarg);
}

c_fn void evp_skeymgmt_freedata(const EVP_SKEYMGMT * skeymgmt, void * keydata) {
  skeymgmt->free(keydata);
}

c_fn static void * skeymgmt_new(void) {
  EVP_SKEYMGMT * skeymgmt = ((void *)0);
  if ((skeymgmt = CRYPTO_zalloc((sizeof((*skeymgmt))), "crypto/evp/skeymgmt_meth.c", 54)) == ((void *)0))
    return ((void *)0);
  if (!CRYPTO_NEW_REF(&skeymgmt->refcnt, 1)) {
    evp_skeymgmt_free(skeymgmt);
    return ((void *)0);
  }
  return skeymgmt;
}

c_fn static void * skeymgmt_from_algorithm(int name_id, const OSSL_ALGORITHM * algodef, OSSL_PROVIDER * prov, int no_store) {
  const OSSL_DISPATCH * fns = algodef->implementation;
  EVP_SKEYMGMT * skeymgmt = ((void *)0);
  if ((skeymgmt = skeymgmt_new()) == ((void *)0))
    return ((void *)0);
  skeymgmt->name_id = name_id;
  skeymgmt->no_store = no_store;
  if ((skeymgmt->type_name = ossl_algorithm_get1_first_name(algodef)) == ((void *)0)) {
    evp_skeymgmt_free(skeymgmt);
    return ((void *)0);
  }
  skeymgmt->description = algodef->algorithm_description;
  for (; fns->function_id != 0; fns++) {
    switch (fns->function_id) {
    case 1:
      if (skeymgmt->free == ((void *)0))
        skeymgmt->free = OSSL_FUNC_skeymgmt_free(fns);
    break;
    case 2:
      if (skeymgmt->import == ((void *)0))
        skeymgmt->import = OSSL_FUNC_skeymgmt_import(fns);
    break;
    case 3:
      if (skeymgmt->export == ((void *)0))
        skeymgmt->export = OSSL_FUNC_skeymgmt_export(fns);
    break;
    case 4:
      if (skeymgmt->generate == ((void *)0))
        skeymgmt->generate = OSSL_FUNC_skeymgmt_generate(fns);
    break;
    case 5:
      if (skeymgmt->get_key_id == ((void *)0))
        skeymgmt->get_key_id = OSSL_FUNC_skeymgmt_get_key_id(fns);
    break;
    case 8:
      if (skeymgmt->get_local_keyid == ((void *)0))
        skeymgmt->get_local_keyid = OSSL_FUNC_skeymgmt_get_local_keyid(fns);
    break;
    case 9:
      if (skeymgmt->get_algorithm_id == ((void *)0))
        skeymgmt->get_algorithm_id = OSSL_FUNC_skeymgmt_get_algorithm_id(fns);
    break;
    case 6:
      if (skeymgmt->imp_params == ((void *)0))
        skeymgmt->imp_params = OSSL_FUNC_skeymgmt_imp_settable_params(fns);
    break;
    case 7:
      if (skeymgmt->gen_params == ((void *)0))
        skeymgmt->gen_params = OSSL_FUNC_skeymgmt_gen_settable_params(fns);
    break;
    }
  }
  if (skeymgmt->free == ((void *)0) || skeymgmt->import == ((void *)0) || skeymgmt->export == ((void *)0)) {
    evp_skeymgmt_free(skeymgmt);
    (ERR_new(), ERR_set_debug("crypto/evp/skeymgmt_meth.c", 127, __func__), ERR_set_error)((6), (193), ((void *)0));
    return ((void *)0);
  }
  if (!ossl_provider_up_ref(prov)) {
    evp_skeymgmt_free(skeymgmt);
    (ERR_new(), ERR_set_debug("crypto/evp/skeymgmt_meth.c", 133, __func__), ERR_set_error)((6), (134), ((void *)0));
    return ((void *)0);
  }
  skeymgmt->prov = prov;
  return skeymgmt;
}

c_fn static int evp_skeymgmt_up_ref(void * s) {
  EVP_SKEYMGMT * skeymgmt = (EVP_SKEYMGMT *)s;
  int ref = 0;
  return CRYPTO_UP_REF(&skeymgmt->refcnt, &ref);
}

c_fn static void evp_skeymgmt_free(void * s) {
  EVP_SKEYMGMT * skeymgmt = (EVP_SKEYMGMT *)s;
  int ref = 0;
  if (skeymgmt == ((void *)0))
    return;
  CRYPTO_DOWN_REF(&skeymgmt->refcnt, &ref);
  if (ref > 0)
    return;
  CRYPTO_free(skeymgmt->type_name, "crypto/evp/skeymgmt_meth.c", 160);
  ossl_provider_free(skeymgmt->prov);
  CRYPTO_FREE_REF(&skeymgmt->refcnt);
  CRYPTO_free(skeymgmt, "crypto/evp/skeymgmt_meth.c", 163);
}

c_fn EVP_SKEYMGMT * evp_skeymgmt_fetch_from_prov(OSSL_PROVIDER * prov, const char * name, const char * properties) {
  return evp_generic_fetch_from_prov(prov, 15, name, properties, skeymgmt_from_algorithm, evp_skeymgmt_up_ref, evp_skeymgmt_free);
}

c_fn EVP_SKEYMGMT * EVP_SKEYMGMT_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties) {
  return evp_generic_fetch(ctx, 15, algorithm, properties, skeymgmt_from_algorithm, evp_skeymgmt_up_ref, evp_skeymgmt_free);
}

c_fn int EVP_SKEYMGMT_up_ref(EVP_SKEYMGMT * skeymgmt) {
  if (skeymgmt->no_store != 0)
    return evp_skeymgmt_up_ref(skeymgmt);
  return 1;
}

c_fn void EVP_SKEYMGMT_free(EVP_SKEYMGMT * skeymgmt) {
  if (skeymgmt != ((void *)0) && (skeymgmt->no_store != 0))
    evp_skeymgmt_free(skeymgmt);
}

c_fn const OSSL_PROVIDER * EVP_SKEYMGMT_get0_provider(const EVP_SKEYMGMT * skeymgmt) {
  return (skeymgmt != ((void *)0)) ? skeymgmt->prov : ((void *)0);
}

c_fn const char * EVP_SKEYMGMT_get0_description(const EVP_SKEYMGMT * skeymgmt) {
  return (skeymgmt != ((void *)0)) ? skeymgmt->description : ((void *)0);
}

c_fn const char * EVP_SKEYMGMT_get0_name(const EVP_SKEYMGMT * skeymgmt) {
  return (skeymgmt != ((void *)0)) ? skeymgmt->type_name : ((void *)0);
}

c_fn int EVP_SKEYMGMT_is_a(const EVP_SKEYMGMT * skeymgmt, const char * name) {
  return skeymgmt != ((void *)0) && evp_is_a(skeymgmt->prov, skeymgmt->name_id, ((void *)0), name);
}

c_fn void EVP_SKEYMGMT_do_all_provided(OSSL_LIB_CTX * libctx, void (*fn)(EVP_SKEYMGMT *, void *), void * arg) {
  struct EVP_SKEYMGMT_do_all_provided_thunk t;
  t.fn = fn;
  t.arg = arg;
  evp_generic_do_all(libctx, 15, EVP_SKEYMGMT_do_all_provided_thunk, &t, skeymgmt_from_algorithm, evp_skeymgmt_up_ref, evp_skeymgmt_free);
}

c_fn int EVP_SKEYMGMT_names_do_all(const EVP_SKEYMGMT * skeymgmt, void (*fn)(const char *, void *), void * data) {
  if (skeymgmt == ((void *)0))
    return 0;
  if (skeymgmt->prov != ((void *)0))
    return evp_names_do_all(skeymgmt->prov, skeymgmt->name_id, fn, data);
  return 1;
}

c_fn const OSSL_PARAM * EVP_SKEYMGMT_get0_gen_settable_params(const EVP_SKEYMGMT * skeymgmt) {
  void * provctx = ((void *)0);
  if (skeymgmt == ((void *)0))
    return 0;
  provctx = ossl_provider_ctx(EVP_SKEYMGMT_get0_provider(skeymgmt));
  return (skeymgmt->gen_params != ((void *)0)) ? skeymgmt->gen_params(provctx) : ((void *)0);
}

c_fn const OSSL_PARAM * EVP_SKEYMGMT_get0_imp_settable_params(const EVP_SKEYMGMT * skeymgmt) {
  void * provctx = ((void *)0);
  if (skeymgmt == ((void *)0))
    return 0;
  provctx = ossl_provider_ctx(EVP_SKEYMGMT_get0_provider(skeymgmt));
  return (skeymgmt->imp_params != ((void *)0)) ? skeymgmt->imp_params(provctx) : ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.SkeymgmtMeth
