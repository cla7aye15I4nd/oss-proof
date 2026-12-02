import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.MacMeth

open C99

c_tu_begin sourceTU "crypto/evp/mac_meth.c"


c_typedef unsigned long size_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct evp_mac_st;

c_typedef struct evp_mac_st EVP_MAC;

c_fwd struct evp_mac_ctx_st;

c_typedef struct evp_mac_ctx_st EVP_MAC_CTX;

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

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef_fn void * OSSL_FUNC_mac_newctx_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_mac_newctx_fn * OSSL_FUNC_mac_newctx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_mac_newctx_fn *)opf->function;
}

c_typedef_fn void * OSSL_FUNC_mac_dupctx_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_mac_dupctx_fn * OSSL_FUNC_mac_dupctx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_mac_dupctx_fn *)opf->function;
}

c_typedef_fn void OSSL_FUNC_mac_freectx_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_mac_freectx_fn * OSSL_FUNC_mac_freectx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_mac_freectx_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_mac_init_fn(void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_mac_init_fn * OSSL_FUNC_mac_init(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_mac_init_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_mac_update_fn(void *, const unsigned char *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_mac_update_fn * OSSL_FUNC_mac_update(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_mac_update_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_mac_final_fn(void *, unsigned char *, size_t *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_mac_final_fn * OSSL_FUNC_mac_final(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_mac_final_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_mac_gettable_params_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_mac_gettable_params_fn * OSSL_FUNC_mac_gettable_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_mac_gettable_params_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_mac_gettable_ctx_params_fn(void *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_mac_gettable_ctx_params_fn * OSSL_FUNC_mac_gettable_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_mac_gettable_ctx_params_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_mac_settable_ctx_params_fn(void *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_mac_settable_ctx_params_fn * OSSL_FUNC_mac_settable_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_mac_settable_ctx_params_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_mac_get_params_fn(OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_mac_get_params_fn * OSSL_FUNC_mac_get_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_mac_get_params_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_mac_get_ctx_params_fn(void *, OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_mac_get_ctx_params_fn * OSSL_FUNC_mac_get_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_mac_get_ctx_params_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_mac_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_mac_set_ctx_params_fn * OSSL_FUNC_mac_set_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_mac_set_ctx_params_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_mac_init_skey_fn(void *, void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_mac_init_skey_fn * OSSL_FUNC_mac_init_skey(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_mac_init_skey_fn *)opf->function;
}

c_proto const OSSL_PROVIDER * EVP_MAC_get0_provider(const EVP_MAC * mac);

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

c_struct evp_mac_st {
  OSSL_PROVIDER * prov;
  int name_id;
  int no_store;
  char * type_name;
  const char * description;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_mac_newctx_fn * newctx;
  OSSL_FUNC_mac_dupctx_fn * dupctx;
  OSSL_FUNC_mac_freectx_fn * freectx;
  OSSL_FUNC_mac_init_fn * init;
  OSSL_FUNC_mac_update_fn * update;
  OSSL_FUNC_mac_final_fn * final;
  OSSL_FUNC_mac_gettable_params_fn * gettable_params;
  OSSL_FUNC_mac_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_mac_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_mac_get_params_fn * get_params;
  OSSL_FUNC_mac_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_mac_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_mac_init_skey_fn * init_skey;
};

c_enum { EVP_MAC_STATE_NEW = 0, EVP_MAC_STATE_INITIALISED, EVP_MAC_STATE_UPDATED, EVP_MAC_STATE_FINALISED };

c_struct evp_mac_ctx_st {
  EVP_MAC * meth;
  void * algctx;
  unsigned int state;
};

c_proto void * evp_generic_fetch(OSSL_LIB_CTX * ctx, int operation_id, const char * name, const char * properties, void * (*new_method)(int, const OSSL_ALGORITHM *, OSSL_PROVIDER *, int), int (*up_ref_method)(void *), void (*free_method)(void *));

c_proto void * evp_generic_fetch_from_prov(OSSL_PROVIDER * prov, int operation_id, const char * name, const char * properties, void * (*new_method)(int, const OSSL_ALGORITHM *, OSSL_PROVIDER *, int), int (*up_ref_method)(void *), void (*free_method)(void *));

c_proto void evp_generic_do_all(OSSL_LIB_CTX * libctx, int operation_id, void (*user_fn)(void *, void *), void * user_arg, void * (*new_method)(int, const OSSL_ALGORITHM *, OSSL_PROVIDER *, int), int (*up_ref_method)(void *), void (*free_method)(void *));

c_struct EVP_MAC_do_all_provided_thunk {
  void (*fn)(EVP_MAC *, void *);
  void * arg;
};

c_pp "__attribute__((unused))"
c_fn static inline void EVP_MAC_do_all_provided_thunk(void * method, void * arg) {
  struct EVP_MAC_do_all_provided_thunk * t = arg;
  (*t->fn)((EVP_MAC *)method, t->arg);
}

c_fn static int evp_mac_up_ref(void * vmac) {
  EVP_MAC * mac = vmac;
  int ref = 0;
  return CRYPTO_UP_REF(&mac->refcnt, &ref);
}

c_fn static void evp_mac_free(void * vmac) {
  EVP_MAC * mac = vmac;
  int ref = 0;
  if (mac == ((void *)0))
    return;
  CRYPTO_DOWN_REF(&mac->refcnt, &ref);
  if (ref > 0)
    return;
  CRYPTO_free(mac->type_name, "crypto/evp/mac_meth.c", 38);
  ossl_provider_free(mac->prov);
  CRYPTO_FREE_REF(&mac->refcnt);
  CRYPTO_free(mac, "crypto/evp/mac_meth.c", 41);
}

c_fn static void * evp_mac_new(void) {
  EVP_MAC * mac = ((void *)0);
  if ((mac = CRYPTO_zalloc((sizeof((*mac))), "crypto/evp/mac_meth.c", 48)) == ((void *)0) || !CRYPTO_NEW_REF(&mac->refcnt, 1)) {
    evp_mac_free(mac);
    return ((void *)0);
  }
  return mac;
}

c_fn static void * evp_mac_from_algorithm(int name_id, const OSSL_ALGORITHM * algodef, OSSL_PROVIDER * prov, int no_store) {
  const OSSL_DISPATCH * fns = algodef->implementation;
  EVP_MAC * mac = ((void *)0);
  int fnmaccnt = 0;
  int fnctxcnt = 0;
  int mac_init_found = 0;
  if ((mac = evp_mac_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/mac_meth.c", 65, __func__), ERR_set_error)((6), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  mac->name_id = name_id;
  mac->no_store = no_store;
  if ((mac->type_name = ossl_algorithm_get1_first_name(algodef)) == ((void *)0))
    goto err;
  mac->description = algodef->algorithm_description;
  for (; fns->function_id != 0; fns++) {
    switch (fns->function_id) {
    case 1:
      if (mac->newctx != ((void *)0))
        break;
    mac->newctx = OSSL_FUNC_mac_newctx(fns);
    fnctxcnt++;
    break;
    case 2:
      if (mac->dupctx != ((void *)0))
        break;
    mac->dupctx = OSSL_FUNC_mac_dupctx(fns);
    break;
    case 3:
      if (mac->freectx != ((void *)0))
        break;
    mac->freectx = OSSL_FUNC_mac_freectx(fns);
    fnctxcnt++;
    break;
    case 4:
      if (mac->init != ((void *)0))
        break;
    mac->init = OSSL_FUNC_mac_init(fns);
    mac_init_found = 1;
    break;
    case 5:
      if (mac->update != ((void *)0))
        break;
    mac->update = OSSL_FUNC_mac_update(fns);
    fnmaccnt++;
    break;
    case 6:
      if (mac->final != ((void *)0))
        break;
    mac->final = OSSL_FUNC_mac_final(fns);
    fnmaccnt++;
    break;
    case 10:
      if (mac->gettable_params != ((void *)0))
        break;
    mac->gettable_params = OSSL_FUNC_mac_gettable_params(fns);
    break;
    case 11:
      if (mac->gettable_ctx_params != ((void *)0))
        break;
    mac->gettable_ctx_params = OSSL_FUNC_mac_gettable_ctx_params(fns);
    break;
    case 12:
      if (mac->settable_ctx_params != ((void *)0))
        break;
    mac->settable_ctx_params = OSSL_FUNC_mac_settable_ctx_params(fns);
    break;
    case 7:
      if (mac->get_params != ((void *)0))
        break;
    mac->get_params = OSSL_FUNC_mac_get_params(fns);
    break;
    case 8:
      if (mac->get_ctx_params != ((void *)0))
        break;
    mac->get_ctx_params = OSSL_FUNC_mac_get_ctx_params(fns);
    break;
    case 9:
      if (mac->set_ctx_params != ((void *)0))
        break;
    mac->set_ctx_params = OSSL_FUNC_mac_set_ctx_params(fns);
    break;
    case 13:
      if (mac->init_skey != ((void *)0))
        break;
    mac->init_skey = OSSL_FUNC_mac_init_skey(fns);
    mac_init_found = 1;
    break;
    }
  }
  fnmaccnt += mac_init_found;
  if (fnmaccnt != 3 || fnctxcnt != 2) {
    (ERR_new(), ERR_set_debug("crypto/evp/mac_meth.c", 159, __func__), ERR_set_error)((6), (193), ((void *)0));
    goto err;
  }
  if (prov != ((void *)0) && !ossl_provider_up_ref(prov))
    goto err;
  mac->prov = prov;
  return mac;
  err:
  evp_mac_free(mac);
  return ((void *)0);
}

c_fn EVP_MAC * EVP_MAC_fetch(OSSL_LIB_CTX * libctx, const char * algorithm, const char * properties) {
  return evp_generic_fetch(libctx, 3, algorithm, properties, evp_mac_from_algorithm, evp_mac_up_ref, evp_mac_free);
}

c_fn int EVP_MAC_up_ref(EVP_MAC * mac) {
  if (mac->no_store != 0)
    return evp_mac_up_ref(mac);
  return 1;
}

c_fn void EVP_MAC_free(EVP_MAC * mac) {
  if (mac != ((void *)0) && (mac->no_store != 0))
    evp_mac_free(mac);
}

c_fn const OSSL_PROVIDER * EVP_MAC_get0_provider(const EVP_MAC * mac) {
  return mac->prov;
}

c_fn const OSSL_PARAM * EVP_MAC_gettable_params(const EVP_MAC * mac) {
  if (mac->gettable_params == ((void *)0))
    return ((void *)0);
  return mac->gettable_params(ossl_provider_ctx(EVP_MAC_get0_provider(mac)));
}

c_fn const OSSL_PARAM * EVP_MAC_gettable_ctx_params(const EVP_MAC * mac) {
  void * alg;
  if (mac->gettable_ctx_params == ((void *)0))
    return ((void *)0);
  alg = ossl_provider_ctx(EVP_MAC_get0_provider(mac));
  return mac->gettable_ctx_params(((void *)0), alg);
}

c_fn const OSSL_PARAM * EVP_MAC_settable_ctx_params(const EVP_MAC * mac) {
  void * alg;
  if (mac->settable_ctx_params == ((void *)0))
    return ((void *)0);
  alg = ossl_provider_ctx(EVP_MAC_get0_provider(mac));
  return mac->settable_ctx_params(((void *)0), alg);
}

c_fn const OSSL_PARAM * EVP_MAC_CTX_gettable_params(EVP_MAC_CTX * ctx) {
  void * alg;
  if (ctx->meth->gettable_ctx_params == ((void *)0))
    return ((void *)0);
  alg = ossl_provider_ctx(EVP_MAC_get0_provider(ctx->meth));
  return ctx->meth->gettable_ctx_params(ctx->algctx, alg);
}

c_fn const OSSL_PARAM * EVP_MAC_CTX_settable_params(EVP_MAC_CTX * ctx) {
  void * alg;
  if (ctx->meth->settable_ctx_params == ((void *)0))
    return ((void *)0);
  alg = ossl_provider_ctx(EVP_MAC_get0_provider(ctx->meth));
  return ctx->meth->settable_ctx_params(ctx->algctx, alg);
}

c_fn void EVP_MAC_do_all_provided(OSSL_LIB_CTX * libctx, void (*fn)(EVP_MAC *, void *), void * arg) {
  struct EVP_MAC_do_all_provided_thunk t;
  t.fn = fn;
  t.arg = arg;
  evp_generic_do_all(libctx, 3, EVP_MAC_do_all_provided_thunk, &t, evp_mac_from_algorithm, evp_mac_up_ref, evp_mac_free);
}

c_fn EVP_MAC * evp_mac_fetch_from_prov(OSSL_PROVIDER * prov, const char * algorithm, const char * properties) {
  return evp_generic_fetch_from_prov(prov, 3, algorithm, properties, evp_mac_from_algorithm, evp_mac_up_ref, evp_mac_free);
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.MacMeth
