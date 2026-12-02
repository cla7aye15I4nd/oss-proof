import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.KdfMeth

open C99

c_tu_begin sourceTU "crypto/evp/kdf_meth.c"


c_typedef unsigned long size_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct evp_kdf_st;

c_typedef struct evp_kdf_st EVP_KDF;

c_fwd struct evp_kdf_ctx_st;

c_typedef struct evp_kdf_ctx_st EVP_KDF_CTX;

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

c_typedef_fn void * OSSL_FUNC_skeymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_kdf_newctx_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_kdf_newctx_fn * OSSL_FUNC_kdf_newctx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_kdf_newctx_fn *)opf->function;
}

c_typedef_fn void * OSSL_FUNC_kdf_dupctx_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_kdf_dupctx_fn * OSSL_FUNC_kdf_dupctx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_kdf_dupctx_fn *)opf->function;
}

c_typedef_fn void OSSL_FUNC_kdf_freectx_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_kdf_freectx_fn * OSSL_FUNC_kdf_freectx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_kdf_freectx_fn *)opf->function;
}

c_typedef_fn void OSSL_FUNC_kdf_reset_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_kdf_reset_fn * OSSL_FUNC_kdf_reset(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_kdf_reset_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_kdf_derive_fn(void *, unsigned char *, size_t, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_kdf_derive_fn * OSSL_FUNC_kdf_derive(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_kdf_derive_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kdf_gettable_params_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_kdf_gettable_params_fn * OSSL_FUNC_kdf_gettable_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_kdf_gettable_params_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kdf_gettable_ctx_params_fn(void *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_kdf_gettable_ctx_params_fn * OSSL_FUNC_kdf_gettable_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_kdf_gettable_ctx_params_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kdf_settable_ctx_params_fn(void *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_kdf_settable_ctx_params_fn * OSSL_FUNC_kdf_settable_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_kdf_settable_ctx_params_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_kdf_get_params_fn(OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_kdf_get_params_fn * OSSL_FUNC_kdf_get_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_kdf_get_params_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_kdf_get_ctx_params_fn(void *, OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_kdf_get_ctx_params_fn * OSSL_FUNC_kdf_get_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_kdf_get_ctx_params_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_kdf_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_kdf_set_ctx_params_fn * OSSL_FUNC_kdf_set_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_kdf_set_ctx_params_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_kdf_set_skey_fn(void *, void *, const char *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_kdf_set_skey_fn * OSSL_FUNC_kdf_set_skey(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_kdf_set_skey_fn *)opf->function;
}

c_typedef_fn void * OSSL_FUNC_kdf_derive_skey_fn(void *, const char *, void *, OSSL_FUNC_skeymgmt_import_fn *, size_t, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_kdf_derive_skey_fn * OSSL_FUNC_kdf_derive_skey(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_kdf_derive_skey_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_kdf_derive_multi_fn(void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_kdf_derive_multi_fn * OSSL_FUNC_kdf_derive_multi(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_kdf_derive_multi_fn *)opf->function;
}

c_typedef_fn void * OSSL_FUNC_kdf_get_skey_fn(void *, const char *, void *, OSSL_FUNC_skeymgmt_import_fn *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_kdf_get_skey_fn * OSSL_FUNC_kdf_get_skey(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_kdf_get_skey_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_kdf_get_iv_fn(void *, const char *, const unsigned char * *, size_t *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_kdf_get_iv_fn * OSSL_FUNC_kdf_get_iv(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_kdf_get_iv_fn *)opf->function;
}

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto const OSSL_PROVIDER * EVP_KDF_get0_provider(const EVP_KDF * kdf);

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

c_struct evp_kdf_st {
  OSSL_PROVIDER * prov;
  int name_id;
  int no_store;
  char * type_name;
  const char * description;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_kdf_newctx_fn * newctx;
  OSSL_FUNC_kdf_dupctx_fn * dupctx;
  OSSL_FUNC_kdf_freectx_fn * freectx;
  OSSL_FUNC_kdf_reset_fn * reset;
  OSSL_FUNC_kdf_derive_fn * derive;
  OSSL_FUNC_kdf_gettable_params_fn * gettable_params;
  OSSL_FUNC_kdf_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_kdf_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_kdf_get_params_fn * get_params;
  OSSL_FUNC_kdf_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_kdf_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_kdf_set_skey_fn * set_skey;
  OSSL_FUNC_kdf_derive_skey_fn * derive_skey;
  OSSL_FUNC_kdf_derive_multi_fn * derive_multi;
  OSSL_FUNC_kdf_get_skey_fn * get_skey;
  OSSL_FUNC_kdf_get_iv_fn * get_iv;
};

c_struct evp_kdf_ctx_st {
  EVP_KDF * meth;
  void * algctx;
};

c_proto void * evp_generic_fetch(OSSL_LIB_CTX * ctx, int operation_id, const char * name, const char * properties, void * (*new_method)(int, const OSSL_ALGORITHM *, OSSL_PROVIDER *, int), int (*up_ref_method)(void *), void (*free_method)(void *));

c_proto void evp_generic_do_all(OSSL_LIB_CTX * libctx, int operation_id, void (*user_fn)(void *, void *), void * user_arg, void * (*new_method)(int, const OSSL_ALGORITHM *, OSSL_PROVIDER *, int), int (*up_ref_method)(void *), void (*free_method)(void *));

c_struct EVP_KDF_do_all_provided_thunk {
  void (*fn)(EVP_KDF *, void *);
  void * arg;
};

c_pp "__attribute__((unused))"
c_fn static inline void EVP_KDF_do_all_provided_thunk(void * method, void * arg) {
  struct EVP_KDF_do_all_provided_thunk * t = arg;
  (*t->fn)((EVP_KDF *)method, t->arg);
}

c_fn static int evp_kdf_up_ref(void * vkdf) {
  EVP_KDF * kdf = (EVP_KDF *)vkdf;
  int ref = 0;
  return CRYPTO_UP_REF(&kdf->refcnt, &ref);
}

c_fn static void evp_kdf_free(void * vkdf) {
  EVP_KDF * kdf = (EVP_KDF *)vkdf;
  int ref = 0;
  if (kdf == ((void *)0))
    return;
  CRYPTO_DOWN_REF(&kdf->refcnt, &ref);
  if (ref > 0)
    return;
  CRYPTO_free(kdf->type_name, "crypto/evp/kdf_meth.c", 39);
  ossl_provider_free(kdf->prov);
  CRYPTO_FREE_REF(&kdf->refcnt);
  CRYPTO_free(kdf, "crypto/evp/kdf_meth.c", 42);
}

c_fn static void * evp_kdf_new(void) {
  EVP_KDF * kdf = ((void *)0);
  if ((kdf = CRYPTO_zalloc((sizeof((*kdf))), "crypto/evp/kdf_meth.c", 49)) == ((void *)0) || !CRYPTO_NEW_REF(&kdf->refcnt, 1)) {
    CRYPTO_free(kdf, "crypto/evp/kdf_meth.c", 51);
    return ((void *)0);
  }
  return kdf;
}

c_fn static void * evp_kdf_from_algorithm(int name_id, const OSSL_ALGORITHM * algodef, OSSL_PROVIDER * prov, int no_store) {
  const OSSL_DISPATCH * fns = algodef->implementation;
  EVP_KDF * kdf = ((void *)0);
  int fnkdfcnt = 0;
  int fnctxcnt = 0;
  if ((kdf = evp_kdf_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/kdf_meth.c", 66, __func__), ERR_set_error)((6), ((6 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  kdf->name_id = name_id;
  kdf->no_store = no_store;
  if ((kdf->type_name = ossl_algorithm_get1_first_name(algodef)) == ((void *)0))
    goto err;
  kdf->description = algodef->algorithm_description;
  for (; fns->function_id != 0; fns++) {
    switch (fns->function_id) {
    case 1:
      if (kdf->newctx != ((void *)0))
        break;
    kdf->newctx = OSSL_FUNC_kdf_newctx(fns);
    fnctxcnt++;
    break;
    case 2:
      if (kdf->dupctx != ((void *)0))
        break;
    kdf->dupctx = OSSL_FUNC_kdf_dupctx(fns);
    break;
    case 3:
      if (kdf->freectx != ((void *)0))
        break;
    kdf->freectx = OSSL_FUNC_kdf_freectx(fns);
    fnctxcnt++;
    break;
    case 4:
      if (kdf->reset != ((void *)0))
        break;
    kdf->reset = OSSL_FUNC_kdf_reset(fns);
    break;
    case 5:
      if (kdf->derive != ((void *)0))
        break;
    kdf->derive = OSSL_FUNC_kdf_derive(fns);
    fnkdfcnt++;
    break;
    case 6:
      if (kdf->gettable_params != ((void *)0))
        break;
    kdf->gettable_params = OSSL_FUNC_kdf_gettable_params(fns);
    break;
    case 7:
      if (kdf->gettable_ctx_params != ((void *)0))
        break;
    kdf->gettable_ctx_params = OSSL_FUNC_kdf_gettable_ctx_params(fns);
    break;
    case 8:
      if (kdf->settable_ctx_params != ((void *)0))
        break;
    kdf->settable_ctx_params = OSSL_FUNC_kdf_settable_ctx_params(fns);
    break;
    case 9:
      if (kdf->get_params != ((void *)0))
        break;
    kdf->get_params = OSSL_FUNC_kdf_get_params(fns);
    break;
    case 10:
      if (kdf->get_ctx_params != ((void *)0))
        break;
    kdf->get_ctx_params = OSSL_FUNC_kdf_get_ctx_params(fns);
    break;
    case 11:
      if (kdf->set_ctx_params != ((void *)0))
        break;
    kdf->set_ctx_params = OSSL_FUNC_kdf_set_ctx_params(fns);
    break;
    case 12:
      if (kdf->set_skey != ((void *)0))
        break;
    kdf->set_skey = OSSL_FUNC_kdf_set_skey(fns);
    break;
    case 13:
      if (kdf->derive_skey != ((void *)0))
        break;
    kdf->derive_skey = OSSL_FUNC_kdf_derive_skey(fns);
    break;
    case 14:
      if (kdf->derive_multi != ((void *)0))
        break;
    kdf->derive_multi = OSSL_FUNC_kdf_derive_multi(fns);
    break;
    case 15:
      if (kdf->get_skey != ((void *)0))
        break;
    kdf->get_skey = OSSL_FUNC_kdf_get_skey(fns);
    break;
    case 16:
      if (kdf->get_iv != ((void *)0))
        break;
    kdf->get_iv = OSSL_FUNC_kdf_get_iv(fns);
    break;
    }
  }
  if (fnkdfcnt != 1 || fnctxcnt != 2) {
    (ERR_new(), ERR_set_debug("crypto/evp/kdf_meth.c", 170, __func__), ERR_set_error)((6), (193), ((void *)0));
    goto err;
  }
  if (prov != ((void *)0) && !ossl_provider_up_ref(prov))
    goto err;
  kdf->prov = prov;
  return kdf;
  err:
  evp_kdf_free(kdf);
  return ((void *)0);
}

c_fn EVP_KDF * EVP_KDF_fetch(OSSL_LIB_CTX * libctx, const char * algorithm, const char * properties) {
  return evp_generic_fetch(libctx, 4, algorithm, properties, evp_kdf_from_algorithm, evp_kdf_up_ref, evp_kdf_free);
}

c_fn int EVP_KDF_up_ref(EVP_KDF * kdf) {
  if (kdf->no_store != 0)
    return evp_kdf_up_ref(kdf);
  return 1;
}

c_fn void EVP_KDF_free(EVP_KDF * kdf) {
  if (kdf != ((void *)0) && (kdf->no_store != 0))
    evp_kdf_free(kdf);
}

c_fn const OSSL_PARAM * EVP_KDF_gettable_params(const EVP_KDF * kdf) {
  if (kdf->gettable_params == ((void *)0))
    return ((void *)0);
  return kdf->gettable_params(ossl_provider_ctx(EVP_KDF_get0_provider(kdf)));
}

c_fn const OSSL_PARAM * EVP_KDF_gettable_ctx_params(const EVP_KDF * kdf) {
  void * alg;
  if (kdf->gettable_ctx_params == ((void *)0))
    return ((void *)0);
  alg = ossl_provider_ctx(EVP_KDF_get0_provider(kdf));
  return kdf->gettable_ctx_params(((void *)0), alg);
}

c_fn const OSSL_PARAM * EVP_KDF_settable_ctx_params(const EVP_KDF * kdf) {
  void * alg;
  if (kdf->settable_ctx_params == ((void *)0))
    return ((void *)0);
  alg = ossl_provider_ctx(EVP_KDF_get0_provider(kdf));
  return kdf->settable_ctx_params(((void *)0), alg);
}

c_fn const OSSL_PARAM * EVP_KDF_CTX_gettable_params(EVP_KDF_CTX * ctx) {
  void * alg;
  if (ctx->meth->gettable_ctx_params == ((void *)0))
    return ((void *)0);
  alg = ossl_provider_ctx(EVP_KDF_get0_provider(ctx->meth));
  return ctx->meth->gettable_ctx_params(ctx->algctx, alg);
}

c_fn const OSSL_PARAM * EVP_KDF_CTX_settable_params(EVP_KDF_CTX * ctx) {
  void * alg;
  if (ctx->meth->settable_ctx_params == ((void *)0))
    return ((void *)0);
  alg = ossl_provider_ctx(EVP_KDF_get0_provider(ctx->meth));
  return ctx->meth->settable_ctx_params(ctx->algctx, alg);
}

c_fn void EVP_KDF_do_all_provided(OSSL_LIB_CTX * libctx, void (*fn)(EVP_KDF *, void *), void * arg) {
  struct EVP_KDF_do_all_provided_thunk t;
  t.fn = fn;
  t.arg = arg;
  evp_generic_do_all(libctx, 4, EVP_KDF_do_all_provided_thunk, &t, evp_kdf_from_algorithm, evp_kdf_up_ref, evp_kdf_free);
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.KdfMeth
