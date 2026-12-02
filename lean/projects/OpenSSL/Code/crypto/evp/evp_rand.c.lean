import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.EvpRand

open C99

c_tu_begin sourceTU "crypto/evp/evp_rand.c"


c_typedef unsigned long size_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct evp_rand_st;

c_typedef struct evp_rand_st EVP_RAND;

c_fwd struct evp_rand_ctx_st;

c_typedef struct evp_rand_ctx_st EVP_RAND_CTX;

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

c_typedef void CRYPTO_RWLOCK;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto OSSL_PARAM OSSL_PARAM_construct_int(const char * key, int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_uint(const char * key, unsigned int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_size_t(const char * key, size_t * buf);

c_typedef_fn void * OSSL_FUNC_rand_newctx_fn(void *, void *, const OSSL_DISPATCH *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rand_newctx_fn * OSSL_FUNC_rand_newctx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rand_newctx_fn *)opf->function;
}

c_typedef_fn void OSSL_FUNC_rand_freectx_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rand_freectx_fn * OSSL_FUNC_rand_freectx(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rand_freectx_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_rand_instantiate_fn(void *, unsigned int, int, const unsigned char *, size_t, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rand_instantiate_fn * OSSL_FUNC_rand_instantiate(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rand_instantiate_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_rand_uninstantiate_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rand_uninstantiate_fn * OSSL_FUNC_rand_uninstantiate(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rand_uninstantiate_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_rand_generate_fn(void *, unsigned char *, size_t, unsigned int, int, const unsigned char *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rand_generate_fn * OSSL_FUNC_rand_generate(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rand_generate_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_rand_reseed_fn(void *, int, const unsigned char *, size_t, const unsigned char *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rand_reseed_fn * OSSL_FUNC_rand_reseed(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rand_reseed_fn *)opf->function;
}

c_typedef_fn size_t OSSL_FUNC_rand_nonce_fn(void *, unsigned char *, unsigned int, size_t, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rand_nonce_fn * OSSL_FUNC_rand_nonce(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rand_nonce_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_rand_enable_locking_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rand_enable_locking_fn * OSSL_FUNC_rand_enable_locking(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rand_enable_locking_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_rand_lock_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rand_lock_fn * OSSL_FUNC_rand_lock(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rand_lock_fn *)opf->function;
}

c_typedef_fn void OSSL_FUNC_rand_unlock_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rand_unlock_fn * OSSL_FUNC_rand_unlock(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rand_unlock_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_rand_gettable_params_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rand_gettable_params_fn * OSSL_FUNC_rand_gettable_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rand_gettable_params_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_rand_gettable_ctx_params_fn(void *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rand_gettable_ctx_params_fn * OSSL_FUNC_rand_gettable_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rand_gettable_ctx_params_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_rand_settable_ctx_params_fn(void *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rand_settable_ctx_params_fn * OSSL_FUNC_rand_settable_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rand_settable_ctx_params_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_rand_get_params_fn(OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rand_get_params_fn * OSSL_FUNC_rand_get_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rand_get_params_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_rand_get_ctx_params_fn(void *, OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rand_get_ctx_params_fn * OSSL_FUNC_rand_get_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rand_get_ctx_params_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_rand_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rand_set_ctx_params_fn * OSSL_FUNC_rand_set_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rand_set_ctx_params_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_rand_verify_zeroization_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rand_verify_zeroization_fn * OSSL_FUNC_rand_verify_zeroization(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rand_verify_zeroization_fn *)opf->function;
}

c_typedef_fn size_t OSSL_FUNC_rand_get_seed_fn(void *, unsigned char * *, int, size_t, size_t, int, const unsigned char *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rand_get_seed_fn * OSSL_FUNC_rand_get_seed(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rand_get_seed_fn *)opf->function;
}

c_typedef_fn void OSSL_FUNC_rand_clear_seed_fn(void *, unsigned char *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rand_clear_seed_fn * OSSL_FUNC_rand_clear_seed(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rand_clear_seed_fn *)opf->function;
}

c_proto int EVP_RAND_up_ref(EVP_RAND * rand);

c_proto void EVP_RAND_free(EVP_RAND * rand);

c_proto const OSSL_PROVIDER * EVP_RAND_get0_provider(const EVP_RAND * rand);

c_proto int EVP_RAND_CTX_up_ref(EVP_RAND_CTX * ctx);

c_proto void EVP_RAND_CTX_free(EVP_RAND_CTX * ctx);

c_proto int EVP_RAND_CTX_get_params(EVP_RAND_CTX * ctx, OSSL_PARAM * params);

c_global extern const char *const OSSL_RAND_PARAM_max_request;

c_global extern const char *const OSSL_RAND_PARAM_state;

c_global extern const char *const OSSL_RAND_PARAM_strength;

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

c_struct evp_rand_ctx_st {
  EVP_RAND * meth;
  void * algctx;
  EVP_RAND_CTX * parent;
  CRYPTO_REF_COUNT refcnt;
  CRYPTO_RWLOCK * refcnt_lock;
};

c_proto void * evp_generic_fetch(OSSL_LIB_CTX * ctx, int operation_id, const char * name, const char * properties, void * (*new_method)(int, const OSSL_ALGORITHM *, OSSL_PROVIDER *, int), int (*up_ref_method)(void *), void (*free_method)(void *));

c_proto void evp_generic_do_all(OSSL_LIB_CTX * libctx, int operation_id, void (*user_fn)(void *, void *), void * user_arg, void * (*new_method)(int, const OSSL_ALGORITHM *, OSSL_PROVIDER *, int), int (*up_ref_method)(void *), void (*free_method)(void *));

c_proto int evp_is_a(OSSL_PROVIDER * prov, int number, const char * legacy_name, const char * name);

c_proto int evp_names_do_all(OSSL_PROVIDER * prov, int number, void (*fn)(const char *, void *), void * data);

c_struct EVP_RAND_do_all_provided_thunk {
  void (*fn)(EVP_RAND *, void *);
  void * arg;
};

c_pp "__attribute__((unused))"
c_fn static inline void EVP_RAND_do_all_provided_thunk(void * method, void * arg) {
  struct EVP_RAND_do_all_provided_thunk * t = arg;
  (*t->fn)((EVP_RAND *)method, t->arg);
}

c_struct evp_rand_st {
  OSSL_PROVIDER * prov;
  int name_id;
  int no_store;
  char * type_name;
  const char * description;
  CRYPTO_REF_COUNT refcnt;
  const OSSL_DISPATCH * dispatch;
  OSSL_FUNC_rand_newctx_fn * newctx;
  OSSL_FUNC_rand_freectx_fn * freectx;
  OSSL_FUNC_rand_instantiate_fn * instantiate;
  OSSL_FUNC_rand_uninstantiate_fn * uninstantiate;
  OSSL_FUNC_rand_generate_fn * generate;
  OSSL_FUNC_rand_reseed_fn * reseed;
  OSSL_FUNC_rand_nonce_fn * nonce;
  OSSL_FUNC_rand_enable_locking_fn * enable_locking;
  OSSL_FUNC_rand_lock_fn * lock;
  OSSL_FUNC_rand_unlock_fn * unlock;
  OSSL_FUNC_rand_gettable_params_fn * gettable_params;
  OSSL_FUNC_rand_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_rand_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_rand_get_params_fn * get_params;
  OSSL_FUNC_rand_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_rand_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_rand_verify_zeroization_fn * verify_zeroization;
  OSSL_FUNC_rand_get_seed_fn * get_seed;
  OSSL_FUNC_rand_clear_seed_fn * clear_seed;
};

c_fn static int evp_rand_up_ref(void * vrand) {
  EVP_RAND * rand = (EVP_RAND *)vrand;
  int ref = 0;
  if (rand != ((void *)0))
    return CRYPTO_UP_REF(&rand->refcnt, &ref);
  return 1;
}

c_fn static void evp_rand_free(void * vrand) {
  EVP_RAND * rand = (EVP_RAND *)vrand;
  int ref = 0;
  if (rand == ((void *)0))
    return;
  CRYPTO_DOWN_REF(&rand->refcnt, &ref);
  if (ref > 0)
    return;
  CRYPTO_free(rand->type_name, "crypto/evp/evp_rand.c", 74);
  ossl_provider_free(rand->prov);
  CRYPTO_FREE_REF(&rand->refcnt);
  CRYPTO_free(rand, "crypto/evp/evp_rand.c", 77);
}

c_fn static void * evp_rand_new(void) {
  EVP_RAND * rand = CRYPTO_zalloc((sizeof((*rand))), "crypto/evp/evp_rand.c", 82);
  if (rand == ((void *)0))
    return ((void *)0);
  if (!CRYPTO_NEW_REF(&rand->refcnt, 1)) {
    CRYPTO_free(rand, "crypto/evp/evp_rand.c", 88);
    return ((void *)0);
  }
  return rand;
}

c_fn int EVP_RAND_enable_locking(EVP_RAND_CTX * rand) {
  if (rand->meth->enable_locking != ((void *)0))
    return rand->meth->enable_locking(rand->algctx);
  (ERR_new(), ERR_set_debug("crypto/evp/evp_rand.c", 99, __func__), ERR_set_error)((6), (213), ((void *)0));
  return 0;
}

c_fn static int evp_rand_lock(EVP_RAND_CTX * rand) {
  if (rand->meth->lock != ((void *)0))
    return rand->meth->lock(rand->algctx);
  return 1;
}

c_fn static void evp_rand_unlock(EVP_RAND_CTX * rand) {
  if (rand->meth->unlock != ((void *)0))
    rand->meth->unlock(rand->algctx);
}

c_fn static void * evp_rand_from_algorithm(int name_id, const OSSL_ALGORITHM * algodef, OSSL_PROVIDER * prov, int no_store) {
  const OSSL_DISPATCH * fns = algodef->implementation;
  EVP_RAND * rand = ((void *)0);
  int fnrandcnt = 0;
  int fnctxcnt = 0;
  int fnlockcnt = 0;
  int fnenablelockcnt = 0;
  if ((rand = evp_rand_new()) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_rand.c", 130, __func__), ERR_set_error)((6), ((6 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  rand->name_id = name_id;
  rand->no_store = no_store;
  if ((rand->type_name = ossl_algorithm_get1_first_name(algodef)) == ((void *)0)) {
    evp_rand_free(rand);
    return ((void *)0);
  }
  rand->description = algodef->algorithm_description;
  rand->dispatch = fns;
  for (; fns->function_id != 0; fns++) {
    switch (fns->function_id) {
    case 1:
      if (rand->newctx != ((void *)0))
        break;
    rand->newctx = OSSL_FUNC_rand_newctx(fns);
    fnctxcnt++;
    break;
    case 2:
      if (rand->freectx != ((void *)0))
        break;
    rand->freectx = OSSL_FUNC_rand_freectx(fns);
    fnctxcnt++;
    break;
    case 3:
      if (rand->instantiate != ((void *)0))
        break;
    rand->instantiate = OSSL_FUNC_rand_instantiate(fns);
    fnrandcnt++;
    break;
    case 4:
      if (rand->uninstantiate != ((void *)0))
        break;
    rand->uninstantiate = OSSL_FUNC_rand_uninstantiate(fns);
    fnrandcnt++;
    break;
    case 5:
      if (rand->generate != ((void *)0))
        break;
    rand->generate = OSSL_FUNC_rand_generate(fns);
    fnrandcnt++;
    break;
    case 6:
      if (rand->reseed != ((void *)0))
        break;
    rand->reseed = OSSL_FUNC_rand_reseed(fns);
    break;
    case 7:
      if (rand->nonce != ((void *)0))
        break;
    rand->nonce = OSSL_FUNC_rand_nonce(fns);
    break;
    case 8:
      if (rand->enable_locking != ((void *)0))
        break;
    rand->enable_locking = OSSL_FUNC_rand_enable_locking(fns);
    fnenablelockcnt++;
    break;
    case 9:
      if (rand->lock != ((void *)0))
        break;
    rand->lock = OSSL_FUNC_rand_lock(fns);
    fnlockcnt++;
    break;
    case 10:
      if (rand->unlock != ((void *)0))
        break;
    rand->unlock = OSSL_FUNC_rand_unlock(fns);
    fnlockcnt++;
    break;
    case 11:
      if (rand->gettable_params != ((void *)0))
        break;
    rand->gettable_params = OSSL_FUNC_rand_gettable_params(fns);
    break;
    case 12:
      if (rand->gettable_ctx_params != ((void *)0))
        break;
    rand->gettable_ctx_params = OSSL_FUNC_rand_gettable_ctx_params(fns);
    break;
    case 13:
      if (rand->settable_ctx_params != ((void *)0))
        break;
    rand->settable_ctx_params = OSSL_FUNC_rand_settable_ctx_params(fns);
    break;
    case 14:
      if (rand->get_params != ((void *)0))
        break;
    rand->get_params = OSSL_FUNC_rand_get_params(fns);
    break;
    case 15:
      if (rand->get_ctx_params != ((void *)0))
        break;
    rand->get_ctx_params = OSSL_FUNC_rand_get_ctx_params(fns);
    fnctxcnt++;
    break;
    case 16:
      if (rand->set_ctx_params != ((void *)0))
        break;
    rand->set_ctx_params = OSSL_FUNC_rand_set_ctx_params(fns);
    break;
    case 17:
      if (rand->verify_zeroization != ((void *)0))
        break;
    rand->verify_zeroization = OSSL_FUNC_rand_verify_zeroization(fns);
    break;
    case 18:
      if (rand->get_seed != ((void *)0))
        break;
    rand->get_seed = OSSL_FUNC_rand_get_seed(fns);
    break;
    case 19:
      if (rand->clear_seed != ((void *)0))
        break;
    rand->clear_seed = OSSL_FUNC_rand_clear_seed(fns);
    break;
    }
  }
  if (fnrandcnt != 3 || fnctxcnt != 3 || (fnenablelockcnt != 0 && fnenablelockcnt != 1) || (fnlockcnt != 0 && fnlockcnt != 2)) {
    evp_rand_free(rand);
    (ERR_new(), ERR_set_debug("crypto/evp/evp_rand.c", 270, __func__), ERR_set_error)((6), (193), ((void *)0));
    return ((void *)0);
  }
  if (prov != ((void *)0) && !ossl_provider_up_ref(prov)) {
    evp_rand_free(rand);
    (ERR_new(), ERR_set_debug("crypto/evp/evp_rand.c", 276, __func__), ERR_set_error)((6), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  rand->prov = prov;
  return rand;
}

c_fn EVP_RAND * EVP_RAND_fetch(OSSL_LIB_CTX * libctx, const char * algorithm, const char * properties) {
  return evp_generic_fetch(libctx, 5, algorithm, properties, evp_rand_from_algorithm, evp_rand_up_ref, evp_rand_free);
}

c_fn int EVP_RAND_up_ref(EVP_RAND * rand) {
  if (rand->no_store != 0)
    return evp_rand_up_ref(rand);
  return 1;
}

c_fn void EVP_RAND_free(EVP_RAND * rand) {
  if (rand != ((void *)0) && (rand->no_store != 0))
    evp_rand_free(rand);
}

c_fn int evp_rand_get_number(const EVP_RAND * rand) {
  return rand->name_id;
}

c_fn const char * EVP_RAND_get0_name(const EVP_RAND * rand) {
  return rand->type_name;
}

c_fn const char * EVP_RAND_get0_description(const EVP_RAND * rand) {
  return rand->description;
}

c_fn int EVP_RAND_is_a(const EVP_RAND * rand, const char * name) {
  return rand != ((void *)0) && evp_is_a(rand->prov, rand->name_id, ((void *)0), name);
}

c_fn const OSSL_PROVIDER * EVP_RAND_get0_provider(const EVP_RAND * rand) {
  return rand->prov;
}

c_fn int EVP_RAND_get_params(EVP_RAND * rand, OSSL_PARAM * params) {
  if (rand->get_params != ((void *)0))
    return rand->get_params(params);
  return 1;
}

c_fn int EVP_RAND_CTX_up_ref(EVP_RAND_CTX * ctx) {
  int ref = 0;
  return CRYPTO_UP_REF(&ctx->refcnt, &ref);
}

c_fn EVP_RAND_CTX * EVP_RAND_CTX_new(EVP_RAND * rand, EVP_RAND_CTX * parent) {
  EVP_RAND_CTX * ctx;
  void * parent_ctx = ((void *)0);
  const OSSL_DISPATCH * parent_dispatch = ((void *)0);
  if (rand == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_rand.c", 359, __func__), ERR_set_error)((6), (218), ((void *)0));
    return ((void *)0);
  }
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "crypto/evp/evp_rand.c", 363);
  if (ctx == ((void *)0))
    return ((void *)0);
  if (!CRYPTO_NEW_REF(&ctx->refcnt, 1)) {
    CRYPTO_free(ctx, "crypto/evp/evp_rand.c", 367);
    return ((void *)0);
  }
  if (parent != ((void *)0)) {
    if (!EVP_RAND_CTX_up_ref(parent)) {
      (ERR_new(), ERR_set_debug("crypto/evp/evp_rand.c", 372, __func__), ERR_set_error)((6), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      CRYPTO_FREE_REF(&ctx->refcnt);
      CRYPTO_free(ctx, "crypto/evp/evp_rand.c", 374);
      return ((void *)0);
    }
    parent_ctx = parent->algctx;
    parent_dispatch = parent->meth->dispatch;
  }
  if ((ctx->algctx = rand->newctx(ossl_provider_ctx(rand->prov), parent_ctx, parent_dispatch)) == ((void *)0) || !EVP_RAND_up_ref(rand)) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_rand.c", 384, __func__), ERR_set_error)((6), ((6 | (2 << 18L))), ((void *)0));
    rand->freectx(ctx->algctx);
    CRYPTO_FREE_REF(&ctx->refcnt);
    CRYPTO_free(ctx, "crypto/evp/evp_rand.c", 387);
    EVP_RAND_CTX_free(parent);
    return ((void *)0);
  }
  ctx->meth = rand;
  ctx->parent = parent;
  return ctx;
}

c_fn void EVP_RAND_CTX_free(EVP_RAND_CTX * ctx) {
  int ref = 0;
  EVP_RAND_CTX * parent;
  if (ctx == ((void *)0))
    return;
  CRYPTO_DOWN_REF(&ctx->refcnt, &ref);
  if (ref > 0)
    return;
  parent = ctx->parent;
  ctx->meth->freectx(ctx->algctx);
  ctx->algctx = ((void *)0);
  EVP_RAND_free(ctx->meth);
  CRYPTO_FREE_REF(&ctx->refcnt);
  CRYPTO_free(ctx, "crypto/evp/evp_rand.c", 412);
  EVP_RAND_CTX_free(parent);
}

c_fn EVP_RAND * EVP_RAND_CTX_get0_rand(EVP_RAND_CTX * ctx) {
  return ctx->meth;
}

c_fn static int evp_rand_get_ctx_params_locked(EVP_RAND_CTX * ctx, OSSL_PARAM * params) {
  return ctx->meth->get_ctx_params(ctx->algctx, params);
}

c_fn int EVP_RAND_CTX_get_params(EVP_RAND_CTX * ctx, OSSL_PARAM * params) {
  int res;
  if (!evp_rand_lock(ctx))
    return 0;
  res = evp_rand_get_ctx_params_locked(ctx, params);
  evp_rand_unlock(ctx);
  return res;
}

c_fn static int evp_rand_set_ctx_params_locked(EVP_RAND_CTX * ctx, const OSSL_PARAM * params) {
  if (ctx->meth->set_ctx_params != ((void *)0))
    return ctx->meth->set_ctx_params(ctx->algctx, params);
  return 1;
}

c_fn int EVP_RAND_CTX_set_params(EVP_RAND_CTX * ctx, const OSSL_PARAM * params) {
  int res;
  if (!evp_rand_lock(ctx))
    return 0;
  res = evp_rand_set_ctx_params_locked(ctx, params);
  evp_rand_unlock(ctx);
  return res;
}

c_fn const OSSL_PARAM * EVP_RAND_gettable_params(const EVP_RAND * rand) {
  if (rand->gettable_params == ((void *)0))
    return ((void *)0);
  return rand->gettable_params(ossl_provider_ctx(EVP_RAND_get0_provider(rand)));
}

c_fn const OSSL_PARAM * EVP_RAND_gettable_ctx_params(const EVP_RAND * rand) {
  void * provctx;
  if (rand->gettable_ctx_params == ((void *)0))
    return ((void *)0);
  provctx = ossl_provider_ctx(EVP_RAND_get0_provider(rand));
  return rand->gettable_ctx_params(((void *)0), provctx);
}

c_fn const OSSL_PARAM * EVP_RAND_settable_ctx_params(const EVP_RAND * rand) {
  void * provctx;
  if (rand->settable_ctx_params == ((void *)0))
    return ((void *)0);
  provctx = ossl_provider_ctx(EVP_RAND_get0_provider(rand));
  return rand->settable_ctx_params(((void *)0), provctx);
}

c_fn const OSSL_PARAM * EVP_RAND_CTX_gettable_params(EVP_RAND_CTX * ctx) {
  void * provctx;
  if (ctx->meth->gettable_ctx_params == ((void *)0))
    return ((void *)0);
  provctx = ossl_provider_ctx(EVP_RAND_get0_provider(ctx->meth));
  return ctx->meth->gettable_ctx_params(ctx->algctx, provctx);
}

c_fn const OSSL_PARAM * EVP_RAND_CTX_settable_params(EVP_RAND_CTX * ctx) {
  void * provctx;
  if (ctx->meth->settable_ctx_params == ((void *)0))
    return ((void *)0);
  provctx = ossl_provider_ctx(EVP_RAND_get0_provider(ctx->meth));
  return ctx->meth->settable_ctx_params(ctx->algctx, provctx);
}

c_fn void EVP_RAND_do_all_provided(OSSL_LIB_CTX * libctx, void (*fn)(EVP_RAND *, void *), void * arg) {
  struct EVP_RAND_do_all_provided_thunk t;
  t.fn = fn;
  t.arg = arg;
  evp_generic_do_all(libctx, 5, EVP_RAND_do_all_provided_thunk, &t, evp_rand_from_algorithm, evp_rand_up_ref, evp_rand_free);
}

c_fn int EVP_RAND_names_do_all(const EVP_RAND * rand, void (*fn)(const char *, void *), void * data) {
  if (rand->prov != ((void *)0))
    return evp_names_do_all(rand->prov, rand->name_id, fn, data);
  return 1;
}

c_fn static int evp_rand_instantiate_locked(EVP_RAND_CTX * ctx, unsigned int strength, int prediction_resistance, const unsigned char * pstr, size_t pstr_len, const OSSL_PARAM * params) {
  return ctx->meth->instantiate(ctx->algctx, strength, prediction_resistance, pstr, pstr_len, params);
}

c_fn int EVP_RAND_instantiate(EVP_RAND_CTX * ctx, unsigned int strength, int prediction_resistance, const unsigned char * pstr, size_t pstr_len, const OSSL_PARAM * params) {
  int res;
  if (!evp_rand_lock(ctx))
    return 0;
  res = evp_rand_instantiate_locked(ctx, strength, prediction_resistance, pstr, pstr_len, params);
  evp_rand_unlock(ctx);
  return res;
}

c_fn static int evp_rand_uninstantiate_locked(EVP_RAND_CTX * ctx) {
  return ctx->meth->uninstantiate(ctx->algctx);
}

c_fn int EVP_RAND_uninstantiate(EVP_RAND_CTX * ctx) {
  int res;
  if (!evp_rand_lock(ctx))
    return 0;
  res = evp_rand_uninstantiate_locked(ctx);
  evp_rand_unlock(ctx);
  return res;
}

c_fn static int evp_rand_generate_locked(EVP_RAND_CTX * ctx, unsigned char * out, size_t outlen, unsigned int strength, int prediction_resistance, const unsigned char * addin, size_t addin_len) {
  size_t chunk;
  size_t max_request = 0;
  OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  params[0] = OSSL_PARAM_construct_size_t(OSSL_RAND_PARAM_max_request, &max_request);
  if (!evp_rand_get_ctx_params_locked(ctx, params) || max_request == 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_rand.c", 579, __func__), ERR_set_error)((6), (215), ((void *)0));
    return 0;
  }
  for (; outlen > 0; outlen -= chunk, out += chunk) {
    chunk = outlen > max_request ? max_request : outlen;
    if (!ctx->meth->generate(ctx->algctx, out, chunk, strength, prediction_resistance, addin, addin_len)) {
      (ERR_new(), ERR_set_debug("crypto/evp/evp_rand.c", 586, __func__), ERR_set_error)((6), (214), ((void *)0));
      return 0;
    }
    prediction_resistance = 0;
  }
  return 1;
}

c_fn int EVP_RAND_generate(EVP_RAND_CTX * ctx, unsigned char * out, size_t outlen, unsigned int strength, int prediction_resistance, const unsigned char * addin, size_t addin_len) {
  int res;
  if (!evp_rand_lock(ctx))
    return 0;
  res = evp_rand_generate_locked(ctx, out, outlen, strength, prediction_resistance, addin, addin_len);
  evp_rand_unlock(ctx);
  return res;
}

c_fn static int evp_rand_reseed_locked(EVP_RAND_CTX * ctx, int prediction_resistance, const unsigned char * ent, size_t ent_len, const unsigned char * addin, size_t addin_len) {
  if (ctx->meth->reseed != ((void *)0))
    return ctx->meth->reseed(ctx->algctx, prediction_resistance, ent, ent_len, addin, addin_len);
  return 1;
}

c_fn int EVP_RAND_reseed(EVP_RAND_CTX * ctx, int prediction_resistance, const unsigned char * ent, size_t ent_len, const unsigned char * addin, size_t addin_len) {
  int res;
  if (!evp_rand_lock(ctx))
    return 0;
  res = evp_rand_reseed_locked(ctx, prediction_resistance, ent, ent_len, addin, addin_len);
  evp_rand_unlock(ctx);
  return res;
}

c_fn static unsigned int evp_rand_strength_locked(EVP_RAND_CTX * ctx) {
  OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  unsigned int strength = 0;
  params[0] = OSSL_PARAM_construct_uint(OSSL_RAND_PARAM_strength, &strength);
  if (!evp_rand_get_ctx_params_locked(ctx, params))
    return 0;
  return strength;
}

c_fn unsigned int EVP_RAND_get_strength(EVP_RAND_CTX * ctx) {
  unsigned int res;
  if (!evp_rand_lock(ctx))
    return 0;
  res = evp_rand_strength_locked(ctx);
  evp_rand_unlock(ctx);
  return res;
}

c_fn static int evp_rand_nonce_locked(EVP_RAND_CTX * ctx, unsigned char * out, size_t outlen) {
  unsigned int str = evp_rand_strength_locked(ctx);
  if (ctx->meth->nonce != ((void *)0))
    return ctx->meth->nonce(ctx->algctx, out, str, outlen, outlen) > 0;
  return evp_rand_generate_locked(ctx, out, outlen, str, 0, ((void *)0), 0);
}

c_fn int EVP_RAND_nonce(EVP_RAND_CTX * ctx, unsigned char * out, size_t outlen) {
  int res;
  if (ctx == ((void *)0) || out == ((void *)0) || outlen == 0) {
    (ERR_new(), ERR_set_debug("crypto/evp/evp_rand.c", 673, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!evp_rand_lock(ctx))
    return 0;
  res = evp_rand_nonce_locked(ctx, out, outlen);
  evp_rand_unlock(ctx);
  return res;
}

c_fn int EVP_RAND_get_state(EVP_RAND_CTX * ctx) {
  OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  int state;
  params[0] = OSSL_PARAM_construct_int(OSSL_RAND_PARAM_state, &state);
  if (!EVP_RAND_CTX_get_params(ctx, params))
    state = 2;
  return state;
}

c_fn static int evp_rand_verify_zeroization_locked(EVP_RAND_CTX * ctx) {
  if (ctx->meth->verify_zeroization != ((void *)0))
    return ctx->meth->verify_zeroization(ctx->algctx);
  return 0;
}

c_fn int EVP_RAND_verify_zeroization(EVP_RAND_CTX * ctx) {
  int res;
  if (!evp_rand_lock(ctx))
    return 0;
  res = evp_rand_verify_zeroization_locked(ctx);
  evp_rand_unlock(ctx);
  return res;
}

c_fn int evp_rand_can_seed(EVP_RAND_CTX * ctx) {
  return ctx->meth->get_seed != ((void *)0);
}

c_fn static size_t evp_rand_get_seed_locked(EVP_RAND_CTX * ctx, unsigned char * * buffer, int entropy, size_t min_len, size_t max_len, int prediction_resistance, const unsigned char * adin, size_t adin_len) {
  if (ctx->meth->get_seed != ((void *)0))
    return ctx->meth->get_seed(ctx->algctx, buffer, entropy, min_len, max_len, prediction_resistance, adin, adin_len);
  return 0;
}

c_fn size_t evp_rand_get_seed(EVP_RAND_CTX * ctx, unsigned char * * buffer, int entropy, size_t min_len, size_t max_len, int prediction_resistance, const unsigned char * adin, size_t adin_len) {
  size_t res;
  if (!evp_rand_lock(ctx))
    return 0;
  res = evp_rand_get_seed_locked(ctx, buffer, entropy, min_len, max_len, prediction_resistance, adin, adin_len);
  evp_rand_unlock(ctx);
  return res;
}

c_fn static void evp_rand_clear_seed_locked(EVP_RAND_CTX * ctx, unsigned char * buffer, size_t b_len) {
  if (ctx->meth->clear_seed != ((void *)0))
    ctx->meth->clear_seed(ctx->algctx, buffer, b_len);
}

c_fn void evp_rand_clear_seed(EVP_RAND_CTX * ctx, unsigned char * buffer, size_t b_len) {
  if (!evp_rand_lock(ctx))
    return;
  evp_rand_clear_seed_locked(ctx, buffer, b_len);
  evp_rand_unlock(ctx);
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.EvpRand
