import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.Initthread

open C99

c_tu_begin sourceTU "crypto/initthread.c"


c_typedef unsigned long size_t;

c_typedef unsigned int pthread_key_t;

c_typedef int pthread_once_t;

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

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef void (*OSSL_thread_stop_handler_fn)(void *);

c_typedef void CRYPTO_RWLOCK;

c_proto CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_proto void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef pthread_once_t CRYPTO_ONCE;

c_typedef pthread_key_t CRYPTO_THREAD_LOCAL;

c_proto int CRYPTO_THREAD_run_once(CRYPTO_ONCE * once, void (*init)(void));

c_proto int CRYPTO_THREAD_init_local(CRYPTO_THREAD_LOCAL * key, void (*cleanup)(void *));

c_proto void * CRYPTO_THREAD_get_local(CRYPTO_THREAD_LOCAL * key);

c_proto int CRYPTO_THREAD_set_local(CRYPTO_THREAD_LOCAL * key, void * val);

c_proto int CRYPTO_THREAD_cleanup_local(CRYPTO_THREAD_LOCAL * key);

c_proto OSSL_LIB_CTX * ossl_lib_ctx_get_concrete(OSSL_LIB_CTX * ctx);

c_proto void ossl_ctx_thread_stop(OSSL_LIB_CTX * ctx);

c_proto void CRYPTO_THREAD_clean_local(void);

c_fwd struct thread_event_handler_st;

c_typedef struct thread_event_handler_st THREAD_EVENT_HANDLER;

c_struct thread_event_handler_st {
  const void * index;
  void * arg;
  OSSL_thread_stop_handler_fn handfn;
  THREAD_EVENT_HANDLER * next;
};

c_fwd struct stack_st_THREAD_EVENT_HANDLER_PTR;

c_typedef int (*sk_THREAD_EVENT_HANDLER_PTR_compfunc)(const THREAD_EVENT_HANDLER * *const *, const THREAD_EVENT_HANDLER * *const *);

c_typedef void (*sk_THREAD_EVENT_HANDLER_PTR_freefunc)(THREAD_EVENT_HANDLER * *);

c_typedef THREAD_EVENT_HANDLER * * (*sk_THREAD_EVENT_HANDLER_PTR_copyfunc)(const THREAD_EVENT_HANDLER * *);

c_fn static inline void sk_THREAD_EVENT_HANDLER_PTR_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_THREAD_EVENT_HANDLER_PTR_freefunc freefunc = (sk_THREAD_EVENT_HANDLER_PTR_freefunc)freefunc_arg;
  freefunc((THREAD_EVENT_HANDLER * *)ptr);
}

c_fn static inline void * sk_THREAD_EVENT_HANDLER_PTR_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_THREAD_EVENT_HANDLER_PTR_copyfunc copyfunc = (sk_THREAD_EVENT_HANDLER_PTR_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const THREAD_EVENT_HANDLER * *)ptr);
}

c_fn static inline int sk_THREAD_EVENT_HANDLER_PTR_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const THREAD_EVENT_HANDLER * *const *, const THREAD_EVENT_HANDLER * *const *) = (int (*)(const THREAD_EVENT_HANDLER **const *, const THREAD_EVENT_HANDLER **const *))(cmp);
  const THREAD_EVENT_HANDLER * *const * at = (const THREAD_EVENT_HANDLER * *const *)a;
  const THREAD_EVENT_HANDLER * *const * bt = (const THREAD_EVENT_HANDLER * *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_THREAD_EVENT_HANDLER_PTR_num(const struct stack_st_THREAD_EVENT_HANDLER_PTR * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline THREAD_EVENT_HANDLER * * sk_THREAD_EVENT_HANDLER_PTR_value(const struct stack_st_THREAD_EVENT_HANDLER_PTR * sk, int idx) {
  return (THREAD_EVENT_HANDLER * *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_THREAD_EVENT_HANDLER_PTR * sk_THREAD_EVENT_HANDLER_PTR_new(sk_THREAD_EVENT_HANDLER_PTR_compfunc compare) {
  OPENSSL_STACK * ret = OPENSSL_sk_new((OPENSSL_sk_compfunc)compare);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_THREAD_EVENT_HANDLER_PTR_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_THREAD_EVENT_HANDLER_PTR_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_THREAD_EVENT_HANDLER_PTR_copyfunc_thunk);
  return (struct stack_st_THREAD_EVENT_HANDLER_PTR *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_THREAD_EVENT_HANDLER_PTR * sk_THREAD_EVENT_HANDLER_PTR_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_THREAD_EVENT_HANDLER_PTR_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_THREAD_EVENT_HANDLER_PTR_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_THREAD_EVENT_HANDLER_PTR_copyfunc_thunk);
  return (struct stack_st_THREAD_EVENT_HANDLER_PTR *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_THREAD_EVENT_HANDLER_PTR * sk_THREAD_EVENT_HANDLER_PTR_new_reserve(sk_THREAD_EVENT_HANDLER_PTR_compfunc compare, int n) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_reserve((OPENSSL_sk_compfunc)compare, n);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_THREAD_EVENT_HANDLER_PTR_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_THREAD_EVENT_HANDLER_PTR_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_THREAD_EVENT_HANDLER_PTR_copyfunc_thunk);
  return (struct stack_st_THREAD_EVENT_HANDLER_PTR *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_THREAD_EVENT_HANDLER_PTR_reserve(struct stack_st_THREAD_EVENT_HANDLER_PTR * sk, int n) {
  return OPENSSL_sk_reserve((OPENSSL_STACK *)sk, n);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_THREAD_EVENT_HANDLER_PTR_free(struct stack_st_THREAD_EVENT_HANDLER_PTR * sk) {
  OPENSSL_sk_free((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_THREAD_EVENT_HANDLER_PTR_zero(struct stack_st_THREAD_EVENT_HANDLER_PTR * sk) {
  OPENSSL_sk_zero((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline THREAD_EVENT_HANDLER * * sk_THREAD_EVENT_HANDLER_PTR_delete(struct stack_st_THREAD_EVENT_HANDLER_PTR * sk, int i) {
  return (THREAD_EVENT_HANDLER * *)OPENSSL_sk_delete((OPENSSL_STACK *)sk, i);
}

c_pp "__attribute__((unused))"
c_fn static inline THREAD_EVENT_HANDLER * * sk_THREAD_EVENT_HANDLER_PTR_delete_ptr(struct stack_st_THREAD_EVENT_HANDLER_PTR * sk, THREAD_EVENT_HANDLER * * ptr) {
  return (THREAD_EVENT_HANDLER * *)OPENSSL_sk_delete_ptr((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_THREAD_EVENT_HANDLER_PTR_push(struct stack_st_THREAD_EVENT_HANDLER_PTR * sk, THREAD_EVENT_HANDLER * * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_THREAD_EVENT_HANDLER_PTR_unshift(struct stack_st_THREAD_EVENT_HANDLER_PTR * sk, THREAD_EVENT_HANDLER * * ptr) {
  return OPENSSL_sk_unshift((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline THREAD_EVENT_HANDLER * * sk_THREAD_EVENT_HANDLER_PTR_pop(struct stack_st_THREAD_EVENT_HANDLER_PTR * sk) {
  return (THREAD_EVENT_HANDLER * *)OPENSSL_sk_pop((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline THREAD_EVENT_HANDLER * * sk_THREAD_EVENT_HANDLER_PTR_shift(struct stack_st_THREAD_EVENT_HANDLER_PTR * sk) {
  return (THREAD_EVENT_HANDLER * *)OPENSSL_sk_shift((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_THREAD_EVENT_HANDLER_PTR_pop_free(struct stack_st_THREAD_EVENT_HANDLER_PTR * sk, sk_THREAD_EVENT_HANDLER_PTR_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_THREAD_EVENT_HANDLER_PTR_freefunc_thunk;
  sk = (struct stack_st_THREAD_EVENT_HANDLER_PTR *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_THREAD_EVENT_HANDLER_PTR_insert(struct stack_st_THREAD_EVENT_HANDLER_PTR * sk, THREAD_EVENT_HANDLER * * ptr, int idx) {
  return OPENSSL_sk_insert((OPENSSL_STACK *)sk, (const void *)ptr, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline THREAD_EVENT_HANDLER * * sk_THREAD_EVENT_HANDLER_PTR_set(struct stack_st_THREAD_EVENT_HANDLER_PTR * sk, int idx, THREAD_EVENT_HANDLER * * ptr) {
  return (THREAD_EVENT_HANDLER * *)OPENSSL_sk_set((OPENSSL_STACK *)sk, idx, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_THREAD_EVENT_HANDLER_PTR_find(const struct stack_st_THREAD_EVENT_HANDLER_PTR * sk, THREAD_EVENT_HANDLER * * ptr) {
  return OPENSSL_sk_find((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_THREAD_EVENT_HANDLER_PTR_find_ex(const struct stack_st_THREAD_EVENT_HANDLER_PTR * sk, THREAD_EVENT_HANDLER * * ptr) {
  return OPENSSL_sk_find_ex((const OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_THREAD_EVENT_HANDLER_PTR_find_all(const struct stack_st_THREAD_EVENT_HANDLER_PTR * sk, THREAD_EVENT_HANDLER * * ptr, int * pnum) {
  return OPENSSL_sk_find_all((const OPENSSL_STACK *)sk, (const void *)ptr, pnum);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_THREAD_EVENT_HANDLER_PTR_sort(struct stack_st_THREAD_EVENT_HANDLER_PTR * sk) {
  OPENSSL_sk_sort((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_THREAD_EVENT_HANDLER_PTR_is_sorted(const struct stack_st_THREAD_EVENT_HANDLER_PTR * sk) {
  return OPENSSL_sk_is_sorted((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_THREAD_EVENT_HANDLER_PTR * sk_THREAD_EVENT_HANDLER_PTR_dup(const struct stack_st_THREAD_EVENT_HANDLER_PTR * sk) {
  OPENSSL_STACK * ret = OPENSSL_sk_dup((const OPENSSL_STACK *)sk);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_THREAD_EVENT_HANDLER_PTR_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_THREAD_EVENT_HANDLER_PTR_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_THREAD_EVENT_HANDLER_PTR_copyfunc_thunk);
  return (struct stack_st_THREAD_EVENT_HANDLER_PTR *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_THREAD_EVENT_HANDLER_PTR * sk_THREAD_EVENT_HANDLER_PTR_deep_copy(const struct stack_st_THREAD_EVENT_HANDLER_PTR * sk, sk_THREAD_EVENT_HANDLER_PTR_copyfunc copyfunc, sk_THREAD_EVENT_HANDLER_PTR_freefunc freefunc) {
  OPENSSL_STACK * ret = OPENSSL_sk_deep_copy((const OPENSSL_STACK *)sk, (OPENSSL_sk_copyfunc)copyfunc, (OPENSSL_sk_freefunc)freefunc);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_THREAD_EVENT_HANDLER_PTR_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_THREAD_EVENT_HANDLER_PTR_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_THREAD_EVENT_HANDLER_PTR_copyfunc_thunk);
  return (struct stack_st_THREAD_EVENT_HANDLER_PTR *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline sk_THREAD_EVENT_HANDLER_PTR_compfunc sk_THREAD_EVENT_HANDLER_PTR_set_cmp_func(struct stack_st_THREAD_EVENT_HANDLER_PTR * sk, sk_THREAD_EVENT_HANDLER_PTR_compfunc compare) {
  return (sk_THREAD_EVENT_HANDLER_PTR_compfunc)OPENSSL_sk_set_cmp_func((OPENSSL_STACK *)sk, (OPENSSL_sk_compfunc)compare);
}

c_fwd struct global_tevent_register_st;

c_typedef struct global_tevent_register_st GLOBAL_TEVENT_REGISTER;

c_struct global_tevent_register_st {
  struct stack_st_THREAD_EVENT_HANDLER_PTR * skhands;
  CRYPTO_RWLOCK * lock;
};

c_global static GLOBAL_TEVENT_REGISTER * glob_tevent_reg = ((void *)0);

c_global static CRYPTO_ONCE tevent_register_runonce = 0;

c_proto static int create_global_tevent_register(void);

c_global static int create_global_tevent_register_ossl_ret_ = 0;

c_fn static void create_global_tevent_register_ossl_(void) {
  create_global_tevent_register_ossl_ret_ = create_global_tevent_register();
}

c_fn static int create_global_tevent_register(void) {
  glob_tevent_reg = CRYPTO_zalloc((sizeof((*glob_tevent_reg))), "crypto/initthread.c", 61);
  if (glob_tevent_reg == ((void *)0))
    return 0;
  glob_tevent_reg->skhands = sk_THREAD_EVENT_HANDLER_PTR_new_null();
  glob_tevent_reg->lock = CRYPTO_THREAD_lock_new();
  if (glob_tevent_reg->skhands == ((void *)0) || glob_tevent_reg->lock == ((void *)0)) {
    sk_THREAD_EVENT_HANDLER_PTR_free(glob_tevent_reg->skhands);
    CRYPTO_THREAD_lock_free(glob_tevent_reg->lock);
    CRYPTO_free(glob_tevent_reg, "crypto/initthread.c", 70);
    glob_tevent_reg = ((void *)0);
    return 0;
  }
  return 1;
}

c_fn static GLOBAL_TEVENT_REGISTER * get_global_tevent_register(void) {
  if (!(CRYPTO_THREAD_run_once(&tevent_register_runonce, create_global_tevent_register_ossl_) ? create_global_tevent_register_ossl_ret_ : 0))
    return ((void *)0);
  return glob_tevent_reg;
}

c_union c2lean_anon_1 {
  long sane;
  CRYPTO_THREAD_LOCAL value;
};

c_global static union c2lean_anon_1 destructor_key = { .sane = -1 };

c_proto static int init_thread_push_handlers(THREAD_EVENT_HANDLER * * hands);

c_proto static void init_thread_remove_handlers(THREAD_EVENT_HANDLER * * handsin);

c_proto static void init_thread_destructor(void * hands);

c_proto static int init_thread_deregister(void * arg, int all);

c_proto static void init_thread_stop(void * arg, THREAD_EVENT_HANDLER * * hands);

c_fn static THREAD_EVENT_HANDLER * * get_thread_event_handler(OSSL_LIB_CTX * ctx) {
  if (destructor_key.sane != -1)
    return CRYPTO_THREAD_get_local(&destructor_key.value);
  return ((void *)0);
}

c_fn static int set_thread_event_handler(OSSL_LIB_CTX * ctx, THREAD_EVENT_HANDLER * * hands) {
  if (destructor_key.sane != -1)
    return CRYPTO_THREAD_set_local(&destructor_key.value, hands);
  return 0;
}

c_fn static THREAD_EVENT_HANDLER * * manage_thread_local(OSSL_LIB_CTX * ctx, int alloc, int keep) {
  THREAD_EVENT_HANDLER * * hands = get_thread_event_handler(ctx);
  if (alloc) {
    if (hands == ((void *)0)) {
      if ((hands = CRYPTO_zalloc((sizeof((*hands))), "crypto/initthread.c", 143)) == ((void *)0))
        return ((void *)0);
      if (!set_thread_event_handler(ctx, hands)) {
        CRYPTO_free(hands, "crypto/initthread.c", 147);
        return ((void *)0);
      }
      if (!init_thread_push_handlers(hands)) {
        set_thread_event_handler(ctx, ((void *)0));
        CRYPTO_free(hands, "crypto/initthread.c", 153);
        return ((void *)0);
      }
    }
  } else
    if (!keep) {
      set_thread_event_handler(ctx, ((void *)0));
    }
  return hands;
}

c_fn static inline THREAD_EVENT_HANDLER * * clear_thread_local(OSSL_LIB_CTX * ctx) {
  return manage_thread_local(ctx, 0, 0);
}

c_pp "__attribute__((unused))"
c_fn static inline THREAD_EVENT_HANDLER * * fetch_thread_local(OSSL_LIB_CTX * ctx) {
  return manage_thread_local(ctx, 0, 1);
}

c_fn static inline THREAD_EVENT_HANDLER * * alloc_thread_local(OSSL_LIB_CTX * ctx) {
  return manage_thread_local(ctx, 1, 0);
}

c_fn static int init_thread_push_handlers(THREAD_EVENT_HANDLER * * hands) {
  int ret;
  GLOBAL_TEVENT_REGISTER * gtr;
  gtr = get_global_tevent_register();
  if (gtr == ((void *)0))
    return 0;
  if (!CRYPTO_THREAD_write_lock(gtr->lock))
    return 0;
  ret = (sk_THREAD_EVENT_HANDLER_PTR_push(gtr->skhands, hands) != 0);
  CRYPTO_THREAD_unlock(gtr->lock);
  return ret;
}

c_fn static void init_thread_remove_handlers(THREAD_EVENT_HANDLER * * handsin) {
  GLOBAL_TEVENT_REGISTER * gtr;
  int i;
  gtr = get_global_tevent_register();
  if (gtr == ((void *)0))
    return;
  if (!CRYPTO_THREAD_write_lock(gtr->lock))
    return;
  for (i = 0; i < sk_THREAD_EVENT_HANDLER_PTR_num(gtr->skhands); i++) {
    THREAD_EVENT_HANDLER * * hands = sk_THREAD_EVENT_HANDLER_PTR_value(gtr->skhands, i);
    if (hands == handsin) {
      sk_THREAD_EVENT_HANDLER_PTR_delete(gtr->skhands, i);
      CRYPTO_THREAD_unlock(gtr->lock);
      return;
    }
  }
  CRYPTO_THREAD_unlock(gtr->lock);
  return;
}

c_fn static void init_thread_destructor(void * hands) {
  init_thread_stop(((void *)0), (THREAD_EVENT_HANDLER * *)hands);
  init_thread_remove_handlers(hands);
  CRYPTO_free(hands, "crypto/initthread.c", 236);
}

c_fn int ossl_init_thread(void) {
  if (!CRYPTO_THREAD_init_local(&destructor_key.value, init_thread_destructor))
    return 0;
  return 1;
}

c_fn void ossl_cleanup_thread(void) {
  init_thread_deregister(((void *)0), 1);
  CRYPTO_THREAD_cleanup_local(&destructor_key.value);
  destructor_key.sane = -1;
}

c_fn void OPENSSL_thread_stop_ex(OSSL_LIB_CTX * ctx) {
  ctx = ossl_lib_ctx_get_concrete(ctx);
  ossl_ctx_thread_stop(ctx);
}

c_fn void OPENSSL_thread_stop(void) {
  if (destructor_key.sane != -1) {
    THREAD_EVENT_HANDLER * * hands = clear_thread_local(((void *)0));
    init_thread_stop(((void *)0), hands);
    init_thread_remove_handlers(hands);
    CRYPTO_free(hands, "crypto/initthread.c", 274);
    CRYPTO_THREAD_clean_local();
  }
}

c_fn void ossl_ctx_thread_stop(OSSL_LIB_CTX * ctx) {
  if (destructor_key.sane != -1) {
    THREAD_EVENT_HANDLER * * hands = fetch_thread_local(ctx);
    init_thread_stop(ctx, hands);
  }
}

c_fn static void init_thread_stop(void * arg, THREAD_EVENT_HANDLER * * hands) {
  THREAD_EVENT_HANDLER * curr;
  THREAD_EVENT_HANDLER * prev = ((void *)0);
  THREAD_EVENT_HANDLER * tmp;
  GLOBAL_TEVENT_REGISTER * gtr;
  if (hands == ((void *)0))
    return;
  gtr = get_global_tevent_register();
  if (gtr == ((void *)0))
    return;
  if (!CRYPTO_THREAD_write_lock(gtr->lock))
    return;
  curr = *hands;
  while (curr != ((void *)0)) {
    if (arg != ((void *)0) && curr->arg != arg) {
      prev = curr;
      curr = curr->next;
      continue;
    }
    curr->handfn(curr->arg);
    if (prev == ((void *)0))
      *hands = curr->next;
    else
      prev->next = curr->next;
    tmp = curr;
    curr = curr->next;
    CRYPTO_free(tmp, "crypto/initthread.c", 383);
  }
  CRYPTO_THREAD_unlock(gtr->lock);
}

c_fn int ossl_init_thread_start(const void * index, void * arg, OSSL_thread_stop_handler_fn handfn) {
  THREAD_EVENT_HANDLER * * hands;
  THREAD_EVENT_HANDLER * hand;
  OSSL_LIB_CTX * ctx = ((void *)0);
  hands = alloc_thread_local(ctx);
  if (hands == ((void *)0))
    return 0;
  hand = CRYPTO_malloc((sizeof((*hand))), "crypto/initthread.c", 423);
  if (hand == ((void *)0))
    return 0;
  hand->handfn = handfn;
  hand->arg = arg;
  hand->index = index;
  hand->next = *hands;
  *hands = hand;
  return 1;
}

c_fn static int init_thread_deregister(void * index, int all) {
  GLOBAL_TEVENT_REGISTER * gtr;
  int i;
  gtr = get_global_tevent_register();
  if (gtr == ((void *)0))
    return 0;
  if (!all) {
    if (!CRYPTO_THREAD_write_lock(gtr->lock))
      return 0;
  } else {
    glob_tevent_reg = ((void *)0);
  }
  for (i = 0; i < sk_THREAD_EVENT_HANDLER_PTR_num(gtr->skhands); i++) {
    THREAD_EVENT_HANDLER * * hands = sk_THREAD_EVENT_HANDLER_PTR_value(gtr->skhands, i);
    THREAD_EVENT_HANDLER * curr = ((void *)0);
    THREAD_EVENT_HANDLER * prev = ((void *)0);
    THREAD_EVENT_HANDLER * tmp;
    if (hands == ((void *)0)) {
      if (!all)
        CRYPTO_THREAD_unlock(gtr->lock);
      return 0;
    }
    curr = *hands;
    while (curr != ((void *)0)) {
      if (all || curr->index == index) {
        if (prev != ((void *)0))
          prev->next = curr->next;
        else
          *hands = curr->next;
        tmp = curr;
        curr = curr->next;
        CRYPTO_free(tmp, "crypto/initthread.c", 472);
        continue;
      }
      prev = curr;
      curr = curr->next;
    }
    if (all)
      CRYPTO_free(hands, "crypto/initthread.c", 479);
  }
  if (all) {
    CRYPTO_THREAD_lock_free(gtr->lock);
    sk_THREAD_EVENT_HANDLER_PTR_free(gtr->skhands);
    CRYPTO_free(gtr, "crypto/initthread.c", 484);
  } else {
    CRYPTO_THREAD_unlock(gtr->lock);
  }
  return 1;
}

c_fn int ossl_init_thread_deregister(void * index) {
  return init_thread_deregister(index, 0);
}

c_tu_end sourceTU

end OpenSSL.Crypto.Initthread
