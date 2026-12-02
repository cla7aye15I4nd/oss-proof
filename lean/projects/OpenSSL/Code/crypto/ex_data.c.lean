import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.ExData

open C99

c_tu_begin sourceTU "crypto/ex_data.c"


c_typedef unsigned long size_t;

c_typedef int (*__compar_fn_t)(const void *, const void *);

c_pp "extern void qsort(void *, size_t, size_t, __compar_fn_t) __attribute__((nonnull(1, 4)));"
c_proto extern void qsort(void * __base, size_t __nmemb, size_t __size, __compar_fn_t __compar);

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto void * OPENSSL_sk_set(OPENSSL_STACK * st, int i, const void * data);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef void CRYPTO_RWLOCK;

c_proto CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void);

c_proto int CRYPTO_THREAD_read_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_proto void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_typedef void (*sk_void_freefunc)(void *);

c_typedef void * (*sk_void_copyfunc)(const void *);

c_fn static inline void sk_void_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_void_freefunc freefunc = (sk_void_freefunc)freefunc_arg;
  freefunc((void *)ptr);
}

c_fn static inline void * sk_void_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_void_copyfunc copyfunc = (sk_void_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const void *)ptr);
}

c_fn static inline int sk_void_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const void *const *, const void *const *) = (int (*)(const void *const *, const void *const *))(cmp);
  const void *const * at = (const void *const *)a;
  const void *const * bt = (const void *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline void * ossl_check_void_type(void * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_void_sk_type(const struct stack_st_void * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_void_sk_type(struct stack_st_void * sk) {
  return (OPENSSL_STACK *)sk;
}

c_typedef_fn void CRYPTO_EX_new(void *, void *, CRYPTO_EX_DATA *, int, long, void *);

c_typedef_fn void CRYPTO_EX_free(void *, void *, CRYPTO_EX_DATA *, int, long, void *);

c_typedef_fn int CRYPTO_EX_dup(CRYPTO_EX_DATA *, const CRYPTO_EX_DATA *, void * *, int, long, void *);

c_proto int CRYPTO_new_ex_data_ex(OSSL_LIB_CTX * ctx, int class_index, void * obj, CRYPTO_EX_DATA * ad);

c_proto int CRYPTO_set_ex_data(CRYPTO_EX_DATA * ad, int idx, void * val);

c_proto void * CRYPTO_get_ex_data(const CRYPTO_EX_DATA * ad, int idx);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_malloc_array(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc_array(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_fwd struct ex_callback_st;

c_typedef struct ex_callback_st EX_CALLBACK;

c_fwd struct stack_st_EX_CALLBACK;

c_typedef void (*sk_EX_CALLBACK_freefunc)(EX_CALLBACK *);

c_typedef EX_CALLBACK * (*sk_EX_CALLBACK_copyfunc)(const EX_CALLBACK *);

c_fn static inline void sk_EX_CALLBACK_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_EX_CALLBACK_freefunc freefunc = (sk_EX_CALLBACK_freefunc)freefunc_arg;
  freefunc((EX_CALLBACK *)ptr);
}

c_fn static inline void * sk_EX_CALLBACK_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_EX_CALLBACK_copyfunc copyfunc = (sk_EX_CALLBACK_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const EX_CALLBACK *)ptr);
}

c_fn static inline int sk_EX_CALLBACK_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const EX_CALLBACK *const *, const EX_CALLBACK *const *) = (int (*)(const EX_CALLBACK *const *, const EX_CALLBACK *const *))(cmp);
  const EX_CALLBACK *const * at = (const EX_CALLBACK *const *)a;
  const EX_CALLBACK *const * bt = (const EX_CALLBACK *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_EX_CALLBACK_num(const struct stack_st_EX_CALLBACK * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline EX_CALLBACK * sk_EX_CALLBACK_value(const struct stack_st_EX_CALLBACK * sk, int idx) {
  return (EX_CALLBACK *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_EX_CALLBACK * sk_EX_CALLBACK_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_EX_CALLBACK_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_EX_CALLBACK_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_EX_CALLBACK_copyfunc_thunk);
  return (struct stack_st_EX_CALLBACK *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_EX_CALLBACK_free(struct stack_st_EX_CALLBACK * sk) {
  OPENSSL_sk_free((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_EX_CALLBACK_push(struct stack_st_EX_CALLBACK * sk, EX_CALLBACK * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_EX_CALLBACK_pop_free(struct stack_st_EX_CALLBACK * sk, sk_EX_CALLBACK_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_EX_CALLBACK_freefunc_thunk;
  sk = (struct stack_st_EX_CALLBACK *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline EX_CALLBACK * sk_EX_CALLBACK_set(struct stack_st_EX_CALLBACK * sk, int idx, EX_CALLBACK * ptr) {
  return (EX_CALLBACK *)OPENSSL_sk_set((OPENSSL_STACK *)sk, idx, (const void *)ptr);
}

c_struct ex_callback_st {
  long argl;
  void * argp;
  int priority;
  CRYPTO_EX_new * new_func;
  CRYPTO_EX_free * free_func;
  CRYPTO_EX_dup * dup_func;
};

c_struct ex_callbacks_st {
  struct stack_st_EX_CALLBACK * meth;
};

c_typedef struct ex_callbacks_st EX_CALLBACKS;

c_struct ossl_ex_data_global_st {
  CRYPTO_RWLOCK * ex_data_lock;
  EX_CALLBACKS ex_data[18];
};

c_typedef struct ossl_ex_data_global_st OSSL_EX_DATA_GLOBAL;

c_proto OSSL_EX_DATA_GLOBAL * ossl_lib_ctx_get_ex_data_global(OSSL_LIB_CTX * ctx);

c_proto int ossl_crypto_get_ex_new_index_ex(OSSL_LIB_CTX * ctx, int class_index, long argl, void * argp, CRYPTO_EX_new * new_func, CRYPTO_EX_dup * dup_func, CRYPTO_EX_free * free_func, int priority);

c_proto int ossl_crypto_free_ex_index_ex(OSSL_LIB_CTX * ctx, int class_index, int idx);

c_proto int ossl_crypto_alloc_ex_data_intern(int class_index, void * obj, CRYPTO_EX_DATA * ad, int idx);

c_fn int ossl_do_ex_data_init(OSSL_LIB_CTX * ctx) {
  OSSL_EX_DATA_GLOBAL * global = ossl_lib_ctx_get_ex_data_global(ctx);
  if (global == ((void *)0))
    return 0;
  global->ex_data_lock = CRYPTO_THREAD_lock_new();
  return global->ex_data_lock != ((void *)0);
}

c_fn static EX_CALLBACKS * get_and_lock(OSSL_EX_DATA_GLOBAL * global, int class_index, int read) {
  EX_CALLBACKS * ip;
  if (class_index < 0 || class_index >= 18) {
    (ERR_new(), ERR_set_debug("crypto/ex_data.c", 37, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if (global->ex_data_lock == ((void *)0)) {
    return ((void *)0);
  }
  if (read) {
    if (!CRYPTO_THREAD_read_lock(global->ex_data_lock))
      return ((void *)0);
  } else {
    if (!CRYPTO_THREAD_write_lock(global->ex_data_lock))
      return ((void *)0);
  }
  ip = &global->ex_data[class_index];
  return ip;
}

c_fn static void cleanup_cb(EX_CALLBACK * funcs) {
  CRYPTO_free(funcs, "crypto/ex_data.c", 63);
}

c_fn void ossl_crypto_cleanup_all_ex_data_int(OSSL_LIB_CTX * ctx) {
  int i;
  OSSL_EX_DATA_GLOBAL * global = ossl_lib_ctx_get_ex_data_global(ctx);
  if (global == ((void *)0))
    return;
  for (i = 0; i < 18; ++i) {
    EX_CALLBACKS * ip = &global->ex_data[i];
    sk_EX_CALLBACK_pop_free(ip->meth, cleanup_cb);
    ip->meth = ((void *)0);
  }
  CRYPTO_THREAD_lock_free(global->ex_data_lock);
  global->ex_data_lock = ((void *)0);
}

c_fn static void dummy_new(void * parent, void * ptr, CRYPTO_EX_DATA * ad, int idx, long argl, void * argp) {
}

c_fn static void dummy_free(void * parent, void * ptr, CRYPTO_EX_DATA * ad, int idx, long argl, void * argp) {
}

c_fn static int dummy_dup(CRYPTO_EX_DATA * to, const CRYPTO_EX_DATA * from, void * * from_d, int idx, long argl, void * argp) {
  return 1;
}

c_fn int ossl_crypto_free_ex_index_ex(OSSL_LIB_CTX * ctx, int class_index, int idx) {
  EX_CALLBACKS * ip;
  EX_CALLBACK * a;
  int toret = 0;
  OSSL_EX_DATA_GLOBAL * global = ossl_lib_ctx_get_ex_data_global(ctx);
  if (global == ((void *)0))
    return 0;
  ip = get_and_lock(global, class_index, 0);
  if (ip == ((void *)0))
    return 0;
  if (idx < 0 || idx >= sk_EX_CALLBACK_num(ip->meth))
    goto err;
  a = sk_EX_CALLBACK_value(ip->meth, idx);
  if (a == ((void *)0))
    goto err;
  a->new_func = dummy_new;
  a->dup_func = dummy_dup;
  a->free_func = dummy_free;
  toret = 1;
  err:
  CRYPTO_THREAD_unlock(global->ex_data_lock);
  return toret;
}

c_fn int CRYPTO_free_ex_index(int class_index, int idx) {
  return ossl_crypto_free_ex_index_ex(((void *)0), class_index, idx);
}

c_fn int ossl_crypto_get_ex_new_index_ex(OSSL_LIB_CTX * ctx, int class_index, long argl, void * argp, CRYPTO_EX_new * new_func, CRYPTO_EX_dup * dup_func, CRYPTO_EX_free * free_func, int priority) {
  int toret = -1;
  EX_CALLBACK * a;
  EX_CALLBACKS * ip;
  OSSL_EX_DATA_GLOBAL * global = ossl_lib_ctx_get_ex_data_global(ctx);
  if (global == ((void *)0))
    return -1;
  ip = get_and_lock(global, class_index, 0);
  if (ip == ((void *)0))
    return -1;
  if (ip->meth == ((void *)0)) {
    ip->meth = sk_EX_CALLBACK_new_null();
    if (ip->meth == ((void *)0) || !sk_EX_CALLBACK_push(ip->meth, ((void *)0))) {
      sk_EX_CALLBACK_free(ip->meth);
      ip->meth = ((void *)0);
      (ERR_new(), ERR_set_debug("crypto/ex_data.c", 175, __func__), ERR_set_error)((15), ((15 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  a = (EX_CALLBACK *)CRYPTO_malloc((sizeof((*a))), "crypto/ex_data.c", 180);
  if (a == ((void *)0))
    goto err;
  a->argl = argl;
  a->argp = argp;
  a->new_func = new_func;
  a->dup_func = dup_func;
  a->free_func = free_func;
  a->priority = priority;
  if (!sk_EX_CALLBACK_push(ip->meth, ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/ex_data.c", 191, __func__), ERR_set_error)((15), ((15 | (2 << 18L))), ((void *)0));
    CRYPTO_free(a, "crypto/ex_data.c", 192);
    goto err;
  }
  toret = sk_EX_CALLBACK_num(ip->meth) - 1;
  (void)sk_EX_CALLBACK_set(ip->meth, toret, a);
  err:
  CRYPTO_THREAD_unlock(global->ex_data_lock);
  return toret;
}

c_fn int CRYPTO_get_ex_new_index(int class_index, long argl, void * argp, CRYPTO_EX_new * new_func, CRYPTO_EX_dup * dup_func, CRYPTO_EX_free * free_func) {
  return ossl_crypto_get_ex_new_index_ex(((void *)0), class_index, argl, argp, new_func, dup_func, free_func, 0);
}

c_fn int CRYPTO_new_ex_data_ex(OSSL_LIB_CTX * ctx, int class_index, void * obj, CRYPTO_EX_DATA * ad) {
  int mx;
  int i;
  void * ptr;
  EX_CALLBACK * * storage = ((void *)0);
  EX_CALLBACK * stack[10];
  EX_CALLBACKS * ip;
  OSSL_EX_DATA_GLOBAL * global = ossl_lib_ctx_get_ex_data_global(ctx);
  if (global == ((void *)0))
    return 0;
  ip = get_and_lock(global, class_index, 1);
  if (ip == ((void *)0))
    return 0;
  ad->ctx = ctx;
  ad->sk = ((void *)0);
  mx = sk_EX_CALLBACK_num(ip->meth);
  if (mx > 0) {
    if (mx < (int)((sizeof((stack))) / (sizeof(((stack)[0])))))
      storage = stack;
    else
      storage = CRYPTO_malloc_array(mx, (sizeof((*storage))), "crypto/ex_data.c", 242);
    if (storage != ((void *)0))
      for (i = 0; i < mx; i++)
        storage[i] = sk_EX_CALLBACK_value(ip->meth, i);
  }
  CRYPTO_THREAD_unlock(global->ex_data_lock);
  if (mx > 0 && storage == ((void *)0))
    return 0;
  for (i = 0; i < mx; i++) {
    if (storage[i] != ((void *)0) && storage[i]->new_func != ((void *)0)) {
      ptr = CRYPTO_get_ex_data(ad, i);
      storage[i]->new_func(obj, ptr, ad, i, storage[i]->argl, storage[i]->argp);
    }
  }
  if (storage != stack)
    CRYPTO_free(storage, "crypto/ex_data.c", 259);
  return 1;
}

c_fn int CRYPTO_new_ex_data(int class_index, void * obj, CRYPTO_EX_DATA * ad) {
  return CRYPTO_new_ex_data_ex(((void *)0), class_index, obj, ad);
}

c_fn int CRYPTO_dup_ex_data(int class_index, CRYPTO_EX_DATA * to, const CRYPTO_EX_DATA * from) {
  int mx;
  int j;
  int i;
  void * ptr;
  EX_CALLBACK * stack[10];
  EX_CALLBACK * * storage = ((void *)0);
  EX_CALLBACKS * ip;
  int toret = 0;
  OSSL_EX_DATA_GLOBAL * global;
  to->ctx = from->ctx;
  if (from->sk == ((void *)0))
    return 1;
  global = ossl_lib_ctx_get_ex_data_global(from->ctx);
  if (global == ((void *)0))
    return 0;
  ip = get_and_lock(global, class_index, 1);
  if (ip == ((void *)0))
    return 0;
  mx = sk_EX_CALLBACK_num(ip->meth);
  j = OPENSSL_sk_num(ossl_check_const_void_sk_type(from->sk));
  if (j < mx)
    mx = j;
  if (mx > 0) {
    if (mx < (int)((sizeof((stack))) / (sizeof(((stack)[0])))))
      storage = stack;
    else
      storage = CRYPTO_malloc_array(mx, (sizeof((*storage))), "crypto/ex_data.c", 304);
    if (storage != ((void *)0))
      for (i = 0; i < mx; i++)
        storage[i] = sk_EX_CALLBACK_value(ip->meth, i);
  }
  CRYPTO_THREAD_unlock(global->ex_data_lock);
  if (mx == 0)
    return 1;
  if (storage == ((void *)0))
    return 0;
  if (!CRYPTO_set_ex_data(to, mx - 1, CRYPTO_get_ex_data(to, mx - 1)))
    goto err;
  for (i = 0; i < mx; i++) {
    ptr = CRYPTO_get_ex_data(from, i);
    if (storage[i] != ((void *)0) && storage[i]->dup_func != ((void *)0))
      if (!storage[i]->dup_func(to, from, &ptr, i, storage[i]->argl, storage[i]->argp))
        goto err;
    CRYPTO_set_ex_data(to, i, ptr);
  }
  toret = 1;
  err:
  if (storage != stack)
    CRYPTO_free(storage, "crypto/ex_data.c", 336);
  return toret;
}

c_struct ex_callback_entry {
  const EX_CALLBACK * excb;
  int index;
};

c_fn static int ex_callback_compare(const void * a, const void * b) {
  const struct ex_callback_entry * ap = (const struct ex_callback_entry *)a;
  const struct ex_callback_entry * bp = (const struct ex_callback_entry *)b;
  if (ap->excb == bp->excb)
    return 0;
  if (ap->excb == ((void *)0))
    return 1;
  if (bp->excb == ((void *)0))
    return -1;
  if (ap->excb->priority == bp->excb->priority)
    return 0;
  return ap->excb->priority > bp->excb->priority ? -1 : 1;
}

c_fn void CRYPTO_free_ex_data(int class_index, void * obj, CRYPTO_EX_DATA * ad) {
  int mx;
  int i;
  EX_CALLBACKS * ip;
  void * ptr;
  const EX_CALLBACK * f;
  struct ex_callback_entry stack[10];
  struct ex_callback_entry * storage = ((void *)0);
  OSSL_EX_DATA_GLOBAL * global = ossl_lib_ctx_get_ex_data_global(ad->ctx);
  if (global == ((void *)0))
    goto err;
  ip = get_and_lock(global, class_index, 1);
  if (ip == ((void *)0))
    goto err;
  mx = sk_EX_CALLBACK_num(ip->meth);
  if (mx > 0) {
    if (mx < (int)((sizeof((stack))) / (sizeof(((stack)[0])))))
      storage = stack;
    else
      storage = CRYPTO_malloc_array(mx, (sizeof((*storage))), "crypto/ex_data.c", 388);
    if (storage != ((void *)0))
      for (i = 0; i < mx; i++) {
        storage[i].excb = sk_EX_CALLBACK_value(ip->meth, i);
        storage[i].index = i;
      }
  }
  CRYPTO_THREAD_unlock(global->ex_data_lock);
  if (storage != ((void *)0)) {
    qsort(storage, mx, (sizeof((*storage))), ex_callback_compare);
    for (i = 0; i < mx; i++) {
      f = storage[i].excb;
      if (f != ((void *)0) && f->free_func != ((void *)0)) {
        ptr = CRYPTO_get_ex_data(ad, storage[i].index);
        f->free_func(obj, ptr, ad, storage[i].index, f->argl, f->argp);
      }
    }
  }
  if (storage != stack)
    CRYPTO_free(storage, "crypto/ex_data.c", 411);
  err:
  OPENSSL_sk_free(ossl_check_void_sk_type(ad->sk));
  ad->sk = ((void *)0);
  ad->ctx = ((void *)0);
}

c_fn int CRYPTO_alloc_ex_data(int class_index, void * obj, CRYPTO_EX_DATA * ad, int idx) {
  void * curval;
  curval = CRYPTO_get_ex_data(ad, idx);
  if (curval != ((void *)0))
    return 1;
  return ossl_crypto_alloc_ex_data_intern(class_index, obj, ad, idx);
}

c_fn int ossl_crypto_alloc_ex_data_intern(int class_index, void * obj, CRYPTO_EX_DATA * ad, int idx) {
  EX_CALLBACK * f;
  EX_CALLBACKS * ip;
  OSSL_EX_DATA_GLOBAL * global;
  global = ossl_lib_ctx_get_ex_data_global(ad->ctx);
  if (global == ((void *)0))
    return 0;
  ip = get_and_lock(global, class_index, 1);
  if (ip == ((void *)0))
    return 0;
  f = sk_EX_CALLBACK_value(ip->meth, idx);
  CRYPTO_THREAD_unlock(global->ex_data_lock);
  if (f->new_func == ((void *)0))
    return 0;
  f->new_func(obj, ((void *)0), ad, idx, f->argl, f->argp);
  return 1;
}

c_fn int CRYPTO_set_ex_data(CRYPTO_EX_DATA * ad, int idx, void * val) {
  int i;
  if (ad->sk == ((void *)0)) {
    if ((ad->sk = ((struct stack_st_void *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_void_cmpfunc_thunk), sk_void_copyfunc_thunk), sk_void_freefunc_thunk))) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/ex_data.c", 474, __func__), ERR_set_error)((15), ((15 | (2 << 18L))), ((void *)0));
      return 0;
    }
  }
  for (i = OPENSSL_sk_num(ossl_check_const_void_sk_type(ad->sk)); i <= idx; ++i) {
    if (!OPENSSL_sk_push(ossl_check_void_sk_type(ad->sk), ossl_check_void_type(((void *)0)))) {
      (ERR_new(), ERR_set_debug("crypto/ex_data.c", 481, __func__), ERR_set_error)((15), ((15 | (2 << 18L))), ((void *)0));
      return 0;
    }
  }
  if (((void *)OPENSSL_sk_set(ossl_check_void_sk_type(ad->sk), (idx), ossl_check_void_type(val))) != val) {
    (ERR_new(), ERR_set_debug("crypto/ex_data.c", 487, __func__), ERR_set_error)((15), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn void * CRYPTO_get_ex_data(const CRYPTO_EX_DATA * ad, int idx) {
  if (ad->sk == ((void *)0) || idx >= OPENSSL_sk_num(ossl_check_const_void_sk_type(ad->sk)))
    return ((void *)0);
  return ((void *)OPENSSL_sk_value(ossl_check_const_void_sk_type(ad->sk), (idx)));
}

c_tu_end sourceTU

end OpenSSL.Crypto.ExData
