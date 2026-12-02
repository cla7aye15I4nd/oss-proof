import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsync.Async

open C99

c_tu_begin sourceTU "crypto/async/async.c"


c_typedef unsigned long size_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef struct {
  unsigned long __val[16];
} __sigset_t;

c_typedef __sigset_t sigset_t;

c_typedef __uint64_t uint64_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef int (*OPENSSL_sk_compfunc)(const void *, const void *);

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_new_reserve(OPENSSL_sk_compfunc c, int n);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_proto void * OPENSSL_sk_pop(OPENSSL_STACK * st);

c_fwd struct ossl_init_settings_st;

c_typedef struct ossl_init_settings_st OPENSSL_INIT_SETTINGS;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef void (*OSSL_thread_stop_handler_fn)(void *);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int OPENSSL_init_crypto(uint64_t opts, const OPENSSL_INIT_SETTINGS * settings);

c_typedef long __jmp_buf[8];

c_struct __jmp_buf_tag {
  __jmp_buf __jmpbuf;
  int __mask_was_saved;
  __sigset_t __saved_mask;
};

c_proto OSSL_LIB_CTX * OSSL_LIB_CTX_set0_default(OSSL_LIB_CTX * libctx);

c_fwd struct async_ctx_st;

c_typedef struct async_ctx_st async_ctx;

c_fwd struct async_pool_st;

c_typedef struct async_pool_st async_pool;

c_typedef struct {
  void * ss_sp;
  int ss_flags;
  size_t ss_size;
} stack_t;

c_typedef long long greg_t;

c_typedef greg_t gregset_t[23];

c_struct _libc_fpxreg {
  unsigned short significand[4];
  unsigned short exponent;
  unsigned short __glibc_reserved1[3];
};

c_struct _libc_xmmreg {
  __uint32_t element[4];
};

c_struct _libc_fpstate {
  __uint16_t cwd;
  __uint16_t swd;
  __uint16_t ftw;
  __uint16_t fop;
  __uint64_t rip;
  __uint64_t rdp;
  __uint32_t mxcsr;
  __uint32_t mxcr_mask;
  struct _libc_fpxreg _st[8];
  struct _libc_xmmreg _xmm[16];
  __uint32_t __glibc_reserved1[24];
};

c_typedef struct _libc_fpstate * fpregset_t;

c_typedef struct {
  gregset_t gregs;
  fpregset_t fpregs;
  unsigned long long __reserved1[8];
} mcontext_t;

c_struct ucontext_t {
  unsigned long uc_flags;
  struct ucontext_t * uc_link;
  stack_t uc_stack;
  mcontext_t uc_mcontext;
  sigset_t uc_sigmask;
  struct _libc_fpstate __fpregs_mem;
  unsigned long long __ssp[4];
};

c_typedef struct ucontext_t ucontext_t;

c_pp "extern int setcontext(const ucontext_t *) __attribute__((nothrow));"
c_proto extern int setcontext(const ucontext_t * __ucp);

c_typedef struct __jmp_buf_tag jmp_buf[1];

c_pp "extern int _setjmp(struct __jmp_buf_tag *) __attribute__((nothrow));"
c_proto extern int _setjmp(struct __jmp_buf_tag * __env);

c_pp "extern void _longjmp(struct __jmp_buf_tag *, int) __attribute__((nothrow, noreturn));"
c_proto extern void _longjmp(struct __jmp_buf_tag * __env, int __val);

c_struct async_fibre_st {
  ucontext_t fibre;
  jmp_buf env;
  int env_init;
};

c_typedef struct async_fibre_st async_fibre;

c_proto int async_local_init(void);

c_proto void async_local_deinit(void);

c_fn static inline int async_fibre_swapcontext(async_fibre * o, async_fibre * n, int r) {
  o->env_init = 1;
  if (!r || !_setjmp(o->env)) {
    if (n->env_init)
      _longjmp(n->env, 1);
    else
      setcontext(&n->fibre);
  }
  return 1;
}

c_proto int async_fibre_makecontext(async_fibre * fibre);

c_proto void async_fibre_free(async_fibre * fibre);

c_fwd struct async_job_st;

c_typedef struct async_job_st ASYNC_JOB;

c_fwd struct async_wait_ctx_st;

c_typedef struct async_wait_ctx_st ASYNC_WAIT_CTX;

c_typedef int (*ASYNC_callback_fn)(void *);

c_proto int ASYNC_init_thread(size_t max_size, size_t init_size);

c_struct async_ctx_st {
  async_fibre dispatcher;
  ASYNC_JOB * currjob;
  unsigned int blocked;
};

c_struct async_job_st {
  async_fibre fibrectx;
  int (*func)(void *);
  void * funcargs;
  int ret;
  int status;
  ASYNC_WAIT_CTX * waitctx;
  OSSL_LIB_CTX * libctx;
};

c_struct fd_lookup_st {
  const void * key;
  int fd;
  void * custom_data;
  void (*cleanup)(ASYNC_WAIT_CTX *, const void *, int, void *);
  int add;
  int del;
  struct fd_lookup_st * next;
};

c_struct async_wait_ctx_st {
  struct fd_lookup_st * fds;
  size_t numadd;
  size_t numdel;
  ASYNC_callback_fn callback;
  void * callback_arg;
  int status;
};

c_fwd struct stack_st_ASYNC_JOB;

c_typedef int (*sk_ASYNC_JOB_compfunc)(const ASYNC_JOB *const *, const ASYNC_JOB *const *);

c_typedef void (*sk_ASYNC_JOB_freefunc)(ASYNC_JOB *);

c_typedef ASYNC_JOB * (*sk_ASYNC_JOB_copyfunc)(const ASYNC_JOB *);

c_fn static inline void sk_ASYNC_JOB_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_ASYNC_JOB_freefunc freefunc = (sk_ASYNC_JOB_freefunc)freefunc_arg;
  freefunc((ASYNC_JOB *)ptr);
}

c_fn static inline void * sk_ASYNC_JOB_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_ASYNC_JOB_copyfunc copyfunc = (sk_ASYNC_JOB_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const ASYNC_JOB *)ptr);
}

c_fn static inline int sk_ASYNC_JOB_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const ASYNC_JOB *const *, const ASYNC_JOB *const *) = (int (*)(const ASYNC_JOB *const *, const ASYNC_JOB *const *))(cmp);
  const ASYNC_JOB *const * at = (const ASYNC_JOB *const *)a;
  const ASYNC_JOB *const * bt = (const ASYNC_JOB *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_ASYNC_JOB * sk_ASYNC_JOB_new_reserve(sk_ASYNC_JOB_compfunc compare, int n) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_reserve((OPENSSL_sk_compfunc)compare, n);
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_ASYNC_JOB_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_ASYNC_JOB_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_ASYNC_JOB_copyfunc_thunk);
  return (struct stack_st_ASYNC_JOB *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_ASYNC_JOB_free(struct stack_st_ASYNC_JOB * sk) {
  OPENSSL_sk_free((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_ASYNC_JOB_push(struct stack_st_ASYNC_JOB * sk, ASYNC_JOB * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline ASYNC_JOB * sk_ASYNC_JOB_pop(struct stack_st_ASYNC_JOB * sk) {
  return (ASYNC_JOB *)OPENSSL_sk_pop((OPENSSL_STACK *)sk);
}

c_struct async_pool_st {
  struct stack_st_ASYNC_JOB * jobs;
  size_t curr_size;
  size_t max_size;
};

c_proto void async_local_cleanup(void);

c_proto async_ctx * async_get_ctx(void);

c_proto void async_wait_ctx_reset_counts(ASYNC_WAIT_CTX * ctx);

c_typedef enum { CRYPTO_THREAD_LOCAL_RCU_KEY = 0, CRYPTO_THREAD_LOCAL_DRBG_PRIV_KEY, CRYPTO_THREAD_LOCAL_DRBG_PUB_KEY, CRYPTO_THREAD_LOCAL_ERR_KEY, CRYPTO_THREAD_LOCAL_ASYNC_CTX_KEY, CRYPTO_THREAD_LOCAL_ASYNC_POOL_KEY, CRYPTO_THREAD_LOCAL_TEVENT_KEY, CRYPTO_THREAD_LOCAL_TANDEM_ID_KEY, CRYPTO_THREAD_LOCAL_FIPS_DEFERRED_KEY, CRYPTO_THREAD_LOCAL_RAND_SEED_KEY, CRYPTO_THREAD_LOCAL_KEY_MAX } CRYPTO_THREAD_LOCAL_KEY_ID;

c_proto void * CRYPTO_THREAD_get_local_ex(CRYPTO_THREAD_LOCAL_KEY_ID id, OSSL_LIB_CTX * ctx);

c_proto int CRYPTO_THREAD_set_local_ex(CRYPTO_THREAD_LOCAL_KEY_ID id, OSSL_LIB_CTX * ctx, void * data);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_proto OSSL_LIB_CTX * ossl_lib_ctx_get_concrete(OSSL_LIB_CTX * ctx);

c_proto int ossl_init_thread_start(const void * index, void * arg, OSSL_thread_stop_handler_fn handfn);

c_proto static void async_delete_thread_state(void * arg);

c_fn static async_ctx * async_ctx_new(void) {
  async_ctx * nctx;
  if (!ossl_init_thread_start(((void *)0), ((void *)0), async_delete_thread_state))
    return ((void *)0);
  nctx = CRYPTO_malloc((sizeof((*nctx))), "crypto/async/async.c", 40);
  if (nctx == ((void *)0))
    goto err;
  ;
  nctx->currjob = ((void *)0);
  nctx->blocked = 0;
  if (!CRYPTO_THREAD_set_local_ex(CRYPTO_THREAD_LOCAL_ASYNC_CTX_KEY, (void *)1, nctx))
    goto err;
  return nctx;
  err:
  CRYPTO_free(nctx, "crypto/async/async.c", 53);
  return ((void *)0);
}

c_fn async_ctx * async_get_ctx(void) {
  return (async_ctx *)CRYPTO_THREAD_get_local_ex(CRYPTO_THREAD_LOCAL_ASYNC_CTX_KEY, (void *)1);
}

c_fn static int async_ctx_free(void) {
  async_ctx * ctx;
  ctx = async_get_ctx();
  if (!CRYPTO_THREAD_set_local_ex(CRYPTO_THREAD_LOCAL_ASYNC_CTX_KEY, (void *)1, ((void *)0)))
    return 0;
  CRYPTO_free(ctx, "crypto/async/async.c", 74);
  return 1;
}

c_fn static ASYNC_JOB * async_job_new(void) {
  ASYNC_JOB * job = ((void *)0);
  job = CRYPTO_zalloc((sizeof((*job))), "crypto/async/async.c", 83);
  if (job == ((void *)0))
    return ((void *)0);
  job->status = 0;
  return job;
}

c_fn static void async_job_free(ASYNC_JOB * job) {
  if (job != ((void *)0)) {
    CRYPTO_free(job->funcargs, "crypto/async/async.c", 95);
    async_fibre_free(&job->fibrectx);
    CRYPTO_free(job, "crypto/async/async.c", 97);
  }
}

c_fn static ASYNC_JOB * async_get_pool_job(void) {
  ASYNC_JOB * job;
  async_pool * pool;
  pool = (async_pool *)CRYPTO_THREAD_get_local_ex(CRYPTO_THREAD_LOCAL_ASYNC_POOL_KEY, (void *)1);
  if (pool == ((void *)0)) {
    if (ASYNC_init_thread(0, 0) == 0)
      return ((void *)0);
    pool = (async_pool *)CRYPTO_THREAD_get_local_ex(CRYPTO_THREAD_LOCAL_ASYNC_POOL_KEY, (void *)1);
  }
  job = sk_ASYNC_JOB_pop(pool->jobs);
  if (job == ((void *)0)) {
    if ((pool->max_size != 0) && (pool->curr_size >= pool->max_size))
      return ((void *)0);
    job = async_job_new();
    if (job != ((void *)0)) {
      if (!async_fibre_makecontext(&job->fibrectx)) {
        async_job_free(job);
        return ((void *)0);
      }
      pool->curr_size++;
    }
  }
  return job;
}

c_fn static void async_release_job(ASYNC_JOB * job) {
  async_pool * pool;
  pool = (async_pool *)CRYPTO_THREAD_get_local_ex(CRYPTO_THREAD_LOCAL_ASYNC_POOL_KEY, (void *)1);
  if (pool == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/async/async.c", 144, __func__), ERR_set_error)((51), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return;
  }
  CRYPTO_free(job->funcargs, "crypto/async/async.c", 147);
  job->funcargs = ((void *)0);
  sk_ASYNC_JOB_push(pool->jobs, job);
}

c_fn void async_start_func(void) {
  ASYNC_JOB * job;
  async_ctx * ctx = async_get_ctx();
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/async/async.c", 158, __func__), ERR_set_error)((51), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return;
  }
  while (1) {
    job = ctx->currjob;
    job->ret = job->func(job->funcargs);
    job->status = 3;
    if (!async_fibre_swapcontext(&job->fibrectx, &ctx->dispatcher, 1)) {
      (ERR_new(), ERR_set_debug("crypto/async/async.c", 174, __func__), ERR_set_error)((51), (102), ((void *)0));
    }
  }
}

c_fn int ASYNC_start_job(ASYNC_JOB * * job, ASYNC_WAIT_CTX * wctx, int * ret, int (*func)(void *), void * args, size_t size) {
  async_ctx * ctx;
  OSSL_LIB_CTX * libctx;
  if (!OPENSSL_init_crypto(256L, ((void *)0)))
    return 0;
  ctx = async_get_ctx();
  if (ctx == ((void *)0))
    ctx = async_ctx_new();
  if (ctx == ((void *)0))
    return 0;
  if (*job != ((void *)0))
    ctx->currjob = *job;
  for (; ; ) {
    if (ctx->currjob != ((void *)0)) {
      if (ctx->currjob->status == 3) {
        *ret = ctx->currjob->ret;
        ctx->currjob->waitctx = ((void *)0);
        async_release_job(ctx->currjob);
        ctx->currjob = ((void *)0);
        *job = ((void *)0);
        return 3;
      }
      if (ctx->currjob->status == 1) {
        *job = ctx->currjob;
        ctx->currjob->status = 2;
        ctx->currjob = ((void *)0);
        return 2;
      }
      if (ctx->currjob->status == 2) {
        if (*job == ((void *)0))
          return 0;
        ctx->currjob = *job;
        libctx = OSSL_LIB_CTX_set0_default(ctx->currjob->libctx);
        if (libctx == ((void *)0)) {
          (ERR_new(), ERR_set_debug("crypto/async/async.c", 227, __func__), ERR_set_error)((51), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
          goto err;
        }
        if (!async_fibre_swapcontext(&ctx->dispatcher, &ctx->currjob->fibrectx, 1)) {
          ctx->currjob->libctx = OSSL_LIB_CTX_set0_default(libctx);
          (ERR_new(), ERR_set_debug("crypto/async/async.c", 234, __func__), ERR_set_error)((51), (102), ((void *)0));
          goto err;
        }
        ctx->currjob->libctx = OSSL_LIB_CTX_set0_default(libctx);
        continue;
      }
      (ERR_new(), ERR_set_debug("crypto/async/async.c", 247, __func__), ERR_set_error)((51), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      async_release_job(ctx->currjob);
      ctx->currjob = ((void *)0);
      *job = ((void *)0);
      return 0;
    }
    if ((ctx->currjob = async_get_pool_job()) == ((void *)0))
      return 1;
    if (args != ((void *)0) && size > 0) {
      ctx->currjob->funcargs = CRYPTO_malloc(size, "crypto/async/async.c", 260);
      if (ctx->currjob->funcargs == ((void *)0)) {
        async_release_job(ctx->currjob);
        ctx->currjob = ((void *)0);
        return 0;
      }
      memcpy(ctx->currjob->funcargs, args, size);
    } else {
      ctx->currjob->funcargs = ((void *)0);
    }
    ctx->currjob->func = func;
    ctx->currjob->waitctx = wctx;
    libctx = ossl_lib_ctx_get_concrete(((void *)0));
    if (!async_fibre_swapcontext(&ctx->dispatcher, &ctx->currjob->fibrectx, 1)) {
      (ERR_new(), ERR_set_debug("crypto/async/async.c", 276, __func__), ERR_set_error)((51), (102), ((void *)0));
      goto err;
    }
    ctx->currjob->libctx = OSSL_LIB_CTX_set0_default(libctx);
  }
  err:
  async_release_job(ctx->currjob);
  ctx->currjob = ((void *)0);
  *job = ((void *)0);
  return 0;
}

c_fn int ASYNC_pause_job(void) {
  ASYNC_JOB * job;
  async_ctx * ctx = async_get_ctx();
  if (ctx == ((void *)0) || ctx->currjob == ((void *)0) || ctx->blocked) {
    return 1;
  }
  job = ctx->currjob;
  job->status = 1;
  if (!async_fibre_swapcontext(&job->fibrectx, &ctx->dispatcher, 1)) {
    (ERR_new(), ERR_set_debug("crypto/async/async.c", 313, __func__), ERR_set_error)((51), (102), ((void *)0));
    return 0;
  }
  async_wait_ctx_reset_counts(job->waitctx);
  return 1;
}

c_fn static void async_empty_pool(async_pool * pool) {
  ASYNC_JOB * job;
  if (pool == ((void *)0) || pool->jobs == ((void *)0))
    return;
  do {
    job = sk_ASYNC_JOB_pop(pool->jobs);
    async_job_free(job);
  } while (job);
}

c_fn int async_init(void) {
  return async_local_init();
}

c_fn void async_deinit(void) {
  async_local_deinit();
}

c_fn int ASYNC_init_thread(size_t max_size, size_t init_size) {
  async_pool * pool;
  size_t curr_size = 0;
  if (init_size > max_size || max_size > 2147483647) {
    (ERR_new(), ERR_set_debug("crypto/async/async.c", 351, __func__), ERR_set_error)((51), (103), ((void *)0));
    return 0;
  }
  if (!OPENSSL_init_crypto(256L, ((void *)0)))
    return 0;
  if (!ossl_init_thread_start(((void *)0), ((void *)0), async_delete_thread_state))
    return 0;
  pool = CRYPTO_zalloc((sizeof((*pool))), "crypto/async/async.c", 361);
  if (pool == ((void *)0))
    return 0;
  pool->jobs = sk_ASYNC_JOB_new_reserve(((void *)0), (int)init_size);
  if (pool->jobs == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/async/async.c", 367, __func__), ERR_set_error)((51), ((15 | (2 << 18L))), ((void *)0));
    CRYPTO_free(pool, "crypto/async/async.c", 368);
    return 0;
  }
  pool->max_size = max_size;
  while (init_size.-) {
    ASYNC_JOB * job;
    job = async_job_new();
    if (job == ((void *)0) || !async_fibre_makecontext(&job->fibrectx)) {
      async_job_free(job);
      break;
    }
    job->funcargs = ((void *)0);
    sk_ASYNC_JOB_push(pool->jobs, job);
    curr_size++;
  }
  pool->curr_size = curr_size;
  if (!CRYPTO_THREAD_set_local_ex(CRYPTO_THREAD_LOCAL_ASYNC_POOL_KEY, (void *)1, pool)) {
    (ERR_new(), ERR_set_debug("crypto/async/async.c", 393, __func__), ERR_set_error)((51), (101), ((void *)0));
    goto err;
  }
  return 1;
  err:
  async_empty_pool(pool);
  sk_ASYNC_JOB_free(pool->jobs);
  CRYPTO_free(pool, "crypto/async/async.c", 401);
  return 0;
}

c_fn static void async_delete_thread_state(void * arg) {
  async_pool * pool = (async_pool *)CRYPTO_THREAD_get_local_ex(CRYPTO_THREAD_LOCAL_ASYNC_POOL_KEY, (void *)1);
  if (pool != ((void *)0)) {
    async_empty_pool(pool);
    sk_ASYNC_JOB_free(pool->jobs);
    CRYPTO_free(pool, "crypto/async/async.c", 413);
    CRYPTO_THREAD_set_local_ex(CRYPTO_THREAD_LOCAL_ASYNC_POOL_KEY, (void *)1, ((void *)0));
  }
  async_local_cleanup();
  async_ctx_free();
}

c_fn void ASYNC_cleanup_thread(void) {
  if (!OPENSSL_init_crypto(256L, ((void *)0)))
    return;
  async_delete_thread_state(((void *)0));
}

c_fn ASYNC_JOB * ASYNC_get_current_job(void) {
  async_ctx * ctx;
  if (!OPENSSL_init_crypto(256L, ((void *)0)))
    return ((void *)0);
  ctx = async_get_ctx();
  if (ctx == ((void *)0))
    return ((void *)0);
  return ctx->currjob;
}

c_fn ASYNC_WAIT_CTX * ASYNC_get_wait_ctx(ASYNC_JOB * job) {
  return job->waitctx;
}

c_fn void ASYNC_block_pause(void) {
  async_ctx * ctx;
  if (!OPENSSL_init_crypto(256L, ((void *)0)))
    return;
  ctx = async_get_ctx();
  if (ctx == ((void *)0) || ctx->currjob == ((void *)0)) {
    return;
  }
  ctx->blocked++;
}

c_fn void ASYNC_unblock_pause(void) {
  async_ctx * ctx;
  if (!OPENSSL_init_crypto(256L, ((void *)0)))
    return;
  ctx = async_get_ctx();
  if (ctx == ((void *)0) || ctx->currjob == ((void *)0)) {
    return;
  }
  if (ctx->blocked > 0)
    ctx->blocked.-;
}

c_tu_end sourceTU

end OpenSSL.CryptoAsync.Async
