import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsyncArch.AsyncPosix

open C99

c_tu_begin sourceTU "crypto/async/arch/async_posix.c"


c_typedef unsigned long size_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef struct {
  unsigned long __val[16];
} __sigset_t;

c_typedef __sigset_t sigset_t;

c_typedef __uint64_t uint64_t;

c_fwd struct ossl_init_settings_st;

c_typedef struct ossl_init_settings_st OPENSSL_INIT_SETTINGS;

c_typedef void CRYPTO_RWLOCK;

c_proto CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_proto void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int OPENSSL_init_crypto(uint64_t opts, const OPENSSL_INIT_SETTINGS * settings);

c_typedef long __jmp_buf[8];

c_struct __jmp_buf_tag {
  __jmp_buf __jmpbuf;
  int __mask_was_saved;
  __sigset_t __saved_mask;
};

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

c_pp "extern int getcontext(ucontext_t *) __attribute__((nothrow));"
c_proto extern int getcontext(ucontext_t * __ucp);

c_pp "extern void makecontext(ucontext_t *, void (*)(void), int, ...) __attribute__((nothrow));"
c_proto extern void makecontext(ucontext_t * __ucp, void (*__func)(void), int __argc, ...);

c_typedef struct __jmp_buf_tag jmp_buf[1];

c_struct async_fibre_st {
  ucontext_t fibre;
  jmp_buf env;
  int env_init;
};

c_typedef struct async_fibre_st async_fibre;

c_typedef void * (*ASYNC_stack_alloc_fn)(size_t *);

c_typedef void (*ASYNC_stack_free_fn)(void *);

c_proto void async_start_func(void);

c_global static CRYPTO_RWLOCK * async_mem_lock;

c_proto static void * async_stack_alloc(size_t * num);

c_proto static void async_stack_free(void * addr);

c_fn int async_local_init(void) {
  async_mem_lock = CRYPTO_THREAD_lock_new();
  return async_mem_lock != ((void *)0);
}

c_fn void async_local_deinit(void) {
  CRYPTO_THREAD_lock_free(async_mem_lock);
}

c_global static int allow_customize = 1;

c_global static ASYNC_stack_alloc_fn stack_alloc_impl = async_stack_alloc;

c_global static ASYNC_stack_free_fn stack_free_impl = async_stack_free;

c_fn int ASYNC_is_capable(void) {
  ucontext_t ctx;
  return getcontext(&ctx) == 0;
}

c_fn int ASYNC_set_mem_functions(ASYNC_stack_alloc_fn alloc_fn, ASYNC_stack_free_fn free_fn) {
  OPENSSL_init_crypto(256L, ((void *)0));
  if (!CRYPTO_THREAD_write_lock(async_mem_lock))
    return 0;
  if (!allow_customize) {
    CRYPTO_THREAD_unlock(async_mem_lock);
    return 0;
  }
  CRYPTO_THREAD_unlock(async_mem_lock);
  if (alloc_fn != ((void *)0))
    stack_alloc_impl = alloc_fn;
  if (free_fn != ((void *)0))
    stack_free_impl = free_fn;
  return 1;
}

c_fn void ASYNC_get_mem_functions(ASYNC_stack_alloc_fn * alloc_fn, ASYNC_stack_free_fn * free_fn) {
  if (alloc_fn != ((void *)0))
    *alloc_fn = stack_alloc_impl;
  if (free_fn != ((void *)0))
    *free_fn = stack_free_impl;
}

c_fn static void * async_stack_alloc(size_t * num) {
  return CRYPTO_malloc(*num, "crypto/async/arch/async_posix.c", 84);
}

c_fn static void async_stack_free(void * addr) {
  CRYPTO_free(addr, "crypto/async/arch/async_posix.c", 89);
}

c_fn void async_local_cleanup(void) {
}

c_fn int async_fibre_makecontext(async_fibre * fibre) {
  fibre->env_init = 0;
  if (getcontext(&fibre->fibre) == 0) {
    size_t num = 32768;
    if (allow_customize) {
      if (!CRYPTO_THREAD_write_lock(async_mem_lock))
        return 0;
      allow_customize = 0;
      CRYPTO_THREAD_unlock(async_mem_lock);
    }
    fibre->fibre.uc_stack.ss_sp = stack_alloc_impl(&num);
    if (fibre->fibre.uc_stack.ss_sp != ((void *)0)) {
      fibre->fibre.uc_stack.ss_size = num;
      fibre->fibre.uc_link = ((void *)0);
      makecontext(&fibre->fibre, async_start_func, 0);
      return 1;
    }
  } else {
    fibre->fibre.uc_stack.ss_sp = ((void *)0);
  }
  return 0;
}

c_fn void async_fibre_free(async_fibre * fibre) {
  stack_free_impl(fibre->fibre.uc_stack.ss_sp);
  fibre->fibre.uc_stack.ss_sp = ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoAsyncArch.AsyncPosix
