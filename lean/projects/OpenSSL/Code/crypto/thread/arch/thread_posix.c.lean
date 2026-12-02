import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoThreadArch.ThreadPosix

open C99

c_tu_begin sourceTU "crypto/thread/arch/thread_posix.c"


c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __time_t;

c_typedef long __syscall_slong_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_struct timespec {
  __time_t tv_sec;
  __syscall_slong_t tv_nsec;
};

c_typedef union {
  unsigned long long __value64;
  struct {
    unsigned int __low;
    unsigned int __high;
  } __value32;
} __atomic_wide_counter;

c_struct __pthread_internal_list {
  struct __pthread_internal_list * __prev;
  struct __pthread_internal_list * __next;
};

c_typedef struct __pthread_internal_list __pthread_list_t;

c_struct __pthread_mutex_s {
  int __lock;
  unsigned int __count;
  int __owner;
  unsigned int __nusers;
  int __kind;
  short __spins;
  short __unused;
  __pthread_list_t __list;
};

c_struct __pthread_cond_s {
  __atomic_wide_counter __wseq;
  __atomic_wide_counter __g1_start;
  unsigned int __g_size[2];
  unsigned int __g1_orig_size;
  unsigned int __wrefs;
  unsigned int __g_signals[2];
  unsigned int __unused_initialized_1;
  unsigned int __unused_initialized_2;
};

c_typedef unsigned long pthread_t;

c_typedef union {
  char __size[4];
  int __align;
} pthread_mutexattr_t;

c_typedef union {
  char __size[4];
  int __align;
} pthread_condattr_t;

c_union pthread_attr_t {
  char __size[56];
  long __align;
};

c_typedef union pthread_attr_t pthread_attr_t;

c_typedef union {
  struct __pthread_mutex_s __data;
  char __size[40];
  long __align;
} pthread_mutex_t;

c_typedef union {
  struct __pthread_cond_s __data;
  char __size[48];
  long long __align;
} pthread_cond_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "void OPENSSL_die(const char *, const char *, int) __attribute__((noreturn));"
c_proto void OPENSSL_die(const char * assertion, const char * file, int line);

c_enum { PTHREAD_CREATE_JOINABLE, PTHREAD_CREATE_DETACHED };

c_pp "extern int pthread_create(pthread_t *restrict, const pthread_attr_t *restrict, void *(*)(void *), void *restrict) __attribute__((nothrow, nonnull(1, 3)));"
c_proto extern int pthread_create(pthread_t * __newthread, const pthread_attr_t * __attr, void * (*__start_routine)(void *), void * __arg);

c_pp "extern void pthread_exit(void *) __attribute__((noreturn));"
c_proto extern void pthread_exit(void * __retval);

c_proto extern int pthread_join(pthread_t __th, void * * __thread_return);

c_pp "extern pthread_t pthread_self(void) __attribute__((nothrow, const));"
c_proto extern pthread_t pthread_self(void);

c_pp "extern int pthread_equal(pthread_t, pthread_t) __attribute__((nothrow, const));"
c_proto extern int pthread_equal(pthread_t __thread1, pthread_t __thread2);

c_pp "extern int pthread_attr_init(pthread_attr_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_attr_init(pthread_attr_t * __attr);

c_pp "extern int pthread_attr_destroy(pthread_attr_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_attr_destroy(pthread_attr_t * __attr);

c_pp "extern int pthread_attr_setdetachstate(pthread_attr_t *, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_attr_setdetachstate(pthread_attr_t * __attr, int __detachstate);

c_pp "extern int pthread_mutex_init(pthread_mutex_t *, const pthread_mutexattr_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_mutex_init(pthread_mutex_t * __mutex, const pthread_mutexattr_t * __mutexattr);

c_pp "extern int pthread_mutex_destroy(pthread_mutex_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_mutex_destroy(pthread_mutex_t * __mutex);

c_pp "extern int pthread_mutex_trylock(pthread_mutex_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_mutex_trylock(pthread_mutex_t * __mutex);

c_pp "extern int pthread_mutex_lock(pthread_mutex_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_mutex_lock(pthread_mutex_t * __mutex);

c_pp "extern int pthread_mutex_unlock(pthread_mutex_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_mutex_unlock(pthread_mutex_t * __mutex);

c_pp "extern int pthread_cond_init(pthread_cond_t *restrict, const pthread_condattr_t *restrict) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_cond_init(pthread_cond_t * __cond, const pthread_condattr_t * __cond_attr);

c_pp "extern int pthread_cond_destroy(pthread_cond_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_cond_destroy(pthread_cond_t * __cond);

c_pp "extern int pthread_cond_signal(pthread_cond_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_cond_signal(pthread_cond_t * __cond);

c_pp "extern int pthread_cond_broadcast(pthread_cond_t *) __attribute__((nothrow, nonnull(1)));"
c_proto extern int pthread_cond_broadcast(pthread_cond_t * __cond);

c_pp "extern int pthread_cond_wait(pthread_cond_t *restrict, pthread_mutex_t *restrict) __attribute__((nonnull(1, 2)));"
c_proto extern int pthread_cond_wait(pthread_cond_t * __cond, pthread_mutex_t * __mutex);

c_pp "extern int pthread_cond_timedwait(pthread_cond_t *restrict, pthread_mutex_t *restrict, const struct timespec *restrict) __attribute__((nonnull(1, 2, 3)));"
c_proto extern int pthread_cond_timedwait(pthread_cond_t * __cond, pthread_mutex_t * __mutex, const struct timespec * __abstime);

c_pp "extern inline int pthread_equal(pthread_t, pthread_t) __attribute__((const, gnu_inline, nothrow));"
c_pp "extern inline __attribute__((gnu_inline)) int pthread_equal(pthread_t __thread1, pthread_t __thread2) {"
c_pp "  return __thread1 == __thread2;"
c_pp "}"

c_typedef struct {
  uint64_t t;
} OSSL_TIME;

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_ticks2time(uint64_t ticks) {
  OSSL_TIME r;
  r.t = ticks;
  return r;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t ossl_time2ticks(OSSL_TIME t) {
  return t.t;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_infinite(void) {
  return ossl_ticks2time(~(uint64_t)0);
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_time_compare(OSSL_TIME a, OSSL_TIME b) {
  if (a.t > b.t)
    return 1;
  if (a.t < b.t)
    return -1;
  return 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_time_is_infinite(OSSL_TIME t) {
  return ossl_time_compare(t, ossl_time_infinite()) == 0;
}

c_fwd struct crypto_mutex_st;

c_typedef struct crypto_mutex_st CRYPTO_MUTEX;

c_fwd struct crypto_condvar_st;

c_typedef struct crypto_condvar_st CRYPTO_CONDVAR;

c_proto void ossl_crypto_mutex_lock(CRYPTO_MUTEX * mutex);

c_proto void ossl_crypto_mutex_unlock(CRYPTO_MUTEX * mutex);

c_proto void ossl_crypto_condvar_broadcast(CRYPTO_CONDVAR * cv);

c_typedef uint32_t CRYPTO_THREAD_RETVAL;

c_typedef CRYPTO_THREAD_RETVAL (*CRYPTO_THREAD_ROUTINE)(void *);

c_struct crypto_thread_st {
  uint32_t state;
  void * data;
  CRYPTO_THREAD_ROUTINE routine;
  CRYPTO_THREAD_RETVAL retval;
  void * handle;
  CRYPTO_MUTEX * lock;
  CRYPTO_MUTEX * statelock;
  CRYPTO_CONDVAR * condvar;
  unsigned long thread_id;
  int joinable;
  OSSL_LIB_CTX * ctx;
};

c_typedef struct crypto_thread_st CRYPTO_THREAD;

c_fn static void * thread_start_thunk(void * vthread) {
  CRYPTO_THREAD * thread;
  CRYPTO_THREAD_RETVAL ret;
  thread = (CRYPTO_THREAD *)vthread;
  ret = thread->routine(thread->data);
  ossl_crypto_mutex_lock(thread->statelock);
  do {
    (thread)->state |= ((1UL << 0));
  } while ((void)0, 0);
  thread->retval = ret;
  ossl_crypto_condvar_broadcast(thread->condvar);
  ossl_crypto_mutex_unlock(thread->statelock);
  return ((void *)0);
}

c_fn int ossl_crypto_thread_native_spawn(CRYPTO_THREAD * thread) {
  int ret;
  pthread_attr_t attr;
  pthread_t * handle;
  handle = CRYPTO_zalloc((sizeof((*handle))), "crypto/thread/arch/thread_posix.c", 41);
  if (handle == ((void *)0))
    goto fail;
  pthread_attr_init(&attr);
  if (!thread->joinable)
    pthread_attr_setdetachstate(&attr, PTHREAD_CREATE_DETACHED);
  ret = pthread_create(handle, &attr, thread_start_thunk, thread);
  pthread_attr_destroy(&attr);
  if (ret != 0)
    goto fail;
  thread->handle = handle;
  return 1;
  fail:
  thread->handle = ((void *)0);
  CRYPTO_free(handle, "crypto/thread/arch/thread_posix.c", 59);
  return 0;
}

c_fn int ossl_crypto_thread_native_perform_join(CRYPTO_THREAD * thread, CRYPTO_THREAD_RETVAL * retval) {
  void * thread_retval;
  pthread_t * handle;
  if (thread == ((void *)0) || thread->handle == ((void *)0))
    return 0;
  handle = (pthread_t *)thread->handle;
  if (pthread_join(*handle, &thread_retval) != 0)
    return 0;
  if (thread_retval != ((void *)0))
    return 0;
  return 1;
}

c_fn int ossl_crypto_thread_native_exit(void) {
  pthread_exit(((void *)0));
  return 1;
}

c_fn int ossl_crypto_thread_native_is_self(CRYPTO_THREAD * thread) {
  return pthread_equal(*(pthread_t *)thread->handle, pthread_self());
}

c_fn CRYPTO_MUTEX * ossl_crypto_mutex_new(void) {
  pthread_mutex_t * mutex;
  if ((mutex = CRYPTO_zalloc((sizeof((*mutex))), "crypto/thread/arch/thread_posix.c", 100)) == ((void *)0))
    return ((void *)0);
  if (pthread_mutex_init(mutex, ((void *)0)) != 0) {
    CRYPTO_free(mutex, "crypto/thread/arch/thread_posix.c", 103);
    return ((void *)0);
  }
  return (CRYPTO_MUTEX *)mutex;
}

c_fn int ossl_crypto_mutex_try_lock(CRYPTO_MUTEX * mutex) {
  pthread_mutex_t * mutex_p;
  mutex_p = (pthread_mutex_t *)mutex;
  if (pthread_mutex_trylock(mutex_p) == 16)
    return 0;
  return 1;
}

c_fn void ossl_crypto_mutex_lock(CRYPTO_MUTEX * mutex) {
  int rc;
  pthread_mutex_t * mutex_p;
  mutex_p = (pthread_mutex_t *)mutex;
  rc = pthread_mutex_lock(mutex_p);
  (void)((rc == 0) ? 0 : (OPENSSL_die("assertion failed: rc == 0", "crypto/thread/arch/thread_posix.c", 128), 1));
}

c_fn void ossl_crypto_mutex_unlock(CRYPTO_MUTEX * mutex) {
  int rc;
  pthread_mutex_t * mutex_p;
  mutex_p = (pthread_mutex_t *)mutex;
  rc = pthread_mutex_unlock(mutex_p);
  (void)((rc == 0) ? 0 : (OPENSSL_die("assertion failed: rc == 0", "crypto/thread/arch/thread_posix.c", 138), 1));
}

c_fn void ossl_crypto_mutex_free(CRYPTO_MUTEX * * mutex) {
  pthread_mutex_t * * mutex_p;
  if (mutex == ((void *)0))
    return;
  mutex_p = (pthread_mutex_t * *)mutex;
  if (*mutex_p != ((void *)0))
    pthread_mutex_destroy(*mutex_p);
  CRYPTO_free(*mutex_p, "crypto/thread/arch/thread_posix.c", 151);
  *mutex = ((void *)0);
}

c_fn CRYPTO_CONDVAR * ossl_crypto_condvar_new(void) {
  pthread_cond_t * cv_p;
  if ((cv_p = CRYPTO_zalloc((sizeof((*cv_p))), "crypto/thread/arch/thread_posix.c", 159)) == ((void *)0))
    return ((void *)0);
  if (pthread_cond_init(cv_p, ((void *)0)) != 0) {
    CRYPTO_free(cv_p, "crypto/thread/arch/thread_posix.c", 162);
    return ((void *)0);
  }
  return (CRYPTO_CONDVAR *)cv_p;
}

c_fn void ossl_crypto_condvar_wait(CRYPTO_CONDVAR * cv, CRYPTO_MUTEX * mutex) {
  pthread_cond_t * cv_p;
  pthread_mutex_t * mutex_p;
  cv_p = (pthread_cond_t *)cv;
  mutex_p = (pthread_mutex_t *)mutex;
  pthread_cond_wait(cv_p, mutex_p);
}

c_fn void ossl_crypto_condvar_wait_timeout(CRYPTO_CONDVAR * cv, CRYPTO_MUTEX * mutex, OSSL_TIME deadline) {
  pthread_cond_t * cv_p = (pthread_cond_t *)cv;
  pthread_mutex_t * mutex_p = (pthread_mutex_t *)mutex;
  if (ossl_time_is_infinite(deadline)) {
    pthread_cond_wait(cv_p, mutex_p);
  } else {
    struct timespec deadline_ts;
    deadline_ts.tv_sec = (ossl_time2ticks(deadline) / ((uint64_t)1000000000));
    deadline_ts.tv_nsec = (ossl_time2ticks(deadline) % ((uint64_t)1000000000)) / (((((uint64_t)1000000000) / 1000) / 1000) / 1000);
    pthread_cond_timedwait(cv_p, mutex_p, &deadline_ts);
  }
}

c_fn void ossl_crypto_condvar_broadcast(CRYPTO_CONDVAR * cv) {
  pthread_cond_t * cv_p;
  cv_p = (pthread_cond_t *)cv;
  pthread_cond_broadcast(cv_p);
}

c_fn void ossl_crypto_condvar_signal(CRYPTO_CONDVAR * cv) {
  pthread_cond_t * cv_p;
  cv_p = (pthread_cond_t *)cv;
  pthread_cond_signal(cv_p);
}

c_fn void ossl_crypto_condvar_free(CRYPTO_CONDVAR * * cv) {
  pthread_cond_t * * cv_p;
  if (cv == ((void *)0))
    return;
  cv_p = (pthread_cond_t * *)cv;
  if (*cv_p != ((void *)0))
    pthread_cond_destroy(*cv_p);
  CRYPTO_free(*cv_p, "crypto/thread/arch/thread_posix.c", 229);
  *cv_p = ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoThreadArch.ThreadPosix
