import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoThread.Arch

open C99

c_tu_begin sourceTU "crypto/thread/arch.c"


c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd struct crypto_mutex_st;

c_typedef struct crypto_mutex_st CRYPTO_MUTEX;

c_fwd struct crypto_condvar_st;

c_typedef struct crypto_condvar_st CRYPTO_CONDVAR;

c_proto CRYPTO_MUTEX * ossl_crypto_mutex_new(void);

c_proto void ossl_crypto_mutex_lock(CRYPTO_MUTEX * mutex);

c_proto void ossl_crypto_mutex_unlock(CRYPTO_MUTEX * mutex);

c_proto void ossl_crypto_mutex_free(CRYPTO_MUTEX * * mutex);

c_proto CRYPTO_CONDVAR * ossl_crypto_condvar_new(void);

c_proto void ossl_crypto_condvar_wait(CRYPTO_CONDVAR * cv, CRYPTO_MUTEX * mutex);

c_proto void ossl_crypto_condvar_signal(CRYPTO_CONDVAR * cv);

c_proto void ossl_crypto_condvar_free(CRYPTO_CONDVAR * * cv);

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

c_proto int ossl_crypto_thread_native_spawn(CRYPTO_THREAD * thread);

c_proto int ossl_crypto_thread_native_perform_join(CRYPTO_THREAD * thread, CRYPTO_THREAD_RETVAL * retval);

c_fn CRYPTO_THREAD * ossl_crypto_thread_native_start(CRYPTO_THREAD_ROUTINE routine, void * data, int joinable) {
  CRYPTO_THREAD * handle;
  if (routine == ((void *)0))
    return ((void *)0);
  handle = CRYPTO_zalloc((sizeof((*handle))), "crypto/thread/arch.c", 21);
  if (handle == ((void *)0))
    return ((void *)0);
  if ((handle->lock = ossl_crypto_mutex_new()) == ((void *)0))
    goto fail;
  if ((handle->statelock = ossl_crypto_mutex_new()) == ((void *)0))
    goto fail;
  if ((handle->condvar = ossl_crypto_condvar_new()) == ((void *)0))
    goto fail;
  handle->data = data;
  handle->routine = routine;
  handle->joinable = joinable;
  if (ossl_crypto_thread_native_spawn(handle) == 1)
    return handle;
  fail:
  ossl_crypto_condvar_free(&handle->condvar);
  ossl_crypto_mutex_free(&handle->statelock);
  ossl_crypto_mutex_free(&handle->lock);
  CRYPTO_free(handle, "crypto/thread/arch.c", 43);
  return ((void *)0);
}

c_fn int ossl_crypto_thread_native_join(CRYPTO_THREAD * thread, CRYPTO_THREAD_RETVAL * retval) {
  uint64_t req_state_mask;
  if (thread == ((void *)0))
    return 0;
  ossl_crypto_mutex_lock(thread->statelock);
  req_state_mask = (1UL << 0) | (1UL << 2);
  while (!((thread)->state & (req_state_mask)))
    ossl_crypto_condvar_wait(thread->condvar, thread->statelock);
  if (((thread)->state & ((1UL << 2))))
    goto pass;
  while (((thread)->state & ((1UL << 1)))) {
    if (!((thread)->state & ((1UL << 2))))
      ossl_crypto_condvar_wait(thread->condvar, thread->statelock);
    if (((thread)->state & ((1UL << 2))))
      goto pass;
  }
  do {
    (thread)->state |= ((1UL << 1));
  } while ((void)0, 0);
  ossl_crypto_mutex_unlock(thread->statelock);
  if (ossl_crypto_thread_native_perform_join(thread, retval) == 0)
    goto fail;
  ossl_crypto_mutex_lock(thread->statelock);
  pass:
  do {
    (thread)->state &= ~(((1UL << 2)) << 16);
  } while ((void)0, 0);
  do {
    (thread)->state |= ((1UL << 2));
  } while ((void)0, 0);
  ossl_crypto_condvar_signal(thread->condvar);
  ossl_crypto_mutex_unlock(thread->statelock);
  if (retval != ((void *)0))
    *retval = thread->retval;
  return 1;
  fail:
  ossl_crypto_mutex_lock(thread->statelock);
  do {
    (thread)->state |= (((1UL << 2)) << 16);
  } while ((void)0, 0);
  do {
    (thread)->state &= ~((1UL << 1));
  } while ((void)0, 0);
  ossl_crypto_condvar_signal(thread->condvar);
  ossl_crypto_mutex_unlock(thread->statelock);
  return 0;
}

c_fn int ossl_crypto_thread_native_clean(CRYPTO_THREAD * handle) {
  uint64_t req_state_mask;
  if (handle == ((void *)0))
    return 0;
  req_state_mask = 0;
  req_state_mask |= (1UL << 0);
  req_state_mask |= (1UL << 2);
  ossl_crypto_mutex_lock(handle->statelock);
  if (((handle)->state & (req_state_mask)) == 0) {
    ossl_crypto_mutex_unlock(handle->statelock);
    return 0;
  }
  ossl_crypto_mutex_unlock(handle->statelock);
  ossl_crypto_mutex_free(&handle->lock);
  ossl_crypto_mutex_free(&handle->statelock);
  ossl_crypto_condvar_free(&handle->condvar);
  CRYPTO_free(handle->handle, "crypto/thread/arch.c", 128);
  CRYPTO_free(handle, "crypto/thread/arch.c", 129);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoThread.Arch
