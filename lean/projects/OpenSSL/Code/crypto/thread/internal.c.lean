import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoThread.Internal

open C99

c_tu_begin sourceTU "crypto/thread/internal.c"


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

c_proto CRYPTO_THREAD * ossl_crypto_thread_native_start(CRYPTO_THREAD_ROUTINE routine, void * data, int joinable);

c_proto int ossl_crypto_thread_native_join(CRYPTO_THREAD * thread, CRYPTO_THREAD_RETVAL * retval);

c_proto int ossl_crypto_thread_native_clean(CRYPTO_THREAD * thread);

c_proto void * ossl_lib_ctx_get_data(OSSL_LIB_CTX * arg0, int arg1);

c_proto void ossl_threads_ctx_free(void * arg0);

c_struct openssl_threads_st {
  uint64_t max_threads;
  uint64_t active_threads;
  CRYPTO_MUTEX * lock;
  CRYPTO_CONDVAR * cond_finished;
};

c_typedef struct openssl_threads_st OSSL_LIB_CTX_THREADS;

c_fn static inline uint64_t _ossl_get_avail_threads(OSSL_LIB_CTX_THREADS * tdata) {
  return tdata->max_threads - tdata->active_threads;
}

c_fn uint64_t ossl_get_avail_threads(OSSL_LIB_CTX * ctx) {
  uint64_t retval = 0;
  OSSL_LIB_CTX_THREADS * tdata = ossl_lib_ctx_get_data(ctx, 19);
  ;
  if (tdata == ((void *)0))
    return retval;
  ossl_crypto_mutex_lock(tdata->lock);
  retval = _ossl_get_avail_threads(tdata);
  ossl_crypto_mutex_unlock(tdata->lock);
  return retval;
}

c_fn void * ossl_crypto_thread_start(OSSL_LIB_CTX * ctx, CRYPTO_THREAD_ROUTINE start, void * data) {
  CRYPTO_THREAD * thread;
  OSSL_LIB_CTX_THREADS * tdata = ossl_lib_ctx_get_data(ctx, 19);
  ;
  if (tdata == ((void *)0))
    return ((void *)0);
  ossl_crypto_mutex_lock(tdata->lock);
  if (tdata == ((void *)0) || tdata->max_threads == 0) {
    ossl_crypto_mutex_unlock(tdata->lock);
    return ((void *)0);
  }
  while (_ossl_get_avail_threads(tdata) == 0)
    ossl_crypto_condvar_wait(tdata->cond_finished, tdata->lock);
  tdata->active_threads++;
  ossl_crypto_mutex_unlock(tdata->lock);
  thread = ossl_crypto_thread_native_start(start, data, 1);
  if (thread == ((void *)0)) {
    ossl_crypto_mutex_lock(tdata->lock);
    tdata->active_threads.-;
    ossl_crypto_mutex_unlock(tdata->lock);
    goto fail;
  }
  thread->ctx = ctx;
  fail:
  return (void *)thread;
}

c_fn int ossl_crypto_thread_join(void * vhandle, CRYPTO_THREAD_RETVAL * retval) {
  CRYPTO_THREAD * handle = vhandle;
  OSSL_LIB_CTX_THREADS * tdata;
  if (vhandle == ((void *)0))
    return 0;
  tdata = ossl_lib_ctx_get_data(handle->ctx, 19);
  ;
  if (tdata == ((void *)0))
    return 0;
  if (ossl_crypto_thread_native_join(handle, retval) == 0)
    return 0;
  ossl_crypto_mutex_lock(tdata->lock);
  tdata->active_threads.-;
  ossl_crypto_condvar_signal(tdata->cond_finished);
  ossl_crypto_mutex_unlock(tdata->lock);
  return 1;
}

c_fn int ossl_crypto_thread_clean(void * vhandle) {
  CRYPTO_THREAD * handle = vhandle;
  return ossl_crypto_thread_native_clean(handle);
}

c_fn void * ossl_threads_ctx_new(OSSL_LIB_CTX * ctx) {
  struct openssl_threads_st * t = CRYPTO_zalloc((sizeof((*t))), "crypto/thread/internal.c", 129);
  if (t == ((void *)0))
    return ((void *)0);
  t->lock = ossl_crypto_mutex_new();
  t->cond_finished = ossl_crypto_condvar_new();
  if (t->lock == ((void *)0) || t->cond_finished == ((void *)0))
    goto fail;
  return t;
  fail:
  ossl_threads_ctx_free((void *)t);
  return ((void *)0);
}

c_fn void ossl_threads_ctx_free(void * vdata) {
  OSSL_LIB_CTX_THREADS * t = (OSSL_LIB_CTX_THREADS *)vdata;
  if (t == ((void *)0))
    return;
  ossl_crypto_mutex_free(&t->lock);
  ossl_crypto_condvar_free(&t->cond_finished);
  CRYPTO_free(t, "crypto/thread/internal.c", 156);
}

c_tu_end sourceTU

end OpenSSL.CryptoThread.Internal
