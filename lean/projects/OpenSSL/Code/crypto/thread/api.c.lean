import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoThread.Api

open C99

c_tu_begin sourceTU "crypto/thread/api.c"

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct crypto_mutex_st;

c_typedef struct crypto_mutex_st CRYPTO_MUTEX;

c_fwd struct crypto_condvar_st;

c_typedef struct crypto_condvar_st CRYPTO_CONDVAR;

c_proto void ossl_crypto_mutex_lock(CRYPTO_MUTEX * mutex);

c_proto void ossl_crypto_mutex_unlock(CRYPTO_MUTEX * mutex);

c_proto void * ossl_lib_ctx_get_data(OSSL_LIB_CTX * arg0, int arg1);

c_struct openssl_threads_st {
  uint64_t max_threads;
  uint64_t active_threads;
  CRYPTO_MUTEX * lock;
  CRYPTO_CONDVAR * cond_finished;
};

c_typedef struct openssl_threads_st OSSL_LIB_CTX_THREADS;

c_fn uint32_t OSSL_get_thread_support_flags(void) {
  int support = 0;
  support |= (1U << 0);
  support |= (1U << 1);
  return support;
}

c_fn uint64_t OSSL_get_max_threads(OSSL_LIB_CTX * ctx) {
  uint64_t ret = 0;
  OSSL_LIB_CTX_THREADS * tdata = ossl_lib_ctx_get_data(ctx, 19);
  ;
  if (tdata == ((void *)0))
    goto fail;
  ossl_crypto_mutex_lock(tdata->lock);
  ret = tdata->max_threads;
  ossl_crypto_mutex_unlock(tdata->lock);
  fail:
  return ret;
}

c_fn int OSSL_set_max_threads(OSSL_LIB_CTX * ctx, uint64_t max_threads) {
  OSSL_LIB_CTX_THREADS * tdata;
  tdata = ossl_lib_ctx_get_data(ctx, 19);
  ;
  if (tdata == ((void *)0))
    return 0;
  ossl_crypto_mutex_lock(tdata->lock);
  tdata->max_threads = max_threads;
  ossl_crypto_mutex_unlock(tdata->lock);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoThread.Api
