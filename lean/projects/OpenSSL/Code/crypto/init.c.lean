import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.Init

open C99

c_tu_begin sourceTU "crypto/init.c"

c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned int pthread_key_t;

c_typedef int pthread_once_t;

c_fwd struct ossl_init_settings_st;

c_typedef struct ossl_init_settings_st OPENSSL_INIT_SETTINGS;

c_typedef void CRYPTO_RWLOCK;

c_proto CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_proto void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_atomic_or(uint64_t * val, uint64_t op, uint64_t * ret, CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_atomic_load(uint64_t * val, uint64_t * ret, CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_secure_malloc_done(void);

c_proto void OPENSSL_thread_stop(void);

c_typedef pthread_once_t CRYPTO_ONCE;

c_typedef pthread_key_t CRYPTO_THREAD_LOCAL;

c_proto int CRYPTO_THREAD_run_once(CRYPTO_ONCE * once, void (*init)(void));

c_proto int CRYPTO_THREAD_init_local(CRYPTO_THREAD_LOCAL * key, void (*cleanup)(void *));

c_proto void * CRYPTO_THREAD_get_local(CRYPTO_THREAD_LOCAL * key);

c_proto int CRYPTO_THREAD_set_local(CRYPTO_THREAD_LOCAL * key, void * val);

c_proto int CRYPTO_THREAD_cleanup_local(CRYPTO_THREAD_LOCAL * key);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void OPENSSL_cpuid_setup(void);

c_proto int openssl_init_fork_handlers(void);

c_proto void ossl_lib_ctx_default_deinit(void);

c_proto int ossl_init_thread(void);

c_proto void ossl_cleanup_thread(void);

c_proto void ossl_trace_cleanup(void);

c_proto void ossl_rand_cleanup_int(void);

c_proto void bio_cleanup(void);

c_proto void openssl_add_all_ciphers_int(void);

c_proto void openssl_add_all_digests_int(void);

c_proto void evp_cleanup_int(void);

c_struct ossl_init_settings_st {
  char * filename;
  char * appname;
  unsigned long flags;
};

c_proto int ossl_config_int(const OPENSSL_INIT_SETTINGS * arg0);

c_proto void ossl_no_config_int(void);

c_proto void ossl_config_modules_free(void);

c_proto int async_init(void);

c_proto void async_deinit(void);

c_proto void ossl_comp_zlib_cleanup(void);

c_proto void ossl_comp_brotli_cleanup(void);

c_proto void ossl_comp_zstd_cleanup(void);

c_proto int ossl_err_load_crypto_strings(void);

c_proto void err_cleanup(void);

c_proto int err_shelve_state(void * * arg0);

c_proto void err_unshelve_state(void * arg0);

c_proto void ossl_obj_cleanup_int(void);

c_proto void ossl_store_cleanup_int(void);

c_proto void OSSL_CMP_log_close(void);

c_proto int ossl_err_load_SSL_strings(void);

c_global static int stopped = 0;

c_global static uint64_t optsdone = 0;

c_global static CRYPTO_RWLOCK * optsdone_lock = ((void *)0);

c_global static CRYPTO_RWLOCK * init_lock = ((void *)0);

c_global static CRYPTO_THREAD_LOCAL in_init_config_local;

c_global static CRYPTO_ONCE base = 0;

c_global static int base_inited = 0;

c_global static int do_global_cleanup = 0;

c_proto static int ossl_init_base(void);

c_global static int ossl_init_base_ossl_ret_ = 0;

c_fn static void ossl_init_base_ossl_(void) {
  ossl_init_base_ossl_ret_ = ossl_init_base();
}

c_fn static int ossl_init_base(void) {
  ((void)0);
  if ((optsdone_lock = CRYPTO_THREAD_lock_new()) == ((void *)0) || (init_lock = CRYPTO_THREAD_lock_new()) == ((void *)0))
    goto err;
  OPENSSL_cpuid_setup();
  if (!ossl_init_thread())
    goto err;
  if (!CRYPTO_THREAD_init_local(&in_init_config_local, ((void *)0)))
    goto err;
  base_inited = 1;
  return 1;
  err:
  ((void)0);
  CRYPTO_THREAD_lock_free(optsdone_lock);
  optsdone_lock = ((void *)0);
  CRYPTO_THREAD_lock_free(init_lock);
  init_lock = ((void *)0);
  return 0;
}

c_global static CRYPTO_ONCE load_crypto_strings = 0;

c_proto static int ossl_init_load_crypto_strings(void);

c_global static int ossl_init_load_crypto_strings_ossl_ret_ = 0;

c_fn static void ossl_init_load_crypto_strings_ossl_(void) {
  ossl_init_load_crypto_strings_ossl_ret_ = ossl_init_load_crypto_strings();
}

c_fn static int ossl_init_load_crypto_strings(void) {
  int ret = 1;
  void * err;
  if (!err_shelve_state(&err))
    return 0;
  ((void)0);
  ret = ossl_err_load_crypto_strings();
  err_unshelve_state(err);
  return ret;
}

c_proto static int ossl_init_no_load_crypto_strings(void);

c_fn static void ossl_init_no_load_crypto_strings_ossl_(void) {
  ossl_init_load_crypto_strings_ossl_ret_ = ossl_init_no_load_crypto_strings();
}

c_fn static int ossl_init_no_load_crypto_strings(void) {
  return 1;
}

c_global static CRYPTO_ONCE ssl_strings = 0;

c_proto static int ossl_init_load_ssl_strings(void);

c_global static int ossl_init_load_ssl_strings_ossl_ret_ = 0;

c_fn static void ossl_init_load_ssl_strings_ossl_(void) {
  ossl_init_load_ssl_strings_ossl_ret_ = ossl_init_load_ssl_strings();
}

c_fn static int ossl_init_load_ssl_strings(void) {
  ((void)0);
  ossl_err_load_SSL_strings();
  return 1;
}

c_proto static int ossl_init_no_load_ssl_strings(void);

c_fn static void ossl_init_no_load_ssl_strings_ossl_(void) {
  ossl_init_load_ssl_strings_ossl_ret_ = ossl_init_no_load_ssl_strings();
}

c_fn static int ossl_init_no_load_ssl_strings(void) {
  return 1;
}

c_global static CRYPTO_ONCE add_all_ciphers = 0;

c_proto static int ossl_init_add_all_ciphers(void);

c_global static int ossl_init_add_all_ciphers_ossl_ret_ = 0;

c_fn static void ossl_init_add_all_ciphers_ossl_(void) {
  ossl_init_add_all_ciphers_ossl_ret_ = ossl_init_add_all_ciphers();
}

c_fn static int ossl_init_add_all_ciphers(void) {
  ((void)0);
  openssl_add_all_ciphers_int();
  return 1;
}

c_proto static int ossl_init_no_add_all_ciphers(void);

c_fn static void ossl_init_no_add_all_ciphers_ossl_(void) {
  ossl_init_add_all_ciphers_ossl_ret_ = ossl_init_no_add_all_ciphers();
}

c_fn static int ossl_init_no_add_all_ciphers(void) {
  return 1;
}

c_global static CRYPTO_ONCE add_all_digests = 0;

c_proto static int ossl_init_add_all_digests(void);

c_global static int ossl_init_add_all_digests_ossl_ret_ = 0;

c_fn static void ossl_init_add_all_digests_ossl_(void) {
  ossl_init_add_all_digests_ossl_ret_ = ossl_init_add_all_digests();
}

c_fn static int ossl_init_add_all_digests(void) {
  ((void)0);
  openssl_add_all_digests_int();
  return 1;
}

c_proto static int ossl_init_no_add_all_digests(void);

c_fn static void ossl_init_no_add_all_digests_ossl_(void) {
  ossl_init_add_all_digests_ossl_ret_ = ossl_init_no_add_all_digests();
}

c_fn static int ossl_init_no_add_all_digests(void) {
  return 1;
}

c_global static CRYPTO_ONCE config = 0;

c_global static const OPENSSL_INIT_SETTINGS * conf_settings = ((void *)0);

c_proto static int ossl_init_config(void);

c_global static int ossl_init_config_ossl_ret_ = 0;

c_fn static void ossl_init_config_ossl_(void) {
  ossl_init_config_ossl_ret_ = ossl_init_config();
}

c_fn static int ossl_init_config(void) {
  int ret = ossl_config_int(((void *)0));
  return ret;
}

c_proto static int ossl_init_config_settings(void);

c_fn static void ossl_init_config_settings_ossl_(void) {
  ossl_init_config_ossl_ret_ = ossl_init_config_settings();
}

c_fn static int ossl_init_config_settings(void) {
  int ret = ossl_config_int(conf_settings);
  return ret;
}

c_proto static int ossl_init_no_config(void);

c_fn static void ossl_init_no_config_ossl_(void) {
  ossl_init_config_ossl_ret_ = ossl_init_no_config();
}

c_fn static int ossl_init_no_config(void) {
  ((void)0);
  ossl_no_config_int();
  return 1;
}

c_global static CRYPTO_ONCE async = 0;

c_global static int async_inited = 0;

c_proto static int ossl_init_async(void);

c_global static int ossl_init_async_ossl_ret_ = 0;

c_fn static void ossl_init_async_ossl_(void) {
  ossl_init_async_ossl_ret_ = ossl_init_async();
}

c_fn static int ossl_init_async(void) {
  ((void)0);
  if (!async_init())
    return 0;
  async_inited = 1;
  return 1;
}

c_pp "void ossl_cleanup_destructor(void) __attribute__((destructor));"
c_fn void ossl_cleanup_destructor(void) {
  if (!base_inited)
    return;
  if (!do_global_cleanup)
    return;
  if (stopped)
    return;
  stopped = 1;
  OPENSSL_thread_stop();
  CRYPTO_THREAD_lock_free(optsdone_lock);
  optsdone_lock = ((void *)0);
  CRYPTO_THREAD_lock_free(init_lock);
  init_lock = ((void *)0);
  CRYPTO_THREAD_cleanup_local(&in_init_config_local);
  ((void)0);
  ossl_comp_zlib_cleanup();
  ((void)0);
  ossl_comp_brotli_cleanup();
  ((void)0);
  ossl_comp_zstd_cleanup();
  if (async_inited) {
    ((void)0);
    async_deinit();
  }
  ((void)0);
  ossl_rand_cleanup_int();
  ((void)0);
  ossl_config_modules_free();
  ((void)0);
  ossl_store_cleanup_int();
  ((void)0);
  ossl_lib_ctx_default_deinit();
  ossl_cleanup_thread();
  ((void)0);
  bio_cleanup();
  ((void)0);
  evp_cleanup_int();
  ((void)0);
  ossl_obj_cleanup_int();
  ((void)0);
  err_cleanup();
  ((void)0);
  CRYPTO_secure_malloc_done();
  ((void)0);
  OSSL_CMP_log_close();
  ((void)0);
  ossl_trace_cleanup();
  base_inited = 0;
}

c_fn int OPENSSL_init_crypto(uint64_t opts, const OPENSSL_INIT_SETTINGS * settings) {
  uint64_t tmp;
  uint64_t optsdone_bits = opts;
  int aloaddone = 0;
  if (__builtin_expect(!!(stopped), 0)) {
    if (!(opts & 262144L))
      (ERR_new(), ERR_set_debug("crypto/init.c", 357, __func__), ERR_set_error)((15), ((261 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (__builtin_expect(!!(CRYPTO_atomic_load(&optsdone, &tmp, ((void *)0))), 1)) {
    if ((tmp & opts) == opts)
      return 1;
    aloaddone = 1;
  }
  if (__builtin_expect(!!(!(CRYPTO_THREAD_run_once(&base, ossl_init_base_ossl_) ? ossl_init_base_ossl_ret_ : 0)), 0))
    return 0;
  if (opts & 262144L)
    return 1;
  if (!aloaddone) {
    if (!CRYPTO_atomic_load(&optsdone, &tmp, optsdone_lock))
      return 0;
    if ((tmp & opts) == opts)
      return 1;
  }
  if ((opts & 1L) && !(CRYPTO_THREAD_run_once(&load_crypto_strings, ossl_init_no_load_crypto_strings_ossl_) ? ossl_init_load_crypto_strings_ossl_ret_ : 0))
    return 0;
  if ((opts & 2L) && !(CRYPTO_THREAD_run_once(&load_crypto_strings, ossl_init_load_crypto_strings_ossl_) ? ossl_init_load_crypto_strings_ossl_ret_ : 0))
    return 0;
  if ((opts & 1048576L) && !(CRYPTO_THREAD_run_once(&ssl_strings, ossl_init_no_load_ssl_strings_ossl_) ? ossl_init_load_ssl_strings_ossl_ret_ : 0))
    return 0;
  if ((opts & 2097152L) && !(CRYPTO_THREAD_run_once(&ssl_strings, ossl_init_load_ssl_strings_ossl_) ? ossl_init_load_ssl_strings_ossl_ret_ : 0))
    return 0;
  if ((opts & 16L) && !(CRYPTO_THREAD_run_once(&add_all_ciphers, ossl_init_no_add_all_ciphers_ossl_) ? ossl_init_add_all_ciphers_ossl_ret_ : 0))
    return 0;
  if ((opts & 4L) && !(CRYPTO_THREAD_run_once(&add_all_ciphers, ossl_init_add_all_ciphers_ossl_) ? ossl_init_add_all_ciphers_ossl_ret_ : 0))
    return 0;
  if ((opts & 32L) && !(CRYPTO_THREAD_run_once(&add_all_digests, ossl_init_no_add_all_digests_ossl_) ? ossl_init_add_all_digests_ossl_ret_ : 0))
    return 0;
  if ((opts & 8L) && !(CRYPTO_THREAD_run_once(&add_all_digests, ossl_init_add_all_digests_ossl_) ? ossl_init_add_all_digests_ossl_ret_ : 0))
    return 0;
  if ((opts & 131072L) && !openssl_init_fork_handlers())
    return 0;
  if ((opts & 128L) && !(CRYPTO_THREAD_run_once(&config, ossl_init_no_config_ossl_) ? ossl_init_config_ossl_ret_ : 0))
    return 0;
  if (opts & 64L) {
    int loading = CRYPTO_THREAD_get_local(&in_init_config_local) != ((void *)0);
    if (loading) {
      optsdone_bits &= ~(uint64_t)64L;
    } else {
      int ret;
      if (!CRYPTO_THREAD_set_local(&in_init_config_local, (void *)-1))
        return 0;
      if (settings == ((void *)0)) {
        ret = (CRYPTO_THREAD_run_once(&config, ossl_init_config_ossl_) ? ossl_init_config_ossl_ret_ : 0);
      } else {
        if (!CRYPTO_THREAD_write_lock(init_lock))
          return 0;
        conf_settings = settings;
        ret = (CRYPTO_THREAD_run_once(&config, ossl_init_config_settings_ossl_) ? ossl_init_config_ossl_ret_ : 0);
        conf_settings = ((void *)0);
        CRYPTO_THREAD_unlock(init_lock);
      }
      if (ret <= 0)
        return 0;
    }
  }
  if ((opts & 256L) && !(CRYPTO_THREAD_run_once(&async, ossl_init_async_ossl_) ? ossl_init_async_ossl_ret_ : 0))
    return 0;
  if (!CRYPTO_atomic_or(&optsdone, optsdone_bits, &tmp, optsdone_lock))
    return 0;
  return 1;
}

c_fn void OPENSSL_cleanup(void) {
  do_global_cleanup = 1;
  return;
}

c_tu_end sourceTU

end OpenSSL.Crypto.Init
