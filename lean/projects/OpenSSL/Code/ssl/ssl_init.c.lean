import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Ssl.SslInit

open C99

c_tu_begin sourceTU "ssl/ssl_init.c"

c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_typedef int pthread_once_t;

c_fwd struct ossl_init_settings_st;

c_typedef struct ossl_init_settings_st OPENSSL_INIT_SETTINGS;

c_proto int OPENSSL_init_crypto(uint64_t opts, const OPENSSL_INIT_SETTINGS * settings);

c_typedef pthread_once_t CRYPTO_ONCE;

c_proto int CRYPTO_THREAD_run_once(CRYPTO_ONCE * once, void (*init)(void));

c_fwd struct stack_st_SSL_COMP;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto struct stack_st_SSL_COMP * SSL_COMP_get_compression_methods(void);

c_proto void ssl_sort_cipher_list(void);

c_global static int stopped;

c_global static CRYPTO_ONCE ssl_base = 0;

c_proto static int ossl_init_ssl_base(void);

c_global static int ossl_init_ssl_base_ossl_ret_ = 0;

c_fn static void ossl_init_ssl_base_ossl_(void) {
  ossl_init_ssl_base_ossl_ret_ = ossl_init_ssl_base();
}

c_fn static int ossl_init_ssl_base(void) {
  ((void)0);
  SSL_COMP_get_compression_methods();
  ssl_sort_cipher_list();
  ((void)0);
  return 1;
}

c_fn int OPENSSL_init_ssl(uint64_t opts, const OPENSSL_INIT_SETTINGS * settings) {
  static int stoperrset = 0;
  if (stopped) {
    if (!stoperrset) {
      stoperrset = 1;
      (ERR_new(), ERR_set_debug("ssl/ssl_init.c", 55, __func__), ERR_set_error)((20), ((261 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    }
    return 0;
  }
  opts |= 4L | 8L;
  if ((opts & 128L) == 0)
    opts |= 64L;
  if (!OPENSSL_init_crypto(opts, settings))
    return 0;
  if (!(CRYPTO_THREAD_run_once(&ssl_base, ossl_init_ssl_base_ossl_) ? ossl_init_ssl_base_ossl_ret_ : 0))
    return 0;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.Ssl.SslInit
