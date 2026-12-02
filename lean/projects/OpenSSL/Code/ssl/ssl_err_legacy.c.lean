import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Ssl.SslErrLegacy

open C99

c_tu_begin sourceTU "ssl/ssl_err_legacy.c"

c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_fwd struct ossl_init_settings_st;

c_typedef struct ossl_init_settings_st OPENSSL_INIT_SETTINGS;

c_proto int OPENSSL_init_crypto(uint64_t opts, const OPENSSL_INIT_SETTINGS * settings);

c_fn int ERR_load_SSL_strings(void) {
  return OPENSSL_init_crypto(2097152L, 0);
}

c_tu_end sourceTU

end OpenSSL.Ssl.SslErrLegacy
