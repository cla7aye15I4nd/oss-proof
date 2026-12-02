import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.Defaults

open C99

c_tu_begin sourceTU "crypto/defaults.c"

c_fn const char * ossl_get_openssldir(void) {
  return "/usr/local/ssl";
}

c_fn const char * ossl_get_modulesdir(void) {
  return "/usr/local/lib64/ossl-modules";
}

c_fn const char * ossl_get_wininstallcontext(void) {
  return "Undefined";
}

c_tu_end sourceTU

end OpenSSL.Crypto.Defaults
