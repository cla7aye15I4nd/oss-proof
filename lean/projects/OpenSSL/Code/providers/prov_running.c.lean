import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Providers.ProvRunning

open C99

c_tu_begin sourceTU "providers/prov_running.c"

c_fn void ossl_set_error_state(const char * type) {
}

c_fn int ossl_prov_is_running(void) {
  return 1;
}

c_tu_end sourceTU

end OpenSSL.Providers.ProvRunning
