import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.OInit

open C99

c_tu_begin sourceTU "crypto/o_init.c"

c_fn void OPENSSL_init(void) {
  return;
}

c_tu_end sourceTU

end OpenSSL.Crypto.OInit
