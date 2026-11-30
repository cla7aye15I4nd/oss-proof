-- upstream-unit: openssl-crypto crypto/aes/aes_misc.c
import C99.DSL.Code
import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Code.crypto.aes.AesMisc

open C99

c_tu_begin sourceTU "aes_misc.c"

#[unproved]
c_fn const char * AES_options(void) {
  return "aes(partial)";
}

abbrev «AES_options» := sourceTU_fn_AES_options

c_tu_end sourceTU

end OpenSSL.Code.crypto.aes.AesMisc
