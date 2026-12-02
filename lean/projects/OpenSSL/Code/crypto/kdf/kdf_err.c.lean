import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoKdf.KdfErr

open C99

c_tu_begin sourceTU "crypto/kdf/kdf_err.c"

c_fn int ERR_load_KDF_strings(void) {
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoKdf.KdfErr
