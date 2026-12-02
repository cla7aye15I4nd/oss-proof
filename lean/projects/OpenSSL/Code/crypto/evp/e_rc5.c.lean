import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.ERc5

open C99

c_tu_begin sourceTU "crypto/evp/e_rc5.c"

c_global static void * dummy = &dummy;

c_tu_end sourceTU

end OpenSSL.CryptoEvp.ERc5
