import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRand.RandDeprecated

open C99

c_tu_begin sourceTU "crypto/rand/rand_deprecated.c"

c_global static void * dummy = &dummy;

c_tu_end sourceTU

end OpenSSL.CryptoRand.RandDeprecated
