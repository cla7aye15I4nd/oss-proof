import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsyncArch.AsyncNull

open C99

c_tu_begin sourceTU "crypto/async/arch/async_null.c"

c_typedef unsigned long size_t;

c_tu_end sourceTU

end OpenSSL.CryptoAsyncArch.AsyncNull
