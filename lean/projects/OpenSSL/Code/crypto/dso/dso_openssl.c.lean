import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDso.DsoOpenssl

open C99

c_tu_begin sourceTU "crypto/dso/dso_openssl.c"

c_typedef unsigned long size_t;

c_tu_end sourceTU

end OpenSSL.CryptoDso.DsoOpenssl
