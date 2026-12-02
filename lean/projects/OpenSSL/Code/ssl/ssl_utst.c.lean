import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Ssl.SslUtst

open C99

c_tu_begin sourceTU "ssl/ssl_utst.c"

c_typedef unsigned long size_t;

c_tu_end sourceTU

end OpenSSL.Ssl.SslUtst
