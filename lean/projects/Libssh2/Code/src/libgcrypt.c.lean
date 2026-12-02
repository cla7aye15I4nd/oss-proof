import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libssh2.Libgcrypt

open C99

c_tu_begin sourceTU "src/libgcrypt.c"

c_typedef unsigned long size_t;

c_tu_end sourceTU

end Libssh2.Libgcrypt
