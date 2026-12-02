import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoThreadArch.ThreadNone

open C99

c_tu_begin sourceTU "crypto/thread/arch/thread_none.c"

c_typedef signed char int_fast8_t;

c_tu_end sourceTU

end OpenSSL.CryptoThreadArch.ThreadNone
