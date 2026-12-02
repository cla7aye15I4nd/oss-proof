import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEcCurve448Arch32.FImpl32

open C99

c_tu_begin sourceTU "crypto/ec/curve448/arch_32/f_impl32.c"

c_global static void * dummy = &dummy;

c_tu_end sourceTU

end OpenSSL.CryptoEcCurve448Arch32.FImpl32
