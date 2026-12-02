import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Krb5.LibRpc.XdrFloat

open C99

c_tu_begin sourceTU "src/lib/rpc/xdr_float.c"

c_typedef unsigned long size_t;

c_tu_end sourceTU

end Krb5.LibRpc.XdrFloat
