import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.Lib.Float

open C99

c_tu_begin sourceTU "lib/float.c"

c_typedef int dummy;

c_tu_end sourceTU

end Libunistring.Lib.Float
