import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.Lib.Stdlib

open C99

c_tu_begin sourceTU "lib/stdlib.c"

c_typedef unsigned long size_t;

c_tu_end sourceTU

end Libunistring.Lib.Stdlib
