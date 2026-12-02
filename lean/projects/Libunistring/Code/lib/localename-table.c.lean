import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.Lib.LocalenameTable

open C99

c_tu_begin sourceTU "lib/localename-table.c"

c_typedef int dummy;

c_tu_end sourceTU

end Libunistring.Lib.LocalenameTable
