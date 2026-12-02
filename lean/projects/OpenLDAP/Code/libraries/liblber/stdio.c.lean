import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Liblber.Stdio

open C99

c_tu_begin sourceTU "libraries/liblber/stdio.c"

c_typedef long ptrdiff_t;

c_tu_end sourceTU

end OpenLDAP.Liblber.Stdio
