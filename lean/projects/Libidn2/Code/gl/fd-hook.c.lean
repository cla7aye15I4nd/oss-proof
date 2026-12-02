import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libidn2.Gl.FdHook

open C99

c_tu_begin sourceTU "gl/fd-hook.c"

c_typedef unsigned long size_t;

c_tu_end sourceTU

end Libidn2.Gl.FdHook
