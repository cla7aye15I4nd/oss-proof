import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libidn2.Gl.Unistd

open C99

c_tu_begin sourceTU "gl/unistd.c"

c_typedef int dummy;

c_tu_end sourceTU

end Libidn2.Gl.Unistd
