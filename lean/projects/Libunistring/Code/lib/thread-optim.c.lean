import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.Lib.ThreadOptim

open C99

c_tu_begin sourceTU "lib/thread-optim.c"

c_proto extern void libunistring_gl_set_multithreaded(_Bool mt);

c_global static int mt_override = -1;

c_fn void libunistring_gl_set_multithreaded(_Bool mt) {
  mt_override = (mt ? 1 : 0);
}

c_tu_end sourceTU

end Libunistring.Lib.ThreadOptim
