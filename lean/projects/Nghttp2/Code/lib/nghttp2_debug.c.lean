import C99.DSL
import Nghttp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp2.Lib.Debug

open C99

c_spec_lib C99.Spec

c_tu_begin debugTU "lib/nghttp2_debug.c"

c_include "stdarg.h"

c_fwd struct __va_list_tag;

c_typedef void (*nghttp2_debug_vprintf_callback)(const char *, va_list);

c_proto void nghttp2_set_debug_vprintf_callback(nghttp2_debug_vprintf_callback debug_vprintf_callback);

c_fn void nghttp2_set_debug_vprintf_callback(nghttp2_debug_vprintf_callback debug_vprintf_callback)
  requires true;
  modifies nothing;
  ensures true;
{
  (void)debug_vprintf_callback;
}

c_tu_end debugTU

end Nghttp2.Lib.Debug
