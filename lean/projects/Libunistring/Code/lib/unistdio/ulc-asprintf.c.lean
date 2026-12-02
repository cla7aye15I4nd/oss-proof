import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnistdio.UlcAsprintf

open C99

c_tu_begin sourceTU "lib/unistdio/ulc-asprintf.c"

c_include "stdarg.h"

c_fwd struct __va_list_tag;

c_proto extern int ulc_asprintf(char * * resultp, const char * format, ...);

c_proto extern int ulc_vasprintf(char * * resultp, const char * format, va_list ap);

c_fn int ulc_asprintf(char * * resultp, const char * format, ...) {
  va_list args;
  __builtin_va_start(args, format);
  int result = ulc_vasprintf(resultp, format, args);
  __builtin_va_end(args);
  return result;
}

c_tu_end sourceTU

end Libunistring.LibUnistdio.UlcAsprintf
