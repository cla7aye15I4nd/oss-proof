import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnistdio.U16U16Asprintf

open C99

c_tu_begin sourceTU "lib/unistdio/u16-u16-asprintf.c"

c_include "stdarg.h"

c_typedef unsigned short __uint16_t;

c_typedef __uint16_t uint16_t;

c_fwd struct __va_list_tag;

c_proto extern int u16_u16_asprintf(uint16_t * * resultp, const uint16_t * format, ...);

c_proto extern int u16_u16_vasprintf(uint16_t * * resultp, const uint16_t * format, va_list ap);

c_fn int u16_u16_asprintf(uint16_t * * resultp, const uint16_t * format, ...) {
  va_list args;
  __builtin_va_start(args, format);
  int result = u16_u16_vasprintf(resultp, format, args);
  __builtin_va_end(args);
  return result;
}

c_tu_end sourceTU

end Libunistring.LibUnistdio.U16U16Asprintf
