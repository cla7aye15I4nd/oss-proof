import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnistdio.U8U8Asprintf

open C99

c_tu_begin sourceTU "lib/unistdio/u8-u8-asprintf.c"

c_include "stdarg.h"

c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

c_fwd struct __va_list_tag;

c_proto extern int u8_u8_asprintf(uint8_t * * resultp, const uint8_t * format, ...);

c_proto extern int u8_u8_vasprintf(uint8_t * * resultp, const uint8_t * format, va_list ap);

c_fn int u8_u8_asprintf(uint8_t * * resultp, const uint8_t * format, ...) {
  va_list args;
  __builtin_va_start(args, format);
  int result = u8_u8_vasprintf(resultp, format, args);
  __builtin_va_end(args);
  return result;
}

c_tu_end sourceTU

end Libunistring.LibUnistdio.U8U8Asprintf
