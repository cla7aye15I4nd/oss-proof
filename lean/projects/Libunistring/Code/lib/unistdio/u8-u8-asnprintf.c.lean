import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnistdio.U8U8Asnprintf

open C99

c_tu_begin sourceTU "lib/unistdio/u8-u8-asnprintf.c"

c_include "stdarg.h"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

c_fwd struct __va_list_tag;

c_proto extern uint8_t * u8_u8_asnprintf(uint8_t * resultbuf, size_t * lengthp, const uint8_t * format, ...);

c_proto extern uint8_t * u8_u8_vasnprintf(uint8_t * resultbuf, size_t * lengthp, const uint8_t * format, va_list ap);

c_fn uint8_t * u8_u8_asnprintf(uint8_t * resultbuf, size_t * lengthp, const uint8_t * format, ...) {
  va_list args;
  __builtin_va_start(args, format);
  uint8_t * result = u8_u8_vasnprintf(resultbuf, lengthp, format, args);
  __builtin_va_end(args);
  return result;
}

c_tu_end sourceTU

end Libunistring.LibUnistdio.U8U8Asnprintf
