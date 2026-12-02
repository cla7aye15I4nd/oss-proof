import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnistdio.U16U16Asnprintf

open C99

c_tu_begin sourceTU "lib/unistdio/u16-u16-asnprintf.c"

c_include "stdarg.h"


c_typedef unsigned long size_t;

c_typedef unsigned short __uint16_t;

c_typedef __uint16_t uint16_t;

c_fwd struct __va_list_tag;

c_proto extern uint16_t * u16_u16_asnprintf(uint16_t * resultbuf, size_t * lengthp, const uint16_t * format, ...);

c_proto extern uint16_t * u16_u16_vasnprintf(uint16_t * resultbuf, size_t * lengthp, const uint16_t * format, va_list ap);

c_fn uint16_t * u16_u16_asnprintf(uint16_t * resultbuf, size_t * lengthp, const uint16_t * format, ...) {
  va_list args;
  __builtin_va_start(args, format);
  uint16_t * result = u16_u16_vasnprintf(resultbuf, lengthp, format, args);
  __builtin_va_end(args);
  return result;
}

c_tu_end sourceTU

end Libunistring.LibUnistdio.U16U16Asnprintf
