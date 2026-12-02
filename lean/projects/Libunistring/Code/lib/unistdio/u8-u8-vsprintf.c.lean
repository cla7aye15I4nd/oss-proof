import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnistdio.U8U8Vsprintf

open C99

c_tu_begin sourceTU "lib/unistdio/u8-u8-vsprintf.c"

c_include "stdarg.h"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

c_typedef unsigned long uintptr_t;

c_fwd struct __va_list_tag;

c_proto extern int u8_u8_vsprintf(uint8_t * buf, const uint8_t * format, va_list ap);

c_proto extern uint8_t * u8_u8_vasnprintf(uint8_t * resultbuf, size_t * lengthp, const uint8_t * format, va_list ap);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_fn int u8_u8_vsprintf(uint8_t * buf, const uint8_t * format, va_list args) {
  size_t length = ((18446744073709551615UL) < 2147483647 ? (18446744073709551615UL) : 2147483647);
  if (length > (~(uintptr_t)buf) / (sizeof(uint8_t)))
    length = (~(uintptr_t)buf) / (sizeof(uint8_t));
  uint8_t * result = u8_u8_vasnprintf(buf, &length, format, args);
  if (result == ((void *)0))
    return -1;
  if (result != buf) {
    free(result);
    (*__errno_location()) = 75;
    return -1;
  }
  if (length > 2147483647) {
    (*__errno_location()) = 75;
    return -1;
  }
  return length;
}

c_tu_end sourceTU

end Libunistring.LibUnistdio.U8U8Vsprintf
