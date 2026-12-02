import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnistdio.U16U16Vsprintf

open C99

c_tu_begin sourceTU "lib/unistdio/u16-u16-vsprintf.c"

c_include "stdarg.h"


c_typedef unsigned long size_t;

c_typedef unsigned short __uint16_t;

c_typedef __uint16_t uint16_t;

c_typedef unsigned long uintptr_t;

c_fwd struct __va_list_tag;

c_proto extern int u16_u16_vsprintf(uint16_t * buf, const uint16_t * format, va_list ap);

c_proto extern uint16_t * u16_u16_vasnprintf(uint16_t * resultbuf, size_t * lengthp, const uint16_t * format, va_list ap);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_fn int u16_u16_vsprintf(uint16_t * buf, const uint16_t * format, va_list args) {
  size_t length = ((18446744073709551615UL) < 2147483647 ? (18446744073709551615UL) : 2147483647);
  if (length > (~(uintptr_t)buf) / (sizeof(uint16_t)))
    length = (~(uintptr_t)buf) / (sizeof(uint16_t));
  uint16_t * result = u16_u16_vasnprintf(buf, &length, format, args);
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

end Libunistring.LibUnistdio.U16U16Vsprintf
