import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnistdio.UlcVsprintf

open C99

c_tu_begin sourceTU "lib/unistdio/ulc-vsprintf.c"

c_include "stdarg.h"


c_typedef unsigned long size_t;

c_typedef unsigned long uintptr_t;

c_fwd struct __va_list_tag;

c_proto extern int ulc_vsprintf(char * buf, const char * format, va_list ap);

c_proto extern char * ulc_vasnprintf(char * resultbuf, size_t * lengthp, const char * format, va_list ap);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_fn int ulc_vsprintf(char * buf, const char * format, va_list args) {
  size_t length = ((18446744073709551615UL) < 2147483647 ? (18446744073709551615UL) : 2147483647);
  if (length > (~(uintptr_t)buf) / (sizeof(char)))
    length = (~(uintptr_t)buf) / (sizeof(char));
  char * result = ulc_vasnprintf(buf, &length, format, args);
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

end Libunistring.LibUnistdio.UlcVsprintf
