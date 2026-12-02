import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnistdio.UlcAsnprintf

open C99

c_tu_begin sourceTU "lib/unistdio/ulc-asnprintf.c"

c_include "stdarg.h"


c_typedef unsigned long size_t;

c_fwd struct __va_list_tag;

c_proto extern char * ulc_asnprintf(char * resultbuf, size_t * lengthp, const char * format, ...);

c_proto extern char * ulc_vasnprintf(char * resultbuf, size_t * lengthp, const char * format, va_list ap);

c_fn char * ulc_asnprintf(char * resultbuf, size_t * lengthp, const char * format, ...) {
  va_list args;
  __builtin_va_start(args, format);
  char * result = ulc_vasnprintf(resultbuf, lengthp, format, args);
  __builtin_va_end(args);
  return result;
}

c_tu_end sourceTU

end Libunistring.LibUnistdio.UlcAsnprintf
