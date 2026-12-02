import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnistdio.UlcVsnprintf

open C99

c_tu_begin sourceTU "lib/unistdio/ulc-vsnprintf.c"

c_include "stdarg.h"


c_typedef unsigned long size_t;

c_fwd struct __va_list_tag;

c_proto extern int ulc_vsnprintf(char * buf, size_t size, const char * format, va_list ap);

c_proto extern char * ulc_vasnprintf(char * resultbuf, size_t * lengthp, const char * format, va_list ap);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "inline"
c_fn _Bool libunistring_memeq(const void * __s1, const void * __s2, size_t __n) {
  return !memcmp(__s1, __s2, __n);
}

c_pp "inline"
c_fn _Bool libunistring_streq(const char * __s1, const char * __s2) {
  return !strcmp(__s1, __s2);
}

c_pp "inline const char * libunistring__gl_strnul(const char *) __attribute__((pure, nonnull(1)));"
c_pp "inline"
c_proto const char * libunistring__gl_strnul(const char * string);

c_pp "inline"
c_fn const char * libunistring__gl_strnul(const char * string) {
  return string + strlen(string);
}

c_fn int ulc_vsnprintf(char * buf, size_t size, const char * format, va_list args) {
  size_t length;
  if (size == 0)
    buf = ((void *)0);
  else
    length = size;
  char * result = ulc_vasnprintf(buf, &length, format, args);
  if (result == ((void *)0))
    return -1;
  if (result != buf) {
    if (size != 0) {
      size_t n = (length < size ? length : size - 1);
      memcpy(buf, result, n);
      buf[n] = '\x00';
    }
    free(result);
  }
  if (length > 2147483647) {
    (*__errno_location()) = 75;
    return -1;
  }
  return length;
}

c_tu_end sourceTU

end Libunistring.LibUnistdio.UlcVsnprintf
