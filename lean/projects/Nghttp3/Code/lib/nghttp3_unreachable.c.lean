import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp3.Lib.Unreachable

open C99

c_tu_begin unreachableTU "lib/nghttp3_unreachable.c"


c_typedef unsigned long size_t;

c_typedef long __ssize_t;

c_typedef __ssize_t ssize_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void abort(void) __attribute__((nothrow, noreturn));"
c_proto extern void abort(void);

c_pp "void nghttp3_unreachable_fail(const char *, int, const char *) __attribute__((noreturn));"
c_proto void nghttp3_unreachable_fail(const char * file, int line, const char * func);

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_proto extern ssize_t write(int __fd, const void * __buf, size_t __n);

c_fn void nghttp3_unreachable_fail(const char * file, int line, const char * func) {
  char * buf;
  size_t buflen;
  int rv;
  rv = snprintf(((void *)0), 0, "%s:%d %s: Unreachable.\x0a", file, line, func);
  if (rv < 0) {
    abort();
  }
  buflen = (size_t)rv + 1;
  buf = malloc(buflen);
  if (buf == ((void *)0)) {
    abort();
  }
  rv = snprintf(buf, buflen, "%s:%d %s: Unreachable.\x0a", file, line, func);
  if (rv < 0) {
    abort();
  }
  while (write(2, buf, (size_t)rv) == -1 && (*__errno_location()) == 4)
    ;
  free(buf);
  abort();
}

c_tu_end unreachableTU

end Nghttp3.Lib.Unreachable
