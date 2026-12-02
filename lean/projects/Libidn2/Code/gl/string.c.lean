import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libidn2.Gl.String

open C99

c_tu_begin sourceTU "gl/string.c"


c_typedef unsigned long size_t;

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_proto extern _Bool memeq(const void * __s1, const void * __s2, size_t __n);
c_fn _Bool memeq(const void * __s1, const void * __s2, size_t __n) {
  return !memcmp(__s1, __s2, __n);
}

c_proto extern _Bool streq(const char * __s1, const char * __s2);
c_fn _Bool streq(const char * __s1, const char * __s2) {
  return !strcmp(__s1, __s2);
}

c_tu_end sourceTU

end Libidn2.Gl.String
