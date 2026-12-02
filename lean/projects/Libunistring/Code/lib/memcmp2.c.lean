import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.Lib.Memcmp2

open C99

c_tu_begin sourceTU "lib/memcmp2.c"


c_typedef unsigned long size_t;

c_pp "extern int libunistring_memcmp2(const char *, size_t, const char *, size_t) __attribute__((pure));"
c_proto extern int libunistring_memcmp2(const char * s1, size_t n1, const char * s2, size_t n2);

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

c_fn int libunistring_memcmp2(const char * s1, size_t n1, const char * s2, size_t n2) {
  int cmp = memcmp(s1, s2, n1 <= n2 ? n1 : n2);
  if (cmp == 0)
    cmp = (((n1) > (n2)) - ((n1) < (n2)));
  return cmp;
}

c_tu_end sourceTU

end Libunistring.Lib.Memcmp2
