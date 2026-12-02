import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.Lib.SetlocaleNull

open C99

c_tu_begin sourceTU "lib/setlocale_null.c"


c_typedef unsigned long size_t;

c_pp "extern int libunistring_setlocale_null_r_unlocked(int, char *, size_t) __attribute__((nonnull(2)));"
c_proto extern int libunistring_setlocale_null_r_unlocked(int category, char * buf, size_t bufsize);

c_proto extern const char * libunistring_setlocale_null_unlocked(int category);

c_pp "extern int libunistring_setlocale_null_r(int, char *, size_t) __attribute__((nonnull(2)));"
c_proto extern int libunistring_setlocale_null_r(int category, char * buf, size_t bufsize);

c_proto extern const char * libunistring_setlocale_null(int category);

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

c_fn int libunistring_setlocale_null_r(int category, char * buf, size_t bufsize) {
  return libunistring_setlocale_null_r_unlocked(category, buf, bufsize);
}

c_fn const char * libunistring_setlocale_null(int category) {
  return libunistring_setlocale_null_unlocked(category);
}

c_tu_end sourceTU

end Libunistring.Lib.SetlocaleNull
