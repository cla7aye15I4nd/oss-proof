import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.Lib.SetlocaleNullUnlocked

open C99

c_tu_begin sourceTU "lib/setlocale_null-unlocked.c"


c_typedef unsigned long size_t;

c_pp "extern int libunistring_setlocale_null_r_unlocked(int, char *, size_t) __attribute__((nonnull(2)));"
c_proto extern int libunistring_setlocale_null_r_unlocked(int category, char * buf, size_t bufsize);

c_proto extern const char * libunistring_setlocale_null_unlocked(int category);

c_pp "extern char * setlocale(int, const char *) __attribute__((nothrow));"
c_proto extern char * setlocale(int __category, const char * __locale);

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

c_fn const char * libunistring_setlocale_null_unlocked(int category) {
  const char * result = setlocale(category, ((void *)0));
  return result;
}

c_fn int libunistring_setlocale_null_r_unlocked(int category, char * buf, size_t bufsize) {
  const char * result = libunistring_setlocale_null_unlocked(category);
  if (result == ((void *)0)) {
    if (bufsize > 0)
      buf[0] = '\x00';
    return 22;
  } else {
    size_t length = strlen(result);
    if (length < bufsize) {
      memcpy(buf, result, length + 1);
      return 0;
    } else {
      if (bufsize > 0) {
        memcpy(buf, result, bufsize - 1);
        buf[bufsize - 1] = '\x00';
      }
      return 34;
    }
  }
}

c_tu_end sourceTU

end Libunistring.Lib.SetlocaleNullUnlocked
