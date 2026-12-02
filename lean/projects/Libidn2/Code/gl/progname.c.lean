import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libidn2.Gl.Progname

open C99

c_tu_begin sourceTU "gl/progname.c"


c_global extern const char * program_name;

c_pp "extern void set_program_name(const char *) __attribute__((nonnull(1)));"
c_proto extern void set_program_name(const char * argv0);

c_global extern char * program_invocation_name;

c_global extern char * program_invocation_short_name;

c_typedef unsigned long size_t;

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern char * strrchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strrchr(const char * __s, int __c);

c_pp "inline"
c_fn _Bool memeq(const void * __s1, const void * __s2, size_t __n) {
  return !memcmp(__s1, __s2, __n);
}

c_pp "inline"
c_fn _Bool streq(const char * __s1, const char * __s2) {
  return !strcmp(__s1, __s2);
}

c_global const char * program_name = ((void *)0);

c_fn void set_program_name(const char * argv0) {
  const char * slash = (const char *)(strrchr(argv0, '/'));
  const char * base = slash ? slash + 1 : argv0;
  if (7 <= base - argv0 && memeq(base - 7, "/.libs/", 7)) {
    argv0 = base;
    if (strncmp(base, "lt-", 3) == 0) {
      base += 3;
      argv0 = base;
    }
  }
  program_name = argv0;
  program_invocation_name = (char *)argv0;
  program_invocation_short_name = (char *)base;
}

c_tu_end sourceTU

end Libidn2.Gl.Progname
