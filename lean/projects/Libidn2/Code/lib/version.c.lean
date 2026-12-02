import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libidn2.Lib.Version

open C99

c_tu_begin sourceTU "lib/version.c"


c_typedef unsigned long size_t;

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern int strverscmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strverscmp(const char * __s1, const char * __s2);

c_pp "inline"
c_fn _Bool memeq(const void * __s1, const void * __s2, size_t __n) {
  return !memcmp(__s1, __s2, __n);
}

c_pp "inline"
c_fn _Bool streq(const char * __s1, const char * __s2) {
  return !strcmp(__s1, __s2);
}

c_pp "extern const char * idn2_check_version(const char *) __attribute__((visibility(\"default\"), pure));"
c_proto extern const char * idn2_check_version(const char * req_version);

c_global extern const char version_etc_copyright[];

c_global const char version_etc_copyright[40] = "Copyright (C) 2011-2026 Simon Josefsson";

c_fn const char * idn2_check_version(const char * req_version) {
  if (!req_version || strverscmp(req_version, "UNKNOWN") <= 0)
    return "UNKNOWN";
  return ((void *)0);
}

c_tu_end sourceTU

end Libidn2.Lib.Version
