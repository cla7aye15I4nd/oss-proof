import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.Lib.Mbrtowc

open C99

c_tu_begin sourceTU "lib/mbrtowc.c"


c_typedef unsigned long size_t;

c_typedef int wchar_t;

c_typedef struct {
  int __count;
  union {
    unsigned int __wch;
    char __wchb[4];
  } __value;
} __mbstate_t;

c_typedef __mbstate_t mbstate_t;

c_pp "extern size_t mbrtowc(wchar_t *restrict, const char *restrict, size_t, mbstate_t *restrict) __attribute__((nothrow));"
c_proto extern size_t mbrtowc(wchar_t * __pwc, const char * __s, size_t __n, mbstate_t * __p);

c_pp "inline void libunistring_mbszero(mbstate_t *) __attribute__((nonnull(1)));"
c_pp "inline"
c_fn void libunistring_mbszero(mbstate_t * ps) {
  __builtin_memset(ps, 0, (sizeof(mbstate_t)));
}

c_proto size_t libunistring_rpl_mbrtowc(wchar_t * pwc, const char * s, size_t n, mbstate_t * ps);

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

c_fn static inline int streq9(const char * s1, const char * s2) {
  return libunistring_streq(s1 + 9, s2 + 9);
}

c_fn static inline int streq8(const char * s1, const char * s2, char s28) {
  if (s1[8] == s28) {
    if (s28 == 0)
      return 1;
    else
      return streq9(s1, s2);
  } else
    return 0;
}

c_fn static inline int streq7(const char * s1, const char * s2, char s27, char s28) {
  if (s1[7] == s27) {
    if (s27 == 0)
      return 1;
    else
      return streq8(s1, s2, s28);
  } else
    return 0;
}

c_fn static inline int streq6(const char * s1, const char * s2, char s26, char s27, char s28) {
  if (s1[6] == s26) {
    if (s26 == 0)
      return 1;
    else
      return streq7(s1, s2, s27, s28);
  } else
    return 0;
}

c_fn static inline int streq5(const char * s1, const char * s2, char s25, char s26, char s27, char s28) {
  if (s1[5] == s25) {
    if (s25 == 0)
      return 1;
    else
      return streq6(s1, s2, s26, s27, s28);
  } else
    return 0;
}

c_fn static inline int streq4(const char * s1, const char * s2, char s24, char s25, char s26, char s27, char s28) {
  if (s1[4] == s24) {
    if (s24 == 0)
      return 1;
    else
      return streq5(s1, s2, s25, s26, s27, s28);
  } else
    return 0;
}

c_fn static inline int streq3(const char * s1, const char * s2, char s23, char s24, char s25, char s26, char s27, char s28) {
  if (s1[3] == s23) {
    if (s23 == 0)
      return 1;
    else
      return streq4(s1, s2, s24, s25, s26, s27, s28);
  } else
    return 0;
}

c_fn static inline int streq2(const char * s1, const char * s2, char s22, char s23, char s24, char s25, char s26, char s27, char s28) {
  if (s1[2] == s22) {
    if (s22 == 0)
      return 1;
    else
      return streq3(s1, s2, s23, s24, s25, s26, s27, s28);
  } else
    return 0;
}

c_fn static inline int streq1(const char * s1, const char * s2, char s21, char s22, char s23, char s24, char s25, char s26, char s27, char s28) {
  if (s1[1] == s21) {
    if (s21 == 0)
      return 1;
    else
      return streq2(s1, s2, s22, s23, s24, s25, s26, s27, s28);
  } else
    return 0;
}

c_fn static inline int streq0(const char * s1, const char * s2, char s20, char s21, char s22, char s23, char s24, char s25, char s26, char s27, char s28) {
  if (s1[0] == s20) {
    if (s20 == 0)
      return 1;
    else
      return streq1(s1, s2, s21, s22, s23, s24, s25, s26, s27, s28);
  } else
    return 0;
}

c_proto extern _Bool libunistring_hard_locale(int category);

c_fn size_t libunistring_rpl_mbrtowc(wchar_t * pwc, const char * s, size_t n, mbstate_t * ps) {
  if (s == ((void *)0)) {
    pwc = ((void *)0);
    s = "";
    n = 1;
  }
  wchar_t wc;
  if (!pwc)
    pwc = &wc;
  size_t ret;
  ret = mbrtowc(pwc, s, n, ps);
  if ((size_t)-2 <= ret && n != 0 && !libunistring_hard_locale(0)) {
    unsigned char uc = *s;
    *pwc = 57088 + uc;
    return 1;
  }
  return ret;
}

c_tu_end sourceTU

end Libunistring.Lib.Mbrtowc
