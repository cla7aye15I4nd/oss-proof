import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.Lib.Mbchar

open C99

c_tu_begin sourceTU "lib/mbchar.c"


c_typedef unsigned long size_t;

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef int wchar_t;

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

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t __uint_least32_t;

c_typedef struct {
  int __count;
  union {
    unsigned int __wch;
    char __wchb[4];
  } __value;
} __mbstate_t;

c_typedef __mbstate_t mbstate_t;

c_typedef __uint_least32_t char32_t;

c_typedef unsigned int wint_t;

c_pp "extern int wcwidth(wchar_t) __attribute__((nothrow));"
c_proto extern int wcwidth(wchar_t __c);

c_pp "inline void libunistring_mbszero(mbstate_t *) __attribute__((nonnull(1)));"
c_pp "inline"
c_fn void libunistring_mbszero(mbstate_t * ps) {
  __builtin_memset(ps, 0, (sizeof(mbstate_t)));
}

c_pp "extern int iswalnum(wint_t) __attribute__((nothrow));"
c_proto extern int iswalnum(wint_t __wc);

c_pp "extern int iswalpha(wint_t) __attribute__((nothrow));"
c_proto extern int iswalpha(wint_t __wc);

c_pp "extern int iswcntrl(wint_t) __attribute__((nothrow));"
c_proto extern int iswcntrl(wint_t __wc);

c_pp "extern int iswdigit(wint_t) __attribute__((nothrow));"
c_proto extern int iswdigit(wint_t __wc);

c_pp "extern int iswgraph(wint_t) __attribute__((nothrow));"
c_proto extern int iswgraph(wint_t __wc);

c_pp "extern int iswlower(wint_t) __attribute__((nothrow));"
c_proto extern int iswlower(wint_t __wc);

c_pp "extern int iswprint(wint_t) __attribute__((nothrow));"
c_proto extern int iswprint(wint_t __wc);

c_pp "extern int iswpunct(wint_t) __attribute__((nothrow));"
c_proto extern int iswpunct(wint_t __wc);

c_pp "extern int iswspace(wint_t) __attribute__((nothrow));"
c_proto extern int iswspace(wint_t __wc);

c_pp "extern int iswupper(wint_t) __attribute__((nothrow));"
c_proto extern int iswupper(wint_t __wc);

c_pp "extern int iswxdigit(wint_t) __attribute__((nothrow));"
c_proto extern int iswxdigit(wint_t __wc);

c_pp "extern int iswblank(wint_t) __attribute__((nothrow));"
c_proto extern int iswblank(wint_t __wc);

c_pp "extern wint_t towlower(wint_t) __attribute__((nothrow));"
c_proto extern wint_t towlower(wint_t __wc);

c_pp "inline"
c_fn int libunistring_c32isalnum(wint_t wc) {
  return iswalnum(wc);
}

c_pp "inline"
c_fn int libunistring_c32isalpha(wint_t wc) {
  return iswalpha(wc);
}

c_pp "inline"
c_fn int libunistring_c32isblank(wint_t wc) {
  return iswblank(wc);
}

c_pp "inline"
c_fn int libunistring_c32iscntrl(wint_t wc) {
  return iswcntrl(wc);
}

c_pp "inline"
c_fn int libunistring_c32isdigit(wint_t wc) {
  return iswdigit(wc);
}

c_pp "inline"
c_fn int libunistring_c32isgraph(wint_t wc) {
  return iswgraph(wc);
}

c_pp "inline"
c_fn int libunistring_c32islower(wint_t wc) {
  return iswlower(wc);
}

c_pp "inline"
c_fn int libunistring_c32isprint(wint_t wc) {
  return iswprint(wc);
}

c_pp "inline"
c_fn int libunistring_c32ispunct(wint_t wc) {
  return iswpunct(wc);
}

c_pp "inline"
c_fn int libunistring_c32isspace(wint_t wc) {
  return iswspace(wc);
}

c_pp "inline"
c_fn int libunistring_c32isupper(wint_t wc) {
  return iswupper(wc);
}

c_pp "inline"
c_fn int libunistring_c32isxdigit(wint_t wc) {
  return iswxdigit(wc);
}

c_pp "inline"
c_fn wint_t libunistring_c32tolower(wint_t wc) {
  return towlower(wc);
}

c_pp "inline"
c_fn int libunistring_c32width(char32_t wc) {
  return wcwidth(wc);
}

c_struct mbchar {
  const char * ptr;
  size_t bytes;
  _Bool wc_valid;
  char32_t wc;
};

c_typedef struct mbchar mbchar_t;

c_proto extern int libunistring_mb_width_aux(char32_t wc);
c_pp "extern inline int libunistring_mb_width_aux(char32_t wc) {"
c_pp "  int w = libunistring_c32width(wc);"
c_pp "  return (w >= 0 ? w : libunistring_c32iscntrl(wc) ? 0 : 1);"
c_pp "}"

c_proto extern void libunistring_mb_copy(mbchar_t * new_mbc, const mbchar_t * old_mbc);
c_pp "extern inline void libunistring_mb_copy(mbchar_t * new_mbc, const mbchar_t * old_mbc) {"
c_pp "  new_mbc->ptr = old_mbc->ptr;"
c_pp "  new_mbc->bytes = old_mbc->bytes;"
c_pp "  if ((new_mbc->wc_valid = old_mbc->wc_valid))"
c_pp "    new_mbc->wc = old_mbc->wc;"
c_pp "}"

c_tu_end sourceTU

end Libunistring.Lib.Mbchar
