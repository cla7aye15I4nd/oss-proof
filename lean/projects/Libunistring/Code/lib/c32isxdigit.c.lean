import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.Lib.C32isxdigit

open C99

c_tu_begin sourceTU "lib/c32isxdigit.c"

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

c_typedef int wchar_t;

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

c_proto int libunistring_c32isxdigit(wint_t wc);

c_pp "inline"
c_fn wint_t libunistring_c32tolower(wint_t wc) {
  return towlower(wc);
}

c_pp "inline"
c_fn int libunistring_c32width(char32_t wc) {
  return wcwidth(wc);
}

c_pp "extern inline int libunistring_c32isxdigit(wint_t wc) {"
c_pp "  return iswxdigit(wc);"
c_pp "}"

c_tu_end sourceTU

end Libunistring.Lib.C32isxdigit
