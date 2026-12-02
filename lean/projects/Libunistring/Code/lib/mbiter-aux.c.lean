import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.Lib.MbiterAux

open C99

c_tu_begin sourceTU "lib/mbiter-aux.c"


c_typedef unsigned long size_t;

c_typedef int wchar_t;

c_proto extern _Bool libunistring_mbiter_is_utf8(int * cache);

c_proto extern size_t libunistring_mbiter_utf8_maximal_subpart(const char * s, size_t n);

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

c_proto size_t libunistring_rpl_mbrtoc32(char32_t * pc, const char * s, size_t n, mbstate_t * ps);

c_fn _Bool libunistring_mbiter_is_utf8(int * cache) {
  if (*cache < 0) {
    mbstate_t state;
    libunistring_mbszero(&state);
    char32_t wc;
    *cache = (libunistring_rpl_mbrtoc32(&wc, "\u0100", 2, &state) == 2 && wc == 256);
  }
  return *cache;
}

c_fn size_t libunistring_mbiter_utf8_maximal_subpart(const char * s, size_t n) {
  if (n >= 2) {
    unsigned char c = (unsigned char)*s;
    if (c >= 224) {
      if (c < 240) {
        unsigned char c2 = (unsigned char)s[1];
        if ((c2 ^ 128) < 64 && (c >= 225 || c2 >= 160) && (c != 237 || c2 < 160))
          return 2;
      } else
        if (c <= 244) {
          unsigned char c2 = (unsigned char)s[1];
          if ((c2 ^ 128) < 64 && (c >= 241 || c2 >= 144) && (c < 244 || (c2 < 144))) {
            if (n >= 3 && ((unsigned char)s[2] ^ 128) < 64)
              return 3;
            else
              return 2;
          }
        }
    }
  }
  return 1;
}

c_tu_end sourceTU

end Libunistring.Lib.MbiterAux
