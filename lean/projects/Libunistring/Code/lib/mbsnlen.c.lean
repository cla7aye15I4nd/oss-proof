import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.Lib.Mbsnlen

open C99

c_tu_begin sourceTU "lib/mbsnlen.c"


c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto extern _Bool __assert_single_arg(_Bool arg0);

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

c_pp "extern size_t libunistring_mbsnlen(const char *, size_t) __attribute__((pure));"
c_proto extern size_t libunistring_mbsnlen(const char * string, size_t len);

c_pp "extern size_t __ctype_get_mb_cur_max(void) __attribute__((nothrow));"
c_proto extern size_t __ctype_get_mb_cur_max(void);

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

c_pp "extern int mbsinit(const mbstate_t *) __attribute__((nothrow, pure));"
c_proto extern int mbsinit(const mbstate_t * __ps);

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

c_struct mbchar {
  const char * ptr;
  size_t bytes;
  _Bool wc_valid;
  char32_t wc;
};

c_typedef struct mbchar mbchar_t;

c_pp "inline"
c_fn int libunistring_mb_width_aux(char32_t wc) {
  int w = libunistring_c32width(wc);
  return (w >= 0 ? w : libunistring_c32iscntrl(wc) ? 0 : 1);
}

c_pp "inline"
c_fn void libunistring_mb_copy(mbchar_t * new_mbc, const mbchar_t * old_mbc) {
  new_mbc->ptr = old_mbc->ptr;
  new_mbc->bytes = old_mbc->bytes;
  if ((new_mbc->wc_valid = old_mbc->wc_valid))
    new_mbc->wc = old_mbc->wc;
}

c_proto extern _Bool libunistring_mbiter_is_utf8(int * cache);

c_proto extern size_t libunistring_mbiter_utf8_maximal_subpart(const char * s, size_t n);

c_struct mbif_state {
  _Bool in_shift;
  mbstate_t state;
  int is_utf8;
};

c_pp "inline mbchar_t libunistring_mbiterf_next(struct mbif_state *, const char *, const char *) __attribute__((always_inline));"
c_pp "inline"
c_fn mbchar_t libunistring_mbiterf_next(struct mbif_state * ps, const char * iter, const char * endptr) {
  if (ps->in_shift)
    goto with_shift;
  if (((unsigned char)(*iter) < 128)) {
    return (mbchar_t){ iter, 1, 1, *iter };
  } else {
    ((void)(sizeof((__assert_single_arg(mbsinit(&ps->state))))), __c_stmt_expr({ if (mbsinit(&ps->state)) { } else __assert_fail("mbsinit (&ps->state)", "./mbiterf.h", 135, __PRETTY_FUNCTION__); }));
    ps->in_shift = 1;
    with_shift:
    ;
    size_t avail_bytes = endptr - iter;
    size_t bytes;
    char32_t wc;
    bytes = libunistring_rpl_mbrtoc32(&wc, iter, avail_bytes, &ps->state);
    if (bytes == (size_t)-1) {
      size_t ebytes = (libunistring_mbiter_is_utf8(&ps->is_utf8) ? libunistring_mbiter_utf8_maximal_subpart(iter, avail_bytes) : 1);
      ps->in_shift = 0;
      libunistring_mbszero(&ps->state);
      return (mbchar_t){ iter, ebytes, 0, 0 };
    } else
      if (bytes == (size_t)-2) {
        ps->in_shift = 0;
        return (mbchar_t){ iter, avail_bytes, 0, 0 };
      } else {
        if (bytes == 0) {
          bytes = 1;
          ((void)(sizeof((__assert_single_arg(*iter == '\x00')))), __c_stmt_expr({ if (*iter == '\x00') { } else __assert_fail("*iter == '\\0'", "./mbiterf.h", 174, __PRETTY_FUNCTION__); }));
          ((void)(sizeof((__assert_single_arg(wc == 0)))), __c_stmt_expr({ if (wc == 0) { } else __assert_fail("wc == 0", "./mbiterf.h", 175, __PRETTY_FUNCTION__); }));
        } else
          if (bytes == (size_t)-3)
            bytes = 0;
        if (mbsinit(&ps->state))
          ps->in_shift = 0;
        return (mbchar_t){ iter, bytes, 1, wc };
      }
  }
}

c_typedef struct mbif_state mbif_state_t;

c_fn size_t libunistring_mbsnlen(const char * string, size_t len) {
  if ((__ctype_get_mb_cur_max()) > 1) {
    size_t count = 0;
    const char * string_end = string + len;
    mbif_state_t state;
    const char * iter;
    for (((state).in_shift = 0, libunistring_mbszero(&(state).state), (state).is_utf8 = -1), iter = string; ((state).in_shift || ((iter) < (string_end))); ) {
      mbchar_t cur = libunistring_mbiterf_next(&(state), (iter), (string_end));
      count++;
      iter += ((cur).bytes);
    }
    return count;
  } else
    return len;
}

c_tu_end sourceTU

end Libunistring.Lib.Mbsnlen
