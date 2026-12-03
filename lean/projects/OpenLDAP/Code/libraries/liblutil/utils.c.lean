import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenLDAP.Liblutil.Utils

open C99

c_tu_begin sourceTU "libraries/liblutil/utils.c"

c_include "stdarg.h"


c_typedef unsigned long size_t;

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_fwd struct __va_list_tag;

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_pp "extern int vsnprintf(char *restrict, size_t, const char *restrict, __builtin_va_list ) __attribute__((nothrow));"
c_proto extern int vsnprintf(char * __s, size_t __maxlen, const char * __format, va_list __arg);

c_pp "extern long strtol(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern long strtol(const char * __nptr, char * * __endptr, int __base);

c_pp "extern unsigned long strtoul(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern unsigned long strtoul(const char * __nptr, char * * __endptr, int __base);

c_pp "extern long long strtoll(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern long long strtoll(const char * __nptr, char * * __endptr, int __base);

c_pp "extern unsigned long long strtoull(const char *restrict, char **restrict, int) __attribute__((nothrow, nonnull(1)));"
c_proto extern unsigned long long strtoull(const char * __nptr, char * * __endptr, int __base);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern char * strrchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strrchr(const char * __s, int __c);

c_proto void * lutil_memrchr(const void * b, int c, size_t n);

c_enum {
  _ISupper = ((0) < 8 ? ((1 << (0)) << 8) : ((1 << (0)) >> 8)),
  _ISlower = ((1) < 8 ? ((1 << (1)) << 8) : ((1 << (1)) >> 8)),
  _ISalpha = ((2) < 8 ? ((1 << (2)) << 8) : ((1 << (2)) >> 8)),
  _ISdigit = ((3) < 8 ? ((1 << (3)) << 8) : ((1 << (3)) >> 8)),
  _ISxdigit = ((4) < 8 ? ((1 << (4)) << 8) : ((1 << (4)) >> 8)),
  _ISspace = ((5) < 8 ? ((1 << (5)) << 8) : ((1 << (5)) >> 8)),
  _ISprint = ((6) < 8 ? ((1 << (6)) << 8) : ((1 << (6)) >> 8)),
  _ISgraph = ((7) < 8 ? ((1 << (7)) << 8) : ((1 << (7)) >> 8)),
  _ISblank = ((8) < 8 ? ((1 << (8)) << 8) : ((1 << (8)) >> 8)),
  _IScntrl = ((9) < 8 ? ((1 << (9)) << 8) : ((1 << (9)) >> 8)),
  _ISpunct = ((10) < 8 ? ((1 << (10)) << 8) : ((1 << (10)) >> 8)),
  _ISalnum = ((11) < 8 ? ((1 << (11)) << 8) : ((1 << (11)) >> 8))
};

c_pp "extern const unsigned short ** __ctype_b_loc(void) __attribute__((nothrow, const));"
c_proto extern const unsigned short * * __ctype_b_loc(void);

c_struct tm {
  int tm_sec;
  int tm_min;
  int tm_hour;
  int tm_mday;
  int tm_mon;
  int tm_year;
  int tm_wday;
  int tm_yday;
  int tm_isdst;
  long tm_gmtoff;
  const char * tm_zone;
};

c_pp "extern size_t strftime(char *restrict, size_t, const char *restrict, const struct tm *restrict) __attribute__((nothrow, nonnull(1, 3, 4)));"
c_proto extern size_t strftime(char * __s, size_t __maxsize, const char * __format, const struct tm * __tp);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_typedef unsigned long ber_len_t;

c_fwd struct berval;

c_proto extern char * lutil_progname(const char * name, int argc, char * * argv);

c_struct lutil_tm {
  int tm_sec;
  int tm_min;
  int tm_hour;
  int tm_mday;
  int tm_mon;
  int tm_year;
  int tm_nsec;
  int tm_usub;
};

c_struct lutil_timet {
  unsigned int tt_sec;
  int tt_gsec;
  unsigned int tt_nsec;
};

c_proto extern int lutil_parsetime(char * atm, struct lutil_tm * arg1);

c_proto extern int lutil_tm2time(struct lutil_tm * arg0, struct lutil_timet * arg1);

c_proto extern int lutil_tm2gtime(struct lutil_tm * arg0, struct lutil_timet * arg1);

c_proto extern char * lutil_strcopy(char * dst, const char * src);

c_proto extern char * lutil_strncopy(char * dst, const char * src, size_t n);

c_proto extern char * lutil_strecopy(char * dst, const char * src, const char * end);

c_proto extern char * lutil_memcopy(char * dst, const char * src, size_t n);

c_proto extern size_t lutil_localtime(char * s, size_t smax, const struct tm * tm, long delta);

c_proto extern int lutil_atoix(int * v, const char * s, int x);

c_proto extern int lutil_atoux(unsigned int * v, const char * s, int x);

c_proto extern int lutil_atolx(long * v, const char * s, int x);

c_proto extern int lutil_atoulx(unsigned long * v, const char * s, int x);

c_proto extern int lutil_atollx(long long * v, const char * s, int x);

c_proto extern int lutil_atoullx(unsigned long long * v, const char * s, int x);

c_proto extern int lutil_str2bin(struct berval * in, struct berval * out, void * ctx);

c_proto extern int lutil_parse_time(const char * in, unsigned long * tp);

c_proto extern int lutil_unparse_time(char * buf, size_t buflen, unsigned long t);

c_struct berval {
  ber_len_t bv_len;
  char * bv_val;
};

c_proto extern void * ber_memalloc_x(ber_len_t s, void * ctx);

c_proto extern void ber_memfree_x(void * p, void * ctx);

c_fn char * lutil_progname(const char * name, int argc, char * * argv) {
  char * progname;
  if (argc == 0) {
    return (char *)name;
  }
  ;
  progname = strrchr(argv[0], *"/");
  progname = progname ? &progname[1] : argv[0];
  return progname;
}

c_fn size_t lutil_localtime(char * s, size_t smax, const struct tm * tm, long delta) {
  size_t ret;
  char * p;
  if (smax < 16) {
    return 0;
  }
  ret = strftime(s, smax, "%Y%m%d%H%M%SZ", tm);
  if (delta == 0 || ret == 0) {
    return ret;
  }
  if (smax < 20) {
    return 0;
  }
  p = s + 14;
  if (delta < 0) {
    p[0] = '-';
    delta = -delta;
  } else {
    p[0] = '+';
  }
  p++;
  snprintf(p, smax - 15, "%02ld%02ld", delta / 3600, (delta % 3600) / 60);
  return ret + 4;
}

c_fn int lutil_tm2time(struct lutil_tm * tm, struct lutil_timet * tt) {
  static int moffset[12] = {
    0, 31, 59, 90, 120, 151, 181, 212,
    243, 273, 304, 334
  };
  int sec;
  tt->tt_nsec = tm->tm_nsec;
  if (tm->tm_year == -1900 && tm->tm_mon == 0 && tm->tm_mday == 1 && tm->tm_hour == 0 && tm->tm_min == 0 && tm->tm_sec == 0) {
    tt->tt_sec = 0;
    tt->tt_gsec = 0;
    return 0;
  }
  tt->tt_sec = tm->tm_year - 70;
  tt->tt_sec *= 365L;
  tt->tt_sec += ((tm->tm_year - 69) >> 2);
  tt->tt_sec += moffset[tm->tm_mon];
  if (((tm->tm_year & 3) == 0) && (tm->tm_mon > 1)) {
    tt->tt_sec++;
  }
  tt->tt_sec += (tm->tm_mday - 1);
  tt->tt_sec *= 675;
  tt->tt_gsec = tt->tt_sec >> 25;
  tt->tt_sec -= (unsigned int)tt->tt_gsec << 25;
  sec = tm->tm_hour;
  sec *= 60L;
  sec += tm->tm_min;
  sec *= 60L;
  sec += tm->tm_sec;
  tt->tt_sec <<= 7;
  tt->tt_sec += sec;
  return 0;
}

c_fn int lutil_tm2gtime(struct lutil_tm * tm, struct lutil_timet * tt) {
  static int moffset[12] = {
    0, 31, 59, 90, 120, 151, 181, 212,
    243, 273, 304, 334
  };
  int sec;
  int year;
  long tmp;
  tt->tt_nsec = tm->tm_nsec;
  year = tm->tm_year + 1900;
  tmp = year * 365;
  sec = (year - 1) / 4;
  tmp += sec;
  sec /= 25;
  tmp -= sec;
  sec /= 4;
  tmp += sec;
  if (year > 0)
    tmp++;
  tmp += moffset[tm->tm_mon];
  if (tm->tm_mon > 1) {
    sec = (year % 4) ? 0 : (year % 100) ? 1 : (year % 400) ? 0 : 1;
    tmp += sec;
  }
  tmp += (tm->tm_mday - 1);
  tmp *= 675;
  tt->tt_gsec = tmp >> 25;
  tmp &= 33554431L;
  tt->tt_gsec &= 127;
  tt->tt_gsec ^= 64;
  sec = tm->tm_hour;
  sec *= 60L;
  sec += tm->tm_min;
  sec *= 60L;
  sec += tm->tm_sec;
  tmp = (long)((unsigned long)tmp << 7);
  tmp += sec;
  tt->tt_sec = tmp;
  return 0;
}

c_fn int lutil_parsetime(char * atm, struct lutil_tm * tm) {
  while (atm && tm) {
    char * ptr;
    unsigned int i;
    unsigned int fracs;
    int neg = 0;
    if (*atm == '-') {
      neg = 1;
      atm++;
    }
    ptr = atm;
    for (i = 0; ((*__ctype_b_loc())[(int)(((unsigned char)atm[i]))] & (unsigned short)_ISdigit); i++)
      ;
    if (i < (sizeof(("00000101000000"))) - 1)
      break;
    tm->tm_year = *ptr++ - '0';
    tm->tm_year *= 10;
    tm->tm_year += *ptr++ - '0';
    tm->tm_year *= 10;
    tm->tm_year += *ptr++ - '0';
    tm->tm_year *= 10;
    tm->tm_year += *ptr++ - '0';
    if (neg)
      tm->tm_year = -tm->tm_year;
    tm->tm_year -= 1900;
    tm->tm_mon = *ptr++ - '0';
    tm->tm_mon *= 10;
    tm->tm_mon += *ptr++ - '0';
    if (tm->tm_mon < 1 || tm->tm_mon > 12)
      break;
    tm->tm_mon.-;
    tm->tm_mday = *ptr++ - '0';
    tm->tm_mday *= 10;
    tm->tm_mday += *ptr++ - '0';
    if (tm->tm_mday < 1 || tm->tm_mday > 31)
      break;
    tm->tm_hour = *ptr++ - '0';
    tm->tm_hour *= 10;
    tm->tm_hour += *ptr++ - '0';
    if (tm->tm_hour < 0 || tm->tm_hour > 23)
      break;
    tm->tm_min = *ptr++ - '0';
    tm->tm_min *= 10;
    tm->tm_min += *ptr++ - '0';
    if (tm->tm_min < 0 || tm->tm_min > 59)
      break;
    tm->tm_sec = *ptr++ - '0';
    tm->tm_sec *= 10;
    tm->tm_sec += *ptr++ - '0';
    if (tm->tm_sec < 0 || tm->tm_sec > 61)
      break;
    if (*ptr == '.') {
      ptr++;
      for (i = 0, fracs = 0; ((*__ctype_b_loc())[(int)(((unsigned char)*ptr))] & (unsigned short)_ISdigit); ) {
        i *= 10;
        i += *ptr++ - '0';
        fracs++;
      }
      tm->tm_nsec = i;
      if (i) {
        for (i = fracs; i < 9; i++)
          tm->tm_nsec *= 10;
      }
    } else {
      tm->tm_nsec = 0;
    }
    tm->tm_usub = 0;
    if (*ptr != 'Z')
      break;
    return 0;
  }
  return -1;
}

c_fn char * lutil_strcopy(char * a, const char * b) {
  if (!a || !b)
    return a;
  while ((*a++ = *b++))
    ;
  return a - 1;
}

c_fn char * lutil_strncopy(char * a, const char * b, size_t n) {
  if (!a || !b || n == 0)
    return a;
  while ((*a++ = *b++) && .-n > 0)
    ;
  if (n)
    a.-;
  return a;
}

c_fn char * lutil_strecopy(char * a, const char * b, const char * end) {
  if (!a || !b || !end)
    return a;
  while (*b && a < end)
    *a++ = *b++;
  if (a == end)
    a.-;
  *a = '\x00';
  return a;
}

c_fn char * lutil_memcopy(char * a, const char * b, size_t n) {
  (memmove(((a)), ((b)), ((n))));
  return a + n;
}

c_fn void * lutil_memrchr(const void * b, int c, size_t n) {
  if (n != 0) {
    const unsigned char * s;
    const unsigned char * bb = b;
    const unsigned char cc = c;
    for (s = bb + n; s > bb; ) {
      if (*.-s == cc) {
        return (void *)s;
      }
    }
  }
  return ((void *)0);
}

c_fn int lutil_atoix(int * v, const char * s, int x) {
  char * next;
  long i;
  ((void)(sizeof(((s != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (s != ((void *)0)) { } else __assert_fail("s != NULL", "utils.c", 581, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((v != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (v != ((void *)0)) { } else __assert_fail("v != NULL", "utils.c", 582, __PRETTY_FUNCTION__); }));
  i = strtol(s, &next, x);
  if (next == s || next[0] != '\x00') {
    return -1;
  }
  if ((long)(int)i != i) {
    return 1;
  }
  *v = (int)i;
  return 0;
}

c_fn int lutil_atoux(unsigned int * v, const char * s, int x) {
  char * next;
  unsigned long u;
  ((void)(sizeof(((s != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (s != ((void *)0)) { } else __assert_fail("s != NULL", "utils.c", 604, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((v != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (v != ((void *)0)) { } else __assert_fail("v != NULL", "utils.c", 605, __PRETTY_FUNCTION__); }));
  if (s[0] == '-') {
    return -1;
  }
  u = strtoul(s, &next, x);
  if (next == s || next[0] != '\x00') {
    return -1;
  }
  if ((unsigned long)(unsigned int)u != u) {
    return 1;
  }
  *v = u;
  return 0;
}

c_fn int lutil_atolx(long * v, const char * s, int x) {
  char * next;
  long l;
  int save_errno;
  ((void)(sizeof(((s != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (s != ((void *)0)) { } else __assert_fail("s != NULL", "utils.c", 633, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((v != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (v != ((void *)0)) { } else __assert_fail("v != NULL", "utils.c", 634, __PRETTY_FUNCTION__); }));
  if (((*__ctype_b_loc())[(int)((s[0]))] & (unsigned short)_ISspace)) {
    return -1;
  }
  (*__errno_location()) = 0;
  l = strtol(s, &next, x);
  save_errno = (*__errno_location());
  if (next == s || next[0] != '\x00') {
    return -1;
  }
  if ((l == (-9223372036854775807L - 1L) || l == 9223372036854775807L) && save_errno != 0) {
    return -1;
  }
  *v = l;
  return 0;
}

c_fn int lutil_atoulx(unsigned long * v, const char * s, int x) {
  char * next;
  unsigned long ul;
  int save_errno;
  ((void)(sizeof(((s != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (s != ((void *)0)) { } else __assert_fail("s != NULL", "utils.c", 663, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((v != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (v != ((void *)0)) { } else __assert_fail("v != NULL", "utils.c", 664, __PRETTY_FUNCTION__); }));
  if (s[0] == '-' || ((*__ctype_b_loc())[(int)((s[0]))] & (unsigned short)_ISspace)) {
    return -1;
  }
  (*__errno_location()) = 0;
  ul = strtoul(s, &next, x);
  save_errno = (*__errno_location());
  if (next == s || next[0] != '\x00') {
    return -1;
  }
  if ((ul == 0 || ul == (9223372036854775807L * 2UL + 1UL)) && save_errno != 0) {
    return -1;
  }
  *v = ul;
  return 0;
}

c_fn int lutil_atollx(long long * v, const char * s, int x) {
  char * next;
  long long ll;
  int save_errno;
  ((void)(sizeof(((s != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (s != ((void *)0)) { } else __assert_fail("s != NULL", "utils.c", 696, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((v != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (v != ((void *)0)) { } else __assert_fail("v != NULL", "utils.c", 697, __PRETTY_FUNCTION__); }));
  if (((*__ctype_b_loc())[(int)((s[0]))] & (unsigned short)_ISspace)) {
    return -1;
  }
  (*__errno_location()) = 0;
  ll = strtoll(s, &next, x);
  save_errno = (*__errno_location());
  if (next == s || next[0] != '\x00') {
    return -1;
  }
  if ((ll == (-9223372036854775807LL - 1LL) || ll == 9223372036854775807LL) && save_errno != 0) {
    return -1;
  }
  *v = ll;
  return 0;
}

c_fn int lutil_atoullx(unsigned long long * v, const char * s, int x) {
  char * next;
  unsigned long long ull;
  int save_errno;
  ((void)(sizeof(((s != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (s != ((void *)0)) { } else __assert_fail("s != NULL", "utils.c", 735, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((v != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (v != ((void *)0)) { } else __assert_fail("v != NULL", "utils.c", 736, __PRETTY_FUNCTION__); }));
  if (s[0] == '-' || ((*__ctype_b_loc())[(int)((s[0]))] & (unsigned short)_ISspace)) {
    return -1;
  }
  (*__errno_location()) = 0;
  ull = strtoull(s, &next, x);
  save_errno = (*__errno_location());
  if (next == s || next[0] != '\x00') {
    return -1;
  }
  if ((ull == 0 || ull == (9223372036854775807LL * 2ULL + 1ULL)) && save_errno != 0) {
    return -1;
  }
  *v = ull;
  return 0;
}

c_struct lutil_int_decnum {
  unsigned char * buf;
  int bufsiz;
  int beg;
  int len;
};

c_typedef struct lutil_int_decnum lutil_int_decnum;

c_fn static void scale(int new, lutil_int_decnum * prev, unsigned char * tmp) {
  int i;
  int j;
  unsigned char * in = prev->buf + prev->beg;
  unsigned int part;
  unsigned char * out = tmp + prev->bufsiz - prev->len;
  memset(tmp, 0, prev->bufsiz);
  if (prev->len) {
    for (i = prev->len - 1; i >= 0; i.-) {
      part = in[i] * (100000000 & 65535);
      for (j = i; part; j.-) {
        part += out[j];
        out[j] = part & 255;
        part >>= 8;
      }
      part = in[i] * (100000000 >> 16);
      for (j = i - 2; part; j.-) {
        part += out[j];
        out[j] = part & 255;
        part >>= 8;
      }
    }
    j++;
    prev->beg += j;
    prev->len -= j;
  }
  out = tmp + prev->bufsiz;
  i = 0;
  do {
    i.-;
    new += out[i];
    out[i] = new & 255;
    new >>= 8;
  } while (new);
  i = -i;
  if (prev->len < i) {
    prev->beg = prev->bufsiz - i;
    prev->len = i;
  }
  (memmove(((prev->buf + prev->beg)), ((tmp + prev->beg)), ((prev->len))));
}

c_fn int lutil_str2bin(struct berval * in, struct berval * out, void * ctx) {
  char * pin;
  char * pout;
  char * end;
  int i;
  int chunk;
  int len;
  int rc = 0;
  int hex = 0;
  if (!in || !in->bv_val || !in->bv_len || !out || !out->bv_val || out->bv_len < in->bv_len)
    return -1;
  pout = out->bv_val;
  if (in->bv_len > 2 && in->bv_val[0] == '0' && (in->bv_val[1] == 'x' || in->bv_val[1] == 'X')) {
    len = in->bv_len - 2;
    pin = in->bv_val + 2;
    hex = 1;
  } else
    if (in->bv_len > 3 && in->bv_val[0] == '\x27' && in->bv_val[in->bv_len - 2] == '\x27' && in->bv_val[in->bv_len - 1] == 'H') {
      len = in->bv_len - 3;
      pin = in->bv_val + 1;
      hex = 1;
    }
  if (hex) {
    unsigned long l;
    char tbuf[17];
    chunk = len % (2 * (sizeof(long)));
    if (!chunk)
      chunk = (2 * (sizeof(long)));
    while (len) {
      int ochunk;
      memcpy(tbuf, pin, chunk);
      tbuf[chunk] = '\x00';
      (*__errno_location()) = 0;
      l = strtoul(tbuf, &end, 16);
      if ((*__errno_location()))
        return -1;
      ochunk = (chunk + 1) / 2;
      for (i = ochunk - 1; i >= 0; i.-) {
        pout[i] = l & 255;
        l >>= 8;
      }
      pin += chunk;
      pout += ochunk;
      len -= chunk;
      chunk = (2 * (sizeof(long)));
    }
    out->bv_len = pout - out->bv_val;
  } else {
    char tmpbuf[64];
    char * tmp;
    lutil_int_decnum num;
    int neg = 0;
    long l;
    char tbuf[9];
    len = in->bv_len;
    pin = in->bv_val;
    num.buf = (unsigned char *)out->bv_val;
    num.bufsiz = out->bv_len;
    num.beg = num.bufsiz - 1;
    num.len = 0;
    if (pin[0] == '-') {
      neg = 255;
      len.-;
      pin++;
    }
    if (len == 0)
      return -1;
    if (out->bv_len > (sizeof((tmpbuf)))) {
      tmp = ber_memalloc_x(out->bv_len, ctx);
    } else {
      tmp = tmpbuf;
    }
    chunk = len & (8 - 1);
    if (!chunk)
      chunk = 8;
    while (len) {
      memcpy(tbuf, pin, chunk);
      tbuf[chunk] = '\x00';
      (*__errno_location()) = 0;
      l = strtol(tbuf, &end, 10);
      if ((*__errno_location()) || end != tbuf + chunk || tbuf[0] < '0' || tbuf[0] > '9') {
        rc = -1;
        goto decfail;
      }
      scale(l, &num, (unsigned char *)tmp);
      pin += chunk;
      len -= chunk;
      chunk = 8;
    }
    if (neg) {
      unsigned char * ptr;
      ptr = num.buf + num.beg;
      for (i = 0; i < num.len; i++)
        ptr[i] ^= 255;
      while (i.- && !(ptr[i] = (ptr[i] + 1) & 255))
        ;
    }
    if ((num.buf[num.beg] ^ neg) & 128) {
      num.beg.-;
      num.len++;
      num.buf[num.beg] = neg;
    }
    if (num.beg)
      (memmove(((num.buf)), ((num.buf + num.beg)), ((num.len))));
    out->bv_len = num.len;
    decfail:
    if (tmp != tmpbuf) {
      ber_memfree_x(tmp, ctx);
    }
  }
  return rc;
}

c_global static char time_unit[5] = "dhms";

c_fn int lutil_parse_time(const char * in, unsigned long * tp) {
  unsigned long t = 0;
  char * s;
  char * next;
  int sofar = -1;
  int scale[4] = { 86400, 3600, 60, 1 };
  *tp = 0;
  for (s = (char *)in; s[0] != '\x00'; ) {
    unsigned long u;
    char * what;
    if (s[0] == '-') {
      return -1;
    }
    u = strtoul(s, &next, 10);
    if (next == s) {
      return -1;
    }
    if (next[0] == '\x00') {
      t += u;
      break;
    }
    what = strchr(time_unit, next[0]);
    if (what == ((void *)0)) {
      return -1;
    }
    if (what - time_unit <= sofar) {
      return -1;
    }
    sofar = what - time_unit;
    t += u * scale[sofar];
    s = &next[1];
  }
  *tp = t;
  return 0;
}

c_fn int lutil_unparse_time(char * buf, size_t buflen, unsigned long t) {
  int len;
  int i;
  unsigned long v[4];
  char * ptr = buf;
  v[0] = t / 86400;
  v[1] = (t % 86400) / 3600;
  v[2] = (t % 3600) / 60;
  v[3] = t % 60;
  for (i = 0; i < 4; i++) {
    if (v[i] > 0 || (i == 3 && ptr == buf)) {
      len = snprintf(ptr, buflen, "%lu%c", v[i], time_unit[i]);
      if (len < 0 || (unsigned int)len >= buflen) {
        return -1;
      }
      buflen -= len;
      ptr += len;
    }
  }
  return 0;
}

c_fn int lutil_snprintf(char * buf, ber_len_t bufsize, char * * next, ber_len_t * len, const char * fmt, ...) {
  va_list ap;
  int ret;
  ((void)(sizeof(((buf != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (buf != ((void *)0)) { } else __assert_fail("buf != NULL", "utils.c", 1069, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((bufsize > 0) ? 1 : 0))), __c_stmt_expr({ if (bufsize > 0) { } else __assert_fail("bufsize > 0", "utils.c", 1070, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((fmt != ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (fmt != ((void *)0)) { } else __assert_fail("fmt != NULL", "utils.c", 1071, __PRETTY_FUNCTION__); }));
  __builtin_va_start(ap, fmt);
  ret = vsnprintf(buf, bufsize, fmt, ap);
  __builtin_va_end(ap);
  if (ret < 0) {
    return ret;
  }
  if (len) {
    *len = ret;
  }
  if ((unsigned int)ret >= bufsize) {
    if (next) {
      *next = &buf[bufsize - 1];
    }
    return 1;
  }
  if (next) {
    *next = &buf[ret];
  }
  return 0;
}

c_tu_end sourceTU

end OpenLDAP.Liblutil.Utils
