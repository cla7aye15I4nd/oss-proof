import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.Lib.Striconveh

open C99

c_tu_begin sourceTU "lib/striconveh.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void abort(void) __attribute__((nothrow, cold, noreturn));"
c_proto extern void abort(void);

c_typedef long ptrdiff_t;

c_typedef void * iconv_t;

c_proto extern int iconv_close(iconv_t __cd);

c_pp "extern iconv_t iconv_open(const char *, const char *) __attribute__((malloc));"
c_proto extern iconv_t iconv_open(const char * __tocode, const char * __fromcode);

c_proto extern size_t iconv(iconv_t __cd, char * * __inbuf, size_t * __inbytesleft, char * * __outbuf, size_t * __outbytesleft);

c_enum iconv_ilseq_handler { iconveh_error, iconveh_question_mark, iconveh_escape_sequence, iconveh_replacement_character };

c_typedef struct {
  iconv_t cd;
  iconv_t cd1;
  iconv_t cd2;
} iconveh_t;

c_proto extern int libunistring_iconveh_open(const char * to_codeset, const char * from_codeset, iconveh_t * cdp);

c_proto extern int libunistring_iconveh_close(const iconveh_t * cd);

c_proto extern int libunistring_mem_cd_iconveh(const char * src, size_t srclen, const iconveh_t * cd, enum iconv_ilseq_handler handler, size_t * offsets, char * * resultp, size_t * lengthp);

c_pp "extern char * libunistring_str_cd_iconveh(const char *, const iconveh_t *, enum iconv_ilseq_handler) __attribute__((malloc));"
c_proto extern char * libunistring_str_cd_iconveh(const char * src, const iconveh_t * cd, enum iconv_ilseq_handler handler);

c_proto extern int libunistring_mem_iconveh(const char * src, size_t srclen, const char * from_codeset, const char * to_codeset, enum iconv_ilseq_handler handler, size_t * offsets, char * * resultp, size_t * lengthp);

c_pp "extern char * libunistring_str_iconveh(const char *, const char *, const char *, enum iconv_ilseq_handler) __attribute__((malloc));"
c_proto extern char * libunistring_str_iconveh(const char * src, const char * from_codeset, const char * to_codeset, enum iconv_ilseq_handler handler);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strdup(const char *) __attribute__((nothrow, malloc, nonnull(1)));"
c_proto extern char * strdup(const char * __s);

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

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_proto extern int u8_mbtouc_unsafe_aux(ucs4_t * puc, const uint8_t * s, size_t n);

c_fn static inline int u8_mbtouc_unsafe(ucs4_t * puc, const uint8_t * s, size_t n) {
  uint8_t c = *s;
  if (c < 128) {
    *puc = c;
    return 1;
  } else
    return u8_mbtouc_unsafe_aux(puc, s, n);
}

c_proto extern int u16_mbtouc_unsafe_aux(ucs4_t * puc, const uint16_t * s, size_t n);

c_fn static inline int u16_mbtouc_unsafe(ucs4_t * puc, const uint16_t * s, size_t n) {
  uint16_t c = *s;
  if (c < 55296 || c >= 57344) {
    *puc = c;
    return 1;
  } else
    return u16_mbtouc_unsafe_aux(puc, s, n);
}

c_fn static inline int u32_mbtouc_unsafe(ucs4_t * puc, const uint32_t * s, size_t unnamed_n) {
  uint32_t c = *s;
  if (c < 55296 || (c >= 57344 && c < 1114112))
    *puc = c;
  else
    *puc = 65533;
  return 1;
}

c_proto extern int u8_mbtouc_aux(ucs4_t * puc, const uint8_t * s, size_t n);

c_fn static inline int u8_mbtouc(ucs4_t * puc, const uint8_t * s, size_t n) {
  uint8_t c = *s;
  if (c < 128) {
    *puc = c;
    return 1;
  } else
    return u8_mbtouc_aux(puc, s, n);
}

c_proto extern int u16_mbtouc_aux(ucs4_t * puc, const uint16_t * s, size_t n);

c_fn static inline int u16_mbtouc(ucs4_t * puc, const uint16_t * s, size_t n) {
  uint16_t c = *s;
  if (c < 55296 || c >= 57344) {
    *puc = c;
    return 1;
  } else
    return u16_mbtouc_aux(puc, s, n);
}

c_fn static inline int u32_mbtouc(ucs4_t * puc, const uint32_t * s, size_t unnamed_n) {
  uint32_t c = *s;
  if (c < 55296 || (c >= 57344 && c < 1114112))
    *puc = c;
  else
    *puc = 65533;
  return 1;
}

c_proto extern int u8_mbtoucr(ucs4_t * puc, const uint8_t * s, size_t n);

c_proto extern int u8_uctomb_aux(uint8_t * s, ucs4_t uc, ptrdiff_t n);

c_fn static inline int u8_uctomb(uint8_t * s, ucs4_t uc, ptrdiff_t n) {
  if (uc < 128 && n > 0) {
    s[0] = uc;
    return 1;
  } else
    return u8_uctomb_aux(s, uc, n);
}

c_proto extern int u16_uctomb_aux(uint16_t * s, ucs4_t uc, ptrdiff_t n);

c_fn static inline int u16_uctomb(uint16_t * s, ucs4_t uc, ptrdiff_t n) {
  if (uc < 55296 && n > 0) {
    s[0] = uc;
    return 1;
  } else
    return u16_uctomb_aux(s, uc, n);
}

c_fn static inline int u32_uctomb(uint32_t * s, ucs4_t uc, ptrdiff_t n) {
  if (uc < 55296 || (uc >= 57344 && uc < 1114112)) {
    if (n > 0) {
      *s = uc;
      return 1;
    } else
      return -2;
  } else
    return -1;
}

c_proto extern const uint8_t * u8_prev(ucs4_t * puc, const uint8_t * s, const uint8_t * start);

c_pp "extern int libunistring_c_strcasecmp(const char *, const char *) __attribute__((pure));"
c_proto extern int libunistring_c_strcasecmp(const char * s1, const char * s2);

c_pp "inline"
c_fn _Bool libunistring_c_isalnum(int c) {
  switch (c) {
  case '0':
  case '1':
  case '2':
  case '3':
  case '4':
  case '5':
  case '6':
  case '7':
  case '8':
  case '9':
  case 'a' + (0):
  case 'b' + (0):
  case 'c' + (0):
  case 'd' + (0):
  case 'e' + (0):
  case 'f' + (0):
  case 'g' + (0):
  case 'h' + (0):
  case 'i' + (0):
  case 'j' + (0):
  case 'k' + (0):
  case 'l' + (0):
  case 'm' + (0):
  case 'n' + (0):
  case 'o' + (0):
  case 'p' + (0):
  case 'q' + (0):
  case 'r' + (0):
  case 's' + (0):
  case 't' + (0):
  case 'u' + (0):
  case 'v' + (0):
  case 'w' + (0):
  case 'x' + (0):
  case 'y' + (0):
  case 'z' + (0):
  case 'a' + ('A' - 'a'):
  case 'b' + ('A' - 'a'):
  case 'c' + ('A' - 'a'):
  case 'd' + ('A' - 'a'):
  case 'e' + ('A' - 'a'):
  case 'f' + ('A' - 'a'):
  case 'g' + ('A' - 'a'):
  case 'h' + ('A' - 'a'):
  case 'i' + ('A' - 'a'):
  case 'j' + ('A' - 'a'):
  case 'k' + ('A' - 'a'):
  case 'l' + ('A' - 'a'):
  case 'm' + ('A' - 'a'):
  case 'n' + ('A' - 'a'):
  case 'o' + ('A' - 'a'):
  case 'p' + ('A' - 'a'):
  case 'q' + ('A' - 'a'):
  case 'r' + ('A' - 'a'):
  case 's' + ('A' - 'a'):
  case 't' + ('A' - 'a'):
  case 'u' + ('A' - 'a'):
  case 'v' + ('A' - 'a'):
  case 'w' + ('A' - 'a'):
  case 'x' + ('A' - 'a'):
  case 'y' + ('A' - 'a'):
  case 'z' + ('A' - 'a'):
    return 1;
  default:
    return 0;
  }
}

c_pp "inline"
c_fn _Bool libunistring_c_isalpha(int c) {
  switch (c) {
  case 'a' + (0):
  case 'b' + (0):
  case 'c' + (0):
  case 'd' + (0):
  case 'e' + (0):
  case 'f' + (0):
  case 'g' + (0):
  case 'h' + (0):
  case 'i' + (0):
  case 'j' + (0):
  case 'k' + (0):
  case 'l' + (0):
  case 'm' + (0):
  case 'n' + (0):
  case 'o' + (0):
  case 'p' + (0):
  case 'q' + (0):
  case 'r' + (0):
  case 's' + (0):
  case 't' + (0):
  case 'u' + (0):
  case 'v' + (0):
  case 'w' + (0):
  case 'x' + (0):
  case 'y' + (0):
  case 'z' + (0):
  case 'a' + ('A' - 'a'):
  case 'b' + ('A' - 'a'):
  case 'c' + ('A' - 'a'):
  case 'd' + ('A' - 'a'):
  case 'e' + ('A' - 'a'):
  case 'f' + ('A' - 'a'):
  case 'g' + ('A' - 'a'):
  case 'h' + ('A' - 'a'):
  case 'i' + ('A' - 'a'):
  case 'j' + ('A' - 'a'):
  case 'k' + ('A' - 'a'):
  case 'l' + ('A' - 'a'):
  case 'm' + ('A' - 'a'):
  case 'n' + ('A' - 'a'):
  case 'o' + ('A' - 'a'):
  case 'p' + ('A' - 'a'):
  case 'q' + ('A' - 'a'):
  case 'r' + ('A' - 'a'):
  case 's' + ('A' - 'a'):
  case 't' + ('A' - 'a'):
  case 'u' + ('A' - 'a'):
  case 'v' + ('A' - 'a'):
  case 'w' + ('A' - 'a'):
  case 'x' + ('A' - 'a'):
  case 'y' + ('A' - 'a'):
  case 'z' + ('A' - 'a'):
    return 1;
  default:
    return 0;
  }
}

c_pp "inline"
c_fn _Bool libunistring_c_isascii(int c) {
  switch (c) {
  case ' ':
  case '\x07':
  case '\x08':
  case '\x0c':
  case '\x0a':
  case '\x0d':
  case '\x09':
  case '\x0b':
  case '\x00':
  case '\x01':
  case '\x02':
  case '\x03':
  case '\x04':
  case '\x05':
  case '\x06':
  case '\x0e':
  case '\x0f':
  case '\x10':
  case '\x11':
  case '\x12':
  case '\x13':
  case '\x14':
  case '\x15':
  case '\x16':
  case '\x17':
  case '\x18':
  case '\x19':
  case '\x1a':
  case '\x1b':
  case '\x1c':
  case '\x1d':
  case '\x1e':
  case '\x1f':
  case '\x7f':
  case '0':
  case '1':
  case '2':
  case '3':
  case '4':
  case '5':
  case '6':
  case '7':
  case '8':
  case '9':
  case 'a' + (0):
  case 'b' + (0):
  case 'c' + (0):
  case 'd' + (0):
  case 'e' + (0):
  case 'f' + (0):
  case 'g' + (0):
  case 'h' + (0):
  case 'i' + (0):
  case 'j' + (0):
  case 'k' + (0):
  case 'l' + (0):
  case 'm' + (0):
  case 'n' + (0):
  case 'o' + (0):
  case 'p' + (0):
  case 'q' + (0):
  case 'r' + (0):
  case 's' + (0):
  case 't' + (0):
  case 'u' + (0):
  case 'v' + (0):
  case 'w' + (0):
  case 'x' + (0):
  case 'y' + (0):
  case 'z' + (0):
  case '!':
  case '"':
  case '#':
  case '$':
  case '%':
  case '&':
  case '\x27':
  case '(':
  case ')':
  case '*':
  case '+':
  case ',':
  case '-':
  case '.':
  case '/':
  case ':':
  case ';':
  case '<':
  case '=':
  case '>':
  case '?':
  case '@':
  case '[':
  case '\x5c':
  case ']':
  case '^':
  case '_':
  case '`':
  case '{':
  case '|':
  case '}':
  case '~':
  case 'a' + ('A' - 'a'):
  case 'b' + ('A' - 'a'):
  case 'c' + ('A' - 'a'):
  case 'd' + ('A' - 'a'):
  case 'e' + ('A' - 'a'):
  case 'f' + ('A' - 'a'):
  case 'g' + ('A' - 'a'):
  case 'h' + ('A' - 'a'):
  case 'i' + ('A' - 'a'):
  case 'j' + ('A' - 'a'):
  case 'k' + ('A' - 'a'):
  case 'l' + ('A' - 'a'):
  case 'm' + ('A' - 'a'):
  case 'n' + ('A' - 'a'):
  case 'o' + ('A' - 'a'):
  case 'p' + ('A' - 'a'):
  case 'q' + ('A' - 'a'):
  case 'r' + ('A' - 'a'):
  case 's' + ('A' - 'a'):
  case 't' + ('A' - 'a'):
  case 'u' + ('A' - 'a'):
  case 'v' + ('A' - 'a'):
  case 'w' + ('A' - 'a'):
  case 'x' + ('A' - 'a'):
  case 'y' + ('A' - 'a'):
  case 'z' + ('A' - 'a'):
    return 1;
  default:
    return 0;
  }
}

c_pp "inline"
c_fn _Bool libunistring_c_isblank(int c) {
  return c == ' ' || c == '\x09';
}

c_pp "inline"
c_fn _Bool libunistring_c_iscntrl(int c) {
  switch (c) {
  case '\x07':
  case '\x08':
  case '\x0c':
  case '\x0a':
  case '\x0d':
  case '\x09':
  case '\x0b':
  case '\x00':
  case '\x01':
  case '\x02':
  case '\x03':
  case '\x04':
  case '\x05':
  case '\x06':
  case '\x0e':
  case '\x0f':
  case '\x10':
  case '\x11':
  case '\x12':
  case '\x13':
  case '\x14':
  case '\x15':
  case '\x16':
  case '\x17':
  case '\x18':
  case '\x19':
  case '\x1a':
  case '\x1b':
  case '\x1c':
  case '\x1d':
  case '\x1e':
  case '\x1f':
  case '\x7f':
    return 1;
  default:
    return 0;
  }
}

c_pp "inline"
c_fn _Bool libunistring_c_isdigit(int c) {
  switch (c) {
  case '0':
  case '1':
  case '2':
  case '3':
  case '4':
  case '5':
  case '6':
  case '7':
  case '8':
  case '9':
    return 1;
  default:
    return 0;
  }
}

c_pp "inline"
c_fn _Bool libunistring_c_isgraph(int c) {
  switch (c) {
  case '0':
  case '1':
  case '2':
  case '3':
  case '4':
  case '5':
  case '6':
  case '7':
  case '8':
  case '9':
  case 'a' + (0):
  case 'b' + (0):
  case 'c' + (0):
  case 'd' + (0):
  case 'e' + (0):
  case 'f' + (0):
  case 'g' + (0):
  case 'h' + (0):
  case 'i' + (0):
  case 'j' + (0):
  case 'k' + (0):
  case 'l' + (0):
  case 'm' + (0):
  case 'n' + (0):
  case 'o' + (0):
  case 'p' + (0):
  case 'q' + (0):
  case 'r' + (0):
  case 's' + (0):
  case 't' + (0):
  case 'u' + (0):
  case 'v' + (0):
  case 'w' + (0):
  case 'x' + (0):
  case 'y' + (0):
  case 'z' + (0):
  case '!':
  case '"':
  case '#':
  case '$':
  case '%':
  case '&':
  case '\x27':
  case '(':
  case ')':
  case '*':
  case '+':
  case ',':
  case '-':
  case '.':
  case '/':
  case ':':
  case ';':
  case '<':
  case '=':
  case '>':
  case '?':
  case '@':
  case '[':
  case '\x5c':
  case ']':
  case '^':
  case '_':
  case '`':
  case '{':
  case '|':
  case '}':
  case '~':
  case 'a' + ('A' - 'a'):
  case 'b' + ('A' - 'a'):
  case 'c' + ('A' - 'a'):
  case 'd' + ('A' - 'a'):
  case 'e' + ('A' - 'a'):
  case 'f' + ('A' - 'a'):
  case 'g' + ('A' - 'a'):
  case 'h' + ('A' - 'a'):
  case 'i' + ('A' - 'a'):
  case 'j' + ('A' - 'a'):
  case 'k' + ('A' - 'a'):
  case 'l' + ('A' - 'a'):
  case 'm' + ('A' - 'a'):
  case 'n' + ('A' - 'a'):
  case 'o' + ('A' - 'a'):
  case 'p' + ('A' - 'a'):
  case 'q' + ('A' - 'a'):
  case 'r' + ('A' - 'a'):
  case 's' + ('A' - 'a'):
  case 't' + ('A' - 'a'):
  case 'u' + ('A' - 'a'):
  case 'v' + ('A' - 'a'):
  case 'w' + ('A' - 'a'):
  case 'x' + ('A' - 'a'):
  case 'y' + ('A' - 'a'):
  case 'z' + ('A' - 'a'):
    return 1;
  default:
    return 0;
  }
}

c_pp "inline"
c_fn _Bool libunistring_c_islower(int c) {
  switch (c) {
  case 'a' + (0):
  case 'b' + (0):
  case 'c' + (0):
  case 'd' + (0):
  case 'e' + (0):
  case 'f' + (0):
  case 'g' + (0):
  case 'h' + (0):
  case 'i' + (0):
  case 'j' + (0):
  case 'k' + (0):
  case 'l' + (0):
  case 'm' + (0):
  case 'n' + (0):
  case 'o' + (0):
  case 'p' + (0):
  case 'q' + (0):
  case 'r' + (0):
  case 's' + (0):
  case 't' + (0):
  case 'u' + (0):
  case 'v' + (0):
  case 'w' + (0):
  case 'x' + (0):
  case 'y' + (0):
  case 'z' + (0):
    return 1;
  default:
    return 0;
  }
}

c_pp "inline"
c_fn _Bool libunistring_c_isprint(int c) {
  switch (c) {
  case ' ':
  case '0':
  case '1':
  case '2':
  case '3':
  case '4':
  case '5':
  case '6':
  case '7':
  case '8':
  case '9':
  case 'a' + (0):
  case 'b' + (0):
  case 'c' + (0):
  case 'd' + (0):
  case 'e' + (0):
  case 'f' + (0):
  case 'g' + (0):
  case 'h' + (0):
  case 'i' + (0):
  case 'j' + (0):
  case 'k' + (0):
  case 'l' + (0):
  case 'm' + (0):
  case 'n' + (0):
  case 'o' + (0):
  case 'p' + (0):
  case 'q' + (0):
  case 'r' + (0):
  case 's' + (0):
  case 't' + (0):
  case 'u' + (0):
  case 'v' + (0):
  case 'w' + (0):
  case 'x' + (0):
  case 'y' + (0):
  case 'z' + (0):
  case '!':
  case '"':
  case '#':
  case '$':
  case '%':
  case '&':
  case '\x27':
  case '(':
  case ')':
  case '*':
  case '+':
  case ',':
  case '-':
  case '.':
  case '/':
  case ':':
  case ';':
  case '<':
  case '=':
  case '>':
  case '?':
  case '@':
  case '[':
  case '\x5c':
  case ']':
  case '^':
  case '_':
  case '`':
  case '{':
  case '|':
  case '}':
  case '~':
  case 'a' + ('A' - 'a'):
  case 'b' + ('A' - 'a'):
  case 'c' + ('A' - 'a'):
  case 'd' + ('A' - 'a'):
  case 'e' + ('A' - 'a'):
  case 'f' + ('A' - 'a'):
  case 'g' + ('A' - 'a'):
  case 'h' + ('A' - 'a'):
  case 'i' + ('A' - 'a'):
  case 'j' + ('A' - 'a'):
  case 'k' + ('A' - 'a'):
  case 'l' + ('A' - 'a'):
  case 'm' + ('A' - 'a'):
  case 'n' + ('A' - 'a'):
  case 'o' + ('A' - 'a'):
  case 'p' + ('A' - 'a'):
  case 'q' + ('A' - 'a'):
  case 'r' + ('A' - 'a'):
  case 's' + ('A' - 'a'):
  case 't' + ('A' - 'a'):
  case 'u' + ('A' - 'a'):
  case 'v' + ('A' - 'a'):
  case 'w' + ('A' - 'a'):
  case 'x' + ('A' - 'a'):
  case 'y' + ('A' - 'a'):
  case 'z' + ('A' - 'a'):
    return 1;
  default:
    return 0;
  }
}

c_pp "inline"
c_fn _Bool libunistring_c_ispunct(int c) {
  switch (c) {
  case '!':
  case '"':
  case '#':
  case '$':
  case '%':
  case '&':
  case '\x27':
  case '(':
  case ')':
  case '*':
  case '+':
  case ',':
  case '-':
  case '.':
  case '/':
  case ':':
  case ';':
  case '<':
  case '=':
  case '>':
  case '?':
  case '@':
  case '[':
  case '\x5c':
  case ']':
  case '^':
  case '_':
  case '`':
  case '{':
  case '|':
  case '}':
  case '~':
    return 1;
  default:
    return 0;
  }
}

c_pp "inline"
c_fn _Bool libunistring_c_isspace(int c) {
  switch (c) {
  case ' ':
  case '\x09':
  case '\x0a':
  case '\x0b':
  case '\x0c':
  case '\x0d':
    return 1;
  default:
    return 0;
  }
}

c_pp "inline"
c_fn _Bool libunistring_c_isupper(int c) {
  switch (c) {
  case 'a' + ('A' - 'a'):
  case 'b' + ('A' - 'a'):
  case 'c' + ('A' - 'a'):
  case 'd' + ('A' - 'a'):
  case 'e' + ('A' - 'a'):
  case 'f' + ('A' - 'a'):
  case 'g' + ('A' - 'a'):
  case 'h' + ('A' - 'a'):
  case 'i' + ('A' - 'a'):
  case 'j' + ('A' - 'a'):
  case 'k' + ('A' - 'a'):
  case 'l' + ('A' - 'a'):
  case 'm' + ('A' - 'a'):
  case 'n' + ('A' - 'a'):
  case 'o' + ('A' - 'a'):
  case 'p' + ('A' - 'a'):
  case 'q' + ('A' - 'a'):
  case 'r' + ('A' - 'a'):
  case 's' + ('A' - 'a'):
  case 't' + ('A' - 'a'):
  case 'u' + ('A' - 'a'):
  case 'v' + ('A' - 'a'):
  case 'w' + ('A' - 'a'):
  case 'x' + ('A' - 'a'):
  case 'y' + ('A' - 'a'):
  case 'z' + ('A' - 'a'):
    return 1;
  default:
    return 0;
  }
}

c_pp "inline"
c_fn _Bool libunistring_c_isxdigit(int c) {
  switch (c) {
  case '0':
  case '1':
  case '2':
  case '3':
  case '4':
  case '5':
  case '6':
  case '7':
  case '8':
  case '9':
  case 'a' + (0):
  case 'b' + (0):
  case 'c' + (0):
  case 'd' + (0):
  case 'e' + (0):
  case 'f' + (0):
  case 'a' + ('A' - 'a'):
  case 'b' + ('A' - 'a'):
  case 'c' + ('A' - 'a'):
  case 'd' + ('A' - 'a'):
  case 'e' + ('A' - 'a'):
  case 'f' + ('A' - 'a'):
    return 1;
  default:
    return 0;
  }
}

c_pp "inline"
c_fn int libunistring_c_tolower(int c) {
  switch (c) {
  case 'a' + ('A' - 'a'):
  case 'b' + ('A' - 'a'):
  case 'c' + ('A' - 'a'):
  case 'd' + ('A' - 'a'):
  case 'e' + ('A' - 'a'):
  case 'f' + ('A' - 'a'):
  case 'g' + ('A' - 'a'):
  case 'h' + ('A' - 'a'):
  case 'i' + ('A' - 'a'):
  case 'j' + ('A' - 'a'):
  case 'k' + ('A' - 'a'):
  case 'l' + ('A' - 'a'):
  case 'm' + ('A' - 'a'):
  case 'n' + ('A' - 'a'):
  case 'o' + ('A' - 'a'):
  case 'p' + ('A' - 'a'):
  case 'q' + ('A' - 'a'):
  case 'r' + ('A' - 'a'):
  case 's' + ('A' - 'a'):
  case 't' + ('A' - 'a'):
  case 'u' + ('A' - 'a'):
  case 'v' + ('A' - 'a'):
  case 'w' + ('A' - 'a'):
  case 'x' + ('A' - 'a'):
  case 'y' + ('A' - 'a'):
  case 'z' + ('A' - 'a'):
    return c - 'A' + 'a';
  default:
    return c;
  }
}

c_pp "inline"
c_fn int libunistring_c_toupper(int c) {
  switch (c) {
  case 'a' + (0):
  case 'b' + (0):
  case 'c' + (0):
  case 'd' + (0):
  case 'e' + (0):
  case 'f' + (0):
  case 'g' + (0):
  case 'h' + (0):
  case 'i' + (0):
  case 'j' + (0):
  case 'k' + (0):
  case 'l' + (0):
  case 'm' + (0):
  case 'n' + (0):
  case 'o' + (0):
  case 'p' + (0):
  case 'q' + (0):
  case 'r' + (0):
  case 's' + (0):
  case 't' + (0):
  case 'u' + (0):
  case 'v' + (0):
  case 'w' + (0):
  case 'x' + (0):
  case 'y' + (0):
  case 'z' + (0):
    return c - 'a' + 'A';
  default:
    return c;
  }
}

c_fn static inline int strcaseeq9(const char * s1, const char * s2) {
  return libunistring_c_strcasecmp(s1 + 9, s2 + 9) == 0;
}

c_fn static inline int strcaseeq8(const char * s1, const char * s2, char s28) {
  if ((libunistring_c_isupper(s28) ? ((s1[8]) & ~32) == (s28) : (s1[8]) == (s28))) {
    if (s28 == 0)
      return 1;
    else
      return strcaseeq9(s1, s2);
  } else
    return 0;
}

c_fn static inline int strcaseeq7(const char * s1, const char * s2, char s27, char s28) {
  if ((libunistring_c_isupper(s27) ? ((s1[7]) & ~32) == (s27) : (s1[7]) == (s27))) {
    if (s27 == 0)
      return 1;
    else
      return strcaseeq8(s1, s2, s28);
  } else
    return 0;
}

c_fn static inline int strcaseeq6(const char * s1, const char * s2, char s26, char s27, char s28) {
  if ((libunistring_c_isupper(s26) ? ((s1[6]) & ~32) == (s26) : (s1[6]) == (s26))) {
    if (s26 == 0)
      return 1;
    else
      return strcaseeq7(s1, s2, s27, s28);
  } else
    return 0;
}

c_fn static inline int strcaseeq5(const char * s1, const char * s2, char s25, char s26, char s27, char s28) {
  if ((libunistring_c_isupper(s25) ? ((s1[5]) & ~32) == (s25) : (s1[5]) == (s25))) {
    if (s25 == 0)
      return 1;
    else
      return strcaseeq6(s1, s2, s26, s27, s28);
  } else
    return 0;
}

c_fn static inline int strcaseeq4(const char * s1, const char * s2, char s24, char s25, char s26, char s27, char s28) {
  if ((libunistring_c_isupper(s24) ? ((s1[4]) & ~32) == (s24) : (s1[4]) == (s24))) {
    if (s24 == 0)
      return 1;
    else
      return strcaseeq5(s1, s2, s25, s26, s27, s28);
  } else
    return 0;
}

c_fn static inline int strcaseeq3(const char * s1, const char * s2, char s23, char s24, char s25, char s26, char s27, char s28) {
  if ((libunistring_c_isupper(s23) ? ((s1[3]) & ~32) == (s23) : (s1[3]) == (s23))) {
    if (s23 == 0)
      return 1;
    else
      return strcaseeq4(s1, s2, s24, s25, s26, s27, s28);
  } else
    return 0;
}

c_fn static inline int strcaseeq2(const char * s1, const char * s2, char s22, char s23, char s24, char s25, char s26, char s27, char s28) {
  if ((libunistring_c_isupper(s22) ? ((s1[2]) & ~32) == (s22) : (s1[2]) == (s22))) {
    if (s22 == 0)
      return 1;
    else
      return strcaseeq3(s1, s2, s23, s24, s25, s26, s27, s28);
  } else
    return 0;
}

c_fn static inline int strcaseeq1(const char * s1, const char * s2, char s21, char s22, char s23, char s24, char s25, char s26, char s27, char s28) {
  if ((libunistring_c_isupper(s21) ? ((s1[1]) & ~32) == (s21) : (s1[1]) == (s21))) {
    if (s21 == 0)
      return 1;
    else
      return strcaseeq2(s1, s2, s22, s23, s24, s25, s26, s27, s28);
  } else
    return 0;
}

c_fn static inline int strcaseeq0(const char * s1, const char * s2, char s20, char s21, char s22, char s23, char s24, char s25, char s26, char s27, char s28) {
  if ((libunistring_c_isupper(s20) ? ((s1[0]) & ~32) == (s20) : (s1[0]) == (s20))) {
    if (s20 == 0)
      return 1;
    else
      return strcaseeq1(s1, s2, s21, s22, s23, s24, s25, s26, s27, s28);
  } else
    return 0;
}

c_fn int libunistring_iconveh_open(const char * to_codeset, const char * from_codeset, iconveh_t * cdp) {
  iconv_t cd = iconv_open(to_codeset, from_codeset);
  iconv_t cd1;
  if (strcaseeq0(from_codeset, "UTF-8", 'U', 'T', 'F', '-', '8', 0, 0, 0, 0))
    cd1 = (iconv_t)(-1);
  else {
    cd1 = iconv_open("UTF-8", from_codeset);
    if (cd1 == (iconv_t)(-1)) {
      int saved_errno = (*__errno_location());
      if (cd != (iconv_t)(-1))
        iconv_close(cd);
      (*__errno_location()) = saved_errno;
      return -1;
    }
  }
  iconv_t cd2;
  if (strcaseeq0(to_codeset, "UTF-8", 'U', 'T', 'F', '-', '8', 0, 0, 0, 0) || libunistring_c_strcasecmp(to_codeset, "UTF-8//TRANSLIT") == 0)
    cd2 = (iconv_t)(-1);
  else {
    cd2 = iconv_open(to_codeset, "UTF-8");
    if (cd2 == (iconv_t)(-1)) {
      int saved_errno = (*__errno_location());
      if (cd1 != (iconv_t)(-1))
        iconv_close(cd1);
      if (cd != (iconv_t)(-1))
        iconv_close(cd);
      (*__errno_location()) = saved_errno;
      return -1;
    }
  }
  cdp->cd = cd;
  cdp->cd1 = cd1;
  cdp->cd2 = cd2;
  return 0;
}

c_fn int libunistring_iconveh_close(const iconveh_t * cd) {
  if (cd->cd2 != (iconv_t)(-1) && iconv_close(cd->cd2) < 0) {
    int saved_errno = (*__errno_location());
    if (cd->cd1 != (iconv_t)(-1))
      iconv_close(cd->cd1);
    if (cd->cd != (iconv_t)(-1))
      iconv_close(cd->cd);
    (*__errno_location()) = saved_errno;
    return -1;
  }
  if (cd->cd1 != (iconv_t)(-1) && iconv_close(cd->cd1) < 0) {
    int saved_errno = (*__errno_location());
    if (cd->cd != (iconv_t)(-1))
      iconv_close(cd->cd);
    (*__errno_location()) = saved_errno;
    return -1;
  }
  if (cd->cd != (iconv_t)(-1) && iconv_close(cd->cd) < 0)
    return -1;
  return 0;
}

c_fn static size_t iconv_carefully_1(iconv_t cd, const char * * inbuf, size_t * inbytesleft, char * * outbuf, size_t * outbytesleft, _Bool * incremented) {
  const char * inptr_before = *inbuf;
  const char * inptr = inptr_before;
  const char * inptr_end = inptr_before + *inbytesleft;
  char * outptr = *outbuf;
  size_t outsize = *outbytesleft;
  size_t res = (size_t)(-1);
  {
    size_t insize = 1;
    for (; inptr_before + insize <= inptr_end; insize++) {
      inptr = inptr_before;
      res = iconv(cd, (char * *)&inptr, &insize, &outptr, &outsize);
      if (!(res == (size_t)(-1) && (*__errno_location()) == 22))
        break;
      if (inptr > inptr_before) {
        res = 0;
        break;
      }
    }
  }
  *inbuf = inptr;
  *inbytesleft = inptr_end - inptr;
  if (res != (size_t)(-1)) {
    *outbuf = outptr;
    *outbytesleft = outsize;
  }
  *incremented = 0;
  return res;
}

c_fn static size_t utf8conv_carefully(_Bool one_character_only, const char * * inbuf, size_t * inbytesleft, char * * outbuf, size_t * outbytesleft, _Bool * incremented) {
  const char * inptr = *inbuf;
  size_t insize = *inbytesleft;
  char * outptr = *outbuf;
  size_t outsize = *outbytesleft;
  size_t res = 0;
  do {
    ucs4_t uc;
    int n = u8_mbtoucr(&uc, (const uint8_t *)inptr, insize);
    if (n < 0) {
      (*__errno_location()) = (n == -2 ? 22 : 84);
      n = u8_mbtouc(&uc, (const uint8_t *)inptr, insize);
      inptr += n;
      insize -= n;
      res = (size_t)(-1);
      *incremented = 1;
      break;
    }
    if (outsize == 0) {
      (*__errno_location()) = 7;
      res = (size_t)(-1);
      *incremented = 0;
      break;
    }
    int m = u8_uctomb((uint8_t *)outptr, uc, outsize);
    if (m == -2) {
      (*__errno_location()) = 7;
      res = (size_t)(-1);
      *incremented = 0;
      break;
    }
    inptr += n;
    insize -= n;
    if (m == -1) {
      (*__errno_location()) = 84;
      res = (size_t)(-1);
      *incremented = 1;
      break;
    }
    outptr += m;
    outsize -= m;
  } while (!one_character_only && insize > 0);
  *inbuf = inptr;
  *inbytesleft = insize;
  *outbuf = outptr;
  *outbytesleft = outsize;
  return res;
}

c_union c2lean_anon_1 {
  unsigned int align;
  char buf[4096];
};

c_fn static int mem_cd_iconveh_internal(const char * src, size_t srclen, iconv_t cd, iconv_t cd1, iconv_t cd2, enum iconv_ilseq_handler handler, size_t extra_alloc, size_t * offsets, char * * resultp, size_t * lengthp) {
  union c2lean_anon_1 tmp;
  char * initial_result;
  size_t allocated;
  if (*resultp != ((void *)0) && *lengthp >= (sizeof((tmp.buf)))) {
    initial_result = *resultp;
    allocated = *lengthp;
  } else {
    initial_result = tmp.buf;
    allocated = (sizeof((tmp.buf)));
  }
  char * result = initial_result;
  if (cd == (iconv_t)(-1))
    goto indirectly;
  size_t last_length = (size_t)(-1);
  if (offsets != ((void *)0)) {
    {
      size_t i = 0;
      for (; i < srclen; i++)
        offsets[i] = (size_t)(-1);
    }
    last_length = (size_t)(-1);
  }
  size_t length = 0;
  {
    iconv(cd, ((void *)0), ((void *)0), ((void *)0), ((void *)0));
    const char * inptr = src;
    size_t insize = srclen;
    while (insize > 0) {
      char * outptr = result + length;
      size_t outsize = allocated - extra_alloc - length;
      _Bool incremented;
      size_t res;
      if (offsets != ((void *)0)) {
        if (length != last_length) {
          offsets[inptr - src] = length;
          last_length = length;
        }
        res = iconv_carefully_1(cd, &inptr, &insize, &outptr, &outsize, &incremented);
      } else
        res = (*(&incremented) = 0, iconv(cd, (char * *)(&inptr), &insize, &outptr, &outsize));
      length = outptr - result;
      _Bool grow = (length + extra_alloc > allocated / 2);
      if (res == (size_t)(-1)) {
        if ((*__errno_location()) == 7)
          grow = 1;
        else
          if ((*__errno_location()) == 22)
            break;
          else
            if ((*__errno_location()) == 84 && handler != iconveh_error) {
              if (cd2 == (iconv_t)(-1)) {
                size_t extra_need = (handler == iconveh_replacement_character ? 3 : 1);
                if (length + extra_need + extra_alloc > allocated) {
                  allocated = 2 * allocated;
                  if (length + extra_need + extra_alloc > allocated)
                    allocated = 2 * allocated;
                  if (length + extra_need + extra_alloc > allocated)
                    abort();
                  char * memory;
                  if (result == initial_result)
                    memory = (char *)malloc(allocated);
                  else
                    memory = (char *)realloc(result, allocated);
                  if (memory == ((void *)0)) {
                    if (result != initial_result)
                      free(result);
                    (*__errno_location()) = 12;
                    return -1;
                  }
                  if (result == initial_result)
                    memcpy(memory, initial_result, length);
                  result = memory;
                  grow = 0;
                }
                if (!incremented) {
                  if (insize == 0)
                    abort();
                  inptr++;
                  insize.-;
                }
                if (handler == iconveh_replacement_character) {
                  result[length + 0] = -17;
                  result[length + 1] = -65;
                  result[length + 2] = -67;
                  length += 3;
                } else {
                  result[length] = '?';
                  length++;
                }
              } else
                goto indirectly;
            } else {
              if (result != initial_result)
                free(result);
              return -1;
            }
      }
      if (insize == 0)
        break;
      if (grow) {
        allocated = 2 * allocated;
        char * memory;
        if (result == initial_result)
          memory = (char *)malloc(allocated);
        else
          memory = (char *)realloc(result, allocated);
        if (memory == ((void *)0)) {
          if (result != initial_result)
            free(result);
          (*__errno_location()) = 12;
          return -1;
        }
        if (result == initial_result)
          memcpy(memory, initial_result, length);
        result = memory;
      }
    }
  }
  for (; ; ) {
    char * outptr = result + length;
    size_t outsize = allocated - extra_alloc - length;
    size_t res = iconv(cd, ((void *)0), ((void *)0), &outptr, &outsize);
    length = outptr - result;
    if (res == (size_t)(-1)) {
      if ((*__errno_location()) == 7) {
        allocated = 2 * allocated;
        char * memory;
        if (result == initial_result)
          memory = (char *)malloc(allocated);
        else
          memory = (char *)realloc(result, allocated);
        if (memory == ((void *)0)) {
          if (result != initial_result)
            free(result);
          (*__errno_location()) = 12;
          return -1;
        }
        if (result == initial_result)
          memcpy(memory, initial_result, length);
        result = memory;
      } else {
        if (result != initial_result)
          free(result);
        return -1;
      }
    } else
      break;
  }
  goto done;
  indirectly:
  if (offsets != ((void *)0)) {
    {
      size_t i = 0;
      for (; i < srclen; i++)
        offsets[i] = (size_t)(-1);
    }
    last_length = (size_t)(-1);
  }
  length = 0;
  {
    if (cd1 != (iconv_t)(-1))
      iconv(cd1, ((void *)0), ((void *)0), ((void *)0), ((void *)0));
    if (cd2 != (iconv_t)(-1))
      iconv(cd2, ((void *)0), ((void *)0), ((void *)0), ((void *)0));
    const _Bool slowly = (offsets != ((void *)0) || handler == iconveh_error);
    char utf8buf[4099];
    size_t utf8len = 0;
    const char * in1ptr = src;
    size_t in1size = srclen;
    _Bool do_final_flush1 = 1;
    _Bool do_final_flush2 = 1;
    while (in1size > 0 || do_final_flush1 || utf8len > 0 || do_final_flush2) {
      char * out1ptr = utf8buf + utf8len;
      size_t out1size = 4096 - utf8len;
      _Bool incremented1;
      size_t res1;
      if (in1size > 0) {
        if (offsets != ((void *)0) && length != last_length) {
          offsets[in1ptr - src] = length;
          last_length = length;
        }
        if (cd1 != (iconv_t)(-1)) {
          if (slowly)
            res1 = iconv_carefully_1(cd1, &in1ptr, &in1size, &out1ptr, &out1size, &incremented1);
          else
            res1 = (*(&incremented1) = 0, iconv(cd1, (char * *)(&in1ptr), &in1size, &out1ptr, &out1size));
        } else {
          res1 = utf8conv_carefully(slowly, &in1ptr, &in1size, &out1ptr, &out1size, &incremented1);
        }
      } else
        if (do_final_flush1) {
          if (cd1 != (iconv_t)(-1))
            res1 = iconv(cd1, ((void *)0), ((void *)0), &out1ptr, &out1size);
          else
            res1 = 0;
          do_final_flush1 = 0;
          incremented1 = 1;
        } else {
          res1 = 0;
          incremented1 = 1;
        }
      if (res1 == (size_t)(-1) && !((*__errno_location()) == 7 || (*__errno_location()) == 22 || (*__errno_location()) == 84)) {
        if (result != initial_result)
          free(result);
        return -1;
      }
      if (res1 == (size_t)(-1) && (*__errno_location()) == 84 && handler != iconveh_error) {
        if (!incremented1) {
          if (in1size == 0)
            abort();
          in1ptr++;
          in1size.-;
        }
        if (handler == iconveh_replacement_character) {
          out1ptr[0] = -17;
          out1ptr[1] = -65;
          out1ptr[2] = -67;
          out1ptr += 3;
        } else
          *out1ptr++ = '?';
        res1 = 0;
      }
      int errno1 = (*__errno_location());
      utf8len = out1ptr - utf8buf;
      if (offsets != ((void *)0) || in1size == 0 || utf8len > 4096 / 2 || (res1 == (size_t)(-1) && errno1 == 7)) {
        const char * in2ptr = utf8buf;
        size_t in2size = utf8len;
        while (in2size > 0 || (in1size == 0 && !do_final_flush1 && do_final_flush2)) {
          char * out2ptr = result + length;
          size_t out2size = allocated - extra_alloc - length;
          _Bool incremented2;
          size_t res2;
          if (in2size > 0) {
            if (cd2 != (iconv_t)(-1))
              res2 = (*(&incremented2) = 0, iconv(cd2, (char * *)(&in2ptr), &in2size, &out2ptr, &out2size));
            else
              res2 = utf8conv_carefully(0, &in2ptr, &in2size, &out2ptr, &out2size, &incremented2);
          } else {
            if (cd2 != (iconv_t)(-1))
              res2 = iconv(cd2, ((void *)0), ((void *)0), &out2ptr, &out2size);
            else
              res2 = 0;
            do_final_flush2 = 0;
            incremented2 = 1;
          }
          length = out2ptr - result;
          _Bool grow = (length + extra_alloc > allocated / 2);
          if (res2 == (size_t)(-1)) {
            if ((*__errno_location()) == 7)
              grow = 1;
            else
              if ((*__errno_location()) == 22)
                break;
              else
                if ((*__errno_location()) == 84 && handler != iconveh_error) {
                  ucs4_t uc;
                  if (incremented2) {
                    if (u8_prev((&uc), ((const uint8_t *)in2ptr), ((const uint8_t *)utf8buf)) == ((void *)0))
                      abort();
                  } else {
                    int n;
                    if (in2size == 0)
                      abort();
                    n = u8_mbtouc_unsafe(&uc, (const uint8_t *)in2ptr, in2size);
                    in2ptr += n;
                    in2size -= n;
                  }
                  char scratchbuf[10];
                  size_t scratchlen;
                  if (handler == iconveh_escape_sequence) {
                    static const char hex[16] = "0123456789ABCDEF";
                    scratchlen = 0;
                    scratchbuf[scratchlen++] = '\x5c';
                    if (uc < 65536)
                      scratchbuf[scratchlen++] = 'u';
                    else {
                      scratchbuf[scratchlen++] = 'U';
                      scratchbuf[scratchlen++] = hex[(uc >> 28) & 15];
                      scratchbuf[scratchlen++] = hex[(uc >> 24) & 15];
                      scratchbuf[scratchlen++] = hex[(uc >> 20) & 15];
                      scratchbuf[scratchlen++] = hex[(uc >> 16) & 15];
                    }
                    scratchbuf[scratchlen++] = hex[(uc >> 12) & 15];
                    scratchbuf[scratchlen++] = hex[(uc >> 8) & 15];
                    scratchbuf[scratchlen++] = hex[(uc >> 4) & 15];
                    scratchbuf[scratchlen++] = hex[uc & 15];
                  } else
                    if (handler == iconveh_replacement_character) {
                      scratchbuf[0] = -17;
                      scratchbuf[1] = -65;
                      scratchbuf[2] = -67;
                      scratchlen = 3;
                    } else {
                      scratchbuf[0] = '?';
                      scratchlen = 1;
                    }
                  const char * inptr = scratchbuf;
                  size_t insize = scratchlen;
                  size_t res;
                  if (cd2 != (iconv_t)(-1)) {
                    char * out2ptr_try = out2ptr;
                    size_t out2size_try = out2size;
                    res = iconv(cd2, (char * *)&inptr, &insize, &out2ptr_try, &out2size_try);
                    if (handler == iconveh_replacement_character && (res == (size_t)(-1) ? (*__errno_location()) == 84 : (res > 0 && !(out2ptr_try - out2ptr == 1 && *out2ptr == '?')))) {
                      scratchbuf[0] = '?';
                      scratchlen = 1;
                      inptr = scratchbuf;
                      insize = scratchlen;
                      res = iconv(cd2, (char * *)&inptr, &insize, &out2ptr, &out2size);
                    } else {
                      out2ptr = out2ptr_try;
                      out2size = out2size_try;
                      res = 0;
                    }
                  } else {
                    if (out2size >= insize) {
                      memcpy(out2ptr, inptr, insize);
                      out2ptr += insize;
                      out2size -= insize;
                      inptr += insize;
                      insize = 0;
                      res = 0;
                    } else {
                      (*__errno_location()) = 7;
                      res = (size_t)(-1);
                    }
                  }
                  length = out2ptr - result;
                  if (res == (size_t)(-1) && (*__errno_location()) == 7) {
                    allocated = 2 * allocated;
                    if (length + 1 + extra_alloc > allocated)
                      abort();
                    char * memory;
                    if (result == initial_result)
                      memory = (char *)malloc(allocated);
                    else
                      memory = (char *)realloc(result, allocated);
                    if (memory == ((void *)0)) {
                      if (result != initial_result)
                        free(result);
                      (*__errno_location()) = 12;
                      return -1;
                    }
                    if (result == initial_result)
                      memcpy(memory, initial_result, length);
                    result = memory;
                    grow = 0;
                    out2ptr = result + length;
                    out2size = allocated - extra_alloc - length;
                    if (cd2 != (iconv_t)(-1))
                      res = iconv(cd2, (char * *)&inptr, &insize, &out2ptr, &out2size);
                    else {
                      if (!(out2size >= insize))
                        abort();
                      memcpy(out2ptr, inptr, insize);
                      out2ptr += insize;
                      out2size -= insize;
                      inptr += insize;
                      insize = 0;
                      res = 0;
                    }
                    length = out2ptr - result;
                  }
                  if (res == (size_t)(-1)) {
                    if (result != initial_result)
                      free(result);
                    return -1;
                  }
                } else {
                  if (result != initial_result)
                    free(result);
                  return -1;
                }
          }
          if (!(in2size > 0 || (in1size == 0 && !do_final_flush1 && do_final_flush2)))
            break;
          if (grow) {
            allocated = 2 * allocated;
            char * memory;
            if (result == initial_result)
              memory = (char *)malloc(allocated);
            else
              memory = (char *)realloc(result, allocated);
            if (memory == ((void *)0)) {
              if (result != initial_result)
                free(result);
              (*__errno_location()) = 12;
              return -1;
            }
            if (result == initial_result)
              memcpy(memory, initial_result, length);
            result = memory;
          }
        }
        if (in2size > 0)
          memmove(utf8buf, in2ptr, in2size);
        utf8len = in2size;
      }
      if (res1 == (size_t)(-1)) {
        if (errno1 == 22)
          in1size = 0;
        else
          if (errno1 == 84) {
            if (result != initial_result)
              free(result);
            (*__errno_location()) = errno1;
            return -1;
          }
      }
    }
  }
  done:
  if (offsets != ((void *)0)) {
    {
      size_t i = srclen;
      for (; i > 0; ) {
        i.-;
        if (offsets[i] != (size_t)(-1)) {
          if (offsets[i] == length)
            offsets[i] = (size_t)(-1);
          break;
        }
      }
    }
  }
  if (result == tmp.buf) {
    size_t memsize = length + extra_alloc;
    if (*resultp != ((void *)0) && *lengthp >= memsize)
      result = *resultp;
    else {
      char * memory = (char *)malloc(memsize > 0 ? memsize : 1);
      if (memory != ((void *)0))
        result = memory;
      else {
        (*__errno_location()) = 12;
        return -1;
      }
    }
    memcpy(result, tmp.buf, length);
  } else
    if (result != *resultp && length + extra_alloc < allocated) {
      size_t memsize = length + extra_alloc;
      char * memory = (char *)realloc(result, memsize > 0 ? memsize : 1);
      if (memory != ((void *)0))
        result = memory;
    }
  *resultp = result;
  *lengthp = length;
  return 0;
}

c_fn int libunistring_mem_cd_iconveh(const char * src, size_t srclen, const iconveh_t * cd, enum iconv_ilseq_handler handler, size_t * offsets, char * * resultp, size_t * lengthp) {
  return mem_cd_iconveh_internal(src, srclen, cd->cd, cd->cd1, cd->cd2, handler, 0, offsets, resultp, lengthp);
}

c_fn char * libunistring_str_cd_iconveh(const char * src, const iconveh_t * cd, enum iconv_ilseq_handler handler) {
  char * result = ((void *)0);
  size_t length = 0;
  int retval = mem_cd_iconveh_internal(src, strlen(src), cd->cd, cd->cd1, cd->cd2, handler, 1, ((void *)0), &result, &length);
  if (retval < 0) {
    free(result);
    return ((void *)0);
  }
  result[length] = '\x00';
  return result;
}

c_fn int libunistring_mem_iconveh(const char * src, size_t srclen, const char * from_codeset, const char * to_codeset, enum iconv_ilseq_handler handler, size_t * offsets, char * * resultp, size_t * lengthp) {
  if (srclen == 0) {
    *lengthp = 0;
    return 0;
  } else
    if (offsets == ((void *)0) && libunistring_c_strcasecmp(from_codeset, to_codeset) == 0) {
      char * result;
      if (*resultp != ((void *)0) && *lengthp >= srclen)
        result = *resultp;
      else {
        result = (char *)malloc(srclen);
        if (result == ((void *)0)) {
          (*__errno_location()) = 12;
          return -1;
        }
      }
      memcpy(result, src, srclen);
      *resultp = result;
      *lengthp = srclen;
      return 0;
    } else {
      iconveh_t cd;
      if (libunistring_iconveh_open(to_codeset, from_codeset, &cd) < 0)
        return -1;
      char * result = *resultp;
      size_t length = *lengthp;
      int retval = libunistring_mem_cd_iconveh(src, srclen, &cd, handler, offsets, &result, &length);
      if (retval < 0) {
        int saved_errno = (*__errno_location());
        libunistring_iconveh_close(&cd);
        (*__errno_location()) = saved_errno;
      } else {
        if (libunistring_iconveh_close(&cd) < 0) {
          if (result != *resultp)
            free(result);
          return -1;
        }
        *resultp = result;
        *lengthp = length;
      }
      return retval;
    }
}

c_fn char * libunistring_str_iconveh(const char * src, const char * from_codeset, const char * to_codeset, enum iconv_ilseq_handler handler) {
  if (*src == '\x00' || libunistring_c_strcasecmp(from_codeset, to_codeset) == 0) {
    char * result = strdup(src);
    if (result == ((void *)0))
      (*__errno_location()) = 12;
    return result;
  } else {
    iconveh_t cd;
    if (libunistring_iconveh_open(to_codeset, from_codeset, &cd) < 0)
      return ((void *)0);
    char * result = libunistring_str_cd_iconveh(src, &cd, handler);
    if (result == ((void *)0)) {
      int saved_errno = (*__errno_location());
      libunistring_iconveh_close(&cd);
      (*__errno_location()) = saved_errno;
    } else {
      if (libunistring_iconveh_close(&cd) < 0) {
        free(result);
        return ((void *)0);
      }
    }
    return result;
  }
}

c_tu_end sourceTU

end Libunistring.Lib.Striconveh
