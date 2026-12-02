import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnistdio.UlcPrintfParse

open C99

c_tu_begin sourceTU "lib/unistdio/ulc-printf-parse.c"


c_typedef long ptrdiff_t;

c_typedef unsigned long size_t;

c_typedef int wchar_t;

c_typedef signed char __int8_t;

c_typedef unsigned char __uint8_t;

c_typedef short __int16_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef long __intmax_t;

c_typedef __int8_t int8_t;

c_typedef __int16_t int16_t;

c_typedef __int32_t int32_t;

c_typedef __int64_t int64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef signed char int_fast8_t;

c_typedef long int_fast16_t;

c_typedef long int_fast32_t;

c_typedef long int_fast64_t;

c_typedef unsigned char uint_fast8_t;

c_typedef unsigned long uint_fast16_t;

c_typedef unsigned long uint_fast32_t;

c_typedef unsigned long uint_fast64_t;

c_typedef __intmax_t intmax_t;

c_typedef unsigned int wint_t;

c_typedef struct {
  int __count;
  union {
    unsigned int __wch;
    char __wchb[4];
  } __value;
} __mbstate_t;

c_typedef __mbstate_t mbstate_t;

c_proto extern void free(void * arg0);

c_pp "inline void libunistring_mbszero(mbstate_t *) __attribute__((nonnull(1)));"
c_pp "inline"
c_fn void libunistring_mbszero(mbstate_t * ps) {
  __builtin_memset(ps, 0, (sizeof(mbstate_t)));
}

c_typedef enum { TYPE_NONE, TYPE_SCHAR, TYPE_UCHAR, TYPE_SHORT, TYPE_USHORT, TYPE_INT, TYPE_UINT, TYPE_LONGINT, TYPE_ULONGINT, TYPE_LONGLONGINT, TYPE_ULONGLONGINT, TYPE_INT8_T, TYPE_UINT8_T, TYPE_INT16_T, TYPE_UINT16_T, TYPE_INT32_T, TYPE_UINT32_T, TYPE_INT64_T, TYPE_UINT64_T, TYPE_INT_FAST8_T, TYPE_UINT_FAST8_T, TYPE_INT_FAST16_T, TYPE_UINT_FAST16_T, TYPE_INT_FAST32_T, TYPE_UINT_FAST32_T, TYPE_INT_FAST64_T, TYPE_UINT_FAST64_T, TYPE_DOUBLE, TYPE_LONGDOUBLE, TYPE_CHAR, TYPE_WIDE_CHAR, TYPE_STRING, TYPE_WIDE_STRING, TYPE_POINTER, TYPE_COUNT_SCHAR_POINTER, TYPE_COUNT_SHORT_POINTER, TYPE_COUNT_INT_POINTER, TYPE_COUNT_LONGINT_POINTER, TYPE_COUNT_LONGLONGINT_POINTER, TYPE_COUNT_INT8_T_POINTER, TYPE_COUNT_INT16_T_POINTER, TYPE_COUNT_INT32_T_POINTER, TYPE_COUNT_INT64_T_POINTER, TYPE_COUNT_INT_FAST8_T_POINTER, TYPE_COUNT_INT_FAST16_T_POINTER, TYPE_COUNT_INT_FAST32_T_POINTER, TYPE_COUNT_INT_FAST64_T_POINTER, TYPE_U8_STRING, TYPE_U16_STRING, TYPE_U32_STRING } arg_type;

c_typedef struct {
  arg_type type;
  union {
    signed char a_schar;
    unsigned char a_uchar;
    short a_short;
    unsigned short a_ushort;
    int a_int;
    unsigned int a_uint;
    long a_longint;
    unsigned long a_ulongint;
    long long a_longlongint;
    unsigned long long a_ulonglongint;
    int8_t a_int8_t;
    uint8_t a_uint8_t;
    int16_t a_int16_t;
    uint16_t a_uint16_t;
    int32_t a_int32_t;
    uint32_t a_uint32_t;
    int64_t a_int64_t;
    uint64_t a_uint64_t;
    int_fast8_t a_int_fast8_t;
    uint_fast8_t a_uint_fast8_t;
    int_fast16_t a_int_fast16_t;
    uint_fast16_t a_uint_fast16_t;
    int_fast32_t a_int_fast32_t;
    uint_fast32_t a_uint_fast32_t;
    int_fast64_t a_int_fast64_t;
    uint_fast64_t a_uint_fast64_t;
    float a_float;
    double a_double;
    long double a_longdouble;
    int a_char;
    wint_t a_wide_char;
    const char * a_string;
    const wchar_t * a_wide_string;
    void * a_pointer;
    signed char * a_count_schar_pointer;
    short * a_count_short_pointer;
    int * a_count_int_pointer;
    long * a_count_longint_pointer;
    long long * a_count_longlongint_pointer;
    int8_t * a_count_int8_t_pointer;
    int16_t * a_count_int16_t_pointer;
    int32_t * a_count_int32_t_pointer;
    int64_t * a_count_int64_t_pointer;
    int_fast8_t * a_count_int_fast8_t_pointer;
    int_fast16_t * a_count_int_fast16_t_pointer;
    int_fast32_t * a_count_int_fast32_t_pointer;
    int_fast64_t * a_count_int_fast64_t_pointer;
    const uint8_t * a_u8_string;
    const uint16_t * a_u16_string;
    const uint32_t * a_u32_string;
  } a;
} argument;

c_typedef struct {
  size_t count;
  argument * arg;
  argument direct_alloc_arg[7];
} arguments;

c_typedef struct {
  const char * dir_start;
  const char * dir_end;
  int flags;
  const char * width_start;
  const char * width_end;
  size_t width_arg_index;
  const char * precision_start;
  const char * precision_end;
  size_t precision_arg_index;
  char conversion;
  size_t arg_index;
} char_directive;

c_typedef struct {
  size_t count;
  char_directive * dir;
  size_t max_width_length;
  size_t max_precision_length;
  char_directive direct_alloc_dir[7];
} char_directives;

c_proto extern int libunistring_ulc_printf_parse(const char * format, char_directives * d, arguments * a);

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"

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

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_pp "inline size_t libunistring_xsum(size_t, size_t) __attribute__((pure));"
c_pp "inline"
c_fn size_t libunistring_xsum(size_t size1, size_t size2) {
  if (2147483647 < (18446744073709551615UL)) {
    size_t sum = size1 + size2;
    return size1 <= sum ? sum : (18446744073709551615UL);
  }
  return size1 <= (18446744073709551615UL) - size2 ? size1 + size2 : (18446744073709551615UL);
}

c_pp "inline size_t libunistring_xsum3(size_t, size_t, size_t) __attribute__((pure));"
c_pp "inline"
c_fn size_t libunistring_xsum3(size_t size1, size_t size2, size_t size3) {
  return libunistring_xsum(libunistring_xsum(size1, size2), size3);
}

c_pp "inline size_t libunistring_xsum4(size_t, size_t, size_t, size_t) __attribute__((pure));"
c_pp "inline"
c_fn size_t libunistring_xsum4(size_t size1, size_t size2, size_t size3, size_t size4) {
  return libunistring_xsum(libunistring_xsum(libunistring_xsum(size1, size2), size3), size4);
}

c_pp "inline size_t libunistring_xmax(size_t, size_t) __attribute__((pure));"
c_pp "inline"
c_fn size_t libunistring_xmax(size_t size1, size_t size2) {
  return (size1 >= size2 ? size1 : size2);
}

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

c_fn int libunistring_ulc_printf_parse(const char * format, char_directives * d, arguments * a) {
  const char * cp = format;
  size_t arg_posn = 0;
  size_t d_allocated;
  size_t a_allocated;
  size_t max_width_length = 0;
  size_t max_precision_length = 0;
  d->count = 0;
  d_allocated = 7;
  d->dir = d->direct_alloc_dir;
  a->count = 0;
  a_allocated = 7;
  a->arg = a->direct_alloc_arg;
  while (*cp != '\x00') {
    char c = *cp++;
    if (c == '%') {
      size_t arg_index = (~(size_t)0);
      char_directive * dp = &d->dir[d->count];
      dp->dir_start = cp - 1;
      dp->flags = 0;
      dp->width_start = ((void *)0);
      dp->width_end = ((void *)0);
      dp->width_arg_index = (~(size_t)0);
      dp->precision_start = ((void *)0);
      dp->precision_end = ((void *)0);
      dp->precision_arg_index = (~(size_t)0);
      dp->arg_index = (~(size_t)0);
      if (*cp >= '0' && *cp <= '9') {
        const char * np;
        for (np = cp; *np >= '0' && *np <= '9'; np++)
          ;
        if (*np == '$') {
          size_t n = 0;
          for (np = cp; *np >= '0' && *np <= '9'; np++)
            n = libunistring_xsum(((n) <= (18446744073709551615UL) / (10) ? (size_t){ (n) } * (10) : (18446744073709551615UL)), *np - '0');
          if (n == 0)
            goto error;
          if ((n) == (18446744073709551615UL))
            goto error;
          arg_index = n - 1;
          cp = np + 1;
        }
      }
      for (; ; ) {
        if (*cp == '\x27') {
          dp->flags |= 1;
          cp++;
        } else
          if (*cp == '-') {
            dp->flags |= 2;
            cp++;
          } else
            if (*cp == '+') {
              dp->flags |= 4;
              cp++;
            } else
              if (*cp == ' ') {
                dp->flags |= 8;
                cp++;
              } else
                if (*cp == '#') {
                  dp->flags |= 16;
                  cp++;
                } else
                  if (*cp == '0') {
                    dp->flags |= 32;
                    cp++;
                  } else
                    if (*cp == 'I') {
                      dp->flags |= 64;
                      cp++;
                    } else
                      break;
      }
      if (*cp == '*') {
        dp->width_start = cp;
        cp++;
        dp->width_end = cp;
        if (max_width_length < 1)
          max_width_length = 1;
        if (*cp >= '0' && *cp <= '9') {
          const char * np;
          for (np = cp; *np >= '0' && *np <= '9'; np++)
            ;
          if (*np == '$') {
            size_t n = 0;
            for (np = cp; *np >= '0' && *np <= '9'; np++)
              n = libunistring_xsum(((n) <= (18446744073709551615UL) / (10) ? (size_t){ (n) } * (10) : (18446744073709551615UL)), *np - '0');
            if (n == 0)
              goto error;
            if ((n) == (18446744073709551615UL))
              goto error;
            dp->width_arg_index = n - 1;
            cp = np + 1;
          }
        }
        if (dp->width_arg_index == (~(size_t)0)) {
          dp->width_arg_index = arg_posn++;
          if (dp->width_arg_index == (~(size_t)0))
            goto error;
        }
        {
          size_t n = (dp->width_arg_index);
          if (n >= a_allocated) {
            size_t memory_size;
            argument * memory;
            a_allocated = ((a_allocated) <= (18446744073709551615UL) / (2) ? (size_t){ (a_allocated) } * (2) : (18446744073709551615UL));
            if (a_allocated <= n)
              a_allocated = libunistring_xsum(n, 1);
            memory_size = ((a_allocated) <= (18446744073709551615UL) / ((sizeof(argument))) ? (size_t){ (a_allocated) } * ((sizeof(argument))) : (18446744073709551615UL));
            if ((memory_size) == (18446744073709551615UL))
              goto out_of_memory;
            memory = (argument *)(a->arg != a->direct_alloc_arg ? realloc(a->arg, memory_size) : malloc(memory_size));
            if (memory == ((void *)0))
              goto out_of_memory;
            if (a->arg == a->direct_alloc_arg)
              memcpy(memory, a->arg, a->count * (sizeof(argument)));
            a->arg = memory;
          }
          while (a->count <= n)
            a->arg[a->count++].type = TYPE_NONE;
          if (a->arg[n].type == TYPE_NONE)
            a->arg[n].type = (TYPE_INT);
          else
            if (a->arg[n].type != (TYPE_INT))
              goto error;
        }
        ;
      } else
        if (*cp >= '0' && *cp <= '9') {
          size_t width_length;
          dp->width_start = cp;
          for (; *cp >= '0' && *cp <= '9'; cp++)
            ;
          dp->width_end = cp;
          width_length = dp->width_end - dp->width_start;
          if (max_width_length < width_length)
            max_width_length = width_length;
        }
      if (*cp == '.') {
        cp++;
        if (*cp == '*') {
          dp->precision_start = cp - 1;
          cp++;
          dp->precision_end = cp;
          if (max_precision_length < 2)
            max_precision_length = 2;
          if (*cp >= '0' && *cp <= '9') {
            const char * np;
            for (np = cp; *np >= '0' && *np <= '9'; np++)
              ;
            if (*np == '$') {
              size_t n = 0;
              for (np = cp; *np >= '0' && *np <= '9'; np++)
                n = libunistring_xsum(((n) <= (18446744073709551615UL) / (10) ? (size_t){ (n) } * (10) : (18446744073709551615UL)), *np - '0');
              if (n == 0)
                goto error;
              if ((n) == (18446744073709551615UL))
                goto error;
              dp->precision_arg_index = n - 1;
              cp = np + 1;
            }
          }
          if (dp->precision_arg_index == (~(size_t)0)) {
            dp->precision_arg_index = arg_posn++;
            if (dp->precision_arg_index == (~(size_t)0))
              goto error;
          }
          {
            size_t n = (dp->precision_arg_index);
            if (n >= a_allocated) {
              size_t memory_size;
              argument * memory;
              a_allocated = ((a_allocated) <= (18446744073709551615UL) / (2) ? (size_t){ (a_allocated) } * (2) : (18446744073709551615UL));
              if (a_allocated <= n)
                a_allocated = libunistring_xsum(n, 1);
              memory_size = ((a_allocated) <= (18446744073709551615UL) / ((sizeof(argument))) ? (size_t){ (a_allocated) } * ((sizeof(argument))) : (18446744073709551615UL));
              if ((memory_size) == (18446744073709551615UL))
                goto out_of_memory;
              memory = (argument *)(a->arg != a->direct_alloc_arg ? realloc(a->arg, memory_size) : malloc(memory_size));
              if (memory == ((void *)0))
                goto out_of_memory;
              if (a->arg == a->direct_alloc_arg)
                memcpy(memory, a->arg, a->count * (sizeof(argument)));
              a->arg = memory;
            }
            while (a->count <= n)
              a->arg[a->count++].type = TYPE_NONE;
            if (a->arg[n].type == TYPE_NONE)
              a->arg[n].type = (TYPE_INT);
            else
              if (a->arg[n].type != (TYPE_INT))
                goto error;
          }
          ;
        } else {
          size_t precision_length;
          dp->precision_start = cp - 1;
          for (; *cp >= '0' && *cp <= '9'; cp++)
            ;
          dp->precision_end = cp;
          precision_length = dp->precision_end - dp->precision_start;
          if (max_precision_length < precision_length)
            max_precision_length = precision_length;
        }
      }
      {
        arg_type signed_type = TYPE_INT;
        arg_type unsigned_type = TYPE_UINT;
        arg_type pointer_type = TYPE_COUNT_INT_POINTER;
        arg_type floatingpoint_type = TYPE_DOUBLE;
        if (*cp == 'h') {
          if (cp[1] == 'h') {
            signed_type = TYPE_SCHAR;
            unsigned_type = TYPE_UCHAR;
            pointer_type = TYPE_COUNT_SCHAR_POINTER;
            cp += 2;
          } else {
            signed_type = TYPE_SHORT;
            unsigned_type = TYPE_USHORT;
            pointer_type = TYPE_COUNT_SHORT_POINTER;
            cp++;
          }
        } else
          if (*cp == 'l') {
            if (cp[1] == 'l') {
              signed_type = TYPE_LONGLONGINT;
              unsigned_type = TYPE_ULONGLONGINT;
              pointer_type = TYPE_COUNT_LONGLONGINT_POINTER;
              floatingpoint_type = TYPE_LONGDOUBLE;
              cp += 2;
            } else {
              signed_type = TYPE_LONGINT;
              unsigned_type = TYPE_ULONGINT;
              pointer_type = TYPE_COUNT_LONGINT_POINTER;
              cp++;
            }
          } else
            if (*cp == 'j') {
              if ((sizeof(intmax_t)) > (sizeof(long))) {
                signed_type = TYPE_LONGLONGINT;
                unsigned_type = TYPE_ULONGLONGINT;
                pointer_type = TYPE_COUNT_LONGLONGINT_POINTER;
                floatingpoint_type = TYPE_LONGDOUBLE;
              } else
                if ((sizeof(intmax_t)) > (sizeof(int))) {
                  signed_type = TYPE_LONGINT;
                  unsigned_type = TYPE_ULONGINT;
                  pointer_type = TYPE_COUNT_LONGINT_POINTER;
                }
              cp++;
            } else
              if (*cp == 'z' || *cp == 'Z') {
                if ((sizeof(size_t)) > (sizeof(long))) {
                  signed_type = TYPE_LONGLONGINT;
                  unsigned_type = TYPE_ULONGLONGINT;
                  pointer_type = TYPE_COUNT_LONGLONGINT_POINTER;
                  floatingpoint_type = TYPE_LONGDOUBLE;
                } else
                  if ((sizeof(size_t)) > (sizeof(int))) {
                    signed_type = TYPE_LONGINT;
                    unsigned_type = TYPE_ULONGINT;
                    pointer_type = TYPE_COUNT_LONGINT_POINTER;
                  }
                cp++;
              } else
                if (*cp == 't') {
                  if ((sizeof(ptrdiff_t)) > (sizeof(long))) {
                    signed_type = TYPE_LONGLONGINT;
                    unsigned_type = TYPE_ULONGLONGINT;
                    pointer_type = TYPE_COUNT_LONGLONGINT_POINTER;
                    floatingpoint_type = TYPE_LONGDOUBLE;
                  } else
                    if ((sizeof(ptrdiff_t)) > (sizeof(int))) {
                      signed_type = TYPE_LONGINT;
                      unsigned_type = TYPE_ULONGINT;
                      pointer_type = TYPE_COUNT_LONGINT_POINTER;
                    }
                  cp++;
                } else
                  if (*cp == 'w') {
                    if (cp[1] == 'f') {
                      if (cp[2] == '8') {
                        signed_type = TYPE_INT_FAST8_T;
                        unsigned_type = TYPE_UINT_FAST8_T;
                        pointer_type = TYPE_COUNT_INT_FAST8_T_POINTER;
                        cp += 3;
                      } else
                        if (cp[2] == '1' && cp[3] == '6') {
                          signed_type = TYPE_INT_FAST16_T;
                          unsigned_type = TYPE_UINT_FAST16_T;
                          pointer_type = TYPE_COUNT_INT_FAST16_T_POINTER;
                          cp += 4;
                        } else
                          if (cp[2] == '3' && cp[3] == '2') {
                            signed_type = TYPE_INT_FAST32_T;
                            unsigned_type = TYPE_UINT_FAST32_T;
                            pointer_type = TYPE_COUNT_INT_FAST32_T_POINTER;
                            cp += 4;
                          } else
                            if (cp[2] == '6' && cp[3] == '4') {
                              signed_type = TYPE_INT_FAST64_T;
                              unsigned_type = TYPE_UINT_FAST64_T;
                              pointer_type = TYPE_COUNT_INT_FAST64_T_POINTER;
                              cp += 4;
                            }
                    } else {
                      if (cp[1] == '8') {
                        signed_type = TYPE_INT8_T;
                        unsigned_type = TYPE_UINT8_T;
                        pointer_type = TYPE_COUNT_INT8_T_POINTER;
                        cp += 2;
                      } else
                        if (cp[1] == '1' && cp[2] == '6') {
                          signed_type = TYPE_INT16_T;
                          unsigned_type = TYPE_UINT16_T;
                          pointer_type = TYPE_COUNT_INT16_T_POINTER;
                          cp += 3;
                        } else
                          if (cp[1] == '3' && cp[2] == '2') {
                            signed_type = TYPE_INT32_T;
                            unsigned_type = TYPE_UINT32_T;
                            pointer_type = TYPE_COUNT_INT32_T_POINTER;
                            cp += 3;
                          } else
                            if (cp[1] == '6' && cp[2] == '4') {
                              signed_type = TYPE_INT64_T;
                              unsigned_type = TYPE_UINT64_T;
                              pointer_type = TYPE_COUNT_INT64_T_POINTER;
                              cp += 3;
                            }
                    }
                  } else
                    if (*cp == 'L') {
                      signed_type = TYPE_LONGLONGINT;
                      unsigned_type = TYPE_ULONGLONGINT;
                      pointer_type = TYPE_COUNT_LONGLONGINT_POINTER;
                      floatingpoint_type = TYPE_LONGDOUBLE;
                      cp++;
                    }
        (void)pointer_type;
        arg_type type;
        c = *cp++;
        switch (c) {
        case 'd':
        case 'i':
          type = signed_type;
        break;
        case 'b':
        case 'o':
        case 'u':
        case 'x':
        case 'X':
        case 'B':
          type = unsigned_type;
        break;
        case 'f':
        case 'F':
        case 'e':
        case 'E':
        case 'g':
        case 'G':
        case 'a':
        case 'A':
          type = floatingpoint_type;
        break;
        case 'c':
          if (signed_type == TYPE_LONGINT || signed_type == TYPE_LONGLONGINT)
            type = TYPE_WIDE_CHAR;
          else
            type = TYPE_CHAR;
        break;
        case 'C':
          type = TYPE_WIDE_CHAR;
        c = 'c';
        break;
        case 's':
          if (signed_type == TYPE_LONGINT || signed_type == TYPE_LONGLONGINT)
            type = TYPE_WIDE_STRING;
          else
            type = TYPE_STRING;
        break;
        case 'S':
          type = TYPE_WIDE_STRING;
        c = 's';
        break;
        case 'p':
          type = TYPE_POINTER;
        break;
        case 'U':
          if (signed_type == TYPE_LONGLONGINT)
            type = TYPE_U32_STRING;
          else
            if (signed_type == TYPE_LONGINT)
              type = TYPE_U16_STRING;
            else
              type = TYPE_U8_STRING;
        break;
        case '%':
          type = TYPE_NONE;
        break;
        default:
          goto error;
        }
        if (type != TYPE_NONE) {
          dp->arg_index = arg_index;
          if (dp->arg_index == (~(size_t)0)) {
            dp->arg_index = arg_posn++;
            if (dp->arg_index == (~(size_t)0))
              goto error;
          }
          {
            size_t n = (dp->arg_index);
            if (n >= a_allocated) {
              size_t memory_size;
              argument * memory;
              a_allocated = ((a_allocated) <= (18446744073709551615UL) / (2) ? (size_t){ (a_allocated) } * (2) : (18446744073709551615UL));
              if (a_allocated <= n)
                a_allocated = libunistring_xsum(n, 1);
              memory_size = ((a_allocated) <= (18446744073709551615UL) / ((sizeof(argument))) ? (size_t){ (a_allocated) } * ((sizeof(argument))) : (18446744073709551615UL));
              if ((memory_size) == (18446744073709551615UL))
                goto out_of_memory;
              memory = (argument *)(a->arg != a->direct_alloc_arg ? realloc(a->arg, memory_size) : malloc(memory_size));
              if (memory == ((void *)0))
                goto out_of_memory;
              if (a->arg == a->direct_alloc_arg)
                memcpy(memory, a->arg, a->count * (sizeof(argument)));
              a->arg = memory;
            }
            while (a->count <= n)
              a->arg[a->count++].type = TYPE_NONE;
            if (a->arg[n].type == TYPE_NONE)
              a->arg[n].type = (type);
            else
              if (a->arg[n].type != (type))
                goto error;
          }
          ;
        }
        dp->conversion = c;
        dp->dir_end = cp;
      }
      d->count++;
      if (d->count >= d_allocated) {
        d_allocated = ((d_allocated) <= (18446744073709551615UL) / (2) ? (size_t){ (d_allocated) } * (2) : (18446744073709551615UL));
        size_t memory_size = ((d_allocated) <= (18446744073709551615UL) / ((sizeof(char_directive))) ? (size_t){ (d_allocated) } * ((sizeof(char_directive))) : (18446744073709551615UL));
        if ((memory_size) == (18446744073709551615UL))
          goto out_of_memory;
        char_directive * memory = (char_directive *)(d->dir != d->direct_alloc_dir ? realloc(d->dir, memory_size) : malloc(memory_size));
        if (memory == ((void *)0))
          goto out_of_memory;
        if (d->dir == d->direct_alloc_dir)
          memcpy(memory, d->dir, d->count * (sizeof(char_directive)));
        d->dir = memory;
      }
    } else
      if (!libunistring_c_isascii(c)) {
        goto error;
      }
  }
  d->dir[d->count].dir_start = cp;
  d->max_width_length = max_width_length;
  d->max_precision_length = max_precision_length;
  return 0;
  error:
  if (a->arg != a->direct_alloc_arg)
    free(a->arg);
  if (d->dir != d->direct_alloc_dir)
    free(d->dir);
  (*__errno_location()) = 22;
  return -1;
  out_of_memory:
  if (a->arg != a->direct_alloc_arg)
    free(a->arg);
  if (d->dir != d->direct_alloc_dir)
    free(d->dir);
  (*__errno_location()) = 12;
  return -1;
}

c_tu_end sourceTU

end Libunistring.LibUnistdio.UlcPrintfParse
