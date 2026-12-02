import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnistdio.UPrintfArgs

open C99

c_tu_begin sourceTU "lib/unistdio/u-printf-args.c"

c_include "stdarg.h"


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

c_typedef unsigned int wint_t;

c_typedef struct {
  int __count;
  union {
    unsigned int __wch;
    char __wchb[4];
  } __value;
} __mbstate_t;

c_typedef __mbstate_t mbstate_t;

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

c_fwd struct __va_list_tag;

c_proto extern int libunistring_u_printf_fetchargs(va_list args, arguments * a);

c_pp "extern void abort(void) __attribute__((nothrow, cold, noreturn));"
c_proto extern void abort(void);

c_fn int libunistring_u_printf_fetchargs(va_list args, arguments * a) {
  size_t i;
  argument * ap;
  for (i = 0, ap = &a->arg[0]; i < a->count; i++, ap++)
    switch (ap->type) {
    case TYPE_SCHAR:
      ap->a.a_schar = va_arg(args, int);
    break;
    case TYPE_UCHAR:
      ap->a.a_uchar = va_arg(args, int);
    break;
    case TYPE_SHORT:
      ap->a.a_short = va_arg(args, int);
    break;
    case TYPE_USHORT:
      ap->a.a_ushort = va_arg(args, int);
    break;
    case TYPE_INT:
      ap->a.a_int = va_arg(args, int);
    break;
    case TYPE_UINT:
      ap->a.a_uint = va_arg(args, unsigned int);
    break;
    case TYPE_LONGINT:
      ap->a.a_longint = va_arg(args, long);
    break;
    case TYPE_ULONGINT:
      ap->a.a_ulongint = va_arg(args, unsigned long);
    break;
    case TYPE_LONGLONGINT:
      ap->a.a_longlongint = va_arg(args, long long);
    break;
    case TYPE_ULONGLONGINT:
      ap->a.a_ulonglongint = va_arg(args, unsigned long long);
    break;
    case TYPE_INT8_T:
      ap->a.a_int8_t = va_arg(args, int);
    break;
    case TYPE_UINT8_T:
      ap->a.a_uint8_t = va_arg(args, int);
    break;
    case TYPE_INT16_T:
      ap->a.a_int16_t = va_arg(args, int);
    break;
    case TYPE_UINT16_T:
      ap->a.a_uint16_t = va_arg(args, int);
    break;
    case TYPE_INT32_T:
      ap->a.a_int32_t = va_arg(args, int32_t);
    break;
    case TYPE_UINT32_T:
      ap->a.a_uint32_t = va_arg(args, uint32_t);
    break;
    case TYPE_INT64_T:
      ap->a.a_int64_t = va_arg(args, int64_t);
    break;
    case TYPE_UINT64_T:
      ap->a.a_uint64_t = va_arg(args, uint64_t);
    break;
    case TYPE_INT_FAST8_T:
      ap->a.a_int_fast8_t = va_arg(args, int);
    break;
    case TYPE_UINT_FAST8_T:
      ap->a.a_uint_fast8_t = va_arg(args, int);
    break;
    case TYPE_INT_FAST16_T:
      ap->a.a_int_fast16_t = va_arg(args, int_fast16_t);
    break;
    case TYPE_UINT_FAST16_T:
      ap->a.a_uint_fast16_t = va_arg(args, uint_fast16_t);
    break;
    case TYPE_INT_FAST32_T:
      ap->a.a_int_fast32_t = va_arg(args, int_fast32_t);
    break;
    case TYPE_UINT_FAST32_T:
      ap->a.a_uint_fast32_t = va_arg(args, uint_fast32_t);
    break;
    case TYPE_INT_FAST64_T:
      ap->a.a_int_fast64_t = va_arg(args, int_fast64_t);
    break;
    case TYPE_UINT_FAST64_T:
      ap->a.a_uint_fast64_t = va_arg(args, uint_fast64_t);
    break;
    case TYPE_DOUBLE:
      ap->a.a_double = va_arg(args, double);
    break;
    case TYPE_LONGDOUBLE:
      ap->a.a_longdouble = va_arg(args, long double);
    break;
    case TYPE_CHAR:
      ap->a.a_char = va_arg(args, int);
    break;
    case TYPE_WIDE_CHAR:
      ap->a.a_wide_char = ((sizeof(wint_t)) < (sizeof(int)) ? (wint_t)va_arg(args, int) : va_arg(args, wint_t));
    break;
    case TYPE_STRING:
      ap->a.a_string = va_arg(args, const char *);
    if (ap->a.a_string == ((void *)0))
      ap->a.a_string = "(NULL)";
    break;
    case TYPE_WIDE_STRING:
      ap->a.a_wide_string = va_arg(args, const wchar_t *);
    if (ap->a.a_wide_string == ((void *)0)) {
      static const wchar_t wide_null_string[7] = { '(', 'N', 'U', 'L', 'L', ')', 0 };
      ap->a.a_wide_string = wide_null_string;
    }
    break;
    case TYPE_POINTER:
      ap->a.a_pointer = va_arg(args, void *);
    break;
    case TYPE_COUNT_SCHAR_POINTER:
      ap->a.a_count_schar_pointer = va_arg(args, signed char *);
    break;
    case TYPE_COUNT_SHORT_POINTER:
      ap->a.a_count_short_pointer = va_arg(args, short *);
    break;
    case TYPE_COUNT_INT_POINTER:
      ap->a.a_count_int_pointer = va_arg(args, int *);
    break;
    case TYPE_COUNT_LONGINT_POINTER:
      ap->a.a_count_longint_pointer = va_arg(args, long *);
    break;
    case TYPE_COUNT_LONGLONGINT_POINTER:
      ap->a.a_count_longlongint_pointer = va_arg(args, long long *);
    break;
    case TYPE_COUNT_INT8_T_POINTER:
      ap->a.a_count_int8_t_pointer = va_arg(args, int8_t *);
    break;
    case TYPE_COUNT_INT16_T_POINTER:
      ap->a.a_count_int16_t_pointer = va_arg(args, int16_t *);
    break;
    case TYPE_COUNT_INT32_T_POINTER:
      ap->a.a_count_int32_t_pointer = va_arg(args, int32_t *);
    break;
    case TYPE_COUNT_INT64_T_POINTER:
      ap->a.a_count_int64_t_pointer = va_arg(args, int64_t *);
    break;
    case TYPE_COUNT_INT_FAST8_T_POINTER:
      ap->a.a_count_int_fast8_t_pointer = va_arg(args, int_fast8_t *);
    break;
    case TYPE_COUNT_INT_FAST16_T_POINTER:
      ap->a.a_count_int_fast16_t_pointer = va_arg(args, int_fast16_t *);
    break;
    case TYPE_COUNT_INT_FAST32_T_POINTER:
      ap->a.a_count_int_fast32_t_pointer = va_arg(args, int_fast32_t *);
    break;
    case TYPE_COUNT_INT_FAST64_T_POINTER:
      ap->a.a_count_int_fast64_t_pointer = va_arg(args, int_fast64_t *);
    break;
    case TYPE_U8_STRING:
      ap->a.a_u8_string = va_arg(args, const uint8_t *);
    if (ap->a.a_u8_string == ((void *)0)) {
      static const uint8_t u8_null_string[7] = { '(', 'N', 'U', 'L', 'L', ')', 0 };
      ap->a.a_u8_string = u8_null_string;
    }
    break;
    case TYPE_U16_STRING:
      ap->a.a_u16_string = va_arg(args, const uint16_t *);
    if (ap->a.a_u16_string == ((void *)0)) {
      static const uint16_t u16_null_string[7] = { '(', 'N', 'U', 'L', 'L', ')', 0 };
      ap->a.a_u16_string = u16_null_string;
    }
    break;
    case TYPE_U32_STRING:
      ap->a.a_u32_string = va_arg(args, const uint32_t *);
    if (ap->a.a_u32_string == ((void *)0)) {
      static const uint32_t u32_null_string[7] = { '(', 'N', 'U', 'L', 'L', ')', 0 };
      ap->a.a_u32_string = u32_null_string;
    }
    break;
    case TYPE_NONE:
      return -1;
    default:
      abort();
    }
  return 0;
}

c_tu_end sourceTU

end Libunistring.LibUnistdio.UPrintfArgs
