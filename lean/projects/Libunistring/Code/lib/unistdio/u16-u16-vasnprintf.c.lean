import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnistdio.U16U16Vasnprintf

open C99

c_tu_begin sourceTU "lib/unistdio/u16-u16-vasnprintf.c"

c_include "stdarg.h"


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

c_typedef uint32_t ucs4_t;

c_typedef struct {
  int __count;
  union {
    unsigned int __wch;
    char __wchb[4];
  } __value;
} __mbstate_t;

c_pp "extern int snprintf(char *restrict, size_t, const char *restrict, ...) __attribute__((nothrow));"
c_proto extern int snprintf(char * __s, size_t __maxlen, const char * __format, ...);

c_fwd struct __va_list_tag;

c_proto extern uint16_t * u16_u16_vasnprintf(uint16_t * resultbuf, size_t * lengthp, const uint16_t * format, va_list ap);

c_enum iconv_ilseq_handler { iconveh_error, iconveh_question_mark, iconveh_escape_sequence, iconveh_replacement_character };

c_proto extern const char * locale_charset(void);

c_proto extern uint16_t * u16_conv_from_encoding(const char * fromcode, enum iconv_ilseq_handler handler, const char * src, size_t srclen, size_t * offsets, uint16_t * resultbuf, size_t * lengthp);

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void abort(void) __attribute__((nothrow, cold, noreturn));"
c_proto extern void abort(void);

c_proto extern uint16_t * u8_to_u16(const uint8_t * s, size_t n, uint16_t * resultbuf, size_t * lengthp);

c_proto extern uint16_t * u32_to_u16(const uint32_t * s, size_t n, uint16_t * resultbuf, size_t * lengthp);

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

c_proto extern uint16_t * u16_cpy(uint16_t * dest, const uint16_t * src, size_t n);

c_proto extern uint16_t * u16_set(uint16_t * s, ucs4_t uc, size_t n);

c_pp "extern size_t u16_mbsnlen(const uint16_t *, size_t) __attribute__((pure));"
c_proto extern size_t u16_mbsnlen(const uint16_t * s, size_t n);

c_pp "extern int u8_strmblen(const uint8_t *) __attribute__((pure));"
c_proto extern int u8_strmblen(const uint8_t * s);

c_pp "extern int u16_strmblen(const uint16_t *) __attribute__((pure));"
c_proto extern int u16_strmblen(const uint16_t * s);

c_pp "extern int u32_strmblen(const uint32_t *) __attribute__((pure));"
c_proto extern int u32_strmblen(const uint32_t * s);

c_pp "extern size_t u8_strlen(const uint8_t *) __attribute__((pure));"
c_proto extern size_t u8_strlen(const uint8_t * s);

c_pp "extern size_t u16_strlen(const uint16_t *) __attribute__((pure));"
c_proto extern size_t u16_strlen(const uint16_t * s);

c_pp "extern size_t u32_strlen(const uint32_t *) __attribute__((pure));"
c_proto extern size_t u32_strlen(const uint32_t * s);

c_typedef unsigned int wint_t;

c_typedef __mbstate_t mbstate_t;

c_pp "extern size_t wcrtomb(char *restrict, wchar_t, mbstate_t *restrict) __attribute__((nothrow));"
c_proto extern size_t wcrtomb(char * __s, wchar_t __wc, mbstate_t * __ps);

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

c_proto extern int libunistring_u_printf_fetchargs(va_list args, arguments * a);

c_typedef struct {
  const uint16_t * dir_start;
  const uint16_t * dir_end;
  int flags;
  const uint16_t * width_start;
  const uint16_t * width_end;
  size_t width_arg_index;
  const uint16_t * precision_start;
  const uint16_t * precision_end;
  size_t precision_arg_index;
  uint16_t conversion;
  size_t arg_index;
} u16_directive;

c_typedef struct {
  size_t count;
  u16_directive * dir;
  size_t max_width_length;
  size_t max_precision_length;
  u16_directive direct_alloc_dir[7];
} u16_directives;

c_proto extern int libunistring_u16_printf_parse(const uint16_t * format, u16_directives * d, arguments * a);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern size_t strnlen(const char *, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern size_t strnlen(const char * __string, size_t __maxlen);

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

c_fn uint16_t * u16_u16_vasnprintf(uint16_t * resultbuf, size_t * lengthp, const uint16_t * format, va_list args) {
  u16_directives d;
  arguments a;
  if (libunistring_u16_printf_parse(format, &d, &a) < 0)
    return ((void *)0);
  if (libunistring_u_printf_fetchargs(args, &a) < 0)
    goto fail_1_with_EINVAL;
  {
    size_t buf_neededlength = libunistring_xsum4(7, d.max_width_length, d.max_precision_length, 6);
    char * buf;
    char * buf_malloced;
    if (buf_neededlength < 4000 / (sizeof(char))) {
      buf = (char *)__builtin_alloca(buf_neededlength * (sizeof(char)));
      buf_malloced = ((void *)0);
    } else {
      size_t buf_memsize = ((buf_neededlength) <= (18446744073709551615UL) / ((sizeof(char))) ? (size_t){ (buf_neededlength) } * ((sizeof(char))) : (18446744073709551615UL));
      if ((buf_memsize) == (18446744073709551615UL))
        goto out_of_memory_1;
      buf = (char *)malloc(buf_memsize);
      if (buf == ((void *)0))
        goto out_of_memory_1;
      buf_malloced = buf;
    }
    uint16_t * result = resultbuf;
    size_t allocated = (resultbuf != ((void *)0) ? *lengthp : 0);
    size_t length = 0;
    const uint16_t * cp;
    size_t di;
    u16_directive * dp;
    for (cp = format, di = 0, dp = &d.dir[0]; ; cp = dp->dir_end, di++, dp++) {
      if (cp != dp->dir_start) {
        size_t n = dp->dir_start - cp;
        size_t augmented_length = libunistring_xsum(length, n);
        if (((augmented_length)) > allocated) {
          allocated = (allocated > 0 ? ((allocated) <= (18446744073709551615UL) / (2) ? (size_t){ (allocated) } * (2) : (18446744073709551615UL)) : 12);
          if (((augmented_length)) > allocated)
            allocated = ((augmented_length));
          size_t memory_size = ((allocated) <= (18446744073709551615UL) / ((sizeof(uint16_t))) ? (size_t){ (allocated) } * ((sizeof(uint16_t))) : (18446744073709551615UL));
          if ((memory_size) == (18446744073709551615UL))
            goto out_of_memory;
          uint16_t * memory;
          if (result == resultbuf)
            memory = (uint16_t *)malloc(memory_size);
          else
            memory = (uint16_t *)realloc(result, memory_size);
          if (memory == ((void *)0))
            goto out_of_memory;
          if (result == resultbuf && length > 0)
            u16_cpy(memory, result, length);
          result = memory;
        }
        ;
        if ((sizeof(uint16_t)) == (sizeof(uint16_t))) {
          u16_cpy(result + length, (const uint16_t *)cp, n);
          length = augmented_length;
        } else {
          do
            result[length++] = *cp++;
          while (.-n > 0);
        }
      }
      if (di == d.count)
        break;
      if (dp->conversion == '%') {
        size_t augmented_length;
        if (!(dp->arg_index == (~(size_t)0)))
          abort();
        augmented_length = libunistring_xsum(length, 1);
        if (((augmented_length)) > allocated) {
          allocated = (allocated > 0 ? ((allocated) <= (18446744073709551615UL) / (2) ? (size_t){ (allocated) } * (2) : (18446744073709551615UL)) : 12);
          if (((augmented_length)) > allocated)
            allocated = ((augmented_length));
          size_t memory_size = ((allocated) <= (18446744073709551615UL) / ((sizeof(uint16_t))) ? (size_t){ (allocated) } * ((sizeof(uint16_t))) : (18446744073709551615UL));
          if ((memory_size) == (18446744073709551615UL))
            goto out_of_memory;
          uint16_t * memory;
          if (result == resultbuf)
            memory = (uint16_t *)malloc(memory_size);
          else
            memory = (uint16_t *)realloc(result, memory_size);
          if (memory == ((void *)0))
            goto out_of_memory;
          if (result == resultbuf && length > 0)
            u16_cpy(memory, result, length);
          result = memory;
        }
        ;
        result[length] = '%';
        length = augmented_length;
      } else {
        if (!(dp->arg_index != (~(size_t)0)))
          abort();
        if (dp->conversion == 'n') {
          abort();
        } else
          if (dp->conversion == 'U') {
            arg_type type = a.arg[dp->arg_index].type;
            int flags = dp->flags;
            int has_width = 0;
            size_t width = 0;
            if (dp->width_start != dp->width_end) {
              if (dp->width_arg_index != (~(size_t)0)) {
                if (!(a.arg[dp->width_arg_index].type == TYPE_INT))
                  abort();
                int arg = a.arg[dp->width_arg_index].a.a_int;
                width = arg;
                if (arg < 0) {
                  flags |= 2;
                  width = -width;
                }
              } else {
                const uint16_t * digitp = dp->width_start;
                do
                  width = libunistring_xsum(((width) <= (18446744073709551615UL) / (10) ? (size_t){ (width) } * (10) : (18446744073709551615UL)), *digitp++ - '0');
                while (digitp != dp->width_end);
              }
              if (width > (size_t)2147483647)
                goto overflow;
              has_width = 1;
            }
            int has_precision = 0;
            size_t precision = 0;
            if (dp->precision_start != dp->precision_end) {
              if (dp->precision_arg_index != (~(size_t)0)) {
                if (!(a.arg[dp->precision_arg_index].type == TYPE_INT))
                  abort();
                int arg = a.arg[dp->precision_arg_index].a.a_int;
                if (arg >= 0) {
                  precision = arg;
                  has_precision = 1;
                }
              } else {
                const uint16_t * digitp = dp->precision_start + 1;
                precision = 0;
                while (digitp != dp->precision_end)
                  precision = libunistring_xsum(((precision) <= (18446744073709551615UL) / (10) ? (size_t){ (precision) } * (10) : (18446744073709551615UL)), *digitp++ - '0');
                has_precision = 1;
              }
            }
            switch (type) {
            case TYPE_U8_STRING:
              {
                const uint8_t * arg = a.arg[dp->arg_index].a.a_u8_string;
                const uint8_t * arg_end;
                size_t characters;
                if (has_precision) {
                  arg_end = arg;
                  characters = 0;
                  for (; precision > 0; precision.-) {
                    int count = u8_strmblen(arg_end);
                    if (count == 0)
                      break;
                    if (count < 0)
                      goto fail_with_EILSEQ;
                    arg_end += count;
                    characters++;
                  }
                } else
                  if (has_width) {
                    arg_end = arg;
                    characters = 0;
                    for (; ; ) {
                      int count = u8_strmblen(arg_end);
                      if (count == 0)
                        break;
                      if (count < 0)
                        goto fail_with_EILSEQ;
                      arg_end += count;
                      characters++;
                    }
                  } else {
                    arg_end = arg + u8_strlen(arg);
                    characters = 0;
                  }
                if (characters < width && !(flags & 2)) {
                  size_t n = width - characters;
                  if (((libunistring_xsum(length, n))) > allocated) {
                    allocated = (allocated > 0 ? ((allocated) <= (18446744073709551615UL) / (2) ? (size_t){ (allocated) } * (2) : (18446744073709551615UL)) : 12);
                    if (((libunistring_xsum(length, n))) > allocated)
                      allocated = ((libunistring_xsum(length, n)));
                    size_t memory_size = ((allocated) <= (18446744073709551615UL) / ((sizeof(uint16_t))) ? (size_t){ (allocated) } * ((sizeof(uint16_t))) : (18446744073709551615UL));
                    if ((memory_size) == (18446744073709551615UL))
                      goto out_of_memory;
                    uint16_t * memory;
                    if (result == resultbuf)
                      memory = (uint16_t *)malloc(memory_size);
                    else
                      memory = (uint16_t *)realloc(result, memory_size);
                    if (memory == ((void *)0))
                      goto out_of_memory;
                    if (result == resultbuf && length > 0)
                      u16_cpy(memory, result, length);
                    result = memory;
                  }
                  ;
                  u16_set(result + length, ' ', n);
                  length += n;
                }
                {
                  uint16_t * converted = result + length;
                  size_t converted_len = allocated - length;
                  converted = u8_to_u16(arg, arg_end - arg, converted, &converted_len);
                  if (converted == ((void *)0))
                    goto fail_with_errno;
                  if (converted != result + length) {
                    if ((libunistring_xsum(length, converted_len)) > allocated) {
                      allocated = (allocated > 0 ? ((allocated) <= (18446744073709551615UL) / (2) ? (size_t){ (allocated) } * (2) : (18446744073709551615UL)) : 12);
                      if ((libunistring_xsum(length, converted_len)) > allocated)
                        allocated = (libunistring_xsum(length, converted_len));
                      size_t memory_size = ((allocated) <= (18446744073709551615UL) / ((sizeof(uint16_t))) ? (size_t){ (allocated) } * ((sizeof(uint16_t))) : (18446744073709551615UL));
                      if ((memory_size) == (18446744073709551615UL)) {
                        free(converted);
                        goto out_of_memory;
                      }
                      uint16_t * memory;
                      if (result == resultbuf)
                        memory = (uint16_t *)malloc(memory_size);
                      else
                        memory = (uint16_t *)realloc(result, memory_size);
                      if (memory == ((void *)0)) {
                        free(converted);
                        goto out_of_memory;
                      }
                      if (result == resultbuf && length > 0)
                        u16_cpy(memory, result, length);
                      result = memory;
                    }
                    ;
                    u16_cpy(result + length, converted, converted_len);
                    free(converted);
                  }
                  length += converted_len;
                }
                if (characters < width && (flags & 2)) {
                  size_t n = width - characters;
                  if (((libunistring_xsum(length, n))) > allocated) {
                    allocated = (allocated > 0 ? ((allocated) <= (18446744073709551615UL) / (2) ? (size_t){ (allocated) } * (2) : (18446744073709551615UL)) : 12);
                    if (((libunistring_xsum(length, n))) > allocated)
                      allocated = ((libunistring_xsum(length, n)));
                    size_t memory_size = ((allocated) <= (18446744073709551615UL) / ((sizeof(uint16_t))) ? (size_t){ (allocated) } * ((sizeof(uint16_t))) : (18446744073709551615UL));
                    if ((memory_size) == (18446744073709551615UL))
                      goto out_of_memory;
                    uint16_t * memory;
                    if (result == resultbuf)
                      memory = (uint16_t *)malloc(memory_size);
                    else
                      memory = (uint16_t *)realloc(result, memory_size);
                    if (memory == ((void *)0))
                      goto out_of_memory;
                    if (result == resultbuf && length > 0)
                      u16_cpy(memory, result, length);
                    result = memory;
                  }
                  ;
                  u16_set(result + length, ' ', n);
                  length += n;
                }
              }
            break;
            case TYPE_U16_STRING:
              {
                const uint16_t * arg = a.arg[dp->arg_index].a.a_u16_string;
                const uint16_t * arg_end;
                size_t characters;
                if (has_precision) {
                  arg_end = arg;
                  characters = 0;
                  for (; precision > 0; precision.-) {
                    int count = u16_strmblen(arg_end);
                    if (count == 0)
                      break;
                    if (count < 0)
                      goto fail_with_EILSEQ;
                    arg_end += count;
                    characters++;
                  }
                } else
                  if (has_width) {
                    arg_end = arg;
                    characters = 0;
                    for (; ; ) {
                      int count = u16_strmblen(arg_end);
                      if (count == 0)
                        break;
                      if (count < 0)
                        goto fail_with_EILSEQ;
                      arg_end += count;
                      characters++;
                    }
                  } else {
                    arg_end = arg + u16_strlen(arg);
                    characters = 0;
                  }
                if (characters < width && !(flags & 2)) {
                  size_t n = width - characters;
                  if (((libunistring_xsum(length, n))) > allocated) {
                    allocated = (allocated > 0 ? ((allocated) <= (18446744073709551615UL) / (2) ? (size_t){ (allocated) } * (2) : (18446744073709551615UL)) : 12);
                    if (((libunistring_xsum(length, n))) > allocated)
                      allocated = ((libunistring_xsum(length, n)));
                    size_t memory_size = ((allocated) <= (18446744073709551615UL) / ((sizeof(uint16_t))) ? (size_t){ (allocated) } * ((sizeof(uint16_t))) : (18446744073709551615UL));
                    if ((memory_size) == (18446744073709551615UL))
                      goto out_of_memory;
                    uint16_t * memory;
                    if (result == resultbuf)
                      memory = (uint16_t *)malloc(memory_size);
                    else
                      memory = (uint16_t *)realloc(result, memory_size);
                    if (memory == ((void *)0))
                      goto out_of_memory;
                    if (result == resultbuf && length > 0)
                      u16_cpy(memory, result, length);
                    result = memory;
                  }
                  ;
                  u16_set(result + length, ' ', n);
                  length += n;
                }
                {
                  size_t n = arg_end - arg;
                  if (((libunistring_xsum(length, n))) > allocated) {
                    allocated = (allocated > 0 ? ((allocated) <= (18446744073709551615UL) / (2) ? (size_t){ (allocated) } * (2) : (18446744073709551615UL)) : 12);
                    if (((libunistring_xsum(length, n))) > allocated)
                      allocated = ((libunistring_xsum(length, n)));
                    size_t memory_size = ((allocated) <= (18446744073709551615UL) / ((sizeof(uint16_t))) ? (size_t){ (allocated) } * ((sizeof(uint16_t))) : (18446744073709551615UL));
                    if ((memory_size) == (18446744073709551615UL))
                      goto out_of_memory;
                    uint16_t * memory;
                    if (result == resultbuf)
                      memory = (uint16_t *)malloc(memory_size);
                    else
                      memory = (uint16_t *)realloc(result, memory_size);
                    if (memory == ((void *)0))
                      goto out_of_memory;
                    if (result == resultbuf && length > 0)
                      u16_cpy(memory, result, length);
                    result = memory;
                  }
                  ;
                  u16_cpy(result + length, arg, n);
                  length += n;
                }
                if (characters < width && (flags & 2)) {
                  size_t n = width - characters;
                  if (((libunistring_xsum(length, n))) > allocated) {
                    allocated = (allocated > 0 ? ((allocated) <= (18446744073709551615UL) / (2) ? (size_t){ (allocated) } * (2) : (18446744073709551615UL)) : 12);
                    if (((libunistring_xsum(length, n))) > allocated)
                      allocated = ((libunistring_xsum(length, n)));
                    size_t memory_size = ((allocated) <= (18446744073709551615UL) / ((sizeof(uint16_t))) ? (size_t){ (allocated) } * ((sizeof(uint16_t))) : (18446744073709551615UL));
                    if ((memory_size) == (18446744073709551615UL))
                      goto out_of_memory;
                    uint16_t * memory;
                    if (result == resultbuf)
                      memory = (uint16_t *)malloc(memory_size);
                    else
                      memory = (uint16_t *)realloc(result, memory_size);
                    if (memory == ((void *)0))
                      goto out_of_memory;
                    if (result == resultbuf && length > 0)
                      u16_cpy(memory, result, length);
                    result = memory;
                  }
                  ;
                  u16_set(result + length, ' ', n);
                  length += n;
                }
              }
            break;
            case TYPE_U32_STRING:
              {
                const uint32_t * arg = a.arg[dp->arg_index].a.a_u32_string;
                const uint32_t * arg_end;
                size_t characters;
                if (has_precision) {
                  arg_end = arg;
                  characters = 0;
                  for (; precision > 0; precision.-) {
                    int count = u32_strmblen(arg_end);
                    if (count == 0)
                      break;
                    if (count < 0)
                      goto fail_with_EILSEQ;
                    arg_end += count;
                    characters++;
                  }
                } else
                  if (has_width) {
                    arg_end = arg;
                    characters = 0;
                    for (; ; ) {
                      int count = u32_strmblen(arg_end);
                      if (count == 0)
                        break;
                      if (count < 0)
                        goto fail_with_EILSEQ;
                      arg_end += count;
                      characters++;
                    }
                  } else {
                    arg_end = arg + u32_strlen(arg);
                    characters = 0;
                  }
                if (characters < width && !(flags & 2)) {
                  size_t n = width - characters;
                  if (((libunistring_xsum(length, n))) > allocated) {
                    allocated = (allocated > 0 ? ((allocated) <= (18446744073709551615UL) / (2) ? (size_t){ (allocated) } * (2) : (18446744073709551615UL)) : 12);
                    if (((libunistring_xsum(length, n))) > allocated)
                      allocated = ((libunistring_xsum(length, n)));
                    size_t memory_size = ((allocated) <= (18446744073709551615UL) / ((sizeof(uint16_t))) ? (size_t){ (allocated) } * ((sizeof(uint16_t))) : (18446744073709551615UL));
                    if ((memory_size) == (18446744073709551615UL))
                      goto out_of_memory;
                    uint16_t * memory;
                    if (result == resultbuf)
                      memory = (uint16_t *)malloc(memory_size);
                    else
                      memory = (uint16_t *)realloc(result, memory_size);
                    if (memory == ((void *)0))
                      goto out_of_memory;
                    if (result == resultbuf && length > 0)
                      u16_cpy(memory, result, length);
                    result = memory;
                  }
                  ;
                  u16_set(result + length, ' ', n);
                  length += n;
                }
                {
                  uint16_t * converted = result + length;
                  size_t converted_len = allocated - length;
                  converted = u32_to_u16(arg, arg_end - arg, converted, &converted_len);
                  if (converted == ((void *)0))
                    goto fail_with_errno;
                  if (converted != result + length) {
                    if ((libunistring_xsum(length, converted_len)) > allocated) {
                      allocated = (allocated > 0 ? ((allocated) <= (18446744073709551615UL) / (2) ? (size_t){ (allocated) } * (2) : (18446744073709551615UL)) : 12);
                      if ((libunistring_xsum(length, converted_len)) > allocated)
                        allocated = (libunistring_xsum(length, converted_len));
                      size_t memory_size = ((allocated) <= (18446744073709551615UL) / ((sizeof(uint16_t))) ? (size_t){ (allocated) } * ((sizeof(uint16_t))) : (18446744073709551615UL));
                      if ((memory_size) == (18446744073709551615UL)) {
                        free(converted);
                        goto out_of_memory;
                      }
                      uint16_t * memory;
                      if (result == resultbuf)
                        memory = (uint16_t *)malloc(memory_size);
                      else
                        memory = (uint16_t *)realloc(result, memory_size);
                      if (memory == ((void *)0)) {
                        free(converted);
                        goto out_of_memory;
                      }
                      if (result == resultbuf && length > 0)
                        u16_cpy(memory, result, length);
                      result = memory;
                    }
                    ;
                    u16_cpy(result + length, converted, converted_len);
                    free(converted);
                  }
                  length += converted_len;
                }
                if (characters < width && (flags & 2)) {
                  size_t n = width - characters;
                  if (((libunistring_xsum(length, n))) > allocated) {
                    allocated = (allocated > 0 ? ((allocated) <= (18446744073709551615UL) / (2) ? (size_t){ (allocated) } * (2) : (18446744073709551615UL)) : 12);
                    if (((libunistring_xsum(length, n))) > allocated)
                      allocated = ((libunistring_xsum(length, n)));
                    size_t memory_size = ((allocated) <= (18446744073709551615UL) / ((sizeof(uint16_t))) ? (size_t){ (allocated) } * ((sizeof(uint16_t))) : (18446744073709551615UL));
                    if ((memory_size) == (18446744073709551615UL))
                      goto out_of_memory;
                    uint16_t * memory;
                    if (result == resultbuf)
                      memory = (uint16_t *)malloc(memory_size);
                    else
                      memory = (uint16_t *)realloc(result, memory_size);
                    if (memory == ((void *)0))
                      goto out_of_memory;
                    if (result == resultbuf && length > 0)
                      u16_cpy(memory, result, length);
                    result = memory;
                  }
                  ;
                  u16_set(result + length, ' ', n);
                  length += n;
                }
              }
            break;
            default:
              abort();
            }
          } else
            if (dp->conversion == 's' && a.arg[dp->arg_index].type != TYPE_WIDE_STRING) {
              int flags = dp->flags;
              int has_width = 0;
              size_t width = 0;
              if (dp->width_start != dp->width_end) {
                if (dp->width_arg_index != (~(size_t)0)) {
                  if (!(a.arg[dp->width_arg_index].type == TYPE_INT))
                    abort();
                  int arg = a.arg[dp->width_arg_index].a.a_int;
                  width = arg;
                  if (arg < 0) {
                    flags |= 2;
                    width = -width;
                  }
                } else {
                  const uint16_t * digitp = dp->width_start;
                  do
                    width = libunistring_xsum(((width) <= (18446744073709551615UL) / (10) ? (size_t){ (width) } * (10) : (18446744073709551615UL)), *digitp++ - '0');
                  while (digitp != dp->width_end);
                }
                if (width > (size_t)2147483647)
                  goto overflow;
                has_width = 1;
              }
              int has_precision = 0;
              size_t precision = 6;
              if (dp->precision_start != dp->precision_end) {
                if (dp->precision_arg_index != (~(size_t)0)) {
                  if (!(a.arg[dp->precision_arg_index].type == TYPE_INT))
                    abort();
                  int arg = a.arg[dp->precision_arg_index].a.a_int;
                  if (arg >= 0) {
                    precision = arg;
                    has_precision = 1;
                  }
                } else {
                  const uint16_t * digitp = dp->precision_start + 1;
                  precision = 0;
                  while (digitp != dp->precision_end)
                    precision = libunistring_xsum(((precision) <= (18446744073709551615UL) / (10) ? (size_t){ (precision) } * (10) : (18446744073709551615UL)), *digitp++ - '0');
                  has_precision = 1;
                }
              }
              {
                const char * arg = a.arg[dp->arg_index].a.a_string;
                size_t bytes;
                if (has_precision) {
                  bytes = strnlen(arg, precision);
                } else {
                  bytes = strlen(arg);
                }
                uint16_t * tmpdst;
                size_t tmpdst_len;
                tmpdst = u16_conv_from_encoding(locale_charset(), iconveh_question_mark, arg, bytes, ((void *)0), ((void *)0), &tmpdst_len);
                if (tmpdst == ((void *)0))
                  goto fail_with_errno;
                size_t w;
                if (has_width) {
                  w = u16_mbsnlen(tmpdst, tmpdst_len);
                } else
                  w = 0;
                {
                  size_t total = tmpdst_len + (w < width ? width - w : 0);
                  if ((libunistring_xsum(length, total)) > allocated) {
                    allocated = (allocated > 0 ? ((allocated) <= (18446744073709551615UL) / (2) ? (size_t){ (allocated) } * (2) : (18446744073709551615UL)) : 12);
                    if ((libunistring_xsum(length, total)) > allocated)
                      allocated = (libunistring_xsum(length, total));
                    size_t memory_size = ((allocated) <= (18446744073709551615UL) / ((sizeof(uint16_t))) ? (size_t){ (allocated) } * ((sizeof(uint16_t))) : (18446744073709551615UL));
                    if ((memory_size) == (18446744073709551615UL)) {
                      free(tmpdst);
                      goto out_of_memory;
                    }
                    uint16_t * memory;
                    if (result == resultbuf)
                      memory = (uint16_t *)malloc(memory_size);
                    else
                      memory = (uint16_t *)realloc(result, memory_size);
                    if (memory == ((void *)0)) {
                      free(tmpdst);
                      goto out_of_memory;
                    }
                    if (result == resultbuf && length > 0)
                      u16_cpy(memory, result, length);
                    result = memory;
                  }
                  ;
                  if (w < width && !(flags & 2)) {
                    size_t n = width - w;
                    u16_set(result + length, ' ', n);
                    length += n;
                  }
                  u16_cpy(result + length, tmpdst, tmpdst_len);
                  free(tmpdst);
                  length += tmpdst_len;
                  if (w < width && (flags & 2)) {
                    size_t n = width - w;
                    u16_set(result + length, ' ', n);
                    length += n;
                  }
                }
              }
            } else
              if (dp->conversion == 's' && a.arg[dp->arg_index].type == TYPE_WIDE_STRING) {
                int flags = dp->flags;
                int has_width = 0;
                size_t width = 0;
                if (dp->width_start != dp->width_end) {
                  if (dp->width_arg_index != (~(size_t)0)) {
                    if (!(a.arg[dp->width_arg_index].type == TYPE_INT))
                      abort();
                    int arg = a.arg[dp->width_arg_index].a.a_int;
                    width = arg;
                    if (arg < 0) {
                      flags |= 2;
                      width = -width;
                    }
                  } else {
                    const uint16_t * digitp = dp->width_start;
                    do
                      width = libunistring_xsum(((width) <= (18446744073709551615UL) / (10) ? (size_t){ (width) } * (10) : (18446744073709551615UL)), *digitp++ - '0');
                    while (digitp != dp->width_end);
                  }
                  if (width > (size_t)2147483647)
                    goto overflow;
                  has_width = 1;
                }
                int has_precision = 0;
                size_t precision = 6;
                if (dp->precision_start != dp->precision_end) {
                  if (dp->precision_arg_index != (~(size_t)0)) {
                    if (!(a.arg[dp->precision_arg_index].type == TYPE_INT))
                      abort();
                    int arg = a.arg[dp->precision_arg_index].a.a_int;
                    if (arg >= 0) {
                      precision = arg;
                      has_precision = 1;
                    }
                  } else {
                    const uint16_t * digitp = dp->precision_start + 1;
                    precision = 0;
                    while (digitp != dp->precision_end)
                      precision = libunistring_xsum(((precision) <= (18446744073709551615UL) / (10) ? (size_t){ (precision) } * (10) : (18446744073709551615UL)), *digitp++ - '0');
                    has_precision = 1;
                  }
                }
                {
                  const wchar_t * arg = a.arg[dp->arg_index].a.a_wide_string;
                  const wchar_t * arg_end;
                  size_t bytes;
                  uint16_t * tmpdst;
                  size_t tmpdst_len;
                  size_t w;
                  if (has_precision) {
                    mbstate_t state;
                    libunistring_mbszero(&state);
                    arg_end = arg;
                    bytes = 0;
                    while (precision > 0) {
                      if (*arg_end == 0)
                        break;
                      char cbuf[64];
                      int count = wcrtomb((cbuf), (*arg_end), (&state));
                      if (count < 0)
                        goto fail_with_EILSEQ;
                      if (precision < (unsigned int)count)
                        break;
                      arg_end++;
                      bytes += count;
                      precision -= count;
                    }
                  } else {
                    mbstate_t state;
                    libunistring_mbszero(&state);
                    arg_end = arg;
                    bytes = 0;
                    for (; ; ) {
                      if (*arg_end == 0)
                        break;
                      char cbuf[64];
                      int count = wcrtomb((cbuf), (*arg_end), (&state));
                      if (count < 0)
                        goto fail_with_EILSEQ;
                      arg_end++;
                      bytes += count;
                    }
                  }
                  {
                    char * tmpsrc = (char *)malloc(bytes * (sizeof(char)));
                    if (tmpsrc == ((void *)0))
                      goto out_of_memory;
                    {
                      char * tmpptr = tmpsrc;
                      mbstate_t state;
                      libunistring_mbszero(&state);
                      {
                        size_t remaining = bytes;
                        for (; ; ) {
                          if (!(remaining > 0))
                            goto done_rem;
                          if (*arg == 0)
                            abort();
                          char cbuf[64];
                          int count = wcrtomb((cbuf), (*arg), (&state));
                          if (count <= 0)
                            abort();
                          memcpy(tmpptr, cbuf, count);
                          tmpptr += count;
                          arg++;
                          remaining -= count;
                        }
                        }
                        done_rem:
                        ;
                      if (!(arg == arg_end))
                        abort();
                    }
                    tmpdst = u16_conv_from_encoding(locale_charset(), iconveh_question_mark, tmpsrc, bytes, ((void *)0), ((void *)0), &tmpdst_len);
                    if (tmpdst == ((void *)0)) {
                      free(tmpsrc);
                      goto fail_with_errno;
                    }
                    free(tmpsrc);
                  }
                  if (has_width) {
                    w = u16_mbsnlen(tmpdst, tmpdst_len);
                  } else
                    w = 0;
                  if (w < width && !(flags & 2)) {
                    size_t n = width - w;
                    if ((libunistring_xsum(length, n)) > allocated) {
                      allocated = (allocated > 0 ? ((allocated) <= (18446744073709551615UL) / (2) ? (size_t){ (allocated) } * (2) : (18446744073709551615UL)) : 12);
                      if ((libunistring_xsum(length, n)) > allocated)
                        allocated = (libunistring_xsum(length, n));
                      size_t memory_size = ((allocated) <= (18446744073709551615UL) / ((sizeof(uint16_t))) ? (size_t){ (allocated) } * ((sizeof(uint16_t))) : (18446744073709551615UL));
                      if ((memory_size) == (18446744073709551615UL)) {
                        free(tmpdst);
                        goto out_of_memory;
                      }
                      uint16_t * memory;
                      if (result == resultbuf)
                        memory = (uint16_t *)malloc(memory_size);
                      else
                        memory = (uint16_t *)realloc(result, memory_size);
                      if (memory == ((void *)0)) {
                        free(tmpdst);
                        goto out_of_memory;
                      }
                      if (result == resultbuf && length > 0)
                        u16_cpy(memory, result, length);
                      result = memory;
                    }
                    ;
                    u16_set(result + length, ' ', n);
                    length += n;
                  }
                  if ((libunistring_xsum(length, tmpdst_len)) > allocated) {
                    allocated = (allocated > 0 ? ((allocated) <= (18446744073709551615UL) / (2) ? (size_t){ (allocated) } * (2) : (18446744073709551615UL)) : 12);
                    if ((libunistring_xsum(length, tmpdst_len)) > allocated)
                      allocated = (libunistring_xsum(length, tmpdst_len));
                    size_t memory_size = ((allocated) <= (18446744073709551615UL) / ((sizeof(uint16_t))) ? (size_t){ (allocated) } * ((sizeof(uint16_t))) : (18446744073709551615UL));
                    if ((memory_size) == (18446744073709551615UL)) {
                      free(tmpdst);
                      goto out_of_memory;
                    }
                    uint16_t * memory;
                    if (result == resultbuf)
                      memory = (uint16_t *)malloc(memory_size);
                    else
                      memory = (uint16_t *)realloc(result, memory_size);
                    if (memory == ((void *)0)) {
                      free(tmpdst);
                      goto out_of_memory;
                    }
                    if (result == resultbuf && length > 0)
                      u16_cpy(memory, result, length);
                    result = memory;
                  }
                  ;
                  u16_cpy(result + length, tmpdst, tmpdst_len);
                  free(tmpdst);
                  length += tmpdst_len;
                  if (w < width && (flags & 2)) {
                    size_t n = width - w;
                    if (((libunistring_xsum(length, n))) > allocated) {
                      allocated = (allocated > 0 ? ((allocated) <= (18446744073709551615UL) / (2) ? (size_t){ (allocated) } * (2) : (18446744073709551615UL)) : 12);
                      if (((libunistring_xsum(length, n))) > allocated)
                        allocated = ((libunistring_xsum(length, n)));
                      size_t memory_size = ((allocated) <= (18446744073709551615UL) / ((sizeof(uint16_t))) ? (size_t){ (allocated) } * ((sizeof(uint16_t))) : (18446744073709551615UL));
                      if ((memory_size) == (18446744073709551615UL))
                        goto out_of_memory;
                      uint16_t * memory;
                      if (result == resultbuf)
                        memory = (uint16_t *)malloc(memory_size);
                      else
                        memory = (uint16_t *)realloc(result, memory_size);
                      if (memory == ((void *)0))
                        goto out_of_memory;
                      if (result == resultbuf && length > 0)
                        u16_cpy(memory, result, length);
                      result = memory;
                    }
                    ;
                    u16_set(result + length, ' ', n);
                    length += n;
                  }
                }
              } else {
                arg_type type = a.arg[dp->arg_index].type;
                int flags = dp->flags;
                int pad_ourselves;
                char * fbp;
                unsigned int prefix_count;
                int prefixes[2];
                int orig_errno;
                int has_width = 0;
                size_t width = 0;
                if (dp->width_start != dp->width_end) {
                  if (dp->width_arg_index != (~(size_t)0)) {
                    if (!(a.arg[dp->width_arg_index].type == TYPE_INT))
                      abort();
                    int arg = a.arg[dp->width_arg_index].a.a_int;
                    width = arg;
                    if (arg < 0) {
                      flags |= 2;
                      width = -width;
                    }
                  } else {
                    const uint16_t * digitp = dp->width_start;
                    do
                      width = libunistring_xsum(((width) <= (18446744073709551615UL) / (10) ? (size_t){ (width) } * (10) : (18446744073709551615UL)), *digitp++ - '0');
                    while (digitp != dp->width_end);
                  }
                  if (width > (size_t)2147483647)
                    goto overflow;
                  has_width = 1;
                }
                int has_precision = 0;
                size_t precision = 6;
                if (dp->precision_start != dp->precision_end) {
                  if (dp->precision_arg_index != (~(size_t)0)) {
                    if (!(a.arg[dp->precision_arg_index].type == TYPE_INT))
                      abort();
                    int arg = a.arg[dp->precision_arg_index].a.a_int;
                    if (arg >= 0) {
                      precision = arg;
                      has_precision = 1;
                    }
                  } else {
                    const uint16_t * digitp = dp->precision_start + 1;
                    precision = 0;
                    while (digitp != dp->precision_end)
                      precision = libunistring_xsum(((precision) <= (18446744073709551615UL) / (10) ? (size_t){ (precision) } * (10) : (18446744073709551615UL)), *digitp++ - '0');
                    has_precision = 1;
                  }
                }
                switch (dp->conversion) {
                case 'c':
                case 's':
                  pad_ourselves = 1;
                break;
                default:
                  pad_ourselves = 0 | 0;
                break;
                }
                fbp = buf;
                *fbp++ = '%';
                if ((flags & 1) && !0)
                  *fbp++ = '\x27';
                if (flags & 2)
                  *fbp++ = '-';
                if (flags & 4)
                  *fbp++ = '+';
                if (flags & 8)
                  *fbp++ = ' ';
                if (flags & 16)
                  *fbp++ = '#';
                if (flags & 64)
                  *fbp++ = 'I';
                if (!pad_ourselves) {
                  if (flags & 32)
                    *fbp++ = '0';
                  if (dp->width_start != dp->width_end) {
                    size_t n = dp->width_end - dp->width_start;
                    if ((sizeof(uint16_t)) == (sizeof(char))) {
                      memcpy(fbp, dp->width_start, n * (sizeof(char)));
                      fbp += n;
                    } else {
                      const uint16_t * mp = dp->width_start;
                      do
                        *fbp++ = *mp++;
                      while (.-n > 0);
                    }
                  }
                }
                if (!0) {
                  if (dp->precision_start != dp->precision_end) {
                    size_t n = dp->precision_end - dp->precision_start;
                    if ((sizeof(uint16_t)) == (sizeof(char))) {
                      memcpy(fbp, dp->precision_start, n * (sizeof(char)));
                      fbp += n;
                    } else {
                      const uint16_t * mp = dp->precision_start;
                      do
                        *fbp++ = *mp++;
                      while (.-n > 0);
                    }
                  }
                }
                switch (+type) {
                case TYPE_LONGLONGINT:
                case TYPE_ULONGLONGINT:
                  *fbp++ = 'l';
                __c_fallthrough;
                case TYPE_LONGINT:
                case TYPE_ULONGINT:
                case TYPE_INT64_T:
                case TYPE_UINT64_T:
                case TYPE_INT_FAST16_T:
                case TYPE_UINT_FAST16_T:
                case TYPE_INT_FAST32_T:
                case TYPE_UINT_FAST32_T:
                case TYPE_INT_FAST64_T:
                case TYPE_UINT_FAST64_T:
                case TYPE_WIDE_CHAR:
                case TYPE_WIDE_STRING:
                  *fbp++ = 'l';
                break;
                case TYPE_LONGDOUBLE:
                  *fbp++ = 'L';
                break;
                default:
                  break;
                }
                *fbp = dp->conversion;
                fbp[1] = '\x00';
                prefix_count = 0;
                if (!pad_ourselves && dp->width_arg_index != (~(size_t)0)) {
                  if (!(a.arg[dp->width_arg_index].type == TYPE_INT))
                    abort();
                  prefixes[prefix_count++] = a.arg[dp->width_arg_index].a.a_int;
                }
                if (!0 && dp->precision_arg_index != (~(size_t)0)) {
                  if (!(a.arg[dp->precision_arg_index].type == TYPE_INT))
                    abort();
                  prefixes[prefix_count++] = a.arg[dp->precision_arg_index].a.a_int;
                }
                if (((libunistring_xsum(length, (2 + ((sizeof(uint16_t)) / (sizeof(char))) - 1) / ((sizeof(uint16_t)) / (sizeof(char)))))) > allocated) {
                  allocated = (allocated > 0 ? ((allocated) <= (18446744073709551615UL) / (2) ? (size_t){ (allocated) } * (2) : (18446744073709551615UL)) : 12);
                  if (((libunistring_xsum(length, (2 + ((sizeof(uint16_t)) / (sizeof(char))) - 1) / ((sizeof(uint16_t)) / (sizeof(char)))))) > allocated)
                    allocated = ((libunistring_xsum(length, (2 + ((sizeof(uint16_t)) / (sizeof(char))) - 1) / ((sizeof(uint16_t)) / (sizeof(char))))));
                  size_t memory_size = ((allocated) <= (18446744073709551615UL) / ((sizeof(uint16_t))) ? (size_t){ (allocated) } * ((sizeof(uint16_t))) : (18446744073709551615UL));
                  if ((memory_size) == (18446744073709551615UL))
                    goto out_of_memory;
                  uint16_t * memory;
                  if (result == resultbuf)
                    memory = (uint16_t *)malloc(memory_size);
                  else
                    memory = (uint16_t *)realloc(result, memory_size);
                  if (memory == ((void *)0))
                    goto out_of_memory;
                  if (result == resultbuf && length > 0)
                    u16_cpy(memory, result, length);
                  result = memory;
                }
                ;
                *(char *)(result + length) = '\x00';
                orig_errno = (*__errno_location());
                for (; ; ) {
                  int count = -1;
                  int retcount = 0;
                  size_t bytes_max = ((((9223372036854775807L)) < ((18446744073709551615UL))) ? ((9223372036854775807L)) : ((18446744073709551615UL)));
                  size_t tchars_max = bytes_max / (sizeof(char));
                  size_t API_max = (((tchars_max - 1) < (2147483647)) ? (tchars_max - 1) : (2147483647));
                  size_t maxlen_max = (API_max + 1) - (API_max + 1) % ((sizeof(uint16_t)) / (sizeof(char)));
                  size_t maxlen = (((allocated - length) < (maxlen_max / ((sizeof(uint16_t)) / (sizeof(char))))) ? (allocated - length) : (maxlen_max / ((sizeof(uint16_t)) / (sizeof(char))))) * ((sizeof(uint16_t)) / (sizeof(char)));
                  (*__errno_location()) = 0;
                  switch (+type) {
                  case TYPE_SCHAR:
                    {
                      int arg = a.arg[dp->arg_index].a.a_schar;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_UCHAR:
                    {
                      unsigned int arg = a.arg[dp->arg_index].a.a_uchar;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_SHORT:
                    {
                      int arg = a.arg[dp->arg_index].a.a_short;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_USHORT:
                    {
                      unsigned int arg = a.arg[dp->arg_index].a.a_ushort;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_INT:
                    {
                      int arg = a.arg[dp->arg_index].a.a_int;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_UINT:
                    {
                      unsigned int arg = a.arg[dp->arg_index].a.a_uint;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_LONGINT:
                    {
                      long arg = a.arg[dp->arg_index].a.a_longint;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_ULONGINT:
                    {
                      unsigned long arg = a.arg[dp->arg_index].a.a_ulongint;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_LONGLONGINT:
                    {
                      long long arg = a.arg[dp->arg_index].a.a_longlongint;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_ULONGLONGINT:
                    {
                      unsigned long long arg = a.arg[dp->arg_index].a.a_ulonglongint;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_INT8_T:
                    {
                      int8_t arg = a.arg[dp->arg_index].a.a_int8_t;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_UINT8_T:
                    {
                      uint8_t arg = a.arg[dp->arg_index].a.a_uint8_t;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_INT16_T:
                    {
                      int16_t arg = a.arg[dp->arg_index].a.a_int16_t;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_UINT16_T:
                    {
                      uint16_t arg = a.arg[dp->arg_index].a.a_uint16_t;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_INT32_T:
                    {
                      int32_t arg = a.arg[dp->arg_index].a.a_int32_t;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_UINT32_T:
                    {
                      uint32_t arg = a.arg[dp->arg_index].a.a_uint32_t;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_INT64_T:
                    {
                      int64_t arg = a.arg[dp->arg_index].a.a_int64_t;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_UINT64_T:
                    {
                      uint64_t arg = a.arg[dp->arg_index].a.a_uint64_t;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_INT_FAST8_T:
                    {
                      int_fast8_t arg = a.arg[dp->arg_index].a.a_int_fast8_t;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_UINT_FAST8_T:
                    {
                      uint_fast8_t arg = a.arg[dp->arg_index].a.a_uint_fast8_t;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_INT_FAST16_T:
                    {
                      int_fast16_t arg = a.arg[dp->arg_index].a.a_int_fast16_t;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_UINT_FAST16_T:
                    {
                      uint_fast16_t arg = a.arg[dp->arg_index].a.a_uint_fast16_t;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_INT_FAST32_T:
                    {
                      int_fast32_t arg = a.arg[dp->arg_index].a.a_int_fast32_t;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_UINT_FAST32_T:
                    {
                      uint_fast32_t arg = a.arg[dp->arg_index].a.a_uint_fast32_t;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_INT_FAST64_T:
                    {
                      int_fast64_t arg = a.arg[dp->arg_index].a.a_int_fast64_t;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_UINT_FAST64_T:
                    {
                      uint_fast64_t arg = a.arg[dp->arg_index].a.a_uint_fast64_t;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_DOUBLE:
                    {
                      double arg = a.arg[dp->arg_index].a.a_double;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_LONGDOUBLE:
                    {
                      long double arg = a.arg[dp->arg_index].a.a_longdouble;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_CHAR:
                    {
                      int arg = a.arg[dp->arg_index].a.a_char;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_WIDE_CHAR:
                    {
                      wint_t arg = a.arg[dp->arg_index].a.a_wide_char;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_STRING:
                    {
                      const char * arg = a.arg[dp->arg_index].a.a_string;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_WIDE_STRING:
                    {
                      const wchar_t * arg = a.arg[dp->arg_index].a.a_wide_string;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  case TYPE_POINTER:
                    {
                      void * arg = a.arg[dp->arg_index].a.a_pointer;
                      switch (prefix_count) {
                      case 0:
                        retcount = snprintf((char *)(result + length), maxlen, buf, arg, &count);
                      break;
                      case 1:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], arg, &count);
                      break;
                      case 2:
                        retcount = snprintf((char *)(result + length), maxlen, buf, prefixes[0], prefixes[1], arg, &count);
                      break;
                      default:
                        abort();
                      }
                      ;
                    }
                  break;
                  default:
                    abort();
                  }
                  if (count >= 0) {
                    if ((unsigned int)count < maxlen && ((char *)(result + length))[count] != '\x00')
                      abort();
                    if (retcount > count)
                      count = retcount;
                  } else {
                    if (fbp[1] != '\x00') {
                      fbp[1] = '\x00';
                      continue;
                    } else {
                      if (retcount < 0) {
                      } else {
                        count = retcount;
                      }
                    }
                  }
                  if (count < 0) {
                    if ((*__errno_location()) == 0) {
                      if (dp->conversion == 'c' || dp->conversion == 's')
                        (*__errno_location()) = 84;
                      else
                        (*__errno_location()) = 22;
                    }
                    goto fail_with_errno;
                  }
                  if (count >= maxlen) {
                    if (maxlen == maxlen_max)
                      goto overflow;
                    else {
                      size_t n = libunistring_xmax(libunistring_xsum(length, ((unsigned int)count + 2 + ((sizeof(uint16_t)) / (sizeof(char))) - 1) / ((sizeof(uint16_t)) / (sizeof(char)))), ((allocated) <= (18446744073709551615UL) / (2) ? (size_t){ (allocated) } * (2) : (18446744073709551615UL)));
                      if (((n)) > allocated) {
                        allocated = (allocated > 0 ? ((allocated) <= (18446744073709551615UL) / (2) ? (size_t){ (allocated) } * (2) : (18446744073709551615UL)) : 12);
                        if (((n)) > allocated)
                          allocated = ((n));
                        size_t memory_size = ((allocated) <= (18446744073709551615UL) / ((sizeof(uint16_t))) ? (size_t){ (allocated) } * ((sizeof(uint16_t))) : (18446744073709551615UL));
                        if ((memory_size) == (18446744073709551615UL))
                          goto out_of_memory;
                        uint16_t * memory;
                        if (result == resultbuf)
                          memory = (uint16_t *)malloc(memory_size);
                        else
                          memory = (uint16_t *)realloc(result, memory_size);
                        if (memory == ((void *)0))
                          goto out_of_memory;
                        if (result == resultbuf && length > 0)
                          u16_cpy(memory, result, length);
                        result = memory;
                      }
                      ;
                      continue;
                    }
                  }
                  if (dp->conversion == 'c' || dp->conversion == 's' || (flags & 1) || (flags & 64)) {
                    const char * tmpsrc;
                    tmpsrc = (char *)(result + length);
                    uint16_t * tmpdst;
                    size_t tmpdst_len;
                    tmpdst = u16_conv_from_encoding(locale_charset(), iconveh_question_mark, tmpsrc, count, ((void *)0), ((void *)0), &tmpdst_len);
                    if (tmpdst == ((void *)0))
                      goto fail_with_errno;
                    if ((libunistring_xsum(length, tmpdst_len)) > allocated) {
                      allocated = (allocated > 0 ? ((allocated) <= (18446744073709551615UL) / (2) ? (size_t){ (allocated) } * (2) : (18446744073709551615UL)) : 12);
                      if ((libunistring_xsum(length, tmpdst_len)) > allocated)
                        allocated = (libunistring_xsum(length, tmpdst_len));
                      size_t memory_size = ((allocated) <= (18446744073709551615UL) / ((sizeof(uint16_t))) ? (size_t){ (allocated) } * ((sizeof(uint16_t))) : (18446744073709551615UL));
                      if ((memory_size) == (18446744073709551615UL)) {
                        free(tmpdst);
                        goto out_of_memory;
                      }
                      uint16_t * memory;
                      if (result == resultbuf)
                        memory = (uint16_t *)malloc(memory_size);
                      else
                        memory = (uint16_t *)realloc(result, memory_size);
                      if (memory == ((void *)0)) {
                        free(tmpdst);
                        goto out_of_memory;
                      }
                      if (result == resultbuf && length > 0)
                        u16_cpy(memory, result, length);
                      result = memory;
                    }
                    ;
                    u16_cpy(result + length, tmpdst, tmpdst_len);
                    free(tmpdst);
                    count = tmpdst_len;
                  } else {
                    if ((sizeof(uint16_t)) != (sizeof(char))) {
                      const char * tmpsrc;
                      if (result == resultbuf) {
                        tmpsrc = (char *)(result + length);
                        if (((libunistring_xsum(length, count))) > allocated) {
                          allocated = (allocated > 0 ? ((allocated) <= (18446744073709551615UL) / (2) ? (size_t){ (allocated) } * (2) : (18446744073709551615UL)) : 12);
                          if (((libunistring_xsum(length, count))) > allocated)
                            allocated = ((libunistring_xsum(length, count)));
                          size_t memory_size = ((allocated) <= (18446744073709551615UL) / ((sizeof(uint16_t))) ? (size_t){ (allocated) } * ((sizeof(uint16_t))) : (18446744073709551615UL));
                          if ((memory_size) == (18446744073709551615UL))
                            goto out_of_memory;
                          uint16_t * memory;
                          if (result == resultbuf)
                            memory = (uint16_t *)malloc(memory_size);
                          else
                            memory = (uint16_t *)realloc(result, memory_size);
                          if (memory == ((void *)0))
                            goto out_of_memory;
                          if (result == resultbuf && length > 0)
                            u16_cpy(memory, result, length);
                          result = memory;
                        }
                        ;
                      } else {
                        if (((libunistring_xsum(length, count))) > allocated) {
                          allocated = (allocated > 0 ? ((allocated) <= (18446744073709551615UL) / (2) ? (size_t){ (allocated) } * (2) : (18446744073709551615UL)) : 12);
                          if (((libunistring_xsum(length, count))) > allocated)
                            allocated = ((libunistring_xsum(length, count)));
                          size_t memory_size = ((allocated) <= (18446744073709551615UL) / ((sizeof(uint16_t))) ? (size_t){ (allocated) } * ((sizeof(uint16_t))) : (18446744073709551615UL));
                          if ((memory_size) == (18446744073709551615UL))
                            goto out_of_memory;
                          uint16_t * memory;
                          if (result == resultbuf)
                            memory = (uint16_t *)malloc(memory_size);
                          else
                            memory = (uint16_t *)realloc(result, memory_size);
                          if (memory == ((void *)0))
                            goto out_of_memory;
                          if (result == resultbuf && length > 0)
                            u16_cpy(memory, result, length);
                          result = memory;
                        }
                        ;
                        tmpsrc = (char *)(result + length);
                      }
                      uint16_t * tmpdst = result + length;
                      tmpsrc += count;
                      tmpdst += count;
                      {
                        size_t n = count;
                        for (; n > 0; n.-)
                          *.-tmpdst = *.-tmpsrc;
                      }
                    }
                  }
                  if (pad_ourselves && has_width) {
                    size_t w;
                    {
                      uint16_t *const rp = result + length;
                      w = u16_mbsnlen(rp, count);
                    }
                    if (w < width) {
                      size_t pad = width - w;
                      if (libunistring_xsum(count, pad) > allocated - length) {
                        size_t n = libunistring_xmax(libunistring_xsum3(length, count, pad), ((allocated) <= (18446744073709551615UL) / (2) ? (size_t){ (allocated) } * (2) : (18446744073709551615UL)));
                        length += count;
                        if (((n)) > allocated) {
                          allocated = (allocated > 0 ? ((allocated) <= (18446744073709551615UL) / (2) ? (size_t){ (allocated) } * (2) : (18446744073709551615UL)) : 12);
                          if (((n)) > allocated)
                            allocated = ((n));
                          size_t memory_size = ((allocated) <= (18446744073709551615UL) / ((sizeof(uint16_t))) ? (size_t){ (allocated) } * ((sizeof(uint16_t))) : (18446744073709551615UL));
                          if ((memory_size) == (18446744073709551615UL))
                            goto out_of_memory;
                          uint16_t * memory;
                          if (result == resultbuf)
                            memory = (uint16_t *)malloc(memory_size);
                          else
                            memory = (uint16_t *)realloc(result, memory_size);
                          if (memory == ((void *)0))
                            goto out_of_memory;
                          if (result == resultbuf && length > 0)
                            u16_cpy(memory, result, length);
                          result = memory;
                        }
                        ;
                        length -= count;
                      }
                      {
                        uint16_t *const rp = result + length;
                        uint16_t * p = rp + count;
                        uint16_t * end = p + pad;
                        uint16_t * pad_ptr;
                        if (dp->conversion == 'c' || dp->conversion == 's')
                          pad_ptr = ((void *)0);
                        else {
                          pad_ptr = (*rp == '-' ? rp + 1 : rp);
                          if ((*pad_ptr >= 'A' && *pad_ptr <= 'Z') || (*pad_ptr >= 'a' && *pad_ptr <= 'z'))
                            pad_ptr = ((void *)0);
                          else
                            if (p - rp >= 2 && *rp == '0' && (((dp->conversion == 'a' || dp->conversion == 'x') && rp[1] == 'x') || ((dp->conversion == 'A' || dp->conversion == 'X') && rp[1] == 'X') || (dp->conversion == 'b' && rp[1] == 'b') || (dp->conversion == 'B' && rp[1] == 'B')))
                              pad_ptr += 2;
                        }
                        count = count + pad;
                        if (flags & 2) {
                          for (; pad > 0; pad.-)
                            *p++ = ' ';
                        } else
                          if ((flags & 32) && pad_ptr != ((void *)0) && !(has_precision && (dp->conversion == 'd' || dp->conversion == 'i' || dp->conversion == 'o' || dp->conversion == 'u' || dp->conversion == 'x' || dp->conversion == 'X' || dp->conversion == 'b' || dp->conversion == 'B'))) {
                            uint16_t * q = end;
                            while (p > pad_ptr)
                              *.-q = *.-p;
                            for (; pad > 0; pad.-)
                              *p++ = '0';
                          } else {
                            uint16_t * q = end;
                            while (p > rp)
                              *.-q = *.-p;
                            for (; pad > 0; pad.-)
                              *p++ = ' ';
                          }
                      }
                    }
                  }
                  length += count;
                  break;
                }
                (*__errno_location()) = orig_errno;
              }
      }
    }
    if (((libunistring_xsum(length, 1))) > allocated) {
      allocated = (allocated > 0 ? ((allocated) <= (18446744073709551615UL) / (2) ? (size_t){ (allocated) } * (2) : (18446744073709551615UL)) : 12);
      if (((libunistring_xsum(length, 1))) > allocated)
        allocated = ((libunistring_xsum(length, 1)));
      size_t memory_size = ((allocated) <= (18446744073709551615UL) / ((sizeof(uint16_t))) ? (size_t){ (allocated) } * ((sizeof(uint16_t))) : (18446744073709551615UL));
      if ((memory_size) == (18446744073709551615UL))
        goto out_of_memory;
      uint16_t * memory;
      if (result == resultbuf)
        memory = (uint16_t *)malloc(memory_size);
      else
        memory = (uint16_t *)realloc(result, memory_size);
      if (memory == ((void *)0))
        goto out_of_memory;
      if (result == resultbuf && length > 0)
        u16_cpy(memory, result, length);
      result = memory;
    }
    ;
    result[length] = '\x00';
    if (result != resultbuf && length + 1 < allocated) {
      uint16_t * memory = (uint16_t *)realloc(result, (length + 1) * (sizeof(uint16_t)));
      if (memory != ((void *)0))
        result = memory;
    }
    if (buf_malloced != ((void *)0))
      free(buf_malloced);
    if (d.dir != d.direct_alloc_dir)
      free(d.dir);
    if (a.arg != a.direct_alloc_arg)
      free(a.arg);
    ;
    *lengthp = length;
    return result;
    overflow:
    (*__errno_location()) = 75;
    goto fail_with_errno;
    out_of_memory:
    (*__errno_location()) = 12;
    goto fail_with_errno;
    fail_with_EILSEQ:
    (*__errno_location()) = 84;
    goto fail_with_errno;
    fail_with_errno:
    if (result != resultbuf)
      free(result);
    if (buf_malloced != ((void *)0))
      free(buf_malloced);
    if (d.dir != d.direct_alloc_dir)
      free(d.dir);
    if (a.arg != a.direct_alloc_arg)
      free(a.arg);
    ;
    return ((void *)0);
  }
  out_of_memory_1:
  (*__errno_location()) = 12;
  goto fail_1_with_errno;
  fail_1_with_EINVAL:
  (*__errno_location()) = 22;
  goto fail_1_with_errno;
  fail_1_with_errno:
  if (d.dir != d.direct_alloc_dir)
    free(d.dir);
  if (a.arg != a.direct_alloc_arg)
    free(a.arg);
  ;
  return ((void *)0);
}

c_tu_end sourceTU

end Libunistring.LibUnistdio.U16U16Vasnprintf
