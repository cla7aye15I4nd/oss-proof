import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnistr.U8ToU16

open C99

c_tu_begin sourceTU "lib/unistr/u8-to-u16.c"


c_typedef long ptrdiff_t;

c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void * realloc(void *, size_t) __attribute__((nothrow));"
c_proto extern void * realloc(void * __ptr, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void abort(void) __attribute__((nothrow, cold, noreturn));"
c_proto extern void abort(void);

c_proto extern uint16_t * u8_to_u16(const uint8_t * s, size_t n, uint16_t * resultbuf, size_t * lengthp);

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

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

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

c_fn uint16_t * u8_to_u16(const uint8_t * s, size_t n, uint16_t * resultbuf, size_t * lengthp) {
  const uint8_t * s_end = s + n;
  uint16_t * result;
  size_t allocated;
  if (resultbuf != ((void *)0)) {
    result = resultbuf;
    allocated = *lengthp;
  } else {
    result = ((void *)0);
    allocated = 0;
  }
  size_t length = 0;
  while (s < s_end) {
    ucs4_t uc;
    int count = u8_mbtoucr(&uc, s, s_end - s);
    if (count < 0) {
      if (!(result == resultbuf || result == ((void *)0)))
        free(result);
      (*__errno_location()) = 84;
      return ((void *)0);
    }
    s += count;
    count = u16_uctomb(result + length, uc, allocated - length);
    if (count == -1) {
      if (!(result == resultbuf || result == ((void *)0)))
        free(result);
      (*__errno_location()) = 84;
      return ((void *)0);
    }
    if (count == -2) {
      allocated = (allocated > 0 ? 2 * allocated : 12);
      if (length + 2 > allocated)
        allocated = length + 2;
      uint16_t * memory;
      if (result == resultbuf || result == ((void *)0))
        memory = (uint16_t *)malloc(allocated * (sizeof(uint16_t)));
      else
        memory = (uint16_t *)realloc(result, allocated * (sizeof(uint16_t)));
      if (memory == ((void *)0)) {
        if (!(result == resultbuf || result == ((void *)0)))
          free(result);
        (*__errno_location()) = 12;
        return ((void *)0);
      }
      if (result == resultbuf && length > 0)
        memcpy((char *)memory, (char *)result, length * (sizeof(uint16_t)));
      result = memory;
      count = u16_uctomb(result + length, uc, allocated - length);
      if (count < 0)
        abort();
    }
    length += count;
  }
  if (length == 0) {
    if (result == ((void *)0)) {
      result = (uint16_t *)malloc(1);
      if (result == ((void *)0)) {
        (*__errno_location()) = 12;
        return ((void *)0);
      }
    }
  } else
    if (result != resultbuf && length < allocated) {
      uint16_t * memory = (uint16_t *)realloc(result, length * (sizeof(uint16_t)));
      if (memory != ((void *)0))
        result = memory;
    }
  *lengthp = length;
  return result;
}

c_tu_end sourceTU

end Libunistring.LibUnistr.U8ToU16
