import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnistr.U8Strchr

open C99

c_tu_begin sourceTU "lib/unistr/u8-strchr.c"


c_typedef long ptrdiff_t;

c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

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

c_pp "extern uint8_t * u8_strchr(const uint8_t *, ucs4_t) __attribute__((pure));"
c_proto extern uint8_t * u8_strchr(const uint8_t * str, ucs4_t uc);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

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

c_fn uint8_t * u8_strchr(const uint8_t * s, ucs4_t uc) {
  if (uc < 128) {
    uint8_t c0 = uc;
    if (0) {
      for (; ; ) {
        uint8_t s0 = *s;
        if (s0 == c0)
          return (uint8_t *)s;
        s++;
        if (s0 == 0)
          break;
      }
    } else {
      return (uint8_t *)(const char *)(strchr((const char *)s, c0));
    }
  } else {
    uint8_t c[6];
    switch (u8_uctomb_aux(c, uc, 6)) {
    case 2:
      if (*s == 0 || s[1] == 0)
        break;
    {
      uint8_t c0 = c[0];
      uint8_t c1 = c[1];
      uint8_t s1 = s[1];
      for (; ; ) {
        if (s1 == c1) {
          if (*s == c0)
            return (uint8_t *)s;
          else
            goto case2_skip2;
        } else {
          if (s1 == c0)
            goto case2_skip1;
          else
            goto case2_skip2;
        }
        case2_skip2:
        s++;
        s1 = s[1];
        if (s[1] == 0)
          break;
        case2_skip1:
        s++;
        s1 = s[1];
        if (s[1] == 0)
          break;
      }
    }
    break;
    case 3:
      if (*s == 0 || s[1] == 0 || s[2] == 0)
        break;
    {
      uint8_t c0 = c[0];
      uint8_t c1 = c[1];
      uint8_t c2 = c[2];
      uint8_t s2 = s[2];
      for (; ; ) {
        if (s2 == c2) {
          if (s[1] == c1 && *s == c0)
            return (uint8_t *)s;
          else
            if (c2 == c1)
              goto case3_skip1;
            else
              goto case3_skip3;
        } else {
          if (s2 == c1)
            goto case3_skip1;
          else
            if (s2 == c0)
              goto case3_skip2;
            else
              goto case3_skip3;
        }
        case3_skip3:
        s++;
        s2 = s[2];
        if (s[2] == 0)
          break;
        case3_skip2:
        s++;
        s2 = s[2];
        if (s[2] == 0)
          break;
        case3_skip1:
        s++;
        s2 = s[2];
        if (s[2] == 0)
          break;
      }
    }
    break;
    case 4:
      if (*s == 0 || s[1] == 0 || s[2] == 0 || s[3] == 0)
        break;
    {
      uint8_t c0 = c[0];
      uint8_t c1 = c[1];
      uint8_t c2 = c[2];
      uint8_t c3 = c[3];
      uint8_t s3 = s[3];
      for (; ; ) {
        if (s3 == c3) {
          if (s[2] == c2 && s[1] == c1 && *s == c0)
            return (uint8_t *)s;
          else
            if (c3 == c2)
              goto case4_skip1;
            else
              if (c3 == c1)
                goto case4_skip2;
              else
                goto case4_skip4;
        } else {
          if (s3 == c2)
            goto case4_skip1;
          else
            if (s3 == c1)
              goto case4_skip2;
            else
              if (s3 == c0)
                goto case4_skip3;
              else
                goto case4_skip4;
        }
        case4_skip4:
        s++;
        s3 = s[3];
        if (s[3] == 0)
          break;
        case4_skip3:
        s++;
        s3 = s[3];
        if (s[3] == 0)
          break;
        case4_skip2:
        s++;
        s3 = s[3];
        if (s[3] == 0)
          break;
        case4_skip1:
        s++;
        s3 = s[3];
        if (s[3] == 0)
          break;
      }
    }
    break;
    }
  }
  return ((void *)0);
}

c_tu_end sourceTU

end Libunistring.LibUnistr.U8Strchr
