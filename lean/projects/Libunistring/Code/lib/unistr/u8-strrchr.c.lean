import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnistr.U8Strrchr

open C99

c_tu_begin sourceTU "lib/unistr/u8-strrchr.c"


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

c_pp "extern uint8_t * u8_strrchr(const uint8_t *, ucs4_t) __attribute__((pure));"
c_proto extern uint8_t * u8_strrchr(const uint8_t * str, ucs4_t uc);

c_fn uint8_t * u8_strrchr(const uint8_t * s, ucs4_t uc) {
  uint8_t * result = ((void *)0);
  if (uc < 128) {
    uint8_t c0 = uc;
    for (; ; s++) {
      if (*s == c0)
        result = (uint8_t *)s;
      if (*s == 0)
        break;
    }
  } else {
    uint8_t c[6];
    switch (u8_uctomb_aux(c, uc, 6)) {
    case 2:
      if (*s) {
        uint8_t c0 = c[0];
        uint8_t c1 = c[1];
        for (; ; s++) {
          if (s[1] == 0)
            break;
          if (*s == c0 && s[1] == c1)
            result = (uint8_t *)s;
        }
      }
    break;
    case 3:
      if (*s && s[1]) {
        uint8_t c0 = c[0];
        uint8_t c1 = c[1];
        uint8_t c2 = c[2];
        for (; ; s++) {
          if (s[2] == 0)
            break;
          if (*s == c0 && s[1] == c1 && s[2] == c2)
            result = (uint8_t *)s;
        }
      }
    break;
    case 4:
      if (*s && s[1] && s[2]) {
        uint8_t c0 = c[0];
        uint8_t c1 = c[1];
        uint8_t c2 = c[2];
        uint8_t c3 = c[3];
        for (; ; s++) {
          if (s[3] == 0)
            break;
          if (*s == c0 && s[1] == c1 && s[2] == c2 && s[3] == c3)
            result = (uint8_t *)s;
        }
      }
    break;
    }
  }
  return result;
}

c_tu_end sourceTU

end Libunistring.LibUnistr.U8Strrchr
