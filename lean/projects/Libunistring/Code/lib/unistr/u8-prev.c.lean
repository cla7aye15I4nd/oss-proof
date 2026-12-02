import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnistr.U8Prev

open C99

c_tu_begin sourceTU "lib/unistr/u8-prev.c"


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

c_proto extern const uint8_t * u8_prev(ucs4_t * puc, const uint8_t * s, const uint8_t * start);

c_fn const uint8_t * u8_prev(ucs4_t * puc, const uint8_t * s, const uint8_t * start) {
  if (s != start) {
    uint8_t c_1 = s[-1];
    if (c_1 < 128) {
      *puc = c_1;
      return s - 1;
    }
    if ((c_1 ^ 128) < 64)
      if (s - 1 != start) {
        uint8_t c_2 = s[-2];
        if (c_2 >= 194 && c_2 < 224) {
          *puc = ((unsigned int)(c_2 & 31) << 6) | (unsigned int)(c_1 ^ 128);
          return s - 2;
        }
        if ((c_2 ^ 128) < 64)
          if (s - 2 != start) {
            uint8_t c_3 = s[-3];
            if (c_3 >= 224 && c_3 < 240 && (c_3 >= 225 || c_2 >= 160) && (c_3 != 237 || c_2 < 160)) {
              *puc = ((unsigned int)(c_3 & 15) << 12) | ((unsigned int)(c_2 ^ 128) << 6) | (unsigned int)(c_1 ^ 128);
              return s - 3;
            }
            if ((c_3 ^ 128) < 64)
              if (s - 3 != start) {
                uint8_t c_4 = s[-4];
                if (c_4 >= 240 && c_4 <= 244 && (c_4 >= 241 || c_3 >= 144) && (c_4 < 244 || (c_3 < 144))) {
                  *puc = ((unsigned int)(c_4 & 7) << 18) | ((unsigned int)(c_3 ^ 128) << 12) | ((unsigned int)(c_2 ^ 128) << 6) | (unsigned int)(c_1 ^ 128);
                  return s - 4;
                }
              }
          }
      }
  }
  return ((void *)0);
}

c_tu_end sourceTU

end Libunistring.LibUnistr.U8Prev
