import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnistr.U8MbtoucAux

open C99

c_tu_begin sourceTU "lib/unistr/u8-mbtouc-aux.c"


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

c_fn int u8_mbtouc_aux(ucs4_t * puc, const uint8_t * s, size_t n) {
  uint8_t c = *s;
  if (c >= 194) {
    if (c < 224) {
      if (n >= 2) {
        if ((s[1] ^ 128) < 64) {
          *puc = ((unsigned int)(c & 31) << 6) | (unsigned int)(s[1] ^ 128);
          return 2;
        }
      } else {
        *puc = 65533;
        return 1;
      }
    } else
      if (c < 240) {
        if (n >= 3) {
          if ((s[1] ^ 128) < 64 && (c >= 225 || s[1] >= 160) && (c != 237 || s[1] < 160)) {
            if ((s[2] ^ 128) < 64) {
              *puc = ((unsigned int)(c & 15) << 12) | ((unsigned int)(s[1] ^ 128) << 6) | (unsigned int)(s[2] ^ 128);
              return 3;
            }
            *puc = 65533;
            return 2;
          }
          *puc = 65533;
          return 1;
        } else {
          *puc = 65533;
          if (n == 1) {
            return 1;
          } else {
            if ((s[1] ^ 128) < 64 && (c >= 225 || s[1] >= 160) && (c != 237 || s[1] < 160)) {
              return 2;
            } else {
              return 1;
            }
          }
        }
      } else
        if (c <= 244) {
          if (n >= 4) {
            if ((s[1] ^ 128) < 64 && (c >= 241 || s[1] >= 144) && (c < 244 || (s[1] < 144))) {
              if ((s[2] ^ 128) < 64) {
                if ((s[3] ^ 128) < 64) {
                  *puc = ((unsigned int)(c & 7) << 18) | ((unsigned int)(s[1] ^ 128) << 12) | ((unsigned int)(s[2] ^ 128) << 6) | (unsigned int)(s[3] ^ 128);
                  return 4;
                }
                *puc = 65533;
                return 3;
              }
              *puc = 65533;
              return 2;
            }
            *puc = 65533;
            return 1;
          } else {
            *puc = 65533;
            if (n == 1) {
              return 1;
            } else {
              if ((s[1] ^ 128) < 64 && (c >= 241 || s[1] >= 144) && (c < 244 || (s[1] < 144))) {
                if (n == 2) {
                  return 2;
                } else {
                  if ((s[2] ^ 128) < 64) {
                    return 3;
                  } else {
                    return 2;
                  }
                }
              } else {
                return 1;
              }
            }
          }
        }
  }
  *puc = 65533;
  return 1;
}

c_tu_end sourceTU

end Libunistring.LibUnistr.U8MbtoucAux
