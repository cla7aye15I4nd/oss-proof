import C99.DSL
import Libidn2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libidn2.GlUnistr.U8Mblen

open C99

c_spec_lib C99.Spec
c_spec_pred read_buf [m] := Libidn2.Spec.ReadBuf

c_tu_begin sourceTU "gl/unistr/u8-mblen.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef long ptrdiff_t;

c_typedef unsigned long size_t;

c_pp "extern int u8_mblen(const uint8_t *, size_t) __attribute__((pure));"
c_proto extern int u8_mblen(const uint8_t * s, size_t n);

c_proto extern int u8_mbtouc_unsafe_aux(ucs4_t * puc, const uint8_t * s, size_t n);

c_fn static inline int u8_mbtouc_unsafe(ucs4_t * puc, const uint8_t * s, size_t n) {
  uint8_t c = *s;
  if (c < 128) {
    *puc = c;
    return 1;
  } else
    return u8_mbtouc_unsafe_aux(puc, s, n);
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

c_proto extern int u8_uctomb_aux(uint8_t * s, ucs4_t uc, ptrdiff_t n);

c_fn static inline int u8_uctomb(uint8_t * s, ucs4_t uc, ptrdiff_t n) {
  if (uc < 128 && n > 0) {
    s[0] = uc;
    return 1;
  } else
    return u8_uctomb_aux(s, uc, n);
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

c_fn int u8_mblen(const uint8_t * s, size_t n)
  requires n == 0 || read_buf(s, lean(min n.toNat 4));
  modifies nothing;
  ensures lean(-1 ≤ ret.toInt ∧ ret.toInt ≤ 4);
{
  if (n > 0) {
    uint8_t c = *s;
    if (c < 128)
      return (c != 0 ? 1 : 0);
    if (c >= 194) {
      if (c < 224) {
        if (n >= 2 && (s[1] ^ 128) < 64)
          return 2;
      } else
        if (c < 240) {
          if (n >= 3 && (s[1] ^ 128) < 64 && (s[2] ^ 128) < 64 && (c >= 225 || s[1] >= 160) && (c != 237 || s[1] < 160))
            return 3;
        } else
          if (c <= 244) {
            if (n >= 4 && (s[1] ^ 128) < 64 && (s[2] ^ 128) < 64 && (s[3] ^ 128) < 64 && (c >= 241 || s[1] >= 144) && (c < 244 || (s[1] < 144)))
              return 4;
          }
    }
  }
  return -1;
}

c_tu_end sourceTU

end Libidn2.GlUnistr.U8Mblen
