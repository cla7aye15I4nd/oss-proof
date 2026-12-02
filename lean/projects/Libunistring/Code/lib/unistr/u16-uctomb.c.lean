import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnistr.U16Uctomb

open C99

c_tu_begin sourceTU "lib/unistr/u16-uctomb.c"

c_typedef long ptrdiff_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_proto extern int u16_uctomb(uint16_t * s, ucs4_t uc, ptrdiff_t n);

c_fn int u16_uctomb(uint16_t * s, ucs4_t uc, ptrdiff_t n) {
  if (uc < 55296) {
    if (n > 0) {
      s[0] = uc;
      return 1;
    }
  } else
    if (uc < 65536) {
      if (uc >= 57344) {
        if (n >= 1) {
          s[0] = uc;
          return 1;
        }
      } else
        return -1;
    } else {
      if (uc < 1114112) {
        if (n >= 2) {
          s[0] = 55296 + ((uc - 65536) >> 10);
          s[1] = 56320 + ((uc - 65536) & 1023);
          return 2;
        }
      } else
        return -1;
    }
  return -2;
}

c_tu_end sourceTU

end Libunistring.LibUnistr.U16Uctomb
