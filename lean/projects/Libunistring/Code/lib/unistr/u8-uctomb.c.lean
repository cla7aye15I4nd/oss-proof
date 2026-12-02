import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnistr.U8Uctomb

open C99

c_tu_begin sourceTU "lib/unistr/u8-uctomb.c"

c_typedef long ptrdiff_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_proto extern int u8_uctomb(uint8_t * s, ucs4_t uc, ptrdiff_t n);

c_fn int u8_uctomb(uint8_t * s, ucs4_t uc, ptrdiff_t n) {
  if (uc < 128) {
    if (n > 0) {
      s[0] = uc;
      return 1;
    }
  } else {
    int count;
    if (uc < 2048)
      count = 2;
    else
      if (uc < 65536) {
        if (uc < 55296 || uc >= 57344)
          count = 3;
        else
          return -1;
      } else
        if (uc < 1114112)
          count = 4;
        else
          return -1;
    if (n >= count) {
      switch (count) {
      case 4:
        s[3] = 128 | (uc & 63);
      uc = uc >> 6;
      uc |= 65536;
      __c_fallthrough;
      case 3:
        s[2] = 128 | (uc & 63);
      uc = uc >> 6;
      uc |= 2048;
      __c_fallthrough;
      case 2:
        s[1] = 128 | (uc & 63);
      uc = uc >> 6;
      uc |= 192;
      s[0] = uc;
      }
      return count;
    }
  }
  return -2;
}

c_tu_end sourceTU

end Libunistring.LibUnistr.U8Uctomb
