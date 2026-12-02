import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnistr.U16MbtoucUnsafe

open C99

c_tu_begin sourceTU "lib/unistr/u16-mbtouc-unsafe.c"


c_typedef unsigned long size_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_proto extern int u16_mbtouc_unsafe(ucs4_t * puc, const uint16_t * s, size_t n);

c_fn int u16_mbtouc_unsafe(ucs4_t * puc, const uint16_t * s, size_t n) {
  uint16_t c = *s;
  if (c < 55296 || c >= 57344) {
    *puc = c;
    return 1;
  }
  if (c < 56320) {
    if (n >= 2) {
      if (s[1] >= 56320 && s[1] < 57344) {
        *puc = 65536 + ((c - 55296) << 10) + (s[1] - 56320);
        return 2;
      }
    } else {
    }
  }
  *puc = 65533;
  return 1;
}

c_tu_end sourceTU

end Libunistring.LibUnistr.U16MbtoucUnsafe
