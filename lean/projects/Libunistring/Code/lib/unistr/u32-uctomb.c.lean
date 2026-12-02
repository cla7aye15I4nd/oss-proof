import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnistr.U32Uctomb

open C99

c_tu_begin sourceTU "lib/unistr/u32-uctomb.c"

c_typedef long ptrdiff_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_proto extern int u32_uctomb(uint32_t * s, ucs4_t uc, ptrdiff_t n);

c_fn int u32_uctomb(uint32_t * s, ucs4_t uc, ptrdiff_t n) {
  if (uc < 55296 || (uc >= 57344 && uc < 1114112)) {
    if (n > 0) {
      *s = uc;
      return 1;
    } else
      return -2;
  } else
    return -1;
}

c_tu_end sourceTU

end Libunistring.LibUnistr.U32Uctomb
