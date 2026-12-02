import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnistr.U32MbtoucUnsafe

open C99

c_tu_begin sourceTU "lib/unistr/u32-mbtouc-unsafe.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_proto extern int u32_mbtouc_unsafe(ucs4_t * puc, const uint32_t * s, size_t n);

c_fn int u32_mbtouc_unsafe(ucs4_t * puc, const uint32_t * s, size_t n) {
  uint32_t c = *s;
  if (c < 55296 || (c >= 57344 && c < 1114112))
    *puc = c;
  else
    *puc = 65533;
  return 1;
}

c_tu_end sourceTU

end Libunistring.LibUnistr.U32MbtoucUnsafe
