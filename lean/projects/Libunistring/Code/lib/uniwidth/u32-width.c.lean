import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUniwidth.U32Width

open C99

c_tu_begin sourceTU "lib/uniwidth/u32-width.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_pp "extern int uc_width(ucs4_t, const char *) __attribute__((pure));"
c_proto extern int uc_width(ucs4_t uc, const char * encoding);

c_pp "extern int u32_width(const uint32_t *, size_t, const char *) __attribute__((pure));"
c_proto extern int u32_width(const uint32_t * s, size_t n, const char * encoding);

c_fn int u32_width(const uint32_t * s, size_t n, const char * encoding) {
  const uint32_t * s_end = s + n;
  int width = 0;
  while (s < s_end) {
    ucs4_t uc = *s++;
    if (uc == 0)
      break;
    int w = uc_width(uc, encoding);
    if (w >= 0)
      width += w;
  }
  return width;
}

c_tu_end sourceTU

end Libunistring.LibUniwidth.U32Width
