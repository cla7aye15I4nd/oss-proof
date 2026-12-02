import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUninorm.CompatDecomposition

open C99

c_tu_begin sourceTU "lib/uninorm/compat-decomposition.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_proto extern int libunistring_uc_compat_decomposition(ucs4_t uc, ucs4_t * decomposition);

c_proto extern int uc_decomposition(ucs4_t uc, int * decomp_tag, ucs4_t * decomposition);

c_fn int libunistring_uc_compat_decomposition(ucs4_t uc, ucs4_t * decomposition) {
  int tag;
  return uc_decomposition(uc, &tag, decomposition);
}

c_tu_end sourceTU

end Libunistring.LibUninorm.CompatDecomposition
