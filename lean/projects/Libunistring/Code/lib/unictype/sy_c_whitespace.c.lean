import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.SyCWhitespace

open C99

c_tu_begin sourceTU "lib/unictype/sy_c_whitespace.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_pp "extern _Bool uc_is_c_whitespace(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_c_whitespace(ucs4_t uc);

c_fn _Bool uc_is_c_whitespace(ucs4_t uc) {
  return (uc == ' ' || (uc <= 13 && uc >= 9));
}

c_tu_end sourceTU

end Libunistring.LibUnictype.SyCWhitespace
