import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.BidiTest

open C99

c_tu_begin sourceTU "lib/unictype/bidi_test.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_pp "extern int uc_bidi_class(ucs4_t) __attribute__((const));"
c_proto extern int uc_bidi_class(ucs4_t uc);

c_pp "extern _Bool uc_is_bidi_class(ucs4_t, int) __attribute__((const));"
c_proto extern _Bool uc_is_bidi_class(ucs4_t uc, int bidi_class);

c_pp "extern _Bool uc_is_bidi_category(ucs4_t, int) __attribute__((const));"
c_proto extern _Bool uc_is_bidi_category(ucs4_t uc, int category);

c_fn _Bool uc_is_bidi_class(ucs4_t uc, int bidi_class) {
  return (uc_bidi_class(uc) == bidi_class);
}

c_fn _Bool uc_is_bidi_category(ucs4_t uc, int category) {
  return uc_is_bidi_class(uc, category);
}

c_tu_end sourceTU

end Libunistring.LibUnictype.BidiTest
