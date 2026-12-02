import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.PrTest

open C99

c_tu_begin sourceTU "lib/unictype/pr_test.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  _Bool (*test_fn)(ucs4_t);
} uc_property_t;

c_proto extern _Bool uc_is_property(ucs4_t uc, uc_property_t property);

c_fn _Bool uc_is_property(ucs4_t uc, uc_property_t property) {
  return property.test_fn(uc);
}

c_tu_end sourceTU

end Libunistring.LibUnictype.PrTest
