import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.PrPrivateUse

open C99

c_tu_begin sourceTU "lib/unictype/pr_private_use.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  _Bool (*test_fn)(ucs4_t);
} uc_property_t;

c_global extern const uc_property_t UC_PROPERTY_PRIVATE_USE;

c_pp "extern _Bool uc_is_property_private_use(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_property_private_use(ucs4_t uc);

c_fn _Bool uc_is_property_private_use(ucs4_t uc) {
  return (uc >= 57344 && uc <= 63743) || (uc >= 983040 && uc <= 1048573) || (uc >= 1048576 && uc <= 1114109);
}

c_global const uc_property_t UC_PROPERTY_PRIVATE_USE = { &uc_is_property_private_use };

c_tu_end sourceTU

end Libunistring.LibUnictype.PrPrivateUse
