import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.PrIsoControl

open C99

c_tu_begin sourceTU "lib/unictype/pr_iso_control.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  uint32_t bitmask : 31;
  unsigned int generic : 1;
  union {
    const void * table;
    _Bool (*lookup_fn)(ucs4_t, uint32_t);
  } lookup;
} uc_general_category_t;

c_global extern const uc_general_category_t UC_CATEGORY_Cc;

c_pp "extern _Bool uc_is_general_category(ucs4_t, uc_general_category_t) __attribute__((pure));"
c_proto extern _Bool uc_is_general_category(ucs4_t uc, uc_general_category_t category);

c_typedef struct {
  _Bool (*test_fn)(ucs4_t);
} uc_property_t;

c_global extern const uc_property_t UC_PROPERTY_ISO_CONTROL;

c_pp "extern _Bool uc_is_property_iso_control(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_property_iso_control(ucs4_t uc);

c_fn _Bool uc_is_property_iso_control(ucs4_t uc) {
  return uc_is_general_category(uc, UC_CATEGORY_Cc);
}

c_global const uc_property_t UC_PROPERTY_ISO_CONTROL = { &uc_is_property_iso_control };

c_tu_end sourceTU

end Libunistring.LibUnictype.PrIsoControl
