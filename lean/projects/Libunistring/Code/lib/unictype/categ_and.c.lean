import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.CategAnd

open C99

c_tu_begin sourceTU "lib/unictype/categ_and.c"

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

c_global extern const uc_general_category_t _UC_CATEGORY_NONE;

c_proto extern uc_general_category_t uc_general_category_and(uc_general_category_t category1, uc_general_category_t category2);

c_pp "extern _Bool uc_is_general_category_withtable(ucs4_t, uint32_t) __attribute__((const));"
c_proto extern _Bool uc_is_general_category_withtable(ucs4_t uc, uint32_t bitmask);

c_fn uc_general_category_t uc_general_category_and(uc_general_category_t category1, uc_general_category_t category2) {
  uint32_t bitmask = category1.bitmask & category2.bitmask;
  if (bitmask == category1.bitmask)
    return category1;
  if (bitmask == category2.bitmask)
    return category2;
  if (bitmask == 0)
    return _UC_CATEGORY_NONE;
  uc_general_category_t result;
  result.bitmask = bitmask;
  result.generic = 1;
  result.lookup.lookup_fn = &uc_is_general_category_withtable;
  return result;
}

c_tu_end sourceTU

end Libunistring.LibUnictype.CategAnd
