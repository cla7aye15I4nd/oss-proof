import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.CategNone

open C99

c_tu_begin sourceTU "lib/unictype/categ_none.c"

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

c_fn static _Bool always_false(ucs4_t uc, uint32_t bitmask) {
  return 0;
}

c_global const uc_general_category_t _UC_CATEGORY_NONE = { 0, 1, { .lookup_fn = &always_false } };

c_tu_end sourceTU

end Libunistring.LibUnictype.CategNone
