import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.CategTest

open C99

c_tu_begin sourceTU "lib/unictype/categ_test.c"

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

c_pp "extern _Bool uc_is_general_category(ucs4_t, uc_general_category_t) __attribute__((pure));"
c_proto extern _Bool uc_is_general_category(ucs4_t uc, uc_general_category_t category);

c_proto static inline int bitmap_lookup(const void * table, ucs4_t uc);

c_fn static inline int bitmap_lookup(const void * table, ucs4_t uc) {
  unsigned int index1 = uc >> 16;
  if (index1 < ((const int *)table)[0]) {
    int lookup1 = ((const int *)table)[1 + index1];
    if (lookup1 >= 0) {
      unsigned int index2 = (uc >> 9) & 127;
      int lookup2 = ((const short *)table)[lookup1 + index2];
      if (lookup2 >= 0) {
        unsigned int index3 = (uc >> 5) & 15;
        unsigned int lookup3 = ((const unsigned int *)table)[lookup2 + index3];
        return (lookup3 >> (uc & 31)) & 1;
      }
    }
  }
  return 0;
}

c_fn _Bool uc_is_general_category(ucs4_t uc, uc_general_category_t category) {
  if (category.generic)
    return category.lookup.lookup_fn(uc, category.bitmask);
  else
    return bitmap_lookup(category.lookup.table, uc);
}

c_tu_end sourceTU

end Libunistring.LibUnictype.CategTest
