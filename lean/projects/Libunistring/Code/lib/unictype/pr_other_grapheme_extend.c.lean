import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.PrOtherGraphemeExtend

open C99

c_tu_begin sourceTU "lib/unictype/pr_other_grapheme_extend.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  _Bool (*test_fn)(ucs4_t);
} uc_property_t;

c_global extern const uc_property_t UC_PROPERTY_OTHER_GRAPHEME_EXTEND;

c_pp "extern _Bool uc_is_property_other_grapheme_extend(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_property_other_grapheme_extend(ucs4_t uc);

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

c_struct c2lean_anon_1 {
  int header[1];
  int level1[15];
  short level2[384];
  unsigned int level3[304];
};

c_global static const struct c2lean_anon_1 u_property_other_grapheme_extend = { { 15 }, {
    16 * (sizeof(int)) / (sizeof(short)) + 0, 16 * (sizeof(int)) / (sizeof(short)) + 128, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, 16 * (sizeof(int)) / (sizeof(short)) + 256
  }, {
    -1, -1, -1, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 0, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 16, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 32, -1,
    -1, -1, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 48, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 64, -1, -1,
    16 + 384 * (sizeof(short)) / (sizeof(int)) + 80, -1, -1, -1, -1, -1, -1, -1,
    16 + 384 * (sizeof(short)) / (sizeof(int)) + 96, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 112, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 128,
    -1, -1, -1, -1, -1, -1, -1, -1,
    16 + 384 * (sizeof(short)) / (sizeof(int)) + 144, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 160, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 176, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 192, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 208, -1, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 224,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 240,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    16 + 384 * (sizeof(short)) / (sizeof(int)) + 256, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 272, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    16 + 384 * (sizeof(short)) / (sizeof(int)) + 288, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1
  }, {
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 1073741824U, 8388608U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 1073741824U, 8388608U, 0U, 0U, 1073741824U, 8388608U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 6294917U, 0U,
    0U, 1073741824U, 8388608U, 0U, 0U, 0U, 2147516416U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    2097152U, 1048576U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 673185792U, 24U, 0U, 0U, 1024U, 0U, 786432U,
    4096U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 49152U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 524288U, 0U, 0U, 0U, 1U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 3221225472U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 1U, 0U,
    0U, 2097152U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 1073741824U, 8396800U, 0U, 0U, 16777216U, 33700U, 0U,
    0U, 0U, 0U, 0U, 0U, 536936448U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 32768U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 4194304U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 536936448U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 2U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 196608U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 516192U, 0U, 0U, 0U, 0U,
    0U, 0U, 2147942400U, 0U, 3U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 4294967295U, 4294967295U, 4294967295U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U
  } };

c_fn _Bool uc_is_property_other_grapheme_extend(ucs4_t uc) {
  return bitmap_lookup(&u_property_other_grapheme_extend, uc);
}

c_global const uc_property_t UC_PROPERTY_OTHER_GRAPHEME_EXTEND = { &uc_is_property_other_grapheme_extend };

c_tu_end sourceTU

end Libunistring.LibUnictype.PrOtherGraphemeExtend
