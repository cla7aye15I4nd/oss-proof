import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.PrIdeographic

open C99

c_tu_begin sourceTU "lib/unictype/pr_ideographic.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  _Bool (*test_fn)(ucs4_t);
} uc_property_t;

c_global extern const uc_property_t UC_PROPERTY_IDEOGRAPHIC;

c_pp "extern _Bool uc_is_property_ideographic(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_property_ideographic(ucs4_t uc);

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
  int level1[4];
  short level2[512];
  unsigned int level3[304];
};

c_global static const struct c2lean_anon_1 u_property_ideographic = { { 4 }, { 5 * (sizeof(int)) / (sizeof(short)) + 0, 5 * (sizeof(int)) / (sizeof(short)) + 128, 5 * (sizeof(int)) / (sizeof(short)) + 256, 5 * (sizeof(int)) / (sizeof(short)) + 384 }, {
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 0, -1, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 32, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 48, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 64, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 80,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 96, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 112, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 144, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 176, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 192,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 208, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 224,
    -1, -1, -1, -1, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 240, -1, -1,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 256, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 272, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 288, -1
  }, {
    192U, 117441534U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294918143U, 4294967295U, 4294967295U, 67108863U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 8126480U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 134217727U, 2147483648U,
    4294967295U, 1U, 0U, 0U, 4294967295U, 4294967295U, 4294967295U, 524287U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 262143U, 4294967295U, 524287U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 4294901760U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 268435455U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    2147483647U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294918143U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294901761U,
    4294967295U, 4294967295U, 1073741823U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    1073741823U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294903807U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 67108863U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U
  } };

c_fn _Bool uc_is_property_ideographic(ucs4_t uc) {
  return bitmap_lookup(&u_property_ideographic, uc);
}

c_global const uc_property_t UC_PROPERTY_IDEOGRAPHIC = { &uc_is_property_ideographic };

c_tu_end sourceTU

end Libunistring.LibUnictype.PrIdeographic
