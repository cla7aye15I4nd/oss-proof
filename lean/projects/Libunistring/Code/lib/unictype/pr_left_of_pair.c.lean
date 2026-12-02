import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.PrLeftOfPair

open C99

c_tu_begin sourceTU "lib/unictype/pr_left_of_pair.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  _Bool (*test_fn)(ucs4_t);
} uc_property_t;

c_global extern const uc_property_t UC_PROPERTY_LEFT_OF_PAIR;

c_pp "extern _Bool uc_is_property_left_of_pair(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_property_left_of_pair(ucs4_t uc);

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
  int level1[1];
  short level2[128];
  unsigned int level3[128];
};

c_global static const struct c2lean_anon_1 u_property_left_of_pair = { { 1 }, { 2 * (sizeof(int)) / (sizeof(short)) + 0 }, {
    2 + 128 * (sizeof(short)) / (sizeof(int)) + 0, -1, -1, -1, -1, -1, -1, 2 + 128 * (sizeof(short)) / (sizeof(int)) + 16,
    -1, -1, -1, 2 + 128 * (sizeof(short)) / (sizeof(int)) + 32, -1, -1, -1, -1,
    2 + 128 * (sizeof(short)) / (sizeof(int)) + 48, 2 + 128 * (sizeof(short)) / (sizeof(int)) + 64, -1, -1, -1, -1, -1, -1,
    2 + 128 * (sizeof(short)) / (sizeof(int)) + 80, -1, -1, -1, -1, -1, -1, -1,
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
    -1, -1, -1, -1, -1, -1, 2 + 128 * (sizeof(short)) / (sizeof(int)) + 96, 2 + 128 * (sizeof(short)) / (sizeof(int)) + 112
  }, {
    0U, 256U, 134217728U, 134217728U, 0U, 2048U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 335544320U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 134217728U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    3707764736U, 33554432U, 32U, 536870912U, 8192U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 512U, 0U, 0U, 0U, 0U, 0U, 0U,
    626087168U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 1073741824U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 2862612480U, 704643082U, 0U, 0U, 0U, 0U, 0U,
    256U, 134217728U, 134217728U, 4U, 0U, 0U, 0U, 0U
  } };

c_fn _Bool uc_is_property_left_of_pair(ucs4_t uc) {
  return bitmap_lookup(&u_property_left_of_pair, uc);
}

c_global const uc_property_t UC_PROPERTY_LEFT_OF_PAIR = { &uc_is_property_left_of_pair };

c_tu_end sourceTU

end Libunistring.LibUnictype.PrLeftOfPair
