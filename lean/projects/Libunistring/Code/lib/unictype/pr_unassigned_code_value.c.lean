import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.PrUnassignedCodeValue

open C99

c_tu_begin sourceTU "lib/unictype/pr_unassigned_code_value.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  _Bool (*test_fn)(ucs4_t);
} uc_property_t;

c_global extern const uc_property_t UC_PROPERTY_UNASSIGNED_CODE_VALUE;

c_pp "extern _Bool uc_is_property_unassigned_code_value(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_property_unassigned_code_value(ucs4_t uc);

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
  short level2[768];
  unsigned int level3[1472];
};

c_global static const struct c2lean_anon_1 u_property_unassigned_code_value = { { 15 }, {
    16 * (sizeof(int)) / (sizeof(short)) + 0, 16 * (sizeof(int)) / (sizeof(short)) + 128, 16 * (sizeof(int)) / (sizeof(short)) + 256, 16 * (sizeof(int)) / (sizeof(short)) + 384, 16 * (sizeof(int)) / (sizeof(short)) + 512, 16 * (sizeof(int)) / (sizeof(short)) + 512, 16 * (sizeof(int)) / (sizeof(short)) + 512, 16 * (sizeof(int)) / (sizeof(short)) + 512,
    16 * (sizeof(int)) / (sizeof(short)) + 512, 16 * (sizeof(int)) / (sizeof(short)) + 512, 16 * (sizeof(int)) / (sizeof(short)) + 512, 16 * (sizeof(int)) / (sizeof(short)) + 512, 16 * (sizeof(int)) / (sizeof(short)) + 512, 16 * (sizeof(int)) / (sizeof(short)) + 512, 16 * (sizeof(int)) / (sizeof(short)) + 640
  }, {
    -1, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 0, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 16, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 32, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 48, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 64, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 80, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 96,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 112, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 128, -1, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 144, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 160, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 176, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 192, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 208,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 224, -1, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 240, -1, -1, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 256, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 272, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 288,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 320, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 336, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 352, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 368, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 384, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 400, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 416, -1, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 432,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 448, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 464, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 480, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 496, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 512, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 528, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 544, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 560,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 576, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 592, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 608, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 624, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 640, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 656, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 672, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 688,
    -1, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 704, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 720, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 736, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 768,
    -1, -1, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 784, -1, -1, -1, -1, -1,
    -1, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 800, -1, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 816, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 832, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, -1, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 848, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 864, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 880,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 896, -1,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 912, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 928,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 944, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 960, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 976, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 992, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 1008,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 1024, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 1040, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 1056, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 1072, -1, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 1088, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 1104,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 1120, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 1136, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 1152, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 1168, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 1184, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 1200, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 1216,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 1232, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 1248, -1, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 1264, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 1280, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 1296, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 1312,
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
    -1, -1, -1, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 1328, -1, -1, -1, -1,
    -1, -1, -1, -1, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 320, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 1344,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 1360, -1, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 1376,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, -1, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 1392, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 1312,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 1408, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 1424, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 1440, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 1312,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 1312,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 1456, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 768 * (sizeof(short)) / (sizeof(int)) + 1312
  }, {
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 50331648U, 10255U, 4U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 65536U, 8388608U, 0U, 65536U, 0U, 64512U, 4292900864U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    16384U, 0U, 6144U, 0U, 0U, 4294705152U, 0U, 402653184U,
    0U, 2147532800U, 2952790016U, 63488U, 8126464U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 417808U, 205128192U, 1333757536U, 2147483696U,
    423953U, 747766272U, 2717763192U, 4286578751U, 278545U, 202506752U, 4294886464U, 33292336U,
    417809U, 202506752U, 1325909600U, 4278190128U, 700594195U, 1006647527U, 4286497336U, 4160749631U,
    139264U, 201327104U, 3365913120U, 8323120U, 139264U, 202375680U, 2409611808U, 4293984304U,
    139264U, 0U, 983584U, 48U, 58720273U, 3489923072U, 10517376U, 4293066815U,
    1U, 2013265920U, 4026531840U, 4294967295U, 2089U, 3221225552U, 201359520U, 4294967295U,
    0U, 0U, 256U, 122880U, 16777216U, 536870912U, 4160757760U, 4294967295U,
    0U, 0U, 0U, 0U, 0U, 0U, 57152U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 3263218176U, 0U, 49664U, 2160197632U, 8388802U, 0U,
    12713984U, 0U, 402653184U, 3758096384U, 4227858432U, 0U, 0U, 3233808384U,
    0U, 0U, 0U, 0U, 3758096384U, 0U, 0U, 4261412864U,
    2143289344U, 4286578688U, 4293918720U, 4294057984U, 0U, 0U, 3221225472U, 4227922944U,
    4227858432U, 0U, 0U, 4261412864U, 0U, 63488U, 0U, 4290772992U,
    2147483648U, 4026593280U, 14U, 4292919296U, 0U, 61440U, 939588608U, 0U,
    805306368U, 0U, 2147483648U, 1610612736U, 4227922944U, 49152U, 0U, 4294836224U,
    0U, 0U, 8192U, 0U, 0U, 0U, 0U, 267386880U,
    0U, 117440512U, 7168U, 0U, 63488U, 402653184U, 65280U, 4160749568U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    3233808384U, 0U, 1426112704U, 3221225472U, 0U, 2097152U, 271581216U, 2149777408U,
    0U, 0U, 0U, 786464U, 0U, 0U, 65504U, 4294836224U,
    0U, 0U, 0U, 0U, 61440U, 0U, 0U, 0U,
    0U, 4294966272U, 4294965248U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 3145728U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 32505856U,
    0U, 57152U, 0U, 2147385088U, 4286578688U, 2155905152U, 2155905152U, 0U,
    0U, 0U, 3221225472U, 4294967280U, 67108864U, 0U, 0U, 4293918720U,
    0U, 0U, 0U, 0U, 0U, 0U, 4290772992U, 65535U,
    0U, 0U, 1U, 0U, 25165824U, 0U, 0U, 0U,
    31U, 65536U, 0U, 0U, 32768U, 0U, 0U, 32704U,
    2147483648U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 57344U, 0U, 65408U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 4294963200U, 0U, 0U, 0U, 0U, 0U, 4278190080U,
    0U, 0U, 0U, 0U, 0U, 0U, 3221225472U, 131067U,
    0U, 4227915776U, 0U, 4278190080U, 0U, 0U, 4227874752U, 0U,
    0U, 0U, 2146435072U, 3758096384U, 0U, 0U, 1006649344U, 2147483648U,
    0U, 4286578688U, 201375744U, 0U, 0U, 0U, 134217720U, 4286578688U,
    4286677377U, 32896U, 0U, 49152U, 0U, 0U, 0U, 4227907584U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 65520U, 1920U, 4026531840U,
    0U, 0U, 0U, 49152U, 0U, 0U, 4227858432U, 4294967295U,
    520617856U, 2692743168U, 36U, 0U, 0U, 0U, 0U, 0U,
    4227858432U, 0U, 524288U, 2158720U, 0U, 0U, 0U, 1610612736U,
    1U, 0U, 0U, 0U, 0U, 2147483648U, 3808625411U, 33521792U,
    4096U, 1207959680U, 3221274624U, 4294967295U, 0U, 0U, 0U, 4160749568U,
    120U, 7340032U, 0U, 0U, 3758129152U, 4294967294U, 65535U, 3221225472U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 3758096384U, 0U, 4294836224U, 4026531840U,
    0U, 8176U, 63488U, 4160749568U, 1073741824U, 0U, 4290773232U, 4294967295U,
    0U, 0U, 0U, 0U, 3221225472U, 64512U, 15728640U, 4026531840U,
    0U, 65280U, 0U, 134250480U, 4720640U, 3825467396U, 0U, 4293918720U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 4286578688U, 4290772992U, 4294967040U, 64U, 131072U, 4294967295U, 4294967295U,
    704U, 1849688064U, 4194304U, 0U, 2147483648U, 4294901887U, 4294967295U, 130547712U,
    1879048192U, 2080374784U, 4227858432U, 4294967295U, 0U, 251658240U, 196608U, 0U,
    17829776U, 2025848832U, 4261477888U, 0U, 0U, 4294967295U, 0U, 4286580608U,
    0U, 29360128U, 12582912U, 16252928U, 3791388672U, 4294902271U, 4294967295U, 4294967295U,
    0U, 0U, 4294966784U, 4294967295U, 0U, 4294443008U, 0U, 66584576U,
    0U, 4227923712U, 0U, 448U, 4294918080U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 2147483648U, 0U, 4294755328U, 259U, 32768U,
    0U, 65280U, 4227858432U, 65535U, 4294966272U, 65535U, 4294963200U, 4286578688U,
    0U, 0U, 245760U, 2143289344U, 0U, 0U, 57336U, 4227923456U,
    0U, 2097152U, 65280U, 4286578688U, 0U, 0U, 0U, 4292870145U,
    262144U, 0U, 4294967292U, 4294967295U, 1073758848U, 64512U, 0U, 4227921920U,
    417808U, 68289024U, 528402016U, 4292927536U, 46080U, 4194304U, 4265609306U, 4294967289U,
    0U, 0U, 268435456U, 4294967292U, 0U, 0U, 4227923712U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 0U, 12582912U, 3221225472U, 4294967295U,
    0U, 0U, 4227923936U, 4294959104U, 0U, 4227858432U, 64512U, 4294967280U,
    402653184U, 61440U, 4294967168U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    0U, 4026531840U, 4294967295U, 4294967295U, 4294967295U, 0U, 0U, 2146959360U,
    9440640U, 104857600U, 4227923840U, 4294967295U, 4294967295U, 768U, 50331648U, 4294967264U,
    0U, 0U, 65280U, 0U, 0U, 65528U, 0U, 4261412864U,
    4294965248U, 4294967295U, 4294967295U, 4294967040U, 4294967295U, 4294967295U, 0U, 4227923964U,
    512U, 8388608U, 65472U, 57344U, 196608U, 4286578944U, 4294967295U, 4294967295U,
    1152U, 1266679808U, 4227923712U, 576U, 4261707776U, 64512U, 4026531840U, 4294769664U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4261412864U,
    131072U, 939524096U, 4160749568U, 4294967295U, 4294967295U, 4294901759U, 0U, 2147221504U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 4227858432U, 4294967295U, 4294967295U, 4294967295U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 65520U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 4294967168U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 65535U, 0U, 0U, 4294443008U,
    0U, 0U, 4290772992U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 4160749568U,
    0U, 0U, 4294967168U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    0U, 4227858432U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    0U, 4261412864U, 2147483648U, 15360U, 0U, 2147483648U, 64512U, 4290822144U,
    0U, 0U, 67174336U, 520093700U, 4294901760U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 0U, 4227858432U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 0U, 0U, 4160749568U, 100663296U, 4293918720U, 4294967295U,
    0U, 0U, 30720U, 0U, 32512U, 4294967295U, 4294967295U, 4286644192U,
    0U, 0U, 0U, 0U, 0U, 0U, 4160749568U, 2147483647U,
    0U, 4294967294U, 4294967295U, 4294967295U, 0U, 0U, 0U, 4294443008U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 4294705152U, 0U, 4294443008U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 2417033215U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 4294704640U, 4292411391U, 65039U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 4026531840U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    0U, 0U, 0U, 3758159872U, 201391616U, 4294967280U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 3758096384U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 66060288U, 534904832U, 3221225472U,
    0U, 49152U, 65408U, 0U, 0U, 0U, 4294967280U, 4294967295U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 4290772992U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 65472U, 0U, 4294967292U, 4294967295U, 4293918720U, 4293918720U,
    0U, 0U, 4286578688U, 4261412864U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    0U, 0U, 2097152U, 0U, 536870912U, 335552923U, 16U, 0U,
    538974272U, 2214592512U, 132000U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 128U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 12288U, 0U,
    0U, 0U, 0U, 0U, 134213632U, 4294901761U, 4294967295U, 4294967295U,
    3758096384U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    0U, 0U, 0U, 0U, 4286644220U, 4294967295U, 8191U, 0U,
    100663424U, 63524U, 0U, 4294950912U, 4294934527U, 4294967295U, 4294967295U, 4294967295U,
    0U, 3221282816U, 4294917120U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 65535U, 4294934528U, 0U, 2080374784U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 65535U, 4227858432U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 65535U, 2013265920U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 2147483648U, 1069547520U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 2147520640U,
    0U, 0U, 0U, 0U, 0U, 0U, 4286578784U, 4294967295U,
    0U, 0U, 1006694400U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 131071U, 0U, 4292870144U, 4294967295U, 4294967295U,
    1U, 3221225472U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    16U, 4110942569U, 1432950139U, 2701658217U, 4026532864U, 4026532881U, 4294967295U, 4294770687U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    0U, 61440U, 0U, 0U, 4293918720U, 98304U, 65537U, 4290772992U,
    0U, 0U, 0U, 0U, 0U, 4294934528U, 4294967295U, 63U,
    65528U, 4026531840U, 4294770176U, 4294967232U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 201326592U, 3758153728U,
    0U, 0U, 0U, 0U, 0U, 0U, 4026531840U, 61440U,
    61440U, 0U, 4227923712U, 0U, 65280U, 4026580992U, 4261478396U, 4294967295U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 4278190080U, 3758145536U, 0U, 0U, 1073745536U, 4160778240U,
    0U, 0U, 0U, 0U, 524288U, 0U, 0U, 4160749568U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 1073741823U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 4294967295U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 49152U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 65534U,
    0U, 0U, 3221225472U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    3221225472U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 63488U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 4227858432U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    0U, 0U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967293U, 0U, 0U, 0U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 4294901760U
  } };

c_fn _Bool uc_is_property_unassigned_code_value(ucs4_t uc) {
  return bitmap_lookup(&u_property_unassigned_code_value, uc);
}

c_global const uc_property_t UC_PROPERTY_UNASSIGNED_CODE_VALUE = { &uc_is_property_unassigned_code_value };

c_tu_end sourceTU

end Libunistring.LibUnictype.PrUnassignedCodeValue
