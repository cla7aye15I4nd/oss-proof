import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.PrGraphemeBase

open C99

c_tu_begin sourceTU "lib/unictype/pr_grapheme_base.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  _Bool (*test_fn)(ucs4_t);
} uc_property_t;

c_global extern const uc_property_t UC_PROPERTY_GRAPHEME_BASE;

c_pp "extern _Bool uc_is_property_grapheme_base(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_property_grapheme_base(ucs4_t uc);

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
  unsigned int level3[1488];
};

c_global static const struct c2lean_anon_1 u_property_grapheme_base = { { 4 }, { 5 * (sizeof(int)) / (sizeof(short)) + 0, 5 * (sizeof(int)) / (sizeof(short)) + 128, 5 * (sizeof(int)) / (sizeof(short)) + 256, 5 * (sizeof(int)) / (sizeof(short)) + 384 }, {
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 0, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 32, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 48, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 64, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 80, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 96, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 112,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 144, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 176, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 192, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 208, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 224, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 240,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 256, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 288, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 304, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 320,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 352, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 368, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 384, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 400, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 416, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 432, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 448, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 464, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 480, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 496,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 512, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 528, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 544, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 560, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 576, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 592, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 608, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 624,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 640, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 656, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 672, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 688, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 704, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 720, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 736, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 752,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 768, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 784, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 800, -1, -1, -1, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 816,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 832, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 848, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 864, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 880, -1, -1, -1, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 896, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 912, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 928,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 944, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 960, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 976,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 992, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1008, -1, -1, -1, -1, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1024, -1,
    -1, -1, -1, -1, -1, -1, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1040, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1056,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 1072, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1088, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1104, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1120, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1136, -1, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1152,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 1168, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1184, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1200, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1216, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1232, -1, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1248, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1264,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 1280, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1296, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1312, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1328, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1344, -1, -1,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1360, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 352, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1376,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1392, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1408,
    -1, -1, -1, -1, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1424, -1, -1,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1440, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1456, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1472, -1
  }, {
    0U, 4294967295U, 4294967295U, 2147483647U, 0U, 4294959103U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    0U, 0U, 0U, 4244570112U, 4294957040U, 4294967291U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294966279U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294901759U, 4286578687U, 4294967295U, 65535U, 1073741824U, 4294901833U, 2066431U,
    3892379584U, 4294967295U, 2047U, 4294901759U, 4294967295U, 4294967295U, 1077936127U, 4294951520U,
    4294787071U, 65535U, 4294959104U, 4294967295U, 4294967295U, 131135U, 4294967295U, 3354396671U,
    71303167U, 2147418384U, 1107296255U, 4294903807U, 65535U, 4294967295U, 1023U, 0U,
    4294967288U, 3959422975U, 4278312449U, 4294967283U, 4294549485U, 2747661823U, 2952812929U, 1073741763U,
    4294543336U, 3278765567U, 1577058305U, 6094784U, 4294688744U, 3824025087U, 72193U, 33816515U,
    4294549484U, 602799615U, 2952796545U, 16777155U, 3594373096U, 2214577944U, 73158U, 134217664U,
    4294828014U, 603979263U, 922746910U, 4286644163U, 4294828029U, 1676672511U, 1879048218U, 982979U,
    4294828028U, 2818572287U, 4285586881U, 4294967235U, 4236247020U, 805044223U, 2130903167U, 1900480U,
    4294967294U, 2148401151U, 268402815U, 0U, 4294965206U, 537788335U, 4093575263U, 0U,
    4244635647U, 4250927103U, 4294967039U, 2147491839U, 7968U, 3221225472U, 134209471U, 0U,
    4294967295U, 2567053311U, 1023410175U, 4293001214U, 3758088091U, 4294967295U, 4294910143U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 1031749119U, 4294967295U, 4294917631U, 2134769663U, 4286578493U, 4294967295U,
    4282253311U, 4294967295U, 134217727U, 536870911U, 67108863U, 4294967295U, 4294967295U, 1061158911U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 536870911U, 4294967295U, 4294967295U, 33554431U,
    2147745791U, 6553599U, 262143U, 122879U, 4294967295U, 3226468351U, 535822783U, 67044351U,
    67045375U, 4294967295U, 4294967295U, 33554431U, 4294967199U, 4294903295U, 4294967295U, 4194303U,
    2147483647U, 33230456U, 4294967281U, 2047999U, 4294967295U, 4294905855U, 3355378687U, 4294967295U,
    3330277375U, 4294967295U, 12582911U, 516122U, 67044351U, 16383U, 0U, 0U,
    4294967280U, 3222274047U, 4294959075U, 4293920767U, 4294967292U, 4294951107U, 4294967295U, 4026555583U,
    4294967295U, 4163899391U, 4294960127U, 4294967295U, 4294903807U, 3892314111U, 524543U, 82828802U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    1061158911U, 4294967295U, 2868854591U, 1073741823U, 4294967295U, 4292870143U, 4023386079U, 2145189887U,
    4294903807U, 4294934783U, 4294967295U, 4294115328U, 4294967295U, 4294967295U, 31U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294905855U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 1023U, 2047U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4291821567U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4262232063U,
    4294967295U, 4294910143U, 4294967295U, 98559U, 8388607U, 2139062143U, 2139062143U, 0U,
    4294967295U, 4294967295U, 1073741823U, 15U, 4227858431U, 4294967295U, 4294967295U, 1048575U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4194303U, 4294901760U,
    4294967295U, 4294902783U, 4294967294U, 4294967295U, 4169138175U, 4294967295U, 4294967295U, 4294967295U,
    4294967264U, 4294901759U, 4294967295U, 4294967295U, 4294934527U, 4294967295U, 4294967295U, 4294934591U,
    2147483647U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294909951U, 4294967295U, 4294901887U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4095U, 4294967295U, 3221782527U, 1073741823U, 4294967295U, 4294967295U, 16580607U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 1073741823U, 4294836228U,
    4294965179U, 67047327U, 4294967295U, 16777215U, 4294967295U, 4294967295U, 67092495U, 2147221504U,
    4294967295U, 4294950975U, 2147745919U, 536870911U, 4294967288U, 3426222079U, 3288317950U, 2147483615U,
    4294967295U, 1671679U, 4093587447U, 4026531839U, 4294967295U, 1046675455U, 4160749573U, 4182015U,
    8289918U, 4294934399U, 4294967295U, 4294918143U, 4294967295U, 4294967295U, 4294967295U, 67051231U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294901775U, 4294965375U, 268435455U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294918143U, 4294967295U, 4294967295U, 67108863U, 0U,
    2700607615U, 1602224127U, 4294967259U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 65535U, 4294901760U,
    67043328U, 4294901760U, 4294443007U, 4292808575U, 4294967295U, 4294967295U, 4294967295U, 536870911U,
    4294967294U, 4294967295U, 4294967295U, 4294967295U, 1073741823U, 2147483647U, 486341884U, 805339007U,
    4294963199U, 3087007615U, 1073692671U, 0U, 4294967295U, 4294967295U, 4294967295U, 134217727U,
    4294967175U, 4287627263U, 4294967295U, 4294967295U, 536838143U, 1U, 4294901760U, 536870911U,
    0U, 0U, 0U, 0U, 536870911U, 4294967295U, 131071U, 268435454U,
    4294967295U, 4294959119U, 4294903807U, 4194303U, 3221225471U, 4294967295U, 4194063U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 1073741823U, 4294902783U, 4279238655U, 268435455U,
    4294967295U, 4294902015U, 4294967295U, 4160716815U, 4290246655U, 469499899U, 4294967295U, 1048575U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 8388607U, 4194303U, 255U, 4294967231U, 4294836223U, 0U, 0U,
    4294966591U, 2445279231U, 4290772991U, 4294967295U, 2147483647U, 65408U, 0U, 4164419583U,
    2415919103U, 2214592511U, 67108863U, 0U, 4294967295U, 4043309055U, 4294770687U, 4294967295U,
    4277075969U, 4194303U, 33489407U, 4294967295U, 4294967295U, 0U, 4294967295U, 8386591U,
    4294967295U, 4265607167U, 4282384383U, 4278714367U, 503578623U, 65024U, 0U, 0U,
    4294967295U, 4294967295U, 511U, 0U, 4294967295U, 524287U, 4294967295U, 4228382719U,
    4294967295U, 67043343U, 4294967295U, 4294950975U, 49215U, 0U, 0U, 0U,
    0U, 0U, 0U, 2147483647U, 4294967295U, 205823U, 4294903548U, 32767U,
    4294967295U, 4294902015U, 66977855U, 4294901760U, 963U, 4294901760U, 4095U, 8388607U,
    4294967293U, 16777215U, 4294721408U, 2555903U, 4294967292U, 3649568767U, 4294901763U, 67043839U,
    4294967288U, 4290777215U, 4294902015U, 7864319U, 4294967292U, 2151677951U, 4294926846U, 2097150U,
    4294705151U, 3205267455U, 1U, 0U, 3221208447U, 4294902783U, 2147483647U, 67043335U,
    4294549484U, 2750283263U, 3758168478U, 15U, 4294921215U, 113246207U, 28980224U, 0U,
    4294967295U, 16777215U, 2952789923U, 3U, 4294967295U, 1510408191U, 67043570U, 0U,
    0U, 0U, 0U, 0U, 4294967295U, 1325629439U, 268435454U, 0U,
    4294967295U, 1476919295U, 67043358U, 8191U, 4294967295U, 50386943U, 4294902783U, 15U,
    1207959551U, 4294901827U, 127U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 151027711U, 0U, 0U, 0U, 4294967295U, 4294967295U, 2148007935U,
    4285526655U, 2176778239U, 67043447U, 0U, 0U, 4294966527U, 4027580415U, 30U,
    4294965249U, 2248671231U, 4051763327U, 4294967295U, 4236248063U, 4294901767U, 4294967295U, 33554431U,
    2047U, 0U, 0U, 162U, 0U, 0U, 4294967295U, 67043331U,
    4294966783U, 1073807359U, 4294901823U, 4294909951U, 65535U, 1180160U, 0U, 0U,
    4294966143U, 131071U, 67043392U, 4294966719U, 22577151U, 4294902783U, 268435455U, 132095U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 31981567U,
    4294836220U, 3225419775U, 67108856U, 0U, 0U, 65536U, 4294967295U, 2147745791U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 67108863U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294901775U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 127U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 4294901760U, 4294967295U, 4294967295U, 524287U,
    4294967295U, 65535U, 126U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 134217727U,
    4294967295U, 4294967295U, 127U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    1073741823U, 67050496U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 33554431U, 2147483647U, 4294951935U, 4294967295U, 2147483647U, 4294902783U, 2113535U,
    4294967295U, 4286644223U, 4227792959U, 3774873595U, 65535U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 4294967295U, 67108863U, 0U, 0U, 0U, 0U,
    0U, 0U, 4294967295U, 4294967295U, 134217727U, 4194303999U, 1048575U, 0U,
    4294967295U, 4294967295U, 4294903807U, 4294967295U, 4294443263U, 0U, 0U, 8126479U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 134217727U, 2147483648U,
    4294967295U, 1U, 0U, 0U, 4294967295U, 4294967295U, 4294967295U, 524287U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 262143U, 4294967295U, 524287U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 1877934080U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 262655U, 2555904U, 4294902256U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 268435455U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 536807423U, 2482962943U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 536870911U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4228907007U, 3760062463U, 1073741823U,
    0U, 0U, 4294901760U, 4294967295U, 4294967295U, 4294967295U, 15U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4194303U,
    4294967295U, 4294966911U, 4294967295U, 7199U, 4294963224U, 4294951935U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 1744306211U, 4294967295U, 0U, 0U, 1048575U, 1048575U,
    4294967295U, 4294967295U, 8388607U, 33554431U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4292870143U, 4294967295U, 3758096383U, 3959414372U, 4294967279U, 4294967295U,
    3755993023U, 2080374783U, 4294835295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967167U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294955007U, 4294967295U,
    0U, 125829120U, 0U, 4292861952U, 4079U, 0U, 0U, 0U,
    536870911U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 8323075U, 0U, 4294959104U, 4294967295U,
    0U, 4294901760U, 4294967295U, 16383U, 0U, 0U, 0U, 0U,
    4294967295U, 1065361407U, 50175U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 4294901760U, 16383U, 4294967295U, 2214531071U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 4294901760U, 67047423U,
    0U, 0U, 0U, 0U, 0U, 0U, 4294901760U, 2281652223U,
    0U, 0U, 0U, 0U, 0U, 0U, 2147483647U, 3223273399U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 2147446655U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 65439U, 0U,
    4294967295U, 4294967295U, 3288270863U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 4294836224U, 4294967295U, 2097151U, 0U, 0U,
    4294967294U, 1073741823U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967279U, 184024726U, 2862017156U, 1593309078U, 268434431U, 268434414U, 0U, 196608U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294905855U, 4294967295U, 4294967295U, 1048575U, 4294868991U, 4294901758U, 4194303U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 32767U, 0U, 4294967232U,
    4294901767U, 268435455U, 197119U, 63U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4093640703U, 536813567U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 268435455U, 4294905855U,
    4294905855U, 4294967295U, 67043583U, 4294967295U, 4294902015U, 268386303U, 33488899U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 16777215U, 536821759U, 4294967295U, 4294967295U, 3221221759U, 134189055U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294443007U, 4294967295U, 4294967295U, 134217727U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 0U,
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

c_fn _Bool uc_is_property_grapheme_base(ucs4_t uc) {
  return bitmap_lookup(&u_property_grapheme_base, uc);
}

c_global const uc_property_t UC_PROPERTY_GRAPHEME_BASE = { &uc_is_property_grapheme_base };

c_tu_end sourceTU

end Libunistring.LibUnictype.PrGraphemeBase
