import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.PrAlphabetic

open C99

c_tu_begin sourceTU "lib/unictype/pr_alphabetic.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  _Bool (*test_fn)(ucs4_t);
} uc_property_t;

c_global extern const uc_property_t UC_PROPERTY_ALPHABETIC;

c_pp "extern _Bool uc_is_property_alphabetic(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_property_alphabetic(ucs4_t uc);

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
  unsigned int level3[1344];
};

c_global static const struct c2lean_anon_1 u_property_alphabetic = { { 4 }, { 5 * (sizeof(int)) / (sizeof(short)) + 0, 5 * (sizeof(int)) / (sizeof(short)) + 128, 5 * (sizeof(int)) / (sizeof(short)) + 256, 5 * (sizeof(int)) / (sizeof(short)) + 384 }, {
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 0, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 32, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 48, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 64, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 80, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 96, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 112,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 128, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 144, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 176, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 192, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 208, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 224, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 240,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 256, -1, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 272, -1, -1, -1, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 288, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 304,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 320, -1, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 352, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 368, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 384, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 400, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 416, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 432, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 448, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 464, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 480, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 496,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 512, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 528, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 544, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 560, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 576, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 592, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 608, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 624,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 640, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 656, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 672, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 688, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 704, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 720, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 736, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 752,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 768, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 784, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 800, -1, -1, -1, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 816,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 832, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 848, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 864, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 880, -1, -1, -1, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 896, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 912, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 928,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 944, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 960, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 976,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 992, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1008, -1, -1, -1, -1, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1024, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1040, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1056, -1, -1, -1, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1072,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 1088, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1104, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1120, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1136, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1152, -1, -1, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1168,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 1184, -1, -1, -1, -1, -1, -1, -1,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1200, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1216, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1232,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1248, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1264,
    -1, -1, -1, -1, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1280, -1, -1,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1296, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1312, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1328, -1
  }, {
    0U, 0U, 134217726U, 134217726U, 0U, 69207040U, 4286578687U, 4286578687U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 262083U, 20511U,
    0U, 0U, 32U, 3168796664U, 4294956864U, 4294967291U, 4294967295U, 4290772991U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294966275U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294901759U, 58720255U, 4294967295U, 6655U, 3221159936U, 4294902710U, 493567U,
    134152192U, 4294967295U, 4278190079U, 4294950912U, 4294967295U, 4294967295U, 535822335U, 2617303550U,
    4294901760U, 4294967295U, 4294959104U, 4294967295U, 4294967295U, 262143U, 4294966272U, 70256639U,
    4244635647U, 8191U, 33554431U, 4294903807U, 8453887U, 4294967295U, 4293919743U, 4294902776U,
    4294967295U, 4026531839U, 4292993023U, 4294836239U, 4294549487U, 3821403647U, 2961201567U, 268632079U,
    4294543342U, 3278765567U, 1577195911U, 4128768U, 4294688750U, 3824025087U, 72639U, 503316495U,
    4294549486U, 3824025087U, 2965379487U, 131087U, 3594373100U, 3288319768U, 8461767U, 0U,
    4294828031U, 3825204735U, 929045983U, 15U, 4294828015U, 3824156159U, 1885347295U, 917519U,
    4294828031U, 3892314111U, 2163236319U, 4227858447U, 4236247022U, 805044223U, 4284448895U, 786432U,
    4294967294U, 134217727U, 8319U, 0U, 4294965206U, 1006632879U, 4026540127U, 0U,
    1U, 0U, 4294967039U, 4294844415U, 4278189839U, 536870911U, 0U, 0U,
    4294967295U, 4185915391U, 4294901760U, 4294967295U, 1006698495U, 4294967295U, 4294910143U, 4160749567U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 1031749119U, 4294967295U, 4294917631U, 2134769663U, 4286578493U, 4294967295U,
    4282253311U, 4294967295U, 134217727U, 0U, 65535U, 4294967295U, 4294967295U, 1061158911U,
    4294967294U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294942719U, 134217726U, 4294967295U, 4294967295U, 33540095U,
    2148532223U, 1048575U, 1048575U, 909311U, 4294967295U, 4291821567U, 276824575U, 0U,
    0U, 4294967295U, 4294967295U, 33554431U, 4294967295U, 4294903807U, 4294967295U, 4194303U,
    2147483647U, 33492991U, 4294901760U, 2047999U, 4294967295U, 4294905855U, 1023U, 0U,
    268435455U, 4294967295U, 2147483647U, 2097150U, 0U, 2147483776U, 28673U, 0U,
    4294967295U, 4293918719U, 8175U, 0U, 4294967295U, 4227920895U, 4294967295U, 262079U,
    4294967295U, 8388607U, 4227915776U, 1073741823U, 4294903807U, 3892314111U, 0U, 74440192U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294443008U, 2097151U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    1061158911U, 4294967295U, 2868854591U, 1073741823U, 4294967295U, 1608515583U, 265232348U, 534519807U,
    0U, 0U, 0U, 2147614720U, 4294934528U, 0U, 0U, 0U,
    1043332228U, 4093623632U, 17376U, 4294967295U, 511U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 4290772992U, 4294967295U, 1023U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 817183U,
    4294967295U, 4294910143U, 4294967295U, 33023U, 8388607U, 2139062143U, 2139062143U, 4294967295U,
    0U, 32768U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    224U, 524157950U, 4294967294U, 4294967295U, 3766484991U, 4294967294U, 4294967295U, 4160749567U,
    4294967264U, 4294901759U, 4294967295U, 4294967295U, 32767U, 4294967295U, 0U, 4294901760U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 8191U, 0U, 4294901760U, 1073741823U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294909951U, 3072U, 4294967295U, 2414903295U, 4294967295U, 4294967295U, 4294967295U, 65535U,
    4286578688U, 4294967292U, 4294967295U, 4294967295U, 4294965759U, 4294967295U, 1073741823U, 4294836228U,
    4294967231U, 255U, 4294967295U, 1048575U, 4294967295U, 4294967295U, 47U, 3908829184U,
    4294966272U, 4294903807U, 524287U, 536870911U, 4294967295U, 4294443007U, 32768U, 2080440319U,
    4294967295U, 8388607U, 16383U, 4236247039U, 4294967295U, 2147483647U, 939524101U, 3997695U,
    8289918U, 4294934399U, 4160749567U, 4294915071U, 4294967295U, 4294967295U, 4294967295U, 2047U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294901775U, 4294965375U, 268435455U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294918143U, 4294967295U, 4294967295U, 67108863U, 0U,
    3774349439U, 1602223615U, 4294967259U, 4294967295U, 4294967295U, 262143U, 4294443008U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 1073741823U, 4294901760U, 4294967295U, 4294770687U, 4294967295U, 255U, 268369920U,
    0U, 0U, 0U, 4292804608U, 4294967295U, 4294967295U, 4294967295U, 536870911U,
    0U, 134217726U, 134217726U, 4294967232U, 4294967295U, 2147483647U, 486341884U, 0U,
    4294963199U, 3087007615U, 1073692671U, 0U, 4294967295U, 4294967295U, 4294967295U, 134217727U,
    0U, 0U, 4294967295U, 2097151U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 536870911U, 4294967295U, 131071U, 0U,
    4294967295U, 4294959104U, 4294903807U, 134217727U, 1073741823U, 4294967295U, 4128527U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 1073741823U, 4294901760U, 4279238655U, 268435455U,
    4294967295U, 4294902015U, 4294967295U, 4160684047U, 4290246655U, 469499899U, 4294967295U, 1048575U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 8388607U, 4194303U, 255U, 4294967231U, 4294836223U, 0U, 0U,
    4294966591U, 2445279231U, 4194303U, 8388607U, 2147483647U, 0U, 0U, 3670015U,
    4194303U, 67108863U, 67108863U, 0U, 4294967295U, 3238002687U, 0U, 0U,
    4277137519U, 4194303U, 0U, 536870911U, 536870911U, 0U, 4294967039U, 31U,
    4294967295U, 4194303U, 4194303U, 524287U, 262143U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 511U, 0U, 4294967295U, 524287U, 4294967295U, 524287U,
    4294967295U, 255U, 4294966272U, 4294935103U, 63U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 4294967295U, 203775U, 4261427452U, 497582079U,
    536870911U, 4294901888U, 63U, 4294901760U, 3U, 4294901760U, 31U, 8388607U,
    4294967295U, 4294967295U, 63U, 4063232U, 4294967295U, 33554431U, 4294901764U, 511U,
    4294967295U, 524287U, 4294902000U, 4718591U, 4294967295U, 4294967295U, 335593502U, 0U,
    4294705151U, 3231711231U, 3U, 0U, 3221208447U, 4294902271U, 4294967295U, 511U,
    4294549487U, 3824025087U, 3766557087U, 15U, 4294921215U, 4290772991U, 669605U, 0U,
    4294967295U, 4294967295U, 2147485627U, 3U, 4294967295U, 4294967295U, 179U, 0U,
    0U, 0U, 0U, 0U, 4294967295U, 2134900735U, 1056964608U, 0U,
    4294967295U, 2147483647U, 17U, 0U, 4294967295U, 20971519U, 0U, 0U,
    3892314111U, 2047U, 127U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 33554431U, 0U, 0U, 0U, 4294967295U, 4294967295U, 2147483648U,
    4285526655U, 2579496959U, 7U, 0U, 0U, 4294966527U, 4244635647U, 26U,
    4294967295U, 2145910783U, 4294901760U, 4294967295U, 553648127U, 4294901760U, 4294967295U, 33554431U,
    1024U, 0U, 0U, 255U, 0U, 0U, 4294967295U, 1U,
    4294966783U, 2139095039U, 1U, 4294705152U, 4294770687U, 8388351U, 0U, 0U,
    4294966143U, 3028287487U, 203U, 4294966719U, 24870911U, 4294901760U, 268435455U, 196608U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 8388607U,
    4294836223U, 3355443199U, 1U, 0U, 0U, 65536U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 67108863U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4292935679U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294901775U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 127U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 4294901760U, 4294967295U, 4294967295U, 131071U,
    4294967295U, 65535U, 126U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 134217727U,
    4294967295U, 4294967295U, 127U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 32767U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 33554431U, 2147483647U, 4294901760U, 4294967295U, 2147483647U, 4294901760U, 16383U,
    4294967295U, 65535U, 15U, 3774873592U, 65535U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 4294967295U, 8191U, 0U, 0U, 0U, 0U,
    0U, 0U, 4294967295U, 4294967295U, 0U, 4194303999U, 1048575U, 0U,
    4294967295U, 4294967295U, 4294936575U, 4294967295U, 4294934783U, 0U, 0U, 8323083U,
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
    4294967295U, 4294967295U, 4294967295U, 536807423U, 1140785663U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4292870143U, 4294967295U, 3758096383U, 3959414372U, 4294967279U, 4294967295U,
    3755993023U, 2080374783U, 4294835295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967167U, 4160749565U, 4160749567U,
    4292870143U, 4292870143U, 4294934527U, 4294934527U, 4294966783U, 4294966783U, 4087U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 8323075U, 0U, 4294959104U, 4294967295U,
    4194303871U, 4294903771U, 4294967295U, 16383U, 32768U, 0U, 0U, 0U,
    4294967295U, 1065361407U, 16384U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 4294901760U, 16383U, 4294967295U, 4095U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 4294901760U, 4095U,
    0U, 0U, 0U, 0U, 0U, 0U, 4294901760U, 81919U,
    0U, 0U, 0U, 0U, 0U, 0U, 2147483647U, 3225419775U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 2147446655U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 31U, 0U,
    4294967295U, 4294967295U, 2191U, 0U, 0U, 0U, 0U, 0U,
    4294967279U, 184024726U, 2862017156U, 1593309078U, 268434431U, 268434414U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 4294901760U, 4294902783U, 4294902783U, 1023U, 0U, 0U, 0U,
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

c_fn _Bool uc_is_property_alphabetic(ucs4_t uc) {
  return bitmap_lookup(&u_property_alphabetic, uc);
}

c_global const uc_property_t UC_PROPERTY_ALPHABETIC = { &uc_is_property_alphabetic };

c_tu_end sourceTU

end Libunistring.LibUnictype.PrAlphabetic
