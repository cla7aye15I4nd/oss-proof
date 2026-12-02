import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.PrXidContinue

open C99

c_tu_begin sourceTU "lib/unictype/pr_xid_continue.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  _Bool (*test_fn)(ucs4_t);
} uc_property_t;

c_global extern const uc_property_t UC_PROPERTY_XID_CONTINUE;

c_pp "extern _Bool uc_is_property_xid_continue(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_property_xid_continue(ucs4_t uc);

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
  short level2[640];
  unsigned int level3[1408];
};

c_global static const struct c2lean_anon_1 u_property_xid_continue = { { 15 }, {
    16 * (sizeof(int)) / (sizeof(short)) + 0, 16 * (sizeof(int)) / (sizeof(short)) + 128, 16 * (sizeof(int)) / (sizeof(short)) + 256, 16 * (sizeof(int)) / (sizeof(short)) + 384, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, 16 * (sizeof(int)) / (sizeof(short)) + 512
  }, {
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 0, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 16, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 32, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 48, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 64, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 80, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 96, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 112,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 128, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 144, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 160, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 176, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 192, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 208, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 224, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 240,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 256, -1, -1, -1, -1, -1, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 272, -1,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 288, -1, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 320, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 336, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 352, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 368, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 384, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 400, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 416, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 432, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 448, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 464,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 480, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 496, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 512, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 528, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 544, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 560, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 576, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 592,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 608, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 624, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 640, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 656, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 672, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 688, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 704, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 720,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 736, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 752, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 768, -1, -1, -1, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 784,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 800, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 816, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 832, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 848, -1, -1, -1, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 864, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 880, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 896,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 912, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 928, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 944,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 960, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 976, -1, -1, -1, -1, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 992, -1,
    -1, -1, -1, -1, -1, -1, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 1008, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 1024,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 1040, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 1056, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 1072, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 1088, -1, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 1104, -1, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 1120,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 1136, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 1152, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 1168, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 1184, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 1200, -1, -1, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 1216,
    -1, -1, -1, -1, -1, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 1232, -1, -1,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 1248, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 1264, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 1280,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 1296, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 1312,
    -1, -1, -1, -1, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 1328, -1, -1,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 1344, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 1360, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 304, 16 + 640 * (sizeof(short)) / (sizeof(int)) + 1376, -1,
    16 + 640 * (sizeof(short)) / (sizeof(int)) + 1392, -1, -1, -1, -1, -1, -1, -1,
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
    0U, 67043328U, 2281701374U, 134217726U, 0U, 77595648U, 4286578687U, 4286578687U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 262083U, 20511U,
    4294967295U, 4294967295U, 4294967295U, 3101687807U, 4294956992U, 4294967291U, 4294967295U, 4290772991U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294966523U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294901759U, 58720255U, 4294967295U, 4294842879U, 3221225471U, 4294902710U, 493567U,
    134152192U, 4294967295U, 4294967295U, 4294951935U, 4294967295U, 4294967295U, 2683305983U, 2684354047U,
    4294901760U, 4294967295U, 4294961151U, 4294967295U, 4294967295U, 262143U, 4294967295U, 608174079U,
    4294967295U, 16383U, 268435455U, 4294903807U, 4286643967U, 4294967295U, 4294967295U, 4294967291U,
    4294967295U, 4294967295U, 4294967295U, 4294901711U, 4294549487U, 4089839103U, 2961209759U, 1342439375U,
    4294543342U, 3547201023U, 1577204103U, 4194240U, 4294688750U, 4092460543U, 80831U, 4261478351U,
    4294549486U, 4092460543U, 2969057695U, 196559U, 3594373100U, 3288319768U, 8469959U, 65472U,
    4294828031U, 4093640191U, 929054175U, 65487U, 4294828015U, 4092591615U, 1885355487U, 982991U,
    4294828031U, 4294967295U, 2163244511U, 4227923919U, 4236247022U, 805044223U, 4284449919U, 851904U,
    4294967294U, 134217727U, 67076095U, 0U, 4294965206U, 1073741743U, 4093607775U, 0U,
    50331649U, 3265266687U, 4294967039U, 4294844415U, 4278190047U, 536870911U, 64U, 0U,
    4294967295U, 4294967295U, 4294902783U, 4294967295U, 1073741823U, 4294967295U, 4294910143U, 4160749567U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 1031749119U, 4294967295U, 4294917631U, 2134769663U, 4286578493U, 4294967295U,
    4282253311U, 4294967295U, 3892314111U, 261632U, 65535U, 4294967295U, 4294967295U, 1061158911U,
    4294967294U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294942719U, 134217726U, 4294967295U, 4294967295U, 33540095U,
    2151677951U, 2097151U, 1048575U, 909311U, 4294967295U, 4294967295U, 814743551U, 1023U,
    67090432U, 4294967295U, 4294967295U, 33554431U, 4294967295U, 4294903807U, 4294967295U, 4194303U,
    2147483647U, 268374015U, 4294967232U, 2047999U, 4294967295U, 4294905855U, 134153215U, 0U,
    268435455U, 4294967295U, 2147483647U, 2684354559U, 67044351U, 3221160064U, 4294967295U, 131071U,
    4294967295U, 4294967295U, 67051519U, 1046528U, 4294967295U, 4294967295U, 4294967295U, 1048575U,
    4294967295U, 16777215U, 4294960127U, 1073741823U, 4294903807U, 3892314111U, 4294377472U, 134217727U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    1061158911U, 4294967295U, 2868854591U, 1073741823U, 4294967295U, 1608515583U, 265232348U, 534519807U,
    12288U, 2147483648U, 1048577U, 2147614720U, 4294934528U, 0U, 536805376U, 131042U,
    1060109444U, 4093640016U, 17376U, 4294967295U, 511U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 1046559U,
    4294967295U, 4294910143U, 4294967295U, 2147516671U, 8388607U, 2139062143U, 2139062143U, 4294967295U,
    224U, 524222462U, 4294967294U, 4294967295U, 3867148287U, 4294967294U, 4294967295U, 4294967295U,
    4294967264U, 4294901759U, 4294967295U, 4294967295U, 32767U, 4294967295U, 0U, 4294901760U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 8191U, 0U, 4294901760U, 1073741823U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294909951U, 4095U, 4294967295U, 3220242431U, 4294967295U, 4294967295U, 4294967295U, 262143U,
    4286578688U, 4294967292U, 4294967295U, 4294967295U, 4294965759U, 4294967295U, 1073741823U, 4294836228U,
    4294967295U, 4351U, 4294967295U, 1048575U, 4294967295U, 4294967295U, 67043391U, 3909091327U,
    4294967295U, 4294918143U, 1048575U, 536870911U, 4294967295U, 4294967295U, 67076097U, 2147483647U,
    4294967295U, 8388607U, 67059711U, 4236247039U, 4294967295U, 4294967295U, 939524103U, 8191999U,
    8289918U, 4294934399U, 4160749567U, 4294915071U, 4294967295U, 4294967295U, 4294967295U, 67057663U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294901775U, 4294965375U, 268435455U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294918143U, 4294967295U, 4294967295U, 67108863U, 0U,
    3774349439U, 1602223615U, 4294967259U, 4294967295U, 4294967295U, 262143U, 4294443008U, 4294967295U,
    4294967295U, 4294967295U, 1073741823U, 4294967280U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 1073741823U, 4294901760U, 4294967295U, 4294770687U, 4294967295U, 255U, 67043328U,
    65535U, 1638399U, 57344U, 2861170688U, 4294967295U, 4294967295U, 4294967295U, 536870911U,
    67043328U, 2281701374U, 134217726U, 4294967264U, 4294967295U, 2147483647U, 486341884U, 0U,
    4294963199U, 3087007615U, 1073692671U, 0U, 4294967295U, 4294967295U, 4294967295U, 134217727U,
    0U, 0U, 4294967295U, 2097151U, 0U, 0U, 0U, 536870912U,
    0U, 0U, 0U, 0U, 536870911U, 4294967295U, 131071U, 1U,
    4294967295U, 4294959104U, 4294903807U, 134217727U, 1073741823U, 4294967295U, 4128527U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 1073741823U, 4294902783U, 4279238655U, 268435455U,
    4294967295U, 4294902015U, 4294967295U, 4160684047U, 4290246655U, 469499899U, 4294967295U, 1048575U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 8388607U, 4194303U, 255U, 4294967231U, 4294836223U, 0U, 0U,
    4294966591U, 2445279231U, 4194303U, 8388607U, 2147483647U, 0U, 0U, 3670015U,
    4194303U, 67108863U, 67108863U, 0U, 4294967295U, 3238002687U, 0U, 0U,
    4277137519U, 2269118463U, 0U, 536870911U, 536870911U, 0U, 4294967039U, 127U,
    4294967295U, 4194303U, 4194303U, 524287U, 262143U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 511U, 0U, 4294967295U, 524287U, 4294967295U, 524287U,
    4294967295U, 67043583U, 4294967295U, 4294950463U, 63U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 4294967295U, 203775U, 4261476604U, 4294934527U,
    536870911U, 4294901888U, 131071U, 4294901760U, 63U, 4294901760U, 31U, 8388607U,
    4294967295U, 4294967295U, 127U, 2151677888U, 4294967295U, 134217727U, 4294901764U, 67043839U,
    4294967295U, 4292870143U, 4294902000U, 5242879U, 4294967295U, 4294967295U, 402644511U, 0U,
    4294705151U, 3238002687U, 3U, 0U, 3221208447U, 4294902271U, 4294967295U, 67045375U,
    4294549487U, 4226678271U, 3766565279U, 2039759U, 4294921215U, 4290772991U, 1046437U, 6U,
    4294967295U, 4294967295U, 3288270847U, 3U, 4294967295U, 4294967295U, 67043519U, 0U,
    0U, 0U, 0U, 0U, 4294967295U, 4282384383U, 1056964609U, 0U,
    4294967295U, 4294967295U, 67043345U, 0U, 4294967295U, 33554431U, 4294902783U, 15U,
    3892314111U, 67047423U, 127U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 134217727U, 0U, 0U, 0U, 4294967295U, 4294967295U, 2147484671U,
    4285526655U, 4190109695U, 67043343U, 0U, 0U, 4294966527U, 4244635647U, 27U,
    4294967295U, 2147483647U, 4294901888U, 4294967295U, 603979775U, 4294901760U, 4294967295U, 33554431U,
    1024U, 0U, 0U, 255U, 0U, 0U, 4294967295U, 67043329U,
    4294966783U, 4286578687U, 67043329U, 4294705152U, 4294770687U, 8388351U, 0U, 0U,
    4294966143U, 3028287487U, 67043583U, 4294966719U, 33259519U, 4294902783U, 268435455U, 197631U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 8388607U,
    4294836223U, 3355443199U, 134152199U, 0U, 0U, 65536U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 67108863U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4292935679U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294901775U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 127U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 4294901760U, 4294967295U, 4294967295U, 131071U,
    4294967295U, 65535U, 4194303U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 134217727U,
    4294967295U, 4294967295U, 127U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 67108863U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 33554431U, 2147483647U, 4294902783U, 4294967295U, 2147483647U, 4294902783U, 2047999U,
    4294967295U, 8388607U, 67043343U, 3774873592U, 65535U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 4294967295U, 67051519U, 0U, 0U, 0U, 0U,
    0U, 0U, 4294967295U, 4294967295U, 0U, 4194303999U, 1048575U, 0U,
    4294967295U, 4294967295U, 4294936575U, 4294967295U, 4294934783U, 0U, 0U, 8323099U,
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
    4294967295U, 4294967295U, 4294967295U, 536807423U, 1677656575U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 67043328U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294918143U, 127U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 384U, 0U, 4161266656U, 4071U, 15360U, 0U, 0U,
    0U, 0U, 2550595612U, 0U, 3U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4292870143U, 4294967295U, 3758096383U, 3959414372U, 4294967279U, 4294967295U,
    3755993023U, 2080374783U, 4294835295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967167U, 4160749565U, 4160749567U,
    4292870143U, 4292870143U, 4294934527U, 4294934527U, 4294966783U, 4294966783U, 4294954999U, 4294967295U,
    4294967295U, 4169138175U, 4294967295U, 2105343U, 4160749584U, 65534U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 8323075U, 0U, 4294959104U, 4294967295U,
    4194303871U, 4294903771U, 4294967295U, 16383U, 32768U, 0U, 0U, 0U,
    4294967295U, 1073684479U, 17407U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 4294901760U, 32767U, 4294967295U, 67108863U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 4294901760U, 67108863U,
    0U, 0U, 0U, 0U, 0U, 0U, 4294901760U, 134217727U,
    0U, 0U, 0U, 0U, 0U, 0U, 2147483647U, 3225419775U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 2147446655U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 8323103U, 0U,
    4294967295U, 4294967295U, 67047423U, 0U, 0U, 0U, 0U, 0U,
    4294967279U, 184024726U, 2862017156U, 1593309078U, 268434431U, 268434414U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 67043328U,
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
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 65535U
  } };

c_fn _Bool uc_is_property_xid_continue(ucs4_t uc) {
  return bitmap_lookup(&u_property_xid_continue, uc);
}

c_global const uc_property_t UC_PROPERTY_XID_CONTINUE = { &uc_is_property_xid_continue };

c_tu_end sourceTU

end Libunistring.LibUnictype.PrXidContinue
