import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.CtypeAlnum

open C99

c_tu_begin sourceTU "lib/unictype/ctype_alnum.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_pp "extern _Bool uc_is_alnum(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_alnum(ucs4_t uc);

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
  unsigned int level3[1376];
};

c_global static const struct c2lean_anon_1 u_is_alnum = { { 4 }, { 5 * (sizeof(int)) / (sizeof(short)) + 0, 5 * (sizeof(int)) / (sizeof(short)) + 128, 5 * (sizeof(int)) / (sizeof(short)) + 256, 5 * (sizeof(int)) / (sizeof(short)) + 384 }, {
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
    -1, -1, -1, -1, -1, -1, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1040, -1,
    -1, -1, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1056, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1072, -1, -1, -1, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1088,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 1104, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1120, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1136, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1152, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1168, -1, -1, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1184,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 1200, -1, -1, -1, -1, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1216, -1, -1,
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
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1232, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1248, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1264,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1280, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1296,
    -1, -1, -1, -1, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1312, -1, -1,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1328, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1344, -1, -1, -1, -1, -1,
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
    5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 336, 5 + 512 * (sizeof(short)) / (sizeof(int)) + 1360, -1
  }, {
    0U, 67043328U, 134217726U, 134217726U, 0U, 69207040U, 4286578687U, 4286578687U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 262083U, 20511U,
    0U, 0U, 32U, 3168731136U, 4294956864U, 4294967291U, 4294967295U, 4290772991U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294966275U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294901759U, 58720255U, 4294967295U, 6655U, 0U, 4294901760U, 493567U,
    0U, 4294967295U, 2047U, 4294886399U, 4294967295U, 4294967295U, 3145727U, 2684338272U,
    4294770688U, 65535U, 4294959104U, 4294967295U, 4294967295U, 131135U, 4294967295U, 70256639U,
    71303167U, 272U, 33554431U, 4294903807U, 65279U, 4294967295U, 1023U, 0U,
    4294967280U, 603979775U, 4278255616U, 4294901699U, 4294549473U, 600178175U, 2952806400U, 268697539U,
    4294543328U, 57540095U, 1577058304U, 1900480U, 4294688736U, 602799615U, 65536U, 33619907U,
    4294549472U, 602799615U, 2952790016U, 196547U, 3594373096U, 67094296U, 65536U, 65472U,
    4294828000U, 603979263U, 922746880U, 65475U, 4294828001U, 602930687U, 1879048192U, 458691U,
    4294828016U, 671088639U, 2154840064U, 4227923907U, 4236247008U, 805044223U, 127U, 65472U,
    4294967294U, 134184959U, 67076031U, 0U, 4294965206U, 537788335U, 4093575263U, 0U,
    1U, 1023U, 4294967039U, 8191U, 7936U, 0U, 0U, 0U,
    4294967295U, 2147485695U, 1010762751U, 4292984930U, 67059715U, 4294967295U, 4294910143U, 4160749567U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 1031749119U, 4294967295U, 4294917631U, 2134769663U, 4286578493U, 4294967295U,
    4282253311U, 4294967295U, 134217727U, 0U, 65535U, 4294967295U, 4294967295U, 1061158911U,
    4294967294U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294942719U, 134217726U, 4294967295U, 4294967295U, 33540095U,
    2147745791U, 262143U, 262143U, 122879U, 4294967295U, 1048575U, 276824064U, 1023U,
    67043328U, 4294967295U, 4294967295U, 33554431U, 4294967199U, 4294903295U, 4294967295U, 4194303U,
    2147483647U, 0U, 4294967232U, 2047999U, 4294967295U, 4294905855U, 67044351U, 0U,
    8388607U, 4294967295U, 2097151U, 0U, 67044351U, 128U, 0U, 0U,
    4294967264U, 1048575U, 67051488U, 0U, 4294967288U, 4294950913U, 4294967295U, 63U,
    4294967295U, 15U, 4294960127U, 1073741823U, 4294903807U, 3892314111U, 0U, 74440192U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    1061158911U, 4294967295U, 2868854591U, 1073741823U, 4294967295U, 1608515583U, 265232348U, 534519807U,
    0U, 0U, 0U, 2147614720U, 4294934528U, 0U, 0U, 0U,
    1043332228U, 4093624144U, 17376U, 4294967295U, 511U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 4026531840U, 4294967295U, 4294967295U, 1023U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 817183U,
    4294967295U, 4294910143U, 4294967295U, 33023U, 8388607U, 2139062143U, 2139062143U, 0U,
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
    4294909951U, 4095U, 4294967295U, 2147516415U, 1073741823U, 4294967295U, 4294967295U, 65535U,
    4286578688U, 4294967292U, 4294967295U, 4294967295U, 4294965759U, 4294967295U, 1073741823U, 4294836228U,
    4294965179U, 7U, 4294967295U, 1048575U, 4294967292U, 1048575U, 67043328U, 1761345536U,
    4294967295U, 4294901823U, 127U, 536870911U, 4294967280U, 524287U, 67076096U, 2147483615U,
    4294967295U, 511U, 67047415U, 3296722943U, 4294967295U, 1046675455U, 939524101U, 1837055U,
    8289918U, 4294934399U, 4160749567U, 4294915071U, 4294967295U, 4294967295U, 4294967295U, 67043335U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294901775U, 4294965375U, 268435455U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294918143U, 4294967295U, 4294967295U, 67108863U, 0U,
    2700607615U, 1602223615U, 4294967259U, 4294967295U, 4294967295U, 262143U, 4294443008U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 1073741823U, 4294901760U, 4294967295U, 4294770687U, 4294967295U, 255U, 268369920U,
    0U, 0U, 0U, 4292804608U, 4294967295U, 4294967295U, 4294967295U, 536870911U,
    67043328U, 134217726U, 134217726U, 4294967232U, 4294967295U, 2147483647U, 486341884U, 0U,
    4294963199U, 3087007615U, 1073692671U, 0U, 4294967295U, 4294967295U, 4294967295U, 134217727U,
    0U, 0U, 4294967295U, 2097151U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 536870911U, 4294967295U, 131071U, 0U,
    4294967295U, 4294959104U, 4294903807U, 4194303U, 1073741823U, 4294967295U, 4128527U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 1073741823U, 4294902783U, 4279238655U, 268435455U,
    4294967295U, 4294902015U, 4294967295U, 4160684047U, 4290246655U, 469499899U, 4294967295U, 1048575U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 8388607U, 4194303U, 255U, 4294967231U, 4294836223U, 0U, 0U,
    4294966591U, 2445279231U, 4194303U, 8388607U, 2147483647U, 0U, 0U, 3670015U,
    4194303U, 67108863U, 67108863U, 0U, 4294967295U, 3238002687U, 0U, 0U,
    4277075969U, 4194303U, 0U, 536870911U, 536870911U, 0U, 4294967039U, 31U,
    4294967295U, 4194303U, 4194303U, 524287U, 262143U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 511U, 0U, 4294967295U, 524287U, 4294967295U, 524287U,
    4294967295U, 67043343U, 4294967295U, 4294934591U, 63U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 4294967295U, 197631U, 4261413116U, 32767U,
    536870911U, 4294901888U, 63U, 4294901760U, 3U, 4294901760U, 31U, 8388607U,
    4294967288U, 16777215U, 0U, 2555840U, 4294967288U, 65535U, 4294901760U, 67043839U,
    4294967288U, 4290773119U, 4294901904U, 4718591U, 4294967288U, 524287U, 402587678U, 0U,
    4294705151U, 2147487743U, 1U, 0U, 3221208447U, 4294902271U, 2147483647U, 67043328U,
    4294549472U, 602799615U, 3758161920U, 3U, 4294921215U, 12582911U, 655360U, 0U,
    4294967295U, 2097151U, 2214528896U, 3U, 4294967295U, 65535U, 67043504U, 0U,
    0U, 0U, 0U, 0U, 4294967295U, 32767U, 251658240U, 0U,
    4294967295U, 65535U, 67043344U, 0U, 4294967295U, 16779263U, 4294902783U, 15U,
    134217727U, 67043328U, 127U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4095U, 0U, 0U, 0U, 4294967295U, 4294967295U, 2147484671U,
    4285526655U, 2147549183U, 67043330U, 0U, 0U, 4294966527U, 131071U, 10U,
    4294965249U, 67633151U, 4026597376U, 4294967295U, 536871935U, 4294901760U, 4294967295U, 33554431U,
    1024U, 0U, 0U, 0U, 0U, 0U, 4294967295U, 67043329U,
    4294966783U, 32767U, 67043329U, 4294705152U, 65535U, 0U, 0U, 0U,
    4294966143U, 131071U, 67043392U, 4294966719U, 16778239U, 4294902783U, 268435455U, 132095U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 524287U,
    4294836212U, 1048575U, 67043328U, 0U, 0U, 65536U, 0U, 0U,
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
    1073741823U, 67043328U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 33554431U, 2147483647U, 4294902783U, 4294967295U, 2147483647U, 4294902783U, 16383U,
    4294967295U, 65535U, 67043343U, 3774873592U, 65535U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 4294967295U, 67051519U, 0U, 0U, 0U, 0U,
    0U, 0U, 4294967295U, 4294967295U, 0U, 4194303999U, 1048575U, 0U,
    4294967295U, 4294967295U, 67583U, 0U, 4294443008U, 0U, 0U, 8126475U,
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
    4294967295U, 4294967295U, 4294967295U, 536807423U, 67043839U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 4290772992U, 67108863U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4292870143U, 4294967295U, 3758096383U, 3959414372U, 4294967279U, 4294967295U,
    3755993023U, 2080374783U, 4294835295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967167U, 4160749565U, 4160749567U,
    4292870143U, 4292870143U, 4294934527U, 4294934527U, 4294966783U, 4294966783U, 4294954999U, 4294967295U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 8323075U, 0U, 4294959104U, 4294967295U,
    0U, 4294901760U, 4294967295U, 16383U, 0U, 0U, 0U, 0U,
    4294967295U, 1065361407U, 17407U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 4294901760U, 16383U, 4294967295U, 67047423U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 4294901760U, 67047423U,
    0U, 0U, 0U, 0U, 0U, 0U, 4294901760U, 134168575U,
    0U, 0U, 0U, 0U, 0U, 0U, 2147483647U, 3223273399U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 2147446655U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 31U, 0U,
    4294967295U, 4294967295U, 67045391U, 0U, 0U, 0U, 0U, 0U,
    4294967279U, 184024726U, 2862017156U, 1593309078U, 268434431U, 268434414U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294901760U, 4294909951U, 4294902783U, 4294902783U, 2047U, 32U, 0U, 4294967232U,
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
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U
  } };

c_fn _Bool uc_is_alnum(ucs4_t uc) {
  return bitmap_lookup(&u_is_alnum, uc);
}

c_tu_end sourceTU

end Libunistring.LibUnictype.CtypeAlnum
