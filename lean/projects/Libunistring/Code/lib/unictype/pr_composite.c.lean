import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.PrComposite

open C99

c_tu_begin sourceTU "lib/unictype/pr_composite.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  _Bool (*test_fn)(ucs4_t);
} uc_property_t;

c_global extern const uc_property_t UC_PROPERTY_COMPOSITE;

c_pp "extern _Bool uc_is_property_composite(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_property_composite(ucs4_t uc);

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
  int level1[2];
  short level2[256];
  unsigned int level3[528];
};

c_global static const struct c2lean_anon_1 u_property_composite = { { 2 }, { 3 * (sizeof(int)) / (sizeof(short)) + 0, 3 * (sizeof(int)) / (sizeof(short)) + 128 }, {
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 16, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 32, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 48, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 64, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 80, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 96, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 112,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 128, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 144, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 160,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 176, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 192, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 208, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 224, -1, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 240, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 256, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 272, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 272,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 272, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 272, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 272, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 272, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 272, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 272, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 272, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 272,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 272, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 272, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 272, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 272, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 272, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 272, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 272, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 272,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 272, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 272, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 272, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 288, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 304, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 320, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 336,
    -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 352, -1, -1, -1, -1, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 368, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 384, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 400, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 416, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 432, -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 448, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 464, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 480, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 496, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 512, -1, -1, -1, -1, -1, -1
  }, {
    0U, 0U, 0U, 0U, 0U, 1879048192U, 1048510399U, 3195994047U,
    4294770687U, 4278058815U, 4294177785U, 2147483455U, 0U, 98307U, 3758096368U, 4282384335U,
    3489660927U, 1048512U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 16U, 0U, 120672U, 130048U, 1604608U, 0U,
    33583243U, 33554432U, 1888157696U, 12582912U, 0U, 0U, 4241424390U, 54525180U,
    0U, 0U, 0U, 0U, 128U, 0U, 0U, 0U,
    0U, 124U, 0U, 31457280U, 0U, 0U, 524293U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 1180160U, 4278190080U, 0U, 0U, 0U, 2952796160U, 0U,
    0U, 4718592U, 1308622848U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 805312768U, 0U, 1048576U, 0U, 7168U, 0U,
    0U, 0U, 256U, 0U, 0U, 0U, 3457U, 0U,
    0U, 0U, 7168U, 0U, 0U, 0U, 1946157056U, 0U,
    0U, 524288U, 0U, 0U, 0U, 524288U, 805306368U, 0U,
    0U, 0U, 277094408U, 65536512U, 537395202U, 33558660U, 0U, 0U,
    0U, 64U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    283968U, 671088640U, 11U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 268435455U, 4294967295U, 4294967295U, 67108863U,
    1061158911U, 4294967295U, 2868854591U, 357957631U, 4294967295U, 400556031U, 3888641502U, 366753783U,
    0U, 282591328U, 8389504U, 0U, 0U, 256U, 0U, 0U,
    4194923U, 134217735U, 4294901760U, 233704942U, 201327104U, 16384U, 57344U, 0U,
    4624U, 110672U, 658U, 53731333U, 819U, 61440U, 0U, 15375U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 4294966784U, 4294967295U, 4194303U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4096U, 0U, 0U, 7340032U, 0U, 0U, 268435456U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 1431654400U, 920322725U, 3222274048U, 1431654400U, 920322725U, 3348103168U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    2147483647U, 4294967295U, 4294901775U, 2147467264U, 0U, 4294836224U, 65535U, 2147483648U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 31U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    2700607615U, 1602223104U, 65499U, 0U, 0U, 0U, 0U, 268434432U,
    4294967295U, 4294967295U, 1073741823U, 4294967280U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 1073741823U, 4294901760U, 4294967295U, 4294770687U, 4294967295U, 255U, 536805376U,
    0U, 0U, 0U, 2860646400U, 0U, 0U, 0U, 534773760U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 512U, 16U,
    0U, 0U, 0U, 0U, 335544320U, 2048U, 0U, 0U,
    0U, 49152U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 6144U, 0U, 147496U, 0U, 416U, 0U,
    0U, 0U, 0U, 0U, 0U, 1476395008U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 201326592U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 16777216U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 510U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 1792U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 120U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 3221225472U, 31U, 0U, 4160749568U, 1U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294903807U, 26623U, 64512U, 7168U, 65536U, 0U, 0U, 0U,
    3U, 0U, 511U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U
  } };

c_fn _Bool uc_is_property_composite(ucs4_t uc) {
  return bitmap_lookup(&u_property_composite, uc);
}

c_global const uc_property_t UC_PROPERTY_COMPOSITE = { &uc_is_property_composite };

c_tu_end sourceTU

end Libunistring.LibUnictype.PrComposite
