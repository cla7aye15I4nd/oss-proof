import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.PrOtherAlphabetic

open C99

c_tu_begin sourceTU "lib/unictype/pr_other_alphabetic.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  _Bool (*test_fn)(ucs4_t);
} uc_property_t;

c_global extern const uc_property_t UC_PROPERTY_OTHER_ALPHABETIC;

c_pp "extern _Bool uc_is_property_other_alphabetic(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_property_other_alphabetic(ucs4_t uc);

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
  unsigned int level3[592];
};

c_global static const struct c2lean_anon_1 u_property_other_alphabetic = { { 2 }, { 3 * (sizeof(int)) / (sizeof(short)) + 0, 3 * (sizeof(int)) / (sizeof(short)) + 128 }, {
    -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 16, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 32, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 48, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 64, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 80, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 96,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 112, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 128, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 144, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 160, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 176, -1,
    -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 192, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 208, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 224, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 240, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 256, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 272, -1, -1,
    -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 288, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 304, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 320, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 336,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 352, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 368, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 384, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 400, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 416, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 432, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 448, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 464,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 480, -1, -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 496,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 512, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 528, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 544, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 560, -1, -1, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 576, -1, -1, -1, -1, -1, -1, -1
  }, {
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 32U, 65528U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 3221159936U, 950U, 0U,
    134152192U, 0U, 4278188032U, 65536U, 0U, 0U, 532676608U, 8606U,
    131072U, 4294901760U, 0U, 0U, 0U, 131008U, 0U, 0U,
    4173332480U, 7919U, 0U, 0U, 8388608U, 0U, 4293918720U, 4294902776U,
    15U, 3422552064U, 14737407U, 12U, 14U, 3221225472U, 8395167U, 12U,
    14U, 3221225472U, 137607U, 2293760U, 14U, 3221225472U, 7103U, 469762060U,
    14U, 3221225472U, 12589471U, 12U, 4U, 3221225472U, 8396231U, 0U,
    31U, 3221225472U, 6299103U, 12U, 14U, 3221225472U, 6299103U, 524300U,
    15U, 3221225472U, 8396255U, 12U, 14U, 0U, 4284448768U, 786432U,
    0U, 133300224U, 8192U, 0U, 0U, 468844544U, 8192U, 0U,
    0U, 0U, 0U, 4294836224U, 4278181903U, 536870911U, 0U, 0U,
    0U, 2038429696U, 3284140032U, 1982365U, 1006682108U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    786432U, 786432U, 786432U, 786432U, 0U, 4290772992U, 511U, 0U,
    0U, 0U, 0U, 0U, 96U, 512U, 0U, 0U,
    0U, 33492991U, 0U, 0U, 0U, 0U, 0U, 0U,
    260046848U, 0U, 2145386496U, 2097150U, 0U, 2147483648U, 28673U, 0U,
    31U, 4292870144U, 15U, 0U, 7U, 13310U, 0U, 262016U,
    0U, 8388592U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 4294443008U, 2097151U,
    0U, 0U, 0U, 0U, 0U, 4290772992U, 4294967295U, 1023U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 4294967295U,
    0U, 0U, 0U, 267386880U, 3221225472U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    2052U, 248U, 0U, 0U, 3U, 4293918720U, 47U, 2147483648U,
    0U, 1984U, 524160U, 0U, 15U, 4293918720U, 0U, 32U,
    0U, 8388096U, 12296U, 939524096U, 0U, 1100808192U, 0U, 2160640U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 2040U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    1073741824U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 130023424U, 0U, 0U, 0U, 0U,
    61550U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 240U, 0U, 512U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 6144U, 14336U, 497549312U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    7U, 4278190080U, 63U, 1572864U, 7U, 33488896U, 4U, 0U,
    7U, 524160U, 96U, 0U, 7U, 4294443008U, 49152U, 0U,
    0U, 1084223488U, 2U, 0U, 0U, 0U, 2147483648U, 511U,
    15U, 3221225472U, 8395167U, 12U, 0U, 4278190080U, 14245U, 0U,
    0U, 4292870144U, 59U, 0U, 0U, 4294901760U, 3U, 0U,
    0U, 0U, 0U, 0U, 0U, 2134867968U, 805306368U, 0U,
    0U, 2147418112U, 1U, 0U, 0U, 4192256U, 0U, 0U,
    3758096384U, 2047U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 33550336U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 431947776U, 5U, 0U, 0U, 0U, 4244504576U, 16U,
    2046U, 2078277632U, 268304384U, 0U, 16776192U, 0U, 0U, 0U,
    0U, 0U, 0U, 255U, 0U, 0U, 0U, 0U,
    0U, 2139062272U, 0U, 0U, 4294705152U, 8388351U, 0U, 0U,
    0U, 3028156416U, 139U, 0U, 8092672U, 0U, 0U, 65536U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 7864320U,
    11U, 3354394624U, 1U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    3221225472U, 32767U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 4294868992U, 4294967295U, 491775U, 0U, 0U, 196608U,
    0U, 0U, 0U, 0U, 1073741824U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4194303871U, 2011U, 0U, 0U, 32768U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 2146376U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 128U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 4294901760U, 4294902783U, 4294902783U, 1023U, 0U, 0U, 0U
  } };

c_fn _Bool uc_is_property_other_alphabetic(ucs4_t uc) {
  return bitmap_lookup(&u_property_other_alphabetic, uc);
}

c_global const uc_property_t UC_PROPERTY_OTHER_ALPHABETIC = { &uc_is_property_other_alphabetic };

c_tu_end sourceTU

end Libunistring.LibUnictype.PrOtherAlphabetic
