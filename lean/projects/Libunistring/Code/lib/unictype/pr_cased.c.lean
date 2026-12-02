import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.PrCased

open C99

c_tu_begin sourceTU "lib/unictype/pr_cased.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  _Bool (*test_fn)(ucs4_t);
} uc_property_t;

c_global extern const uc_property_t UC_PROPERTY_CASED;

c_pp "extern _Bool uc_is_property_cased(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_property_cased(ucs4_t uc);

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
  unsigned int level3[400];
};

c_global static const struct c2lean_anon_1 u_property_cased = { { 2 }, { 3 * (sizeof(int)) / (sizeof(short)) + 0, 3 * (sizeof(int)) / (sizeof(short)) + 128 }, {
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 16, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 32, -1, -1, -1, -1, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 48, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 64, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 80, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 96,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 112, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 128, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 144, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 160, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 176, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 192, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 208,
    -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 224, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 240, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 256, -1,
    -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 272, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 288,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 304, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 320, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 336,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 352, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 368, -1, -1, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 384, -1, -1, -1, -1, -1, -1, -1
  }, {
    0U, 0U, 134217726U, 134217726U, 0U, 69207040U, 4286578687U, 4286578687U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4160749567U, 4294967280U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4291821567U, 33554431U, 3U, 31U,
    0U, 0U, 32U, 3167682560U, 4294956864U, 4294967291U, 4294967295U, 4290772991U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294966275U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294901759U, 25165823U, 4294967295U, 6655U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 4294967295U, 4294910143U, 4160749567U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 4294967295U, 4294967295U, 1061158911U,
    0U, 0U, 0U, 0U, 4294903807U, 3892314111U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    1061158911U, 4294967295U, 2868854591U, 1073741823U, 4294967295U, 1608515583U, 265232348U, 534519807U,
    0U, 0U, 0U, 2147614720U, 4294901760U, 0U, 0U, 0U,
    1043332228U, 4062166352U, 17376U, 4294967295U, 24U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 4290772992U, 4294967295U, 1023U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 817183U,
    4294967295U, 8383U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 4294967295U, 16383U, 1073741823U, 0U, 0U, 0U,
    0U, 4294967292U, 4294967295U, 4294967295U, 4294932735U, 4294967295U, 1073741823U, 125698052U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 4294901760U, 4160749567U, 4294915071U, 4294967295U, 4294967295U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    16253055U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 134217726U, 134217726U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 65535U, 0U, 0U, 4294901760U, 4279238655U, 268435455U,
    0U, 0U, 0U, 4160684032U, 4290246655U, 469499899U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 4294967225U, 4294836223U, 0U, 0U,
    0U, 0U, 0U, 0U, 4294967295U, 524287U, 4294967295U, 524287U,
    0U, 0U, 4294901760U, 4294901823U, 63U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 4294967295U, 4294967295U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 4294967295U, 4294967295U, 0U, 4194303999U, 1048575U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4292870143U, 4294967295U, 3758096383U, 3959414372U, 4294967279U, 4294967295U,
    3755993023U, 2080374783U, 4294835295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967167U, 4160749565U, 4160749567U,
    4292870143U, 4292870143U, 4294934527U, 4294934527U, 4294966783U, 4294966783U, 4087U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294966271U, 4294967295U, 4294967295U, 4294967295U, 8323072U, 0U, 4294959104U, 4294967295U,
    0U, 4294901760U, 4294967295U, 16383U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 15U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 4294901760U, 4294902783U, 4294902783U, 1023U, 0U, 0U, 0U
  } };

c_fn _Bool uc_is_property_cased(ucs4_t uc) {
  return bitmap_lookup(&u_property_cased, uc);
}

c_global const uc_property_t UC_PROPERTY_CASED = { &uc_is_property_cased };

c_tu_end sourceTU

end Libunistring.LibUnictype.PrCased
