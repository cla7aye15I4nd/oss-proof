import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.PrNumeric

open C99

c_tu_begin sourceTU "lib/unictype/pr_numeric.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  _Bool (*test_fn)(ucs4_t);
} uc_property_t;

c_global extern const uc_property_t UC_PROPERTY_NUMERIC;

c_pp "extern _Bool uc_is_property_numeric(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_property_numeric(ucs4_t uc);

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
  int level1[3];
  short level2[384];
  unsigned int level3[864];
};

c_global static const struct c2lean_anon_1 u_property_numeric = { { 3 }, { 4 * (sizeof(int)) / (sizeof(short)) + 0, 4 * (sizeof(int)) / (sizeof(short)) + 128, 4 * (sizeof(int)) / (sizeof(short)) + 256 }, {
    4 + 384 * (sizeof(short)) / (sizeof(int)) + 0, -1, -1, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 16, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 32, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 48, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 64, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 80,
    4 + 384 * (sizeof(short)) / (sizeof(int)) + 96, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 112, -1, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 144, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 160, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 176, -1,
    4 + 384 * (sizeof(short)) / (sizeof(int)) + 192, -1, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 208, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 224, -1, -1, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 240, -1,
    4 + 384 * (sizeof(short)) / (sizeof(int)) + 256, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 272, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 288, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 304, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 320, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 336, -1, -1, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 352,
    4 + 384 * (sizeof(short)) / (sizeof(int)) + 368, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 384, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 400, -1, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 416, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 432, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 448, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 464,
    4 + 384 * (sizeof(short)) / (sizeof(int)) + 480, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 496, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 512, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 528, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 544, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 560, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 576, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 592,
    4 + 384 * (sizeof(short)) / (sizeof(int)) + 608, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 624, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 640, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 656, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    4 + 384 * (sizeof(short)) / (sizeof(int)) + 672, -1, -1, -1, -1, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 688, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 704, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 720,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 496, -1,
    -1, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 736, -1, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 752, -1, -1, -1, -1,
    4 + 384 * (sizeof(short)) / (sizeof(int)) + 768, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 496, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 784, -1, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 800, -1, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 816, -1,
    4 + 384 * (sizeof(short)) / (sizeof(int)) + 832, -1, -1, -1, -1, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 560, -1, -1,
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
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, 4 + 384 * (sizeof(short)) / (sizeof(int)) + 848, -1, -1, -1
  }, {
    0U, 67043328U, 0U, 0U, 0U, 1913389056U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 1023U, 0U, 0U, 0U, 67043328U,
    0U, 0U, 0U, 0U, 0U, 0U, 1023U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 65472U, 0U, 0U, 0U, 66125760U,
    0U, 0U, 0U, 65472U, 0U, 0U, 0U, 65472U,
    0U, 0U, 0U, 16580544U, 0U, 0U, 0U, 524224U,
    0U, 0U, 0U, 2130771904U, 0U, 0U, 0U, 65472U,
    0U, 0U, 2130706432U, 33554368U, 0U, 0U, 0U, 65472U,
    0U, 0U, 67043328U, 0U, 0U, 0U, 67043328U, 0U,
    0U, 1048575U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 1023U, 0U, 67043328U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 536870400U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 114688U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 67044351U,
    67043328U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 65472U, 0U, 0U, 0U, 134152192U, 0U,
    0U, 0U, 0U, 0U, 67044351U, 0U, 0U, 0U,
    0U, 0U, 67043328U, 0U, 0U, 67043328U, 0U, 0U,
    0U, 0U, 67044351U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 66125824U, 1023U, 0U, 0U, 0U,
    0U, 0U, 4294901760U, 4294967295U, 1007U, 0U, 0U, 0U,
    0U, 0U, 0U, 4294967295U, 268435455U, 0U, 0U, 4294966272U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 4290772992U, 1048575U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 536870912U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    128U, 117441534U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 3932160U, 0U, 0U, 0U,
    0U, 1023U, 4294901504U, 0U, 1023U, 4294836224U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 1023U, 0U, 0U, 0U, 0U, 0U, 65472U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 4128768U, 0U, 0U, 0U, 0U, 67043328U, 0U,
    1023U, 0U, 0U, 0U, 0U, 0U, 67043328U, 67043328U,
    0U, 0U, 67043328U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 67043328U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 17303552U, 0U, 262144U, 655360U, 536870912U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    67043328U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967168U, 1048575U, 4294967295U, 33554431U, 3072U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 268435454U,
    0U, 15U, 1026U, 0U, 0U, 0U, 4063232U, 0U,
    0U, 0U, 0U, 0U, 0U, 1023U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 4278190080U, 4261412864U, 0U, 65408U, 0U, 4160749568U,
    264241152U, 0U, 0U, 0U, 0U, 805306368U, 4294770687U, 4294967295U,
    0U, 0U, 511U, 1610612736U, 3758096384U, 0U, 0U, 63488U,
    0U, 0U, 4278190080U, 4278190080U, 0U, 65024U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 4227858432U,
    0U, 67043328U, 1023U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 2147483647U, 0U, 0U, 0U, 0U,
    3758096384U, 127U, 1966080U, 0U, 0U, 0U, 4064U, 0U,
    0U, 0U, 4294705152U, 65535U, 0U, 0U, 0U, 67043328U,
    0U, 4290772992U, 0U, 0U, 0U, 0U, 67043328U, 2097150U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 67043328U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 67043328U, 0U, 0U, 0U, 67043328U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 67043328U, 0U, 0U, 0U, 4294902783U, 15U,
    0U, 268369920U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 524287U,
    0U, 0U, 67043328U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 67043328U,
    0U, 0U, 4294901760U, 8191U, 0U, 0U, 0U, 0U,
    0U, 0U, 67043328U, 0U, 0U, 1023U, 0U, 1023U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 67043328U, 0U, 0U, 0U, 2097151U, 0U,
    0U, 50331648U, 0U, 33554432U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 2112U, 0U, 0U, 0U, 0U, 0U, 0U,
    10240U, 0U, 0U, 0U, 33554432U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4292935679U, 0U, 0U, 0U, 0U,
    0U, 0U, 4294901760U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 127U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 67043328U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 1023U, 0U, 0U, 1023U, 0U,
    0U, 0U, 4227792896U, 3U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 67043328U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 8388607U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 7340032U,
    0U, 0U, 0U, 0U, 0U, 0U, 1048575U, 1048575U,
    0U, 0U, 0U, 33554431U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 4294950912U, 4294967295U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 1023U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 67043328U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 134086656U,
    0U, 0U, 0U, 0U, 0U, 0U, 65408U, 0U,
    0U, 0U, 67043328U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 4294836224U, 4294967295U, 2027519U, 0U, 0U,
    4294967294U, 1073725439U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    8191U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 65536U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U
  } };

c_fn _Bool uc_is_property_numeric(ucs4_t uc) {
  return bitmap_lookup(&u_property_numeric, uc);
}

c_global const uc_property_t UC_PROPERTY_NUMERIC = { &uc_is_property_numeric };

c_tu_end sourceTU

end Libunistring.LibUnictype.PrNumeric
