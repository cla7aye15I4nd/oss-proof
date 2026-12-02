import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.CategN

open C99

c_tu_begin sourceTU "lib/unictype/categ_N.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  uint32_t bitmask : 31;
  unsigned int generic : 1;
  union {
    const void * table;
    _Bool (*lookup_fn)(ucs4_t, uint32_t);
  } lookup;
} uc_general_category_t;

c_enum {
  UC_CATEGORY_MASK_L = 31,
  UC_CATEGORY_MASK_LC = 7,
  UC_CATEGORY_MASK_Lu = 1,
  UC_CATEGORY_MASK_Ll = 2,
  UC_CATEGORY_MASK_Lt = 4,
  UC_CATEGORY_MASK_Lm = 8,
  UC_CATEGORY_MASK_Lo = 16,
  UC_CATEGORY_MASK_M = 224,
  UC_CATEGORY_MASK_Mn = 32,
  UC_CATEGORY_MASK_Mc = 64,
  UC_CATEGORY_MASK_Me = 128,
  UC_CATEGORY_MASK_N = 1792,
  UC_CATEGORY_MASK_Nd = 256,
  UC_CATEGORY_MASK_Nl = 512,
  UC_CATEGORY_MASK_No = 1024,
  UC_CATEGORY_MASK_P = 260096,
  UC_CATEGORY_MASK_Pc = 2048,
  UC_CATEGORY_MASK_Pd = 4096,
  UC_CATEGORY_MASK_Ps = 8192,
  UC_CATEGORY_MASK_Pe = 16384,
  UC_CATEGORY_MASK_Pi = 32768,
  UC_CATEGORY_MASK_Pf = 65536,
  UC_CATEGORY_MASK_Po = 131072,
  UC_CATEGORY_MASK_S = 3932160,
  UC_CATEGORY_MASK_Sm = 262144,
  UC_CATEGORY_MASK_Sc = 524288,
  UC_CATEGORY_MASK_Sk = 1048576,
  UC_CATEGORY_MASK_So = 2097152,
  UC_CATEGORY_MASK_Z = 29360128,
  UC_CATEGORY_MASK_Zs = 4194304,
  UC_CATEGORY_MASK_Zl = 8388608,
  UC_CATEGORY_MASK_Zp = 16777216,
  UC_CATEGORY_MASK_C = 1040187392,
  UC_CATEGORY_MASK_Cc = 33554432,
  UC_CATEGORY_MASK_Cf = 67108864,
  UC_CATEGORY_MASK_Cs = 134217728,
  UC_CATEGORY_MASK_Co = 268435456,
  UC_CATEGORY_MASK_Cn = 536870912
};

c_global extern const uc_general_category_t UC_CATEGORY_N;

c_struct c2lean_anon_1 {
  int header[1];
  int level1[2];
  short level2[256];
  unsigned int level3[800];
};

c_global static const struct c2lean_anon_1 u_categ_N = { { 2 }, { 3 * (sizeof(int)) / (sizeof(short)) + 0, 3 * (sizeof(int)) / (sizeof(short)) + 128 }, {
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 0, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 16, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 32, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 48, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 64, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 80,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 96, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 112, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 128, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 144, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 160, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 176, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 192, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 208, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 224, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 240, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 256, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 272, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 288, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 304, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 320, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 336,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 352, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 368, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 384, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 400, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 416, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 432, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 448,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 464, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 480, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 496, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 512, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 528, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 544, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 560, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 576,
    -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 592, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 608, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 624, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 640, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 656, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 672,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 480, -1,
    -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 688, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 704, -1, -1, -1, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 720, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 480, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 736, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 752, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 768, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 784, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 544, -1, -1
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
    0U, 0U, 4294901760U, 4294967295U, 999U, 0U, 0U, 0U,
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
    8191U, 0U, 0U, 0U, 0U, 0U, 0U, 0U
  } };

c_global const uc_general_category_t UC_CATEGORY_N = { UC_CATEGORY_MASK_N, 0, { .table = &u_categ_N } };

c_tu_end sourceTU

end Libunistring.LibUnictype.CategN
