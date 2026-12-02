import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.CategNo

open C99

c_tu_begin sourceTU "lib/unictype/categ_No.c"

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

c_global extern const uc_general_category_t UC_CATEGORY_No;

c_struct c2lean_anon_1 {
  int header[1];
  int level1[2];
  short level2[256];
  unsigned int level3[512];
};

c_global static const struct c2lean_anon_1 u_categ_No = { { 2 }, { 3 * (sizeof(int)) / (sizeof(short)) + 0, 3 * (sizeof(int)) / (sizeof(short)) + 128 }, {
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 0, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 16, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 32, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 48, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 64,
    -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 80, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 96, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 112, -1, -1, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 128, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 144, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 160, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 176, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 192, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 208, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 224, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 240, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 256, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 272, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 288, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 304, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 320,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 336, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 352, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 368, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 384, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 400,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 416, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 432,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 448, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 464, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 480, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 496, -1, -1, -1, -1, -1, -1, -1
  }, {
    0U, 0U, 0U, 0U, 0U, 1913389056U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 66060288U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 16515072U, 0U, 0U, 0U, 458752U,
    0U, 0U, 0U, 2130706432U, 0U, 0U, 0U, 0U,
    0U, 0U, 2130706432U, 33488896U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 1047552U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 536870400U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 67043328U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 67108864U, 0U,
    0U, 0U, 0U, 66125824U, 1023U, 0U, 0U, 0U,
    0U, 0U, 4294901760U, 0U, 512U, 0U, 0U, 0U,
    0U, 0U, 0U, 4294967295U, 268435455U, 0U, 0U, 4294966272U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 4290772992U, 1048575U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 536870912U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 3932160U, 0U, 0U, 0U,
    0U, 1023U, 4294901504U, 0U, 1023U, 4294836224U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 4128768U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967168U, 1048575U, 0U, 31457280U, 3072U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 268435454U,
    0U, 15U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 4278190080U, 4261412864U, 0U, 65408U, 0U, 4160749568U,
    264241152U, 0U, 0U, 0U, 0U, 805306368U, 4294770687U, 4294967295U,
    0U, 0U, 511U, 1610612736U, 3758096384U, 0U, 0U, 63488U,
    0U, 0U, 4278190080U, 4278190080U, 0U, 65024U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 4227858432U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 2147483647U, 0U, 0U, 0U, 0U,
    3758096384U, 127U, 1966080U, 0U, 0U, 0U, 4064U, 0U,
    0U, 0U, 4294705152U, 63U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 2097150U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 201326592U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 523264U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 4227858432U, 8191U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 2097151U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 4160749568U, 3U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 8388607U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 1048575U, 1048575U,
    0U, 0U, 0U, 33554431U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 65408U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 4294836224U, 4294967295U, 2027519U, 0U, 0U,
    4294967294U, 1073725439U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    8191U, 0U, 0U, 0U, 0U, 0U, 0U, 0U
  } };

c_global const uc_general_category_t UC_CATEGORY_No = { UC_CATEGORY_MASK_No, 0, { .table = &u_categ_No } };

c_tu_end sourceTU

end Libunistring.LibUnictype.CategNo
