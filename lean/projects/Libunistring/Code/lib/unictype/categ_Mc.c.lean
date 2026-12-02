import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.CategMc

open C99

c_tu_begin sourceTU "lib/unictype/categ_Mc.c"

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

c_global extern const uc_general_category_t UC_CATEGORY_Mc;

c_struct c2lean_anon_1 {
  int header[1];
  int level1[2];
  short level2[256];
  unsigned int level3[384];
};

c_global static const struct c2lean_anon_1 u_categ_Mc = { { 2 }, { 3 * (sizeof(int)) / (sizeof(short)) + 0, 3 * (sizeof(int)) / (sizeof(short)) + 128 }, {
    -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 16, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 32, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 48,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 64, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 80, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 96, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 112, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 128, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 144, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 160, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 176, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 192, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 208, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 224, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 240, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 256, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 272, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 288, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 304,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 320, -1, -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 336,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 352, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 368, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1
  }, {
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    8U, 3355443200U, 56833U, 0U, 12U, 3221225472U, 8395137U, 0U,
    8U, 3221225472U, 1U, 0U, 8U, 3221225472U, 6657U, 0U,
    12U, 1073741824U, 8395137U, 0U, 0U, 3221225472U, 8396230U, 0U,
    14U, 0U, 30U, 0U, 12U, 1073741824U, 6294943U, 524288U,
    12U, 3221225472U, 8396225U, 0U, 12U, 0U, 4278419456U, 786432U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 3221225472U, 0U, 2147483648U, 0U, 0U, 0U, 0U,
    0U, 419567616U, 12582912U, 16284U, 469802904U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    2097152U, 1048576U, 0U, 0U, 0U, 3225419776U, 447U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 33230456U, 0U, 0U, 0U, 0U, 0U, 0U,
    100663296U, 0U, 10485760U, 516122U, 0U, 0U, 0U, 0U,
    16U, 3894411264U, 27U, 0U, 4U, 1218U, 0U, 810112U,
    0U, 3149808U, 0U, 0U, 0U, 0U, 0U, 8388610U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 49152U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 152U, 0U, 0U, 3U, 4293918720U, 15U, 0U,
    0U, 0U, 786432U, 0U, 8U, 3425697792U, 1U, 0U,
    0U, 1671168U, 8192U, 671088640U, 0U, 0U, 0U, 2148352U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 5848U,
    5U, 0U, 0U, 0U, 4U, 25624576U, 0U, 0U,
    0U, 4096U, 96U, 0U, 4U, 2151153664U, 16385U, 0U,
    0U, 2912256U, 0U, 0U, 0U, 0U, 0U, 7U,
    12U, 3221225472U, 8403358U, 12U, 0U, 117440512U, 47012U, 0U,
    0U, 14680064U, 35U, 0U, 0U, 2047279104U, 2U, 0U,
    0U, 0U, 0U, 0U, 0U, 1325629440U, 0U, 0U,
    0U, 1476853760U, 0U, 0U, 0U, 4247552U, 0U, 0U,
    1073741824U, 67U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 16805888U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 566165504U, 5U, 0U, 0U, 0U, 4027449344U, 16U,
    0U, 33554432U, 25165824U, 0U, 8388608U, 0U, 0U, 0U,
    0U, 0U, 0U, 162U, 0U, 0U, 0U, 0U,
    0U, 1073774592U, 0U, 0U, 0U, 1180160U, 0U, 0U,
    0U, 0U, 0U, 0U, 5798912U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 6291456U,
    8U, 3224371200U, 2U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 7168U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 4294836224U, 4294967295U, 255U, 0U, 0U, 196608U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 516192U, 0U, 0U, 0U, 0U,
    0U, 0U, 2147942400U, 0U, 3U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U
  } };

c_global const uc_general_category_t UC_CATEGORY_Mc = { UC_CATEGORY_MASK_Mc, 0, { .table = &u_categ_Mc } };

c_tu_end sourceTU

end Libunistring.LibUnictype.CategMc
