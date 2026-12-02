import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.CategCo

open C99

c_tu_begin sourceTU "lib/unictype/categ_Co.c"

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

c_global extern const uc_general_category_t UC_CATEGORY_Co;

c_struct c2lean_anon_1 {
  int header[1];
  int level1[17];
  short level2[256];
  unsigned int level3[48];
};

c_global static const struct c2lean_anon_1 u_categ_Co = { { 17 }, {
    18 * (sizeof(int)) / (sizeof(short)) + 0, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, 18 * (sizeof(int)) / (sizeof(short)) + 128,
    18 * (sizeof(int)) / (sizeof(short)) + 128
  }, {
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
    18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0,
    18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 16, -1, -1, -1,
    18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0,
    18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0,
    18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0,
    18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0,
    18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0,
    18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0,
    18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0,
    18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0,
    18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0,
    18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0,
    18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0,
    18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0,
    18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0,
    18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0,
    18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0,
    18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 256 * (sizeof(short)) / (sizeof(int)) + 32
  }, {
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 1073741823U
  } };

c_global const uc_general_category_t UC_CATEGORY_Co = { UC_CATEGORY_MASK_Co, 0, { .table = &u_categ_Co } };

c_tu_end sourceTU

end Libunistring.LibUnictype.CategCo
