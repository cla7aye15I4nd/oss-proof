import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.CategM

open C99

c_tu_begin sourceTU "lib/unictype/categ_M.c"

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

c_global extern const uc_general_category_t UC_CATEGORY_M;

c_struct c2lean_anon_1 {
  int header[1];
  int level1[15];
  short level2[384];
  unsigned int level3[784];
};

c_global static const struct c2lean_anon_1 u_categ_M = { { 15 }, {
    16 * (sizeof(int)) / (sizeof(short)) + 0, 16 * (sizeof(int)) / (sizeof(short)) + 128, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, 16 * (sizeof(int)) / (sizeof(short)) + 256
  }, {
    -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 0, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 16, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 32, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 48, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 64, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 80, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 96,
    16 + 384 * (sizeof(short)) / (sizeof(int)) + 112, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 128, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 144, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 160, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 176, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 192, -1,
    16 + 384 * (sizeof(short)) / (sizeof(int)) + 208, -1, -1, -1, -1, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 224, -1,
    16 + 384 * (sizeof(short)) / (sizeof(int)) + 240, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 256, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 272, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 288, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 304, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 320,
    16 + 384 * (sizeof(short)) / (sizeof(int)) + 336, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 352, -1, -1, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 368, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 384, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 400,
    16 + 384 * (sizeof(short)) / (sizeof(int)) + 416, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 432, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 448, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 464, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 480, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 496, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 512, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 528,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 544, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    16 + 384 * (sizeof(short)) / (sizeof(int)) + 560, -1, -1, -1, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 576, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 592,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 608, -1,
    -1, -1, -1, -1, -1, -1, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 624,
    16 + 384 * (sizeof(short)) / (sizeof(int)) + 640, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 656, -1, -1, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 672, -1, -1,
    16 + 384 * (sizeof(short)) / (sizeof(int)) + 688, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 704, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 720, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 736, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 752, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    16 + 384 * (sizeof(short)) / (sizeof(int)) + 768, -1, -1, -1, -1, -1, -1, -1,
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
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 65535U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 1016U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 4294836224U, 3221225471U, 950U, 0U,
    134152192U, 0U, 4294965248U, 65536U, 0U, 0U, 2680160256U, 15775U,
    131072U, 4294901760U, 2047U, 0U, 0U, 131008U, 0U, 537917440U,
    4223664128U, 16111U, 234881024U, 0U, 4286578688U, 0U, 4294966272U, 4294967291U,
    15U, 3690987520U, 16711679U, 12U, 14U, 3489660928U, 8403359U, 1073741836U,
    14U, 3489660928U, 145799U, 2293760U, 14U, 3489660928U, 15295U, 4227858444U,
    14U, 3489660928U, 16267679U, 12U, 4U, 3221225472U, 8404423U, 0U,
    31U, 3489660928U, 6307295U, 12U, 14U, 3489660928U, 6307295U, 524300U,
    15U, 3623878656U, 8404447U, 12U, 14U, 0U, 4284449792U, 786432U,
    0U, 133300224U, 32640U, 0U, 0U, 535953408U, 32512U, 0U,
    50331648U, 3265265664U, 0U, 4294836224U, 4278182111U, 536870911U, 64U, 0U,
    0U, 2147481600U, 3284140032U, 1982365U, 1006682108U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 3758096384U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    3932160U, 1835008U, 786432U, 786432U, 0U, 4293918720U, 537919487U, 0U,
    47104U, 0U, 0U, 0U, 96U, 512U, 0U, 0U,
    0U, 268374015U, 0U, 0U, 0U, 0U, 0U, 0U,
    260046848U, 0U, 2145386496U, 2684354559U, 0U, 4294901760U, 4294967295U, 131071U,
    31U, 4293918720U, 31U, 1046528U, 7U, 16382U, 0U, 1048512U,
    0U, 16777200U, 0U, 0U, 0U, 0U, 4294377472U, 59777535U,
    0U, 0U, 0U, 0U, 0U, 0U, 4294967295U, 4294967295U,
    0U, 0U, 0U, 0U, 0U, 0U, 4294901760U, 131071U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 229376U,
    0U, 0U, 0U, 2147483648U, 0U, 0U, 0U, 4294967295U,
    0U, 64512U, 0U, 0U, 100663296U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 1073184768U, 3221225472U, 0U, 0U, 196608U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    2116U, 4344U, 0U, 0U, 3U, 4293918720U, 63U, 2147745791U,
    0U, 16320U, 1048448U, 0U, 15U, 4294443008U, 1U, 32U,
    0U, 8388096U, 12296U, 939524096U, 0U, 3248291840U, 2U, 6354944U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 14328U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    1073741824U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    65535U, 65535U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 536870912U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 1U,
    0U, 0U, 0U, 130023424U, 0U, 0U, 0U, 0U,
    61550U, 2264924160U, 0U, 0U, 0U, 0U, 0U, 96U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 240U, 0U, 15872U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 6144U, 63488U, 4294901760U,
    0U, 0U, 131008U, 0U, 60U, 0U, 0U, 0U,
    7U, 4278190080U, 127U, 2149122048U, 7U, 134152192U, 4U, 0U,
    7U, 2097024U, 96U, 524288U, 7U, 4294443008U, 56833U, 0U,
    0U, 1090514944U, 2U, 0U, 0U, 0U, 2147483648U, 2047U,
    15U, 3623878656U, 8403359U, 2039756U, 0U, 4278190080U, 391077U, 6U,
    0U, 4292870144U, 1073741951U, 0U, 0U, 4294901760U, 15U, 0U,
    0U, 0U, 0U, 0U, 0U, 4282351616U, 805306369U, 0U,
    0U, 4294901760U, 1U, 0U, 0U, 16775168U, 0U, 0U,
    3758096384U, 4095U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 134213632U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 2042560512U, 13U, 0U, 0U, 0U, 4244504576U, 17U,
    2046U, 2079850496U, 268304512U, 0U, 67107840U, 0U, 0U, 0U,
    0U, 0U, 0U, 255U, 0U, 0U, 0U, 0U,
    0U, 4286545920U, 0U, 0U, 4294705152U, 8388351U, 0U, 0U,
    0U, 3028156416U, 191U, 0U, 16481280U, 0U, 0U, 65536U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 7864320U,
    11U, 3354394624U, 67108871U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 4194177U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    3221225472U, 65535U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 2031616U,
    0U, 8323072U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 4294868992U, 4294967295U, 491775U, 0U, 0U, 196624U,
    0U, 0U, 0U, 0U, 1610612736U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294918143U, 127U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 384U, 0U, 4161266656U, 4071U, 15360U, 0U, 0U,
    0U, 0U, 2550595612U, 0U, 3U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4169138175U, 4294967295U, 2105343U, 4160749584U, 65534U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4194303871U, 2011U, 0U, 0U, 32768U, 0U, 0U, 0U,
    0U, 8323072U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 16384U, 0U, 61440U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 61440U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 49152U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 2146376U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 8323072U, 0U,
    0U, 0U, 2032U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 65535U
  } };

c_global const uc_general_category_t UC_CATEGORY_M = { UC_CATEGORY_MASK_M, 0, { .table = &u_categ_M } };

c_tu_end sourceTU

end Libunistring.LibUnictype.CategM
