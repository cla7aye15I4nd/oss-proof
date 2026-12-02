import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.CategP

open C99

c_tu_begin sourceTU "lib/unictype/categ_P.c"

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

c_global extern const uc_general_category_t UC_CATEGORY_P;

c_struct c2lean_anon_1 {
  int header[1];
  int level1[2];
  short level2[256];
  unsigned int level3[832];
};

c_global static const struct c2lean_anon_1 u_categ_P = { { 2 }, { 3 * (sizeof(int)) / (sizeof(short)) + 0, 3 * (sizeof(int)) / (sizeof(short)) + 128 }, {
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 16, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 32, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 48, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 64, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 80, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 96, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 112,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 128, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 144, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 160, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 176, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 192, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 208, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 224, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 240, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 256, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 272, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 288, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 304, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 320,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 336, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 352, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 368, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 384, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 400, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 416, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 432,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 448, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 464, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 480, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 496, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 512, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 528, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 544,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 560, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 576, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 592, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 608, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 624, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 640, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 656, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 672,
    -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 688, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 704,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 720, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 736, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 752,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 768, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 784, -1, -1,
    -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 800, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 816, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1
  }, {
    0U, 2348873710U, 3087007745U, 671088640U, 0U, 2294286466U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 1073741824U, 128U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 4227858432U, 0U, 1536U, 1073741824U, 73U, 1572864U,
    3892327936U, 0U, 0U, 15360U, 0U, 0U, 1048576U, 0U,
    16383U, 0U, 0U, 0U, 0U, 0U, 0U, 58720256U,
    0U, 2147418112U, 1073741824U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 65584U, 0U, 0U, 0U, 536870912U,
    0U, 0U, 0U, 4194304U, 0U, 0U, 0U, 65536U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 8388608U, 16U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 1048576U,
    0U, 0U, 201359360U, 0U, 0U, 0U, 0U, 0U,
    1572848U, 1006632960U, 0U, 0U, 32U, 0U, 102694912U, 0U,
    0U, 0U, 64512U, 0U, 0U, 0U, 0U, 134217728U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 511U, 0U, 0U, 0U, 0U,
    1U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 16384U, 402653184U, 0U, 0U, 14336U,
    0U, 6291456U, 0U, 0U, 0U, 0U, 124780544U, 0U,
    2047U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 48U, 0U, 0U, 0U, 0U, 0U,
    3221225472U, 0U, 0U, 0U, 0U, 16255U, 0U, 0U,
    0U, 0U, 4227907584U, 3758096385U, 0U, 0U, 0U, 4026531840U,
    0U, 4160749568U, 0U, 3221225472U, 0U, 0U, 524543U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294901760U, 4294902015U, 2147221487U, 1610612736U, 24576U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    3840U, 1536U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 4194048U, 0U, 0U, 96U, 65472U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 33554424U, 0U, 251658240U, 805306368U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 3724541952U,
    0U, 0U, 0U, 65536U, 0U, 0U, 0U, 0U,
    4294967295U, 4294934527U, 1073545215U, 15U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294180622U, 536936448U, 0U, 0U, 0U, 1U, 0U, 134217728U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 3221225472U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    57344U, 0U, 0U, 1074266112U, 0U, 0U, 0U, 16515072U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 15728640U, 0U, 0U, 49152U, 385875968U,
    0U, 49152U, 2147483648U, 0U, 0U, 0U, 3221241854U, 0U,
    0U, 0U, 4026531840U, 0U, 0U, 0U, 3221225472U, 196608U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 2048U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 3221225472U, 0U, 0U, 0U, 0U, 0U, 0U,
    67043328U, 4294901760U, 4294443007U, 3339U, 0U, 0U, 0U, 0U,
    2348873710U, 3087007745U, 2818572288U, 63U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    7U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 2147483648U, 0U, 65536U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 32768U, 0U, 0U, 0U, 0U,
    0U, 0U, 8388608U, 0U, 0U, 0U, 0U, 0U,
    2147483648U, 2147483648U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 33488896U, 2147483648U, 0U, 0U, 0U, 8323072U,
    0U, 4261412864U, 0U, 0U, 503316480U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 16384U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 8192U, 65536U, 0U,
    0U, 0U, 65011712U, 0U, 960U, 0U, 0U, 0U,
    0U, 0U, 16256U, 0U, 0U, 3623878656U, 3U, 0U,
    0U, 0U, 15U, 3145728U, 0U, 0U, 3892322784U, 0U,
    0U, 1056964608U, 0U, 0U, 0U, 512U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 28311552U, 0U,
    0U, 0U, 738260992U, 0U, 0U, 0U, 64U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 16777214U, 0U,
    0U, 0U, 14U, 8191U, 0U, 33554432U, 0U, 0U,
    0U, 1879048192U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 134217728U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 112U, 0U, 0U, 0U, 0U, 4U,
    0U, 2147483648U, 127U, 0U, 3690987520U, 7U, 0U, 0U,
    1023U, 0U, 0U, 0U, 0U, 0U, 0U, 2U,
    0U, 0U, 62U, 196608U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 25165824U,
    0U, 0U, 65528U, 0U, 0U, 0U, 0U, 2147483648U,
    0U, 0U, 0U, 2031616U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 393216U,
    0U, 0U, 0U, 49152U, 0U, 0U, 0U, 2097152U,
    0U, 260046848U, 16U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 57344U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 125829120U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 4U,
    0U, 0U, 0U, 0U, 2147483648U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 3968U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 2147483648U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 3221225472U, 0U, 0U, 0U, 0U, 0U
  } };

c_global const uc_general_category_t UC_CATEGORY_P = { UC_CATEGORY_MASK_P, 0, { .table = &u_categ_P } };

c_tu_end sourceTU

end Libunistring.LibUnictype.CategP
