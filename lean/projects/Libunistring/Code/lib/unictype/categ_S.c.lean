import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.CategS

open C99

c_tu_begin sourceTU "lib/unictype/categ_S.c"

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

c_global extern const uc_general_category_t UC_CATEGORY_S;

c_struct c2lean_anon_1 {
  int header[1];
  int level1[2];
  short level2[256];
  unsigned int level3[912];
};

c_global static const struct c2lean_anon_1 u_categ_S = { { 2 }, { 3 * (sizeof(int)) / (sizeof(short)) + 0, 3 * (sizeof(int)) / (sizeof(short)) + 128 }, {
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 16, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 32, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 48, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 64, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 80, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 96, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 112,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 128, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 144, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 160, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 176, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 192, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 208,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 224, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 240, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 256, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 272, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 288, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 304, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 320, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 336,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 352, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 368, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 384, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 400, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 416, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 432, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 448, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 464, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 480, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 496,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 512, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 528, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 544, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 560, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 576,
    -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 592, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 608,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 624, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 640, -1,
    -1, -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 656, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 672,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 688, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 704, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 720, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 736, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 752, -1, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 768, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 784, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 800, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 816,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 832, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 848, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 736, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 864, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 880, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 896, -1, -1
  }, {
    0U, 1879050256U, 1073741824U, 1342177281U, 0U, 18076540U, 8388608U, 8388608U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 4294705212U, 4294946784U,
    0U, 0U, 0U, 2097152U, 48U, 0U, 0U, 4194304U,
    0U, 0U, 0U, 0U, 4U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 57344U, 0U, 0U, 0U,
    51648U, 0U, 0U, 0U, 0U, 0U, 1073741824U, 1610613248U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 3225419776U,
    0U, 0U, 0U, 0U, 256U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 202113024U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 131072U,
    0U, 0U, 0U, 65536U, 0U, 0U, 0U, 133693440U,
    0U, 0U, 0U, 2147483648U, 0U, 0U, 0U, 0U,
    0U, 0U, 32768U, 33554432U, 0U, 0U, 0U, 0U,
    0U, 2147483648U, 0U, 0U, 0U, 0U, 0U, 0U,
    4243062798U, 22020096U, 0U, 0U, 0U, 3221225472U, 31514559U, 0U,
    0U, 0U, 0U, 0U, 3221225472U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 67043328U, 0U, 0U, 0U,
    0U, 0U, 0U, 8192U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 134217728U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 1U, 0U, 0U, 0U, 3221225472U, 4294967295U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 535824382U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 2684354560U, 3758153731U, 1610670080U,
    0U, 0U, 262160U, 469762048U, 7168U, 4294967295U, 31U, 0U,
    3251635067U, 201343663U, 48159U, 0U, 4294904832U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294963455U, 4294965759U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 1023U, 2047U, 0U, 4026531840U, 4294967295U, 4294967295U, 1023U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 255U, 4293918720U, 4294967295U, 4294967199U, 4294901823U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4261412871U, 4294967295U, 4043309055U, 3489660927U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4291821567U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 2016U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 196608U, 0U, 4227858431U, 4294967295U, 4294967295U, 1048575U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4194303U, 4294901760U,
    786448U, 3233808385U, 0U, 0U, 402653184U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 4290969600U, 0U, 4294967295U, 32831U,
    2147483647U, 4294966272U, 65791U, 4294967295U, 4294966272U, 131071U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 4294967295U, 4294967295U,
    0U, 0U, 0U, 0U, 4294901760U, 4294967295U, 127U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    8388607U, 3U, 0U, 0U, 1536U, 0U, 0U, 0U,
    0U, 62918400U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 58720256U, 0U, 0U, 0U, 0U,
    0U, 0U, 134217728U, 3072U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 512U, 0U, 0U, 0U, 4294705152U, 524287U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 65535U, 0U, 196608U, 0U, 65280U, 4026531840U,
    0U, 0U, 0U, 628U, 0U, 0U, 0U, 0U,
    1879050256U, 1073741824U, 1342177281U, 0U, 0U, 0U, 0U, 805339007U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 4286578688U, 0U, 4261412864U, 536835071U, 1U, 4294901760U, 536870911U,
    0U, 0U, 0U, 25165824U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 256U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 49152U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 33424896U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 2147483648U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 4292870144U, 262143U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 4026531840U, 32U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 268435456U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 469827583U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4228907007U, 3760062463U, 1073741823U,
    0U, 0U, 4294901760U, 4294967295U, 4294967295U, 4294967295U, 15U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4194303U,
    4294967295U, 4294966911U, 4294967295U, 7199U, 4294963224U, 4294951935U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 1744306211U, 4294967295U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 8388607U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 134217730U, 134217728U,
    2097152U, 2097152U, 32768U, 32768U, 512U, 512U, 8U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    0U, 125829120U, 0U, 4292861952U, 111U, 0U, 0U, 0U,
    536870911U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 32768U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 2147483648U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 69632U, 0U, 0U,
    0U, 16384U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 196608U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294905855U, 4294967295U, 4294967295U, 1048575U, 4294868991U, 4294901758U, 4194303U,
    4294959104U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 32767U, 0U, 4294967232U,
    4294901767U, 268435455U, 197119U, 63U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4093640703U, 536813567U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 268435455U, 4294905855U,
    4294905855U, 4294967295U, 67043583U, 4294967295U, 4294902015U, 268386303U, 33488899U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 16777215U, 536821759U, 4294967295U, 4294967295U, 3221221759U, 134189055U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294443007U, 4294967295U, 4294967295U, 67174399U
  } };

c_global const uc_general_category_t UC_CATEGORY_S = { UC_CATEGORY_MASK_S, 0, { .table = &u_categ_S } };

c_tu_end sourceTU

end Libunistring.LibUnictype.CategS
