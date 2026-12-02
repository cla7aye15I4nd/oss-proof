import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.CategLl

open C99

c_tu_begin sourceTU "lib/unictype/categ_Ll.c"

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

c_global extern const uc_general_category_t UC_CATEGORY_Ll;

c_struct c2lean_anon_1 {
  int header[1];
  int level1[2];
  short level2[256];
  unsigned int level3[336];
};

c_global static const struct c2lean_anon_1 u_categ_Ll = { { 2 }, { 3 * (sizeof(int)) / (sizeof(short)) + 0, 3 * (sizeof(int)) / (sizeof(short)) + 128 }, {
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 16, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 32, -1, -1, -1, -1, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 48, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 64, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 80, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 96,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 112, -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 128, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 144, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 160, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 176, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 192,
    -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 208, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 224, -1,
    -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 240, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 256,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 272, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 288, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 304,
    -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 320, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1
  }, {
    0U, 0U, 0U, 134217726U, 0U, 2097152U, 2147483648U, 4286578687U,
    2863311530U, 1437248170U, 2863311701U, 3567954602U, 1310994729U, 3864079658U, 3042267712U, 2854857386U,
    2863311530U, 2482678442U, 4294945413U, 4294967295U, 4291821567U, 65535U, 0U, 0U,
    0U, 0U, 0U, 948568064U, 65536U, 4294963200U, 2867036159U, 422554282U,
    0U, 4294901760U, 4294967295U, 2863311530U, 2863310850U, 2863311530U, 2863322452U, 2863311530U,
    2863311530U, 43690U, 0U, 4294967295U, 511U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 4294901760U, 3892314111U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 1056964608U,
    0U, 0U, 0U, 0U, 1535U, 0U, 0U, 0U,
    4294967295U, 4095U, 0U, 4278188032U, 134217727U, 0U, 0U, 0U,
    2863311530U, 2863311530U, 2863311530U, 2863311530U, 3219827370U, 2863311530U, 2863311530U, 2863311530U,
    4129023U, 16711935U, 16711743U, 1073676543U, 16711935U, 1088356607U, 13566172U, 14418175U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    574464U, 839942144U, 17344U, 0U, 16U, 0U, 0U, 0U,
    0U, 4294901760U, 4294967295U, 265950562U, 2863311530U, 2863311530U, 2863311530U, 544794U,
    4294967295U, 8383U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 2863311530U, 10922U, 178956970U, 0U, 0U, 0U,
    0U, 2863377064U, 2863311530U, 2516495018U, 2864337066U, 2862645930U, 178955530U, 71303168U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 4294901760U, 134217727U, 4294902271U, 4294967295U, 4294967295U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    16253055U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 134217726U, 0U, 0U, 0U, 0U, 0U,
    0U, 4294967040U, 65535U, 0U, 0U, 0U, 4278190080U, 268435455U,
    0U, 0U, 0U, 0U, 4286578688U, 469499899U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 4294967295U, 524287U,
    0U, 0U, 0U, 4294901760U, 63U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 4294967295U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 4294967295U, 0U, 4160749568U, 1048575U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4227858432U, 1048575U, 4292853760U, 255U, 268435452U, 3955228672U, 65519U, 4294966272U,
    3221225487U, 16777215U, 4294705152U, 4095U, 4294967232U, 4227858432U, 1048575U, 4294950912U,
    255U, 268435452U, 4290772992U, 65535U, 4294966272U, 127U, 4160749564U, 4026531843U,
    266338303U, 4290772992U, 4161535U, 4294901760U, 65023U, 4294966272U, 3063U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294966271U, 4294967295U, 4294826750U, 2863377151U, 8323072U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 4294967292U, 15U, 0U, 0U, 0U, 0U, 0U
  } };

c_global const uc_general_category_t UC_CATEGORY_Ll = { UC_CATEGORY_MASK_Ll, 0, { .table = &u_categ_Ll } };

c_tu_end sourceTU

end Libunistring.LibUnictype.CategLl
