import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.CategMn

open C99

c_tu_begin sourceTU "lib/unictype/categ_Mn.c"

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

c_global extern const uc_general_category_t UC_CATEGORY_Mn;

c_struct c2lean_anon_1 {
  int header[1];
  int level1[15];
  short level2[384];
  unsigned int level3[784];
};

c_global static const struct c2lean_anon_1 u_categ_Mn = { { 15 }, {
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
    0U, 0U, 0U, 0U, 248U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 4294836224U, 3221225471U, 950U, 0U,
    134152192U, 0U, 4294965248U, 65536U, 0U, 0U, 2680160256U, 15775U,
    131072U, 4294901760U, 2047U, 0U, 0U, 131008U, 0U, 537917440U,
    4223664128U, 16111U, 234881024U, 0U, 4286578688U, 0U, 4294966272U, 4294967291U,
    7U, 335544320U, 16654846U, 12U, 2U, 268435456U, 8222U, 1073741836U,
    6U, 268435456U, 145798U, 2293760U, 6U, 268435456U, 8638U, 4227858444U,
    2U, 2415919104U, 7872542U, 12U, 4U, 0U, 8193U, 0U,
    17U, 3489660928U, 6307265U, 12U, 2U, 2415919104U, 12352U, 12U,
    3U, 402653184U, 8222U, 12U, 2U, 0U, 6030336U, 0U,
    0U, 133300224U, 32640U, 0U, 0U, 535953408U, 32512U, 0U,
    50331648U, 44040192U, 0U, 2147352576U, 4278182111U, 536870911U, 64U, 0U,
    0U, 1727913984U, 3271557120U, 1966081U, 536879204U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 3758096384U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    1835008U, 786432U, 786432U, 786432U, 0U, 1068498944U, 537919040U, 0U,
    47104U, 0U, 0U, 0U, 96U, 512U, 0U, 0U,
    0U, 235143559U, 0U, 0U, 0U, 0U, 0U, 0U,
    159383552U, 0U, 2134900736U, 2683838437U, 0U, 3221159936U, 4294967295U, 131071U,
    15U, 399507456U, 4U, 1046528U, 3U, 15164U, 0U, 238400U,
    0U, 13627392U, 0U, 0U, 0U, 0U, 4294377472U, 51388925U,
    0U, 0U, 0U, 0U, 0U, 0U, 4294967295U, 4294967295U,
    0U, 0U, 0U, 0U, 0U, 0U, 536805376U, 131042U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 229376U,
    0U, 0U, 0U, 2147483648U, 0U, 0U, 0U, 4294967295U,
    0U, 15360U, 0U, 0U, 100663296U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 1072726016U, 3221225472U, 0U, 0U, 196608U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    2116U, 4192U, 0U, 0U, 0U, 0U, 48U, 2147745791U,
    0U, 16320U, 262016U, 0U, 7U, 868745216U, 0U, 32U,
    0U, 6716928U, 4104U, 268435456U, 0U, 3248291840U, 2U, 4206592U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 8480U,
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
    2U, 4278190080U, 127U, 2149122048U, 3U, 108527616U, 4U, 0U,
    7U, 2092928U, 0U, 524288U, 3U, 2143289344U, 40448U, 0U,
    0U, 1087602688U, 2U, 0U, 0U, 0U, 2147483648U, 2040U,
    3U, 402653184U, 1U, 2039744U, 0U, 4160749568U, 344065U, 6U,
    0U, 4278190080U, 1073741916U, 0U, 0U, 2247622656U, 13U, 0U,
    0U, 0U, 0U, 0U, 0U, 2956722176U, 805306369U, 0U,
    0U, 2818048000U, 1U, 0U, 0U, 12527616U, 0U, 0U,
    2684354560U, 4028U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 117407744U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 1476395008U, 8U, 0U, 0U, 0U, 217055232U, 1U,
    2046U, 2046296064U, 243138688U, 0U, 58719232U, 0U, 0U, 0U,
    0U, 0U, 0U, 93U, 0U, 0U, 0U, 0U,
    0U, 3212771328U, 0U, 0U, 4294705152U, 7208191U, 0U, 0U,
    0U, 3028156416U, 191U, 0U, 10682368U, 0U, 0U, 65536U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 1572864U,
    3U, 130023424U, 67108869U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 4194177U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    3221225472U, 58367U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 2031616U,
    0U, 8323072U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 32768U, 0U, 491520U, 0U, 0U, 16U,
    0U, 0U, 0U, 0U, 1610612736U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294918143U, 127U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 384U, 0U, 4160750464U, 4071U, 15360U, 0U, 0U,
    0U, 0U, 402653212U, 0U, 0U, 0U, 0U, 0U,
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

c_global const uc_general_category_t UC_CATEGORY_Mn = { UC_CATEGORY_MASK_Mn, 0, { .table = &u_categ_Mn } };

c_tu_end sourceTU

end Libunistring.LibUnictype.CategMn
