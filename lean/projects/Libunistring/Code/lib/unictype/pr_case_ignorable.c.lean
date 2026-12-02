import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.PrCaseIgnorable

open C99

c_tu_begin sourceTU "lib/unictype/pr_case_ignorable.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  _Bool (*test_fn)(ucs4_t);
} uc_property_t;

c_global extern const uc_property_t UC_PROPERTY_CASE_IGNORABLE;

c_pp "extern _Bool uc_is_property_case_ignorable(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_property_case_ignorable(ucs4_t uc);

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
  int level1[15];
  short level2[384];
  unsigned int level3[944];
};

c_global static const struct c2lean_anon_1 u_property_case_ignorable = { { 15 }, {
    16 * (sizeof(int)) / (sizeof(short)) + 0, 16 * (sizeof(int)) / (sizeof(short)) + 128, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, 16 * (sizeof(int)) / (sizeof(short)) + 256
  }, {
    16 + 384 * (sizeof(short)) / (sizeof(int)) + 0, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 16, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 32, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 48, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 64, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 80, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 96, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 112,
    16 + 384 * (sizeof(short)) / (sizeof(int)) + 128, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 144, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 160, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 176, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 192, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 208, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 224,
    16 + 384 * (sizeof(short)) / (sizeof(int)) + 240, -1, -1, -1, -1, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 256, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 272,
    16 + 384 * (sizeof(short)) / (sizeof(int)) + 288, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    16 + 384 * (sizeof(short)) / (sizeof(int)) + 304, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 320, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 336, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 352, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 368, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 384, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 400,
    16 + 384 * (sizeof(short)) / (sizeof(int)) + 416, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 432, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 448, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 464, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 480, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 496,
    16 + 384 * (sizeof(short)) / (sizeof(int)) + 512, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 528, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 544, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 560, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 576, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 592, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 608, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 624,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 640, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    16 + 384 * (sizeof(short)) / (sizeof(int)) + 656, -1, -1, -1, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 672, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 688, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 704,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 720,
    -1, -1, -1, -1, -1, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 736, -1,
    -1, -1, -1, -1, -1, -1, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 752,
    16 + 384 * (sizeof(short)) / (sizeof(int)) + 768, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 784, -1, -1, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 800, -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 816,
    16 + 384 * (sizeof(short)) / (sizeof(int)) + 832, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 848, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 864, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 880, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 896, -1, -1, -1,
    -1, 16 + 384 * (sizeof(short)) / (sizeof(int)) + 912, -1, -1, -1, -1, -1, -1,
    16 + 384 * (sizeof(short)) / (sizeof(int)) + 928, -1, -1, -1, -1, -1, -1, -1,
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
    0U, 67125376U, 1073741824U, 1U, 0U, 26255616U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 4294901760U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 70320127U, 176U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 1016U, 0U, 0U, 0U,
    0U, 0U, 2197815296U, 0U, 4294842368U, 3221225471U, 950U, 1048576U,
    402587711U, 0U, 4294965249U, 65536U, 0U, 0U, 3217031168U, 15871U,
    163840U, 4294901760U, 2047U, 0U, 0U, 131008U, 0U, 608172032U,
    4290772992U, 16383U, 234881024U, 0U, 4286775552U, 0U, 4294966784U, 4294967295U,
    7U, 335544320U, 16654846U, 131084U, 2U, 268435456U, 8222U, 1073741836U,
    6U, 268435456U, 145798U, 2293760U, 6U, 268435456U, 8638U, 4227858444U,
    2U, 2415919104U, 7872542U, 12U, 4U, 0U, 8193U, 0U,
    17U, 3489660928U, 6307265U, 12U, 2U, 2415919104U, 12352U, 12U,
    3U, 402653184U, 8222U, 12U, 2U, 0U, 6030336U, 0U,
    0U, 133300224U, 32704U, 0U, 0U, 535953408U, 32576U, 0U,
    50331648U, 44040192U, 0U, 2147352576U, 4278182111U, 536870911U, 64U, 0U,
    0U, 1727913984U, 3271557120U, 1966081U, 536879204U, 0U, 0U, 268435456U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 3758096384U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    1835008U, 786432U, 786432U, 786432U, 0U, 1068498944U, 546307648U, 0U,
    63488U, 0U, 8U, 0U, 96U, 512U, 0U, 0U,
    0U, 235143559U, 0U, 0U, 0U, 0U, 0U, 0U,
    159383552U, 0U, 2134900736U, 2683838437U, 0U, 4294901888U, 4294967295U, 131071U,
    15U, 399507456U, 4U, 1046528U, 3U, 15164U, 0U, 238400U,
    0U, 13627392U, 0U, 1056964608U, 0U, 0U, 4294377472U, 51388925U,
    0U, 4294963200U, 4294967295U, 16779263U, 4160749568U, 4294967295U, 4294967295U, 4294967295U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 2684354560U, 3758153731U, 1610670080U,
    50395136U, 31888U, 0U, 2147680223U, 4294934528U, 0U, 4294901760U, 131071U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 805306368U, 0U, 0U, 0U, 229376U,
    0U, 0U, 0U, 2147516416U, 0U, 0U, 0U, 4294967295U,
    0U, 32768U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    32U, 138296320U, 0U, 0U, 2113929216U, 0U, 0U, 1879048192U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    2097152U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 1056964608U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4096U, 0U, 0U, 3220668416U, 4026531840U, 0U, 0U, 196608U,
    4294967295U, 3U, 0U, 65536U, 1792U, 0U, 0U, 52297728U,
    2116U, 4192U, 0U, 0U, 0U, 0U, 48U, 2147745791U,
    0U, 16320U, 262016U, 0U, 7U, 868745216U, 32768U, 96U,
    0U, 6716928U, 4104U, 268500992U, 0U, 3248291840U, 536870914U, 5779456U,
    0U, 0U, 4160749568U, 3584U, 0U, 0U, 0U, 8480U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    1073741824U, 0U, 0U, 0U, 0U, 4294705152U, 7U, 0U,
    589823U, 65535U, 2359296U, 0U, 0U, 0U, 0U, 2147483648U,
    67125376U, 1073741824U, 1U, 65536U, 3221225472U, 0U, 0U, 234881032U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 536870912U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 1U,
    0U, 0U, 0U, 130023424U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 4294967231U, 4294836223U, 0U, 0U,
    61550U, 2264924160U, 0U, 0U, 0U, 0U, 0U, 96U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 240U, 16384U, 48640U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 6144U, 65056U, 4294901760U,
    0U, 0U, 131008U, 0U, 60U, 0U, 0U, 0U,
    2U, 4278190080U, 127U, 2149122048U, 3U, 645398528U, 8196U, 0U,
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
    0U, 3028156416U, 191U, 0U, 10682368U, 0U, 33554432U, 65536U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 1572864U,
    3U, 130023424U, 67108869U, 0U, 0U, 0U, 0U, 0U,
    0U, 4294901760U, 4194177U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    3221225472U, 58367U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 2031616U,
    0U, 8323072U, 15U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 7U, 6144U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 32768U, 0U, 4294934528U, 0U, 0U, 786459U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 1877934080U,
    0U, 0U, 0U, 0U, 1610612736U, 15U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294918143U, 127U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 384U, 0U, 4294443904U, 4071U, 15360U, 0U, 0U,
    0U, 0U, 402653212U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4169138175U, 4294967295U, 2105343U, 4160749584U, 65534U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 4294959104U, 4294967295U,
    4194303871U, 4294903771U, 4294967295U, 16383U, 32768U, 0U, 0U, 0U,
    0U, 1073676288U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 16384U, 0U, 61440U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 63488U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 49152U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 2149630024U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 8323072U, 0U,
    0U, 0U, 4080U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 4160749568U,
    2U, 4294967295U, 4294967295U, 4294967295U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 65535U
  } };

c_fn _Bool uc_is_property_case_ignorable(ucs4_t uc) {
  return bitmap_lookup(&u_property_case_ignorable, uc);
}

c_global const uc_property_t UC_PROPERTY_CASE_IGNORABLE = { &uc_is_property_case_ignorable };

c_tu_end sourceTU

end Libunistring.LibUnictype.PrCaseIgnorable
