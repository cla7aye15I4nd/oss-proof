import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.PrLowercase

open C99

c_tu_begin sourceTU "lib/unictype/pr_lowercase.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  _Bool (*test_fn)(ucs4_t);
} uc_property_t;

c_global extern const uc_property_t UC_PROPERTY_LOWERCASE;

c_pp "extern _Bool uc_is_property_lowercase(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_property_lowercase(ucs4_t uc);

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
  int level1[2];
  short level2[256];
  unsigned int level3[384];
};

c_global static const struct c2lean_anon_1 u_property_lowercase = { { 2 }, { 3 * (sizeof(int)) / (sizeof(short)) + 0, 3 * (sizeof(int)) / (sizeof(short)) + 128 }, {
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 16, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 32, -1, -1, -1, -1, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 48, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 64, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 80, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 96,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 112, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 128, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 144, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 160, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 176, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 192, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 208,
    -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 224, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 240, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 256, -1,
    -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 272, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 288,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 304, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 320, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 336,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 352, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 368, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1
  }, {
    0U, 0U, 0U, 134217726U, 0U, 69207040U, 2147483648U, 4286578687U,
    2863311530U, 1437248170U, 2863311701U, 3567954602U, 1310994729U, 3864079658U, 3042267712U, 2854857386U,
    2863311530U, 2482678442U, 4294945413U, 4294967295U, 4291821567U, 33554431U, 3U, 31U,
    0U, 0U, 32U, 1015676928U, 65536U, 4294963200U, 2867036159U, 422554282U,
    0U, 4294901760U, 4294967295U, 2863311530U, 2863310850U, 2863311530U, 2863322452U, 2863311530U,
    2863311530U, 43690U, 16777216U, 4294967295U, 6655U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 4294901760U, 4160749567U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 1056964608U,
    0U, 0U, 0U, 0U, 1535U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 0U, 0U,
    2863311530U, 2863311530U, 2863311530U, 2863311530U, 3219827370U, 2863311530U, 2863311530U, 2863311530U,
    4129023U, 16711935U, 16711743U, 1073676543U, 16711935U, 1088356607U, 13566172U, 14418175U,
    0U, 0U, 0U, 2147614720U, 4294901760U, 0U, 0U, 0U,
    574464U, 839942144U, 17344U, 4294901760U, 16U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 4294901760U, 1023U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 4294901760U, 4294967295U, 1071256930U, 2863311530U, 2863311530U, 2863311530U, 544794U,
    4294967295U, 8383U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 2863311530U, 10922U, 984263338U, 0U, 0U, 0U,
    0U, 2863377064U, 2863311530U, 2516560554U, 2864337066U, 2862645930U, 178955530U, 123600896U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 4294901760U, 4160749567U, 4294902783U, 4294967295U, 4294967295U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    16253055U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 134217726U, 0U, 0U, 0U, 0U, 0U,
    0U, 4294967040U, 65535U, 0U, 0U, 0U, 4278190080U, 268435455U,
    0U, 0U, 0U, 0U, 4286578688U, 469499899U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 4294967225U, 4294836223U, 0U, 0U,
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
    4294966271U, 4294967295U, 4294826750U, 2863377151U, 8323072U, 0U, 4294959104U, 4294967295U,
    0U, 4294901760U, 4294967295U, 16383U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 4294967292U, 15U, 0U, 0U, 0U, 0U, 0U
  } };

c_fn _Bool uc_is_property_lowercase(ucs4_t uc) {
  return bitmap_lookup(&u_property_lowercase, uc);
}

c_global const uc_property_t UC_PROPERTY_LOWERCASE = { &uc_is_property_lowercase };

c_tu_end sourceTU

end Libunistring.LibUnictype.PrLowercase
