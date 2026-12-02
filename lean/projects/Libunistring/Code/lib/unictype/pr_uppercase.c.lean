import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.PrUppercase

open C99

c_tu_begin sourceTU "lib/unictype/pr_uppercase.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  _Bool (*test_fn)(ucs4_t);
} uc_property_t;

c_global extern const uc_property_t UC_PROPERTY_UPPERCASE;

c_pp "extern _Bool uc_is_property_uppercase(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_property_uppercase(ucs4_t uc);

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
  unsigned int level3[352];
};

c_global static const struct c2lean_anon_1 u_property_uppercase = { { 2 }, { 3 * (sizeof(int)) / (sizeof(short)) + 0, 3 * (sizeof(int)) / (sizeof(short)) + 128 }, {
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
    -1, -1, -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 192,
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
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 336, -1, -1, -1, -1, -1, -1, -1
  }, {
    0U, 0U, 134217726U, 0U, 0U, 0U, 2139095039U, 0U,
    1431655765U, 2857719125U, 1431655594U, 727012693U, 2983972566U, 296669909U, 1252697232U, 1439847765U,
    1431655765U, 1812288853U, 21882U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 2152005632U, 4294891328U, 4091U, 1427931136U, 3868218709U,
    4294967295U, 65535U, 0U, 1431655765U, 1431655425U, 1431655765U, 1431644843U, 1431655765U,
    1431655765U, 4294858069U, 8388607U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 4294967295U, 8383U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 4294967295U, 4294967295U, 4194303U,
    0U, 0U, 0U, 0U, 4294902272U, 3892314111U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    1431655765U, 1431655765U, 1431655765U, 1431655765U, 1075139925U, 1431655765U, 1431655765U, 1431655765U,
    1057029888U, 4278255360U, 2852142848U, 65280U, 0U, 251658240U, 251662080U, 251666176U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    1042757764U, 3222224208U, 32U, 65535U, 8U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 4290772992U, 65535U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 65535U, 0U, 3223710365U, 1431655765U, 1431655765U, 1431655765U, 272389U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 1431655765U, 5461U, 89478485U, 0U, 0U, 0U,
    0U, 1431590228U, 1431655765U, 1778406741U, 1430595669U, 1432321365U, 894786293U, 2097156U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 12288U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 134217726U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 255U, 0U, 0U, 0U, 4294901760U, 1048575U, 0U,
    0U, 0U, 0U, 4160684032U, 3667967U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 4294967295U, 524287U, 0U, 0U,
    0U, 0U, 4294901760U, 63U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 4294967295U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 4294967295U, 0U, 0U, 33554431U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    67108863U, 4293918720U, 16383U, 4294967040U, 3489660931U, 4185700U, 4294901760U, 1023U,
    534767536U, 2063597568U, 130143U, 4294963200U, 63U, 67108863U, 4293918720U, 16383U,
    4294967040U, 4026531843U, 4194303U, 4294901760U, 1023U, 4294967040U, 1U, 134217724U,
    4026531840U, 2097151U, 4290772992U, 32767U, 4294901760U, 511U, 1024U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 140545U, 1431590144U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 3U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 4294901760U, 4294902783U, 4294902783U, 1023U, 0U, 0U, 0U
  } };

c_fn _Bool uc_is_property_uppercase(ucs4_t uc) {
  return bitmap_lookup(&u_property_uppercase, uc);
}

c_global const uc_property_t UC_PROPERTY_UPPERCASE = { &uc_is_property_uppercase };

c_tu_end sourceTU

end Libunistring.LibUnictype.PrUppercase
