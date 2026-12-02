import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.PrEmoji

open C99

c_tu_begin sourceTU "lib/unictype/pr_emoji.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  _Bool (*test_fn)(ucs4_t);
} uc_property_t;

c_global extern const uc_property_t UC_PROPERTY_EMOJI;

c_pp "extern _Bool uc_is_property_emoji(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_property_emoji(ucs4_t uc);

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
  unsigned int level3[240];
};

c_global static const struct c2lean_anon_1 u_property_emoji = { { 2 }, { 3 * (sizeof(int)) / (sizeof(short)) + 0, 3 * (sizeof(int)) / (sizeof(short)) + 128 }, {
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 0, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 16, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 32, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 48, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 64, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 80, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 96, -1, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 112, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 128, -1, -1, -1, -1, -1, -1,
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
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 144, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 160, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 176, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 192, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 208, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 224, -1, -1
  }, {
    0U, 67044360U, 0U, 0U, 0U, 16896U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 268435456U, 512U, 0U, 0U, 0U, 0U, 0U,
    0U, 33554436U, 0U, 0U, 66060288U, 1536U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    201326592U, 256U, 0U, 0U, 0U, 0U, 32768U, 118488576U,
    0U, 0U, 0U, 0U, 0U, 0U, 4U, 0U,
    0U, 0U, 0U, 0U, 0U, 4197376U, 1U, 2013265920U,
    556941343U, 117490765U, 2148531973U, 3355443561U, 452722688U, 1610812547U, 1753392U, 666830336U,
    542424868U, 1573122U, 12079248U, 24U, 14680064U, 2147549186U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 3145728U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    402653408U, 0U, 2162688U, 0U, 0U, 0U, 0U, 0U,
    0U, 536936448U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 41943040U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    16U, 0U, 0U, 0U, 0U, 0U, 32768U, 0U,
    0U, 0U, 0U, 3221422080U, 134103040U, 0U, 0U, 4294967232U,
    67108870U, 133988352U, 196608U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967283U, 4294967295U, 4294967295U, 3469737983U, 4294967295U, 4294967295U, 4290379775U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 3221225471U,
    4294967295U, 1073741823U, 4294934016U, 133791999U, 6372480U, 268828976U, 1879965724U, 4228415754U,
    4294967295U, 4294967295U, 65535U, 0U, 4294967295U, 4294967295U, 4092065855U, 536418879U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 69631U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294963200U, 4160749567U, 4294967231U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    0U, 0U, 0U, 536805376U, 4294967295U, 4294967295U, 3221221759U, 134189055U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U
  } };

c_fn _Bool uc_is_property_emoji(ucs4_t uc) {
  return bitmap_lookup(&u_property_emoji, uc);
}

c_global const uc_property_t UC_PROPERTY_EMOJI = { &uc_is_property_emoji };

c_tu_end sourceTU

end Libunistring.LibUnictype.PrEmoji
