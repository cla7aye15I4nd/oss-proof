import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.PrEmojiPresentation

open C99

c_tu_begin sourceTU "lib/unictype/pr_emoji_presentation.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  _Bool (*test_fn)(ucs4_t);
} uc_property_t;

c_global extern const uc_property_t UC_PROPERTY_EMOJI_PRESENTATION;

c_pp "extern _Bool uc_is_property_emoji_presentation(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_property_emoji_presentation(ucs4_t uc);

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
  unsigned int level3[160];
};

c_global static const struct c2lean_anon_1 u_property_emoji_presentation = { { 2 }, { 3 * (sizeof(int)) / (sizeof(short)) + 0, 3 * (sizeof(int)) / (sizeof(short)) + 128 }, {
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 16, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 32, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 48, -1, -1,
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
    -1, -1, -1, -1, -1, -1, -1, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 64, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 80, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 96, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 112, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 128, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 144, -1, -1
  }, {
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    201326592U, 0U, 0U, 0U, 0U, 0U, 0U, 597504U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 1610612736U,
    3145728U, 0U, 1048320U, 2147483648U, 524288U, 1610615810U, 1065008U, 606864384U,
    3104U, 256U, 12079104U, 0U, 14680064U, 2147549184U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    402653184U, 0U, 2162688U, 0U, 0U, 0U, 0U, 0U,
    16U, 0U, 0U, 0U, 0U, 0U, 32768U, 0U,
    0U, 0U, 0U, 0U, 134103040U, 0U, 0U, 4294967232U,
    67108866U, 125599744U, 196608U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4290764801U, 4294967295U, 3758096383U, 1048575U, 4294967295U, 1017855U, 4279369727U,
    4294967295U, 2147483647U, 4294967293U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 2684354559U,
    4294967295U, 1073741823U, 4294932480U, 67109119U, 6291456U, 16U, 0U, 4160749568U,
    4294967295U, 4294967295U, 65535U, 0U, 4294967295U, 4294967295U, 4092006463U, 535828480U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 69631U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294963200U, 4160749567U, 4294967231U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    0U, 0U, 0U, 536805376U, 4294967295U, 4294967295U, 3221221759U, 134189055U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U
  } };

c_fn _Bool uc_is_property_emoji_presentation(ucs4_t uc) {
  return bitmap_lookup(&u_property_emoji_presentation, uc);
}

c_global const uc_property_t UC_PROPERTY_EMOJI_PRESENTATION = { &uc_is_property_emoji_presentation };

c_tu_end sourceTU

end Libunistring.LibUnictype.PrEmojiPresentation
