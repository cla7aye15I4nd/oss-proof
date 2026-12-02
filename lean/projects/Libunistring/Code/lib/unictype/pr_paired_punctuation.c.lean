import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.PrPairedPunctuation

open C99

c_tu_begin sourceTU "lib/unictype/pr_paired_punctuation.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  _Bool (*test_fn)(ucs4_t);
} uc_property_t;

c_global extern const uc_property_t UC_PROPERTY_PAIRED_PUNCTUATION;

c_pp "extern _Bool uc_is_property_paired_punctuation(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_property_paired_punctuation(ucs4_t uc);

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
  int level1[1];
  short level2[128];
  unsigned int level3[128];
};

c_global static const struct c2lean_anon_1 u_property_paired_punctuation = { { 1 }, { 2 * (sizeof(int)) / (sizeof(short)) + 0 }, {
    2 + 128 * (sizeof(short)) / (sizeof(int)) + 0, -1, -1, -1, -1, -1, -1, 2 + 128 * (sizeof(short)) / (sizeof(int)) + 16,
    -1, -1, -1, 2 + 128 * (sizeof(short)) / (sizeof(int)) + 32, -1, -1, -1, -1,
    2 + 128 * (sizeof(short)) / (sizeof(int)) + 48, 2 + 128 * (sizeof(short)) / (sizeof(int)) + 64, -1, -1, -1, -1, -1, -1,
    2 + 128 * (sizeof(short)) / (sizeof(int)) + 80, -1, -1, -1, -1, -1, -1, -1,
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
    -1, -1, -1, -1, -1, -1, 2 + 128 * (sizeof(short)) / (sizeof(int)) + 96, 2 + 128 * (sizeof(short)) / (sizeof(int)) + 112
  }, {
    0U, 768U, 671088640U, 671088640U, 0U, 134219776U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 1006632960U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 402653184U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4278190080U, 100663296U, 96U, 1610612736U, 24576U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 1536U, 0U, 0U, 0U, 0U, 0U, 0U,
    4025745152U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 3221225472U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 4292870144U, 2113929247U, 0U, 0U, 0U, 0U, 0U,
    768U, 671088640U, 671088640U, 12U, 0U, 0U, 0U, 0U
  } };

c_fn _Bool uc_is_property_paired_punctuation(ucs4_t uc) {
  return bitmap_lookup(&u_property_paired_punctuation, uc);
}

c_global const uc_property_t UC_PROPERTY_PAIRED_PUNCTUATION = { &uc_is_property_paired_punctuation };

c_tu_end sourceTU

end Libunistring.LibUnictype.PrPairedPunctuation
