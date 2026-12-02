import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.PrGraphemeLink

open C99

c_tu_begin sourceTU "lib/unictype/pr_grapheme_link.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  _Bool (*test_fn)(ucs4_t);
} uc_property_t;

c_global extern const uc_property_t UC_PROPERTY_GRAPHEME_LINK;

c_pp "extern _Bool uc_is_property_grapheme_link(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_property_grapheme_link(ucs4_t uc);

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
  unsigned int level3[320];
};

c_global static const struct c2lean_anon_1 u_property_grapheme_link = { { 2 }, { 3 * (sizeof(int)) / (sizeof(short)) + 0, 3 * (sizeof(int)) / (sizeof(short)) + 128 }, {
    -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 16, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 32, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 48,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 64, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 80, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 96, -1, -1,
    -1, -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 112, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 128, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 144, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 160, -1, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 176, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 192, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 208, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 224, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 240, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 256, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 272, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 288,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 304, -1, -1, -1, -1, -1, -1, -1,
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
    0U, 0U, 8192U, 0U, 0U, 0U, 8192U, 0U,
    0U, 0U, 8192U, 0U, 0U, 0U, 8192U, 0U,
    0U, 0U, 8192U, 0U, 0U, 0U, 8192U, 0U,
    0U, 0U, 8192U, 0U, 0U, 0U, 8192U, 0U,
    0U, 402653184U, 8192U, 0U, 0U, 0U, 1024U, 0U,
    0U, 67108864U, 0U, 0U, 0U, 67108864U, 0U, 0U,
    0U, 0U, 0U, 0U, 16U, 0U, 0U, 0U,
    0U, 100663296U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    3145728U, 1048576U, 0U, 0U, 0U, 0U, 262144U, 0U,
    0U, 0U, 0U, 1U, 0U, 0U, 0U, 0U,
    0U, 0U, 16U, 0U, 0U, 3072U, 0U, 786432U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 2147483648U, 0U, 0U, 0U, 0U,
    64U, 4096U, 0U, 0U, 0U, 0U, 16U, 0U,
    0U, 0U, 524288U, 0U, 0U, 0U, 1U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 4194304U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 8192U,
    0U, 2147483648U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 64U, 2147549184U, 0U, 33554432U, 0U, 0U,
    0U, 1572864U, 0U, 0U, 0U, 0U, 1U, 0U,
    0U, 2097152U, 0U, 0U, 0U, 0U, 0U, 1024U,
    0U, 0U, 8192U, 0U, 0U, 0U, 114688U, 0U,
    0U, 0U, 4U, 0U, 0U, 0U, 4U, 0U,
    0U, 0U, 0U, 0U, 0U, 2147483648U, 0U, 0U,
    0U, 2147483648U, 0U, 0U, 0U, 4194304U, 0U, 0U,
    0U, 2048U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 33554432U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 1610612736U, 0U, 0U, 0U, 0U, 0U, 1U,
    0U, 1048576U, 128U, 0U, 33554432U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 2147483648U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 48U, 0U, 8388608U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 6U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 32768U, 0U, 0U, 0U, 0U, 0U, 0U
  } };

c_fn _Bool uc_is_property_grapheme_link(ucs4_t uc) {
  return bitmap_lookup(&u_property_grapheme_link, uc);
}

c_global const uc_property_t UC_PROPERTY_GRAPHEME_LINK = { &uc_is_property_grapheme_link };

c_tu_end sourceTU

end Libunistring.LibUnictype.PrGraphemeLink
