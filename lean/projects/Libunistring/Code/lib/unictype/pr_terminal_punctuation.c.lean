import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.PrTerminalPunctuation

open C99

c_tu_begin sourceTU "lib/unictype/pr_terminal_punctuation.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  _Bool (*test_fn)(ucs4_t);
} uc_property_t;

c_global extern const uc_property_t UC_PROPERTY_TERMINAL_PUNCTUATION;

c_pp "extern _Bool uc_is_property_terminal_punctuation(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_property_terminal_punctuation(ucs4_t uc);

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
  unsigned int level3[624];
};

c_global static const struct c2lean_anon_1 u_property_terminal_punctuation = { { 2 }, { 3 * (sizeof(int)) / (sizeof(short)) + 0, 3 * (sizeof(int)) / (sizeof(short)) + 128 }, {
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 16, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 32, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 48, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 64, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 80,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 96, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 112, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 128, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 144, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 160, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 176, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 192, -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 208, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 224,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 240, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 256, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 272, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 288, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 304, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 320,
    -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 336, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 352, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 368, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 384,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 400, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 416, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 432, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 448, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 464, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 480, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 496, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 512,
    -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 528, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 544, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 560, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 576,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 592, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 608, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1
  }, {
    0U, 2348830722U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 1073741824U, 128U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 512U, 0U, 8U, 0U,
    3892318208U, 0U, 0U, 0U, 0U, 0U, 1048576U, 0U,
    6143U, 0U, 0U, 0U, 0U, 0U, 0U, 50331648U,
    0U, 2143223808U, 1073741824U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 48U, 0U, 0U, 0U, 0U,
    0U, 0U, 201326592U, 0U, 0U, 0U, 0U, 0U,
    516352U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 3072U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 510U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 16384U, 0U, 0U, 0U, 14336U,
    0U, 6291456U, 0U, 0U, 0U, 0U, 74448896U, 0U,
    828U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 48U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 3840U, 0U, 0U,
    0U, 0U, 3959472128U, 3758096384U, 0U, 0U, 0U, 0U,
    0U, 4160749568U, 0U, 3221225472U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 805306384U, 896U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 234881024U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 268451840U, 1626114U, 3U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    6U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 3221225472U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    57344U, 0U, 0U, 0U, 0U, 0U, 0U, 16252928U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 12582912U, 0U, 0U, 49152U, 0U,
    0U, 32768U, 0U, 0U, 0U, 0U, 896U, 0U,
    0U, 0U, 3758096384U, 0U, 0U, 0U, 2147483648U, 196608U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 2048U,
    6553600U, 0U, 16187392U, 0U, 0U, 0U, 0U, 0U,
    2348830722U, 0U, 0U, 18U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 2147483648U, 0U, 65536U, 0U,
    0U, 0U, 8388608U, 0U, 0U, 0U, 0U, 0U,
    2147483648U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 12582912U, 0U, 0U, 0U, 0U, 4128768U,
    0U, 4227858432U, 0U, 0U, 503316480U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 65011712U, 0U, 960U, 0U, 0U, 0U,
    0U, 0U, 16256U, 0U, 0U, 3221225472U, 3U, 0U,
    0U, 0U, 14U, 0U, 0U, 0U, 3221233760U, 0U,
    0U, 520093696U, 0U, 0U, 0U, 512U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 3145728U, 0U,
    0U, 0U, 201340928U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 16776764U, 0U,
    0U, 0U, 6U, 0U, 0U, 0U, 0U, 0U,
    0U, 1879048192U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 80U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 12U, 0U, 402653184U, 6U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 14U, 131072U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 25165824U,
    0U, 0U, 24U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 2031616U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 49152U, 0U, 0U, 0U, 2097152U,
    0U, 58720256U, 16U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 49152U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 25165824U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 2147483648U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 1920U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U
  } };

c_fn _Bool uc_is_property_terminal_punctuation(ucs4_t uc) {
  return bitmap_lookup(&u_property_terminal_punctuation, uc);
}

c_global const uc_property_t UC_PROPERTY_TERMINAL_PUNCTUATION = { &uc_is_property_terminal_punctuation };

c_tu_end sourceTU

end Libunistring.LibUnictype.PrTerminalPunctuation
