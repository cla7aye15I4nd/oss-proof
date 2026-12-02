import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.PrDiacritic

open C99

c_tu_begin sourceTU "lib/unictype/pr_diacritic.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  _Bool (*test_fn)(ucs4_t);
} uc_property_t;

c_global extern const uc_property_t UC_PROPERTY_DIACRITIC;

c_pp "extern _Bool uc_is_property_diacritic(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_property_diacritic(ucs4_t uc);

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
  unsigned int level3[816];
};

c_global static const struct c2lean_anon_1 u_property_diacritic = { { 2 }, { 3 * (sizeof(int)) / (sizeof(short)) + 0, 3 * (sizeof(int)) / (sizeof(short)) + 128 }, {
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 0, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 16, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 32, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 48, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 64, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 80, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 96, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 112,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 128, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 144, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 160, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 176, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 192, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 208, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 224,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 240, -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 256, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 272,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 288, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 304, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 320, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 336, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 352, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 368,
    -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 384, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 400, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 416, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 432, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 448,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 464, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 480, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 496, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 512, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 528, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 544, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 560, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 576,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 592, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 608, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 624, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 640, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 656,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 672,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 688,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 704, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 720, -1, -1, -1, -1, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 736,
    3 + 256 * (sizeof(short)) / (sizeof(int)) + 752, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 768, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 784, -1, 3 + 256 * (sizeof(short)) / (sizeof(int)) + 800, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1
  }, {
    0U, 0U, 1073741824U, 1U, 0U, 26247424U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 4294901760U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 3774840831U, 70254599U, 48U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 248U, 0U, 0U, 0U,
    0U, 0U, 50331648U, 0U, 4294842368U, 3221225471U, 950U, 0U,
    0U, 0U, 29882368U, 0U, 0U, 0U, 2147483648U, 7269U,
    0U, 4294901760U, 2047U, 0U, 0U, 131008U, 0U, 4192256U,
    50331648U, 0U, 0U, 0U, 4278190080U, 0U, 1048064U, 2147483640U,
    0U, 268435456U, 1974272U, 131072U, 0U, 268435456U, 8192U, 0U,
    0U, 268435456U, 8192U, 0U, 0U, 268435456U, 8192U, 3758096384U,
    0U, 268435456U, 3678208U, 0U, 0U, 0U, 8192U, 0U,
    0U, 268435456U, 8192U, 0U, 0U, 268435456U, 8192U, 0U,
    0U, 402653184U, 8192U, 0U, 0U, 0U, 1024U, 0U,
    0U, 67108864U, 24448U, 0U, 0U, 67108864U, 7936U, 0U,
    50331648U, 3265265664U, 0U, 0U, 220U, 0U, 64U, 0U,
    0U, 109051904U, 0U, 15896U, 201375616U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 3758096384U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    3145728U, 1048576U, 0U, 0U, 0U, 0U, 537918976U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 234881024U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 2682257409U, 0U, 2147418112U, 4294938622U, 131071U,
    0U, 1048576U, 16U, 1046528U, 0U, 3072U, 0U, 786496U,
    0U, 12582912U, 0U, 1056964608U, 0U, 0U, 4294901760U, 59777535U,
    0U, 4294963200U, 4294967295U, 2047U, 4160749568U, 2147483647U, 65520U, 4292870144U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 2684354560U, 3758153731U, 1610670080U,
    0U, 0U, 0U, 0U, 32768U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 229376U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 32768U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 64512U, 0U, 0U, 503316480U, 0U, 0U, 268435456U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 2952822784U, 805306368U, 0U, 0U, 196608U,
    4294967295U, 3U, 0U, 0U, 1792U, 0U, 0U, 50462720U,
    64U, 4096U, 0U, 0U, 0U, 0U, 16U, 262143U,
    0U, 30720U, 524288U, 0U, 0U, 524288U, 1U, 32U,
    0U, 0U, 0U, 939524096U, 0U, 2147483648U, 7U, 4194304U,
    0U, 0U, 4160749568U, 3584U, 0U, 0U, 0U, 12288U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    1073741824U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 65535U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 1073741824U, 1U, 65536U, 3221225472U, 0U, 0U, 8U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 1U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 4294967231U, 134086655U, 0U, 0U,
    0U, 2264924160U, 0U, 0U, 0U, 0U, 0U, 96U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 252U, 16384U, 15872U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 63488U, 3875471360U,
    0U, 0U, 131008U, 0U, 60U, 0U, 0U, 0U,
    0U, 0U, 64U, 65536U, 0U, 100663296U, 0U, 0U,
    0U, 1572864U, 0U, 524288U, 0U, 0U, 7169U, 0U,
    0U, 6291456U, 0U, 0U, 0U, 0U, 0U, 1536U,
    0U, 402653184U, 8192U, 2039744U, 0U, 0U, 901120U, 6U,
    0U, 0U, 68U, 0U, 0U, 0U, 12U, 0U,
    0U, 0U, 0U, 0U, 0U, 2147483648U, 1U, 0U,
    0U, 2147483648U, 0U, 0U, 0U, 12582912U, 0U, 0U,
    0U, 2048U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 100663296U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 1610612736U, 8U, 0U, 0U, 0U, 0U, 1U,
    0U, 1048576U, 128U, 0U, 33554432U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 2147483648U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 52U, 0U, 8388608U, 0U, 33554432U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 67108870U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 4194176U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 32768U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 2031616U,
    0U, 8323072U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 6144U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 4294934528U, 0U, 0U, 196608U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 1877934080U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294918143U, 127U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 4161266560U, 4071U, 15360U, 0U, 0U,
    0U, 0U, 403111936U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 4294893568U, 4294967295U,
    0U, 4294901760U, 4294967295U, 16383U, 0U, 0U, 0U, 0U,
    0U, 8323072U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 16384U, 0U, 61440U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 49152U,
    0U, 0U, 0U, 0U, 0U, 0U, 8323072U, 0U,
    0U, 0U, 1904U, 0U, 0U, 0U, 0U, 0U
  } };

c_fn _Bool uc_is_property_diacritic(ucs4_t uc) {
  return bitmap_lookup(&u_property_diacritic, uc);
}

c_global const uc_property_t UC_PROPERTY_DIACRITIC = { &uc_is_property_diacritic };

c_tu_end sourceTU

end Libunistring.LibUnictype.PrDiacritic
