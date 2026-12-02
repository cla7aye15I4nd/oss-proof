import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.PrGraphemeExtend

open C99

c_tu_begin sourceTU "lib/unictype/pr_grapheme_extend.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_typedef struct {
  _Bool (*test_fn)(ucs4_t);
} uc_property_t;

c_global extern const uc_property_t UC_PROPERTY_GRAPHEME_EXTEND;

c_pp "extern _Bool uc_is_property_grapheme_extend(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_property_grapheme_extend(ucs4_t uc);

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
  unsigned int level3[784];
};

c_global static const struct c2lean_anon_1 u_property_grapheme_extend = { { 15 }, {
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
    0U, 0U, 0U, 0U, 1016U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 4294836224U, 3221225471U, 950U, 0U,
    134152192U, 0U, 4294965248U, 65536U, 0U, 0U, 2680160256U, 15775U,
    131072U, 4294901760U, 2047U, 0U, 0U, 131008U, 0U, 537917440U,
    4223664128U, 16111U, 234881024U, 0U, 4286578688U, 0U, 4294966272U, 4294967291U,
    7U, 335544320U, 16654846U, 12U, 2U, 1342177280U, 8396830U, 1073741836U,
    6U, 268435456U, 145798U, 2293760U, 6U, 268435456U, 8638U, 4227858444U,
    2U, 3489660928U, 16261150U, 12U, 4U, 1073741824U, 8396801U, 0U,
    17U, 3489660928U, 6307265U, 12U, 2U, 2415919104U, 6307269U, 12U,
    3U, 1476395008U, 8396830U, 12U, 2U, 0U, 2153546752U, 0U,
    0U, 133300224U, 32640U, 0U, 0U, 535953408U, 32512U, 0U,
    50331648U, 44040192U, 0U, 2147352576U, 4278182111U, 536870911U, 64U, 0U,
    0U, 1727913984U, 3271557120U, 1966081U, 536879204U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 3758096384U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    3932160U, 1835008U, 786432U, 786432U, 0U, 1068498944U, 537919040U, 0U,
    47104U, 0U, 0U, 0U, 96U, 512U, 0U, 0U,
    0U, 235143559U, 0U, 0U, 0U, 0U, 0U, 0U,
    159383552U, 0U, 2134900736U, 2683838437U, 0U, 4294901760U, 4294967295U, 131071U,
    15U, 1072693248U, 28U, 1046528U, 3U, 16188U, 0U, 1024832U,
    0U, 13627392U, 0U, 0U, 0U, 0U, 4294377472U, 51388925U,
    0U, 0U, 0U, 0U, 0U, 0U, 4294967295U, 4294967295U,
    4096U, 0U, 0U, 0U, 0U, 0U, 4294901760U, 131071U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 229376U,
    0U, 0U, 0U, 2147483648U, 0U, 0U, 0U, 4294967295U,
    0U, 64512U, 0U, 0U, 100663296U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 1073184768U, 3221225472U, 0U, 0U, 196608U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    2116U, 4192U, 0U, 0U, 0U, 0U, 48U, 2147745791U,
    0U, 16320U, 786304U, 0U, 7U, 868745216U, 1U, 32U,
    0U, 6716928U, 4104U, 268435456U, 0U, 3248291840U, 2U, 4206592U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 8480U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    1073741824U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    65535U, 65535U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 3221225472U, 0U, 0U, 0U,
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
    7U, 2092928U, 0U, 524288U, 3U, 2143289344U, 40449U, 0U,
    0U, 1089699840U, 2U, 0U, 0U, 0U, 2147483648U, 2040U,
    3U, 1476395008U, 8396801U, 2039744U, 0U, 4177526784U, 377765U, 6U,
    0U, 4278190080U, 1073741916U, 0U, 0U, 2784559104U, 13U, 0U,
    0U, 0U, 0U, 0U, 0U, 2956754944U, 805306369U, 0U,
    0U, 2818048000U, 1U, 0U, 0U, 16721920U, 0U, 0U,
    2684354560U, 4028U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 117407744U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 2013331456U, 8U, 0U, 0U, 0U, 217055232U, 1U,
    2046U, 2046296064U, 243138688U, 0U, 58719232U, 0U, 0U, 0U,
    0U, 0U, 0U, 93U, 0U, 0U, 0U, 0U,
    0U, 3212771328U, 0U, 0U, 4294705152U, 7208191U, 0U, 0U,
    0U, 3028156416U, 191U, 0U, 10682368U, 0U, 0U, 65536U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 1572864U,
    3U, 130023424U, 67108871U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 4194177U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    3221225472U, 58367U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 2031616U,
    0U, 8323072U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 32768U, 0U, 491520U, 0U, 0U, 196624U,
    0U, 0U, 0U, 0U, 1610612736U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294918143U, 127U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 384U, 0U, 4161266656U, 4071U, 15360U, 0U, 0U,
    0U, 0U, 2550595612U, 0U, 3U, 0U, 0U, 0U,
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
    0U, 4294967295U, 4294967295U, 4294967295U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 65535U
  } };

c_fn _Bool uc_is_property_grapheme_extend(ucs4_t uc) {
  return bitmap_lookup(&u_property_grapheme_extend, uc);
}

c_global const uc_property_t UC_PROPERTY_GRAPHEME_EXTEND = { &uc_is_property_grapheme_extend };

c_tu_end sourceTU

end Libunistring.LibUnictype.PrGraphemeExtend
