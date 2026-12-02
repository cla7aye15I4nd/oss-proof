import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.LibUnictype.CtypePunct

open C99

c_tu_begin sourceTU "lib/unictype/ctype_punct.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_typedef uint32_t ucs4_t;

c_pp "extern _Bool uc_is_punct(ucs4_t) __attribute__((const));"
c_proto extern _Bool uc_is_punct(ucs4_t uc);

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
  int level1[17];
  short level2[512];
  unsigned int level3[1216];
};

c_global static const struct c2lean_anon_1 u_is_punct = { { 17 }, {
    18 * (sizeof(int)) / (sizeof(short)) + 0, 18 * (sizeof(int)) / (sizeof(short)) + 128, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, 18 * (sizeof(int)) / (sizeof(short)) + 256, 18 * (sizeof(int)) / (sizeof(short)) + 384,
    18 * (sizeof(int)) / (sizeof(short)) + 384
  }, {
    18 + 512 * (sizeof(short)) / (sizeof(int)) + 0, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 16, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 32, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 48, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 64, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 80, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 96, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 112,
    18 + 512 * (sizeof(short)) / (sizeof(int)) + 128, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 144, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 160, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 176, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 192, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 208, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 224, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 240,
    18 + 512 * (sizeof(short)) / (sizeof(int)) + 256, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 288, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 304, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 320, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 336,
    18 + 512 * (sizeof(short)) / (sizeof(int)) + 352, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 368, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 384, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 400, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 416, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 432, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 448, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272,
    18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 464, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 480, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 496, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 512,
    18 + 512 * (sizeof(short)) / (sizeof(int)) + 528, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 544, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 560, -1, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 576, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 592, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 608, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 624,
    18 + 512 * (sizeof(short)) / (sizeof(int)) + 640, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 656, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 672, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 688, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 704, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 720, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 736, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 752,
    -1, -1, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 768, -1, -1, -1, -1, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 784,
    -1, -1, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 800, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    18 + 512 * (sizeof(short)) / (sizeof(int)) + 816, -1, -1, -1, -1, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 832, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 848, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 864,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 880, -1,
    -1, -1, -1, -1, -1, -1, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 896, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 912,
    18 + 512 * (sizeof(short)) / (sizeof(int)) + 928, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 944, -1, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 960, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 976, -1, -1,
    18 + 512 * (sizeof(short)) / (sizeof(int)) + 992, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 1008, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 1024, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 1040, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 1056, -1, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 1072, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 1088,
    18 + 512 * (sizeof(short)) / (sizeof(int)) + 1104, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 1120, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 1136, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 1152, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 1168, -1, -1,
    18 + 512 * (sizeof(short)) / (sizeof(int)) + 1184, -1, -1, -1, -1, -1, -1, -1,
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
    18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272,
    18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272,
    18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272,
    18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272,
    18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272,
    18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272,
    18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272,
    18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272,
    18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272,
    18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272,
    18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272,
    18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272,
    18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272,
    18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272,
    18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272,
    18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 272, 18 + 512 * (sizeof(short)) / (sizeof(int)) + 1200
  }, {
    0U, 4227923966U, 4160749569U, 2013265921U, 0U, 4225760255U, 8388608U, 8388608U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 4294705212U, 4294946784U,
    4294967295U, 4294967295U, 4294967263U, 1075904511U, 176U, 0U, 0U, 4194304U,
    0U, 0U, 0U, 0U, 1020U, 0U, 0U, 0U,
    0U, 0U, 4227858432U, 0U, 4294895104U, 4294967295U, 1023U, 1572864U,
    4294967295U, 0U, 4294965248U, 80896U, 0U, 0U, 4291821568U, 1610629023U,
    180223U, 4294901760U, 2047U, 0U, 0U, 131008U, 0U, 3822057472U,
    4223664128U, 2147434223U, 1308622848U, 0U, 4286775552U, 0U, 4294966272U, 4294967295U,
    15U, 3690987520U, 16711679U, 65596U, 14U, 3489660928U, 8403359U, 1878786060U,
    14U, 3489660928U, 145799U, 6488064U, 14U, 3489660928U, 15295U, 4228055052U,
    14U, 3489660928U, 16267679U, 16580620U, 4U, 3221225472U, 8404423U, 134152192U,
    31U, 3489660928U, 6307295U, 4286578700U, 30U, 3489660928U, 6307295U, 524300U,
    15U, 3623878656U, 2139143647U, 67043340U, 14U, 0U, 4284449792U, 1835008U,
    0U, 2147516416U, 201359424U, 0U, 0U, 535953408U, 32512U, 0U,
    4294967294U, 4294966272U, 0U, 4294836224U, 4278182143U, 3758096383U, 134209535U, 0U,
    0U, 2147481600U, 3284204544U, 1982365U, 4227907580U, 0U, 0U, 134217728U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 3758096384U, 536870911U, 67043328U, 0U, 0U, 0U,
    1U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 24576U, 402653184U, 0U, 0U, 14336U,
    3932160U, 8126464U, 786432U, 786432U, 0U, 4293918720U, 796917759U, 67043328U,
    65535U, 0U, 0U, 0U, 96U, 512U, 0U, 0U,
    0U, 268374015U, 49U, 0U, 0U, 0U, 3288334336U, 4294967295U,
    3481272320U, 0U, 2145386496U, 2684354559U, 0U, 4294918015U, 4294967295U, 131071U,
    31U, 4293918720U, 4227907615U, 4294967295U, 7U, 16382U, 0U, 4027580352U,
    0U, 4177526768U, 0U, 3221225472U, 0U, 0U, 4294902015U, 59777535U,
    0U, 0U, 0U, 0U, 0U, 0U, 4294967295U, 4294967295U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 2684354560U, 3758153731U, 1610670080U,
    4294965376U, 4294966527U, 2147483647U, 2146566111U, 32767U, 4294967295U, 4294901791U, 131071U,
    3251635067U, 201343151U, 4294949919U, 0U, 4294905344U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 1023U, 2047U, 4294967295U, 268435455U, 0U, 0U, 4294966272U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4291821567U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 4261644256U,
    0U, 0U, 0U, 2147549184U, 0U, 0U, 0U, 4294967295U,
    4294967295U, 4294934527U, 1073741823U, 15U, 4227858431U, 4294967295U, 4294967295U, 1048575U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4194303U, 4294901760U,
    4294967070U, 3770809345U, 0U, 0U, 503316480U, 1U, 0U, 134217728U,
    0U, 0U, 0U, 0U, 4294901760U, 0U, 4294967295U, 32831U,
    2147483647U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 4294967295U, 4294967295U,
    0U, 0U, 0U, 0U, 4294901760U, 4294967295U, 127U, 3221225472U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    57344U, 0U, 0U, 2147450880U, 3221225472U, 0U, 0U, 16711680U,
    8388607U, 3U, 0U, 0U, 1536U, 0U, 0U, 0U,
    2116U, 67051512U, 0U, 15728640U, 3U, 4293918720U, 49215U, 2533621759U,
    0U, 65472U, 2148532096U, 0U, 15U, 4294443008U, 3221241855U, 32U,
    0U, 8388096U, 4026544136U, 998244352U, 0U, 3248291840U, 3221225474U, 6551552U,
    0U, 0U, 134217728U, 3072U, 0U, 0U, 0U, 16376U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    1073741824U, 512U, 0U, 0U, 0U, 4294705152U, 524287U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 3221225472U, 65535U, 0U, 196608U, 0U, 65280U, 4026531840U,
    67108863U, 4294967295U, 4294443007U, 3967U, 0U, 0U, 0U, 2147483648U,
    4227923966U, 4160749569U, 4160749569U, 63U, 0U, 0U, 0U, 1040220031U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967175U, 4287627263U, 0U, 4292870144U, 536838143U, 1U, 4294901760U, 1073741823U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 268435455U,
    0U, 15U, 0U, 130023424U, 2147483648U, 0U, 65536U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 32768U, 0U, 0U, 0U, 0U,
    0U, 0U, 4286578688U, 4286578688U, 0U, 65408U, 0U, 4160749568U,
    2411724800U, 2147483648U, 0U, 0U, 0U, 805306368U, 4294770687U, 4294967295U,
    61550U, 2264924160U, 33489407U, 3758096384U, 3758096384U, 0U, 256U, 8386656U,
    0U, 4261412864U, 4278190080U, 4278190080U, 503316480U, 65024U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 4227858432U,
    0U, 240U, 0U, 32256U, 49152U, 0U, 0U, 0U,
    0U, 0U, 0U, 2147483647U, 0U, 14336U, 33553920U, 4294901760U,
    3758096384U, 127U, 67108800U, 0U, 1020U, 0U, 4064U, 0U,
    7U, 4278190080U, 4294721535U, 2149122111U, 7U, 4294901760U, 8199U, 0U,
    7U, 2097024U, 111U, 3670016U, 7U, 4294443008U, 3892379617U, 2097150U,
    0U, 2147479552U, 2U, 0U, 0U, 512U, 2147483648U, 2047U,
    15U, 3623878656U, 8403359U, 2039756U, 0U, 4278190080U, 28702629U, 6U,
    0U, 4292870144U, 1812002943U, 0U, 0U, 4294901760U, 79U, 0U,
    0U, 0U, 0U, 0U, 0U, 4282351616U, 822083583U, 0U,
    0U, 4294901760U, 15U, 8191U, 0U, 50329600U, 0U, 0U,
    3758096384U, 4227862527U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 268431360U, 0U, 0U, 0U, 0U, 0U, 523264U,
    0U, 2042560512U, 125U, 0U, 0U, 0U, 4244504576U, 21U,
    2046U, 4227334144U, 268304639U, 0U, 3758095360U, 7U, 0U, 0U,
    1023U, 0U, 0U, 255U, 0U, 0U, 0U, 2U,
    0U, 4286545920U, 4227858494U, 204799U, 4294705152U, 8388351U, 0U, 0U,
    0U, 3028156416U, 191U, 0U, 16481280U, 0U, 0U, 65536U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 33030144U,
    11U, 3354394624U, 67174399U, 0U, 0U, 0U, 4294967295U, 2147745791U,
    0U, 0U, 0U, 2031616U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 393216U,
    0U, 4294901760U, 4194177U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    3221225472U, 65535U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 49152U, 0U, 0U, 0U, 4128768U,
    0U, 4294901760U, 4160749616U, 3U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 57344U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 134217727U, 0U, 0U, 0U,
    0U, 0U, 4294868992U, 4294967295U, 491775U, 0U, 0U, 196628U,
    0U, 0U, 0U, 0U, 4026531840U, 15U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4194303U, 469762048U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4228907007U, 3760062463U, 1073741823U,
    4294967295U, 4294918143U, 4294901887U, 4294967295U, 4294967295U, 4294967295U, 15U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4194303U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294901823U, 4294967295U, 3U, 0U, 1048575U, 1048575U,
    4294967295U, 4294967295U, 8388607U, 33554431U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 134217730U, 134217728U,
    2097152U, 2097152U, 32768U, 32768U, 512U, 512U, 8U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4160753663U, 65534U, 0U, 0U,
    536870911U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4194303871U, 2011U, 0U, 0U, 32768U, 0U, 0U, 0U,
    0U, 8323072U, 32768U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 16384U, 0U, 2147545088U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 61440U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 2147532800U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 2146376U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 8388480U, 0U,
    0U, 0U, 3221227504U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 4294836224U, 4294967295U, 2097151U, 0U, 0U,
    4294967294U, 1073741823U, 0U, 0U, 0U, 0U, 0U, 0U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 196608U,
    0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U,
    4294967295U, 4294905855U, 4294967295U, 4294967295U, 1048575U, 4294868991U, 4294901758U, 4194303U,
    65535U, 57344U, 64512U, 64512U, 4294965248U, 32735U, 0U, 0U,
    4294901767U, 268435455U, 197119U, 63U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4093640703U, 536813567U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 268435455U, 4294905855U,
    4294905855U, 4294967295U, 67043583U, 4294967295U, 4294902015U, 268386303U, 33488899U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 16777215U, 536821759U, 4294967295U, 4294967295U, 3221221759U, 134189055U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294443007U, 4294967295U, 4294967295U, 67174399U,
    2U, 4294967295U, 4294967295U, 4294967295U, 0U, 0U, 0U, 0U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 65535U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U,
    4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 4294967295U, 1073741823U
  } };

c_fn _Bool uc_is_punct(ucs4_t uc) {
  return bitmap_lookup(&u_is_punct, uc);
}

c_tu_end sourceTU

end Libunistring.LibUnictype.CtypePunct
