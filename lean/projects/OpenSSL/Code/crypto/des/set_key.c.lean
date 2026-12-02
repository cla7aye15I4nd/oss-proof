import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDes.SetKey

open C99

c_tu_begin sourceTU "crypto/des/set_key.c"


c_typedef unsigned long size_t;

c_proto int CRYPTO_memcmp(const void * in_a, const void * in_b, size_t len);

c_proto static inline unsigned int constant_time_msb(unsigned int a);

c_proto static inline unsigned int constant_time_is_zero(unsigned int a);

c_proto static inline unsigned int constant_time_eq(unsigned int a, unsigned int b);

c_proto static inline unsigned char constant_time_eq_8(unsigned int a, unsigned int b);

c_fn static inline unsigned int constant_time_msb(unsigned int a) {
  return 0 - (a >> ((sizeof((a))) * 8 - 1));
}

c_fn static inline unsigned int constant_time_is_zero(unsigned int a) {
  return constant_time_msb(~a & (a - 1));
}

c_fn static inline unsigned int constant_time_eq(unsigned int a, unsigned int b) {
  return constant_time_is_zero(a ^ b);
}

c_fn static inline unsigned char constant_time_eq_8(unsigned int a, unsigned int b) {
  return (unsigned char)constant_time_eq(a, b);
}

c_typedef unsigned int DES_LONG;

c_typedef unsigned char DES_cblock[8];

c_typedef unsigned char const_DES_cblock[8];

c_struct DES_ks {
  union {
    DES_cblock cblock;
    DES_LONG deslong[2];
  } ks[16];
};

c_typedef struct DES_ks DES_key_schedule;

c_proto extern int DES_check_key_parity(const_DES_cblock * key);

c_proto extern int DES_is_weak_key(const_DES_cblock * key);

c_proto extern int DES_set_key(const_DES_cblock * key, DES_key_schedule * schedule);

c_proto extern void DES_set_key_unchecked(const_DES_cblock * key, DES_key_schedule * schedule);

c_global static const unsigned char odd_parity[256] = {
  1, 1, 2, 2, 4, 4, 7, 7,
  8, 8, 11, 11, 13, 13, 14, 14,
  16, 16, 19, 19, 21, 21, 22, 22,
  25, 25, 26, 26, 28, 28, 31, 31,
  32, 32, 35, 35, 37, 37, 38, 38,
  41, 41, 42, 42, 44, 44, 47, 47,
  49, 49, 50, 50, 52, 52, 55, 55,
  56, 56, 59, 59, 61, 61, 62, 62,
  64, 64, 67, 67, 69, 69, 70, 70,
  73, 73, 74, 74, 76, 76, 79, 79,
  81, 81, 82, 82, 84, 84, 87, 87,
  88, 88, 91, 91, 93, 93, 94, 94,
  97, 97, 98, 98, 100, 100, 103, 103,
  104, 104, 107, 107, 109, 109, 110, 110,
  112, 112, 115, 115, 117, 117, 118, 118,
  121, 121, 122, 122, 124, 124, 127, 127,
  128, 128, 131, 131, 133, 133, 134, 134,
  137, 137, 138, 138, 140, 140, 143, 143,
  145, 145, 146, 146, 148, 148, 151, 151,
  152, 152, 155, 155, 157, 157, 158, 158,
  161, 161, 162, 162, 164, 164, 167, 167,
  168, 168, 171, 171, 173, 173, 174, 174,
  176, 176, 179, 179, 181, 181, 182, 182,
  185, 185, 186, 186, 188, 188, 191, 191,
  193, 193, 194, 194, 196, 196, 199, 199,
  200, 200, 203, 203, 205, 205, 206, 206,
  208, 208, 211, 211, 213, 213, 214, 214,
  217, 217, 218, 218, 220, 220, 223, 223,
  224, 224, 227, 227, 229, 229, 230, 230,
  233, 233, 234, 234, 236, 236, 239, 239,
  241, 241, 242, 242, 244, 244, 247, 247,
  248, 248, 251, 251, 253, 253, 254, 254
};

c_fn void DES_set_odd_parity(DES_cblock * key) {
  unsigned int i;
  for (i = 0; i < ((sizeof(DES_cblock))); i++)
    (*key)[i] = odd_parity[(*key)[i]];
}

c_fn int DES_check_key_parity(const_DES_cblock * key) {
  unsigned int i;
  unsigned char res = 255;
  unsigned char b;
  for (i = 0; i < ((sizeof(DES_cblock))); i++) {
    b = (*key)[i];
    b ^= b >> 4;
    b ^= b >> 2;
    b ^= b >> 1;
    res &= constant_time_eq_8(b & 1, 1);
  }
  return (int)(res & 1);
}

c_global static const DES_cblock weak_keys[16] = {
  { 1, 1, 1, 1, 1, 1, 1, 1 }, { 254, 254, 254, 254, 254, 254, 254, 254 }, { 31, 31, 31, 31, 14, 14, 14, 14 }, { 224, 224, 224, 224, 241, 241, 241, 241 }, { 1, 254, 1, 254, 1, 254, 1, 254 }, { 254, 1, 254, 1, 254, 1, 254, 1 }, { 31, 224, 31, 224, 14, 241, 14, 241 }, { 224, 31, 224, 31, 241, 14, 241, 14 },
  { 1, 224, 1, 224, 1, 241, 1, 241 }, { 224, 1, 224, 1, 241, 1, 241, 1 }, { 31, 254, 31, 254, 14, 254, 14, 254 }, { 254, 31, 254, 31, 254, 14, 254, 14 }, { 1, 31, 1, 31, 1, 14, 1, 14 }, { 31, 1, 31, 1, 14, 1, 14, 1 }, { 224, 254, 224, 254, 241, 254, 241, 254 }, { 254, 224, 254, 224, 254, 241, 254, 241 }
};

c_fn int DES_is_weak_key(const_DES_cblock * key) {
  unsigned int i;
  unsigned int res = 0;
  int j;
  for (i = 0; i < ((sizeof((weak_keys))) / (sizeof(((weak_keys)[0])))); i++) {
    j = CRYPTO_memcmp(weak_keys[i], key, (sizeof(DES_cblock)));
    res |= constant_time_is_zero((unsigned int)j);
  }
  return (int)(res & 1);
}

c_global static const DES_LONG des_skb[8][64] = { {
    0L, 16L, 536870912L, 536870928L, 65536L, 65552L, 536936448L, 536936464L,
    2048L, 2064L, 536872960L, 536872976L, 67584L, 67600L, 536938496L, 536938512L,
    32L, 48L, 536870944L, 536870960L, 65568L, 65584L, 536936480L, 536936496L,
    2080L, 2096L, 536872992L, 536873008L, 67616L, 67632L, 536938528L, 536938544L,
    524288L, 524304L, 537395200L, 537395216L, 589824L, 589840L, 537460736L, 537460752L,
    526336L, 526352L, 537397248L, 537397264L, 591872L, 591888L, 537462784L, 537462800L,
    524320L, 524336L, 537395232L, 537395248L, 589856L, 589872L, 537460768L, 537460784L,
    526368L, 526384L, 537397280L, 537397296L, 591904L, 591920L, 537462816L, 537462832L
  }, {
    0L, 33554432L, 8192L, 33562624L, 2097152L, 35651584L, 2105344L, 35659776L,
    4L, 33554436L, 8196L, 33562628L, 2097156L, 35651588L, 2105348L, 35659780L,
    1024L, 33555456L, 9216L, 33563648L, 2098176L, 35652608L, 2106368L, 35660800L,
    1028L, 33555460L, 9220L, 33563652L, 2098180L, 35652612L, 2106372L, 35660804L,
    268435456L, 301989888L, 268443648L, 301998080L, 270532608L, 304087040L, 270540800L, 304095232L,
    268435460L, 301989892L, 268443652L, 301998084L, 270532612L, 304087044L, 270540804L, 304095236L,
    268436480L, 301990912L, 268444672L, 301999104L, 270533632L, 304088064L, 270541824L, 304096256L,
    268436484L, 301990916L, 268444676L, 301999108L, 270533636L, 304088068L, 270541828L, 304096260L
  }, {
    0L, 1L, 262144L, 262145L, 16777216L, 16777217L, 17039360L, 17039361L,
    2L, 3L, 262146L, 262147L, 16777218L, 16777219L, 17039362L, 17039363L,
    512L, 513L, 262656L, 262657L, 16777728L, 16777729L, 17039872L, 17039873L,
    514L, 515L, 262658L, 262659L, 16777730L, 16777731L, 17039874L, 17039875L,
    134217728L, 134217729L, 134479872L, 134479873L, 150994944L, 150994945L, 151257088L, 151257089L,
    134217730L, 134217731L, 134479874L, 134479875L, 150994946L, 150994947L, 151257090L, 151257091L,
    134218240L, 134218241L, 134480384L, 134480385L, 150995456L, 150995457L, 151257600L, 151257601L,
    134218242L, 134218243L, 134480386L, 134480387L, 150995458L, 150995459L, 151257602L, 151257603L
  }, {
    0L, 1048576L, 256L, 1048832L, 8L, 1048584L, 264L, 1048840L,
    4096L, 1052672L, 4352L, 1052928L, 4104L, 1052680L, 4360L, 1052936L,
    67108864L, 68157440L, 67109120L, 68157696L, 67108872L, 68157448L, 67109128L, 68157704L,
    67112960L, 68161536L, 67113216L, 68161792L, 67112968L, 68161544L, 67113224L, 68161800L,
    131072L, 1179648L, 131328L, 1179904L, 131080L, 1179656L, 131336L, 1179912L,
    135168L, 1183744L, 135424L, 1184000L, 135176L, 1183752L, 135432L, 1184008L,
    67239936L, 68288512L, 67240192L, 68288768L, 67239944L, 68288520L, 67240200L, 68288776L,
    67244032L, 68292608L, 67244288L, 68292864L, 67244040L, 68292616L, 67244296L, 68292872L
  }, {
    0L, 268435456L, 65536L, 268500992L, 4L, 268435460L, 65540L, 268500996L,
    536870912L, 805306368L, 536936448L, 805371904L, 536870916L, 805306372L, 536936452L, 805371908L,
    1048576L, 269484032L, 1114112L, 269549568L, 1048580L, 269484036L, 1114116L, 269549572L,
    537919488L, 806354944L, 537985024L, 806420480L, 537919492L, 806354948L, 537985028L, 806420484L,
    4096L, 268439552L, 69632L, 268505088L, 4100L, 268439556L, 69636L, 268505092L,
    536875008L, 805310464L, 536940544L, 805376000L, 536875012L, 805310468L, 536940548L, 805376004L,
    1052672L, 269488128L, 1118208L, 269553664L, 1052676L, 269488132L, 1118212L, 269553668L,
    537923584L, 806359040L, 537989120L, 806424576L, 537923588L, 806359044L, 537989124L, 806424580L
  }, {
    0L, 134217728L, 8L, 134217736L, 1024L, 134218752L, 1032L, 134218760L,
    131072L, 134348800L, 131080L, 134348808L, 132096L, 134349824L, 132104L, 134349832L,
    1L, 134217729L, 9L, 134217737L, 1025L, 134218753L, 1033L, 134218761L,
    131073L, 134348801L, 131081L, 134348809L, 132097L, 134349825L, 132105L, 134349833L,
    33554432L, 167772160L, 33554440L, 167772168L, 33555456L, 167773184L, 33555464L, 167773192L,
    33685504L, 167903232L, 33685512L, 167903240L, 33686528L, 167904256L, 33686536L, 167904264L,
    33554433L, 167772161L, 33554441L, 167772169L, 33555457L, 167773185L, 33555465L, 167773193L,
    33685505L, 167903233L, 33685513L, 167903241L, 33686529L, 167904257L, 33686537L, 167904265L
  }, {
    0L, 256L, 524288L, 524544L, 16777216L, 16777472L, 17301504L, 17301760L,
    16L, 272L, 524304L, 524560L, 16777232L, 16777488L, 17301520L, 17301776L,
    2097152L, 2097408L, 2621440L, 2621696L, 18874368L, 18874624L, 19398656L, 19398912L,
    2097168L, 2097424L, 2621456L, 2621712L, 18874384L, 18874640L, 19398672L, 19398928L,
    512L, 768L, 524800L, 525056L, 16777728L, 16777984L, 17302016L, 17302272L,
    528L, 784L, 524816L, 525072L, 16777744L, 16778000L, 17302032L, 17302288L,
    2097664L, 2097920L, 2621952L, 2622208L, 18874880L, 18875136L, 19399168L, 19399424L,
    2097680L, 2097936L, 2621968L, 2622224L, 18874896L, 18875152L, 19399184L, 19399440L
  }, {
    0L, 67108864L, 262144L, 67371008L, 2L, 67108866L, 262146L, 67371010L,
    8192L, 67117056L, 270336L, 67379200L, 8194L, 67117058L, 270338L, 67379202L,
    32L, 67108896L, 262176L, 67371040L, 34L, 67108898L, 262178L, 67371042L,
    8224L, 67117088L, 270368L, 67379232L, 8226L, 67117090L, 270370L, 67379234L,
    2048L, 67110912L, 264192L, 67373056L, 2050L, 67110914L, 264194L, 67373058L,
    10240L, 67119104L, 272384L, 67381248L, 10242L, 67119106L, 272386L, 67381250L,
    2080L, 67110944L, 264224L, 67373088L, 2082L, 67110946L, 264226L, 67373090L,
    10272L, 67119136L, 272416L, 67381280L, 10274L, 67119138L, 272418L, 67381282L
  } };

c_fn int DES_set_key(const_DES_cblock * key, DES_key_schedule * schedule) {
  int ret = 0;
  if (!DES_check_key_parity(key))
    ret = -1;
  if (DES_is_weak_key(key))
    ret = -2;
  DES_set_key_unchecked(key, schedule);
  return ret;
}

c_fn int DES_set_key_checked(const_DES_cblock * key, DES_key_schedule * schedule) {
  if (!DES_check_key_parity(key))
    return -1;
  if (DES_is_weak_key(key))
    return -2;
  DES_set_key_unchecked(key, schedule);
  return 0;
}

c_fn void DES_set_key_unchecked(const_DES_cblock * key, DES_key_schedule * schedule) {
  static const int shifts2[16] = {
    0, 0, 1, 1, 1, 1, 1, 1,
    0, 1, 1, 1, 1, 1, 1, 0
  };
  DES_LONG c;
  DES_LONG d;
  DES_LONG t;
  DES_LONG s;
  DES_LONG t2;
  const unsigned char * in;
  DES_LONG * k;
  int i;
  k = &schedule->ks->deslong[0];
  in = &(*key)[0];
  (c = ((unsigned long)(*((in)++))), c |= (((unsigned long)(*((in)++))) << 8), c |= (((unsigned long)(*((in)++))) << 16), c |= (((unsigned long)(*((in)++))) << 24));
  (d = ((unsigned long)(*((in)++))), d |= (((unsigned long)(*((in)++))) << 8), d |= (((unsigned long)(*((in)++))) << 16), d |= (((unsigned long)(*((in)++))) << 24));
  ((t) = ((((d) >> (4)) ^ (c)) & (252645135L)), (c) ^= (t), (d) ^= ((t) << (4)));
  ((t) = ((((c) << (16 - (-2))) ^ (c)) & (3435921408L)), (c) = (c) ^ (t) ^ (t >> (16 - (-2))));
  ((t) = ((((d) << (16 - (-2))) ^ (d)) & (3435921408L)), (d) = (d) ^ (t) ^ (t >> (16 - (-2))));
  ((t) = ((((d) >> (1)) ^ (c)) & (1431655765L)), (c) ^= (t), (d) ^= ((t) << (1)));
  ((t) = ((((c) >> (8)) ^ (d)) & (16711935L)), (d) ^= (t), (c) ^= ((t) << (8)));
  ((t) = ((((d) >> (1)) ^ (c)) & (1431655765L)), (c) ^= (t), (d) ^= ((t) << (1)));
  d = (((d & 255L) << 16L) | (d & 65280L) | ((d & 16711680L) >> 16L) | ((c & 4026531840L) >> 4L));
  c &= 268435455L;
  for (i = 0; i < 16; i++) {
    if (shifts2[i]) {
      c = ((c >> 2L) | (c << 26L));
      d = ((d >> 2L) | (d << 26L));
    } else {
      c = ((c >> 1L) | (c << 27L));
      d = ((d >> 1L) | (d << 27L));
    }
    c &= 268435455L;
    d &= 268435455L;
    s = des_skb[0][(c) & 63] | des_skb[1][((c >> 6L) & 3) | ((c >> 7L) & 60)] | des_skb[2][((c >> 13L) & 15) | ((c >> 14L) & 48)] | des_skb[3][((c >> 20L) & 1) | ((c >> 21L) & 6) | ((c >> 22L) & 56)];
    t = des_skb[4][(d) & 63] | des_skb[5][((d >> 7L) & 3) | ((d >> 8L) & 60)] | des_skb[6][(d >> 15L) & 63] | des_skb[7][((d >> 21L) & 15) | ((d >> 22L) & 48)];
    t2 = ((t << 16L) | (s & 65535L)) & 4294967295L;
    *(k++) = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(30), "0"(t2) : "cc"); ret; }) & 4294967295L;
    t2 = ((s >> 16L) | (t & 4294901760L));
    *(k++) = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(26), "0"(t2) : "cc"); ret; }) & 4294967295L;
  }
}

c_fn int DES_key_sched(const_DES_cblock * key, DES_key_schedule * schedule) {
  return DES_set_key(key, schedule);
}

c_tu_end sourceTU

end OpenSSL.CryptoDes.SetKey
