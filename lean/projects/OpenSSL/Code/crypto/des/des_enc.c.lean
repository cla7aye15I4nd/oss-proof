import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDes.DesEnc

open C99

c_tu_begin sourceTU "crypto/des/des_enc.c"

c_typedef unsigned int DES_LONG;

c_typedef unsigned char DES_cblock[8];

c_struct DES_ks {
  union {
    DES_cblock cblock;
    DES_LONG deslong[2];
  } ks[16];
};

c_typedef struct DES_ks DES_key_schedule;

c_proto extern void DES_encrypt1(DES_LONG * data, DES_key_schedule * ks, int enc);

c_proto extern void DES_encrypt2(DES_LONG * data, DES_key_schedule * ks, int enc);

c_proto extern void DES_encrypt3(DES_LONG * data, DES_key_schedule * ks1, DES_key_schedule * ks2, DES_key_schedule * ks3);

c_proto extern void DES_decrypt3(DES_LONG * data, DES_key_schedule * ks1, DES_key_schedule * ks2, DES_key_schedule * ks3);

c_global extern const DES_LONG DES_SPtrans[8][64];

c_global const DES_LONG DES_SPtrans[8][64] = { {
    34080768L, 524288L, 33554434L, 34080770L, 33554432L, 526338L, 524290L, 33554434L,
    526338L, 34080768L, 34078720L, 2050L, 33556482L, 33554432L, 0L, 524290L,
    524288L, 2L, 33556480L, 526336L, 34080770L, 34078720L, 2050L, 33556480L,
    2L, 2048L, 526336L, 34078722L, 2048L, 33556482L, 34078722L, 0L,
    0L, 34080770L, 33556480L, 524290L, 34080768L, 524288L, 2050L, 33556480L,
    34078722L, 2048L, 526336L, 33554434L, 526338L, 2L, 33554434L, 34078720L,
    34080770L, 526336L, 34078720L, 33556482L, 33554432L, 2050L, 524290L, 0L,
    524288L, 33554432L, 33556482L, 34080768L, 2L, 34078722L, 2048L, 526338L
  }, {
    1074823184L, 0L, 1081344L, 1074790400L, 1073741840L, 32784L, 1073774592L, 1081344L,
    32768L, 1074790416L, 16L, 1073774592L, 1048592L, 1074823168L, 1074790400L, 16L,
    1048576L, 1073774608L, 1074790416L, 32768L, 1081360L, 1073741824L, 0L, 1048592L,
    1073774608L, 1081360L, 1074823168L, 1073741840L, 1073741824L, 1048576L, 32784L, 1074823184L,
    1048592L, 1074823168L, 1073774592L, 1081360L, 1074823184L, 1048592L, 1073741840L, 0L,
    1073741824L, 32784L, 1048576L, 1074790416L, 32768L, 1073741824L, 1081360L, 1073774608L,
    1074823168L, 32768L, 0L, 1073741840L, 16L, 1074823184L, 1081344L, 1074790400L,
    1074790416L, 1048576L, 32784L, 1073774592L, 1073774608L, 16L, 1074790400L, 1081344L
  }, {
    67108865L, 67371264L, 256L, 67109121L, 262145L, 67108864L, 67109121L, 262400L,
    67109120L, 262144L, 67371008L, 1L, 67371265L, 257L, 1L, 67371009L,
    0L, 262145L, 67371264L, 256L, 257L, 67371265L, 262144L, 67108865L,
    67371009L, 67109120L, 262401L, 67371008L, 262400L, 0L, 67108864L, 262401L,
    67371264L, 256L, 1L, 262144L, 257L, 262145L, 67371008L, 67109121L,
    0L, 67371264L, 262400L, 67371009L, 262145L, 67108864L, 67371265L, 1L,
    262401L, 67108865L, 67108864L, 67371265L, 262144L, 67109120L, 67109121L, 262400L,
    67109120L, 0L, 67371009L, 257L, 67108865L, 262401L, 256L, 67371008L
  }, {
    4198408L, 268439552L, 8L, 272633864L, 0L, 272629760L, 268439560L, 4194312L,
    272633856L, 268435464L, 268435456L, 4104L, 268435464L, 4198408L, 4194304L, 268435456L,
    272629768L, 4198400L, 4096L, 8L, 4198400L, 268439560L, 272629760L, 4096L,
    4104L, 0L, 4194312L, 272633856L, 268439552L, 272629768L, 272633864L, 4194304L,
    272629768L, 4104L, 4194304L, 268435464L, 4198400L, 268439552L, 8L, 272629760L,
    268439560L, 0L, 4096L, 4194312L, 0L, 272629768L, 272633856L, 4096L,
    268435456L, 272633864L, 4198408L, 4194304L, 272633864L, 8L, 268439552L, 4198408L,
    4194312L, 4198400L, 272629760L, 268439560L, 4104L, 268435456L, 268435464L, 272633856L
  }, {
    134217728L, 65536L, 1024L, 134284320L, 134283296L, 134218752L, 66592L, 134283264L,
    65536L, 32L, 134217760L, 66560L, 134218784L, 134283296L, 134284288L, 0L,
    66560L, 134217728L, 65568L, 1056L, 134218752L, 66592L, 0L, 134217760L,
    32L, 134218784L, 134284320L, 65568L, 134283264L, 1024L, 1056L, 134284288L,
    134284288L, 134218784L, 65568L, 134283264L, 65536L, 32L, 134217760L, 134218752L,
    134217728L, 66560L, 134284320L, 0L, 66592L, 134217728L, 1024L, 65568L,
    134218784L, 1024L, 0L, 134284320L, 134283296L, 134284288L, 1056L, 65536L,
    66560L, 134283296L, 134218752L, 1056L, 32L, 66592L, 134283264L, 134217760L
  }, {
    2147483712L, 2097216L, 0L, 2149588992L, 2097216L, 8192L, 2147491904L, 2097152L,
    8256L, 2149589056L, 2105344L, 2147483648L, 2147491840L, 2147483712L, 2149580800L, 2105408L,
    2097152L, 2147491904L, 2149580864L, 0L, 8192L, 64L, 2149588992L, 2149580864L,
    2149589056L, 2149580800L, 2147483648L, 8256L, 64L, 2105344L, 2105408L, 2147491840L,
    8256L, 2147483648L, 2147491840L, 2105408L, 2149588992L, 2097216L, 0L, 2147491840L,
    2147483648L, 8192L, 2149580864L, 2097152L, 2097216L, 2149589056L, 2105344L, 64L,
    2149589056L, 2105344L, 2097152L, 2147491904L, 2147483712L, 2149580800L, 2105408L, 0L,
    8192L, 2147483712L, 2147491904L, 2149588992L, 2149580800L, 8256L, 64L, 2149580864L
  }, {
    16384L, 512L, 16777728L, 16777220L, 16794116L, 16388L, 16896L, 0L,
    16777216L, 16777732L, 516L, 16793600L, 4L, 16794112L, 16793600L, 516L,
    16777732L, 16384L, 16388L, 16794116L, 0L, 16777728L, 16777220L, 16896L,
    16793604L, 16900L, 16794112L, 4L, 16900L, 16793604L, 512L, 16777216L,
    16900L, 16793600L, 16793604L, 516L, 16384L, 512L, 16777216L, 16793604L,
    16777732L, 16900L, 16896L, 0L, 512L, 16777220L, 4L, 16777728L,
    0L, 16777732L, 16777728L, 16896L, 516L, 16384L, 16794116L, 16777216L,
    16794112L, 4L, 16388L, 16794116L, 16777220L, 16794112L, 16793600L, 16388L
  }, {
    545259648L, 545390592L, 131200L, 0L, 537001984L, 8388736L, 545259520L, 545390720L,
    128L, 536870912L, 8519680L, 131200L, 8519808L, 537002112L, 536871040L, 545259520L,
    131072L, 8519808L, 8388736L, 537001984L, 545390720L, 536871040L, 0L, 8519680L,
    536870912L, 8388608L, 537002112L, 545259648L, 8388608L, 131072L, 545390592L, 128L,
    8388608L, 131072L, 536871040L, 545390720L, 131200L, 536870912L, 0L, 8519680L,
    545259648L, 537002112L, 537001984L, 8388736L, 545390592L, 128L, 8388736L, 537001984L,
    545390720L, 8388608L, 545259520L, 536871040L, 8519680L, 131200L, 537002112L, 545259520L,
    128L, 545390592L, 8519808L, 0L, 536870912L, 545259648L, 131072L, 8519808L
  } };

c_fn void DES_encrypt1(DES_LONG * data, DES_key_schedule * ks, int enc) {
  DES_LONG l;
  DES_LONG r;
  DES_LONG t;
  DES_LONG u;
  DES_LONG * s;
  r = data[0];
  l = data[1];
  {
    DES_LONG tt;
    ((tt) = ((((l) >> (4)) ^ (r)) & (252645135L)), (r) ^= (tt), (l) ^= ((tt) << (4)));
    ((tt) = ((((r) >> (16)) ^ (l)) & (65535L)), (l) ^= (tt), (r) ^= ((tt) << (16)));
    ((tt) = ((((l) >> (2)) ^ (r)) & (858993459L)), (r) ^= (tt), (l) ^= ((tt) << (2)));
    ((tt) = ((((r) >> (8)) ^ (l)) & (16711935L)), (l) ^= (tt), (r) ^= ((tt) << (8)));
    ((tt) = ((((l) >> (1)) ^ (r)) & (1431655765L)), (r) ^= (tt), (l) ^= ((tt) << (1)));
  }
  ;
  r = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(29), "0"(r) : "cc"); ret; }) & 4294967295L;
  l = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(29), "0"(l) : "cc"); ret; }) & 4294967295L;
  s = ks->ks->deslong;
  if (enc) {
    {
      u = r ^ s[0];
      t = r ^ s[0 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[2];
      t = l ^ s[2 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = r ^ s[4];
      t = r ^ s[4 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[6];
      t = l ^ s[6 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = r ^ s[8];
      t = r ^ s[8 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[10];
      t = l ^ s[10 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = r ^ s[12];
      t = r ^ s[12 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[14];
      t = l ^ s[14 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = r ^ s[16];
      t = r ^ s[16 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[18];
      t = l ^ s[18 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = r ^ s[20];
      t = r ^ s[20 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[22];
      t = l ^ s[22 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = r ^ s[24];
      t = r ^ s[24 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[26];
      t = l ^ s[26 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = r ^ s[28];
      t = r ^ s[28 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[30];
      t = l ^ s[30 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
  } else {
    {
      u = r ^ s[30];
      t = r ^ s[30 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[28];
      t = l ^ s[28 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = r ^ s[26];
      t = r ^ s[26 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[24];
      t = l ^ s[24 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = r ^ s[22];
      t = r ^ s[22 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[20];
      t = l ^ s[20 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = r ^ s[18];
      t = r ^ s[18 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[16];
      t = l ^ s[16 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = r ^ s[14];
      t = r ^ s[14 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[12];
      t = l ^ s[12 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = r ^ s[10];
      t = r ^ s[10 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[8];
      t = l ^ s[8 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = r ^ s[6];
      t = r ^ s[6 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[4];
      t = l ^ s[4 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = r ^ s[2];
      t = r ^ s[2 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[0];
      t = l ^ s[0 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
  }
  l = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(3), "0"(l) : "cc"); ret; }) & 4294967295L;
  r = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(3), "0"(r) : "cc"); ret; }) & 4294967295L;
  {
    DES_LONG tt;
    ((tt) = ((((r) >> (1)) ^ (l)) & (1431655765L)), (l) ^= (tt), (r) ^= ((tt) << (1)));
    ((tt) = ((((l) >> (8)) ^ (r)) & (16711935L)), (r) ^= (tt), (l) ^= ((tt) << (8)));
    ((tt) = ((((r) >> (2)) ^ (l)) & (858993459L)), (l) ^= (tt), (r) ^= ((tt) << (2)));
    ((tt) = ((((l) >> (16)) ^ (r)) & (65535L)), (r) ^= (tt), (l) ^= ((tt) << (16)));
    ((tt) = ((((r) >> (4)) ^ (l)) & (252645135L)), (l) ^= (tt), (r) ^= ((tt) << (4)));
  }
  ;
  data[0] = l;
  data[1] = r;
  l = r = t = u = 0;
}

c_fn void DES_encrypt2(DES_LONG * data, DES_key_schedule * ks, int enc) {
  DES_LONG l;
  DES_LONG r;
  DES_LONG t;
  DES_LONG u;
  DES_LONG * s;
  r = data[0];
  l = data[1];
  r = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(29), "0"(r) : "cc"); ret; }) & 4294967295L;
  l = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(29), "0"(l) : "cc"); ret; }) & 4294967295L;
  s = ks->ks->deslong;
  if (enc) {
    {
      u = r ^ s[0];
      t = r ^ s[0 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[2];
      t = l ^ s[2 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = r ^ s[4];
      t = r ^ s[4 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[6];
      t = l ^ s[6 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = r ^ s[8];
      t = r ^ s[8 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[10];
      t = l ^ s[10 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = r ^ s[12];
      t = r ^ s[12 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[14];
      t = l ^ s[14 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = r ^ s[16];
      t = r ^ s[16 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[18];
      t = l ^ s[18 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = r ^ s[20];
      t = r ^ s[20 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[22];
      t = l ^ s[22 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = r ^ s[24];
      t = r ^ s[24 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[26];
      t = l ^ s[26 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = r ^ s[28];
      t = r ^ s[28 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[30];
      t = l ^ s[30 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
  } else {
    {
      u = r ^ s[30];
      t = r ^ s[30 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[28];
      t = l ^ s[28 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = r ^ s[26];
      t = r ^ s[26 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[24];
      t = l ^ s[24 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = r ^ s[22];
      t = r ^ s[22 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[20];
      t = l ^ s[20 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = r ^ s[18];
      t = r ^ s[18 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[16];
      t = l ^ s[16 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = r ^ s[14];
      t = r ^ s[14 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[12];
      t = l ^ s[12 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = r ^ s[10];
      t = r ^ s[10 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[8];
      t = l ^ s[8 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = r ^ s[6];
      t = r ^ s[6 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[4];
      t = l ^ s[4 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = r ^ s[2];
      t = r ^ s[2 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      u = l ^ s[0];
      t = l ^ s[0 + 1];
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
  }
  data[0] = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(3), "0"(l) : "cc"); ret; }) & 4294967295L;
  data[1] = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(3), "0"(r) : "cc"); ret; }) & 4294967295L;
  l = r = t = u = 0;
}

c_fn void DES_encrypt3(DES_LONG * data, DES_key_schedule * ks1, DES_key_schedule * ks2, DES_key_schedule * ks3) {
  DES_LONG l;
  DES_LONG r;
  l = data[0];
  r = data[1];
  {
    DES_LONG tt;
    ((tt) = ((((r) >> (4)) ^ (l)) & (252645135L)), (l) ^= (tt), (r) ^= ((tt) << (4)));
    ((tt) = ((((l) >> (16)) ^ (r)) & (65535L)), (r) ^= (tt), (l) ^= ((tt) << (16)));
    ((tt) = ((((r) >> (2)) ^ (l)) & (858993459L)), (l) ^= (tt), (r) ^= ((tt) << (2)));
    ((tt) = ((((l) >> (8)) ^ (r)) & (16711935L)), (r) ^= (tt), (l) ^= ((tt) << (8)));
    ((tt) = ((((r) >> (1)) ^ (l)) & (1431655765L)), (l) ^= (tt), (r) ^= ((tt) << (1)));
  }
  ;
  data[0] = l;
  data[1] = r;
  DES_encrypt2((DES_LONG *)data, ks1, 1);
  DES_encrypt2((DES_LONG *)data, ks2, 0);
  DES_encrypt2((DES_LONG *)data, ks3, 1);
  l = data[0];
  r = data[1];
  {
    DES_LONG tt;
    ((tt) = ((((r) >> (1)) ^ (l)) & (1431655765L)), (l) ^= (tt), (r) ^= ((tt) << (1)));
    ((tt) = ((((l) >> (8)) ^ (r)) & (16711935L)), (r) ^= (tt), (l) ^= ((tt) << (8)));
    ((tt) = ((((r) >> (2)) ^ (l)) & (858993459L)), (l) ^= (tt), (r) ^= ((tt) << (2)));
    ((tt) = ((((l) >> (16)) ^ (r)) & (65535L)), (r) ^= (tt), (l) ^= ((tt) << (16)));
    ((tt) = ((((r) >> (4)) ^ (l)) & (252645135L)), (l) ^= (tt), (r) ^= ((tt) << (4)));
  }
  ;
  data[0] = l;
  data[1] = r;
}

c_fn void DES_decrypt3(DES_LONG * data, DES_key_schedule * ks1, DES_key_schedule * ks2, DES_key_schedule * ks3) {
  DES_LONG l;
  DES_LONG r;
  l = data[0];
  r = data[1];
  {
    DES_LONG tt;
    ((tt) = ((((r) >> (4)) ^ (l)) & (252645135L)), (l) ^= (tt), (r) ^= ((tt) << (4)));
    ((tt) = ((((l) >> (16)) ^ (r)) & (65535L)), (r) ^= (tt), (l) ^= ((tt) << (16)));
    ((tt) = ((((r) >> (2)) ^ (l)) & (858993459L)), (l) ^= (tt), (r) ^= ((tt) << (2)));
    ((tt) = ((((l) >> (8)) ^ (r)) & (16711935L)), (r) ^= (tt), (l) ^= ((tt) << (8)));
    ((tt) = ((((r) >> (1)) ^ (l)) & (1431655765L)), (l) ^= (tt), (r) ^= ((tt) << (1)));
  }
  ;
  data[0] = l;
  data[1] = r;
  DES_encrypt2((DES_LONG *)data, ks3, 0);
  DES_encrypt2((DES_LONG *)data, ks2, 1);
  DES_encrypt2((DES_LONG *)data, ks1, 0);
  l = data[0];
  r = data[1];
  {
    DES_LONG tt;
    ((tt) = ((((r) >> (1)) ^ (l)) & (1431655765L)), (l) ^= (tt), (r) ^= ((tt) << (1)));
    ((tt) = ((((l) >> (8)) ^ (r)) & (16711935L)), (r) ^= (tt), (l) ^= ((tt) << (8)));
    ((tt) = ((((r) >> (2)) ^ (l)) & (858993459L)), (l) ^= (tt), (r) ^= ((tt) << (2)));
    ((tt) = ((((l) >> (16)) ^ (r)) & (65535L)), (r) ^= (tt), (l) ^= ((tt) << (16)));
    ((tt) = ((((r) >> (4)) ^ (l)) & (252645135L)), (l) ^= (tt), (r) ^= ((tt) << (4)));
  }
  ;
  data[0] = l;
  data[1] = r;
}

c_fn void DES_ncbc_encrypt(const unsigned char * in, unsigned char * out, long length, DES_key_schedule * _schedule, DES_cblock * ivec, int enc) {
  DES_LONG tin0;
  DES_LONG tin1;
  DES_LONG tout0;
  DES_LONG tout1;
  DES_LONG xor0;
  DES_LONG xor1;
  long l = length;
  DES_LONG tin[2];
  unsigned char * iv;
  iv = &(*ivec)[0];
  if (enc) {
    (tout0 = ((unsigned long)(*((iv)++))), tout0 |= (((unsigned long)(*((iv)++))) << 8), tout0 |= (((unsigned long)(*((iv)++))) << 16), tout0 |= (((unsigned long)(*((iv)++))) << 24));
    (tout1 = ((unsigned long)(*((iv)++))), tout1 |= (((unsigned long)(*((iv)++))) << 8), tout1 |= (((unsigned long)(*((iv)++))) << 16), tout1 |= (((unsigned long)(*((iv)++))) << 24));
    for (l -= 8; l >= 0; l -= 8) {
      (tin0 = ((unsigned long)(*((in)++))), tin0 |= (((unsigned long)(*((in)++))) << 8), tin0 |= (((unsigned long)(*((in)++))) << 16), tin0 |= (((unsigned long)(*((in)++))) << 24));
      (tin1 = ((unsigned long)(*((in)++))), tin1 |= (((unsigned long)(*((in)++))) << 8), tin1 |= (((unsigned long)(*((in)++))) << 16), tin1 |= (((unsigned long)(*((in)++))) << 24));
      tin0 ^= tout0;
      tin[0] = tin0;
      tin1 ^= tout1;
      tin[1] = tin1;
      DES_encrypt1((DES_LONG *)tin, _schedule, 1);
      tout0 = tin[0];
      (*((out)++) = (unsigned char)(((tout0)) & 255), *((out)++) = (unsigned char)(((tout0) >> 8) & 255), *((out)++) = (unsigned char)(((tout0) >> 16) & 255), *((out)++) = (unsigned char)(((tout0) >> 24) & 255));
      tout1 = tin[1];
      (*((out)++) = (unsigned char)(((tout1)) & 255), *((out)++) = (unsigned char)(((tout1) >> 8) & 255), *((out)++) = (unsigned char)(((tout1) >> 16) & 255), *((out)++) = (unsigned char)(((tout1) >> 24) & 255));
    }
    if (l != -8) {
      {
        in += l + 8;
        tin0 = tin1 = 0;
        switch (l + 8) {
        case 8:
          tin1 = ((unsigned long)(*(.-(in)))) << 24;
        case 7:
          tin1 |= ((unsigned long)(*(.-(in)))) << 16;
        case 6:
          tin1 |= ((unsigned long)(*(.-(in)))) << 8;
        case 5:
          tin1 |= ((unsigned long)(*(.-(in))));
        case 4:
          tin0 = ((unsigned long)(*(.-(in)))) << 24;
        case 3:
          tin0 |= ((unsigned long)(*(.-(in)))) << 16;
        case 2:
          tin0 |= ((unsigned long)(*(.-(in)))) << 8;
        case 1:
          tin0 |= ((unsigned long)(*(.-(in))));
        }
      }
      ;
      tin0 ^= tout0;
      tin[0] = tin0;
      tin1 ^= tout1;
      tin[1] = tin1;
      DES_encrypt1((DES_LONG *)tin, _schedule, 1);
      tout0 = tin[0];
      (*((out)++) = (unsigned char)(((tout0)) & 255), *((out)++) = (unsigned char)(((tout0) >> 8) & 255), *((out)++) = (unsigned char)(((tout0) >> 16) & 255), *((out)++) = (unsigned char)(((tout0) >> 24) & 255));
      tout1 = tin[1];
      (*((out)++) = (unsigned char)(((tout1)) & 255), *((out)++) = (unsigned char)(((tout1) >> 8) & 255), *((out)++) = (unsigned char)(((tout1) >> 16) & 255), *((out)++) = (unsigned char)(((tout1) >> 24) & 255));
    }
    iv = &(*ivec)[0];
    (*((iv)++) = (unsigned char)(((tout0)) & 255), *((iv)++) = (unsigned char)(((tout0) >> 8) & 255), *((iv)++) = (unsigned char)(((tout0) >> 16) & 255), *((iv)++) = (unsigned char)(((tout0) >> 24) & 255));
    (*((iv)++) = (unsigned char)(((tout1)) & 255), *((iv)++) = (unsigned char)(((tout1) >> 8) & 255), *((iv)++) = (unsigned char)(((tout1) >> 16) & 255), *((iv)++) = (unsigned char)(((tout1) >> 24) & 255));
  } else {
    (xor0 = ((unsigned long)(*((iv)++))), xor0 |= (((unsigned long)(*((iv)++))) << 8), xor0 |= (((unsigned long)(*((iv)++))) << 16), xor0 |= (((unsigned long)(*((iv)++))) << 24));
    (xor1 = ((unsigned long)(*((iv)++))), xor1 |= (((unsigned long)(*((iv)++))) << 8), xor1 |= (((unsigned long)(*((iv)++))) << 16), xor1 |= (((unsigned long)(*((iv)++))) << 24));
    for (l -= 8; l >= 0; l -= 8) {
      (tin0 = ((unsigned long)(*((in)++))), tin0 |= (((unsigned long)(*((in)++))) << 8), tin0 |= (((unsigned long)(*((in)++))) << 16), tin0 |= (((unsigned long)(*((in)++))) << 24));
      tin[0] = tin0;
      (tin1 = ((unsigned long)(*((in)++))), tin1 |= (((unsigned long)(*((in)++))) << 8), tin1 |= (((unsigned long)(*((in)++))) << 16), tin1 |= (((unsigned long)(*((in)++))) << 24));
      tin[1] = tin1;
      DES_encrypt1((DES_LONG *)tin, _schedule, 0);
      tout0 = tin[0] ^ xor0;
      tout1 = tin[1] ^ xor1;
      (*((out)++) = (unsigned char)(((tout0)) & 255), *((out)++) = (unsigned char)(((tout0) >> 8) & 255), *((out)++) = (unsigned char)(((tout0) >> 16) & 255), *((out)++) = (unsigned char)(((tout0) >> 24) & 255));
      (*((out)++) = (unsigned char)(((tout1)) & 255), *((out)++) = (unsigned char)(((tout1) >> 8) & 255), *((out)++) = (unsigned char)(((tout1) >> 16) & 255), *((out)++) = (unsigned char)(((tout1) >> 24) & 255));
      xor0 = tin0;
      xor1 = tin1;
    }
    if (l != -8) {
      (tin0 = ((unsigned long)(*((in)++))), tin0 |= (((unsigned long)(*((in)++))) << 8), tin0 |= (((unsigned long)(*((in)++))) << 16), tin0 |= (((unsigned long)(*((in)++))) << 24));
      tin[0] = tin0;
      (tin1 = ((unsigned long)(*((in)++))), tin1 |= (((unsigned long)(*((in)++))) << 8), tin1 |= (((unsigned long)(*((in)++))) << 16), tin1 |= (((unsigned long)(*((in)++))) << 24));
      tin[1] = tin1;
      DES_encrypt1((DES_LONG *)tin, _schedule, 0);
      tout0 = tin[0] ^ xor0;
      tout1 = tin[1] ^ xor1;
      {
        out += l + 8;
        switch (l + 8) {
        case 8:
          *(.-(out)) = (unsigned char)(((tout1) >> 24) & 255);
        case 7:
          *(.-(out)) = (unsigned char)(((tout1) >> 16) & 255);
        case 6:
          *(.-(out)) = (unsigned char)(((tout1) >> 8) & 255);
        case 5:
          *(.-(out)) = (unsigned char)(((tout1)) & 255);
        case 4:
          *(.-(out)) = (unsigned char)(((tout0) >> 24) & 255);
        case 3:
          *(.-(out)) = (unsigned char)(((tout0) >> 16) & 255);
        case 2:
          *(.-(out)) = (unsigned char)(((tout0) >> 8) & 255);
        case 1:
          *(.-(out)) = (unsigned char)(((tout0)) & 255);
        }
      }
      ;
      xor0 = tin0;
      xor1 = tin1;
    }
    iv = &(*ivec)[0];
    (*((iv)++) = (unsigned char)(((xor0)) & 255), *((iv)++) = (unsigned char)(((xor0) >> 8) & 255), *((iv)++) = (unsigned char)(((xor0) >> 16) & 255), *((iv)++) = (unsigned char)(((xor0) >> 24) & 255));
    (*((iv)++) = (unsigned char)(((xor1)) & 255), *((iv)++) = (unsigned char)(((xor1) >> 8) & 255), *((iv)++) = (unsigned char)(((xor1) >> 16) & 255), *((iv)++) = (unsigned char)(((xor1) >> 24) & 255));
  }
  tin0 = tin1 = tout0 = tout1 = xor0 = xor1 = 0;
  tin[0] = tin[1] = 0;
}

c_fn void DES_ede3_cbc_encrypt(const unsigned char * input, unsigned char * output, long length, DES_key_schedule * ks1, DES_key_schedule * ks2, DES_key_schedule * ks3, DES_cblock * ivec, int enc) {
  DES_LONG tin0;
  DES_LONG tin1;
  DES_LONG tout0;
  DES_LONG tout1;
  DES_LONG xor0;
  DES_LONG xor1;
  const unsigned char * in;
  unsigned char * out;
  long l = length;
  DES_LONG tin[2];
  unsigned char * iv;
  in = input;
  out = output;
  iv = &(*ivec)[0];
  if (enc) {
    (tout0 = ((unsigned long)(*((iv)++))), tout0 |= (((unsigned long)(*((iv)++))) << 8), tout0 |= (((unsigned long)(*((iv)++))) << 16), tout0 |= (((unsigned long)(*((iv)++))) << 24));
    (tout1 = ((unsigned long)(*((iv)++))), tout1 |= (((unsigned long)(*((iv)++))) << 8), tout1 |= (((unsigned long)(*((iv)++))) << 16), tout1 |= (((unsigned long)(*((iv)++))) << 24));
    for (l -= 8; l >= 0; l -= 8) {
      (tin0 = ((unsigned long)(*((in)++))), tin0 |= (((unsigned long)(*((in)++))) << 8), tin0 |= (((unsigned long)(*((in)++))) << 16), tin0 |= (((unsigned long)(*((in)++))) << 24));
      (tin1 = ((unsigned long)(*((in)++))), tin1 |= (((unsigned long)(*((in)++))) << 8), tin1 |= (((unsigned long)(*((in)++))) << 16), tin1 |= (((unsigned long)(*((in)++))) << 24));
      tin0 ^= tout0;
      tin1 ^= tout1;
      tin[0] = tin0;
      tin[1] = tin1;
      DES_encrypt3((DES_LONG *)tin, ks1, ks2, ks3);
      tout0 = tin[0];
      tout1 = tin[1];
      (*((out)++) = (unsigned char)(((tout0)) & 255), *((out)++) = (unsigned char)(((tout0) >> 8) & 255), *((out)++) = (unsigned char)(((tout0) >> 16) & 255), *((out)++) = (unsigned char)(((tout0) >> 24) & 255));
      (*((out)++) = (unsigned char)(((tout1)) & 255), *((out)++) = (unsigned char)(((tout1) >> 8) & 255), *((out)++) = (unsigned char)(((tout1) >> 16) & 255), *((out)++) = (unsigned char)(((tout1) >> 24) & 255));
    }
    if (l != -8) {
      {
        in += l + 8;
        tin0 = tin1 = 0;
        switch (l + 8) {
        case 8:
          tin1 = ((unsigned long)(*(.-(in)))) << 24;
        case 7:
          tin1 |= ((unsigned long)(*(.-(in)))) << 16;
        case 6:
          tin1 |= ((unsigned long)(*(.-(in)))) << 8;
        case 5:
          tin1 |= ((unsigned long)(*(.-(in))));
        case 4:
          tin0 = ((unsigned long)(*(.-(in)))) << 24;
        case 3:
          tin0 |= ((unsigned long)(*(.-(in)))) << 16;
        case 2:
          tin0 |= ((unsigned long)(*(.-(in)))) << 8;
        case 1:
          tin0 |= ((unsigned long)(*(.-(in))));
        }
      }
      ;
      tin0 ^= tout0;
      tin1 ^= tout1;
      tin[0] = tin0;
      tin[1] = tin1;
      DES_encrypt3((DES_LONG *)tin, ks1, ks2, ks3);
      tout0 = tin[0];
      tout1 = tin[1];
      (*((out)++) = (unsigned char)(((tout0)) & 255), *((out)++) = (unsigned char)(((tout0) >> 8) & 255), *((out)++) = (unsigned char)(((tout0) >> 16) & 255), *((out)++) = (unsigned char)(((tout0) >> 24) & 255));
      (*((out)++) = (unsigned char)(((tout1)) & 255), *((out)++) = (unsigned char)(((tout1) >> 8) & 255), *((out)++) = (unsigned char)(((tout1) >> 16) & 255), *((out)++) = (unsigned char)(((tout1) >> 24) & 255));
    }
    iv = &(*ivec)[0];
    (*((iv)++) = (unsigned char)(((tout0)) & 255), *((iv)++) = (unsigned char)(((tout0) >> 8) & 255), *((iv)++) = (unsigned char)(((tout0) >> 16) & 255), *((iv)++) = (unsigned char)(((tout0) >> 24) & 255));
    (*((iv)++) = (unsigned char)(((tout1)) & 255), *((iv)++) = (unsigned char)(((tout1) >> 8) & 255), *((iv)++) = (unsigned char)(((tout1) >> 16) & 255), *((iv)++) = (unsigned char)(((tout1) >> 24) & 255));
  } else {
    DES_LONG t0;
    DES_LONG t1;
    (xor0 = ((unsigned long)(*((iv)++))), xor0 |= (((unsigned long)(*((iv)++))) << 8), xor0 |= (((unsigned long)(*((iv)++))) << 16), xor0 |= (((unsigned long)(*((iv)++))) << 24));
    (xor1 = ((unsigned long)(*((iv)++))), xor1 |= (((unsigned long)(*((iv)++))) << 8), xor1 |= (((unsigned long)(*((iv)++))) << 16), xor1 |= (((unsigned long)(*((iv)++))) << 24));
    for (l -= 8; l >= 0; l -= 8) {
      (tin0 = ((unsigned long)(*((in)++))), tin0 |= (((unsigned long)(*((in)++))) << 8), tin0 |= (((unsigned long)(*((in)++))) << 16), tin0 |= (((unsigned long)(*((in)++))) << 24));
      (tin1 = ((unsigned long)(*((in)++))), tin1 |= (((unsigned long)(*((in)++))) << 8), tin1 |= (((unsigned long)(*((in)++))) << 16), tin1 |= (((unsigned long)(*((in)++))) << 24));
      t0 = tin0;
      t1 = tin1;
      tin[0] = tin0;
      tin[1] = tin1;
      DES_decrypt3((DES_LONG *)tin, ks1, ks2, ks3);
      tout0 = tin[0];
      tout1 = tin[1];
      tout0 ^= xor0;
      tout1 ^= xor1;
      (*((out)++) = (unsigned char)(((tout0)) & 255), *((out)++) = (unsigned char)(((tout0) >> 8) & 255), *((out)++) = (unsigned char)(((tout0) >> 16) & 255), *((out)++) = (unsigned char)(((tout0) >> 24) & 255));
      (*((out)++) = (unsigned char)(((tout1)) & 255), *((out)++) = (unsigned char)(((tout1) >> 8) & 255), *((out)++) = (unsigned char)(((tout1) >> 16) & 255), *((out)++) = (unsigned char)(((tout1) >> 24) & 255));
      xor0 = t0;
      xor1 = t1;
    }
    if (l != -8) {
      (tin0 = ((unsigned long)(*((in)++))), tin0 |= (((unsigned long)(*((in)++))) << 8), tin0 |= (((unsigned long)(*((in)++))) << 16), tin0 |= (((unsigned long)(*((in)++))) << 24));
      (tin1 = ((unsigned long)(*((in)++))), tin1 |= (((unsigned long)(*((in)++))) << 8), tin1 |= (((unsigned long)(*((in)++))) << 16), tin1 |= (((unsigned long)(*((in)++))) << 24));
      t0 = tin0;
      t1 = tin1;
      tin[0] = tin0;
      tin[1] = tin1;
      DES_decrypt3((DES_LONG *)tin, ks1, ks2, ks3);
      tout0 = tin[0];
      tout1 = tin[1];
      tout0 ^= xor0;
      tout1 ^= xor1;
      {
        out += l + 8;
        switch (l + 8) {
        case 8:
          *(.-(out)) = (unsigned char)(((tout1) >> 24) & 255);
        case 7:
          *(.-(out)) = (unsigned char)(((tout1) >> 16) & 255);
        case 6:
          *(.-(out)) = (unsigned char)(((tout1) >> 8) & 255);
        case 5:
          *(.-(out)) = (unsigned char)(((tout1)) & 255);
        case 4:
          *(.-(out)) = (unsigned char)(((tout0) >> 24) & 255);
        case 3:
          *(.-(out)) = (unsigned char)(((tout0) >> 16) & 255);
        case 2:
          *(.-(out)) = (unsigned char)(((tout0) >> 8) & 255);
        case 1:
          *(.-(out)) = (unsigned char)(((tout0)) & 255);
        }
      }
      ;
      xor0 = t0;
      xor1 = t1;
    }
    iv = &(*ivec)[0];
    (*((iv)++) = (unsigned char)(((xor0)) & 255), *((iv)++) = (unsigned char)(((xor0) >> 8) & 255), *((iv)++) = (unsigned char)(((xor0) >> 16) & 255), *((iv)++) = (unsigned char)(((xor0) >> 24) & 255));
    (*((iv)++) = (unsigned char)(((xor1)) & 255), *((iv)++) = (unsigned char)(((xor1) >> 8) & 255), *((iv)++) = (unsigned char)(((xor1) >> 16) & 255), *((iv)++) = (unsigned char)(((xor1) >> 24) & 255));
  }
  tin0 = tin1 = tout0 = tout1 = xor0 = xor1 = 0;
  tin[0] = tin[1] = 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoDes.DesEnc
