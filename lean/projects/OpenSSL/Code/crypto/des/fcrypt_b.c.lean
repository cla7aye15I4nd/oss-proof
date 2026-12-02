import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDes.FcryptB

open C99

c_tu_begin sourceTU "crypto/des/fcrypt_b.c"

c_typedef unsigned int DES_LONG;

c_typedef unsigned char DES_cblock[8];

c_struct DES_ks {
  union {
    DES_cblock cblock;
    DES_LONG deslong[2];
  } ks[16];
};

c_typedef struct DES_ks DES_key_schedule;

c_global extern const DES_LONG DES_SPtrans[8][64];

c_fn void fcrypt_body(DES_LONG * out, DES_key_schedule * ks, DES_LONG Eswap0, DES_LONG Eswap1) {
  DES_LONG l;
  DES_LONG r;
  DES_LONG t;
  DES_LONG u;
  DES_LONG * s;
  int j;
  DES_LONG E0;
  DES_LONG E1;
  l = 0;
  r = 0;
  s = (DES_LONG *)ks;
  E0 = Eswap0;
  E1 = Eswap1;
  for (j = 0; j < 25; j++) {
    {
      {
        DES_LONG tmp;
        t = r ^ (r >> 16L);
        u = t & E0;
        t &= E1;
        tmp = (u << 16);
        u ^= r ^ s[0];
        u ^= tmp;
        tmp = (t << 16);
        t ^= r ^ s[0 + 1];
        t ^= tmp;
      }
      ;
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      {
        DES_LONG tmp;
        t = l ^ (l >> 16L);
        u = t & E0;
        t &= E1;
        tmp = (u << 16);
        u ^= l ^ s[2];
        u ^= tmp;
        tmp = (t << 16);
        t ^= l ^ s[2 + 1];
        t ^= tmp;
      }
      ;
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      {
        DES_LONG tmp;
        t = r ^ (r >> 16L);
        u = t & E0;
        t &= E1;
        tmp = (u << 16);
        u ^= r ^ s[4];
        u ^= tmp;
        tmp = (t << 16);
        t ^= r ^ s[4 + 1];
        t ^= tmp;
      }
      ;
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      {
        DES_LONG tmp;
        t = l ^ (l >> 16L);
        u = t & E0;
        t &= E1;
        tmp = (u << 16);
        u ^= l ^ s[6];
        u ^= tmp;
        tmp = (t << 16);
        t ^= l ^ s[6 + 1];
        t ^= tmp;
      }
      ;
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      {
        DES_LONG tmp;
        t = r ^ (r >> 16L);
        u = t & E0;
        t &= E1;
        tmp = (u << 16);
        u ^= r ^ s[8];
        u ^= tmp;
        tmp = (t << 16);
        t ^= r ^ s[8 + 1];
        t ^= tmp;
      }
      ;
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      {
        DES_LONG tmp;
        t = l ^ (l >> 16L);
        u = t & E0;
        t &= E1;
        tmp = (u << 16);
        u ^= l ^ s[10];
        u ^= tmp;
        tmp = (t << 16);
        t ^= l ^ s[10 + 1];
        t ^= tmp;
      }
      ;
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      {
        DES_LONG tmp;
        t = r ^ (r >> 16L);
        u = t & E0;
        t &= E1;
        tmp = (u << 16);
        u ^= r ^ s[12];
        u ^= tmp;
        tmp = (t << 16);
        t ^= r ^ s[12 + 1];
        t ^= tmp;
      }
      ;
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      {
        DES_LONG tmp;
        t = l ^ (l >> 16L);
        u = t & E0;
        t &= E1;
        tmp = (u << 16);
        u ^= l ^ s[14];
        u ^= tmp;
        tmp = (t << 16);
        t ^= l ^ s[14 + 1];
        t ^= tmp;
      }
      ;
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      {
        DES_LONG tmp;
        t = r ^ (r >> 16L);
        u = t & E0;
        t &= E1;
        tmp = (u << 16);
        u ^= r ^ s[16];
        u ^= tmp;
        tmp = (t << 16);
        t ^= r ^ s[16 + 1];
        t ^= tmp;
      }
      ;
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      {
        DES_LONG tmp;
        t = l ^ (l >> 16L);
        u = t & E0;
        t &= E1;
        tmp = (u << 16);
        u ^= l ^ s[18];
        u ^= tmp;
        tmp = (t << 16);
        t ^= l ^ s[18 + 1];
        t ^= tmp;
      }
      ;
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      {
        DES_LONG tmp;
        t = r ^ (r >> 16L);
        u = t & E0;
        t &= E1;
        tmp = (u << 16);
        u ^= r ^ s[20];
        u ^= tmp;
        tmp = (t << 16);
        t ^= r ^ s[20 + 1];
        t ^= tmp;
      }
      ;
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      {
        DES_LONG tmp;
        t = l ^ (l >> 16L);
        u = t & E0;
        t &= E1;
        tmp = (u << 16);
        u ^= l ^ s[22];
        u ^= tmp;
        tmp = (t << 16);
        t ^= l ^ s[22 + 1];
        t ^= tmp;
      }
      ;
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      {
        DES_LONG tmp;
        t = r ^ (r >> 16L);
        u = t & E0;
        t &= E1;
        tmp = (u << 16);
        u ^= r ^ s[24];
        u ^= tmp;
        tmp = (t << 16);
        t ^= r ^ s[24 + 1];
        t ^= tmp;
      }
      ;
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      {
        DES_LONG tmp;
        t = l ^ (l >> 16L);
        u = t & E0;
        t &= E1;
        tmp = (u << 16);
        u ^= l ^ s[26];
        u ^= tmp;
        tmp = (t << 16);
        t ^= l ^ s[26 + 1];
        t ^= tmp;
      }
      ;
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      {
        DES_LONG tmp;
        t = r ^ (r >> 16L);
        u = t & E0;
        t &= E1;
        tmp = (u << 16);
        u ^= r ^ s[28];
        u ^= tmp;
        tmp = (t << 16);
        t ^= r ^ s[28 + 1];
        t ^= tmp;
      }
      ;
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      l ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    {
      {
        DES_LONG tmp;
        t = l ^ (l >> 16L);
        u = t & E0;
        t &= E1;
        tmp = (u << 16);
        u ^= l ^ s[30];
        u ^= tmp;
        tmp = (t << 16);
        t ^= l ^ s[30 + 1];
        t ^= tmp;
      }
      ;
      t = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(4), "0"(t) : "cc"); ret; });
      r ^= DES_SPtrans[0][(u >> 2L) & 63] ^ DES_SPtrans[2][(u >> 10L) & 63] ^ DES_SPtrans[4][(u >> 18L) & 63] ^ DES_SPtrans[6][(u >> 26L) & 63] ^ DES_SPtrans[1][(t >> 2L) & 63] ^ DES_SPtrans[3][(t >> 10L) & 63] ^ DES_SPtrans[5][(t >> 18L) & 63] ^ DES_SPtrans[7][(t >> 26L) & 63];
    }
    ;
    t = l;
    l = r;
    r = t;
  }
  l = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(3), "0"(l) : "cc"); ret; }) & 4294967295L;
  r = __c_stmt_expr({ unsigned int ret; __asm__("rorl %1,%0" : "=r"(ret) : "I"(3), "0"(r) : "cc"); ret; }) & 4294967295L;
  ((t) = ((((l) >> (1)) ^ (r)) & (1431655765L)), (r) ^= (t), (l) ^= ((t) << (1)));
  ((t) = ((((r) >> (8)) ^ (l)) & (16711935L)), (l) ^= (t), (r) ^= ((t) << (8)));
  ((t) = ((((l) >> (2)) ^ (r)) & (858993459L)), (r) ^= (t), (l) ^= ((t) << (2)));
  ((t) = ((((r) >> (16)) ^ (l)) & (65535L)), (l) ^= (t), (r) ^= ((t) << (16)));
  ((t) = ((((l) >> (4)) ^ (r)) & (252645135L)), (r) ^= (t), (l) ^= ((t) << (4)));
  out[0] = r;
  out[1] = l;
}

c_tu_end sourceTU

end OpenSSL.CryptoDes.FcryptB
