import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDes.Fcrypt

open C99

c_tu_begin sourceTU "crypto/des/fcrypt.c"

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

c_proto extern char * DES_fcrypt(const char * buf, const char * salt, char * ret);

c_proto extern void DES_set_key_unchecked(const_DES_cblock * key, DES_key_schedule * schedule);

c_proto void fcrypt_body(DES_LONG * out, DES_key_schedule * ks, DES_LONG Eswap0, DES_LONG Eswap1);

c_global static const unsigned char con_salt[128] = {
  210, 211, 212, 213, 214, 215, 216, 217,
  218, 219, 220, 221, 222, 223, 224, 225,
  226, 227, 228, 229, 230, 231, 232, 233,
  234, 235, 236, 237, 238, 239, 240, 241,
  242, 243, 244, 245, 246, 247, 248, 249,
  250, 251, 252, 253, 254, 255, 0, 1,
  2, 3, 4, 5, 6, 7, 8, 9,
  10, 11, 5, 6, 7, 8, 9, 10,
  11, 12, 13, 14, 15, 16, 17, 18,
  19, 20, 21, 22, 23, 24, 25, 26,
  27, 28, 29, 30, 31, 32, 33, 34,
  35, 36, 37, 32, 33, 34, 35, 36,
  37, 38, 39, 40, 41, 42, 43, 44,
  45, 46, 47, 48, 49, 50, 51, 52,
  53, 54, 55, 56, 57, 58, 59, 60,
  61, 62, 63, 64, 65, 66, 67, 68
};

c_global static const unsigned char cov_2char[64] = {
  46, 47, 48, 49, 50, 51, 52, 53,
  54, 55, 56, 57, 65, 66, 67, 68,
  69, 70, 71, 72, 73, 74, 75, 76,
  77, 78, 79, 80, 81, 82, 83, 84,
  85, 86, 87, 88, 89, 90, 97, 98,
  99, 100, 101, 102, 103, 104, 105, 106,
  107, 108, 109, 110, 111, 112, 113, 114,
  115, 116, 117, 118, 119, 120, 121, 122
};

c_fn char * DES_crypt(const char * buf, const char * salt) {
  static char buff[14];
  return DES_fcrypt(buf, salt, buff);
}

c_fn char * DES_fcrypt(const char * buf, const char * salt, char * ret) {
  unsigned int i;
  unsigned int j;
  unsigned int x;
  unsigned int y;
  DES_LONG Eswap0;
  DES_LONG Eswap1;
  DES_LONG out[2];
  DES_LONG ll;
  DES_cblock key;
  DES_key_schedule ks;
  unsigned char bb[9];
  unsigned char * b = bb;
  unsigned char c;
  unsigned char u;
  x = ret[0] = salt[0];
  if (x == 0 || x >= (sizeof((con_salt))))
    return ((void *)0);
  Eswap0 = con_salt[x] << 2;
  x = ret[1] = salt[1];
  if (x == 0 || x >= (sizeof((con_salt))))
    return ((void *)0);
  Eswap1 = con_salt[x] << 6;
  for (i = 0; i < 8; i++) {
    c = *(buf++);
    if (!c)
      break;
    key[i] = (c << 1);
  }
  for (; i < 8; i++)
    key[i] = 0;
  DES_set_key_unchecked(&key, &ks);
  fcrypt_body(&(out[0]), &ks, Eswap0, Eswap1);
  ll = out[0];
  (*((b)++) = (unsigned char)(((ll)) & 255), *((b)++) = (unsigned char)(((ll) >> 8) & 255), *((b)++) = (unsigned char)(((ll) >> 16) & 255), *((b)++) = (unsigned char)(((ll) >> 24) & 255));
  ll = out[1];
  (*((b)++) = (unsigned char)(((ll)) & 255), *((b)++) = (unsigned char)(((ll) >> 8) & 255), *((b)++) = (unsigned char)(((ll) >> 16) & 255), *((b)++) = (unsigned char)(((ll) >> 24) & 255));
  y = 0;
  u = 128;
  bb[8] = 0;
  for (i = 2; i < 13; i++) {
    c = 0;
    for (j = 0; j < 6; j++) {
      c <<= 1;
      if (bb[y] & u)
        c |= 1;
      u >>= 1;
      if (!u) {
        y++;
        u = 128;
      }
    }
    ret[i] = cov_2char[c];
  }
  ret[13] = '\x00';
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoDes.Fcrypt
