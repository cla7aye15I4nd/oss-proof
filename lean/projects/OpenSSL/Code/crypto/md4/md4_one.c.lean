import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoMd4.Md4One

open C99

c_tu_begin sourceTU "crypto/md4/md4_one.c"


c_typedef unsigned long size_t;

c_typedef unsigned int MD4_LONG;

c_struct MD4state_st {
  MD4_LONG A;
  MD4_LONG B;
  MD4_LONG C;
  MD4_LONG D;
  MD4_LONG Nl;
  MD4_LONG Nh;
  MD4_LONG data[16];
  unsigned int num;
};

c_typedef struct MD4state_st MD4_CTX;

c_proto extern int MD4_Init(MD4_CTX * c);

c_proto extern int MD4_Update(MD4_CTX * c, const void * data, size_t len);

c_proto extern int MD4_Final(unsigned char * md, MD4_CTX * c);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_fn unsigned char * MD4(const unsigned char * d, size_t n, unsigned char * md) {
  MD4_CTX c;
  static unsigned char m[16];
  if (md == ((void *)0))
    md = m;
  if (!MD4_Init(&c))
    return ((void *)0);
  MD4_Update(&c, d, n);
  MD4_Final(md, &c);
  OPENSSL_cleanse(&c, (sizeof((c))));
  return md;
}

c_tu_end sourceTU

end OpenSSL.CryptoMd4.Md4One
