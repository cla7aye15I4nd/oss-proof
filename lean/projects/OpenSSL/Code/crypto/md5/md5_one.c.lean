import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoMd5.Md5One

open C99

c_tu_begin sourceTU "crypto/md5/md5_one.c"


c_typedef unsigned long size_t;

c_typedef unsigned int MD5_LONG;

c_struct MD5state_st {
  MD5_LONG A;
  MD5_LONG B;
  MD5_LONG C;
  MD5_LONG D;
  MD5_LONG Nl;
  MD5_LONG Nh;
  MD5_LONG data[16];
  unsigned int num;
};

c_typedef struct MD5state_st MD5_CTX;

c_proto extern int MD5_Init(MD5_CTX * c);

c_proto extern int MD5_Update(MD5_CTX * c, const void * data, size_t len);

c_proto extern int MD5_Final(unsigned char * md, MD5_CTX * c);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_fn unsigned char * MD5(const unsigned char * d, size_t n, unsigned char * md) {
  MD5_CTX c;
  static unsigned char m[16];
  if (md == ((void *)0))
    md = m;
  if (!MD5_Init(&c))
    return ((void *)0);
  MD5_Update(&c, d, n);
  MD5_Final(md, &c);
  OPENSSL_cleanse(&c, (sizeof((c))));
  return md;
}

c_tu_end sourceTU

end OpenSSL.CryptoMd5.Md5One
