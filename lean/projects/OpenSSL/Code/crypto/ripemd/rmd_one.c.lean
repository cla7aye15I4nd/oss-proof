import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRipemd.RmdOne

open C99

c_tu_begin sourceTU "crypto/ripemd/rmd_one.c"


c_typedef unsigned long size_t;

c_typedef unsigned int RIPEMD160_LONG;

c_struct RIPEMD160state_st {
  RIPEMD160_LONG A;
  RIPEMD160_LONG B;
  RIPEMD160_LONG C;
  RIPEMD160_LONG D;
  RIPEMD160_LONG E;
  RIPEMD160_LONG Nl;
  RIPEMD160_LONG Nh;
  RIPEMD160_LONG data[16];
  unsigned int num;
};

c_typedef struct RIPEMD160state_st RIPEMD160_CTX;

c_proto extern int RIPEMD160_Init(RIPEMD160_CTX * c);

c_proto extern int RIPEMD160_Update(RIPEMD160_CTX * c, const void * data, size_t len);

c_proto extern int RIPEMD160_Final(unsigned char * md, RIPEMD160_CTX * c);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_fn unsigned char * RIPEMD160(const unsigned char * d, size_t n, unsigned char * md) {
  RIPEMD160_CTX c;
  static unsigned char m[20];
  if (md == ((void *)0))
    md = m;
  if (!RIPEMD160_Init(&c))
    return ((void *)0);
  RIPEMD160_Update(&c, d, n);
  RIPEMD160_Final(md, &c);
  OPENSSL_cleanse(&c, (sizeof((c))));
  return md;
}

c_tu_end sourceTU

end OpenSSL.CryptoRipemd.RmdOne
