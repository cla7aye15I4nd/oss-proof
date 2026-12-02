import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoMdc2.Mdc2One

open C99

c_tu_begin sourceTU "crypto/mdc2/mdc2_one.c"


c_typedef unsigned long size_t;

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_typedef unsigned char DES_cblock[8];

c_struct mdc2_ctx_st {
  unsigned int num;
  unsigned char data[8];
  DES_cblock h;
  DES_cblock hh;
  unsigned int pad_type;
};

c_typedef struct mdc2_ctx_st MDC2_CTX;

c_proto extern int MDC2_Init(MDC2_CTX * c);

c_proto extern int MDC2_Update(MDC2_CTX * c, const unsigned char * data, size_t len);

c_proto extern int MDC2_Final(unsigned char * md, MDC2_CTX * c);

c_fn unsigned char * MDC2(const unsigned char * d, size_t n, unsigned char * md) {
  MDC2_CTX c;
  static unsigned char m[16];
  if (md == ((void *)0))
    md = m;
  if (!MDC2_Init(&c))
    return ((void *)0);
  MDC2_Update(&c, d, n);
  MDC2_Final(md, &c);
  OPENSSL_cleanse(&c, (sizeof((c))));
  return md;
}

c_tu_end sourceTU

end OpenSSL.CryptoMdc2.Mdc2One
