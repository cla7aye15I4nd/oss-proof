import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoSha.Sha1One

open C99

c_tu_begin sourceTU "crypto/sha/sha1_one.c"


c_typedef unsigned long size_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_typedef unsigned int SHA_LONG;

c_struct SHAstate_st {
  SHA_LONG h0;
  SHA_LONG h1;
  SHA_LONG h2;
  SHA_LONG h3;
  SHA_LONG h4;
  SHA_LONG Nl;
  SHA_LONG Nh;
  SHA_LONG data[16];
  unsigned int num;
};

c_typedef struct SHAstate_st SHA_CTX;

c_proto extern int SHA1_Init(SHA_CTX * c);

c_proto extern int SHA1_Update(SHA_CTX * c, const void * data, size_t len);

c_proto extern int SHA1_Final(unsigned char * md, SHA_CTX * c);

c_proto int EVP_Q_digest(OSSL_LIB_CTX * libctx, const char * name, const char * propq, const void * data, size_t datalen, unsigned char * md, size_t * mdlen);

c_fn unsigned char * ossl_sha1(const unsigned char * d, size_t n, unsigned char * md) {
  SHA_CTX c;
  static unsigned char m[20];
  if (md == ((void *)0))
    md = m;
  if (!SHA1_Init(&c))
    return ((void *)0);
  SHA1_Update(&c, d, n);
  SHA1_Final(md, &c);
  OPENSSL_cleanse(&c, (sizeof((c))));
  return md;
}

c_fn unsigned char * SHA1(const unsigned char * d, size_t n, unsigned char * md) {
  static unsigned char m[20];
  if (md == ((void *)0))
    md = m;
  return EVP_Q_digest(((void *)0), "SHA1", ((void *)0), d, n, md, ((void *)0)) ? md : ((void *)0);
}

c_fn unsigned char * SHA224(const unsigned char * d, size_t n, unsigned char * md) {
  static unsigned char m[28];
  if (md == ((void *)0))
    md = m;
  return EVP_Q_digest(((void *)0), "SHA224", ((void *)0), d, n, md, ((void *)0)) ? md : ((void *)0);
}

c_fn unsigned char * SHA256(const unsigned char * d, size_t n, unsigned char * md) {
  static unsigned char m[32];
  if (md == ((void *)0))
    md = m;
  return EVP_Q_digest(((void *)0), "SHA256", ((void *)0), d, n, md, ((void *)0)) ? md : ((void *)0);
}

c_fn unsigned char * SHA384(const unsigned char * d, size_t n, unsigned char * md) {
  static unsigned char m[48];
  if (md == ((void *)0))
    md = m;
  return EVP_Q_digest(((void *)0), "SHA384", ((void *)0), d, n, md, ((void *)0)) ? md : ((void *)0);
}

c_fn unsigned char * SHA512(const unsigned char * d, size_t n, unsigned char * md) {
  static unsigned char m[64];
  if (md == ((void *)0))
    md = m;
  return EVP_Q_digest(((void *)0), "SHA512", ((void *)0), d, n, md, ((void *)0)) ? md : ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoSha.Sha1One
