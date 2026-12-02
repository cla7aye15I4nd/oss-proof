import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoMd5.Md5Sha1

open C99

c_tu_begin sourceTU "crypto/md5/md5_sha1.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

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

c_struct md5_sha1_st {
  MD5_CTX md5;
  SHA_CTX sha1;
};

c_typedef struct md5_sha1_st MD5_SHA1_CTX;

c_proto int ossl_md5_sha1_init(MD5_SHA1_CTX * mctx);

c_proto int ossl_md5_sha1_update(MD5_SHA1_CTX * mctx, const void * data, size_t count);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_fn int ossl_md5_sha1_init(MD5_SHA1_CTX * mctx) {
  if (!MD5_Init(&mctx->md5))
    return 0;
  return SHA1_Init(&mctx->sha1);
}

c_fn int ossl_md5_sha1_update(MD5_SHA1_CTX * mctx, const void * data, size_t count) {
  if (!MD5_Update(&mctx->md5, data, count))
    return 0;
  return SHA1_Update(&mctx->sha1, data, count);
}

c_fn int ossl_md5_sha1_final(unsigned char * md, MD5_SHA1_CTX * mctx) {
  if (!MD5_Final(md, &mctx->md5))
    return 0;
  return SHA1_Final(md + 16, &mctx->sha1);
}

c_fn int ossl_md5_sha1_ctrl(MD5_SHA1_CTX * mctx, int cmd, int mslen, void * ms) {
  unsigned char padtmp[48];
  unsigned char md5tmp[16];
  unsigned char sha1tmp[20];
  if (cmd != 29)
    return -2;
  if (mctx == ((void *)0))
    return 0;
  if (mslen != 48)
    return 0;
  if (ossl_md5_sha1_update(mctx, ms, mslen) <= 0)
    return 0;
  memset(padtmp, 54, (sizeof((padtmp))));
  if (!MD5_Update(&mctx->md5, padtmp, (sizeof((padtmp)))))
    return 0;
  if (!MD5_Final(md5tmp, &mctx->md5))
    return 0;
  if (!SHA1_Update(&mctx->sha1, padtmp, 40))
    return 0;
  if (!SHA1_Final(sha1tmp, &mctx->sha1))
    return 0;
  if (!ossl_md5_sha1_init(mctx))
    return 0;
  if (ossl_md5_sha1_update(mctx, ms, mslen) <= 0)
    return 0;
  memset(padtmp, 92, (sizeof((padtmp))));
  if (!MD5_Update(&mctx->md5, padtmp, (sizeof((padtmp)))))
    return 0;
  if (!MD5_Update(&mctx->md5, md5tmp, (sizeof((md5tmp)))))
    return 0;
  if (!SHA1_Update(&mctx->sha1, padtmp, 40))
    return 0;
  if (!SHA1_Update(&mctx->sha1, sha1tmp, (sizeof((sha1tmp)))))
    return 0;
  OPENSSL_cleanse(md5tmp, (sizeof((md5tmp))));
  OPENSSL_cleanse(sha1tmp, (sizeof((sha1tmp))));
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoMd5.Md5Sha1
