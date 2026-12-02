import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoSha.Sha1dgst

open C99

c_tu_begin sourceTU "crypto/sha/sha1dgst.c"


c_typedef unsigned long size_t;

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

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

c_proto void sha1_block_data_order(SHA_CTX * c, const void * p, size_t num);

c_proto int SHA1_Update_thunk(void * cp, const unsigned char * data_, size_t len);

c_fn int SHA1_Update_thunk(void * cp, const unsigned char * data_, size_t len) {
  SHA_CTX * c = (SHA_CTX *)cp;
  const unsigned char * data = data_;
  unsigned char * p;
  SHA_LONG l;
  size_t n;
  if (__builtin_expect(!!(len == 0), 0))
    return 1;
  l = (c->Nl + (((SHA_LONG)len) << 3)) & 4294967295UL;
  if (__builtin_expect(!!(l < c->Nl), 0))
    c->Nh++;
  c->Nh += (SHA_LONG)(len >> 29);
  c->Nl = l;
  n = c->num;
  if (__builtin_expect(!!(n != 0), 1)) {
    p = (unsigned char *)c->data;
    if (len >= (16 * 4) || len + n >= (16 * 4)) {
      memcpy(p + n, data, (16 * 4) - n);
      sha1_block_data_order(c, p, 1);
      n = (16 * 4) - n;
      data += n;
      len -= n;
      c->num = 0;
      memset(p, 0, (16 * 4));
    } else {
      memcpy(p + n, data, len);
      c->num += (unsigned int)len;
      return 1;
    }
  }
  n = len / (16 * 4);
  if (n > 0) {
    sha1_block_data_order(c, data, n);
    n *= (16 * 4);
    data += n;
    len -= n;
  }
  if (len != 0) {
    p = (unsigned char *)c->data;
    c->num = (unsigned int)len;
    memcpy(p, data, len);
  }
  return 1;
}

c_fn void SHA1_Transform(SHA_CTX * c, const unsigned char * data) {
  sha1_block_data_order(c, data, 1);
}

c_fn int SHA1_Final(unsigned char * md, SHA_CTX * c) {
  unsigned char * p = (unsigned char *)c->data;
  size_t n = c->num;
  p[n] = 128;
  n++;
  if (n > ((16 * 4) - 8)) {
    memset(p + n, 0, (16 * 4) - n);
    n = 0;
    sha1_block_data_order(c, p, 1);
  }
  memset(p + n, 0, (16 * 4) - 8 - n);
  p += (16 * 4) - 8;
  (void)(*((p)++) = (unsigned char)(((c->Nh) >> 24) & 255), *((p)++) = (unsigned char)(((c->Nh) >> 16) & 255), *((p)++) = (unsigned char)(((c->Nh) >> 8) & 255), *((p)++) = (unsigned char)(((c->Nh)) & 255), c->Nh);
  (void)(*((p)++) = (unsigned char)(((c->Nl) >> 24) & 255), *((p)++) = (unsigned char)(((c->Nl) >> 16) & 255), *((p)++) = (unsigned char)(((c->Nl) >> 8) & 255), *((p)++) = (unsigned char)(((c->Nl)) & 255), c->Nl);
  p -= (16 * 4);
  sha1_block_data_order(c, p, 1);
  c->num = 0;
  OPENSSL_cleanse(p, (16 * 4));
  do {
    unsigned long ll;
    ll = (c)->h0;
    (void)(*(((md))++) = (unsigned char)(((ll) >> 24) & 255), *(((md))++) = (unsigned char)(((ll) >> 16) & 255), *(((md))++) = (unsigned char)(((ll) >> 8) & 255), *(((md))++) = (unsigned char)(((ll)) & 255), ll);
    ll = (c)->h1;
    (void)(*(((md))++) = (unsigned char)(((ll) >> 24) & 255), *(((md))++) = (unsigned char)(((ll) >> 16) & 255), *(((md))++) = (unsigned char)(((ll) >> 8) & 255), *(((md))++) = (unsigned char)(((ll)) & 255), ll);
    ll = (c)->h2;
    (void)(*(((md))++) = (unsigned char)(((ll) >> 24) & 255), *(((md))++) = (unsigned char)(((ll) >> 16) & 255), *(((md))++) = (unsigned char)(((ll) >> 8) & 255), *(((md))++) = (unsigned char)(((ll)) & 255), ll);
    ll = (c)->h3;
    (void)(*(((md))++) = (unsigned char)(((ll) >> 24) & 255), *(((md))++) = (unsigned char)(((ll) >> 16) & 255), *(((md))++) = (unsigned char)(((ll) >> 8) & 255), *(((md))++) = (unsigned char)(((ll)) & 255), ll);
    ll = (c)->h4;
    (void)(*(((md))++) = (unsigned char)(((ll) >> 24) & 255), *(((md))++) = (unsigned char)(((ll) >> 16) & 255), *(((md))++) = (unsigned char)(((ll) >> 8) & 255), *(((md))++) = (unsigned char)(((ll)) & 255), ll);
  } while (0);
  return 1;
}

c_fn int SHA1_Update(SHA_CTX * c, const void * data, size_t len) {
  return SHA1_Update_thunk((void *)c, (const unsigned char *)data, len);
}

c_fn int SHA1_Init(SHA_CTX * c) {
  memset(c, 0, (sizeof((*c))));
  c->h0 = 1732584193UL;
  c->h1 = 4023233417UL;
  c->h2 = 2562383102UL;
  c->h3 = 271733878UL;
  c->h4 = 3285377520UL;
  return 1;
}

c_fn int ossl_sha1_ctrl(SHA_CTX * sha1, int cmd, int mslen, void * ms) {
  unsigned char padtmp[40];
  unsigned char sha1tmp[20];
  if (cmd != 29)
    return -2;
  if (sha1 == ((void *)0))
    return 0;
  if (mslen != 48)
    return 0;
  if (SHA1_Update(sha1, ms, mslen) <= 0)
    return 0;
  memset(padtmp, 54, (sizeof((padtmp))));
  if (!SHA1_Update(sha1, padtmp, (sizeof((padtmp)))))
    return 0;
  if (!SHA1_Final(sha1tmp, sha1))
    return 0;
  if (!SHA1_Init(sha1))
    return 0;
  if (SHA1_Update(sha1, ms, mslen) <= 0)
    return 0;
  memset(padtmp, 92, (sizeof((padtmp))));
  if (!SHA1_Update(sha1, padtmp, (sizeof((padtmp)))))
    return 0;
  if (!SHA1_Update(sha1, sha1tmp, (sizeof((sha1tmp)))))
    return 0;
  OPENSSL_cleanse(sha1tmp, (sizeof((sha1tmp))));
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoSha.Sha1dgst
