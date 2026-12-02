import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoSha.Sha256

open C99

c_tu_begin sourceTU "crypto/sha/sha256.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_typedef unsigned int SHA_LONG;

c_struct SHA256state_st {
  SHA_LONG h[8];
  SHA_LONG Nl;
  SHA_LONG Nh;
  SHA_LONG data[16];
  unsigned int num;
  unsigned int md_len;
};

c_typedef struct SHA256state_st SHA256_CTX;

c_proto extern int SHA256_Init(SHA256_CTX * c);

c_proto extern int SHA256_Update(SHA256_CTX * c, const void * data, size_t len);

c_proto extern int SHA256_Final(unsigned char * md, SHA256_CTX * c);

c_fn int SHA224_Init(SHA256_CTX * c) {
  memset(c, 0, (sizeof((*c))));
  c->h[0] = 3238371032UL;
  c->h[1] = 914150663UL;
  c->h[2] = 812702999UL;
  c->h[3] = 4144912697UL;
  c->h[4] = 4290775857UL;
  c->h[5] = 1750603025UL;
  c->h[6] = 1694076839UL;
  c->h[7] = 3204075428UL;
  c->md_len = 28;
  return 1;
}

c_fn int SHA256_Init(SHA256_CTX * c) {
  memset(c, 0, (sizeof((*c))));
  c->h[0] = 1779033703UL;
  c->h[1] = 3144134277UL;
  c->h[2] = 1013904242UL;
  c->h[3] = 2773480762UL;
  c->h[4] = 1359893119UL;
  c->h[5] = 2600822924UL;
  c->h[6] = 528734635UL;
  c->h[7] = 1541459225UL;
  c->md_len = 32;
  return 1;
}

c_fn int ossl_sha256_192_init(SHA256_CTX * c) {
  SHA256_Init(c);
  c->md_len = 24;
  return 1;
}

c_fn int SHA224_Update(SHA256_CTX * c, const void * data, size_t len) {
  return SHA256_Update(c, data, len);
}

c_fn int SHA224_Final(unsigned char * md, SHA256_CTX * c) {
  return SHA256_Final(md, c);
}

c_proto void sha256_block_data_order(SHA256_CTX * ctx, const void * in, size_t num);

c_proto int SHA256_Update_thunk(void * cp, const unsigned char * data_, size_t len);

c_fn int SHA256_Update_thunk(void * cp, const unsigned char * data_, size_t len) {
  SHA256_CTX * c = (SHA256_CTX *)cp;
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
      sha256_block_data_order(c, p, 1);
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
    sha256_block_data_order(c, data, n);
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

c_fn void SHA256_Transform(SHA256_CTX * c, const unsigned char * data) {
  sha256_block_data_order(c, data, 1);
}

c_fn int SHA256_Final(unsigned char * md, SHA256_CTX * c) {
  unsigned char * p = (unsigned char *)c->data;
  size_t n = c->num;
  p[n] = 128;
  n++;
  if (n > ((16 * 4) - 8)) {
    memset(p + n, 0, (16 * 4) - n);
    n = 0;
    sha256_block_data_order(c, p, 1);
  }
  memset(p + n, 0, (16 * 4) - 8 - n);
  p += (16 * 4) - 8;
  (void)(*((p)++) = (unsigned char)(((c->Nh) >> 24) & 255), *((p)++) = (unsigned char)(((c->Nh) >> 16) & 255), *((p)++) = (unsigned char)(((c->Nh) >> 8) & 255), *((p)++) = (unsigned char)(((c->Nh)) & 255), c->Nh);
  (void)(*((p)++) = (unsigned char)(((c->Nl) >> 24) & 255), *((p)++) = (unsigned char)(((c->Nl) >> 16) & 255), *((p)++) = (unsigned char)(((c->Nl) >> 8) & 255), *((p)++) = (unsigned char)(((c->Nl)) & 255), c->Nl);
  p -= (16 * 4);
  sha256_block_data_order(c, p, 1);
  c->num = 0;
  OPENSSL_cleanse(p, (16 * 4));
  do {
    unsigned long ll;
    unsigned int nn;
    switch ((c)->md_len) {
    case 24:
      for (nn = 0; nn < 24 / 4; nn++) {
        ll = (c)->h[nn];
        (void)(*(((md))++) = (unsigned char)(((ll) >> 24) & 255), *(((md))++) = (unsigned char)(((ll) >> 16) & 255), *(((md))++) = (unsigned char)(((ll) >> 8) & 255), *(((md))++) = (unsigned char)(((ll)) & 255), ll);
      }
    break;
    case 28:
      for (nn = 0; nn < 28 / 4; nn++) {
        ll = (c)->h[nn];
        (void)(*(((md))++) = (unsigned char)(((ll) >> 24) & 255), *(((md))++) = (unsigned char)(((ll) >> 16) & 255), *(((md))++) = (unsigned char)(((ll) >> 8) & 255), *(((md))++) = (unsigned char)(((ll)) & 255), ll);
      }
    break;
    case 32:
      for (nn = 0; nn < 32 / 4; nn++) {
        ll = (c)->h[nn];
        (void)(*(((md))++) = (unsigned char)(((ll) >> 24) & 255), *(((md))++) = (unsigned char)(((ll) >> 16) & 255), *(((md))++) = (unsigned char)(((ll) >> 8) & 255), *(((md))++) = (unsigned char)(((ll)) & 255), ll);
      }
    break;
    default:
      if ((c)->md_len > 32)
        return 0;
    for (nn = 0; nn < (c)->md_len / 4; nn++) {
      ll = (c)->h[nn];
      (void)(*(((md))++) = (unsigned char)(((ll) >> 24) & 255), *(((md))++) = (unsigned char)(((ll) >> 16) & 255), *(((md))++) = (unsigned char)(((ll) >> 8) & 255), *(((md))++) = (unsigned char)(((ll)) & 255), ll);
    }
    break;
    }
  } while (0);
  return 1;
}

c_fn int SHA256_Update(SHA256_CTX * ctx, const void * data, size_t sz) {
  return SHA256_Update_thunk((void *)ctx, (const unsigned char *)data, sz);
}

c_tu_end sourceTU

end OpenSSL.CryptoSha.Sha256
