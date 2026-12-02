import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoMd5.Md5Dgst

open C99

c_tu_begin sourceTU "crypto/md5/md5_dgst.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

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

c_proto void ossl_md5_block_asm_data_order(MD5_CTX * c, const void * p, size_t num);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_fn int MD5_Update(MD5_CTX * c, const void * data_, size_t len) {
  const unsigned char * data = data_;
  unsigned char * p;
  MD5_LONG l;
  size_t n;
  if (__builtin_expect(!!(len == 0), 0))
    return 1;
  l = (c->Nl + (((MD5_LONG)len) << 3)) & 4294967295UL;
  if (__builtin_expect(!!(l < c->Nl), 0))
    c->Nh++;
  c->Nh += (MD5_LONG)(len >> 29);
  c->Nl = l;
  n = c->num;
  if (__builtin_expect(!!(n != 0), 1)) {
    p = (unsigned char *)c->data;
    if (len >= 64 || len + n >= 64) {
      memcpy(p + n, data, 64 - n);
      ossl_md5_block_asm_data_order(c, p, 1);
      n = 64 - n;
      data += n;
      len -= n;
      c->num = 0;
      memset(p, 0, 64);
    } else {
      memcpy(p + n, data, len);
      c->num += (unsigned int)len;
      return 1;
    }
  }
  n = len / 64;
  if (n > 0) {
    ossl_md5_block_asm_data_order(c, data, n);
    n *= 64;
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

c_fn void MD5_Transform(MD5_CTX * c, const unsigned char * data) {
  ossl_md5_block_asm_data_order(c, data, 1);
}

c_fn int MD5_Final(unsigned char * md, MD5_CTX * c) {
  unsigned char * p = (unsigned char *)c->data;
  size_t n = c->num;
  p[n] = 128;
  n++;
  if (n > (64 - 8)) {
    memset(p + n, 0, 64 - n);
    n = 0;
    ossl_md5_block_asm_data_order(c, p, 1);
  }
  memset(p + n, 0, 64 - 8 - n);
  p += 64 - 8;
  (void)(*((p)++) = (unsigned char)(((c->Nl)) & 255), *((p)++) = (unsigned char)(((c->Nl) >> 8) & 255), *((p)++) = (unsigned char)(((c->Nl) >> 16) & 255), *((p)++) = (unsigned char)(((c->Nl) >> 24) & 255), c->Nl);
  (void)(*((p)++) = (unsigned char)(((c->Nh)) & 255), *((p)++) = (unsigned char)(((c->Nh) >> 8) & 255), *((p)++) = (unsigned char)(((c->Nh) >> 16) & 255), *((p)++) = (unsigned char)(((c->Nh) >> 24) & 255), c->Nh);
  p -= 64;
  ossl_md5_block_asm_data_order(c, p, 1);
  c->num = 0;
  OPENSSL_cleanse(p, 64);
  do {
    unsigned long ll;
    ll = (c)->A;
    (void)(*(((md))++) = (unsigned char)(((ll)) & 255), *(((md))++) = (unsigned char)(((ll) >> 8) & 255), *(((md))++) = (unsigned char)(((ll) >> 16) & 255), *(((md))++) = (unsigned char)(((ll) >> 24) & 255), ll);
    ll = (c)->B;
    (void)(*(((md))++) = (unsigned char)(((ll)) & 255), *(((md))++) = (unsigned char)(((ll) >> 8) & 255), *(((md))++) = (unsigned char)(((ll) >> 16) & 255), *(((md))++) = (unsigned char)(((ll) >> 24) & 255), ll);
    ll = (c)->C;
    (void)(*(((md))++) = (unsigned char)(((ll)) & 255), *(((md))++) = (unsigned char)(((ll) >> 8) & 255), *(((md))++) = (unsigned char)(((ll) >> 16) & 255), *(((md))++) = (unsigned char)(((ll) >> 24) & 255), ll);
    ll = (c)->D;
    (void)(*(((md))++) = (unsigned char)(((ll)) & 255), *(((md))++) = (unsigned char)(((ll) >> 8) & 255), *(((md))++) = (unsigned char)(((ll) >> 16) & 255), *(((md))++) = (unsigned char)(((ll) >> 24) & 255), ll);
  } while (0);
  return 1;
}

c_fn int MD5_Init(MD5_CTX * c) {
  memset(c, 0, (sizeof((*c))));
  c->A = (unsigned long)1732584193L;
  c->B = (unsigned long)4023233417L;
  c->C = (unsigned long)2562383102L;
  c->D = (unsigned long)271733878L;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoMd5.Md5Dgst
