import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoMdc2.Mdc2dgst

open C99

c_tu_begin sourceTU "crypto/mdc2/mdc2dgst.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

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

c_proto extern void DES_encrypt1(DES_LONG * data, DES_key_schedule * ks, int enc);

c_proto extern void DES_set_odd_parity(DES_cblock * key);

c_proto extern void DES_set_key_unchecked(const_DES_cblock * key, DES_key_schedule * schedule);

c_struct mdc2_ctx_st {
  unsigned int num;
  unsigned char data[8];
  DES_cblock h;
  DES_cblock hh;
  unsigned int pad_type;
};

c_typedef struct mdc2_ctx_st MDC2_CTX;

c_proto static void mdc2_body(MDC2_CTX * c, const unsigned char * in, size_t len);

c_fn int MDC2_Init(MDC2_CTX * c) {
  c->num = 0;
  c->pad_type = 1;
  memset(&(c->h[0]), 82, 8);
  memset(&(c->hh[0]), 37, 8);
  return 1;
}

c_fn int MDC2_Update(MDC2_CTX * c, const unsigned char * in, size_t len) {
  size_t i;
  size_t j;
  i = c->num;
  if (i != 0) {
    if (len < 8 - i) {
      memcpy(&(c->data[i]), in, len);
      c->num += (int)len;
      return 1;
    } else {
      j = 8 - i;
      memcpy(&(c->data[i]), in, j);
      len -= j;
      in += j;
      c->num = 0;
      mdc2_body(c, &(c->data[0]), 8);
    }
  }
  i = len & ~((size_t)8 - 1);
  if (i > 0)
    mdc2_body(c, in, i);
  j = len - i;
  if (j > 0) {
    memcpy(&(c->data[0]), &(in[i]), j);
    c->num = (int)j;
  }
  return 1;
}

c_fn static void mdc2_body(MDC2_CTX * c, const unsigned char * in, size_t len) {
  DES_LONG tin0;
  DES_LONG tin1;
  DES_LONG ttin0;
  DES_LONG ttin1;
  DES_LONG d[2];
  DES_LONG dd[2];
  DES_key_schedule k;
  unsigned char * p;
  size_t i;
  for (i = 0; i < len; i += 8) {
    (tin0 = ((unsigned long)(*((in)++))), tin0 |= (((unsigned long)(*((in)++))) << 8), tin0 |= (((unsigned long)(*((in)++))) << 16), tin0 |= (((unsigned long)(*((in)++))) << 24));
    d[0] = dd[0] = tin0;
    (tin1 = ((unsigned long)(*((in)++))), tin1 |= (((unsigned long)(*((in)++))) << 8), tin1 |= (((unsigned long)(*((in)++))) << 16), tin1 |= (((unsigned long)(*((in)++))) << 24));
    d[1] = dd[1] = tin1;
    c->h[0] = (c->h[0] & 159) | 64;
    c->hh[0] = (c->hh[0] & 159) | 32;
    DES_set_odd_parity(&c->h);
    DES_set_key_unchecked(&c->h, &k);
    DES_encrypt1(d, &k, 1);
    DES_set_odd_parity(&c->hh);
    DES_set_key_unchecked(&c->hh, &k);
    DES_encrypt1(dd, &k, 1);
    ttin0 = tin0 ^ dd[0];
    ttin1 = tin1 ^ dd[1];
    tin0 ^= d[0];
    tin1 ^= d[1];
    p = c->h;
    (*((p)++) = (unsigned char)(((tin0)) & 255), *((p)++) = (unsigned char)(((tin0) >> 8) & 255), *((p)++) = (unsigned char)(((tin0) >> 16) & 255), *((p)++) = (unsigned char)(((tin0) >> 24) & 255));
    (*((p)++) = (unsigned char)(((ttin1)) & 255), *((p)++) = (unsigned char)(((ttin1) >> 8) & 255), *((p)++) = (unsigned char)(((ttin1) >> 16) & 255), *((p)++) = (unsigned char)(((ttin1) >> 24) & 255));
    p = c->hh;
    (*((p)++) = (unsigned char)(((ttin0)) & 255), *((p)++) = (unsigned char)(((ttin0) >> 8) & 255), *((p)++) = (unsigned char)(((ttin0) >> 16) & 255), *((p)++) = (unsigned char)(((ttin0) >> 24) & 255));
    (*((p)++) = (unsigned char)(((tin1)) & 255), *((p)++) = (unsigned char)(((tin1) >> 8) & 255), *((p)++) = (unsigned char)(((tin1) >> 16) & 255), *((p)++) = (unsigned char)(((tin1) >> 24) & 255));
  }
}

c_fn int MDC2_Final(unsigned char * md, MDC2_CTX * c) {
  unsigned int i;
  int j;
  i = c->num;
  j = c->pad_type;
  if ((i > 0) || (j == 2)) {
    if (j == 2)
      c->data[i++] = 128;
    memset(&(c->data[i]), 0, 8 - i);
    mdc2_body(c, c->data, 8);
  }
  memcpy(md, (char *)c->h, 8);
  memcpy(&(md[8]), (char *)c->hh, 8);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoMdc2.Mdc2dgst
