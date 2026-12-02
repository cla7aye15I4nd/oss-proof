import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoSha.Sha512

open C99

c_tu_begin sourceTU "crypto/sha/sha512.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_fn static inline __uint64_t __bswap_64(__uint64_t __bsx) {
  return ((((__bsx) & 18374686479671623680ULL) >> 56) | (((__bsx) & 71776119061217280ULL) >> 40) | (((__bsx) & 280375465082880ULL) >> 24) | (((__bsx) & 1095216660480ULL) >> 8) | (((__bsx) & 4278190080ULL) << 8) | (((__bsx) & 16711680ULL) << 24) | (((__bsx) & 65280ULL) << 40) | (((__bsx) & 255ULL) << 56));
}

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "__attribute__((unused))"
c_fn static inline unsigned char * OPENSSL_store_u64_be(unsigned char * out, uint64_t val) {
  uint64_t t = __bswap_64(val);
  memcpy(out, (unsigned char *)&t, 8);
  return out + 8;
}

c_typedef unsigned long long SHA_LONG64;

c_struct SHA512state_st {
  SHA_LONG64 h[8];
  SHA_LONG64 Nl;
  SHA_LONG64 Nh;
  union {
    SHA_LONG64 d[16];
    unsigned char p[128];
  } u;
  unsigned int num;
  unsigned int md_len;
};

c_typedef struct SHA512state_st SHA512_CTX;

c_proto extern int SHA512_Final(unsigned char * md, SHA512_CTX * c);

c_proto int SHA512_Update_thunk(void * cp, const unsigned char * data, size_t len);

c_fn int sha512_224_init(SHA512_CTX * c) {
  c->h[0] = 10105294471447203234ULL;
  c->h[1] = 8350123849800275158ULL;
  c->h[2] = 2160240930085379202ULL;
  c->h[3] = 7466358040605728719ULL;
  c->h[4] = 1111592415079452072ULL;
  c->h[5] = 8638871050018654530ULL;
  c->h[6] = 4583966954114332360ULL;
  c->h[7] = 1230299281376055969ULL;
  c->Nl = 0;
  c->Nh = 0;
  c->num = 0;
  c->md_len = 28;
  return 1;
}

c_fn int sha512_256_init(SHA512_CTX * c) {
  c->h[0] = 2463787394917988140ULL;
  c->h[1] = 11481187982095705282ULL;
  c->h[2] = 2563595384472711505ULL;
  c->h[3] = 10824532655140301501ULL;
  c->h[4] = 10819967247969091555ULL;
  c->h[5] = 13717434660681038226ULL;
  c->h[6] = 3098927326965381290ULL;
  c->h[7] = 1060366662362279074ULL;
  c->Nl = 0;
  c->Nh = 0;
  c->num = 0;
  c->md_len = 32;
  return 1;
}

c_fn int SHA384_Init(SHA512_CTX * c) {
  c->h[0] = 14680500436340154072ULL;
  c->h[1] = 7105036623409894663ULL;
  c->h[2] = 10473403895298186519ULL;
  c->h[3] = 1526699215303891257ULL;
  c->h[4] = 7436329637833083697ULL;
  c->h[5] = 10282925794625328401ULL;
  c->h[6] = 15784041429090275239ULL;
  c->h[7] = 5167115440072839076ULL;
  c->Nl = 0;
  c->Nh = 0;
  c->num = 0;
  c->md_len = 48;
  return 1;
}

c_fn int SHA512_Init(SHA512_CTX * c) {
  c->h[0] = 7640891576956012808ULL;
  c->h[1] = 13503953896175478587ULL;
  c->h[2] = 4354685564936845355ULL;
  c->h[3] = 11912009170470909681ULL;
  c->h[4] = 5840696475078001361ULL;
  c->h[5] = 11170449401992604703ULL;
  c->h[6] = 2270897969802886507ULL;
  c->h[7] = 6620516959819538809ULL;
  c->Nl = 0;
  c->Nh = 0;
  c->num = 0;
  c->md_len = 64;
  return 1;
}

c_proto void sha512_block_data_order(SHA512_CTX * ctx, const void * in, size_t num);

c_fn int SHA512_Final(unsigned char * out, SHA512_CTX * c) {
  unsigned char * p = (unsigned char *)c->u.p;
  size_t n = c->num;
  p[n] = 128;
  n++;
  if (n > ((sizeof((c->u))) - 16)) {
    memset(p + n, 0, (sizeof((c->u))) - n);
    n = 0;
    sha512_block_data_order(c, p, 1);
  }
  memset(p + n, 0, (sizeof((c->u))) - 16 - n);
  uint8_t * cu = p + (sizeof((c->u))) - 16;
  cu = OPENSSL_store_u64_be(cu, (uint64_t)c->Nh);
  cu = OPENSSL_store_u64_be(cu, (uint64_t)c->Nl);
  sha512_block_data_order(c, p, 1);
  if (out == ((void *)0))
    return 0;
  switch (c->md_len) {
  case 24:
    for (n = 0; n < (24 / 8); n++)
      out = OPENSSL_store_u64_be(out, (uint64_t)c->h[n]);
  break;
  case 32:
    for (n = 0; n < (32 / 8); n++)
      out = OPENSSL_store_u64_be(out, (uint64_t)c->h[n]);
  break;
  case 48:
    for (n = 0; n < (48 / 8); n++)
      out = OPENSSL_store_u64_be(out, (uint64_t)c->h[n]);
  break;
  case 64:
    for (n = 0; n < (64 / 8); n++)
      out = OPENSSL_store_u64_be(out, (uint64_t)c->h[n]);
  break;
  case 28:
    {
      for (n = 0; n < (28 / 8); n++)
        out = OPENSSL_store_u64_be(out, (uint64_t)c->h[n]);
      {
        SHA_LONG64 t = c->h[28 / 8];
        *(out++) = (unsigned char)(t >> 56);
        *(out++) = (unsigned char)(t >> 48);
        *(out++) = (unsigned char)(t >> 40);
        *(out++) = (unsigned char)(t >> 32);
      }
      break;
    }
  default:
    return 0;
  }
  return 1;
}

c_fn int SHA384_Final(unsigned char * md, SHA512_CTX * c) {
  return SHA512_Final(md, c);
}

c_fn int SHA512_Update_thunk(void * cp, const unsigned char * data, size_t len) {
  SHA512_CTX * c = (SHA512_CTX *)cp;
  SHA_LONG64 l;
  unsigned char * p = c->u.p;
  if (len == 0)
    return 1;
  l = (c->Nl + (((SHA_LONG64)len) << 3)) & 18446744073709551615ULL;
  if (l < c->Nl)
    c->Nh++;
  if ((sizeof((len))) >= 8)
    c->Nh += (((SHA_LONG64)len) >> 61);
  c->Nl = l;
  if (c->num != 0) {
    size_t n = (sizeof((c->u))) - c->num;
    if (len < n) {
      memcpy(p + c->num, data, len), c->num += (unsigned int)len;
      return 1;
    } else {
      memcpy(p + c->num, data, n), c->num = 0;
      len -= n, data += n;
      sha512_block_data_order(c, p, 1);
    }
  }
  if (len >= (sizeof((c->u)))) {
    sha512_block_data_order(c, data, len / (sizeof((c->u)))), data += len, len %= (sizeof((c->u))), data -= len;
  }
  if (len != 0)
    memcpy(p, data, len), c->num = (int)len;
  return 1;
}

c_fn int SHA512_Update(SHA512_CTX * c, const void * _data, size_t len) {
  return SHA512_Update_thunk((void *)c, (const unsigned char *)_data, len);
}

c_fn int SHA384_Update(SHA512_CTX * c, const void * data, size_t len) {
  return SHA512_Update_thunk((void *)c, (const unsigned char *)data, len);
}

c_fn void SHA512_Transform(SHA512_CTX * c, const unsigned char * data) {
  sha512_block_data_order(c, data, 1);
}

c_tu_end sourceTU

end OpenSSL.CryptoSha.Sha512
