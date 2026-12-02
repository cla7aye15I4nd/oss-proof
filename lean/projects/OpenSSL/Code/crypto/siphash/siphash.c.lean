import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoSiphash.Siphash

open C99

c_tu_begin sourceTU "crypto/siphash/siphash.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct siphash_st;

c_typedef struct siphash_st SIPHASH;

c_struct siphash_st {
  uint64_t total_inlen;
  uint64_t v0;
  uint64_t v1;
  uint64_t v2;
  uint64_t v3;
  unsigned int len;
  unsigned int hash_size;
  unsigned int crounds;
  unsigned int drounds;
  unsigned char leavings[8];
};

c_fn size_t SipHash_ctx_size(void) {
  return (sizeof(SIPHASH));
}

c_fn size_t SipHash_hash_size(SIPHASH * ctx) {
  return ctx->hash_size;
}

c_fn static size_t siphash_adjust_hash_size(size_t hash_size) {
  if (hash_size == 0)
    hash_size = 16;
  return hash_size;
}

c_fn int SipHash_set_hash_size(SIPHASH * ctx, size_t hash_size) {
  hash_size = siphash_adjust_hash_size(hash_size);
  if (hash_size != 8 && hash_size != 16)
    return 0;
  ctx->hash_size = (unsigned int)siphash_adjust_hash_size(ctx->hash_size);
  if ((size_t)ctx->hash_size != hash_size) {
    ctx->v1 ^= 238;
    ctx->hash_size = (unsigned int)hash_size;
  }
  return 1;
}

c_fn int SipHash_Init(SIPHASH * ctx, const unsigned char * k, int crounds, int drounds) {
  uint64_t k0 = (((uint64_t)((k)[0])) | ((uint64_t)((k)[1]) << 8) | ((uint64_t)((k)[2]) << 16) | ((uint64_t)((k)[3]) << 24) | ((uint64_t)((k)[4]) << 32) | ((uint64_t)((k)[5]) << 40) | ((uint64_t)((k)[6]) << 48) | ((uint64_t)((k)[7]) << 56));
  uint64_t k1 = (((uint64_t)((k + 8)[0])) | ((uint64_t)((k + 8)[1]) << 8) | ((uint64_t)((k + 8)[2]) << 16) | ((uint64_t)((k + 8)[3]) << 24) | ((uint64_t)((k + 8)[4]) << 32) | ((uint64_t)((k + 8)[5]) << 40) | ((uint64_t)((k + 8)[6]) << 48) | ((uint64_t)((k + 8)[7]) << 56));
  ctx->hash_size = (unsigned int)siphash_adjust_hash_size(ctx->hash_size);
  if (drounds == 0)
    drounds = 4;
  if (crounds == 0)
    crounds = 2;
  ctx->crounds = crounds;
  ctx->drounds = drounds;
  ctx->len = 0;
  ctx->total_inlen = 0;
  ctx->v0 = 8317987319222330741ULL ^ k0;
  ctx->v1 = 7237128888997146477ULL ^ k1;
  ctx->v2 = 7816392313619706465ULL ^ k0;
  ctx->v3 = 8387220255154660723ULL ^ k1;
  if (ctx->hash_size == 16)
    ctx->v1 ^= 238;
  return 1;
}

c_fn void SipHash_Update(SIPHASH * ctx, const unsigned char * in, size_t inlen) {
  uint64_t m;
  const uint8_t * end;
  int left;
  unsigned int i;
  uint64_t v0 = ctx->v0;
  uint64_t v1 = ctx->v1;
  uint64_t v2 = ctx->v2;
  uint64_t v3 = ctx->v3;
  ctx->total_inlen += inlen;
  if (ctx->len) {
    size_t available = 8 - ctx->len;
    if (inlen < available) {
      memcpy(&ctx->leavings[ctx->len], in, inlen);
      ctx->len += (unsigned int)inlen;
      return;
    }
    memcpy(&ctx->leavings[ctx->len], in, available);
    inlen -= available;
    in += available;
    m = (((uint64_t)((ctx->leavings)[0])) | ((uint64_t)((ctx->leavings)[1]) << 8) | ((uint64_t)((ctx->leavings)[2]) << 16) | ((uint64_t)((ctx->leavings)[3]) << 24) | ((uint64_t)((ctx->leavings)[4]) << 32) | ((uint64_t)((ctx->leavings)[5]) << 40) | ((uint64_t)((ctx->leavings)[6]) << 48) | ((uint64_t)((ctx->leavings)[7]) << 56));
    v3 ^= m;
    for (i = 0; i < ctx->crounds; ++i)
      do {
        v0 += v1;
        v1 = (uint64_t)(((v1) << (13)) | ((v1) >> (64 - (13))));
        v1 ^= v0;
        v0 = (uint64_t)(((v0) << (32)) | ((v0) >> (64 - (32))));
        v2 += v3;
        v3 = (uint64_t)(((v3) << (16)) | ((v3) >> (64 - (16))));
        v3 ^= v2;
        v0 += v3;
        v3 = (uint64_t)(((v3) << (21)) | ((v3) >> (64 - (21))));
        v3 ^= v0;
        v2 += v1;
        v1 = (uint64_t)(((v1) << (17)) | ((v1) >> (64 - (17))));
        v1 ^= v2;
        v2 = (uint64_t)(((v2) << (32)) | ((v2) >> (64 - (32))));
      } while (0);
    v0 ^= m;
  }
  left = inlen & (8 - 1);
  end = in + inlen - left;
  for (; in != end; in += 8) {
    m = (((uint64_t)((in)[0])) | ((uint64_t)((in)[1]) << 8) | ((uint64_t)((in)[2]) << 16) | ((uint64_t)((in)[3]) << 24) | ((uint64_t)((in)[4]) << 32) | ((uint64_t)((in)[5]) << 40) | ((uint64_t)((in)[6]) << 48) | ((uint64_t)((in)[7]) << 56));
    v3 ^= m;
    for (i = 0; i < ctx->crounds; ++i)
      do {
        v0 += v1;
        v1 = (uint64_t)(((v1) << (13)) | ((v1) >> (64 - (13))));
        v1 ^= v0;
        v0 = (uint64_t)(((v0) << (32)) | ((v0) >> (64 - (32))));
        v2 += v3;
        v3 = (uint64_t)(((v3) << (16)) | ((v3) >> (64 - (16))));
        v3 ^= v2;
        v0 += v3;
        v3 = (uint64_t)(((v3) << (21)) | ((v3) >> (64 - (21))));
        v3 ^= v0;
        v2 += v1;
        v1 = (uint64_t)(((v1) << (17)) | ((v1) >> (64 - (17))));
        v1 ^= v2;
        v2 = (uint64_t)(((v2) << (32)) | ((v2) >> (64 - (32))));
      } while (0);
    v0 ^= m;
  }
  if (left)
    memcpy(ctx->leavings, end, left);
  ctx->len = left;
  ctx->v0 = v0;
  ctx->v1 = v1;
  ctx->v2 = v2;
  ctx->v3 = v3;
}

c_fn int SipHash_Final(SIPHASH * ctx, unsigned char * out, size_t outlen) {
  unsigned int i;
  uint64_t b = ctx->total_inlen << 56;
  uint64_t v0 = ctx->v0;
  uint64_t v1 = ctx->v1;
  uint64_t v2 = ctx->v2;
  uint64_t v3 = ctx->v3;
  if (ctx->crounds == 0 || outlen == 0 || outlen != (size_t)ctx->hash_size)
    return 0;
  switch (ctx->len) {
  case 7:
    b |= ((uint64_t)ctx->leavings[6]) << 48;
  case 6:
    b |= ((uint64_t)ctx->leavings[5]) << 40;
  case 5:
    b |= ((uint64_t)ctx->leavings[4]) << 32;
  case 4:
    b |= ((uint64_t)ctx->leavings[3]) << 24;
  case 3:
    b |= ((uint64_t)ctx->leavings[2]) << 16;
  case 2:
    b |= ((uint64_t)ctx->leavings[1]) << 8;
  case 1:
    b |= ((uint64_t)ctx->leavings[0]);
  case 0:
    break;
  }
  v3 ^= b;
  for (i = 0; i < ctx->crounds; ++i)
    do {
      v0 += v1;
      v1 = (uint64_t)(((v1) << (13)) | ((v1) >> (64 - (13))));
      v1 ^= v0;
      v0 = (uint64_t)(((v0) << (32)) | ((v0) >> (64 - (32))));
      v2 += v3;
      v3 = (uint64_t)(((v3) << (16)) | ((v3) >> (64 - (16))));
      v3 ^= v2;
      v0 += v3;
      v3 = (uint64_t)(((v3) << (21)) | ((v3) >> (64 - (21))));
      v3 ^= v0;
      v2 += v1;
      v1 = (uint64_t)(((v1) << (17)) | ((v1) >> (64 - (17))));
      v1 ^= v2;
      v2 = (uint64_t)(((v2) << (32)) | ((v2) >> (64 - (32))));
    } while (0);
  v0 ^= b;
  if (ctx->hash_size == 16)
    v2 ^= 238;
  else
    v2 ^= 255;
  for (i = 0; i < ctx->drounds; ++i)
    do {
      v0 += v1;
      v1 = (uint64_t)(((v1) << (13)) | ((v1) >> (64 - (13))));
      v1 ^= v0;
      v0 = (uint64_t)(((v0) << (32)) | ((v0) >> (64 - (32))));
      v2 += v3;
      v3 = (uint64_t)(((v3) << (16)) | ((v3) >> (64 - (16))));
      v3 ^= v2;
      v0 += v3;
      v3 = (uint64_t)(((v3) << (21)) | ((v3) >> (64 - (21))));
      v3 ^= v0;
      v2 += v1;
      v1 = (uint64_t)(((v1) << (17)) | ((v1) >> (64 - (17))));
      v1 ^= v2;
      v2 = (uint64_t)(((v2) << (32)) | ((v2) >> (64 - (32))));
    } while (0);
  b = v0 ^ v1 ^ v2 ^ v3;
  ((out))[0] = (uint8_t)(((uint32_t)((b))));
  ((out))[1] = (uint8_t)(((uint32_t)((b))) >> 8);
  ((out))[2] = (uint8_t)(((uint32_t)((b))) >> 16);
  ((out))[3] = (uint8_t)(((uint32_t)((b))) >> 24);
  ;
  ((out) + 4)[0] = (uint8_t)(((uint32_t)((b) >> 32)));
  ((out) + 4)[1] = (uint8_t)(((uint32_t)((b) >> 32)) >> 8);
  ((out) + 4)[2] = (uint8_t)(((uint32_t)((b) >> 32)) >> 16);
  ((out) + 4)[3] = (uint8_t)(((uint32_t)((b) >> 32)) >> 24);
  ;
  ;
  if (ctx->hash_size == 8)
    return 1;
  v1 ^= 221;
  for (i = 0; i < ctx->drounds; ++i)
    do {
      v0 += v1;
      v1 = (uint64_t)(((v1) << (13)) | ((v1) >> (64 - (13))));
      v1 ^= v0;
      v0 = (uint64_t)(((v0) << (32)) | ((v0) >> (64 - (32))));
      v2 += v3;
      v3 = (uint64_t)(((v3) << (16)) | ((v3) >> (64 - (16))));
      v3 ^= v2;
      v0 += v3;
      v3 = (uint64_t)(((v3) << (21)) | ((v3) >> (64 - (21))));
      v3 ^= v0;
      v2 += v1;
      v1 = (uint64_t)(((v1) << (17)) | ((v1) >> (64 - (17))));
      v1 ^= v2;
      v2 = (uint64_t)(((v2) << (32)) | ((v2) >> (64 - (32))));
    } while (0);
  b = v0 ^ v1 ^ v2 ^ v3;
  ((out + 8))[0] = (uint8_t)(((uint32_t)((b))));
  ((out + 8))[1] = (uint8_t)(((uint32_t)((b))) >> 8);
  ((out + 8))[2] = (uint8_t)(((uint32_t)((b))) >> 16);
  ((out + 8))[3] = (uint8_t)(((uint32_t)((b))) >> 24);
  ;
  ((out + 8) + 4)[0] = (uint8_t)(((uint32_t)((b) >> 32)));
  ((out + 8) + 4)[1] = (uint8_t)(((uint32_t)((b) >> 32)) >> 8);
  ((out + 8) + 4)[2] = (uint8_t)(((uint32_t)((b) >> 32)) >> 16);
  ((out + 8) + 4)[3] = (uint8_t)(((uint32_t)((b) >> 32)) >> 24);
  ;
  ;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoSiphash.Siphash
