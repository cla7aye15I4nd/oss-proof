import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsDigests.Blake2sProv

open C99

c_tu_begin sourceTU "providers/implementations/digests/blake2s_prov.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_fn static inline uint32_t load32(const uint8_t * src) {
  const int ossl_is_little_endian = 1234 == 1234;
  if ((ossl_is_little_endian)) {
    uint32_t w;
    memcpy(&w, src, (sizeof((w))));
    return w;
  } else {
    uint32_t w = ((uint32_t)src[0]) | ((uint32_t)src[1] << 8) | ((uint32_t)src[2] << 16) | ((uint32_t)src[3] << 24);
    return w;
  }
}

c_fn static inline void store32(uint8_t * dst, uint32_t w) {
  const int ossl_is_little_endian = 1234 == 1234;
  if ((ossl_is_little_endian)) {
    memcpy(dst, &w, (sizeof((w))));
  } else {
    uint8_t * p = (uint8_t *)dst;
    int i;
    for (i = 0; i < 4; i++)
      p[i] = (uint8_t)(w >> (8 * i));
  }
}

c_fn static inline void store48(uint8_t * dst, uint64_t w) {
  uint8_t * p = (uint8_t *)dst;
  p[0] = (uint8_t)w;
  p[1] = (uint8_t)(w >> 8);
  p[2] = (uint8_t)(w >> 16);
  p[3] = (uint8_t)(w >> 24);
  p[4] = (uint8_t)(w >> 32);
  p[5] = (uint8_t)(w >> 40);
}

c_fn static inline uint32_t rotr32(const uint32_t w, const unsigned int c) {
  return (w >> c) | (w << (32 - c));
}

c_struct blake2s_param_st {
  uint8_t digest_length;
  uint8_t key_length;
  uint8_t fanout;
  uint8_t depth;
  uint8_t leaf_length[4];
  uint8_t node_offset[6];
  uint8_t node_depth;
  uint8_t inner_length;
  uint8_t salt[8];
  uint8_t personal[8];
};

c_typedef struct blake2s_param_st BLAKE2S_PARAM;

c_struct blake2s_ctx_st {
  uint32_t h[8];
  uint32_t t[2];
  uint32_t f[2];
  uint8_t buf[64];
  size_t buflen;
  size_t outlen;
};

c_typedef struct blake2s_ctx_st BLAKE2S_CTX;

c_proto int ossl_blake2s_update(BLAKE2S_CTX * c, const void * data, size_t datalen);

c_global static const uint32_t blake2s_IV[8] = { 1779033703U, 3144134277U, 1013904242U, 2773480762U, 1359893119U, 2600822924U, 528734635U, 1541459225U };

c_global static const uint8_t blake2s_sigma[10][16] = {
  {
    0, 1, 2, 3, 4, 5, 6, 7,
    8, 9, 10, 11, 12, 13, 14, 15
  }, {
    14, 10, 4, 8, 9, 15, 13, 6,
    1, 12, 0, 2, 11, 7, 5, 3
  }, {
    11, 8, 12, 0, 5, 2, 15, 13,
    10, 14, 3, 6, 7, 1, 9, 4
  }, {
    7, 9, 3, 1, 13, 12, 11, 14,
    2, 6, 5, 10, 4, 0, 15, 8
  }, {
    9, 0, 5, 7, 2, 4, 10, 15,
    14, 1, 11, 12, 6, 8, 3, 13
  }, {
    2, 12, 6, 10, 0, 11, 8, 3,
    4, 13, 7, 5, 15, 14, 1, 9
  }, {
    12, 5, 1, 15, 14, 13, 4, 10,
    0, 7, 6, 3, 9, 2, 8, 11
  }, {
    13, 11, 7, 14, 12, 1, 3, 9,
    5, 0, 15, 4, 8, 6, 2, 10
  },
  {
    6, 15, 14, 9, 11, 3, 0, 8,
    12, 2, 13, 7, 1, 4, 10, 5
  }, {
    10, 2, 8, 4, 7, 6, 1, 5,
    15, 11, 9, 14, 3, 12, 13, 0
  }
};

c_fn static inline void blake2s_set_lastblock(BLAKE2S_CTX * S) {
  S->f[0] = -1;
}

c_fn static inline void blake2s_init0(BLAKE2S_CTX * S) {
  int i;
  memset(S, 0, (sizeof(BLAKE2S_CTX)));
  for (i = 0; i < 8; ++i) {
    S->h[i] = blake2s_IV[i];
  }
}

c_fn static void blake2s_init_param(BLAKE2S_CTX * S, const BLAKE2S_PARAM * P) {
  size_t i;
  const uint8_t * p = (const uint8_t *)(P);
  blake2s_init0(S);
  S->outlen = P->digest_length;
  ((void)(0));
  for (i = 0; i < 8; ++i) {
    S->h[i] ^= load32(&p[i * 4]);
  }
}

c_fn void ossl_blake2s_param_init(BLAKE2S_PARAM * P) {
  P->digest_length = 32;
  P->key_length = 0;
  P->fanout = 1;
  P->depth = 1;
  store32(P->leaf_length, 0);
  store48(P->node_offset, 0);
  P->node_depth = 0;
  P->inner_length = 0;
  memset(P->salt, 0, (sizeof((P->salt))));
  memset(P->personal, 0, (sizeof((P->personal))));
}

c_fn void ossl_blake2s_param_set_digest_length(BLAKE2S_PARAM * P, uint8_t outlen) {
  P->digest_length = outlen;
}

c_fn void ossl_blake2s_param_set_key_length(BLAKE2S_PARAM * P, uint8_t keylen) {
  P->key_length = keylen;
}

c_fn void ossl_blake2s_param_set_personal(BLAKE2S_PARAM * P, const uint8_t * personal, size_t len) {
  memcpy(P->personal, personal, len);
  memset(P->personal + len, 0, 8 - len);
}

c_fn void ossl_blake2s_param_set_salt(BLAKE2S_PARAM * P, const uint8_t * salt, size_t len) {
  memcpy(P->salt, salt, len);
  memset(P->salt + len, 0, 8 - len);
}

c_fn int ossl_blake2s_init(BLAKE2S_CTX * c, const BLAKE2S_PARAM * P) {
  blake2s_init_param(c, P);
  return 1;
}

c_fn int ossl_blake2s_init_key(BLAKE2S_CTX * c, const BLAKE2S_PARAM * P, const void * key) {
  blake2s_init_param(c, P);
  {
    uint8_t block[64] = { 0 };
    memcpy(block, key, P->key_length);
    ossl_blake2s_update(c, block, 64);
    OPENSSL_cleanse(block, 64);
  }
  return 1;
}

c_fn static void blake2s_compress(BLAKE2S_CTX * S, const uint8_t * blocks, size_t len) {
  uint32_t m[16];
  uint32_t v[16];
  size_t i;
  uint32_t increment;
  ((void)(0));
  increment = len < 64 ? (uint32_t)len : 64;
  for (i = 0; i < 8; ++i) {
    v[i] = S->h[i];
  }
  do {
    for (i = 0; i < 16; ++i) {
      m[i] = load32(blocks + i * (sizeof((m[i]))));
    }
    S->t[0] += increment;
    S->t[1] += (S->t[0] < increment);
    v[8] = blake2s_IV[0];
    v[9] = blake2s_IV[1];
    v[10] = blake2s_IV[2];
    v[11] = blake2s_IV[3];
    v[12] = S->t[0] ^ blake2s_IV[4];
    v[13] = S->t[1] ^ blake2s_IV[5];
    v[14] = S->f[0] ^ blake2s_IV[6];
    v[15] = S->f[1] ^ blake2s_IV[7];
    do {
      do {
        v[0] = v[0] + v[4] + m[blake2s_sigma[0][2 * 0 + 0]];
        v[12] = rotr32(v[12] ^ v[0], 16);
        v[8] = v[8] + v[12];
        v[4] = rotr32(v[4] ^ v[8], 12);
        v[0] = v[0] + v[4] + m[blake2s_sigma[0][2 * 0 + 1]];
        v[12] = rotr32(v[12] ^ v[0], 8);
        v[8] = v[8] + v[12];
        v[4] = rotr32(v[4] ^ v[8], 7);
      } while (0);
      do {
        v[1] = v[1] + v[5] + m[blake2s_sigma[0][2 * 1 + 0]];
        v[13] = rotr32(v[13] ^ v[1], 16);
        v[9] = v[9] + v[13];
        v[5] = rotr32(v[5] ^ v[9], 12);
        v[1] = v[1] + v[5] + m[blake2s_sigma[0][2 * 1 + 1]];
        v[13] = rotr32(v[13] ^ v[1], 8);
        v[9] = v[9] + v[13];
        v[5] = rotr32(v[5] ^ v[9], 7);
      } while (0);
      do {
        v[2] = v[2] + v[6] + m[blake2s_sigma[0][2 * 2 + 0]];
        v[14] = rotr32(v[14] ^ v[2], 16);
        v[10] = v[10] + v[14];
        v[6] = rotr32(v[6] ^ v[10], 12);
        v[2] = v[2] + v[6] + m[blake2s_sigma[0][2 * 2 + 1]];
        v[14] = rotr32(v[14] ^ v[2], 8);
        v[10] = v[10] + v[14];
        v[6] = rotr32(v[6] ^ v[10], 7);
      } while (0);
      do {
        v[3] = v[3] + v[7] + m[blake2s_sigma[0][2 * 3 + 0]];
        v[15] = rotr32(v[15] ^ v[3], 16);
        v[11] = v[11] + v[15];
        v[7] = rotr32(v[7] ^ v[11], 12);
        v[3] = v[3] + v[7] + m[blake2s_sigma[0][2 * 3 + 1]];
        v[15] = rotr32(v[15] ^ v[3], 8);
        v[11] = v[11] + v[15];
        v[7] = rotr32(v[7] ^ v[11], 7);
      } while (0);
      do {
        v[0] = v[0] + v[5] + m[blake2s_sigma[0][2 * 4 + 0]];
        v[15] = rotr32(v[15] ^ v[0], 16);
        v[10] = v[10] + v[15];
        v[5] = rotr32(v[5] ^ v[10], 12);
        v[0] = v[0] + v[5] + m[blake2s_sigma[0][2 * 4 + 1]];
        v[15] = rotr32(v[15] ^ v[0], 8);
        v[10] = v[10] + v[15];
        v[5] = rotr32(v[5] ^ v[10], 7);
      } while (0);
      do {
        v[1] = v[1] + v[6] + m[blake2s_sigma[0][2 * 5 + 0]];
        v[12] = rotr32(v[12] ^ v[1], 16);
        v[11] = v[11] + v[12];
        v[6] = rotr32(v[6] ^ v[11], 12);
        v[1] = v[1] + v[6] + m[blake2s_sigma[0][2 * 5 + 1]];
        v[12] = rotr32(v[12] ^ v[1], 8);
        v[11] = v[11] + v[12];
        v[6] = rotr32(v[6] ^ v[11], 7);
      } while (0);
      do {
        v[2] = v[2] + v[7] + m[blake2s_sigma[0][2 * 6 + 0]];
        v[13] = rotr32(v[13] ^ v[2], 16);
        v[8] = v[8] + v[13];
        v[7] = rotr32(v[7] ^ v[8], 12);
        v[2] = v[2] + v[7] + m[blake2s_sigma[0][2 * 6 + 1]];
        v[13] = rotr32(v[13] ^ v[2], 8);
        v[8] = v[8] + v[13];
        v[7] = rotr32(v[7] ^ v[8], 7);
      } while (0);
      do {
        v[3] = v[3] + v[4] + m[blake2s_sigma[0][2 * 7 + 0]];
        v[14] = rotr32(v[14] ^ v[3], 16);
        v[9] = v[9] + v[14];
        v[4] = rotr32(v[4] ^ v[9], 12);
        v[3] = v[3] + v[4] + m[blake2s_sigma[0][2 * 7 + 1]];
        v[14] = rotr32(v[14] ^ v[3], 8);
        v[9] = v[9] + v[14];
        v[4] = rotr32(v[4] ^ v[9], 7);
      } while (0);
    } while (0);
    do {
      do {
        v[0] = v[0] + v[4] + m[blake2s_sigma[1][2 * 0 + 0]];
        v[12] = rotr32(v[12] ^ v[0], 16);
        v[8] = v[8] + v[12];
        v[4] = rotr32(v[4] ^ v[8], 12);
        v[0] = v[0] + v[4] + m[blake2s_sigma[1][2 * 0 + 1]];
        v[12] = rotr32(v[12] ^ v[0], 8);
        v[8] = v[8] + v[12];
        v[4] = rotr32(v[4] ^ v[8], 7);
      } while (0);
      do {
        v[1] = v[1] + v[5] + m[blake2s_sigma[1][2 * 1 + 0]];
        v[13] = rotr32(v[13] ^ v[1], 16);
        v[9] = v[9] + v[13];
        v[5] = rotr32(v[5] ^ v[9], 12);
        v[1] = v[1] + v[5] + m[blake2s_sigma[1][2 * 1 + 1]];
        v[13] = rotr32(v[13] ^ v[1], 8);
        v[9] = v[9] + v[13];
        v[5] = rotr32(v[5] ^ v[9], 7);
      } while (0);
      do {
        v[2] = v[2] + v[6] + m[blake2s_sigma[1][2 * 2 + 0]];
        v[14] = rotr32(v[14] ^ v[2], 16);
        v[10] = v[10] + v[14];
        v[6] = rotr32(v[6] ^ v[10], 12);
        v[2] = v[2] + v[6] + m[blake2s_sigma[1][2 * 2 + 1]];
        v[14] = rotr32(v[14] ^ v[2], 8);
        v[10] = v[10] + v[14];
        v[6] = rotr32(v[6] ^ v[10], 7);
      } while (0);
      do {
        v[3] = v[3] + v[7] + m[blake2s_sigma[1][2 * 3 + 0]];
        v[15] = rotr32(v[15] ^ v[3], 16);
        v[11] = v[11] + v[15];
        v[7] = rotr32(v[7] ^ v[11], 12);
        v[3] = v[3] + v[7] + m[blake2s_sigma[1][2 * 3 + 1]];
        v[15] = rotr32(v[15] ^ v[3], 8);
        v[11] = v[11] + v[15];
        v[7] = rotr32(v[7] ^ v[11], 7);
      } while (0);
      do {
        v[0] = v[0] + v[5] + m[blake2s_sigma[1][2 * 4 + 0]];
        v[15] = rotr32(v[15] ^ v[0], 16);
        v[10] = v[10] + v[15];
        v[5] = rotr32(v[5] ^ v[10], 12);
        v[0] = v[0] + v[5] + m[blake2s_sigma[1][2 * 4 + 1]];
        v[15] = rotr32(v[15] ^ v[0], 8);
        v[10] = v[10] + v[15];
        v[5] = rotr32(v[5] ^ v[10], 7);
      } while (0);
      do {
        v[1] = v[1] + v[6] + m[blake2s_sigma[1][2 * 5 + 0]];
        v[12] = rotr32(v[12] ^ v[1], 16);
        v[11] = v[11] + v[12];
        v[6] = rotr32(v[6] ^ v[11], 12);
        v[1] = v[1] + v[6] + m[blake2s_sigma[1][2 * 5 + 1]];
        v[12] = rotr32(v[12] ^ v[1], 8);
        v[11] = v[11] + v[12];
        v[6] = rotr32(v[6] ^ v[11], 7);
      } while (0);
      do {
        v[2] = v[2] + v[7] + m[blake2s_sigma[1][2 * 6 + 0]];
        v[13] = rotr32(v[13] ^ v[2], 16);
        v[8] = v[8] + v[13];
        v[7] = rotr32(v[7] ^ v[8], 12);
        v[2] = v[2] + v[7] + m[blake2s_sigma[1][2 * 6 + 1]];
        v[13] = rotr32(v[13] ^ v[2], 8);
        v[8] = v[8] + v[13];
        v[7] = rotr32(v[7] ^ v[8], 7);
      } while (0);
      do {
        v[3] = v[3] + v[4] + m[blake2s_sigma[1][2 * 7 + 0]];
        v[14] = rotr32(v[14] ^ v[3], 16);
        v[9] = v[9] + v[14];
        v[4] = rotr32(v[4] ^ v[9], 12);
        v[3] = v[3] + v[4] + m[blake2s_sigma[1][2 * 7 + 1]];
        v[14] = rotr32(v[14] ^ v[3], 8);
        v[9] = v[9] + v[14];
        v[4] = rotr32(v[4] ^ v[9], 7);
      } while (0);
    } while (0);
    do {
      do {
        v[0] = v[0] + v[4] + m[blake2s_sigma[2][2 * 0 + 0]];
        v[12] = rotr32(v[12] ^ v[0], 16);
        v[8] = v[8] + v[12];
        v[4] = rotr32(v[4] ^ v[8], 12);
        v[0] = v[0] + v[4] + m[blake2s_sigma[2][2 * 0 + 1]];
        v[12] = rotr32(v[12] ^ v[0], 8);
        v[8] = v[8] + v[12];
        v[4] = rotr32(v[4] ^ v[8], 7);
      } while (0);
      do {
        v[1] = v[1] + v[5] + m[blake2s_sigma[2][2 * 1 + 0]];
        v[13] = rotr32(v[13] ^ v[1], 16);
        v[9] = v[9] + v[13];
        v[5] = rotr32(v[5] ^ v[9], 12);
        v[1] = v[1] + v[5] + m[blake2s_sigma[2][2 * 1 + 1]];
        v[13] = rotr32(v[13] ^ v[1], 8);
        v[9] = v[9] + v[13];
        v[5] = rotr32(v[5] ^ v[9], 7);
      } while (0);
      do {
        v[2] = v[2] + v[6] + m[blake2s_sigma[2][2 * 2 + 0]];
        v[14] = rotr32(v[14] ^ v[2], 16);
        v[10] = v[10] + v[14];
        v[6] = rotr32(v[6] ^ v[10], 12);
        v[2] = v[2] + v[6] + m[blake2s_sigma[2][2 * 2 + 1]];
        v[14] = rotr32(v[14] ^ v[2], 8);
        v[10] = v[10] + v[14];
        v[6] = rotr32(v[6] ^ v[10], 7);
      } while (0);
      do {
        v[3] = v[3] + v[7] + m[blake2s_sigma[2][2 * 3 + 0]];
        v[15] = rotr32(v[15] ^ v[3], 16);
        v[11] = v[11] + v[15];
        v[7] = rotr32(v[7] ^ v[11], 12);
        v[3] = v[3] + v[7] + m[blake2s_sigma[2][2 * 3 + 1]];
        v[15] = rotr32(v[15] ^ v[3], 8);
        v[11] = v[11] + v[15];
        v[7] = rotr32(v[7] ^ v[11], 7);
      } while (0);
      do {
        v[0] = v[0] + v[5] + m[blake2s_sigma[2][2 * 4 + 0]];
        v[15] = rotr32(v[15] ^ v[0], 16);
        v[10] = v[10] + v[15];
        v[5] = rotr32(v[5] ^ v[10], 12);
        v[0] = v[0] + v[5] + m[blake2s_sigma[2][2 * 4 + 1]];
        v[15] = rotr32(v[15] ^ v[0], 8);
        v[10] = v[10] + v[15];
        v[5] = rotr32(v[5] ^ v[10], 7);
      } while (0);
      do {
        v[1] = v[1] + v[6] + m[blake2s_sigma[2][2 * 5 + 0]];
        v[12] = rotr32(v[12] ^ v[1], 16);
        v[11] = v[11] + v[12];
        v[6] = rotr32(v[6] ^ v[11], 12);
        v[1] = v[1] + v[6] + m[blake2s_sigma[2][2 * 5 + 1]];
        v[12] = rotr32(v[12] ^ v[1], 8);
        v[11] = v[11] + v[12];
        v[6] = rotr32(v[6] ^ v[11], 7);
      } while (0);
      do {
        v[2] = v[2] + v[7] + m[blake2s_sigma[2][2 * 6 + 0]];
        v[13] = rotr32(v[13] ^ v[2], 16);
        v[8] = v[8] + v[13];
        v[7] = rotr32(v[7] ^ v[8], 12);
        v[2] = v[2] + v[7] + m[blake2s_sigma[2][2 * 6 + 1]];
        v[13] = rotr32(v[13] ^ v[2], 8);
        v[8] = v[8] + v[13];
        v[7] = rotr32(v[7] ^ v[8], 7);
      } while (0);
      do {
        v[3] = v[3] + v[4] + m[blake2s_sigma[2][2 * 7 + 0]];
        v[14] = rotr32(v[14] ^ v[3], 16);
        v[9] = v[9] + v[14];
        v[4] = rotr32(v[4] ^ v[9], 12);
        v[3] = v[3] + v[4] + m[blake2s_sigma[2][2 * 7 + 1]];
        v[14] = rotr32(v[14] ^ v[3], 8);
        v[9] = v[9] + v[14];
        v[4] = rotr32(v[4] ^ v[9], 7);
      } while (0);
    } while (0);
    do {
      do {
        v[0] = v[0] + v[4] + m[blake2s_sigma[3][2 * 0 + 0]];
        v[12] = rotr32(v[12] ^ v[0], 16);
        v[8] = v[8] + v[12];
        v[4] = rotr32(v[4] ^ v[8], 12);
        v[0] = v[0] + v[4] + m[blake2s_sigma[3][2 * 0 + 1]];
        v[12] = rotr32(v[12] ^ v[0], 8);
        v[8] = v[8] + v[12];
        v[4] = rotr32(v[4] ^ v[8], 7);
      } while (0);
      do {
        v[1] = v[1] + v[5] + m[blake2s_sigma[3][2 * 1 + 0]];
        v[13] = rotr32(v[13] ^ v[1], 16);
        v[9] = v[9] + v[13];
        v[5] = rotr32(v[5] ^ v[9], 12);
        v[1] = v[1] + v[5] + m[blake2s_sigma[3][2 * 1 + 1]];
        v[13] = rotr32(v[13] ^ v[1], 8);
        v[9] = v[9] + v[13];
        v[5] = rotr32(v[5] ^ v[9], 7);
      } while (0);
      do {
        v[2] = v[2] + v[6] + m[blake2s_sigma[3][2 * 2 + 0]];
        v[14] = rotr32(v[14] ^ v[2], 16);
        v[10] = v[10] + v[14];
        v[6] = rotr32(v[6] ^ v[10], 12);
        v[2] = v[2] + v[6] + m[blake2s_sigma[3][2 * 2 + 1]];
        v[14] = rotr32(v[14] ^ v[2], 8);
        v[10] = v[10] + v[14];
        v[6] = rotr32(v[6] ^ v[10], 7);
      } while (0);
      do {
        v[3] = v[3] + v[7] + m[blake2s_sigma[3][2 * 3 + 0]];
        v[15] = rotr32(v[15] ^ v[3], 16);
        v[11] = v[11] + v[15];
        v[7] = rotr32(v[7] ^ v[11], 12);
        v[3] = v[3] + v[7] + m[blake2s_sigma[3][2 * 3 + 1]];
        v[15] = rotr32(v[15] ^ v[3], 8);
        v[11] = v[11] + v[15];
        v[7] = rotr32(v[7] ^ v[11], 7);
      } while (0);
      do {
        v[0] = v[0] + v[5] + m[blake2s_sigma[3][2 * 4 + 0]];
        v[15] = rotr32(v[15] ^ v[0], 16);
        v[10] = v[10] + v[15];
        v[5] = rotr32(v[5] ^ v[10], 12);
        v[0] = v[0] + v[5] + m[blake2s_sigma[3][2 * 4 + 1]];
        v[15] = rotr32(v[15] ^ v[0], 8);
        v[10] = v[10] + v[15];
        v[5] = rotr32(v[5] ^ v[10], 7);
      } while (0);
      do {
        v[1] = v[1] + v[6] + m[blake2s_sigma[3][2 * 5 + 0]];
        v[12] = rotr32(v[12] ^ v[1], 16);
        v[11] = v[11] + v[12];
        v[6] = rotr32(v[6] ^ v[11], 12);
        v[1] = v[1] + v[6] + m[blake2s_sigma[3][2 * 5 + 1]];
        v[12] = rotr32(v[12] ^ v[1], 8);
        v[11] = v[11] + v[12];
        v[6] = rotr32(v[6] ^ v[11], 7);
      } while (0);
      do {
        v[2] = v[2] + v[7] + m[blake2s_sigma[3][2 * 6 + 0]];
        v[13] = rotr32(v[13] ^ v[2], 16);
        v[8] = v[8] + v[13];
        v[7] = rotr32(v[7] ^ v[8], 12);
        v[2] = v[2] + v[7] + m[blake2s_sigma[3][2 * 6 + 1]];
        v[13] = rotr32(v[13] ^ v[2], 8);
        v[8] = v[8] + v[13];
        v[7] = rotr32(v[7] ^ v[8], 7);
      } while (0);
      do {
        v[3] = v[3] + v[4] + m[blake2s_sigma[3][2 * 7 + 0]];
        v[14] = rotr32(v[14] ^ v[3], 16);
        v[9] = v[9] + v[14];
        v[4] = rotr32(v[4] ^ v[9], 12);
        v[3] = v[3] + v[4] + m[blake2s_sigma[3][2 * 7 + 1]];
        v[14] = rotr32(v[14] ^ v[3], 8);
        v[9] = v[9] + v[14];
        v[4] = rotr32(v[4] ^ v[9], 7);
      } while (0);
    } while (0);
    do {
      do {
        v[0] = v[0] + v[4] + m[blake2s_sigma[4][2 * 0 + 0]];
        v[12] = rotr32(v[12] ^ v[0], 16);
        v[8] = v[8] + v[12];
        v[4] = rotr32(v[4] ^ v[8], 12);
        v[0] = v[0] + v[4] + m[blake2s_sigma[4][2 * 0 + 1]];
        v[12] = rotr32(v[12] ^ v[0], 8);
        v[8] = v[8] + v[12];
        v[4] = rotr32(v[4] ^ v[8], 7);
      } while (0);
      do {
        v[1] = v[1] + v[5] + m[blake2s_sigma[4][2 * 1 + 0]];
        v[13] = rotr32(v[13] ^ v[1], 16);
        v[9] = v[9] + v[13];
        v[5] = rotr32(v[5] ^ v[9], 12);
        v[1] = v[1] + v[5] + m[blake2s_sigma[4][2 * 1 + 1]];
        v[13] = rotr32(v[13] ^ v[1], 8);
        v[9] = v[9] + v[13];
        v[5] = rotr32(v[5] ^ v[9], 7);
      } while (0);
      do {
        v[2] = v[2] + v[6] + m[blake2s_sigma[4][2 * 2 + 0]];
        v[14] = rotr32(v[14] ^ v[2], 16);
        v[10] = v[10] + v[14];
        v[6] = rotr32(v[6] ^ v[10], 12);
        v[2] = v[2] + v[6] + m[blake2s_sigma[4][2 * 2 + 1]];
        v[14] = rotr32(v[14] ^ v[2], 8);
        v[10] = v[10] + v[14];
        v[6] = rotr32(v[6] ^ v[10], 7);
      } while (0);
      do {
        v[3] = v[3] + v[7] + m[blake2s_sigma[4][2 * 3 + 0]];
        v[15] = rotr32(v[15] ^ v[3], 16);
        v[11] = v[11] + v[15];
        v[7] = rotr32(v[7] ^ v[11], 12);
        v[3] = v[3] + v[7] + m[blake2s_sigma[4][2 * 3 + 1]];
        v[15] = rotr32(v[15] ^ v[3], 8);
        v[11] = v[11] + v[15];
        v[7] = rotr32(v[7] ^ v[11], 7);
      } while (0);
      do {
        v[0] = v[0] + v[5] + m[blake2s_sigma[4][2 * 4 + 0]];
        v[15] = rotr32(v[15] ^ v[0], 16);
        v[10] = v[10] + v[15];
        v[5] = rotr32(v[5] ^ v[10], 12);
        v[0] = v[0] + v[5] + m[blake2s_sigma[4][2 * 4 + 1]];
        v[15] = rotr32(v[15] ^ v[0], 8);
        v[10] = v[10] + v[15];
        v[5] = rotr32(v[5] ^ v[10], 7);
      } while (0);
      do {
        v[1] = v[1] + v[6] + m[blake2s_sigma[4][2 * 5 + 0]];
        v[12] = rotr32(v[12] ^ v[1], 16);
        v[11] = v[11] + v[12];
        v[6] = rotr32(v[6] ^ v[11], 12);
        v[1] = v[1] + v[6] + m[blake2s_sigma[4][2 * 5 + 1]];
        v[12] = rotr32(v[12] ^ v[1], 8);
        v[11] = v[11] + v[12];
        v[6] = rotr32(v[6] ^ v[11], 7);
      } while (0);
      do {
        v[2] = v[2] + v[7] + m[blake2s_sigma[4][2 * 6 + 0]];
        v[13] = rotr32(v[13] ^ v[2], 16);
        v[8] = v[8] + v[13];
        v[7] = rotr32(v[7] ^ v[8], 12);
        v[2] = v[2] + v[7] + m[blake2s_sigma[4][2 * 6 + 1]];
        v[13] = rotr32(v[13] ^ v[2], 8);
        v[8] = v[8] + v[13];
        v[7] = rotr32(v[7] ^ v[8], 7);
      } while (0);
      do {
        v[3] = v[3] + v[4] + m[blake2s_sigma[4][2 * 7 + 0]];
        v[14] = rotr32(v[14] ^ v[3], 16);
        v[9] = v[9] + v[14];
        v[4] = rotr32(v[4] ^ v[9], 12);
        v[3] = v[3] + v[4] + m[blake2s_sigma[4][2 * 7 + 1]];
        v[14] = rotr32(v[14] ^ v[3], 8);
        v[9] = v[9] + v[14];
        v[4] = rotr32(v[4] ^ v[9], 7);
      } while (0);
    } while (0);
    do {
      do {
        v[0] = v[0] + v[4] + m[blake2s_sigma[5][2 * 0 + 0]];
        v[12] = rotr32(v[12] ^ v[0], 16);
        v[8] = v[8] + v[12];
        v[4] = rotr32(v[4] ^ v[8], 12);
        v[0] = v[0] + v[4] + m[blake2s_sigma[5][2 * 0 + 1]];
        v[12] = rotr32(v[12] ^ v[0], 8);
        v[8] = v[8] + v[12];
        v[4] = rotr32(v[4] ^ v[8], 7);
      } while (0);
      do {
        v[1] = v[1] + v[5] + m[blake2s_sigma[5][2 * 1 + 0]];
        v[13] = rotr32(v[13] ^ v[1], 16);
        v[9] = v[9] + v[13];
        v[5] = rotr32(v[5] ^ v[9], 12);
        v[1] = v[1] + v[5] + m[blake2s_sigma[5][2 * 1 + 1]];
        v[13] = rotr32(v[13] ^ v[1], 8);
        v[9] = v[9] + v[13];
        v[5] = rotr32(v[5] ^ v[9], 7);
      } while (0);
      do {
        v[2] = v[2] + v[6] + m[blake2s_sigma[5][2 * 2 + 0]];
        v[14] = rotr32(v[14] ^ v[2], 16);
        v[10] = v[10] + v[14];
        v[6] = rotr32(v[6] ^ v[10], 12);
        v[2] = v[2] + v[6] + m[blake2s_sigma[5][2 * 2 + 1]];
        v[14] = rotr32(v[14] ^ v[2], 8);
        v[10] = v[10] + v[14];
        v[6] = rotr32(v[6] ^ v[10], 7);
      } while (0);
      do {
        v[3] = v[3] + v[7] + m[blake2s_sigma[5][2 * 3 + 0]];
        v[15] = rotr32(v[15] ^ v[3], 16);
        v[11] = v[11] + v[15];
        v[7] = rotr32(v[7] ^ v[11], 12);
        v[3] = v[3] + v[7] + m[blake2s_sigma[5][2 * 3 + 1]];
        v[15] = rotr32(v[15] ^ v[3], 8);
        v[11] = v[11] + v[15];
        v[7] = rotr32(v[7] ^ v[11], 7);
      } while (0);
      do {
        v[0] = v[0] + v[5] + m[blake2s_sigma[5][2 * 4 + 0]];
        v[15] = rotr32(v[15] ^ v[0], 16);
        v[10] = v[10] + v[15];
        v[5] = rotr32(v[5] ^ v[10], 12);
        v[0] = v[0] + v[5] + m[blake2s_sigma[5][2 * 4 + 1]];
        v[15] = rotr32(v[15] ^ v[0], 8);
        v[10] = v[10] + v[15];
        v[5] = rotr32(v[5] ^ v[10], 7);
      } while (0);
      do {
        v[1] = v[1] + v[6] + m[blake2s_sigma[5][2 * 5 + 0]];
        v[12] = rotr32(v[12] ^ v[1], 16);
        v[11] = v[11] + v[12];
        v[6] = rotr32(v[6] ^ v[11], 12);
        v[1] = v[1] + v[6] + m[blake2s_sigma[5][2 * 5 + 1]];
        v[12] = rotr32(v[12] ^ v[1], 8);
        v[11] = v[11] + v[12];
        v[6] = rotr32(v[6] ^ v[11], 7);
      } while (0);
      do {
        v[2] = v[2] + v[7] + m[blake2s_sigma[5][2 * 6 + 0]];
        v[13] = rotr32(v[13] ^ v[2], 16);
        v[8] = v[8] + v[13];
        v[7] = rotr32(v[7] ^ v[8], 12);
        v[2] = v[2] + v[7] + m[blake2s_sigma[5][2 * 6 + 1]];
        v[13] = rotr32(v[13] ^ v[2], 8);
        v[8] = v[8] + v[13];
        v[7] = rotr32(v[7] ^ v[8], 7);
      } while (0);
      do {
        v[3] = v[3] + v[4] + m[blake2s_sigma[5][2 * 7 + 0]];
        v[14] = rotr32(v[14] ^ v[3], 16);
        v[9] = v[9] + v[14];
        v[4] = rotr32(v[4] ^ v[9], 12);
        v[3] = v[3] + v[4] + m[blake2s_sigma[5][2 * 7 + 1]];
        v[14] = rotr32(v[14] ^ v[3], 8);
        v[9] = v[9] + v[14];
        v[4] = rotr32(v[4] ^ v[9], 7);
      } while (0);
    } while (0);
    do {
      do {
        v[0] = v[0] + v[4] + m[blake2s_sigma[6][2 * 0 + 0]];
        v[12] = rotr32(v[12] ^ v[0], 16);
        v[8] = v[8] + v[12];
        v[4] = rotr32(v[4] ^ v[8], 12);
        v[0] = v[0] + v[4] + m[blake2s_sigma[6][2 * 0 + 1]];
        v[12] = rotr32(v[12] ^ v[0], 8);
        v[8] = v[8] + v[12];
        v[4] = rotr32(v[4] ^ v[8], 7);
      } while (0);
      do {
        v[1] = v[1] + v[5] + m[blake2s_sigma[6][2 * 1 + 0]];
        v[13] = rotr32(v[13] ^ v[1], 16);
        v[9] = v[9] + v[13];
        v[5] = rotr32(v[5] ^ v[9], 12);
        v[1] = v[1] + v[5] + m[blake2s_sigma[6][2 * 1 + 1]];
        v[13] = rotr32(v[13] ^ v[1], 8);
        v[9] = v[9] + v[13];
        v[5] = rotr32(v[5] ^ v[9], 7);
      } while (0);
      do {
        v[2] = v[2] + v[6] + m[blake2s_sigma[6][2 * 2 + 0]];
        v[14] = rotr32(v[14] ^ v[2], 16);
        v[10] = v[10] + v[14];
        v[6] = rotr32(v[6] ^ v[10], 12);
        v[2] = v[2] + v[6] + m[blake2s_sigma[6][2 * 2 + 1]];
        v[14] = rotr32(v[14] ^ v[2], 8);
        v[10] = v[10] + v[14];
        v[6] = rotr32(v[6] ^ v[10], 7);
      } while (0);
      do {
        v[3] = v[3] + v[7] + m[blake2s_sigma[6][2 * 3 + 0]];
        v[15] = rotr32(v[15] ^ v[3], 16);
        v[11] = v[11] + v[15];
        v[7] = rotr32(v[7] ^ v[11], 12);
        v[3] = v[3] + v[7] + m[blake2s_sigma[6][2 * 3 + 1]];
        v[15] = rotr32(v[15] ^ v[3], 8);
        v[11] = v[11] + v[15];
        v[7] = rotr32(v[7] ^ v[11], 7);
      } while (0);
      do {
        v[0] = v[0] + v[5] + m[blake2s_sigma[6][2 * 4 + 0]];
        v[15] = rotr32(v[15] ^ v[0], 16);
        v[10] = v[10] + v[15];
        v[5] = rotr32(v[5] ^ v[10], 12);
        v[0] = v[0] + v[5] + m[blake2s_sigma[6][2 * 4 + 1]];
        v[15] = rotr32(v[15] ^ v[0], 8);
        v[10] = v[10] + v[15];
        v[5] = rotr32(v[5] ^ v[10], 7);
      } while (0);
      do {
        v[1] = v[1] + v[6] + m[blake2s_sigma[6][2 * 5 + 0]];
        v[12] = rotr32(v[12] ^ v[1], 16);
        v[11] = v[11] + v[12];
        v[6] = rotr32(v[6] ^ v[11], 12);
        v[1] = v[1] + v[6] + m[blake2s_sigma[6][2 * 5 + 1]];
        v[12] = rotr32(v[12] ^ v[1], 8);
        v[11] = v[11] + v[12];
        v[6] = rotr32(v[6] ^ v[11], 7);
      } while (0);
      do {
        v[2] = v[2] + v[7] + m[blake2s_sigma[6][2 * 6 + 0]];
        v[13] = rotr32(v[13] ^ v[2], 16);
        v[8] = v[8] + v[13];
        v[7] = rotr32(v[7] ^ v[8], 12);
        v[2] = v[2] + v[7] + m[blake2s_sigma[6][2 * 6 + 1]];
        v[13] = rotr32(v[13] ^ v[2], 8);
        v[8] = v[8] + v[13];
        v[7] = rotr32(v[7] ^ v[8], 7);
      } while (0);
      do {
        v[3] = v[3] + v[4] + m[blake2s_sigma[6][2 * 7 + 0]];
        v[14] = rotr32(v[14] ^ v[3], 16);
        v[9] = v[9] + v[14];
        v[4] = rotr32(v[4] ^ v[9], 12);
        v[3] = v[3] + v[4] + m[blake2s_sigma[6][2 * 7 + 1]];
        v[14] = rotr32(v[14] ^ v[3], 8);
        v[9] = v[9] + v[14];
        v[4] = rotr32(v[4] ^ v[9], 7);
      } while (0);
    } while (0);
    do {
      do {
        v[0] = v[0] + v[4] + m[blake2s_sigma[7][2 * 0 + 0]];
        v[12] = rotr32(v[12] ^ v[0], 16);
        v[8] = v[8] + v[12];
        v[4] = rotr32(v[4] ^ v[8], 12);
        v[0] = v[0] + v[4] + m[blake2s_sigma[7][2 * 0 + 1]];
        v[12] = rotr32(v[12] ^ v[0], 8);
        v[8] = v[8] + v[12];
        v[4] = rotr32(v[4] ^ v[8], 7);
      } while (0);
      do {
        v[1] = v[1] + v[5] + m[blake2s_sigma[7][2 * 1 + 0]];
        v[13] = rotr32(v[13] ^ v[1], 16);
        v[9] = v[9] + v[13];
        v[5] = rotr32(v[5] ^ v[9], 12);
        v[1] = v[1] + v[5] + m[blake2s_sigma[7][2 * 1 + 1]];
        v[13] = rotr32(v[13] ^ v[1], 8);
        v[9] = v[9] + v[13];
        v[5] = rotr32(v[5] ^ v[9], 7);
      } while (0);
      do {
        v[2] = v[2] + v[6] + m[blake2s_sigma[7][2 * 2 + 0]];
        v[14] = rotr32(v[14] ^ v[2], 16);
        v[10] = v[10] + v[14];
        v[6] = rotr32(v[6] ^ v[10], 12);
        v[2] = v[2] + v[6] + m[blake2s_sigma[7][2 * 2 + 1]];
        v[14] = rotr32(v[14] ^ v[2], 8);
        v[10] = v[10] + v[14];
        v[6] = rotr32(v[6] ^ v[10], 7);
      } while (0);
      do {
        v[3] = v[3] + v[7] + m[blake2s_sigma[7][2 * 3 + 0]];
        v[15] = rotr32(v[15] ^ v[3], 16);
        v[11] = v[11] + v[15];
        v[7] = rotr32(v[7] ^ v[11], 12);
        v[3] = v[3] + v[7] + m[blake2s_sigma[7][2 * 3 + 1]];
        v[15] = rotr32(v[15] ^ v[3], 8);
        v[11] = v[11] + v[15];
        v[7] = rotr32(v[7] ^ v[11], 7);
      } while (0);
      do {
        v[0] = v[0] + v[5] + m[blake2s_sigma[7][2 * 4 + 0]];
        v[15] = rotr32(v[15] ^ v[0], 16);
        v[10] = v[10] + v[15];
        v[5] = rotr32(v[5] ^ v[10], 12);
        v[0] = v[0] + v[5] + m[blake2s_sigma[7][2 * 4 + 1]];
        v[15] = rotr32(v[15] ^ v[0], 8);
        v[10] = v[10] + v[15];
        v[5] = rotr32(v[5] ^ v[10], 7);
      } while (0);
      do {
        v[1] = v[1] + v[6] + m[blake2s_sigma[7][2 * 5 + 0]];
        v[12] = rotr32(v[12] ^ v[1], 16);
        v[11] = v[11] + v[12];
        v[6] = rotr32(v[6] ^ v[11], 12);
        v[1] = v[1] + v[6] + m[blake2s_sigma[7][2 * 5 + 1]];
        v[12] = rotr32(v[12] ^ v[1], 8);
        v[11] = v[11] + v[12];
        v[6] = rotr32(v[6] ^ v[11], 7);
      } while (0);
      do {
        v[2] = v[2] + v[7] + m[blake2s_sigma[7][2 * 6 + 0]];
        v[13] = rotr32(v[13] ^ v[2], 16);
        v[8] = v[8] + v[13];
        v[7] = rotr32(v[7] ^ v[8], 12);
        v[2] = v[2] + v[7] + m[blake2s_sigma[7][2 * 6 + 1]];
        v[13] = rotr32(v[13] ^ v[2], 8);
        v[8] = v[8] + v[13];
        v[7] = rotr32(v[7] ^ v[8], 7);
      } while (0);
      do {
        v[3] = v[3] + v[4] + m[blake2s_sigma[7][2 * 7 + 0]];
        v[14] = rotr32(v[14] ^ v[3], 16);
        v[9] = v[9] + v[14];
        v[4] = rotr32(v[4] ^ v[9], 12);
        v[3] = v[3] + v[4] + m[blake2s_sigma[7][2 * 7 + 1]];
        v[14] = rotr32(v[14] ^ v[3], 8);
        v[9] = v[9] + v[14];
        v[4] = rotr32(v[4] ^ v[9], 7);
      } while (0);
    } while (0);
    do {
      do {
        v[0] = v[0] + v[4] + m[blake2s_sigma[8][2 * 0 + 0]];
        v[12] = rotr32(v[12] ^ v[0], 16);
        v[8] = v[8] + v[12];
        v[4] = rotr32(v[4] ^ v[8], 12);
        v[0] = v[0] + v[4] + m[blake2s_sigma[8][2 * 0 + 1]];
        v[12] = rotr32(v[12] ^ v[0], 8);
        v[8] = v[8] + v[12];
        v[4] = rotr32(v[4] ^ v[8], 7);
      } while (0);
      do {
        v[1] = v[1] + v[5] + m[blake2s_sigma[8][2 * 1 + 0]];
        v[13] = rotr32(v[13] ^ v[1], 16);
        v[9] = v[9] + v[13];
        v[5] = rotr32(v[5] ^ v[9], 12);
        v[1] = v[1] + v[5] + m[blake2s_sigma[8][2 * 1 + 1]];
        v[13] = rotr32(v[13] ^ v[1], 8);
        v[9] = v[9] + v[13];
        v[5] = rotr32(v[5] ^ v[9], 7);
      } while (0);
      do {
        v[2] = v[2] + v[6] + m[blake2s_sigma[8][2 * 2 + 0]];
        v[14] = rotr32(v[14] ^ v[2], 16);
        v[10] = v[10] + v[14];
        v[6] = rotr32(v[6] ^ v[10], 12);
        v[2] = v[2] + v[6] + m[blake2s_sigma[8][2 * 2 + 1]];
        v[14] = rotr32(v[14] ^ v[2], 8);
        v[10] = v[10] + v[14];
        v[6] = rotr32(v[6] ^ v[10], 7);
      } while (0);
      do {
        v[3] = v[3] + v[7] + m[blake2s_sigma[8][2 * 3 + 0]];
        v[15] = rotr32(v[15] ^ v[3], 16);
        v[11] = v[11] + v[15];
        v[7] = rotr32(v[7] ^ v[11], 12);
        v[3] = v[3] + v[7] + m[blake2s_sigma[8][2 * 3 + 1]];
        v[15] = rotr32(v[15] ^ v[3], 8);
        v[11] = v[11] + v[15];
        v[7] = rotr32(v[7] ^ v[11], 7);
      } while (0);
      do {
        v[0] = v[0] + v[5] + m[blake2s_sigma[8][2 * 4 + 0]];
        v[15] = rotr32(v[15] ^ v[0], 16);
        v[10] = v[10] + v[15];
        v[5] = rotr32(v[5] ^ v[10], 12);
        v[0] = v[0] + v[5] + m[blake2s_sigma[8][2 * 4 + 1]];
        v[15] = rotr32(v[15] ^ v[0], 8);
        v[10] = v[10] + v[15];
        v[5] = rotr32(v[5] ^ v[10], 7);
      } while (0);
      do {
        v[1] = v[1] + v[6] + m[blake2s_sigma[8][2 * 5 + 0]];
        v[12] = rotr32(v[12] ^ v[1], 16);
        v[11] = v[11] + v[12];
        v[6] = rotr32(v[6] ^ v[11], 12);
        v[1] = v[1] + v[6] + m[blake2s_sigma[8][2 * 5 + 1]];
        v[12] = rotr32(v[12] ^ v[1], 8);
        v[11] = v[11] + v[12];
        v[6] = rotr32(v[6] ^ v[11], 7);
      } while (0);
      do {
        v[2] = v[2] + v[7] + m[blake2s_sigma[8][2 * 6 + 0]];
        v[13] = rotr32(v[13] ^ v[2], 16);
        v[8] = v[8] + v[13];
        v[7] = rotr32(v[7] ^ v[8], 12);
        v[2] = v[2] + v[7] + m[blake2s_sigma[8][2 * 6 + 1]];
        v[13] = rotr32(v[13] ^ v[2], 8);
        v[8] = v[8] + v[13];
        v[7] = rotr32(v[7] ^ v[8], 7);
      } while (0);
      do {
        v[3] = v[3] + v[4] + m[blake2s_sigma[8][2 * 7 + 0]];
        v[14] = rotr32(v[14] ^ v[3], 16);
        v[9] = v[9] + v[14];
        v[4] = rotr32(v[4] ^ v[9], 12);
        v[3] = v[3] + v[4] + m[blake2s_sigma[8][2 * 7 + 1]];
        v[14] = rotr32(v[14] ^ v[3], 8);
        v[9] = v[9] + v[14];
        v[4] = rotr32(v[4] ^ v[9], 7);
      } while (0);
    } while (0);
    do {
      do {
        v[0] = v[0] + v[4] + m[blake2s_sigma[9][2 * 0 + 0]];
        v[12] = rotr32(v[12] ^ v[0], 16);
        v[8] = v[8] + v[12];
        v[4] = rotr32(v[4] ^ v[8], 12);
        v[0] = v[0] + v[4] + m[blake2s_sigma[9][2 * 0 + 1]];
        v[12] = rotr32(v[12] ^ v[0], 8);
        v[8] = v[8] + v[12];
        v[4] = rotr32(v[4] ^ v[8], 7);
      } while (0);
      do {
        v[1] = v[1] + v[5] + m[blake2s_sigma[9][2 * 1 + 0]];
        v[13] = rotr32(v[13] ^ v[1], 16);
        v[9] = v[9] + v[13];
        v[5] = rotr32(v[5] ^ v[9], 12);
        v[1] = v[1] + v[5] + m[blake2s_sigma[9][2 * 1 + 1]];
        v[13] = rotr32(v[13] ^ v[1], 8);
        v[9] = v[9] + v[13];
        v[5] = rotr32(v[5] ^ v[9], 7);
      } while (0);
      do {
        v[2] = v[2] + v[6] + m[blake2s_sigma[9][2 * 2 + 0]];
        v[14] = rotr32(v[14] ^ v[2], 16);
        v[10] = v[10] + v[14];
        v[6] = rotr32(v[6] ^ v[10], 12);
        v[2] = v[2] + v[6] + m[blake2s_sigma[9][2 * 2 + 1]];
        v[14] = rotr32(v[14] ^ v[2], 8);
        v[10] = v[10] + v[14];
        v[6] = rotr32(v[6] ^ v[10], 7);
      } while (0);
      do {
        v[3] = v[3] + v[7] + m[blake2s_sigma[9][2 * 3 + 0]];
        v[15] = rotr32(v[15] ^ v[3], 16);
        v[11] = v[11] + v[15];
        v[7] = rotr32(v[7] ^ v[11], 12);
        v[3] = v[3] + v[7] + m[blake2s_sigma[9][2 * 3 + 1]];
        v[15] = rotr32(v[15] ^ v[3], 8);
        v[11] = v[11] + v[15];
        v[7] = rotr32(v[7] ^ v[11], 7);
      } while (0);
      do {
        v[0] = v[0] + v[5] + m[blake2s_sigma[9][2 * 4 + 0]];
        v[15] = rotr32(v[15] ^ v[0], 16);
        v[10] = v[10] + v[15];
        v[5] = rotr32(v[5] ^ v[10], 12);
        v[0] = v[0] + v[5] + m[blake2s_sigma[9][2 * 4 + 1]];
        v[15] = rotr32(v[15] ^ v[0], 8);
        v[10] = v[10] + v[15];
        v[5] = rotr32(v[5] ^ v[10], 7);
      } while (0);
      do {
        v[1] = v[1] + v[6] + m[blake2s_sigma[9][2 * 5 + 0]];
        v[12] = rotr32(v[12] ^ v[1], 16);
        v[11] = v[11] + v[12];
        v[6] = rotr32(v[6] ^ v[11], 12);
        v[1] = v[1] + v[6] + m[blake2s_sigma[9][2 * 5 + 1]];
        v[12] = rotr32(v[12] ^ v[1], 8);
        v[11] = v[11] + v[12];
        v[6] = rotr32(v[6] ^ v[11], 7);
      } while (0);
      do {
        v[2] = v[2] + v[7] + m[blake2s_sigma[9][2 * 6 + 0]];
        v[13] = rotr32(v[13] ^ v[2], 16);
        v[8] = v[8] + v[13];
        v[7] = rotr32(v[7] ^ v[8], 12);
        v[2] = v[2] + v[7] + m[blake2s_sigma[9][2 * 6 + 1]];
        v[13] = rotr32(v[13] ^ v[2], 8);
        v[8] = v[8] + v[13];
        v[7] = rotr32(v[7] ^ v[8], 7);
      } while (0);
      do {
        v[3] = v[3] + v[4] + m[blake2s_sigma[9][2 * 7 + 0]];
        v[14] = rotr32(v[14] ^ v[3], 16);
        v[9] = v[9] + v[14];
        v[4] = rotr32(v[4] ^ v[9], 12);
        v[3] = v[3] + v[4] + m[blake2s_sigma[9][2 * 7 + 1]];
        v[14] = rotr32(v[14] ^ v[3], 8);
        v[9] = v[9] + v[14];
        v[4] = rotr32(v[4] ^ v[9], 7);
      } while (0);
    } while (0);
    for (i = 0; i < 8; ++i) {
      S->h[i] = v[i] ^= v[i + 8] ^ S->h[i];
    }
    blocks += increment;
    len -= increment;
  } while (len);
}

c_fn int ossl_blake2s_update(BLAKE2S_CTX * c, const void * data, size_t datalen) {
  const uint8_t * in = data;
  size_t fill;
  fill = (sizeof((c->buf))) - c->buflen;
  if (datalen > fill) {
    if (c->buflen) {
      memcpy(c->buf + c->buflen, in, fill);
      blake2s_compress(c, c->buf, 64);
      c->buflen = 0;
      in += fill;
      datalen -= fill;
    }
    if (datalen > 64) {
      size_t stashlen = datalen % 64;
      stashlen = stashlen ? stashlen : 64;
      datalen -= stashlen;
      blake2s_compress(c, in, datalen);
      in += datalen;
      datalen = stashlen;
    }
  }
  ((void)(0));
  memcpy(c->buf + c->buflen, in, datalen);
  c->buflen += datalen;
  return 1;
}

c_fn int ossl_blake2s_final(unsigned char * md, BLAKE2S_CTX * c) {
  uint8_t outbuffer[32] = { 0 };
  uint8_t * target = outbuffer;
  int iter = (int)((c->outlen + 3) / 4);
  int i;
  if ((c->outlen % (sizeof((c->h[0])))) == 0)
    target = md;
  blake2s_set_lastblock(c);
  memset(c->buf + c->buflen, 0, (sizeof((c->buf))) - c->buflen);
  blake2s_compress(c, c->buf, c->buflen);
  for (i = 0; i < iter; ++i)
    store32(target + (sizeof((c->h[i]))) * i, c->h[i]);
  if (target != md) {
    memcpy(md, target, c->outlen);
    OPENSSL_cleanse(target, (sizeof((outbuffer))));
  }
  OPENSSL_cleanse(c, (sizeof(BLAKE2S_CTX)));
  return 1;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsDigests.Blake2sProv
