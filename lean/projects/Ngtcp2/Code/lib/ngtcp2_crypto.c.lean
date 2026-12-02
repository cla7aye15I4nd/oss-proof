import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Crypto

open C99

c_tu_begin sourceTU "lib/ngtcp2_crypto.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int64_t int64_t;

c_fn static inline __uint64_t __bswap_64(__uint64_t __bsx) {
  return ((((__bsx) & 18374686479671623680ULL) >> 56) | (((__bsx) & 71776119061217280ULL) >> 40) | (((__bsx) & 280375465082880ULL) >> 24) | (((__bsx) & 1095216660480ULL) >> 8) | (((__bsx) & 4278190080ULL) << 8) | (((__bsx) & 16711680ULL) << 24) | (((__bsx) & 65280ULL) << 40) | (((__bsx) & 255ULL) << 56));
}

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_typedef void * (*ngtcp2_malloc)(size_t, void *);

c_typedef void (*ngtcp2_free)(void *, void *);

c_typedef void * (*ngtcp2_calloc)(size_t, size_t, void *);

c_typedef void * (*ngtcp2_realloc)(void *, size_t, void *);

c_struct ngtcp2_mem {
  void * user_data;
  ngtcp2_malloc malloc;
  ngtcp2_free free;
  ngtcp2_calloc calloc;
  ngtcp2_realloc realloc;
};

c_typedef struct ngtcp2_mem ngtcp2_mem;

c_struct ngtcp2_vec {
  uint8_t * base;
  size_t len;
};

c_typedef struct ngtcp2_vec ngtcp2_vec;

c_struct ngtcp2_crypto_aead_ctx {
  void * native_handle;
};

c_typedef struct ngtcp2_crypto_aead_ctx ngtcp2_crypto_aead_ctx;

c_proto void ngtcp2_secure_clear(void * data, size_t len);

c_proto void * ngtcp2_mem_malloc(const ngtcp2_mem * mem, size_t size);

c_proto void ngtcp2_mem_free(const ngtcp2_mem * mem, void * ptr);

c_struct ngtcp2_crypto_km {
  ngtcp2_vec secret;
  ngtcp2_crypto_aead_ctx aead_ctx;
  ngtcp2_vec iv;
  int64_t pkt_num;
  uint64_t use_count;
  uint8_t flags;
};

c_typedef struct ngtcp2_crypto_km ngtcp2_crypto_km;

c_proto int ngtcp2_crypto_km_new(ngtcp2_crypto_km * * pckm, const uint8_t * secret, size_t secretlen, const ngtcp2_crypto_aead_ctx * aead_ctx, const uint8_t * iv, size_t ivlen, const ngtcp2_mem * mem);

c_proto int ngtcp2_crypto_km_nocopy_new(ngtcp2_crypto_km * * pckm, size_t secretlen, size_t ivlen, const ngtcp2_mem * mem);

c_proto void ngtcp2_crypto_km_del(ngtcp2_crypto_km * ckm, const ngtcp2_mem * mem);

c_proto void ngtcp2_crypto_create_nonce(uint8_t * dest, const uint8_t * iv, size_t ivlen, int64_t pkt_num);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_fn int ngtcp2_crypto_km_new(ngtcp2_crypto_km * * pckm, const uint8_t * secret, size_t secretlen, const ngtcp2_crypto_aead_ctx * aead_ctx, const uint8_t * iv, size_t ivlen, const ngtcp2_mem * mem) {
  int rv = ngtcp2_crypto_km_nocopy_new(pckm, secretlen, ivlen, mem);
  if (rv != 0) {
    return rv;
  }
  if (secretlen) {
    memcpy((*pckm)->secret.base, secret, secretlen);
  }
  if (aead_ctx) {
    (*pckm)->aead_ctx = *aead_ctx;
  }
  memcpy((*pckm)->iv.base, iv, ivlen);
  return 0;
}

c_fn int ngtcp2_crypto_km_nocopy_new(ngtcp2_crypto_km * * pckm, size_t secretlen, size_t ivlen, const ngtcp2_mem * mem) {
  size_t len;
  uint8_t * p;
  len = (sizeof(ngtcp2_crypto_km)) + secretlen + ivlen;
  *pckm = ngtcp2_mem_malloc(mem, len);
  if (*pckm == ((void *)0)) {
    return -501;
  }
  p = (uint8_t *)(*pckm) + (sizeof(ngtcp2_crypto_km));
  **pckm = (ngtcp2_crypto_km){ { p, secretlen }, { 0 }, { p + secretlen, ivlen }, -1, 0, 0U };
  return 0;
}

c_fn void ngtcp2_crypto_km_del(ngtcp2_crypto_km * ckm, const ngtcp2_mem * mem) {
  if (ckm == ((void *)0)) {
    return;
  }
  if (ckm->secret.len) {
    ngtcp2_secure_clear(ckm->secret.base, ckm->secret.len);
  }
  ngtcp2_mem_free(mem, ckm);
}

c_fn void ngtcp2_crypto_create_nonce(uint8_t * dest, const uint8_t * iv, size_t ivlen, int64_t pkt_num) {
  uint64_t n;
  ((void)(sizeof(((ivlen >= (sizeof((n)))) ? 1 : 0))), __c_stmt_expr({ if (ivlen >= (sizeof((n)))) { } else __assert_fail("ivlen >= sizeof(n)", __FILE__, 104, __PRETTY_FUNCTION__); }));
  memcpy(dest, iv, ivlen);
  dest += ivlen - (sizeof((n)));
  memcpy(&n, dest, (sizeof((n))));
  n ^= __bswap_64((uint64_t)pkt_num);
  memcpy(dest, &n, (sizeof((n))));
}

c_tu_end sourceTU

end Ngtcp2.Crypto
