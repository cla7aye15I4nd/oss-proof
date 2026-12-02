import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRand.RandPool

open C99

c_tu_begin sourceTU "crypto/rand/rand_pool.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_pp "void * CRYPTO_secure_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_secure_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_secure_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct rand_pool_st {
  unsigned char * buffer;
  size_t len;
  int attached;
  int secure;
  size_t min_len;
  size_t max_len;
  size_t alloc_len;
  size_t entropy;
  size_t entropy_requested;
};

c_typedef struct rand_pool_st RAND_POOL;

c_proto size_t ossl_rand_pool_entropy_needed(RAND_POOL * pool);

c_fn RAND_POOL * ossl_rand_pool_new(int entropy_requested, int secure, size_t min_len, size_t max_len) {
  RAND_POOL * pool = CRYPTO_zalloc((sizeof((*pool))), "crypto/rand/rand_pool.c", 24);
  size_t min_alloc_size = ((secure) ? 16 : 48);
  if (pool == ((void *)0))
    return ((void *)0);
  pool->min_len = min_len;
  pool->max_len = (max_len > (256 * 3 * (256 / 16))) ? (256 * 3 * (256 / 16)) : max_len;
  pool->alloc_len = min_len < min_alloc_size ? min_alloc_size : min_len;
  if (pool->alloc_len > pool->max_len)
    pool->alloc_len = pool->max_len;
  if (secure)
    pool->buffer = CRYPTO_secure_zalloc(pool->alloc_len, "crypto/rand/rand_pool.c", 37);
  else
    pool->buffer = CRYPTO_zalloc(pool->alloc_len, "crypto/rand/rand_pool.c", 39);
  if (pool->buffer == ((void *)0))
    goto err;
  pool->entropy_requested = entropy_requested;
  pool->secure = secure;
  return pool;
  err:
  CRYPTO_free(pool, "crypto/rand/rand_pool.c", 49);
  return ((void *)0);
}

c_fn RAND_POOL * ossl_rand_pool_attach(const unsigned char * buffer, size_t len, size_t entropy) {
  RAND_POOL * pool = CRYPTO_zalloc((sizeof((*pool))), "crypto/rand/rand_pool.c", 62);
  if (pool == ((void *)0))
    return ((void *)0);
  pool->buffer = (unsigned char *)buffer;
  pool->len = len;
  pool->attached = 1;
  pool->min_len = pool->max_len = pool->alloc_len = pool->len;
  pool->entropy = entropy;
  return pool;
}

c_fn void ossl_rand_pool_free(RAND_POOL * pool) {
  if (pool == ((void *)0))
    return;
  if (!pool->attached) {
    if (pool->secure)
      CRYPTO_secure_clear_free(pool->buffer, pool->alloc_len, "crypto/rand/rand_pool.c", 99);
    else
      CRYPTO_clear_free(pool->buffer, pool->alloc_len, "crypto/rand/rand_pool.c", 101);
  }
  CRYPTO_free(pool, "crypto/rand/rand_pool.c", 104);
}

c_fn const unsigned char * ossl_rand_pool_buffer(RAND_POOL * pool) {
  return pool->buffer;
}

c_fn size_t ossl_rand_pool_entropy(RAND_POOL * pool) {
  return pool->entropy;
}

c_fn size_t ossl_rand_pool_length(RAND_POOL * pool) {
  return pool->len;
}

c_fn unsigned char * ossl_rand_pool_detach(RAND_POOL * pool) {
  unsigned char * ret = pool->buffer;
  pool->buffer = ((void *)0);
  pool->entropy = 0;
  return ret;
}

c_fn void ossl_rand_pool_reattach(RAND_POOL * pool, unsigned char * buffer) {
  pool->buffer = buffer;
  OPENSSL_cleanse(pool->buffer, pool->len);
  pool->len = 0;
}

c_fn size_t ossl_rand_pool_entropy_available(RAND_POOL * pool) {
  if (pool->entropy < pool->entropy_requested)
    return 0;
  if (pool->len < pool->min_len)
    return 0;
  return pool->entropy;
}

c_fn size_t ossl_rand_pool_entropy_needed(RAND_POOL * pool) {
  if (pool->entropy < pool->entropy_requested)
    return pool->entropy_requested - pool->entropy;
  return 0;
}

c_fn static int rand_pool_grow(RAND_POOL * pool, size_t len) {
  if (len > pool->alloc_len - pool->len) {
    unsigned char * p;
    const size_t limit = pool->max_len / 2;
    size_t newlen = pool->alloc_len;
    if (pool->attached || len > pool->max_len - pool->len) {
      (ERR_new(), ERR_set_debug("crypto/rand/rand_pool.c", 204, __func__), ERR_set_error)((36), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    do
      newlen = newlen < limit ? newlen * 2 : pool->max_len;
    while (len > newlen - pool->len);
    if (pool->secure)
      p = CRYPTO_secure_zalloc(newlen, "crypto/rand/rand_pool.c", 213);
    else
      p = CRYPTO_zalloc(newlen, "crypto/rand/rand_pool.c", 215);
    if (p == ((void *)0))
      return 0;
    memcpy(p, pool->buffer, pool->len);
    if (pool->secure)
      CRYPTO_secure_clear_free(pool->buffer, pool->alloc_len, "crypto/rand/rand_pool.c", 220);
    else
      CRYPTO_clear_free(pool->buffer, pool->alloc_len, "crypto/rand/rand_pool.c", 222);
    pool->buffer = p;
    pool->alloc_len = newlen;
  }
  return 1;
}

c_fn size_t ossl_rand_pool_bytes_needed(RAND_POOL * pool, unsigned int entropy_factor) {
  size_t bytes_needed;
  size_t entropy_needed = ossl_rand_pool_entropy_needed(pool);
  if (entropy_factor < 1) {
    (ERR_new(), ERR_set_debug("crypto/rand/rand_pool.c", 241, __func__), ERR_set_error)((36), (105), ((void *)0));
    return 0;
  }
  bytes_needed = (((entropy_needed) * (entropy_factor) + 7) / 8);
  if (bytes_needed > pool->max_len - pool->len) {
    (ERR_new(), ERR_set_debug("crypto/rand/rand_pool.c", 249, __func__), ERR_set_error)(36, 125, "entropy_factor=%u, entropy_needed=%zu, bytes_needed=%zu,pool->max_len=%zu, pool->len=%zu", entropy_factor, entropy_needed, bytes_needed, pool->max_len, pool->len);
    return 0;
  }
  if (pool->len < pool->min_len && bytes_needed < pool->min_len - pool->len)
    bytes_needed = pool->min_len - pool->len;
  if (!rand_pool_grow(pool, bytes_needed)) {
    pool->max_len = pool->len = 0;
    return 0;
  }
  return bytes_needed;
}

c_fn size_t ossl_rand_pool_bytes_remaining(RAND_POOL * pool) {
  return pool->max_len - pool->len;
}

c_fn int ossl_rand_pool_add(RAND_POOL * pool, const unsigned char * buffer, size_t len, size_t entropy) {
  if (len > pool->max_len - pool->len) {
    (ERR_new(), ERR_set_debug("crypto/rand/rand_pool.c", 301, __func__), ERR_set_error)((36), (106), ((void *)0));
    return 0;
  }
  if (pool->buffer == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rand/rand_pool.c", 306, __func__), ERR_set_error)((36), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (len > 0) {
    if (pool->alloc_len > pool->len && pool->buffer + pool->len == buffer) {
      (ERR_new(), ERR_set_debug("crypto/rand/rand_pool.c", 320, __func__), ERR_set_error)((36), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    if (!rand_pool_grow(pool, len))
      return 0;
    memcpy(pool->buffer + pool->len, buffer, len);
    pool->len += len;
    pool->entropy += entropy;
  }
  return 1;
}

c_fn unsigned char * ossl_rand_pool_add_begin(RAND_POOL * pool, size_t len) {
  if (len == 0)
    return ((void *)0);
  if (len > pool->max_len - pool->len) {
    (ERR_new(), ERR_set_debug("crypto/rand/rand_pool.c", 358, __func__), ERR_set_error)((36), (125), ((void *)0));
    return ((void *)0);
  }
  if (pool->buffer == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rand/rand_pool.c", 363, __func__), ERR_set_error)((36), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if (!rand_pool_grow(pool, len))
    return ((void *)0);
  return pool->buffer + pool->len;
}

c_fn int ossl_rand_pool_add_end(RAND_POOL * pool, size_t len, size_t entropy) {
  if (len > pool->alloc_len - pool->len) {
    (ERR_new(), ERR_set_debug("crypto/rand/rand_pool.c", 394, __func__), ERR_set_error)((36), (125), ((void *)0));
    return 0;
  }
  if (len > 0) {
    pool->len += len;
    pool->entropy += entropy;
  }
  return 1;
}

c_fn int ossl_rand_pool_adin_mix_in(RAND_POOL * pool, const unsigned char * adin, size_t adin_len) {
  if (adin == ((void *)0) || adin_len == 0)
    return 1;
  if (pool->buffer == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rand/rand_pool.c", 425, __func__), ERR_set_error)((36), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (pool->len == 0) {
    (ERR_new(), ERR_set_debug("crypto/rand/rand_pool.c", 430, __func__), ERR_set_error)((36), (142), ((void *)0));
    return 0;
  }
  if (adin != ((void *)0) && adin_len > 0) {
    size_t i;
    for (i = 0; i < adin_len; ++i)
      pool->buffer[i % pool->len] ^= adin[i];
  }
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoRand.RandPool
