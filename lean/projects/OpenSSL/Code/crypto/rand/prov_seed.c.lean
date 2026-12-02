import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRand.ProvSeed

open C99

c_tu_begin sourceTU "crypto/rand/prov_seed.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_fwd struct evp_rand_ctx_st;

c_typedef struct evp_rand_ctx_st EVP_RAND_CTX;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_pp "void * CRYPTO_secure_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_secure_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_secure_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int EVP_RAND_generate(EVP_RAND_CTX * ctx, unsigned char * out, size_t outlen, unsigned int strength, int prediction_resistance, const unsigned char * addin, size_t addin_len);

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

c_proto RAND_POOL * ossl_rand_pool_new(int entropy_requested, int secure, size_t min_len, size_t max_len);

c_proto void ossl_rand_pool_free(RAND_POOL * pool);

c_proto unsigned char * ossl_rand_pool_detach(RAND_POOL * pool);

c_proto size_t ossl_rand_pool_length(RAND_POOL * pool);

c_proto int ossl_rand_pool_add(RAND_POOL * pool, const unsigned char * buffer, size_t len, size_t entropy);

c_proto size_t ossl_rand_get_entropy(OSSL_LIB_CTX * ctx, unsigned char * * pout, int entropy, size_t min_len, size_t max_len);

c_proto void ossl_rand_cleanup_entropy(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t len);

c_proto size_t ossl_rand_get_nonce(OSSL_LIB_CTX * ctx, unsigned char * * pout, size_t min_len, size_t max_len, const void * salt, size_t salt_len);

c_proto size_t ossl_pool_acquire_entropy(RAND_POOL * pool);

c_proto int ossl_pool_add_nonce_data(RAND_POOL * pool);

c_proto EVP_RAND_CTX * ossl_rand_get0_seed_noncreating(OSSL_LIB_CTX * ctx);

c_proto EVP_RAND_CTX * ossl_rand_get0_seed(OSSL_LIB_CTX * ctx);

c_proto int ossl_rand_seed_source_strict(OSSL_LIB_CTX * ctx);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int evp_rand_can_seed(EVP_RAND_CTX * ctx);

c_proto size_t evp_rand_get_seed(EVP_RAND_CTX * ctx, unsigned char * * buffer, int entropy, size_t min_len, size_t max_len, int prediction_resistance, const unsigned char * adin, size_t adin_len);

c_proto void evp_rand_clear_seed(EVP_RAND_CTX * ctx, unsigned char * buffer, size_t b_len);

c_fn size_t ossl_rand_get_entropy(OSSL_LIB_CTX * ctx, unsigned char * * pout, int entropy, size_t min_len, size_t max_len) {
  size_t ret = 0;
  size_t entropy_available;
  RAND_POOL * pool;
  pool = ossl_rand_pool_new(entropy, 1, min_len, max_len);
  if (pool == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rand/prov_seed.c", 29, __func__), ERR_set_error)((36), ((36 | (2 << 18L))), ((void *)0));
    return 0;
  }
  entropy_available = ossl_pool_acquire_entropy(pool);
  if (entropy_available > 0) {
    ret = ossl_rand_pool_length(pool);
    *pout = ossl_rand_pool_detach(pool);
  }
  ossl_rand_pool_free(pool);
  return ret;
}

c_fn static size_t rand_get_seed_copy(EVP_RAND_CTX * rng, unsigned char * * pout, int entropy, size_t min_len, size_t max_len) {
  unsigned char * seed = ((void *)0);
  unsigned char * buf;
  size_t ret;
  ret = evp_rand_get_seed(rng, &seed, entropy, min_len, max_len, 0, ((void *)0), 0);
  if (ret == 0)
    return 0;
  buf = CRYPTO_secure_malloc(ret, "crypto/rand/prov_seed.c", 62);
  if (buf != ((void *)0))
    memcpy(buf, seed, ret);
  evp_rand_clear_seed(rng, seed, ret);
  if (buf == ((void *)0))
    return 0;
  *pout = buf;
  return ret;
}

c_fn size_t ossl_rand_get_user_entropy(OSSL_LIB_CTX * ctx, unsigned char * * pout, int entropy, size_t min_len, size_t max_len) {
  EVP_RAND_CTX * rng;
  if (ossl_rand_seed_source_strict(ctx)) {
    rng = ossl_rand_get0_seed(ctx);
    if (rng == ((void *)0) || !evp_rand_can_seed(rng)) {
      (ERR_new(), ERR_set_debug("crypto/rand/prov_seed.c", 85, __func__), ERR_set_error)((36), (110), ((void *)0));
      return 0;
    }
  } else {
    rng = ossl_rand_get0_seed_noncreating(ctx);
    if (rng == ((void *)0) || !evp_rand_can_seed(rng))
      return ossl_rand_get_entropy(ctx, pout, entropy, min_len, max_len);
  }
  return rand_get_seed_copy(rng, pout, entropy, min_len, max_len);
}

c_fn void ossl_rand_cleanup_entropy(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t len) {
  CRYPTO_secure_clear_free(buf, len, "crypto/rand/prov_seed.c", 99);
}

c_fn void ossl_rand_cleanup_user_entropy(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t len) {
  ossl_rand_cleanup_entropy(ctx, buf, len);
}

c_fn size_t ossl_rand_get_nonce(OSSL_LIB_CTX * ctx, unsigned char * * pout, size_t min_len, size_t max_len, const void * salt, size_t salt_len) {
  size_t ret = 0;
  RAND_POOL * pool;
  pool = ossl_rand_pool_new(0, 0, min_len, max_len);
  if (pool == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rand/prov_seed.c", 119, __func__), ERR_set_error)((36), ((36 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (!ossl_pool_add_nonce_data(pool))
    goto err;
  if (salt != ((void *)0) && !ossl_rand_pool_add(pool, salt, salt_len, 0))
    goto err;
  ret = ossl_rand_pool_length(pool);
  *pout = ossl_rand_pool_detach(pool);
  err:
  ossl_rand_pool_free(pool);
  return ret;
}

c_fn size_t ossl_rand_get_user_nonce(OSSL_LIB_CTX * ctx, unsigned char * * pout, size_t min_len, size_t max_len, const void * salt, size_t salt_len) {
  unsigned char * buf;
  EVP_RAND_CTX * rng;
  if (ossl_rand_seed_source_strict(ctx)) {
    rng = ossl_rand_get0_seed(ctx);
    if (rng == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/rand/prov_seed.c", 147, __func__), ERR_set_error)((36), (111), ((void *)0));
      return 0;
    }
  } else {
    rng = ossl_rand_get0_seed_noncreating(ctx);
    if (rng == ((void *)0))
      return ossl_rand_get_nonce(ctx, pout, min_len, max_len, salt, salt_len);
  }
  if ((buf = CRYPTO_malloc(min_len, "crypto/rand/prov_seed.c", 157)) == ((void *)0))
    return 0;
  if (!EVP_RAND_generate(rng, buf, min_len, 0, 0, salt, salt_len)) {
    CRYPTO_free(buf, "crypto/rand/prov_seed.c", 161);
    return 0;
  }
  *pout = buf;
  return min_len;
}

c_fn void ossl_rand_cleanup_nonce(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t len) {
  CRYPTO_clear_free(buf, len, "crypto/rand/prov_seed.c", 171);
}

c_fn void ossl_rand_cleanup_user_nonce(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t len) {
  CRYPTO_clear_free(buf, len, "crypto/rand/prov_seed.c", 177);
}

c_tu_end sourceTU

end OpenSSL.CryptoRand.ProvSeed
