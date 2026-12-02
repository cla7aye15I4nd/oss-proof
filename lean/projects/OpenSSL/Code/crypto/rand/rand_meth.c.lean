import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRand.RandMeth

open C99

c_tu_begin sourceTU "crypto/rand/rand_meth.c"


c_typedef unsigned long size_t;

c_fwd struct evp_rand_ctx_st;

c_typedef struct evp_rand_ctx_st EVP_RAND_CTX;

c_fwd struct rand_meth_st;

c_typedef struct rand_meth_st RAND_METHOD;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_proto int EVP_RAND_generate(EVP_RAND_CTX * ctx, unsigned char * out, size_t outlen, unsigned int strength, int prediction_resistance, const unsigned char * addin, size_t addin_len);

c_proto int EVP_RAND_reseed(EVP_RAND_CTX * ctx, int prediction_resistance, const unsigned char * ent, size_t ent_len, const unsigned char * addin, size_t addin_len);

c_proto int EVP_RAND_get_state(EVP_RAND_CTX * ctx);

c_struct rand_meth_st {
  int (*seed)(const void *, int);
  int (*bytes)(unsigned char *, int);
  void (*cleanup)(void);
  int (*add)(const void *, int, double);
  int (*pseudorand)(unsigned char *, int);
  int (*status)(void);
};

c_proto EVP_RAND_CTX * RAND_get0_primary(OSSL_LIB_CTX * ctx);

c_proto EVP_RAND_CTX * RAND_get0_public(OSSL_LIB_CTX * ctx);

c_global extern RAND_METHOD ossl_rand_meth;

c_fn static int drbg_add(const void * buf, int num, double randomness) {
  EVP_RAND_CTX * drbg = RAND_get0_primary(((void *)0));
  if (drbg == ((void *)0) || num <= 0)
    return 0;
  return EVP_RAND_reseed(drbg, 0, ((void *)0), 0, buf, num);
}

c_fn static int drbg_seed(const void * buf, int num) {
  return drbg_add(buf, num, num);
}

c_fn static int drbg_status(void) {
  EVP_RAND_CTX * drbg = RAND_get0_primary(((void *)0));
  if (drbg == ((void *)0))
    return 0;
  return EVP_RAND_get_state(drbg) == 1 ? 1 : 0;
}

c_fn static int drbg_bytes(unsigned char * out, int count) {
  EVP_RAND_CTX * drbg = RAND_get0_public(((void *)0));
  if (drbg == ((void *)0))
    return 0;
  return EVP_RAND_generate(drbg, out, count, 0, 0, ((void *)0), 0);
}

c_global RAND_METHOD ossl_rand_meth = { drbg_seed, drbg_bytes, ((void *)0), drbg_add, drbg_bytes, drbg_status };

c_fn RAND_METHOD * RAND_OpenSSL(void) {
  return &ossl_rand_meth;
}

c_tu_end sourceTU

end OpenSSL.CryptoRand.RandMeth
