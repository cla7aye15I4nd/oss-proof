import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.PbeScrypt

open C99

c_tu_begin sourceTU "crypto/evp/pbe_scrypt.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_fwd struct evp_kdf_st;

c_typedef struct evp_kdf_st EVP_KDF;

c_fwd struct evp_kdf_ctx_st;

c_typedef struct evp_kdf_ctx_st EVP_KDF_CTX;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_proto OSSL_PARAM OSSL_PARAM_construct_uint64(const char * key, uint64_t * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto int EVP_PBE_scrypt_ex(const char * pass, size_t passlen, const unsigned char * salt, size_t saltlen, uint64_t N, uint64_t r, uint64_t p, uint64_t maxmem, unsigned char * key, size_t keylen, OSSL_LIB_CTX * ctx, const char * propq);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void EVP_KDF_free(EVP_KDF * kdf);

c_proto EVP_KDF * EVP_KDF_fetch(OSSL_LIB_CTX * libctx, const char * algorithm, const char * properties);

c_proto EVP_KDF_CTX * EVP_KDF_CTX_new(EVP_KDF * kdf);

c_proto void EVP_KDF_CTX_free(EVP_KDF_CTX * ctx);

c_proto int EVP_KDF_derive(EVP_KDF_CTX * ctx, unsigned char * key, size_t keylen, const OSSL_PARAM * params);

c_global extern const char *const OSSL_KDF_PARAM_password;

c_global extern const char *const OSSL_KDF_PARAM_salt;

c_global extern const char *const OSSL_KDF_PARAM_scrypt_maxmem;

c_global extern const char *const OSSL_KDF_PARAM_scrypt_n;

c_global extern const char *const OSSL_KDF_PARAM_scrypt_p;

c_global extern const char *const OSSL_KDF_PARAM_scrypt_r;

c_fn int EVP_PBE_scrypt_ex(const char * pass, size_t passlen, const unsigned char * salt, size_t saltlen, uint64_t N, uint64_t r, uint64_t p, uint64_t maxmem, unsigned char * key, size_t keylen, OSSL_LIB_CTX * ctx, const char * propq) {
  const char * empty = "";
  int rv = 1;
  EVP_KDF * kdf;
  EVP_KDF_CTX * kctx;
  OSSL_PARAM params[7];
  OSSL_PARAM * z = params;
  if (r > (4294967295U) || p > (4294967295U)) {
    (ERR_new(), ERR_set_debug("crypto/evp/pbe_scrypt.c", 50, __func__), ERR_set_error)((6), (187), ((void *)0));
    return 0;
  }
  if (pass == ((void *)0)) {
    pass = empty;
    passlen = 0;
  }
  if (salt == ((void *)0)) {
    salt = (const unsigned char *)empty;
    saltlen = 0;
  }
  if (maxmem == 0)
    maxmem = (1024 * 1024 * 32);
  kdf = EVP_KDF_fetch(ctx, "SCRYPT", propq);
  kctx = EVP_KDF_CTX_new(kdf);
  EVP_KDF_free(kdf);
  if (kctx == ((void *)0))
    return 0;
  *z++ = OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_password, (unsigned char *)pass, passlen);
  *z++ = OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_salt, (unsigned char *)salt, saltlen);
  *z++ = OSSL_PARAM_construct_uint64(OSSL_KDF_PARAM_scrypt_n, &N);
  *z++ = OSSL_PARAM_construct_uint64(OSSL_KDF_PARAM_scrypt_r, &r);
  *z++ = OSSL_PARAM_construct_uint64(OSSL_KDF_PARAM_scrypt_p, &p);
  *z++ = OSSL_PARAM_construct_uint64(OSSL_KDF_PARAM_scrypt_maxmem, &maxmem);
  *z = OSSL_PARAM_construct_end();
  if (EVP_KDF_derive(kctx, key, keylen, params) != 1)
    rv = 0;
  EVP_KDF_CTX_free(kctx);
  return rv;
}

c_fn int EVP_PBE_scrypt(const char * pass, size_t passlen, const unsigned char * salt, size_t saltlen, uint64_t N, uint64_t r, uint64_t p, uint64_t maxmem, unsigned char * key, size_t keylen) {
  return EVP_PBE_scrypt_ex(pass, passlen, salt, saltlen, N, r, p, maxmem, key, keylen, ((void *)0), ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.PbeScrypt
