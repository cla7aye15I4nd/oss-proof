import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.PSeal

open C99

c_tu_begin sourceTU "crypto/evp/p_seal.c"


c_typedef unsigned long size_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_pkey_ctx_st;

c_typedef struct evp_pkey_ctx_st EVP_PKEY_CTX;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto OSSL_LIB_CTX * ossl_provider_libctx(const OSSL_PROVIDER * prov);

c_proto const OSSL_PROVIDER * EVP_CIPHER_get0_provider(const EVP_CIPHER * cipher);

c_proto const EVP_CIPHER * EVP_CIPHER_CTX_get0_cipher(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_get_key_length(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_get_iv_length(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_EncryptInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv);

c_proto int EVP_EncryptFinal_ex(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl);

c_proto int EVP_CIPHER_CTX_reset(EVP_CIPHER_CTX * c);

c_proto int EVP_CIPHER_CTX_rand_key(EVP_CIPHER_CTX * ctx, unsigned char * key);

c_proto int EVP_PKEY_get_size(const EVP_PKEY * pkey);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_new_from_pkey(OSSL_LIB_CTX * libctx, EVP_PKEY * pkey, const char * propquery);

c_proto void EVP_PKEY_CTX_free(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_encrypt_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_encrypt(EVP_PKEY_CTX * ctx, unsigned char * out, size_t * outlen, const unsigned char * in, size_t inlen);

c_proto int RAND_priv_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_fn int EVP_SealInit(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * type, unsigned char * * ek, int * ekl, unsigned char * iv, EVP_PKEY * * pubk, int npubk) {
  unsigned char key[64];
  const OSSL_PROVIDER * prov;
  OSSL_LIB_CTX * libctx = ((void *)0);
  EVP_PKEY_CTX * pctx = ((void *)0);
  const EVP_CIPHER * cipher;
  int i;
  int len;
  int rv = 0;
  if (type != ((void *)0)) {
    EVP_CIPHER_CTX_reset(ctx);
    if (!EVP_EncryptInit_ex(ctx, type, ((void *)0), ((void *)0), ((void *)0)))
      return 0;
  }
  if ((cipher = EVP_CIPHER_CTX_get0_cipher(ctx)) != ((void *)0) && (prov = EVP_CIPHER_get0_provider(cipher)) != ((void *)0))
    libctx = ossl_provider_libctx(prov);
  if ((npubk <= 0) || !pubk)
    return 1;
  if (EVP_CIPHER_CTX_rand_key(ctx, key) <= 0)
    return 0;
  len = EVP_CIPHER_CTX_get_iv_length(ctx);
  if (len < 0 || RAND_priv_bytes_ex(libctx, iv, len, 0) <= 0)
    goto err;
  len = EVP_CIPHER_CTX_get_key_length(ctx);
  if (len < 0)
    goto err;
  if (!EVP_EncryptInit_ex(ctx, ((void *)0), ((void *)0), key, iv))
    goto err;
  for (i = 0; i < npubk; i++) {
    size_t keylen = len;
    size_t outlen = EVP_PKEY_get_size(pubk[i]);
    pctx = EVP_PKEY_CTX_new_from_pkey(libctx, pubk[i], ((void *)0));
    if (pctx == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/p_seal.c", 62, __func__), ERR_set_error)((6), ((6 | (2 << 18L))), ((void *)0));
      goto err;
    }
    if (EVP_PKEY_encrypt_init(pctx) <= 0 || EVP_PKEY_encrypt(pctx, ek[i], &outlen, key, keylen) <= 0)
      goto err;
    ekl[i] = (int)outlen;
    EVP_PKEY_CTX_free(pctx);
  }
  pctx = ((void *)0);
  rv = npubk;
  err:
  EVP_PKEY_CTX_free(pctx);
  OPENSSL_cleanse(key, (sizeof((key))));
  return rv;
}

c_fn int EVP_SealFinal(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl) {
  int i;
  i = EVP_EncryptFinal_ex(ctx, out, outl);
  if (i)
    i = EVP_EncryptInit_ex(ctx, ((void *)0), ((void *)0), ((void *)0), ((void *)0));
  return i;
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.PSeal
