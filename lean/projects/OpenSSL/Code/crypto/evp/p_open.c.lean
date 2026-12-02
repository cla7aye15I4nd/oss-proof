import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.POpen

open C99

c_tu_begin sourceTU "crypto/evp/p_open.c"


c_typedef unsigned long size_t;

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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int EVP_DecryptInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv);

c_proto int EVP_DecryptFinal_ex(EVP_CIPHER_CTX * ctx, unsigned char * outm, int * outl);

c_proto int EVP_CIPHER_CTX_reset(EVP_CIPHER_CTX * c);

c_proto int EVP_CIPHER_CTX_set_key_length(EVP_CIPHER_CTX * x, int keylen);

c_proto EVP_PKEY_CTX * EVP_PKEY_CTX_new(EVP_PKEY * pkey, ENGINE * e);

c_proto void EVP_PKEY_CTX_free(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_decrypt_init(EVP_PKEY_CTX * ctx);

c_proto int EVP_PKEY_decrypt(EVP_PKEY_CTX * ctx, unsigned char * out, size_t * outlen, const unsigned char * in, size_t inlen);

c_fn int EVP_OpenInit(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * type, const unsigned char * ek, int ekl, const unsigned char * iv, EVP_PKEY * priv) {
  unsigned char * key = ((void *)0);
  size_t keylen = 0;
  int ret = 0;
  EVP_PKEY_CTX * pctx = ((void *)0);
  if (type) {
    EVP_CIPHER_CTX_reset(ctx);
    if (!EVP_DecryptInit_ex(ctx, type, ((void *)0), ((void *)0), ((void *)0)))
      goto err;
  }
  if (priv == ((void *)0))
    return 1;
  if ((pctx = EVP_PKEY_CTX_new(priv, ((void *)0))) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/p_open.c", 37, __func__), ERR_set_error)((6), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (EVP_PKEY_decrypt_init(pctx) <= 0 || EVP_PKEY_decrypt(pctx, ((void *)0), &keylen, ek, ekl) <= 0)
    goto err;
  if ((key = CRYPTO_malloc(keylen, "crypto/evp/p_open.c", 45)) == ((void *)0))
    goto err;
  if (EVP_PKEY_decrypt(pctx, key, &keylen, ek, ekl) <= 0)
    goto err;
  if (EVP_CIPHER_CTX_set_key_length(ctx, (int)keylen) <= 0 || !EVP_DecryptInit_ex(ctx, ((void *)0), ((void *)0), key, iv))
    goto err;
  ret = 1;
  err:
  EVP_PKEY_CTX_free(pctx);
  CRYPTO_clear_free(key, keylen, "crypto/evp/p_open.c", 58);
  return ret;
}

c_fn int EVP_OpenFinal(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl) {
  int i;
  i = EVP_DecryptFinal_ex(ctx, out, outl);
  if (i)
    i = EVP_DecryptInit_ex(ctx, ((void *)0), ((void *)0), ((void *)0), ((void *)0));
  return i;
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.POpen
