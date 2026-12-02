import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoPem.PemSign

open C99

c_tu_begin sourceTU "crypto/pem/pem_sign.c"


c_typedef unsigned long size_t;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_SignFinal(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s, EVP_PKEY * pkey);

c_proto int EVP_EncodeBlock(unsigned char * t, const unsigned char * f, int n);

c_proto int EVP_PKEY_get_size(const EVP_PKEY * pkey);

c_fn int PEM_SignInit(EVP_MD_CTX * ctx, EVP_MD * type) {
  return EVP_DigestInit_ex(ctx, type, ((void *)0));
}

c_fn int PEM_SignUpdate(EVP_MD_CTX * ctx, const unsigned char * data, unsigned int count) {
  return EVP_DigestUpdate(ctx, data, count);
}

c_fn int PEM_SignFinal(EVP_MD_CTX * ctx, unsigned char * sigret, unsigned int * siglen, EVP_PKEY * pkey) {
  unsigned char * m;
  int i;
  int ret = 0;
  unsigned int m_len;
  m = CRYPTO_malloc(EVP_PKEY_get_size(pkey), "crypto/pem/pem_sign.c", 35);
  if (m == ((void *)0))
    goto err;
  if (EVP_SignFinal(ctx, m, &m_len, pkey) <= 0)
    goto err;
  i = EVP_EncodeBlock(sigret, m, m_len);
  *siglen = i;
  ret = 1;
  err:
  CRYPTO_free(m, "crypto/pem/pem_sign.c", 47);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoPem.PemSign
