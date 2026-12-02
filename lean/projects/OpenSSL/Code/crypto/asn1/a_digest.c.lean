import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAsn1.ADigest

open C99

c_tu_begin sourceTU "crypto/asn1/a_digest.c"


c_typedef unsigned long size_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct ASN1_ITEM_st;

c_typedef struct ASN1_ITEM_st ASN1_ITEM;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd struct ASN1_VALUE_st;

c_typedef struct ASN1_VALUE_st ASN1_VALUE;

c_typedef_fn int i2d_of_void(const void *, unsigned char * *);

c_proto int ASN1_item_i2d(const ASN1_VALUE * val, unsigned char * * out, const ASN1_ITEM * it);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto const OSSL_PROVIDER * EVP_MD_get0_provider(const EVP_MD * md);

c_proto int EVP_Digest(const void * data, size_t count, unsigned char * md, unsigned int * size, const EVP_MD * type, ENGINE * impl);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto int ossl_asn1_item_digest_ex(const ASN1_ITEM * it, const EVP_MD * type, void * data, unsigned char * md, unsigned int * len, OSSL_LIB_CTX * libctx, const char * propq);

c_fn int ASN1_digest(i2d_of_void * i2d, const EVP_MD * type, char * data, unsigned char * md, unsigned int * len) {
  int inl;
  unsigned char * str;
  unsigned char * p;
  inl = i2d(data, ((void *)0));
  if (inl <= 0) {
    (ERR_new(), ERR_set_debug("crypto/asn1/a_digest.c", 32, __func__), ERR_set_error)((13), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if ((str = CRYPTO_malloc(inl, "crypto/asn1/a_digest.c", 35)) == ((void *)0))
    return 0;
  p = str;
  i2d(data, &p);
  if (!EVP_Digest(str, inl, md, len, type, ((void *)0))) {
    CRYPTO_free(str, "crypto/asn1/a_digest.c", 41);
    return 0;
  }
  CRYPTO_free(str, "crypto/asn1/a_digest.c", 44);
  return 1;
}

c_fn int ossl_asn1_item_digest_ex(const ASN1_ITEM * it, const EVP_MD * md, void * asn, unsigned char * data, unsigned int * len, OSSL_LIB_CTX * libctx, const char * propq) {
  int i;
  int ret = 0;
  unsigned char * str = ((void *)0);
  EVP_MD * fetched_md = (EVP_MD *)md;
  i = ASN1_item_i2d(asn, &str, it);
  if (i < 0 || str == ((void *)0))
    return 0;
  if (EVP_MD_get0_provider(md) == ((void *)0))
    fetched_md = EVP_MD_fetch(libctx, EVP_MD_get0_name(md), propq);
  if (fetched_md == ((void *)0))
    goto err;
  ret = EVP_Digest(str, i, data, len, fetched_md, ((void *)0));
  err:
  CRYPTO_free(str, "crypto/asn1/a_digest.c", 69);
  if (fetched_md != md)
    EVP_MD_free(fetched_md);
  return ret;
}

c_fn int ASN1_item_digest(const ASN1_ITEM * it, const EVP_MD * md, void * asn, unsigned char * data, unsigned int * len) {
  return ossl_asn1_item_digest_ex(it, md, asn, data, len, ((void *)0), ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.CryptoAsn1.ADigest
