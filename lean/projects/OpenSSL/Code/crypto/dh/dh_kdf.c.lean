import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDh.DhKdf

open C99

c_tu_begin sourceTU "crypto/dh/dh_kdf.c"


c_typedef unsigned long size_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct asn1_object_st;

c_typedef struct asn1_object_st ASN1_OBJECT;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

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

c_global extern const char *const OSSL_KDF_PARAM_cek_alg;

c_global extern const char *const OSSL_KDF_PARAM_digest;

c_global extern const char *const OSSL_KDF_PARAM_key;

c_global extern const char *const OSSL_KDF_PARAM_ukm;

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto int OBJ_obj2txt(char * buf, int buf_len, const ASN1_OBJECT * a, int no_name);

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto const OSSL_PROVIDER * EVP_MD_get0_provider(const EVP_MD * md);

c_proto void EVP_KDF_free(EVP_KDF * kdf);

c_proto EVP_KDF * EVP_KDF_fetch(OSSL_LIB_CTX * libctx, const char * algorithm, const char * properties);

c_proto EVP_KDF_CTX * EVP_KDF_CTX_new(EVP_KDF * kdf);

c_proto void EVP_KDF_CTX_free(EVP_KDF_CTX * ctx);

c_proto int EVP_KDF_derive(EVP_KDF_CTX * ctx, unsigned char * key, size_t keylen, const OSSL_PARAM * params);

c_proto OSSL_LIB_CTX * ossl_provider_libctx(const OSSL_PROVIDER * prov);

c_proto int ossl_dh_kdf_X9_42_asn1(unsigned char * out, size_t outlen, const unsigned char * Z, size_t Zlen, const char * cek_alg, const unsigned char * ukm, size_t ukmlen, const EVP_MD * md, OSSL_LIB_CTX * libctx, const char * propq);

c_fn int ossl_dh_kdf_X9_42_asn1(unsigned char * out, size_t outlen, const unsigned char * Z, size_t Zlen, const char * cek_alg, const unsigned char * ukm, size_t ukmlen, const EVP_MD * md, OSSL_LIB_CTX * libctx, const char * propq) {
  int ret = 0;
  EVP_KDF_CTX * kctx = ((void *)0);
  EVP_KDF * kdf = ((void *)0);
  OSSL_PARAM params[5];
  OSSL_PARAM * p = params;
  const char * mdname = EVP_MD_get0_name(md);
  kdf = EVP_KDF_fetch(libctx, "X942KDF-ASN1", propq);
  if (kdf == ((void *)0))
    return 0;
  kctx = EVP_KDF_CTX_new(kdf);
  if (kctx == ((void *)0))
    goto err;
  *p++ = OSSL_PARAM_construct_utf8_string(OSSL_KDF_PARAM_digest, (char *)mdname, 0);
  *p++ = OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_key, (unsigned char *)Z, Zlen);
  if (ukm != ((void *)0))
    *p++ = OSSL_PARAM_construct_octet_string(OSSL_KDF_PARAM_ukm, (unsigned char *)ukm, ukmlen);
  *p++ = OSSL_PARAM_construct_utf8_string(OSSL_KDF_PARAM_cek_alg, (char *)cek_alg, 0);
  *p = OSSL_PARAM_construct_end();
  ret = EVP_KDF_derive(kctx, out, outlen, params) > 0;
  err:
  EVP_KDF_CTX_free(kctx);
  EVP_KDF_free(kdf);
  return ret;
}

c_fn int DH_KDF_X9_42(unsigned char * out, size_t outlen, const unsigned char * Z, size_t Zlen, ASN1_OBJECT * key_oid, const unsigned char * ukm, size_t ukmlen, const EVP_MD * md) {
  char key_alg[50];
  const OSSL_PROVIDER * prov = EVP_MD_get0_provider(md);
  OSSL_LIB_CTX * libctx = ossl_provider_libctx(prov);
  if (OBJ_obj2txt(key_alg, (sizeof((key_alg))), key_oid, 0) <= 0)
    return 0;
  return ossl_dh_kdf_X9_42_asn1(out, outlen, Z, Zlen, key_alg, ukm, ukmlen, md, libctx, ((void *)0));
}

c_tu_end sourceTU

end OpenSSL.CryptoDh.DhKdf
