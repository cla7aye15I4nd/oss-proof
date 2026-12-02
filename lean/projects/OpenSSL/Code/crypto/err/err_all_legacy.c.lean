import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoErr.ErrAllLegacy

open C99

c_tu_begin sourceTU "crypto/err/err_all_legacy.c"

c_proto int ossl_err_load_ERR_strings(void);

c_proto int ossl_err_load_ASN1_strings(void);

c_proto int ossl_err_load_ASYNC_strings(void);

c_proto int ossl_err_load_BN_strings(void);

c_proto int ossl_err_load_BUF_strings(void);

c_proto int ossl_err_load_BIO_strings(void);

c_proto int ossl_err_load_CMS_strings(void);

c_proto int ossl_err_load_COMP_strings(void);

c_proto int ossl_err_load_CONF_strings(void);

c_proto int ossl_err_load_CRYPTO_strings(void);

c_proto int ossl_err_load_CT_strings(void);

c_proto int ossl_err_load_DH_strings(void);

c_proto int ossl_err_load_DSA_strings(void);

c_proto int ossl_err_load_EC_strings(void);

c_proto int ossl_err_load_EVP_strings(void);

c_proto int ossl_err_load_OBJ_strings(void);

c_proto int ossl_err_load_OCSP_strings(void);

c_proto int ossl_err_load_PEM_strings(void);

c_proto int ossl_err_load_PKCS12_strings(void);

c_proto int ossl_err_load_PKCS7_strings(void);

c_proto int ossl_err_load_RAND_strings(void);

c_proto int ossl_err_load_RSA_strings(void);

c_proto int ossl_err_load_OSSL_STORE_strings(void);

c_proto int ossl_err_load_TS_strings(void);

c_proto int ossl_err_load_UI_strings(void);

c_proto int ossl_err_load_X509_strings(void);

c_proto int ossl_err_load_X509V3_strings(void);

c_fn int ERR_load_ASN1_strings(void) {
  return ossl_err_load_ASN1_strings();
}

c_fn int ERR_load_ASYNC_strings(void) {
  return ossl_err_load_ASYNC_strings();
}

c_fn int ERR_load_BIO_strings(void) {
  return ossl_err_load_BIO_strings();
}

c_fn int ERR_load_BN_strings(void) {
  return ossl_err_load_BN_strings();
}

c_fn int ERR_load_BUF_strings(void) {
  return ossl_err_load_BUF_strings();
}

c_fn int ERR_load_CMS_strings(void) {
  return ossl_err_load_CMS_strings();
}

c_fn int ERR_load_COMP_strings(void) {
  return ossl_err_load_COMP_strings();
}

c_fn int ERR_load_CONF_strings(void) {
  return ossl_err_load_CONF_strings();
}

c_fn int ERR_load_CRYPTO_strings(void) {
  return ossl_err_load_CRYPTO_strings();
}

c_fn int ERR_load_CT_strings(void) {
  return ossl_err_load_CT_strings();
}

c_fn int ERR_load_DH_strings(void) {
  return ossl_err_load_DH_strings();
}

c_fn int ERR_load_DSA_strings(void) {
  return ossl_err_load_DSA_strings();
}

c_fn int ERR_load_EC_strings(void) {
  return ossl_err_load_EC_strings();
}

c_fn int ERR_load_ERR_strings(void) {
  return ossl_err_load_ERR_strings();
}

c_fn int ERR_load_EVP_strings(void) {
  return ossl_err_load_EVP_strings();
}

c_fn int ERR_load_OBJ_strings(void) {
  return ossl_err_load_OBJ_strings();
}

c_fn int ERR_load_OCSP_strings(void) {
  return ossl_err_load_OCSP_strings();
}

c_fn int ERR_load_PEM_strings(void) {
  return ossl_err_load_PEM_strings();
}

c_fn int ERR_load_PKCS12_strings(void) {
  return ossl_err_load_PKCS12_strings();
}

c_fn int ERR_load_PKCS7_strings(void) {
  return ossl_err_load_PKCS7_strings();
}

c_fn int ERR_load_RAND_strings(void) {
  return ossl_err_load_RAND_strings();
}

c_fn int ERR_load_RSA_strings(void) {
  return ossl_err_load_RSA_strings();
}

c_fn int ERR_load_OSSL_STORE_strings(void) {
  return ossl_err_load_OSSL_STORE_strings();
}

c_fn int ERR_load_TS_strings(void) {
  return ossl_err_load_TS_strings();
}

c_fn int ERR_load_UI_strings(void) {
  return ossl_err_load_UI_strings();
}

c_fn int ERR_load_X509_strings(void) {
  return ossl_err_load_X509_strings();
}

c_fn int ERR_load_X509V3_strings(void) {
  return ossl_err_load_X509V3_strings();
}

c_tu_end sourceTU

end OpenSSL.CryptoErr.ErrAllLegacy
