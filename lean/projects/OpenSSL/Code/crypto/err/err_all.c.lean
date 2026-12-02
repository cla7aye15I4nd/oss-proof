import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoErr.ErrAll

open C99

c_tu_begin sourceTU "crypto/err/err_all.c"

c_proto int ossl_err_load_ERR_strings(void);

c_proto int ossl_err_load_CRYPTO_strings(void);

c_proto int ossl_err_load_ASN1_strings(void);

c_proto int ossl_err_load_BN_strings(void);

c_proto int ossl_err_load_EC_strings(void);

c_proto int ossl_err_load_BUF_strings(void);

c_proto int ossl_err_load_BIO_strings(void);

c_proto int ossl_err_load_COMP_strings(void);

c_proto int ossl_err_load_RSA_strings(void);

c_proto int ossl_err_load_DH_strings(void);

c_proto int ossl_err_load_DSA_strings(void);

c_proto int ossl_err_load_EVP_strings(void);

c_proto int ossl_err_load_OBJ_strings(void);

c_proto int ossl_err_load_PEM_strings(void);

c_proto int ossl_err_load_PKCS7_strings(void);

c_proto int ossl_err_load_X509_strings(void);

c_proto int ossl_err_load_X509V3_strings(void);

c_proto int ossl_err_load_CONF_strings(void);

c_proto int ossl_err_load_PKCS12_strings(void);

c_proto int ossl_err_load_RAND_strings(void);

c_proto int ossl_err_load_DSO_strings(void);

c_proto int ossl_err_load_UI_strings(void);

c_proto int ossl_err_load_HTTP_strings(void);

c_proto int ossl_err_load_OCSP_strings(void);

c_proto int ossl_err_load_TS_strings(void);

c_proto int ossl_err_load_CMS_strings(void);

c_proto int ossl_err_load_CRMF_strings(void);

c_proto int ossl_err_load_CMP_strings(void);

c_proto int ossl_err_load_CT_strings(void);

c_proto int ossl_err_load_ASYNC_strings(void);

c_proto int ossl_err_load_SM2_strings(void);

c_proto int ossl_err_load_OSSL_STORE_strings(void);

c_proto int ossl_err_load_ESS_strings(void);

c_proto int ossl_err_load_PROP_strings(void);

c_proto int ossl_err_load_PROV_strings(void);

c_fn int ossl_err_load_crypto_strings(void) {
  if (0 || ossl_err_load_ERR_strings() == 0 || ossl_err_load_BN_strings() == 0 || ossl_err_load_RSA_strings() == 0 || ossl_err_load_DH_strings() == 0 || ossl_err_load_EVP_strings() == 0 || ossl_err_load_BUF_strings() == 0 || ossl_err_load_OBJ_strings() == 0 || ossl_err_load_PEM_strings() == 0 || ossl_err_load_DSA_strings() == 0 || ossl_err_load_X509_strings() == 0 || ossl_err_load_ASN1_strings() == 0 || ossl_err_load_CONF_strings() == 0 || ossl_err_load_CRYPTO_strings() == 0 || ossl_err_load_COMP_strings() == 0 || ossl_err_load_EC_strings() == 0 || ossl_err_load_BIO_strings() == 0 || ossl_err_load_PKCS7_strings() == 0 || ossl_err_load_X509V3_strings() == 0 || ossl_err_load_PKCS12_strings() == 0 || ossl_err_load_RAND_strings() == 0 || ossl_err_load_DSO_strings() == 0 || ossl_err_load_TS_strings() == 0 || ossl_err_load_HTTP_strings() == 0 || ossl_err_load_OCSP_strings() == 0 || ossl_err_load_UI_strings() == 0 || ossl_err_load_CMS_strings() == 0 || ossl_err_load_CRMF_strings() == 0 || ossl_err_load_CMP_strings() == 0 || ossl_err_load_CT_strings() == 0 || ossl_err_load_ESS_strings() == 0 || ossl_err_load_ASYNC_strings() == 0 || ossl_err_load_SM2_strings() == 0 || ossl_err_load_OSSL_STORE_strings() == 0 || ossl_err_load_PROP_strings() == 0 || ossl_err_load_PROV_strings() == 0)
    return 0;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoErr.ErrAll
