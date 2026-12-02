import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoConf.ConfMall

open C99

c_tu_begin sourceTU "crypto/conf/conf_mall.c"

c_proto void ASN1_add_oid_module(void);

c_proto void ASN1_add_stable_module(void);

c_proto void EVP_add_alg_module(void);

c_proto void ossl_provider_add_conf_module(void);

c_proto void ossl_random_add_conf_module(void);

c_proto void ossl_config_add_ssl_module(void);

c_fn void OPENSSL_load_builtin_modules(void) {
  ASN1_add_oid_module();
  ASN1_add_stable_module();
  EVP_add_alg_module();
  ossl_config_add_ssl_module();
  ossl_provider_add_conf_module();
  ossl_random_add_conf_module();
}

c_tu_end sourceTU

end OpenSSL.CryptoConf.ConfMall
