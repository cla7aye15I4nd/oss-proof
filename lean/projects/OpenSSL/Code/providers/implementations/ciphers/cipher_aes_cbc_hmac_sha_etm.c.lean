import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherAesCbcHmacShaEtm

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_aes_cbc_hmac_sha_etm.c"

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_struct ossl_dispatch_st {
  int function_id;
  void (*function)(void);
};

c_global const OSSL_DISPATCH ossl_aes128cbc_hmac_sha1_etm_functions[1] = { { 0, ((void *)0) } };

c_global const OSSL_DISPATCH ossl_aes192cbc_hmac_sha1_etm_functions[1] = { { 0, ((void *)0) } };

c_global const OSSL_DISPATCH ossl_aes256cbc_hmac_sha1_etm_functions[1] = { { 0, ((void *)0) } };

c_global const OSSL_DISPATCH ossl_aes128cbc_hmac_sha256_etm_functions[1] = { { 0, ((void *)0) } };

c_global const OSSL_DISPATCH ossl_aes192cbc_hmac_sha256_etm_functions[1] = { { 0, ((void *)0) } };

c_global const OSSL_DISPATCH ossl_aes256cbc_hmac_sha256_etm_functions[1] = { { 0, ((void *)0) } };

c_global const OSSL_DISPATCH ossl_aes128cbc_hmac_sha512_etm_functions[1] = { { 0, ((void *)0) } };

c_global const OSSL_DISPATCH ossl_aes192cbc_hmac_sha512_etm_functions[1] = { { 0, ((void *)0) } };

c_global const OSSL_DISPATCH ossl_aes256cbc_hmac_sha512_etm_functions[1] = { { 0, ((void *)0) } };

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherAesCbcHmacShaEtm
