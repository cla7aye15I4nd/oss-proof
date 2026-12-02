import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.EOld

open C99

c_tu_begin sourceTU "crypto/evp/e_old.c"

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_proto const EVP_CIPHER * EVP_des_cfb64(void);

c_proto const EVP_CIPHER * EVP_des_ede_cfb64(void);

c_proto const EVP_CIPHER * EVP_des_ede3_cfb64(void);

c_proto const EVP_CIPHER * EVP_idea_cfb64(void);

c_proto const EVP_CIPHER * EVP_rc2_cfb64(void);

c_proto const EVP_CIPHER * EVP_bf_cfb64(void);

c_proto const EVP_CIPHER * EVP_cast5_cfb64(void);

c_proto const EVP_CIPHER * EVP_aes_128_cfb128(void);

c_proto const EVP_CIPHER * EVP_aes_192_cfb128(void);

c_proto const EVP_CIPHER * EVP_aes_256_cfb128(void);

c_proto const EVP_CIPHER * EVP_bf_cfb(void);

c_fn const EVP_CIPHER * EVP_bf_cfb(void) {
  return EVP_bf_cfb64();
}

c_proto const EVP_CIPHER * EVP_des_cfb(void);

c_fn const EVP_CIPHER * EVP_des_cfb(void) {
  return EVP_des_cfb64();
}

c_proto const EVP_CIPHER * EVP_des_ede3_cfb(void);

c_fn const EVP_CIPHER * EVP_des_ede3_cfb(void) {
  return EVP_des_ede3_cfb64();
}

c_proto const EVP_CIPHER * EVP_des_ede_cfb(void);

c_fn const EVP_CIPHER * EVP_des_ede_cfb(void) {
  return EVP_des_ede_cfb64();
}

c_proto const EVP_CIPHER * EVP_idea_cfb(void);

c_fn const EVP_CIPHER * EVP_idea_cfb(void) {
  return EVP_idea_cfb64();
}

c_proto const EVP_CIPHER * EVP_rc2_cfb(void);

c_fn const EVP_CIPHER * EVP_rc2_cfb(void) {
  return EVP_rc2_cfb64();
}

c_proto const EVP_CIPHER * EVP_cast5_cfb(void);

c_fn const EVP_CIPHER * EVP_cast5_cfb(void) {
  return EVP_cast5_cfb64();
}

c_proto const EVP_CIPHER * EVP_aes_128_cfb(void);

c_fn const EVP_CIPHER * EVP_aes_128_cfb(void) {
  return EVP_aes_128_cfb128();
}

c_proto const EVP_CIPHER * EVP_aes_192_cfb(void);

c_fn const EVP_CIPHER * EVP_aes_192_cfb(void) {
  return EVP_aes_192_cfb128();
}

c_proto const EVP_CIPHER * EVP_aes_256_cfb(void);

c_fn const EVP_CIPHER * EVP_aes_256_cfb(void) {
  return EVP_aes_256_cfb128();
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.EOld
