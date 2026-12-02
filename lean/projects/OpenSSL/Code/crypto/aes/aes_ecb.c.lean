import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAes.AesEcb

open C99

c_tu_begin sourceTU "crypto/aes/aes_ecb.c"

c_struct aes_key_st {
  unsigned int rd_key[60];
  int rounds;
};

c_typedef struct aes_key_st AES_KEY;

c_proto extern void AES_encrypt(const unsigned char * in, unsigned char * out, const AES_KEY * key);

c_proto extern void AES_decrypt(const unsigned char * in, unsigned char * out, const AES_KEY * key);

c_fn void AES_ecb_encrypt(const unsigned char * in, unsigned char * out, const AES_KEY * key, const int enc) {
  ((void)(0));
  ((void)(0));
  if (1 == enc)
    AES_encrypt(in, out, key);
  else
    AES_decrypt(in, out, key);
}

c_tu_end sourceTU

end OpenSSL.CryptoAes.AesEcb
