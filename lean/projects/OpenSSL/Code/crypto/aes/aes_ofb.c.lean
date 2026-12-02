import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAes.AesOfb

open C99

c_tu_begin sourceTU "crypto/aes/aes_ofb.c"


c_typedef unsigned long size_t;

c_struct aes_key_st {
  unsigned int rd_key[60];
  int rounds;
};

c_typedef struct aes_key_st AES_KEY;

c_proto extern void AES_encrypt(const unsigned char * in, unsigned char * out, const AES_KEY * key);

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_proto void CRYPTO_ofb128_encrypt(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, int * num, block128_f block);

c_fn void AES_ofb128_encrypt(const unsigned char * in, unsigned char * out, size_t length, const AES_KEY * key, unsigned char * ivec, int * num) {
  CRYPTO_ofb128_encrypt(in, out, length, key, ivec, num, (block128_f)AES_encrypt);
}

c_tu_end sourceTU

end OpenSSL.CryptoAes.AesOfb
