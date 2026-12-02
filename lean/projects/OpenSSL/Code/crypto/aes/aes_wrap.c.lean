import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoAes.AesWrap

open C99

c_tu_begin sourceTU "crypto/aes/aes_wrap.c"


c_typedef unsigned long size_t;

c_struct aes_key_st {
  unsigned int rd_key[60];
  int rounds;
};

c_typedef struct aes_key_st AES_KEY;

c_proto extern void AES_encrypt(const unsigned char * in, unsigned char * out, const AES_KEY * key);

c_proto extern void AES_decrypt(const unsigned char * in, unsigned char * out, const AES_KEY * key);

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_proto size_t CRYPTO_128_wrap(void * key, const unsigned char * iv, unsigned char * out, const unsigned char * in, size_t inlen, block128_f block);

c_proto size_t CRYPTO_128_unwrap(void * key, const unsigned char * iv, unsigned char * out, const unsigned char * in, size_t inlen, block128_f block);

c_fn int AES_wrap_key(AES_KEY * key, const unsigned char * iv, unsigned char * out, const unsigned char * in, unsigned int inlen) {
  return (int)CRYPTO_128_wrap(key, iv, out, in, inlen, (block128_f)AES_encrypt);
}

c_fn int AES_unwrap_key(AES_KEY * key, const unsigned char * iv, unsigned char * out, const unsigned char * in, unsigned int inlen) {
  return (int)CRYPTO_128_unwrap(key, iv, out, in, inlen, (block128_f)AES_decrypt);
}

c_tu_end sourceTU

end OpenSSL.CryptoAes.AesWrap
