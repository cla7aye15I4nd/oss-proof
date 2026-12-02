import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoSeed.SeedCbc

open C99

c_tu_begin sourceTU "crypto/seed/seed_cbc.c"


c_typedef unsigned long size_t;

c_struct seed_key_st {
  unsigned int data[32];
};

c_typedef struct seed_key_st SEED_KEY_SCHEDULE;

c_proto extern void SEED_encrypt(const unsigned char * s, unsigned char * d, const SEED_KEY_SCHEDULE * ks);

c_proto extern void SEED_decrypt(const unsigned char * s, unsigned char * d, const SEED_KEY_SCHEDULE * ks);

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_proto void CRYPTO_cbc128_encrypt(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, block128_f block);

c_proto void CRYPTO_cbc128_decrypt(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, block128_f block);

c_fn void SEED_cbc_encrypt(const unsigned char * in, unsigned char * out, size_t len, const SEED_KEY_SCHEDULE * ks, unsigned char * ivec, int enc) {
  if (enc)
    CRYPTO_cbc128_encrypt(in, out, len, ks, ivec, (block128_f)SEED_encrypt);
  else
    CRYPTO_cbc128_decrypt(in, out, len, ks, ivec, (block128_f)SEED_decrypt);
}

c_tu_end sourceTU

end OpenSSL.CryptoSeed.SeedCbc
