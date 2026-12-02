import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoSeed.SeedCfb

open C99

c_tu_begin sourceTU "crypto/seed/seed_cfb.c"


c_typedef unsigned long size_t;

c_struct seed_key_st {
  unsigned int data[32];
};

c_typedef struct seed_key_st SEED_KEY_SCHEDULE;

c_proto extern void SEED_encrypt(const unsigned char * s, unsigned char * d, const SEED_KEY_SCHEDULE * ks);

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_proto void CRYPTO_cfb128_encrypt(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, int * num, int enc, block128_f block);

c_fn void SEED_cfb128_encrypt(const unsigned char * in, unsigned char * out, size_t len, const SEED_KEY_SCHEDULE * ks, unsigned char * ivec, int * num, int enc) {
  CRYPTO_cfb128_encrypt(in, out, len, ks, ivec, num, enc, (block128_f)SEED_encrypt);
}

c_tu_end sourceTU

end OpenSSL.CryptoSeed.SeedCfb
