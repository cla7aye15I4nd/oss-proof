import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoSeed.SeedEcb

open C99

c_tu_begin sourceTU "crypto/seed/seed_ecb.c"

c_struct seed_key_st {
  unsigned int data[32];
};

c_typedef struct seed_key_st SEED_KEY_SCHEDULE;

c_proto extern void SEED_encrypt(const unsigned char * s, unsigned char * d, const SEED_KEY_SCHEDULE * ks);

c_proto extern void SEED_decrypt(const unsigned char * s, unsigned char * d, const SEED_KEY_SCHEDULE * ks);

c_fn void SEED_ecb_encrypt(const unsigned char * in, unsigned char * out, const SEED_KEY_SCHEDULE * ks, int enc) {
  if (enc)
    SEED_encrypt(in, out, ks);
  else
    SEED_decrypt(in, out, ks);
}

c_tu_end sourceTU

end OpenSSL.CryptoSeed.SeedEcb
