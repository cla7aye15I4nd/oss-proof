import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBf.BfEcb

open C99

c_tu_begin sourceTU "crypto/bf/bf_ecb.c"

c_typedef unsigned int BF_LONG;

c_struct bf_key_st {
  BF_LONG P[18];
  BF_LONG S[1024];
};

c_typedef struct bf_key_st BF_KEY;

c_proto extern void BF_encrypt(BF_LONG * data, const BF_KEY * key);

c_proto extern void BF_decrypt(BF_LONG * data, const BF_KEY * key);

c_fn const char * BF_options(void) {
  return "blowfish(ptr)";
}

c_fn void BF_ecb_encrypt(const unsigned char * in, unsigned char * out, const BF_KEY * key, int encrypt) {
  BF_LONG l;
  BF_LONG d[2];
  (l = ((unsigned long)(*((in)++))) << 24, l |= ((unsigned long)(*((in)++))) << 16, l |= ((unsigned long)(*((in)++))) << 8, l |= ((unsigned long)(*((in)++))));
  d[0] = l;
  (l = ((unsigned long)(*((in)++))) << 24, l |= ((unsigned long)(*((in)++))) << 16, l |= ((unsigned long)(*((in)++))) << 8, l |= ((unsigned long)(*((in)++))));
  d[1] = l;
  if (encrypt)
    BF_encrypt(d, key);
  else
    BF_decrypt(d, key);
  l = d[0];
  (*((out)++) = (unsigned char)(((l) >> 24) & 255), *((out)++) = (unsigned char)(((l) >> 16) & 255), *((out)++) = (unsigned char)(((l) >> 8) & 255), *((out)++) = (unsigned char)(((l)) & 255));
  l = d[1];
  (*((out)++) = (unsigned char)(((l) >> 24) & 255), *((out)++) = (unsigned char)(((l) >> 16) & 255), *((out)++) = (unsigned char)(((l) >> 8) & 255), *((out)++) = (unsigned char)(((l)) & 255));
  l = d[0] = d[1] = 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoBf.BfEcb
