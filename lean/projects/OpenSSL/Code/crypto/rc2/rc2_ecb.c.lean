import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRc2.Rc2Ecb

open C99

c_tu_begin sourceTU "crypto/rc2/rc2_ecb.c"

c_typedef unsigned int RC2_INT;

c_struct rc2_key_st {
  RC2_INT data[64];
};

c_typedef struct rc2_key_st RC2_KEY;

c_proto extern void RC2_encrypt(unsigned long * data, RC2_KEY * key);

c_proto extern void RC2_decrypt(unsigned long * data, RC2_KEY * key);

c_fn void RC2_ecb_encrypt(const unsigned char * in, unsigned char * out, RC2_KEY * ks, int encrypt) {
  unsigned long l;
  unsigned long d[2];
  (l = ((unsigned long)(*((in)++))), l |= (((unsigned long)(*((in)++))) << 8), l |= (((unsigned long)(*((in)++))) << 16), l |= (((unsigned long)(*((in)++))) << 24));
  d[0] = l;
  (l = ((unsigned long)(*((in)++))), l |= (((unsigned long)(*((in)++))) << 8), l |= (((unsigned long)(*((in)++))) << 16), l |= (((unsigned long)(*((in)++))) << 24));
  d[1] = l;
  if (encrypt)
    RC2_encrypt(d, ks);
  else
    RC2_decrypt(d, ks);
  l = d[0];
  (*((out)++) = (unsigned char)(((l)) & 255), *((out)++) = (unsigned char)(((l) >> 8) & 255), *((out)++) = (unsigned char)(((l) >> 16) & 255), *((out)++) = (unsigned char)(((l) >> 24) & 255));
  l = d[1];
  (*((out)++) = (unsigned char)(((l)) & 255), *((out)++) = (unsigned char)(((l) >> 8) & 255), *((out)++) = (unsigned char)(((l) >> 16) & 255), *((out)++) = (unsigned char)(((l) >> 24) & 255));
  l = d[0] = d[1] = 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoRc2.Rc2Ecb
