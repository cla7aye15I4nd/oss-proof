import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoIdea.IEcb

open C99

c_tu_begin sourceTU "crypto/idea/i_ecb.c"

c_typedef unsigned int IDEA_INT;

c_struct idea_key_st {
  IDEA_INT data[9][6];
};

c_typedef struct idea_key_st IDEA_KEY_SCHEDULE;

c_proto extern void IDEA_encrypt(unsigned long * in, IDEA_KEY_SCHEDULE * ks);

c_fn const char * IDEA_options(void) {
  return "idea(int)";
}

c_fn void IDEA_ecb_encrypt(const unsigned char * in, unsigned char * out, IDEA_KEY_SCHEDULE * ks) {
  unsigned long l0;
  unsigned long l1;
  unsigned long d[2];
  (l0 = ((unsigned long)(*((in)++))) << 24, l0 |= ((unsigned long)(*((in)++))) << 16, l0 |= ((unsigned long)(*((in)++))) << 8, l0 |= ((unsigned long)(*((in)++))));
  d[0] = l0;
  (l1 = ((unsigned long)(*((in)++))) << 24, l1 |= ((unsigned long)(*((in)++))) << 16, l1 |= ((unsigned long)(*((in)++))) << 8, l1 |= ((unsigned long)(*((in)++))));
  d[1] = l1;
  IDEA_encrypt(d, ks);
  l0 = d[0];
  (*((out)++) = (unsigned char)(((l0) >> 24) & 255), *((out)++) = (unsigned char)(((l0) >> 16) & 255), *((out)++) = (unsigned char)(((l0) >> 8) & 255), *((out)++) = (unsigned char)(((l0)) & 255));
  l1 = d[1];
  (*((out)++) = (unsigned char)(((l1) >> 24) & 255), *((out)++) = (unsigned char)(((l1) >> 16) & 255), *((out)++) = (unsigned char)(((l1) >> 8) & 255), *((out)++) = (unsigned char)(((l1)) & 255));
  l0 = l1 = d[0] = d[1] = 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoIdea.IEcb
