import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCast.CEcb

open C99

c_tu_begin sourceTU "crypto/cast/c_ecb.c"

c_typedef unsigned int CAST_LONG;

c_struct cast_key_st {
  CAST_LONG data[32];
  int short_key;
};

c_typedef struct cast_key_st CAST_KEY;

c_proto extern void CAST_encrypt(CAST_LONG * data, const CAST_KEY * key);

c_proto extern void CAST_decrypt(CAST_LONG * data, const CAST_KEY * key);

c_fn void CAST_ecb_encrypt(const unsigned char * in, unsigned char * out, const CAST_KEY * ks, int enc) {
  CAST_LONG l;
  CAST_LONG d[2];
  (l = ((unsigned long)(*((in)++))) << 24, l |= ((unsigned long)(*((in)++))) << 16, l |= ((unsigned long)(*((in)++))) << 8, l |= ((unsigned long)(*((in)++))));
  d[0] = l;
  (l = ((unsigned long)(*((in)++))) << 24, l |= ((unsigned long)(*((in)++))) << 16, l |= ((unsigned long)(*((in)++))) << 8, l |= ((unsigned long)(*((in)++))));
  d[1] = l;
  if (enc)
    CAST_encrypt(d, ks);
  else
    CAST_decrypt(d, ks);
  l = d[0];
  (*((out)++) = (unsigned char)(((l) >> 24) & 255), *((out)++) = (unsigned char)(((l) >> 16) & 255), *((out)++) = (unsigned char)(((l) >> 8) & 255), *((out)++) = (unsigned char)(((l)) & 255));
  l = d[1];
  (*((out)++) = (unsigned char)(((l) >> 24) & 255), *((out)++) = (unsigned char)(((l) >> 16) & 255), *((out)++) = (unsigned char)(((l) >> 8) & 255), *((out)++) = (unsigned char)(((l)) & 255));
  l = d[0] = d[1] = 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoCast.CEcb
