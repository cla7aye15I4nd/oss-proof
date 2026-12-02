import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDes.EcbEnc

open C99

c_tu_begin sourceTU "crypto/des/ecb_enc.c"


c_typedef unsigned long size_t;

c_typedef unsigned int DES_LONG;

c_typedef unsigned char DES_cblock[8];

c_typedef unsigned char const_DES_cblock[8];

c_struct DES_ks {
  union {
    DES_cblock cblock;
    DES_LONG deslong[2];
  } ks[16];
};

c_typedef struct DES_ks DES_key_schedule;

c_proto extern void DES_encrypt1(DES_LONG * data, DES_key_schedule * ks, int enc);

c_proto size_t OPENSSL_strlcpy(char * dst, const char * src, size_t siz);

c_fn const char * DES_options(void) {
  static int init = 1;
  static char buf[12];
  if (init) {
    if ((sizeof(DES_LONG)) != (sizeof(long)))
      OPENSSL_strlcpy(buf, "des(int)", (sizeof((buf))));
    else
      OPENSSL_strlcpy(buf, "des(long)", (sizeof((buf))));
    init = 0;
  }
  return buf;
}

c_fn void DES_ecb_encrypt(const_DES_cblock * input, DES_cblock * output, DES_key_schedule * ks, int enc) {
  DES_LONG l;
  DES_LONG ll[2];
  const unsigned char * in = &(*input)[0];
  unsigned char * out = &(*output)[0];
  (l = ((unsigned long)(*((in)++))), l |= (((unsigned long)(*((in)++))) << 8), l |= (((unsigned long)(*((in)++))) << 16), l |= (((unsigned long)(*((in)++))) << 24));
  ll[0] = l;
  (l = ((unsigned long)(*((in)++))), l |= (((unsigned long)(*((in)++))) << 8), l |= (((unsigned long)(*((in)++))) << 16), l |= (((unsigned long)(*((in)++))) << 24));
  ll[1] = l;
  DES_encrypt1(ll, ks, enc);
  l = ll[0];
  (*((out)++) = (unsigned char)(((l)) & 255), *((out)++) = (unsigned char)(((l) >> 8) & 255), *((out)++) = (unsigned char)(((l) >> 16) & 255), *((out)++) = (unsigned char)(((l) >> 24) & 255));
  l = ll[1];
  (*((out)++) = (unsigned char)(((l)) & 255), *((out)++) = (unsigned char)(((l) >> 8) & 255), *((out)++) = (unsigned char)(((l) >> 16) & 255), *((out)++) = (unsigned char)(((l) >> 24) & 255));
  l = ll[0] = ll[1] = 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoDes.EcbEnc
