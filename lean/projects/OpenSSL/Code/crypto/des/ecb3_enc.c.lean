import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDes.Ecb3Enc

open C99

c_tu_begin sourceTU "crypto/des/ecb3_enc.c"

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

c_proto extern void DES_encrypt3(DES_LONG * data, DES_key_schedule * ks1, DES_key_schedule * ks2, DES_key_schedule * ks3);

c_proto extern void DES_decrypt3(DES_LONG * data, DES_key_schedule * ks1, DES_key_schedule * ks2, DES_key_schedule * ks3);

c_fn void DES_ecb3_encrypt(const_DES_cblock * input, DES_cblock * output, DES_key_schedule * ks1, DES_key_schedule * ks2, DES_key_schedule * ks3, int enc) {
  DES_LONG l0;
  DES_LONG l1;
  DES_LONG ll[2];
  const unsigned char * in = &(*input)[0];
  unsigned char * out = &(*output)[0];
  (l0 = ((unsigned long)(*((in)++))), l0 |= (((unsigned long)(*((in)++))) << 8), l0 |= (((unsigned long)(*((in)++))) << 16), l0 |= (((unsigned long)(*((in)++))) << 24));
  (l1 = ((unsigned long)(*((in)++))), l1 |= (((unsigned long)(*((in)++))) << 8), l1 |= (((unsigned long)(*((in)++))) << 16), l1 |= (((unsigned long)(*((in)++))) << 24));
  ll[0] = l0;
  ll[1] = l1;
  if (enc)
    DES_encrypt3(ll, ks1, ks2, ks3);
  else
    DES_decrypt3(ll, ks1, ks2, ks3);
  l0 = ll[0];
  l1 = ll[1];
  (*((out)++) = (unsigned char)(((l0)) & 255), *((out)++) = (unsigned char)(((l0) >> 8) & 255), *((out)++) = (unsigned char)(((l0) >> 16) & 255), *((out)++) = (unsigned char)(((l0) >> 24) & 255));
  (*((out)++) = (unsigned char)(((l1)) & 255), *((out)++) = (unsigned char)(((l1) >> 8) & 255), *((out)++) = (unsigned char)(((l1) >> 16) & 255), *((out)++) = (unsigned char)(((l1) >> 24) & 255));
}

c_tu_end sourceTU

end OpenSSL.CryptoDes.Ecb3Enc
