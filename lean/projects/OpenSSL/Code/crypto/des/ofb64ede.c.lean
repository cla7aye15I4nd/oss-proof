import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDes.Ofb64ede

open C99

c_tu_begin sourceTU "crypto/des/ofb64ede.c"

c_typedef unsigned int DES_LONG;

c_typedef unsigned char DES_cblock[8];

c_struct DES_ks {
  union {
    DES_cblock cblock;
    DES_LONG deslong[2];
  } ks[16];
};

c_typedef struct DES_ks DES_key_schedule;

c_proto extern void DES_encrypt3(DES_LONG * data, DES_key_schedule * ks1, DES_key_schedule * ks2, DES_key_schedule * ks3);

c_fn void DES_ede3_ofb64_encrypt(const unsigned char * in, unsigned char * out, long length, DES_key_schedule * k1, DES_key_schedule * k2, DES_key_schedule * k3, DES_cblock * ivec, int * num) {
  DES_LONG v0;
  DES_LONG v1;
  int n = *num & 7;
  long l = length;
  DES_cblock d;
  char * dp;
  DES_LONG ti[2];
  unsigned char * iv;
  int save = 0;
  iv = &(*ivec)[0];
  (v0 = ((unsigned long)(*((iv)++))), v0 |= (((unsigned long)(*((iv)++))) << 8), v0 |= (((unsigned long)(*((iv)++))) << 16), v0 |= (((unsigned long)(*((iv)++))) << 24));
  (v1 = ((unsigned long)(*((iv)++))), v1 |= (((unsigned long)(*((iv)++))) << 8), v1 |= (((unsigned long)(*((iv)++))) << 16), v1 |= (((unsigned long)(*((iv)++))) << 24));
  ti[0] = v0;
  ti[1] = v1;
  dp = (char *)d;
  (*((dp)++) = (unsigned char)(((v0)) & 255), *((dp)++) = (unsigned char)(((v0) >> 8) & 255), *((dp)++) = (unsigned char)(((v0) >> 16) & 255), *((dp)++) = (unsigned char)(((v0) >> 24) & 255));
  (*((dp)++) = (unsigned char)(((v1)) & 255), *((dp)++) = (unsigned char)(((v1) >> 8) & 255), *((dp)++) = (unsigned char)(((v1) >> 16) & 255), *((dp)++) = (unsigned char)(((v1) >> 24) & 255));
  while (l.-) {
    if (n == 0) {
      DES_encrypt3(ti, k1, k2, k3);
      v0 = ti[0];
      v1 = ti[1];
      dp = (char *)d;
      (*((dp)++) = (unsigned char)(((v0)) & 255), *((dp)++) = (unsigned char)(((v0) >> 8) & 255), *((dp)++) = (unsigned char)(((v0) >> 16) & 255), *((dp)++) = (unsigned char)(((v0) >> 24) & 255));
      (*((dp)++) = (unsigned char)(((v1)) & 255), *((dp)++) = (unsigned char)(((v1) >> 8) & 255), *((dp)++) = (unsigned char)(((v1) >> 16) & 255), *((dp)++) = (unsigned char)(((v1) >> 24) & 255));
      save++;
    }
    *(out++) = *(in++) ^ d[n];
    n = (n + 1) & 7;
  }
  if (save) {
    iv = &(*ivec)[0];
    (*((iv)++) = (unsigned char)(((v0)) & 255), *((iv)++) = (unsigned char)(((v0) >> 8) & 255), *((iv)++) = (unsigned char)(((v0) >> 16) & 255), *((iv)++) = (unsigned char)(((v0) >> 24) & 255));
    (*((iv)++) = (unsigned char)(((v1)) & 255), *((iv)++) = (unsigned char)(((v1) >> 8) & 255), *((iv)++) = (unsigned char)(((v1) >> 16) & 255), *((iv)++) = (unsigned char)(((v1) >> 24) & 255));
  }
  v0 = v1 = ti[0] = ti[1] = 0;
  *num = n;
}

c_tu_end sourceTU

end OpenSSL.CryptoDes.Ofb64ede
