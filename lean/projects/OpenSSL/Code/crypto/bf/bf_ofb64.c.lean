import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBf.BfOfb64

open C99

c_tu_begin sourceTU "crypto/bf/bf_ofb64.c"

c_typedef unsigned int BF_LONG;

c_struct bf_key_st {
  BF_LONG P[18];
  BF_LONG S[1024];
};

c_typedef struct bf_key_st BF_KEY;

c_proto extern void BF_encrypt(BF_LONG * data, const BF_KEY * key);

c_fn void BF_ofb64_encrypt(const unsigned char * in, unsigned char * out, long length, const BF_KEY * schedule, unsigned char * ivec, int * num) {
  BF_LONG v0;
  BF_LONG v1;
  BF_LONG t;
  int n = *num & 7;
  long l = length;
  unsigned char d[8];
  char * dp;
  BF_LONG ti[2];
  unsigned char * iv;
  int save = 0;
  iv = (unsigned char *)ivec;
  (v0 = ((unsigned long)(*((iv)++))) << 24, v0 |= ((unsigned long)(*((iv)++))) << 16, v0 |= ((unsigned long)(*((iv)++))) << 8, v0 |= ((unsigned long)(*((iv)++))));
  (v1 = ((unsigned long)(*((iv)++))) << 24, v1 |= ((unsigned long)(*((iv)++))) << 16, v1 |= ((unsigned long)(*((iv)++))) << 8, v1 |= ((unsigned long)(*((iv)++))));
  ti[0] = v0;
  ti[1] = v1;
  dp = (char *)d;
  (*((dp)++) = (unsigned char)(((v0) >> 24) & 255), *((dp)++) = (unsigned char)(((v0) >> 16) & 255), *((dp)++) = (unsigned char)(((v0) >> 8) & 255), *((dp)++) = (unsigned char)(((v0)) & 255));
  (*((dp)++) = (unsigned char)(((v1) >> 24) & 255), *((dp)++) = (unsigned char)(((v1) >> 16) & 255), *((dp)++) = (unsigned char)(((v1) >> 8) & 255), *((dp)++) = (unsigned char)(((v1)) & 255));
  while (l.-) {
    if (n == 0) {
      BF_encrypt((BF_LONG *)ti, schedule);
      dp = (char *)d;
      t = ti[0];
      (*((dp)++) = (unsigned char)(((t) >> 24) & 255), *((dp)++) = (unsigned char)(((t) >> 16) & 255), *((dp)++) = (unsigned char)(((t) >> 8) & 255), *((dp)++) = (unsigned char)(((t)) & 255));
      t = ti[1];
      (*((dp)++) = (unsigned char)(((t) >> 24) & 255), *((dp)++) = (unsigned char)(((t) >> 16) & 255), *((dp)++) = (unsigned char)(((t) >> 8) & 255), *((dp)++) = (unsigned char)(((t)) & 255));
      save++;
    }
    *(out++) = *(in++) ^ d[n];
    n = (n + 1) & 7;
  }
  if (save) {
    v0 = ti[0];
    v1 = ti[1];
    iv = (unsigned char *)ivec;
    (*((iv)++) = (unsigned char)(((v0) >> 24) & 255), *((iv)++) = (unsigned char)(((v0) >> 16) & 255), *((iv)++) = (unsigned char)(((v0) >> 8) & 255), *((iv)++) = (unsigned char)(((v0)) & 255));
    (*((iv)++) = (unsigned char)(((v1) >> 24) & 255), *((iv)++) = (unsigned char)(((v1) >> 16) & 255), *((iv)++) = (unsigned char)(((v1) >> 8) & 255), *((iv)++) = (unsigned char)(((v1)) & 255));
  }
  t = v0 = v1 = ti[0] = ti[1] = 0;
  *num = n;
}

c_tu_end sourceTU

end OpenSSL.CryptoBf.BfOfb64
