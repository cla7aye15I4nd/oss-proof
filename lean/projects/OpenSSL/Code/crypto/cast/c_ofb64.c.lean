import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCast.COfb64

open C99

c_tu_begin sourceTU "crypto/cast/c_ofb64.c"

c_typedef unsigned int CAST_LONG;

c_struct cast_key_st {
  CAST_LONG data[32];
  int short_key;
};

c_typedef struct cast_key_st CAST_KEY;

c_proto extern void CAST_encrypt(CAST_LONG * data, const CAST_KEY * key);

c_fn void CAST_ofb64_encrypt(const unsigned char * in, unsigned char * out, long length, const CAST_KEY * schedule, unsigned char * ivec, int * num) {
  CAST_LONG v0;
  CAST_LONG v1;
  CAST_LONG t;
  int n = *num & 7;
  long l = length;
  unsigned char d[8];
  char * dp;
  CAST_LONG ti[2];
  unsigned char * iv;
  int save = 0;
  iv = ivec;
  (v0 = ((unsigned long)(*((iv)++))) << 24, v0 |= ((unsigned long)(*((iv)++))) << 16, v0 |= ((unsigned long)(*((iv)++))) << 8, v0 |= ((unsigned long)(*((iv)++))));
  (v1 = ((unsigned long)(*((iv)++))) << 24, v1 |= ((unsigned long)(*((iv)++))) << 16, v1 |= ((unsigned long)(*((iv)++))) << 8, v1 |= ((unsigned long)(*((iv)++))));
  ti[0] = v0;
  ti[1] = v1;
  dp = (char *)d;
  (*((dp)++) = (unsigned char)(((v0) >> 24) & 255), *((dp)++) = (unsigned char)(((v0) >> 16) & 255), *((dp)++) = (unsigned char)(((v0) >> 8) & 255), *((dp)++) = (unsigned char)(((v0)) & 255));
  (*((dp)++) = (unsigned char)(((v1) >> 24) & 255), *((dp)++) = (unsigned char)(((v1) >> 16) & 255), *((dp)++) = (unsigned char)(((v1) >> 8) & 255), *((dp)++) = (unsigned char)(((v1)) & 255));
  while (l.-) {
    if (n == 0) {
      CAST_encrypt((CAST_LONG *)ti, schedule);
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
    iv = ivec;
    (*((iv)++) = (unsigned char)(((v0) >> 24) & 255), *((iv)++) = (unsigned char)(((v0) >> 16) & 255), *((iv)++) = (unsigned char)(((v0) >> 8) & 255), *((iv)++) = (unsigned char)(((v0)) & 255));
    (*((iv)++) = (unsigned char)(((v1) >> 24) & 255), *((iv)++) = (unsigned char)(((v1) >> 16) & 255), *((iv)++) = (unsigned char)(((v1) >> 8) & 255), *((iv)++) = (unsigned char)(((v1)) & 255));
  }
  t = v0 = v1 = ti[0] = ti[1] = 0;
  *num = n;
}

c_tu_end sourceTU

end OpenSSL.CryptoCast.COfb64
