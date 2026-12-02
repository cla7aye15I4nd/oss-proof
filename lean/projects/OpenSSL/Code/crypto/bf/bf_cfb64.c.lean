import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBf.BfCfb64

open C99

c_tu_begin sourceTU "crypto/bf/bf_cfb64.c"

c_typedef unsigned int BF_LONG;

c_struct bf_key_st {
  BF_LONG P[18];
  BF_LONG S[1024];
};

c_typedef struct bf_key_st BF_KEY;

c_proto extern void BF_encrypt(BF_LONG * data, const BF_KEY * key);

c_fn void BF_cfb64_encrypt(const unsigned char * in, unsigned char * out, long length, const BF_KEY * schedule, unsigned char * ivec, int * num, int encrypt) {
  BF_LONG v0;
  BF_LONG v1;
  BF_LONG t;
  int n = *num & 7;
  long l = length;
  BF_LONG ti[2];
  unsigned char * iv;
  unsigned char c;
  unsigned char cc;
  iv = (unsigned char *)ivec;
  if (encrypt) {
    while (l.-) {
      if (n == 0) {
        (v0 = ((unsigned long)(*((iv)++))) << 24, v0 |= ((unsigned long)(*((iv)++))) << 16, v0 |= ((unsigned long)(*((iv)++))) << 8, v0 |= ((unsigned long)(*((iv)++))));
        ti[0] = v0;
        (v1 = ((unsigned long)(*((iv)++))) << 24, v1 |= ((unsigned long)(*((iv)++))) << 16, v1 |= ((unsigned long)(*((iv)++))) << 8, v1 |= ((unsigned long)(*((iv)++))));
        ti[1] = v1;
        BF_encrypt((BF_LONG *)ti, schedule);
        iv = (unsigned char *)ivec;
        t = ti[0];
        (*((iv)++) = (unsigned char)(((t) >> 24) & 255), *((iv)++) = (unsigned char)(((t) >> 16) & 255), *((iv)++) = (unsigned char)(((t) >> 8) & 255), *((iv)++) = (unsigned char)(((t)) & 255));
        t = ti[1];
        (*((iv)++) = (unsigned char)(((t) >> 24) & 255), *((iv)++) = (unsigned char)(((t) >> 16) & 255), *((iv)++) = (unsigned char)(((t) >> 8) & 255), *((iv)++) = (unsigned char)(((t)) & 255));
        iv = (unsigned char *)ivec;
      }
      c = *(in++) ^ iv[n];
      *(out++) = c;
      iv[n] = c;
      n = (n + 1) & 7;
    }
  } else {
    while (l.-) {
      if (n == 0) {
        (v0 = ((unsigned long)(*((iv)++))) << 24, v0 |= ((unsigned long)(*((iv)++))) << 16, v0 |= ((unsigned long)(*((iv)++))) << 8, v0 |= ((unsigned long)(*((iv)++))));
        ti[0] = v0;
        (v1 = ((unsigned long)(*((iv)++))) << 24, v1 |= ((unsigned long)(*((iv)++))) << 16, v1 |= ((unsigned long)(*((iv)++))) << 8, v1 |= ((unsigned long)(*((iv)++))));
        ti[1] = v1;
        BF_encrypt((BF_LONG *)ti, schedule);
        iv = (unsigned char *)ivec;
        t = ti[0];
        (*((iv)++) = (unsigned char)(((t) >> 24) & 255), *((iv)++) = (unsigned char)(((t) >> 16) & 255), *((iv)++) = (unsigned char)(((t) >> 8) & 255), *((iv)++) = (unsigned char)(((t)) & 255));
        t = ti[1];
        (*((iv)++) = (unsigned char)(((t) >> 24) & 255), *((iv)++) = (unsigned char)(((t) >> 16) & 255), *((iv)++) = (unsigned char)(((t) >> 8) & 255), *((iv)++) = (unsigned char)(((t)) & 255));
        iv = (unsigned char *)ivec;
      }
      cc = *(in++);
      c = iv[n];
      iv[n] = cc;
      *(out++) = c ^ cc;
      n = (n + 1) & 7;
    }
  }
  v0 = v1 = ti[0] = ti[1] = t = c = cc = 0;
  *num = n;
}

c_tu_end sourceTU

end OpenSSL.CryptoBf.BfCfb64
