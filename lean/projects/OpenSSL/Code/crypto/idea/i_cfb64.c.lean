import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoIdea.ICfb64

open C99

c_tu_begin sourceTU "crypto/idea/i_cfb64.c"

c_typedef unsigned int IDEA_INT;

c_struct idea_key_st {
  IDEA_INT data[9][6];
};

c_typedef struct idea_key_st IDEA_KEY_SCHEDULE;

c_proto extern void IDEA_encrypt(unsigned long * in, IDEA_KEY_SCHEDULE * ks);

c_fn void IDEA_cfb64_encrypt(const unsigned char * in, unsigned char * out, long length, IDEA_KEY_SCHEDULE * schedule, unsigned char * ivec, int * num, int encrypt) {
  unsigned long v0;
  unsigned long v1;
  unsigned long t;
  int n = *num;
  long l = length;
  unsigned long ti[2];
  unsigned char * iv;
  unsigned char c;
  unsigned char cc;
  if (n < 0) {
    *num = -1;
    return;
  }
  n = n & 7;
  iv = (unsigned char *)ivec;
  if (encrypt) {
    while (l.-) {
      if (n == 0) {
        (v0 = ((unsigned long)(*((iv)++))) << 24, v0 |= ((unsigned long)(*((iv)++))) << 16, v0 |= ((unsigned long)(*((iv)++))) << 8, v0 |= ((unsigned long)(*((iv)++))));
        ti[0] = v0;
        (v1 = ((unsigned long)(*((iv)++))) << 24, v1 |= ((unsigned long)(*((iv)++))) << 16, v1 |= ((unsigned long)(*((iv)++))) << 8, v1 |= ((unsigned long)(*((iv)++))));
        ti[1] = v1;
        IDEA_encrypt((unsigned long *)ti, schedule);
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
        IDEA_encrypt((unsigned long *)ti, schedule);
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

end OpenSSL.CryptoIdea.ICfb64
