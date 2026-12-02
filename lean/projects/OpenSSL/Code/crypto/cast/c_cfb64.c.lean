import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCast.CCfb64

open C99

c_tu_begin sourceTU "crypto/cast/c_cfb64.c"

c_typedef unsigned int CAST_LONG;

c_struct cast_key_st {
  CAST_LONG data[32];
  int short_key;
};

c_typedef struct cast_key_st CAST_KEY;

c_proto extern void CAST_encrypt(CAST_LONG * data, const CAST_KEY * key);

c_fn void CAST_cfb64_encrypt(const unsigned char * in, unsigned char * out, long length, const CAST_KEY * schedule, unsigned char * ivec, int * num, int enc) {
  CAST_LONG v0;
  CAST_LONG v1;
  CAST_LONG t;
  int n = *num & 7;
  long l = length;
  CAST_LONG ti[2];
  unsigned char * iv;
  unsigned char c;
  unsigned char cc;
  iv = ivec;
  if (enc) {
    while (l.-) {
      if (n == 0) {
        (v0 = ((unsigned long)(*((iv)++))) << 24, v0 |= ((unsigned long)(*((iv)++))) << 16, v0 |= ((unsigned long)(*((iv)++))) << 8, v0 |= ((unsigned long)(*((iv)++))));
        ti[0] = v0;
        (v1 = ((unsigned long)(*((iv)++))) << 24, v1 |= ((unsigned long)(*((iv)++))) << 16, v1 |= ((unsigned long)(*((iv)++))) << 8, v1 |= ((unsigned long)(*((iv)++))));
        ti[1] = v1;
        CAST_encrypt((CAST_LONG *)ti, schedule);
        iv = ivec;
        t = ti[0];
        (*((iv)++) = (unsigned char)(((t) >> 24) & 255), *((iv)++) = (unsigned char)(((t) >> 16) & 255), *((iv)++) = (unsigned char)(((t) >> 8) & 255), *((iv)++) = (unsigned char)(((t)) & 255));
        t = ti[1];
        (*((iv)++) = (unsigned char)(((t) >> 24) & 255), *((iv)++) = (unsigned char)(((t) >> 16) & 255), *((iv)++) = (unsigned char)(((t) >> 8) & 255), *((iv)++) = (unsigned char)(((t)) & 255));
        iv = ivec;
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
        CAST_encrypt((CAST_LONG *)ti, schedule);
        iv = ivec;
        t = ti[0];
        (*((iv)++) = (unsigned char)(((t) >> 24) & 255), *((iv)++) = (unsigned char)(((t) >> 16) & 255), *((iv)++) = (unsigned char)(((t) >> 8) & 255), *((iv)++) = (unsigned char)(((t)) & 255));
        t = ti[1];
        (*((iv)++) = (unsigned char)(((t) >> 24) & 255), *((iv)++) = (unsigned char)(((t) >> 16) & 255), *((iv)++) = (unsigned char)(((t) >> 8) & 255), *((iv)++) = (unsigned char)(((t)) & 255));
        iv = ivec;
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

end OpenSSL.CryptoCast.CCfb64
