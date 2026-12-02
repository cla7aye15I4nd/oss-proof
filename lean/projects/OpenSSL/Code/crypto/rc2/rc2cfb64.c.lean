import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRc2.Rc2cfb64

open C99

c_tu_begin sourceTU "crypto/rc2/rc2cfb64.c"

c_typedef unsigned int RC2_INT;

c_struct rc2_key_st {
  RC2_INT data[64];
};

c_typedef struct rc2_key_st RC2_KEY;

c_proto extern void RC2_encrypt(unsigned long * data, RC2_KEY * key);

c_fn void RC2_cfb64_encrypt(const unsigned char * in, unsigned char * out, long length, RC2_KEY * schedule, unsigned char * ivec, int * num, int encrypt) {
  unsigned long v0;
  unsigned long v1;
  unsigned long t;
  int n = *num & 7;
  long l = length;
  unsigned long ti[2];
  unsigned char * iv;
  unsigned char c;
  unsigned char cc;
  iv = (unsigned char *)ivec;
  if (encrypt) {
    while (l.-) {
      if (n == 0) {
        (v0 = ((unsigned long)(*((iv)++))), v0 |= (((unsigned long)(*((iv)++))) << 8), v0 |= (((unsigned long)(*((iv)++))) << 16), v0 |= (((unsigned long)(*((iv)++))) << 24));
        ti[0] = v0;
        (v1 = ((unsigned long)(*((iv)++))), v1 |= (((unsigned long)(*((iv)++))) << 8), v1 |= (((unsigned long)(*((iv)++))) << 16), v1 |= (((unsigned long)(*((iv)++))) << 24));
        ti[1] = v1;
        RC2_encrypt((unsigned long *)ti, schedule);
        iv = (unsigned char *)ivec;
        t = ti[0];
        (*((iv)++) = (unsigned char)(((t)) & 255), *((iv)++) = (unsigned char)(((t) >> 8) & 255), *((iv)++) = (unsigned char)(((t) >> 16) & 255), *((iv)++) = (unsigned char)(((t) >> 24) & 255));
        t = ti[1];
        (*((iv)++) = (unsigned char)(((t)) & 255), *((iv)++) = (unsigned char)(((t) >> 8) & 255), *((iv)++) = (unsigned char)(((t) >> 16) & 255), *((iv)++) = (unsigned char)(((t) >> 24) & 255));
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
        (v0 = ((unsigned long)(*((iv)++))), v0 |= (((unsigned long)(*((iv)++))) << 8), v0 |= (((unsigned long)(*((iv)++))) << 16), v0 |= (((unsigned long)(*((iv)++))) << 24));
        ti[0] = v0;
        (v1 = ((unsigned long)(*((iv)++))), v1 |= (((unsigned long)(*((iv)++))) << 8), v1 |= (((unsigned long)(*((iv)++))) << 16), v1 |= (((unsigned long)(*((iv)++))) << 24));
        ti[1] = v1;
        RC2_encrypt((unsigned long *)ti, schedule);
        iv = (unsigned char *)ivec;
        t = ti[0];
        (*((iv)++) = (unsigned char)(((t)) & 255), *((iv)++) = (unsigned char)(((t) >> 8) & 255), *((iv)++) = (unsigned char)(((t) >> 16) & 255), *((iv)++) = (unsigned char)(((t) >> 24) & 255));
        t = ti[1];
        (*((iv)++) = (unsigned char)(((t)) & 255), *((iv)++) = (unsigned char)(((t) >> 8) & 255), *((iv)++) = (unsigned char)(((t) >> 16) & 255), *((iv)++) = (unsigned char)(((t) >> 24) & 255));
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

end OpenSSL.CryptoRc2.Rc2cfb64
