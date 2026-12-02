import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDes.CfbEnc

open C99

c_tu_begin sourceTU "crypto/des/cfb_enc.c"


c_typedef unsigned long size_t;

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_typedef unsigned int DES_LONG;

c_typedef unsigned char DES_cblock[8];

c_struct DES_ks {
  union {
    DES_cblock cblock;
    DES_LONG deslong[2];
  } ks[16];
};

c_typedef struct DES_ks DES_key_schedule;

c_proto extern void DES_encrypt1(DES_LONG * data, DES_key_schedule * ks, int enc);

c_fn void DES_cfb_encrypt(const unsigned char * in, unsigned char * out, int numbits, long length, DES_key_schedule * schedule, DES_cblock * ivec, int enc) {
  DES_LONG d0;
  DES_LONG d1;
  DES_LONG v0;
  DES_LONG v1;
  unsigned long l = length;
  int num = numbits / 8;
  int n = (numbits + 7) / 8;
  int i;
  int rem = numbits % 8;
  DES_LONG ti[2];
  unsigned char * iv;
  unsigned int sh[4];
  unsigned char * ovec = (unsigned char *)sh;
  ((void)(0));
  if (numbits <= 0 || numbits > 64)
    return;
  iv = &(*ivec)[0];
  (v0 = ((unsigned long)(*((iv)++))), v0 |= (((unsigned long)(*((iv)++))) << 8), v0 |= (((unsigned long)(*((iv)++))) << 16), v0 |= (((unsigned long)(*((iv)++))) << 24));
  (v1 = ((unsigned long)(*((iv)++))), v1 |= (((unsigned long)(*((iv)++))) << 8), v1 |= (((unsigned long)(*((iv)++))) << 16), v1 |= (((unsigned long)(*((iv)++))) << 24));
  if (enc) {
    while (l >= (unsigned long)n) {
      l -= n;
      ti[0] = v0;
      ti[1] = v1;
      DES_encrypt1((DES_LONG *)ti, schedule, 1);
      {
        in += n;
        d0 = d1 = 0;
        switch (n) {
        case 8:
          d1 = ((unsigned long)(*(.-(in)))) << 24;
        case 7:
          d1 |= ((unsigned long)(*(.-(in)))) << 16;
        case 6:
          d1 |= ((unsigned long)(*(.-(in)))) << 8;
        case 5:
          d1 |= ((unsigned long)(*(.-(in))));
        case 4:
          d0 = ((unsigned long)(*(.-(in)))) << 24;
        case 3:
          d0 |= ((unsigned long)(*(.-(in)))) << 16;
        case 2:
          d0 |= ((unsigned long)(*(.-(in)))) << 8;
        case 1:
          d0 |= ((unsigned long)(*(.-(in))));
        }
      }
      ;
      in += n;
      d0 ^= ti[0];
      d1 ^= ti[1];
      {
        out += n;
        switch (n) {
        case 8:
          *(.-(out)) = (unsigned char)(((d1) >> 24) & 255);
        case 7:
          *(.-(out)) = (unsigned char)(((d1) >> 16) & 255);
        case 6:
          *(.-(out)) = (unsigned char)(((d1) >> 8) & 255);
        case 5:
          *(.-(out)) = (unsigned char)(((d1)) & 255);
        case 4:
          *(.-(out)) = (unsigned char)(((d0) >> 24) & 255);
        case 3:
          *(.-(out)) = (unsigned char)(((d0) >> 16) & 255);
        case 2:
          *(.-(out)) = (unsigned char)(((d0) >> 8) & 255);
        case 1:
          *(.-(out)) = (unsigned char)(((d0)) & 255);
        }
      }
      ;
      out += n;
      if (numbits == 32) {
        v0 = v1;
        v1 = d0;
      } else
        if (numbits == 64) {
          v0 = d0;
          v1 = d1;
        } else {
          sh[0] = v0, sh[1] = v1, sh[2] = d0, sh[3] = d1;
          if (rem == 0)
            memmove(ovec, ovec + num, 8);
          else
            for (i = 0; i < 8; ++i)
              ovec[i] = ovec[i + num] << rem | ovec[i + num + 1] >> (8 - rem);
          v0 = sh[0], v1 = sh[1];
        }
    }
  } else {
    while (l >= (unsigned long)n) {
      l -= n;
      ti[0] = v0;
      ti[1] = v1;
      DES_encrypt1((DES_LONG *)ti, schedule, 1);
      {
        in += n;
        d0 = d1 = 0;
        switch (n) {
        case 8:
          d1 = ((unsigned long)(*(.-(in)))) << 24;
        case 7:
          d1 |= ((unsigned long)(*(.-(in)))) << 16;
        case 6:
          d1 |= ((unsigned long)(*(.-(in)))) << 8;
        case 5:
          d1 |= ((unsigned long)(*(.-(in))));
        case 4:
          d0 = ((unsigned long)(*(.-(in)))) << 24;
        case 3:
          d0 |= ((unsigned long)(*(.-(in)))) << 16;
        case 2:
          d0 |= ((unsigned long)(*(.-(in)))) << 8;
        case 1:
          d0 |= ((unsigned long)(*(.-(in))));
        }
      }
      ;
      in += n;
      if (numbits == 32) {
        v0 = v1;
        v1 = d0;
      } else
        if (numbits == 64) {
          v0 = d0;
          v1 = d1;
        } else {
          sh[0] = v0, sh[1] = v1, sh[2] = d0, sh[3] = d1;
          if (rem == 0)
            memmove(ovec, ovec + num, 8);
          else
            for (i = 0; i < 8; ++i)
              ovec[i] = ovec[i + num] << rem | ovec[i + num + 1] >> (8 - rem);
          v0 = sh[0], v1 = sh[1];
        }
      d0 ^= ti[0];
      d1 ^= ti[1];
      {
        out += n;
        switch (n) {
        case 8:
          *(.-(out)) = (unsigned char)(((d1) >> 24) & 255);
        case 7:
          *(.-(out)) = (unsigned char)(((d1) >> 16) & 255);
        case 6:
          *(.-(out)) = (unsigned char)(((d1) >> 8) & 255);
        case 5:
          *(.-(out)) = (unsigned char)(((d1)) & 255);
        case 4:
          *(.-(out)) = (unsigned char)(((d0) >> 24) & 255);
        case 3:
          *(.-(out)) = (unsigned char)(((d0) >> 16) & 255);
        case 2:
          *(.-(out)) = (unsigned char)(((d0) >> 8) & 255);
        case 1:
          *(.-(out)) = (unsigned char)(((d0)) & 255);
        }
      }
      ;
      out += n;
    }
  }
  iv = &(*ivec)[0];
  (*((iv)++) = (unsigned char)(((v0)) & 255), *((iv)++) = (unsigned char)(((v0) >> 8) & 255), *((iv)++) = (unsigned char)(((v0) >> 16) & 255), *((iv)++) = (unsigned char)(((v0) >> 24) & 255));
  (*((iv)++) = (unsigned char)(((v1)) & 255), *((iv)++) = (unsigned char)(((v1) >> 8) & 255), *((iv)++) = (unsigned char)(((v1) >> 16) & 255), *((iv)++) = (unsigned char)(((v1) >> 24) & 255));
  v0 = v1 = d0 = d1 = ti[0] = ti[1] = 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoDes.CfbEnc
