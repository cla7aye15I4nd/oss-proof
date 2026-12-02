import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDes.OfbEnc

open C99

c_tu_begin sourceTU "crypto/des/ofb_enc.c"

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

c_fn void DES_ofb_encrypt(const unsigned char * in, unsigned char * out, int numbits, long length, DES_key_schedule * schedule, DES_cblock * ivec) {
  DES_LONG d0;
  DES_LONG d1;
  DES_LONG vv0;
  DES_LONG vv1;
  DES_LONG v0;
  DES_LONG v1;
  DES_LONG n = (numbits + 7) / 8;
  DES_LONG mask0;
  DES_LONG mask1;
  long l = length;
  int num = numbits;
  DES_LONG ti[2];
  unsigned char * iv;
  if (num > 64)
    return;
  if (num > 32) {
    mask0 = 4294967295L;
    if (num >= 64)
      mask1 = mask0;
    else
      mask1 = (1L << (num - 32)) - 1;
  } else {
    if (num == 32)
      mask0 = 4294967295L;
    else
      mask0 = (1L << num) - 1;
    mask1 = 0L;
  }
  iv = &(*ivec)[0];
  (v0 = ((unsigned long)(*((iv)++))), v0 |= (((unsigned long)(*((iv)++))) << 8), v0 |= (((unsigned long)(*((iv)++))) << 16), v0 |= (((unsigned long)(*((iv)++))) << 24));
  (v1 = ((unsigned long)(*((iv)++))), v1 |= (((unsigned long)(*((iv)++))) << 8), v1 |= (((unsigned long)(*((iv)++))) << 16), v1 |= (((unsigned long)(*((iv)++))) << 24));
  ti[0] = v0;
  ti[1] = v1;
  while (l.- > 0) {
    ti[0] = v0;
    ti[1] = v1;
    DES_encrypt1((DES_LONG *)ti, schedule, 1);
    vv0 = ti[0];
    vv1 = ti[1];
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
    d0 = (d0 ^ vv0) & mask0;
    d1 = (d1 ^ vv1) & mask1;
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
    if (num == 32) {
      v0 = v1;
      v1 = vv0;
    } else
      if (num == 64) {
        v0 = vv0;
        v1 = vv1;
      } else
        if (num > 32) {
          v0 = ((v1 >> (num - 32)) | (vv0 << (64 - num))) & 4294967295L;
          v1 = ((vv0 >> (num - 32)) | (vv1 << (64 - num))) & 4294967295L;
        } else {
          v0 = ((v0 >> num) | (v1 << (32 - num))) & 4294967295L;
          v1 = ((v1 >> num) | (vv0 << (32 - num))) & 4294967295L;
        }
  }
  iv = &(*ivec)[0];
  (*((iv)++) = (unsigned char)(((v0)) & 255), *((iv)++) = (unsigned char)(((v0) >> 8) & 255), *((iv)++) = (unsigned char)(((v0) >> 16) & 255), *((iv)++) = (unsigned char)(((v0) >> 24) & 255));
  (*((iv)++) = (unsigned char)(((v1)) & 255), *((iv)++) = (unsigned char)(((v1) >> 8) & 255), *((iv)++) = (unsigned char)(((v1) >> 16) & 255), *((iv)++) = (unsigned char)(((v1) >> 24) & 255));
  v0 = v1 = d0 = d1 = ti[0] = ti[1] = vv0 = vv1 = 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoDes.OfbEnc
