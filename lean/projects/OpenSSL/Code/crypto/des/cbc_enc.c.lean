import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDes.CbcEnc

open C99

c_tu_begin sourceTU "crypto/des/cbc_enc.c"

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

c_fn void DES_cbc_encrypt(const unsigned char * in, unsigned char * out, long length, DES_key_schedule * _schedule, DES_cblock * ivec, int enc) {
  DES_LONG tin0;
  DES_LONG tin1;
  DES_LONG tout0;
  DES_LONG tout1;
  DES_LONG xor0;
  DES_LONG xor1;
  long l = length;
  DES_LONG tin[2];
  unsigned char * iv;
  iv = &(*ivec)[0];
  if (enc) {
    (tout0 = ((unsigned long)(*((iv)++))), tout0 |= (((unsigned long)(*((iv)++))) << 8), tout0 |= (((unsigned long)(*((iv)++))) << 16), tout0 |= (((unsigned long)(*((iv)++))) << 24));
    (tout1 = ((unsigned long)(*((iv)++))), tout1 |= (((unsigned long)(*((iv)++))) << 8), tout1 |= (((unsigned long)(*((iv)++))) << 16), tout1 |= (((unsigned long)(*((iv)++))) << 24));
    for (l -= 8; l >= 0; l -= 8) {
      (tin0 = ((unsigned long)(*((in)++))), tin0 |= (((unsigned long)(*((in)++))) << 8), tin0 |= (((unsigned long)(*((in)++))) << 16), tin0 |= (((unsigned long)(*((in)++))) << 24));
      (tin1 = ((unsigned long)(*((in)++))), tin1 |= (((unsigned long)(*((in)++))) << 8), tin1 |= (((unsigned long)(*((in)++))) << 16), tin1 |= (((unsigned long)(*((in)++))) << 24));
      tin0 ^= tout0;
      tin[0] = tin0;
      tin1 ^= tout1;
      tin[1] = tin1;
      DES_encrypt1((DES_LONG *)tin, _schedule, 1);
      tout0 = tin[0];
      (*((out)++) = (unsigned char)(((tout0)) & 255), *((out)++) = (unsigned char)(((tout0) >> 8) & 255), *((out)++) = (unsigned char)(((tout0) >> 16) & 255), *((out)++) = (unsigned char)(((tout0) >> 24) & 255));
      tout1 = tin[1];
      (*((out)++) = (unsigned char)(((tout1)) & 255), *((out)++) = (unsigned char)(((tout1) >> 8) & 255), *((out)++) = (unsigned char)(((tout1) >> 16) & 255), *((out)++) = (unsigned char)(((tout1) >> 24) & 255));
    }
    if (l != -8) {
      {
        in += l + 8;
        tin0 = tin1 = 0;
        switch (l + 8) {
        case 8:
          tin1 = ((unsigned long)(*(.-(in)))) << 24;
        case 7:
          tin1 |= ((unsigned long)(*(.-(in)))) << 16;
        case 6:
          tin1 |= ((unsigned long)(*(.-(in)))) << 8;
        case 5:
          tin1 |= ((unsigned long)(*(.-(in))));
        case 4:
          tin0 = ((unsigned long)(*(.-(in)))) << 24;
        case 3:
          tin0 |= ((unsigned long)(*(.-(in)))) << 16;
        case 2:
          tin0 |= ((unsigned long)(*(.-(in)))) << 8;
        case 1:
          tin0 |= ((unsigned long)(*(.-(in))));
        }
      }
      ;
      tin0 ^= tout0;
      tin[0] = tin0;
      tin1 ^= tout1;
      tin[1] = tin1;
      DES_encrypt1((DES_LONG *)tin, _schedule, 1);
      tout0 = tin[0];
      (*((out)++) = (unsigned char)(((tout0)) & 255), *((out)++) = (unsigned char)(((tout0) >> 8) & 255), *((out)++) = (unsigned char)(((tout0) >> 16) & 255), *((out)++) = (unsigned char)(((tout0) >> 24) & 255));
      tout1 = tin[1];
      (*((out)++) = (unsigned char)(((tout1)) & 255), *((out)++) = (unsigned char)(((tout1) >> 8) & 255), *((out)++) = (unsigned char)(((tout1) >> 16) & 255), *((out)++) = (unsigned char)(((tout1) >> 24) & 255));
    }
  } else {
    (xor0 = ((unsigned long)(*((iv)++))), xor0 |= (((unsigned long)(*((iv)++))) << 8), xor0 |= (((unsigned long)(*((iv)++))) << 16), xor0 |= (((unsigned long)(*((iv)++))) << 24));
    (xor1 = ((unsigned long)(*((iv)++))), xor1 |= (((unsigned long)(*((iv)++))) << 8), xor1 |= (((unsigned long)(*((iv)++))) << 16), xor1 |= (((unsigned long)(*((iv)++))) << 24));
    for (l -= 8; l >= 0; l -= 8) {
      (tin0 = ((unsigned long)(*((in)++))), tin0 |= (((unsigned long)(*((in)++))) << 8), tin0 |= (((unsigned long)(*((in)++))) << 16), tin0 |= (((unsigned long)(*((in)++))) << 24));
      tin[0] = tin0;
      (tin1 = ((unsigned long)(*((in)++))), tin1 |= (((unsigned long)(*((in)++))) << 8), tin1 |= (((unsigned long)(*((in)++))) << 16), tin1 |= (((unsigned long)(*((in)++))) << 24));
      tin[1] = tin1;
      DES_encrypt1((DES_LONG *)tin, _schedule, 0);
      tout0 = tin[0] ^ xor0;
      tout1 = tin[1] ^ xor1;
      (*((out)++) = (unsigned char)(((tout0)) & 255), *((out)++) = (unsigned char)(((tout0) >> 8) & 255), *((out)++) = (unsigned char)(((tout0) >> 16) & 255), *((out)++) = (unsigned char)(((tout0) >> 24) & 255));
      (*((out)++) = (unsigned char)(((tout1)) & 255), *((out)++) = (unsigned char)(((tout1) >> 8) & 255), *((out)++) = (unsigned char)(((tout1) >> 16) & 255), *((out)++) = (unsigned char)(((tout1) >> 24) & 255));
      xor0 = tin0;
      xor1 = tin1;
    }
    if (l != -8) {
      (tin0 = ((unsigned long)(*((in)++))), tin0 |= (((unsigned long)(*((in)++))) << 8), tin0 |= (((unsigned long)(*((in)++))) << 16), tin0 |= (((unsigned long)(*((in)++))) << 24));
      tin[0] = tin0;
      (tin1 = ((unsigned long)(*((in)++))), tin1 |= (((unsigned long)(*((in)++))) << 8), tin1 |= (((unsigned long)(*((in)++))) << 16), tin1 |= (((unsigned long)(*((in)++))) << 24));
      tin[1] = tin1;
      DES_encrypt1((DES_LONG *)tin, _schedule, 0);
      tout0 = tin[0] ^ xor0;
      tout1 = tin[1] ^ xor1;
      {
        out += l + 8;
        switch (l + 8) {
        case 8:
          *(.-(out)) = (unsigned char)(((tout1) >> 24) & 255);
        case 7:
          *(.-(out)) = (unsigned char)(((tout1) >> 16) & 255);
        case 6:
          *(.-(out)) = (unsigned char)(((tout1) >> 8) & 255);
        case 5:
          *(.-(out)) = (unsigned char)(((tout1)) & 255);
        case 4:
          *(.-(out)) = (unsigned char)(((tout0) >> 24) & 255);
        case 3:
          *(.-(out)) = (unsigned char)(((tout0) >> 16) & 255);
        case 2:
          *(.-(out)) = (unsigned char)(((tout0) >> 8) & 255);
        case 1:
          *(.-(out)) = (unsigned char)(((tout0)) & 255);
        }
      }
      ;
    }
  }
  tin0 = tin1 = tout0 = tout1 = xor0 = xor1 = 0;
  tin[0] = tin[1] = 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoDes.CbcEnc
