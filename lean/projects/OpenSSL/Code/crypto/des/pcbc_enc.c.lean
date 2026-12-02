import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDes.PcbcEnc

open C99

c_tu_begin sourceTU "crypto/des/pcbc_enc.c"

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

c_fn void DES_pcbc_encrypt(const unsigned char * input, unsigned char * output, long length, DES_key_schedule * schedule, DES_cblock * ivec, int enc) {
  DES_LONG sin0;
  DES_LONG sin1;
  DES_LONG xor0;
  DES_LONG xor1;
  DES_LONG tout0;
  DES_LONG tout1;
  DES_LONG tin[2];
  const unsigned char * in;
  unsigned char * out;
  unsigned char * iv;
  in = input;
  out = output;
  iv = &(*ivec)[0];
  if (enc) {
    (xor0 = ((unsigned long)(*((iv)++))), xor0 |= (((unsigned long)(*((iv)++))) << 8), xor0 |= (((unsigned long)(*((iv)++))) << 16), xor0 |= (((unsigned long)(*((iv)++))) << 24));
    (xor1 = ((unsigned long)(*((iv)++))), xor1 |= (((unsigned long)(*((iv)++))) << 8), xor1 |= (((unsigned long)(*((iv)++))) << 16), xor1 |= (((unsigned long)(*((iv)++))) << 24));
    for (; length > 0; length -= 8) {
      if (length >= 8) {
        (sin0 = ((unsigned long)(*((in)++))), sin0 |= (((unsigned long)(*((in)++))) << 8), sin0 |= (((unsigned long)(*((in)++))) << 16), sin0 |= (((unsigned long)(*((in)++))) << 24));
        (sin1 = ((unsigned long)(*((in)++))), sin1 |= (((unsigned long)(*((in)++))) << 8), sin1 |= (((unsigned long)(*((in)++))) << 16), sin1 |= (((unsigned long)(*((in)++))) << 24));
      } else {
        in += length;
        sin0 = sin1 = 0;
        switch (length) {
        case 8:
          sin1 = ((unsigned long)(*(.-(in)))) << 24;
        case 7:
          sin1 |= ((unsigned long)(*(.-(in)))) << 16;
        case 6:
          sin1 |= ((unsigned long)(*(.-(in)))) << 8;
        case 5:
          sin1 |= ((unsigned long)(*(.-(in))));
        case 4:
          sin0 = ((unsigned long)(*(.-(in)))) << 24;
        case 3:
          sin0 |= ((unsigned long)(*(.-(in)))) << 16;
        case 2:
          sin0 |= ((unsigned long)(*(.-(in)))) << 8;
        case 1:
          sin0 |= ((unsigned long)(*(.-(in))));
        }
      }
      ;
      tin[0] = sin0 ^ xor0;
      tin[1] = sin1 ^ xor1;
      DES_encrypt1((DES_LONG *)tin, schedule, 1);
      tout0 = tin[0];
      tout1 = tin[1];
      xor0 = sin0 ^ tout0;
      xor1 = sin1 ^ tout1;
      (*((out)++) = (unsigned char)(((tout0)) & 255), *((out)++) = (unsigned char)(((tout0) >> 8) & 255), *((out)++) = (unsigned char)(((tout0) >> 16) & 255), *((out)++) = (unsigned char)(((tout0) >> 24) & 255));
      (*((out)++) = (unsigned char)(((tout1)) & 255), *((out)++) = (unsigned char)(((tout1) >> 8) & 255), *((out)++) = (unsigned char)(((tout1) >> 16) & 255), *((out)++) = (unsigned char)(((tout1) >> 24) & 255));
    }
  } else {
    (xor0 = ((unsigned long)(*((iv)++))), xor0 |= (((unsigned long)(*((iv)++))) << 8), xor0 |= (((unsigned long)(*((iv)++))) << 16), xor0 |= (((unsigned long)(*((iv)++))) << 24));
    (xor1 = ((unsigned long)(*((iv)++))), xor1 |= (((unsigned long)(*((iv)++))) << 8), xor1 |= (((unsigned long)(*((iv)++))) << 16), xor1 |= (((unsigned long)(*((iv)++))) << 24));
    for (; length > 0; length -= 8) {
      (sin0 = ((unsigned long)(*((in)++))), sin0 |= (((unsigned long)(*((in)++))) << 8), sin0 |= (((unsigned long)(*((in)++))) << 16), sin0 |= (((unsigned long)(*((in)++))) << 24));
      (sin1 = ((unsigned long)(*((in)++))), sin1 |= (((unsigned long)(*((in)++))) << 8), sin1 |= (((unsigned long)(*((in)++))) << 16), sin1 |= (((unsigned long)(*((in)++))) << 24));
      tin[0] = sin0;
      tin[1] = sin1;
      DES_encrypt1((DES_LONG *)tin, schedule, 0);
      tout0 = tin[0] ^ xor0;
      tout1 = tin[1] ^ xor1;
      if (length >= 8) {
        (*((out)++) = (unsigned char)(((tout0)) & 255), *((out)++) = (unsigned char)(((tout0) >> 8) & 255), *((out)++) = (unsigned char)(((tout0) >> 16) & 255), *((out)++) = (unsigned char)(((tout0) >> 24) & 255));
        (*((out)++) = (unsigned char)(((tout1)) & 255), *((out)++) = (unsigned char)(((tout1) >> 8) & 255), *((out)++) = (unsigned char)(((tout1) >> 16) & 255), *((out)++) = (unsigned char)(((tout1) >> 24) & 255));
      } else {
        out += length;
        switch (length) {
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
      xor0 = tout0 ^ sin0;
      xor1 = tout1 ^ sin1;
    }
  }
  tin[0] = tin[1] = 0;
  sin0 = sin1 = xor0 = xor1 = tout0 = tout1 = 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoDes.PcbcEnc
