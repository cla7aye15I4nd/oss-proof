import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDes.CbcCksm

open C99

c_tu_begin sourceTU "crypto/des/cbc_cksm.c"

c_typedef unsigned int DES_LONG;

c_typedef unsigned char DES_cblock[8];

c_typedef unsigned char const_DES_cblock[8];

c_struct DES_ks {
  union {
    DES_cblock cblock;
    DES_LONG deslong[2];
  } ks[16];
};

c_typedef struct DES_ks DES_key_schedule;

c_proto extern void DES_encrypt1(DES_LONG * data, DES_key_schedule * ks, int enc);

c_fn DES_LONG DES_cbc_cksum(const unsigned char * in, DES_cblock * output, long length, DES_key_schedule * schedule, const_DES_cblock * ivec) {
  DES_LONG tout0;
  DES_LONG tout1;
  DES_LONG tin0;
  DES_LONG tin1;
  long l = length;
  DES_LONG tin[2];
  unsigned char * out = &(*output)[0];
  const unsigned char * iv = &(*ivec)[0];
  (tout0 = ((unsigned long)(*((iv)++))), tout0 |= (((unsigned long)(*((iv)++))) << 8), tout0 |= (((unsigned long)(*((iv)++))) << 16), tout0 |= (((unsigned long)(*((iv)++))) << 24));
  (tout1 = ((unsigned long)(*((iv)++))), tout1 |= (((unsigned long)(*((iv)++))) << 8), tout1 |= (((unsigned long)(*((iv)++))) << 16), tout1 |= (((unsigned long)(*((iv)++))) << 24));
  for (; l > 0; l -= 8) {
    if (l >= 8) {
      (tin0 = ((unsigned long)(*((in)++))), tin0 |= (((unsigned long)(*((in)++))) << 8), tin0 |= (((unsigned long)(*((in)++))) << 16), tin0 |= (((unsigned long)(*((in)++))) << 24));
      (tin1 = ((unsigned long)(*((in)++))), tin1 |= (((unsigned long)(*((in)++))) << 8), tin1 |= (((unsigned long)(*((in)++))) << 16), tin1 |= (((unsigned long)(*((in)++))) << 24));
    } else {
      in += l;
      tin0 = tin1 = 0;
      switch (l) {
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
    DES_encrypt1((DES_LONG *)tin, schedule, 1);
    tout0 = tin[0];
    tout1 = tin[1];
  }
  if (out != ((void *)0)) {
    (*((out)++) = (unsigned char)(((tout0)) & 255), *((out)++) = (unsigned char)(((tout0) >> 8) & 255), *((out)++) = (unsigned char)(((tout0) >> 16) & 255), *((out)++) = (unsigned char)(((tout0) >> 24) & 255));
    (*((out)++) = (unsigned char)(((tout1)) & 255), *((out)++) = (unsigned char)(((tout1) >> 8) & 255), *((out)++) = (unsigned char)(((tout1) >> 16) & 255), *((out)++) = (unsigned char)(((tout1) >> 24) & 255));
  }
  tout0 = tin0 = tin1 = tin[0] = tin[1] = 0;
  tout1 = ((tout1 >> 24L) & 255) | ((tout1 >> 8L) & 65280) | ((tout1 << 8L) & 16711680) | ((tout1 << 24L) & 4278190080U);
  return tout1;
}

c_tu_end sourceTU

end OpenSSL.CryptoDes.CbcCksm
