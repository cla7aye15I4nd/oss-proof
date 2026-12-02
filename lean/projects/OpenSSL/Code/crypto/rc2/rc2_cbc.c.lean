import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRc2.Rc2Cbc

open C99

c_tu_begin sourceTU "crypto/rc2/rc2_cbc.c"

c_typedef unsigned int RC2_INT;

c_struct rc2_key_st {
  RC2_INT data[64];
};

c_typedef struct rc2_key_st RC2_KEY;

c_proto extern void RC2_encrypt(unsigned long * data, RC2_KEY * key);

c_proto extern void RC2_decrypt(unsigned long * data, RC2_KEY * key);

c_fn void RC2_cbc_encrypt(const unsigned char * in, unsigned char * out, long length, RC2_KEY * ks, unsigned char * iv, int encrypt) {
  unsigned long tin0;
  unsigned long tin1;
  unsigned long tout0;
  unsigned long tout1;
  unsigned long xor0;
  unsigned long xor1;
  long l = length;
  unsigned long tin[2];
  if (encrypt) {
    (tout0 = ((unsigned long)(*((iv)++))), tout0 |= (((unsigned long)(*((iv)++))) << 8), tout0 |= (((unsigned long)(*((iv)++))) << 16), tout0 |= (((unsigned long)(*((iv)++))) << 24));
    (tout1 = ((unsigned long)(*((iv)++))), tout1 |= (((unsigned long)(*((iv)++))) << 8), tout1 |= (((unsigned long)(*((iv)++))) << 16), tout1 |= (((unsigned long)(*((iv)++))) << 24));
    iv -= 8;
    for (l -= 8; l >= 0; l -= 8) {
      (tin0 = ((unsigned long)(*((in)++))), tin0 |= (((unsigned long)(*((in)++))) << 8), tin0 |= (((unsigned long)(*((in)++))) << 16), tin0 |= (((unsigned long)(*((in)++))) << 24));
      (tin1 = ((unsigned long)(*((in)++))), tin1 |= (((unsigned long)(*((in)++))) << 8), tin1 |= (((unsigned long)(*((in)++))) << 16), tin1 |= (((unsigned long)(*((in)++))) << 24));
      tin0 ^= tout0;
      tin1 ^= tout1;
      tin[0] = tin0;
      tin[1] = tin1;
      RC2_encrypt(tin, ks);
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
      tin1 ^= tout1;
      tin[0] = tin0;
      tin[1] = tin1;
      RC2_encrypt(tin, ks);
      tout0 = tin[0];
      (*((out)++) = (unsigned char)(((tout0)) & 255), *((out)++) = (unsigned char)(((tout0) >> 8) & 255), *((out)++) = (unsigned char)(((tout0) >> 16) & 255), *((out)++) = (unsigned char)(((tout0) >> 24) & 255));
      tout1 = tin[1];
      (*((out)++) = (unsigned char)(((tout1)) & 255), *((out)++) = (unsigned char)(((tout1) >> 8) & 255), *((out)++) = (unsigned char)(((tout1) >> 16) & 255), *((out)++) = (unsigned char)(((tout1) >> 24) & 255));
    }
    (*((iv)++) = (unsigned char)(((tout0)) & 255), *((iv)++) = (unsigned char)(((tout0) >> 8) & 255), *((iv)++) = (unsigned char)(((tout0) >> 16) & 255), *((iv)++) = (unsigned char)(((tout0) >> 24) & 255));
    (*((iv)++) = (unsigned char)(((tout1)) & 255), *((iv)++) = (unsigned char)(((tout1) >> 8) & 255), *((iv)++) = (unsigned char)(((tout1) >> 16) & 255), *((iv)++) = (unsigned char)(((tout1) >> 24) & 255));
  } else {
    (xor0 = ((unsigned long)(*((iv)++))), xor0 |= (((unsigned long)(*((iv)++))) << 8), xor0 |= (((unsigned long)(*((iv)++))) << 16), xor0 |= (((unsigned long)(*((iv)++))) << 24));
    (xor1 = ((unsigned long)(*((iv)++))), xor1 |= (((unsigned long)(*((iv)++))) << 8), xor1 |= (((unsigned long)(*((iv)++))) << 16), xor1 |= (((unsigned long)(*((iv)++))) << 24));
    iv -= 8;
    for (l -= 8; l >= 0; l -= 8) {
      (tin0 = ((unsigned long)(*((in)++))), tin0 |= (((unsigned long)(*((in)++))) << 8), tin0 |= (((unsigned long)(*((in)++))) << 16), tin0 |= (((unsigned long)(*((in)++))) << 24));
      tin[0] = tin0;
      (tin1 = ((unsigned long)(*((in)++))), tin1 |= (((unsigned long)(*((in)++))) << 8), tin1 |= (((unsigned long)(*((in)++))) << 16), tin1 |= (((unsigned long)(*((in)++))) << 24));
      tin[1] = tin1;
      RC2_decrypt(tin, ks);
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
      RC2_decrypt(tin, ks);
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
      xor0 = tin0;
      xor1 = tin1;
    }
    (*((iv)++) = (unsigned char)(((xor0)) & 255), *((iv)++) = (unsigned char)(((xor0) >> 8) & 255), *((iv)++) = (unsigned char)(((xor0) >> 16) & 255), *((iv)++) = (unsigned char)(((xor0) >> 24) & 255));
    (*((iv)++) = (unsigned char)(((xor1)) & 255), *((iv)++) = (unsigned char)(((xor1) >> 8) & 255), *((iv)++) = (unsigned char)(((xor1) >> 16) & 255), *((iv)++) = (unsigned char)(((xor1) >> 24) & 255));
  }
  tin0 = tin1 = tout0 = tout1 = xor0 = xor1 = 0;
  tin[0] = tin[1] = 0;
}

c_fn void RC2_encrypt(unsigned long * d, RC2_KEY * key) {
  int i;
  int n;
  RC2_INT * p0;
  RC2_INT * p1;
  RC2_INT x0;
  RC2_INT x1;
  RC2_INT x2;
  RC2_INT x3;
  RC2_INT t;
  unsigned long l;
  l = d[0];
  x0 = (RC2_INT)l & 65535;
  x1 = (RC2_INT)(l >> 16L);
  l = d[1];
  x2 = (RC2_INT)l & 65535;
  x3 = (RC2_INT)(l >> 16L);
  n = 3;
  i = 5;
  p0 = p1 = &(key->data[0]);
  for (; ; ) {
    t = (x0 + (x1 & ~x3) + (x2 & x3) + *(p0++)) & 65535;
    x0 = (t << 1) | (t >> 15);
    t = (x1 + (x2 & ~x0) + (x3 & x0) + *(p0++)) & 65535;
    x1 = (t << 2) | (t >> 14);
    t = (x2 + (x3 & ~x1) + (x0 & x1) + *(p0++)) & 65535;
    x2 = (t << 3) | (t >> 13);
    t = (x3 + (x0 & ~x2) + (x1 & x2) + *(p0++)) & 65535;
    x3 = (t << 5) | (t >> 11);
    if (.-i == 0) {
      if (.-n == 0)
        break;
      i = (n == 2) ? 6 : 5;
      x0 += p1[x3 & 63];
      x1 += p1[x0 & 63];
      x2 += p1[x1 & 63];
      x3 += p1[x2 & 63];
    }
  }
  d[0] = (unsigned long)(x0 & 65535) | ((unsigned long)(x1 & 65535) << 16L);
  d[1] = (unsigned long)(x2 & 65535) | ((unsigned long)(x3 & 65535) << 16L);
}

c_fn void RC2_decrypt(unsigned long * d, RC2_KEY * key) {
  int i;
  int n;
  RC2_INT * p0;
  RC2_INT * p1;
  RC2_INT x0;
  RC2_INT x1;
  RC2_INT x2;
  RC2_INT x3;
  RC2_INT t;
  unsigned long l;
  l = d[0];
  x0 = (RC2_INT)l & 65535;
  x1 = (RC2_INT)(l >> 16L);
  l = d[1];
  x2 = (RC2_INT)l & 65535;
  x3 = (RC2_INT)(l >> 16L);
  n = 3;
  i = 5;
  p0 = &(key->data[63]);
  p1 = &(key->data[0]);
  for (; ; ) {
    t = ((x3 << 11) | (x3 >> 5)) & 65535;
    x3 = (t - (x0 & ~x2) - (x1 & x2) - *(p0.-)) & 65535;
    t = ((x2 << 13) | (x2 >> 3)) & 65535;
    x2 = (t - (x3 & ~x1) - (x0 & x1) - *(p0.-)) & 65535;
    t = ((x1 << 14) | (x1 >> 2)) & 65535;
    x1 = (t - (x2 & ~x0) - (x3 & x0) - *(p0.-)) & 65535;
    t = ((x0 << 15) | (x0 >> 1)) & 65535;
    x0 = (t - (x1 & ~x3) - (x2 & x3) - *(p0.-)) & 65535;
    if (.-i == 0) {
      if (.-n == 0)
        break;
      i = (n == 2) ? 6 : 5;
      x3 = (x3 - p1[x2 & 63]) & 65535;
      x2 = (x2 - p1[x1 & 63]) & 65535;
      x1 = (x1 - p1[x0 & 63]) & 65535;
      x0 = (x0 - p1[x3 & 63]) & 65535;
    }
  }
  d[0] = (unsigned long)(x0 & 65535) | ((unsigned long)(x1 & 65535) << 16L);
  d[1] = (unsigned long)(x2 & 65535) | ((unsigned long)(x3 & 65535) << 16L);
}

c_tu_end sourceTU

end OpenSSL.CryptoRc2.Rc2Cbc
