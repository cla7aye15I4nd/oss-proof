import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoIdea.ICbc

open C99

c_tu_begin sourceTU "crypto/idea/i_cbc.c"

c_typedef unsigned int IDEA_INT;

c_struct idea_key_st {
  IDEA_INT data[9][6];
};

c_typedef struct idea_key_st IDEA_KEY_SCHEDULE;

c_proto extern void IDEA_encrypt(unsigned long * in, IDEA_KEY_SCHEDULE * ks);

c_fn void IDEA_cbc_encrypt(const unsigned char * in, unsigned char * out, long length, IDEA_KEY_SCHEDULE * ks, unsigned char * iv, int encrypt) {
  unsigned long tin0;
  unsigned long tin1;
  unsigned long tout0;
  unsigned long tout1;
  unsigned long xor0;
  unsigned long xor1;
  long l = length;
  unsigned long tin[2];
  if (encrypt) {
    (tout0 = ((unsigned long)(*((iv)++))) << 24, tout0 |= ((unsigned long)(*((iv)++))) << 16, tout0 |= ((unsigned long)(*((iv)++))) << 8, tout0 |= ((unsigned long)(*((iv)++))));
    (tout1 = ((unsigned long)(*((iv)++))) << 24, tout1 |= ((unsigned long)(*((iv)++))) << 16, tout1 |= ((unsigned long)(*((iv)++))) << 8, tout1 |= ((unsigned long)(*((iv)++))));
    iv -= 8;
    for (l -= 8; l >= 0; l -= 8) {
      (tin0 = ((unsigned long)(*((in)++))) << 24, tin0 |= ((unsigned long)(*((in)++))) << 16, tin0 |= ((unsigned long)(*((in)++))) << 8, tin0 |= ((unsigned long)(*((in)++))));
      (tin1 = ((unsigned long)(*((in)++))) << 24, tin1 |= ((unsigned long)(*((in)++))) << 16, tin1 |= ((unsigned long)(*((in)++))) << 8, tin1 |= ((unsigned long)(*((in)++))));
      tin0 ^= tout0;
      tin1 ^= tout1;
      tin[0] = tin0;
      tin[1] = tin1;
      IDEA_encrypt(tin, ks);
      tout0 = tin[0];
      (*((out)++) = (unsigned char)(((tout0) >> 24) & 255), *((out)++) = (unsigned char)(((tout0) >> 16) & 255), *((out)++) = (unsigned char)(((tout0) >> 8) & 255), *((out)++) = (unsigned char)(((tout0)) & 255));
      tout1 = tin[1];
      (*((out)++) = (unsigned char)(((tout1) >> 24) & 255), *((out)++) = (unsigned char)(((tout1) >> 16) & 255), *((out)++) = (unsigned char)(((tout1) >> 8) & 255), *((out)++) = (unsigned char)(((tout1)) & 255));
    }
    if (l != -8) {
      {
        in += l + 8;
        tin0 = tin1 = 0;
        switch (l + 8) {
        case 8:
          tin1 = ((unsigned long)(*(.-(in))));
        case 7:
          tin1 |= ((unsigned long)(*(.-(in)))) << 8;
        case 6:
          tin1 |= ((unsigned long)(*(.-(in)))) << 16;
        case 5:
          tin1 |= ((unsigned long)(*(.-(in)))) << 24;
        case 4:
          tin0 = ((unsigned long)(*(.-(in))));
        case 3:
          tin0 |= ((unsigned long)(*(.-(in)))) << 8;
        case 2:
          tin0 |= ((unsigned long)(*(.-(in)))) << 16;
        case 1:
          tin0 |= ((unsigned long)(*(.-(in)))) << 24;
        }
      }
      ;
      tin0 ^= tout0;
      tin1 ^= tout1;
      tin[0] = tin0;
      tin[1] = tin1;
      IDEA_encrypt(tin, ks);
      tout0 = tin[0];
      (*((out)++) = (unsigned char)(((tout0) >> 24) & 255), *((out)++) = (unsigned char)(((tout0) >> 16) & 255), *((out)++) = (unsigned char)(((tout0) >> 8) & 255), *((out)++) = (unsigned char)(((tout0)) & 255));
      tout1 = tin[1];
      (*((out)++) = (unsigned char)(((tout1) >> 24) & 255), *((out)++) = (unsigned char)(((tout1) >> 16) & 255), *((out)++) = (unsigned char)(((tout1) >> 8) & 255), *((out)++) = (unsigned char)(((tout1)) & 255));
    }
    (*((iv)++) = (unsigned char)(((tout0) >> 24) & 255), *((iv)++) = (unsigned char)(((tout0) >> 16) & 255), *((iv)++) = (unsigned char)(((tout0) >> 8) & 255), *((iv)++) = (unsigned char)(((tout0)) & 255));
    (*((iv)++) = (unsigned char)(((tout1) >> 24) & 255), *((iv)++) = (unsigned char)(((tout1) >> 16) & 255), *((iv)++) = (unsigned char)(((tout1) >> 8) & 255), *((iv)++) = (unsigned char)(((tout1)) & 255));
  } else {
    (xor0 = ((unsigned long)(*((iv)++))) << 24, xor0 |= ((unsigned long)(*((iv)++))) << 16, xor0 |= ((unsigned long)(*((iv)++))) << 8, xor0 |= ((unsigned long)(*((iv)++))));
    (xor1 = ((unsigned long)(*((iv)++))) << 24, xor1 |= ((unsigned long)(*((iv)++))) << 16, xor1 |= ((unsigned long)(*((iv)++))) << 8, xor1 |= ((unsigned long)(*((iv)++))));
    iv -= 8;
    for (l -= 8; l >= 0; l -= 8) {
      (tin0 = ((unsigned long)(*((in)++))) << 24, tin0 |= ((unsigned long)(*((in)++))) << 16, tin0 |= ((unsigned long)(*((in)++))) << 8, tin0 |= ((unsigned long)(*((in)++))));
      tin[0] = tin0;
      (tin1 = ((unsigned long)(*((in)++))) << 24, tin1 |= ((unsigned long)(*((in)++))) << 16, tin1 |= ((unsigned long)(*((in)++))) << 8, tin1 |= ((unsigned long)(*((in)++))));
      tin[1] = tin1;
      IDEA_encrypt(tin, ks);
      tout0 = tin[0] ^ xor0;
      tout1 = tin[1] ^ xor1;
      (*((out)++) = (unsigned char)(((tout0) >> 24) & 255), *((out)++) = (unsigned char)(((tout0) >> 16) & 255), *((out)++) = (unsigned char)(((tout0) >> 8) & 255), *((out)++) = (unsigned char)(((tout0)) & 255));
      (*((out)++) = (unsigned char)(((tout1) >> 24) & 255), *((out)++) = (unsigned char)(((tout1) >> 16) & 255), *((out)++) = (unsigned char)(((tout1) >> 8) & 255), *((out)++) = (unsigned char)(((tout1)) & 255));
      xor0 = tin0;
      xor1 = tin1;
    }
    if (l != -8) {
      (tin0 = ((unsigned long)(*((in)++))) << 24, tin0 |= ((unsigned long)(*((in)++))) << 16, tin0 |= ((unsigned long)(*((in)++))) << 8, tin0 |= ((unsigned long)(*((in)++))));
      tin[0] = tin0;
      (tin1 = ((unsigned long)(*((in)++))) << 24, tin1 |= ((unsigned long)(*((in)++))) << 16, tin1 |= ((unsigned long)(*((in)++))) << 8, tin1 |= ((unsigned long)(*((in)++))));
      tin[1] = tin1;
      IDEA_encrypt(tin, ks);
      tout0 = tin[0] ^ xor0;
      tout1 = tin[1] ^ xor1;
      {
        out += l + 8;
        switch (l + 8) {
        case 8:
          *(.-(out)) = (unsigned char)(((tout1)) & 255);
        case 7:
          *(.-(out)) = (unsigned char)(((tout1) >> 8) & 255);
        case 6:
          *(.-(out)) = (unsigned char)(((tout1) >> 16) & 255);
        case 5:
          *(.-(out)) = (unsigned char)(((tout1) >> 24) & 255);
        case 4:
          *(.-(out)) = (unsigned char)(((tout0)) & 255);
        case 3:
          *(.-(out)) = (unsigned char)(((tout0) >> 8) & 255);
        case 2:
          *(.-(out)) = (unsigned char)(((tout0) >> 16) & 255);
        case 1:
          *(.-(out)) = (unsigned char)(((tout0) >> 24) & 255);
        }
      }
      ;
      xor0 = tin0;
      xor1 = tin1;
    }
    (*((iv)++) = (unsigned char)(((xor0) >> 24) & 255), *((iv)++) = (unsigned char)(((xor0) >> 16) & 255), *((iv)++) = (unsigned char)(((xor0) >> 8) & 255), *((iv)++) = (unsigned char)(((xor0)) & 255));
    (*((iv)++) = (unsigned char)(((xor1) >> 24) & 255), *((iv)++) = (unsigned char)(((xor1) >> 16) & 255), *((iv)++) = (unsigned char)(((xor1) >> 8) & 255), *((iv)++) = (unsigned char)(((xor1)) & 255));
  }
  tin0 = tin1 = tout0 = tout1 = xor0 = xor1 = 0;
  tin[0] = tin[1] = 0;
}

c_fn void IDEA_encrypt(unsigned long * d, IDEA_KEY_SCHEDULE * key) {
  IDEA_INT * p;
  unsigned long x1;
  unsigned long x2;
  unsigned long x3;
  unsigned long x4;
  unsigned long t0;
  unsigned long t1;
  unsigned long ul;
  x2 = d[0];
  x1 = (x2 >> 16);
  x4 = d[1];
  x3 = (x4 >> 16);
  p = &(key->data[0][0]);
  x1 &= 65535;
  ul = (unsigned long)x1 * *p;
  if (ul != 0) {
    x1 = (ul & 65535) - (ul >> 16);
    x1 -= ((x1) >> 16);
  } else {
    x1 = (-(int)x1 - *p + 1);
  }
  ;
  p++;
  x2 += *(p++);
  x3 += *(p++);
  x4 &= 65535;
  ul = (unsigned long)x4 * *p;
  if (ul != 0) {
    x4 = (ul & 65535) - (ul >> 16);
    x4 -= ((x4) >> 16);
  } else {
    x4 = (-(int)x4 - *p + 1);
  }
  ;
  p++;
  t0 = (x1 ^ x3) & 65535;
  ul = (unsigned long)t0 * *p;
  if (ul != 0) {
    t0 = (ul & 65535) - (ul >> 16);
    t0 -= ((t0) >> 16);
  } else {
    t0 = (-(int)t0 - *p + 1);
  }
  ;
  p++;
  t1 = (t0 + (x2 ^ x4)) & 65535;
  ul = (unsigned long)t1 * *p;
  if (ul != 0) {
    t1 = (ul & 65535) - (ul >> 16);
    t1 -= ((t1) >> 16);
  } else {
    t1 = (-(int)t1 - *p + 1);
  }
  ;
  p++;
  t0 += t1;
  x1 ^= t1;
  x4 ^= t0;
  ul = x2 ^ t0;
  x2 = x3 ^ t1;
  x3 = ul;
  ;
  x1 &= 65535;
  ul = (unsigned long)x1 * *p;
  if (ul != 0) {
    x1 = (ul & 65535) - (ul >> 16);
    x1 -= ((x1) >> 16);
  } else {
    x1 = (-(int)x1 - *p + 1);
  }
  ;
  p++;
  x2 += *(p++);
  x3 += *(p++);
  x4 &= 65535;
  ul = (unsigned long)x4 * *p;
  if (ul != 0) {
    x4 = (ul & 65535) - (ul >> 16);
    x4 -= ((x4) >> 16);
  } else {
    x4 = (-(int)x4 - *p + 1);
  }
  ;
  p++;
  t0 = (x1 ^ x3) & 65535;
  ul = (unsigned long)t0 * *p;
  if (ul != 0) {
    t0 = (ul & 65535) - (ul >> 16);
    t0 -= ((t0) >> 16);
  } else {
    t0 = (-(int)t0 - *p + 1);
  }
  ;
  p++;
  t1 = (t0 + (x2 ^ x4)) & 65535;
  ul = (unsigned long)t1 * *p;
  if (ul != 0) {
    t1 = (ul & 65535) - (ul >> 16);
    t1 -= ((t1) >> 16);
  } else {
    t1 = (-(int)t1 - *p + 1);
  }
  ;
  p++;
  t0 += t1;
  x1 ^= t1;
  x4 ^= t0;
  ul = x2 ^ t0;
  x2 = x3 ^ t1;
  x3 = ul;
  ;
  x1 &= 65535;
  ul = (unsigned long)x1 * *p;
  if (ul != 0) {
    x1 = (ul & 65535) - (ul >> 16);
    x1 -= ((x1) >> 16);
  } else {
    x1 = (-(int)x1 - *p + 1);
  }
  ;
  p++;
  x2 += *(p++);
  x3 += *(p++);
  x4 &= 65535;
  ul = (unsigned long)x4 * *p;
  if (ul != 0) {
    x4 = (ul & 65535) - (ul >> 16);
    x4 -= ((x4) >> 16);
  } else {
    x4 = (-(int)x4 - *p + 1);
  }
  ;
  p++;
  t0 = (x1 ^ x3) & 65535;
  ul = (unsigned long)t0 * *p;
  if (ul != 0) {
    t0 = (ul & 65535) - (ul >> 16);
    t0 -= ((t0) >> 16);
  } else {
    t0 = (-(int)t0 - *p + 1);
  }
  ;
  p++;
  t1 = (t0 + (x2 ^ x4)) & 65535;
  ul = (unsigned long)t1 * *p;
  if (ul != 0) {
    t1 = (ul & 65535) - (ul >> 16);
    t1 -= ((t1) >> 16);
  } else {
    t1 = (-(int)t1 - *p + 1);
  }
  ;
  p++;
  t0 += t1;
  x1 ^= t1;
  x4 ^= t0;
  ul = x2 ^ t0;
  x2 = x3 ^ t1;
  x3 = ul;
  ;
  x1 &= 65535;
  ul = (unsigned long)x1 * *p;
  if (ul != 0) {
    x1 = (ul & 65535) - (ul >> 16);
    x1 -= ((x1) >> 16);
  } else {
    x1 = (-(int)x1 - *p + 1);
  }
  ;
  p++;
  x2 += *(p++);
  x3 += *(p++);
  x4 &= 65535;
  ul = (unsigned long)x4 * *p;
  if (ul != 0) {
    x4 = (ul & 65535) - (ul >> 16);
    x4 -= ((x4) >> 16);
  } else {
    x4 = (-(int)x4 - *p + 1);
  }
  ;
  p++;
  t0 = (x1 ^ x3) & 65535;
  ul = (unsigned long)t0 * *p;
  if (ul != 0) {
    t0 = (ul & 65535) - (ul >> 16);
    t0 -= ((t0) >> 16);
  } else {
    t0 = (-(int)t0 - *p + 1);
  }
  ;
  p++;
  t1 = (t0 + (x2 ^ x4)) & 65535;
  ul = (unsigned long)t1 * *p;
  if (ul != 0) {
    t1 = (ul & 65535) - (ul >> 16);
    t1 -= ((t1) >> 16);
  } else {
    t1 = (-(int)t1 - *p + 1);
  }
  ;
  p++;
  t0 += t1;
  x1 ^= t1;
  x4 ^= t0;
  ul = x2 ^ t0;
  x2 = x3 ^ t1;
  x3 = ul;
  ;
  x1 &= 65535;
  ul = (unsigned long)x1 * *p;
  if (ul != 0) {
    x1 = (ul & 65535) - (ul >> 16);
    x1 -= ((x1) >> 16);
  } else {
    x1 = (-(int)x1 - *p + 1);
  }
  ;
  p++;
  x2 += *(p++);
  x3 += *(p++);
  x4 &= 65535;
  ul = (unsigned long)x4 * *p;
  if (ul != 0) {
    x4 = (ul & 65535) - (ul >> 16);
    x4 -= ((x4) >> 16);
  } else {
    x4 = (-(int)x4 - *p + 1);
  }
  ;
  p++;
  t0 = (x1 ^ x3) & 65535;
  ul = (unsigned long)t0 * *p;
  if (ul != 0) {
    t0 = (ul & 65535) - (ul >> 16);
    t0 -= ((t0) >> 16);
  } else {
    t0 = (-(int)t0 - *p + 1);
  }
  ;
  p++;
  t1 = (t0 + (x2 ^ x4)) & 65535;
  ul = (unsigned long)t1 * *p;
  if (ul != 0) {
    t1 = (ul & 65535) - (ul >> 16);
    t1 -= ((t1) >> 16);
  } else {
    t1 = (-(int)t1 - *p + 1);
  }
  ;
  p++;
  t0 += t1;
  x1 ^= t1;
  x4 ^= t0;
  ul = x2 ^ t0;
  x2 = x3 ^ t1;
  x3 = ul;
  ;
  x1 &= 65535;
  ul = (unsigned long)x1 * *p;
  if (ul != 0) {
    x1 = (ul & 65535) - (ul >> 16);
    x1 -= ((x1) >> 16);
  } else {
    x1 = (-(int)x1 - *p + 1);
  }
  ;
  p++;
  x2 += *(p++);
  x3 += *(p++);
  x4 &= 65535;
  ul = (unsigned long)x4 * *p;
  if (ul != 0) {
    x4 = (ul & 65535) - (ul >> 16);
    x4 -= ((x4) >> 16);
  } else {
    x4 = (-(int)x4 - *p + 1);
  }
  ;
  p++;
  t0 = (x1 ^ x3) & 65535;
  ul = (unsigned long)t0 * *p;
  if (ul != 0) {
    t0 = (ul & 65535) - (ul >> 16);
    t0 -= ((t0) >> 16);
  } else {
    t0 = (-(int)t0 - *p + 1);
  }
  ;
  p++;
  t1 = (t0 + (x2 ^ x4)) & 65535;
  ul = (unsigned long)t1 * *p;
  if (ul != 0) {
    t1 = (ul & 65535) - (ul >> 16);
    t1 -= ((t1) >> 16);
  } else {
    t1 = (-(int)t1 - *p + 1);
  }
  ;
  p++;
  t0 += t1;
  x1 ^= t1;
  x4 ^= t0;
  ul = x2 ^ t0;
  x2 = x3 ^ t1;
  x3 = ul;
  ;
  x1 &= 65535;
  ul = (unsigned long)x1 * *p;
  if (ul != 0) {
    x1 = (ul & 65535) - (ul >> 16);
    x1 -= ((x1) >> 16);
  } else {
    x1 = (-(int)x1 - *p + 1);
  }
  ;
  p++;
  x2 += *(p++);
  x3 += *(p++);
  x4 &= 65535;
  ul = (unsigned long)x4 * *p;
  if (ul != 0) {
    x4 = (ul & 65535) - (ul >> 16);
    x4 -= ((x4) >> 16);
  } else {
    x4 = (-(int)x4 - *p + 1);
  }
  ;
  p++;
  t0 = (x1 ^ x3) & 65535;
  ul = (unsigned long)t0 * *p;
  if (ul != 0) {
    t0 = (ul & 65535) - (ul >> 16);
    t0 -= ((t0) >> 16);
  } else {
    t0 = (-(int)t0 - *p + 1);
  }
  ;
  p++;
  t1 = (t0 + (x2 ^ x4)) & 65535;
  ul = (unsigned long)t1 * *p;
  if (ul != 0) {
    t1 = (ul & 65535) - (ul >> 16);
    t1 -= ((t1) >> 16);
  } else {
    t1 = (-(int)t1 - *p + 1);
  }
  ;
  p++;
  t0 += t1;
  x1 ^= t1;
  x4 ^= t0;
  ul = x2 ^ t0;
  x2 = x3 ^ t1;
  x3 = ul;
  ;
  x1 &= 65535;
  ul = (unsigned long)x1 * *p;
  if (ul != 0) {
    x1 = (ul & 65535) - (ul >> 16);
    x1 -= ((x1) >> 16);
  } else {
    x1 = (-(int)x1 - *p + 1);
  }
  ;
  p++;
  x2 += *(p++);
  x3 += *(p++);
  x4 &= 65535;
  ul = (unsigned long)x4 * *p;
  if (ul != 0) {
    x4 = (ul & 65535) - (ul >> 16);
    x4 -= ((x4) >> 16);
  } else {
    x4 = (-(int)x4 - *p + 1);
  }
  ;
  p++;
  t0 = (x1 ^ x3) & 65535;
  ul = (unsigned long)t0 * *p;
  if (ul != 0) {
    t0 = (ul & 65535) - (ul >> 16);
    t0 -= ((t0) >> 16);
  } else {
    t0 = (-(int)t0 - *p + 1);
  }
  ;
  p++;
  t1 = (t0 + (x2 ^ x4)) & 65535;
  ul = (unsigned long)t1 * *p;
  if (ul != 0) {
    t1 = (ul & 65535) - (ul >> 16);
    t1 -= ((t1) >> 16);
  } else {
    t1 = (-(int)t1 - *p + 1);
  }
  ;
  p++;
  t0 += t1;
  x1 ^= t1;
  x4 ^= t0;
  ul = x2 ^ t0;
  x2 = x3 ^ t1;
  x3 = ul;
  ;
  x1 &= 65535;
  ul = (unsigned long)x1 * *p;
  if (ul != 0) {
    x1 = (ul & 65535) - (ul >> 16);
    x1 -= ((x1) >> 16);
  } else {
    x1 = (-(int)x1 - *p + 1);
  }
  ;
  p++;
  t0 = x3 + *(p++);
  t1 = x2 + *(p++);
  x4 &= 65535;
  ul = (unsigned long)x4 * *p;
  if (ul != 0) {
    x4 = (ul & 65535) - (ul >> 16);
    x4 -= ((x4) >> 16);
  } else {
    x4 = (-(int)x4 - *p + 1);
  }
  ;
  d[0] = (t0 & 65535) | ((x1 & 65535) << 16);
  d[1] = (x4 & 65535) | ((t1 & 65535) << 16);
}

c_tu_end sourceTU

end OpenSSL.CryptoIdea.ICbc
