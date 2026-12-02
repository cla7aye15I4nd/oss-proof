import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBf.BfEnc

open C99

c_tu_begin sourceTU "crypto/bf/bf_enc.c"

c_typedef unsigned int BF_LONG;

c_struct bf_key_st {
  BF_LONG P[18];
  BF_LONG S[1024];
};

c_typedef struct bf_key_st BF_KEY;

c_proto extern void BF_encrypt(BF_LONG * data, const BF_KEY * key);

c_proto extern void BF_decrypt(BF_LONG * data, const BF_KEY * key);

c_fn void BF_encrypt(BF_LONG * data, const BF_KEY * key) {
  BF_LONG l;
  BF_LONG r;
  const BF_LONG * p;
  const BF_LONG * s;
  p = key->P;
  s = &(key->S[0]);
  l = data[0];
  r = data[1];
  l ^= p[0];
  (r ^= p[1], r ^= (((s[((l >> 24) & 255)] + s[256 + ((l >> 16) & 255)]) ^ s[512 + ((l >> 8) & 255)]) + s[768 + ((l) & 255)]) & 4294967295U);
  (l ^= p[2], l ^= (((s[((r >> 24) & 255)] + s[256 + ((r >> 16) & 255)]) ^ s[512 + ((r >> 8) & 255)]) + s[768 + ((r) & 255)]) & 4294967295U);
  (r ^= p[3], r ^= (((s[((l >> 24) & 255)] + s[256 + ((l >> 16) & 255)]) ^ s[512 + ((l >> 8) & 255)]) + s[768 + ((l) & 255)]) & 4294967295U);
  (l ^= p[4], l ^= (((s[((r >> 24) & 255)] + s[256 + ((r >> 16) & 255)]) ^ s[512 + ((r >> 8) & 255)]) + s[768 + ((r) & 255)]) & 4294967295U);
  (r ^= p[5], r ^= (((s[((l >> 24) & 255)] + s[256 + ((l >> 16) & 255)]) ^ s[512 + ((l >> 8) & 255)]) + s[768 + ((l) & 255)]) & 4294967295U);
  (l ^= p[6], l ^= (((s[((r >> 24) & 255)] + s[256 + ((r >> 16) & 255)]) ^ s[512 + ((r >> 8) & 255)]) + s[768 + ((r) & 255)]) & 4294967295U);
  (r ^= p[7], r ^= (((s[((l >> 24) & 255)] + s[256 + ((l >> 16) & 255)]) ^ s[512 + ((l >> 8) & 255)]) + s[768 + ((l) & 255)]) & 4294967295U);
  (l ^= p[8], l ^= (((s[((r >> 24) & 255)] + s[256 + ((r >> 16) & 255)]) ^ s[512 + ((r >> 8) & 255)]) + s[768 + ((r) & 255)]) & 4294967295U);
  (r ^= p[9], r ^= (((s[((l >> 24) & 255)] + s[256 + ((l >> 16) & 255)]) ^ s[512 + ((l >> 8) & 255)]) + s[768 + ((l) & 255)]) & 4294967295U);
  (l ^= p[10], l ^= (((s[((r >> 24) & 255)] + s[256 + ((r >> 16) & 255)]) ^ s[512 + ((r >> 8) & 255)]) + s[768 + ((r) & 255)]) & 4294967295U);
  (r ^= p[11], r ^= (((s[((l >> 24) & 255)] + s[256 + ((l >> 16) & 255)]) ^ s[512 + ((l >> 8) & 255)]) + s[768 + ((l) & 255)]) & 4294967295U);
  (l ^= p[12], l ^= (((s[((r >> 24) & 255)] + s[256 + ((r >> 16) & 255)]) ^ s[512 + ((r >> 8) & 255)]) + s[768 + ((r) & 255)]) & 4294967295U);
  (r ^= p[13], r ^= (((s[((l >> 24) & 255)] + s[256 + ((l >> 16) & 255)]) ^ s[512 + ((l >> 8) & 255)]) + s[768 + ((l) & 255)]) & 4294967295U);
  (l ^= p[14], l ^= (((s[((r >> 24) & 255)] + s[256 + ((r >> 16) & 255)]) ^ s[512 + ((r >> 8) & 255)]) + s[768 + ((r) & 255)]) & 4294967295U);
  (r ^= p[15], r ^= (((s[((l >> 24) & 255)] + s[256 + ((l >> 16) & 255)]) ^ s[512 + ((l >> 8) & 255)]) + s[768 + ((l) & 255)]) & 4294967295U);
  (l ^= p[16], l ^= (((s[((r >> 24) & 255)] + s[256 + ((r >> 16) & 255)]) ^ s[512 + ((r >> 8) & 255)]) + s[768 + ((r) & 255)]) & 4294967295U);
  r ^= p[16 + 1];
  data[1] = l & 4294967295U;
  data[0] = r & 4294967295U;
}

c_fn void BF_decrypt(BF_LONG * data, const BF_KEY * key) {
  BF_LONG l;
  BF_LONG r;
  const BF_LONG * p;
  const BF_LONG * s;
  p = key->P;
  s = &(key->S[0]);
  l = data[0];
  r = data[1];
  l ^= p[16 + 1];
  (r ^= p[16], r ^= (((s[((l >> 24) & 255)] + s[256 + ((l >> 16) & 255)]) ^ s[512 + ((l >> 8) & 255)]) + s[768 + ((l) & 255)]) & 4294967295U);
  (l ^= p[15], l ^= (((s[((r >> 24) & 255)] + s[256 + ((r >> 16) & 255)]) ^ s[512 + ((r >> 8) & 255)]) + s[768 + ((r) & 255)]) & 4294967295U);
  (r ^= p[14], r ^= (((s[((l >> 24) & 255)] + s[256 + ((l >> 16) & 255)]) ^ s[512 + ((l >> 8) & 255)]) + s[768 + ((l) & 255)]) & 4294967295U);
  (l ^= p[13], l ^= (((s[((r >> 24) & 255)] + s[256 + ((r >> 16) & 255)]) ^ s[512 + ((r >> 8) & 255)]) + s[768 + ((r) & 255)]) & 4294967295U);
  (r ^= p[12], r ^= (((s[((l >> 24) & 255)] + s[256 + ((l >> 16) & 255)]) ^ s[512 + ((l >> 8) & 255)]) + s[768 + ((l) & 255)]) & 4294967295U);
  (l ^= p[11], l ^= (((s[((r >> 24) & 255)] + s[256 + ((r >> 16) & 255)]) ^ s[512 + ((r >> 8) & 255)]) + s[768 + ((r) & 255)]) & 4294967295U);
  (r ^= p[10], r ^= (((s[((l >> 24) & 255)] + s[256 + ((l >> 16) & 255)]) ^ s[512 + ((l >> 8) & 255)]) + s[768 + ((l) & 255)]) & 4294967295U);
  (l ^= p[9], l ^= (((s[((r >> 24) & 255)] + s[256 + ((r >> 16) & 255)]) ^ s[512 + ((r >> 8) & 255)]) + s[768 + ((r) & 255)]) & 4294967295U);
  (r ^= p[8], r ^= (((s[((l >> 24) & 255)] + s[256 + ((l >> 16) & 255)]) ^ s[512 + ((l >> 8) & 255)]) + s[768 + ((l) & 255)]) & 4294967295U);
  (l ^= p[7], l ^= (((s[((r >> 24) & 255)] + s[256 + ((r >> 16) & 255)]) ^ s[512 + ((r >> 8) & 255)]) + s[768 + ((r) & 255)]) & 4294967295U);
  (r ^= p[6], r ^= (((s[((l >> 24) & 255)] + s[256 + ((l >> 16) & 255)]) ^ s[512 + ((l >> 8) & 255)]) + s[768 + ((l) & 255)]) & 4294967295U);
  (l ^= p[5], l ^= (((s[((r >> 24) & 255)] + s[256 + ((r >> 16) & 255)]) ^ s[512 + ((r >> 8) & 255)]) + s[768 + ((r) & 255)]) & 4294967295U);
  (r ^= p[4], r ^= (((s[((l >> 24) & 255)] + s[256 + ((l >> 16) & 255)]) ^ s[512 + ((l >> 8) & 255)]) + s[768 + ((l) & 255)]) & 4294967295U);
  (l ^= p[3], l ^= (((s[((r >> 24) & 255)] + s[256 + ((r >> 16) & 255)]) ^ s[512 + ((r >> 8) & 255)]) + s[768 + ((r) & 255)]) & 4294967295U);
  (r ^= p[2], r ^= (((s[((l >> 24) & 255)] + s[256 + ((l >> 16) & 255)]) ^ s[512 + ((l >> 8) & 255)]) + s[768 + ((l) & 255)]) & 4294967295U);
  (l ^= p[1], l ^= (((s[((r >> 24) & 255)] + s[256 + ((r >> 16) & 255)]) ^ s[512 + ((r >> 8) & 255)]) + s[768 + ((r) & 255)]) & 4294967295U);
  r ^= p[0];
  data[1] = l & 4294967295U;
  data[0] = r & 4294967295U;
}

c_fn void BF_cbc_encrypt(const unsigned char * in, unsigned char * out, long length, const BF_KEY * schedule, unsigned char * ivec, int encrypt) {
  BF_LONG tin0;
  BF_LONG tin1;
  BF_LONG tout0;
  BF_LONG tout1;
  BF_LONG xor0;
  BF_LONG xor1;
  long l = length;
  BF_LONG tin[2];
  if (encrypt) {
    (tout0 = ((unsigned long)(*((ivec)++))) << 24, tout0 |= ((unsigned long)(*((ivec)++))) << 16, tout0 |= ((unsigned long)(*((ivec)++))) << 8, tout0 |= ((unsigned long)(*((ivec)++))));
    (tout1 = ((unsigned long)(*((ivec)++))) << 24, tout1 |= ((unsigned long)(*((ivec)++))) << 16, tout1 |= ((unsigned long)(*((ivec)++))) << 8, tout1 |= ((unsigned long)(*((ivec)++))));
    ivec -= 8;
    for (l -= 8; l >= 0; l -= 8) {
      (tin0 = ((unsigned long)(*((in)++))) << 24, tin0 |= ((unsigned long)(*((in)++))) << 16, tin0 |= ((unsigned long)(*((in)++))) << 8, tin0 |= ((unsigned long)(*((in)++))));
      (tin1 = ((unsigned long)(*((in)++))) << 24, tin1 |= ((unsigned long)(*((in)++))) << 16, tin1 |= ((unsigned long)(*((in)++))) << 8, tin1 |= ((unsigned long)(*((in)++))));
      tin0 ^= tout0;
      tin1 ^= tout1;
      tin[0] = tin0;
      tin[1] = tin1;
      BF_encrypt(tin, schedule);
      tout0 = tin[0];
      tout1 = tin[1];
      (*((out)++) = (unsigned char)(((tout0) >> 24) & 255), *((out)++) = (unsigned char)(((tout0) >> 16) & 255), *((out)++) = (unsigned char)(((tout0) >> 8) & 255), *((out)++) = (unsigned char)(((tout0)) & 255));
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
      BF_encrypt(tin, schedule);
      tout0 = tin[0];
      tout1 = tin[1];
      (*((out)++) = (unsigned char)(((tout0) >> 24) & 255), *((out)++) = (unsigned char)(((tout0) >> 16) & 255), *((out)++) = (unsigned char)(((tout0) >> 8) & 255), *((out)++) = (unsigned char)(((tout0)) & 255));
      (*((out)++) = (unsigned char)(((tout1) >> 24) & 255), *((out)++) = (unsigned char)(((tout1) >> 16) & 255), *((out)++) = (unsigned char)(((tout1) >> 8) & 255), *((out)++) = (unsigned char)(((tout1)) & 255));
    }
    (*((ivec)++) = (unsigned char)(((tout0) >> 24) & 255), *((ivec)++) = (unsigned char)(((tout0) >> 16) & 255), *((ivec)++) = (unsigned char)(((tout0) >> 8) & 255), *((ivec)++) = (unsigned char)(((tout0)) & 255));
    (*((ivec)++) = (unsigned char)(((tout1) >> 24) & 255), *((ivec)++) = (unsigned char)(((tout1) >> 16) & 255), *((ivec)++) = (unsigned char)(((tout1) >> 8) & 255), *((ivec)++) = (unsigned char)(((tout1)) & 255));
  } else {
    (xor0 = ((unsigned long)(*((ivec)++))) << 24, xor0 |= ((unsigned long)(*((ivec)++))) << 16, xor0 |= ((unsigned long)(*((ivec)++))) << 8, xor0 |= ((unsigned long)(*((ivec)++))));
    (xor1 = ((unsigned long)(*((ivec)++))) << 24, xor1 |= ((unsigned long)(*((ivec)++))) << 16, xor1 |= ((unsigned long)(*((ivec)++))) << 8, xor1 |= ((unsigned long)(*((ivec)++))));
    ivec -= 8;
    for (l -= 8; l >= 0; l -= 8) {
      (tin0 = ((unsigned long)(*((in)++))) << 24, tin0 |= ((unsigned long)(*((in)++))) << 16, tin0 |= ((unsigned long)(*((in)++))) << 8, tin0 |= ((unsigned long)(*((in)++))));
      (tin1 = ((unsigned long)(*((in)++))) << 24, tin1 |= ((unsigned long)(*((in)++))) << 16, tin1 |= ((unsigned long)(*((in)++))) << 8, tin1 |= ((unsigned long)(*((in)++))));
      tin[0] = tin0;
      tin[1] = tin1;
      BF_decrypt(tin, schedule);
      tout0 = tin[0] ^ xor0;
      tout1 = tin[1] ^ xor1;
      (*((out)++) = (unsigned char)(((tout0) >> 24) & 255), *((out)++) = (unsigned char)(((tout0) >> 16) & 255), *((out)++) = (unsigned char)(((tout0) >> 8) & 255), *((out)++) = (unsigned char)(((tout0)) & 255));
      (*((out)++) = (unsigned char)(((tout1) >> 24) & 255), *((out)++) = (unsigned char)(((tout1) >> 16) & 255), *((out)++) = (unsigned char)(((tout1) >> 8) & 255), *((out)++) = (unsigned char)(((tout1)) & 255));
      xor0 = tin0;
      xor1 = tin1;
    }
    if (l != -8) {
      (tin0 = ((unsigned long)(*((in)++))) << 24, tin0 |= ((unsigned long)(*((in)++))) << 16, tin0 |= ((unsigned long)(*((in)++))) << 8, tin0 |= ((unsigned long)(*((in)++))));
      (tin1 = ((unsigned long)(*((in)++))) << 24, tin1 |= ((unsigned long)(*((in)++))) << 16, tin1 |= ((unsigned long)(*((in)++))) << 8, tin1 |= ((unsigned long)(*((in)++))));
      tin[0] = tin0;
      tin[1] = tin1;
      BF_decrypt(tin, schedule);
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
    (*((ivec)++) = (unsigned char)(((xor0) >> 24) & 255), *((ivec)++) = (unsigned char)(((xor0) >> 16) & 255), *((ivec)++) = (unsigned char)(((xor0) >> 8) & 255), *((ivec)++) = (unsigned char)(((xor0)) & 255));
    (*((ivec)++) = (unsigned char)(((xor1) >> 24) & 255), *((ivec)++) = (unsigned char)(((xor1) >> 16) & 255), *((ivec)++) = (unsigned char)(((xor1) >> 8) & 255), *((ivec)++) = (unsigned char)(((xor1)) & 255));
  }
  tin0 = tin1 = tout0 = tout1 = xor0 = xor1 = 0;
  tin[0] = tin[1] = 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoBf.BfEnc
