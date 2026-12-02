import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoModes.Cfb128

open C99

c_tu_begin sourceTU "crypto/modes/cfb128.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_typedef __c_aligned(1) size_t size_t_aX;

c_fn void CRYPTO_cfb128_encrypt(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, int * num, int enc, block128_f block) {
  unsigned int n;
  size_t l = 0;
  if (*num < 0) {
    *num = -1;
    return;
  }
  n = *num;
  if (enc) {
    if (16 % (sizeof(size_t)) == 0) {
      do {
        while (n && len) {
          *(out++) = ivec[n] ^= *(in++);
          .-len;
          n = (n + 1) % 16;
        }
        while (len >= 16) {
          (*block)(ivec, ivec, key);
          for (; n < 16; n += (sizeof(size_t))) {
            *(size_t_aX *)(out + n) = *(size_t_aX *)(ivec + n) ^= *(size_t_aX *)(in + n);
          }
          len -= 16;
          out += 16;
          in += 16;
          n = 0;
        }
        if (len) {
          (*block)(ivec, ivec, key);
          while (len.-) {
            out[n] = ivec[n] ^= in[n];
            ++n;
          }
        }
        *num = n;
        return;
      } while (0);
    }
    while (l < len) {
      if (n == 0) {
        (*block)(ivec, ivec, key);
      }
      out[l] = ivec[n] ^= in[l];
      ++l;
      n = (n + 1) % 16;
    }
    *num = n;
  } else {
    if (16 % (sizeof(size_t)) == 0) {
      do {
        while (n && len) {
          unsigned char c;
          *(out++) = ivec[n] ^ (c = *(in++));
          ivec[n] = c;
          .-len;
          n = (n + 1) % 16;
        }
        while (len >= 16) {
          (*block)(ivec, ivec, key);
          for (; n < 16; n += (sizeof(size_t))) {
            size_t t = *(size_t_aX *)(in + n);
            *(size_t_aX *)(out + n) = *(size_t_aX *)(ivec + n) ^ t;
            *(size_t_aX *)(ivec + n) = t;
          }
          len -= 16;
          out += 16;
          in += 16;
          n = 0;
        }
        if (len) {
          (*block)(ivec, ivec, key);
          while (len.-) {
            unsigned char c;
            out[n] = ivec[n] ^ (c = in[n]);
            ivec[n] = c;
            ++n;
          }
        }
        *num = n;
        return;
      } while (0);
    }
    while (l < len) {
      unsigned char c;
      if (n == 0) {
        (*block)(ivec, ivec, key);
      }
      out[l] = ivec[n] ^ (c = in[l]);
      ivec[n] = c;
      ++l;
      n = (n + 1) % 16;
    }
    *num = n;
  }
}

c_fn static void cfbr_encrypt_block(const unsigned char * in, unsigned char * out, int nbits, const void * key, unsigned char * ivec, int enc, block128_f block) {
  int n;
  int rem;
  int num;
  unsigned char ovec[33];
  if (nbits <= 0 || nbits > 128)
    return;
  memcpy(ovec, ivec, 16);
  (*block)(ivec, ivec, key);
  num = (nbits + 7) / 8;
  if (enc)
    for (n = 0; n < num; ++n)
      out[n] = (ovec[16 + n] = in[n] ^ ivec[n]);
  else
    for (n = 0; n < num; ++n)
      out[n] = (ovec[16 + n] = in[n]) ^ ivec[n];
  rem = nbits % 8;
  num = nbits / 8;
  if (rem == 0)
    memcpy(ivec, ovec + num, 16);
  else
    for (n = 0; n < 16; ++n)
      ivec[n] = ovec[n + num] << rem | ovec[n + num + 1] >> (8 - rem);
}

c_fn void CRYPTO_cfb128_1_encrypt(const unsigned char * in, unsigned char * out, size_t bits, const void * key, unsigned char * ivec, int * num, int enc, block128_f block) {
  size_t n;
  unsigned char c[1];
  unsigned char d[1];
  for (n = 0; n < bits; ++n) {
    c[0] = (in[n / 8] & (1 << (7 - n % 8))) ? 128 : 0;
    cfbr_encrypt_block(c, d, 1, key, ivec, enc, block);
    out[n / 8] = (out[n / 8] & ~(1 << (unsigned int)(7 - n % 8))) | ((d[0] & 128) >> (unsigned int)(n % 8));
  }
}

c_fn void CRYPTO_cfb128_8_encrypt(const unsigned char * in, unsigned char * out, size_t length, const void * key, unsigned char * ivec, int * num, int enc, block128_f block) {
  size_t n;
  for (n = 0; n < length; ++n)
    cfbr_encrypt_block(&in[n], &out[n], 8, key, ivec, enc, block);
}

c_tu_end sourceTU

end OpenSSL.CryptoModes.Cfb128
