import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoModes.Ofb128

open C99

c_tu_begin sourceTU "crypto/modes/ofb128.c"


c_typedef unsigned long size_t;

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_typedef __c_aligned(1) size_t size_t_aX;

c_fn void CRYPTO_ofb128_encrypt(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, int * num, block128_f block) {
  unsigned int n;
  size_t l = 0;
  if (*num < 0) {
    *num = -1;
    return;
  }
  n = *num;
  if (16 % (sizeof(size_t)) == 0) {
    do {
      while (n && len) {
        *(out++) = *(in++) ^ ivec[n];
        .-len;
        n = (n + 1) % 16;
      }
      while (len >= 16) {
        (*block)(ivec, ivec, key);
        for (; n < 16; n += (sizeof(size_t)))
          *(size_t_aX *)(out + n) = *(size_t_aX *)(in + n) ^ *(size_t_aX *)(ivec + n);
        len -= 16;
        out += 16;
        in += 16;
        n = 0;
      }
      if (len) {
        (*block)(ivec, ivec, key);
        while (len.-) {
          out[n] = in[n] ^ ivec[n];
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
    out[l] = in[l] ^ ivec[n];
    ++l;
    n = (n + 1) % 16;
  }
  *num = n;
}

c_tu_end sourceTU

end OpenSSL.CryptoModes.Ofb128
