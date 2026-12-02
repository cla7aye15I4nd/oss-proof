import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoModes.Cbc128

open C99

c_tu_begin sourceTU "crypto/modes/cbc128.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_typedef __c_aligned(1) size_t size_t_aX;

c_fn void CRYPTO_cbc128_encrypt(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, block128_f block) {
  size_t n;
  const unsigned char * iv = ivec;
  if (len == 0)
    return;
  if (0 && ((size_t)in | (size_t)out | (size_t)ivec) % (sizeof(size_t)) != 0) {
    while (len >= 16) {
      for (n = 0; n < 16; ++n)
        out[n] = in[n] ^ iv[n];
      (*block)(out, out, key);
      iv = out;
      len -= 16;
      in += 16;
      out += 16;
    }
  } else {
    while (len >= 16) {
      for (n = 0; n < 16; n += (sizeof(size_t)))
        *(size_t_aX *)(out + n) = *(size_t_aX *)(in + n) ^ *(size_t_aX *)(iv + n);
      (*block)(out, out, key);
      iv = out;
      len -= 16;
      in += 16;
      out += 16;
    }
  }
  while (len) {
    for (n = 0; n < 16 && n < len; ++n)
      out[n] = in[n] ^ iv[n];
    for (; n < 16; ++n)
      out[n] = iv[n];
    (*block)(out, out, key);
    iv = out;
    if (len <= 16)
      break;
    len -= 16;
    in += 16;
    out += 16;
  }
  if (ivec != iv)
    memcpy(ivec, iv, 16);
}

c_union c2lean_anon_1 {
  size_t t[2];
  unsigned char c[16];
};

c_fn void CRYPTO_cbc128_decrypt(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, block128_f block) {
  size_t n;
  union c2lean_anon_1 tmp;
  if (len == 0)
    return;
  if (in != out) {
    const unsigned char * iv = ivec;
    if (0 && ((size_t)in | (size_t)out | (size_t)ivec) % (sizeof(size_t)) != 0) {
      while (len >= 16) {
        (*block)(in, out, key);
        for (n = 0; n < 16; ++n)
          out[n] ^= iv[n];
        iv = in;
        len -= 16;
        in += 16;
        out += 16;
      }
    } else
      if (16 % (sizeof(size_t)) == 0) {
        while (len >= 16) {
          size_t_aX * out_t = (size_t_aX *)out;
          size_t_aX * iv_t = (size_t_aX *)iv;
          (*block)(in, out, key);
          for (n = 0; n < 16 / (sizeof(size_t)); n++)
            out_t[n] ^= iv_t[n];
          iv = in;
          len -= 16;
          in += 16;
          out += 16;
        }
      }
    if (ivec != iv)
      memcpy(ivec, iv, 16);
  } else {
    if (0 && ((size_t)in | (size_t)out | (size_t)ivec) % (sizeof(size_t)) != 0) {
      unsigned char c;
      while (len >= 16) {
        (*block)(in, tmp.c, key);
        for (n = 0; n < 16; ++n) {
          c = in[n];
          out[n] = tmp.c[n] ^ ivec[n];
          ivec[n] = c;
        }
        len -= 16;
        in += 16;
        out += 16;
      }
    } else
      if (16 % (sizeof(size_t)) == 0) {
        while (len >= 16) {
          size_t c;
          size_t_aX * out_t = (size_t_aX *)out;
          size_t_aX * ivec_t = (size_t_aX *)ivec;
          const size_t_aX * in_t = (const size_t_aX *)in;
          (*block)(in, tmp.c, key);
          for (n = 0; n < 16 / (sizeof(size_t)); n++) {
            c = in_t[n];
            out_t[n] = tmp.t[n] ^ ivec_t[n];
            ivec_t[n] = c;
          }
          len -= 16;
          in += 16;
          out += 16;
        }
      }
  }
  while (len) {
    unsigned char c;
    (*block)(in, tmp.c, key);
    for (n = 0; n < 16 && n < len; ++n) {
      c = in[n];
      out[n] = tmp.c[n] ^ ivec[n];
      ivec[n] = c;
    }
    if (len <= 16) {
      for (; n < 16; ++n)
        ivec[n] = in[n];
      break;
    }
    len -= 16;
    in += 16;
    out += 16;
  }
}

c_tu_end sourceTU

end OpenSSL.CryptoModes.Cbc128
