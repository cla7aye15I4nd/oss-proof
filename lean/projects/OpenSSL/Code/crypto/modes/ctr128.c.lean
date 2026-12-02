import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoModes.Ctr128

open C99

c_tu_begin sourceTU "crypto/modes/ctr128.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_typedef void (*ctr128_f)(const unsigned char *, unsigned char *, size_t, const void *, const unsigned char *);

c_typedef __c_aligned(1) size_t size_t_aX;

c_fn static void ctr128_inc(unsigned char * counter) {
  uint32_t n = 16;
  uint32_t c = 1;
  do {
    .-n;
    c += counter[n];
    counter[n] = (uint8_t)c;
    c >>= 8;
  } while (n);
}

c_fn static void ctr128_inc_aligned(unsigned char * counter) {
  size_t * data;
  size_t c;
  size_t d;
  size_t n;
  const int ossl_is_little_endian = 1234 == 1234;
  if ((ossl_is_little_endian) || ((size_t)counter % (sizeof(size_t))) != 0) {
    ctr128_inc(counter);
    return;
  }
  data = (size_t *)counter;
  c = 1;
  n = 16 / (sizeof(size_t));
  do {
    .-n;
    d = data[n] += c;
    c = ((d - c) & ~d) >> ((sizeof(size_t)) * 8 - 1);
  } while (n);
}

c_fn void CRYPTO_ctr128_encrypt(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, unsigned char * ecount_buf, unsigned int * num, block128_f block) {
  unsigned int n;
  size_t l = 0;
  n = *num;
  if (16 % (sizeof(size_t)) == 0) {
    do {
      while (n && len) {
        *(out++) = *(in++) ^ ecount_buf[n];
        .-len;
        n = (n + 1) % 16;
      }
      while (len >= 16) {
        (*block)(ivec, ecount_buf, key);
        ctr128_inc_aligned(ivec);
        for (n = 0; n < 16; n += (sizeof(size_t)))
          *(size_t_aX *)(out + n) = *(size_t_aX *)(in + n) ^ *(size_t_aX *)(ecount_buf + n);
        len -= 16;
        out += 16;
        in += 16;
        n = 0;
      }
      if (len) {
        (*block)(ivec, ecount_buf, key);
        ctr128_inc_aligned(ivec);
        while (len.-) {
          out[n] = in[n] ^ ecount_buf[n];
          ++n;
        }
      }
      *num = n;
      return;
    } while (0);
  }
  while (l < len) {
    if (n == 0) {
      (*block)(ivec, ecount_buf, key);
      ctr128_inc(ivec);
    }
    out[l] = in[l] ^ ecount_buf[n];
    ++l;
    n = (n + 1) % 16;
  }
  *num = n;
}

c_fn static void ctr96_inc(unsigned char * counter) {
  uint32_t n = 12;
  uint32_t c = 1;
  do {
    .-n;
    c += counter[n];
    counter[n] = (uint8_t)c;
    c >>= 8;
  } while (n);
}

c_fn void CRYPTO_ctr128_encrypt_ctr32(const unsigned char * in, unsigned char * out, size_t len, const void * key, unsigned char * ivec, unsigned char * ecount_buf, unsigned int * num, ctr128_f func) {
  unsigned int n;
  unsigned int ctr32;
  n = *num;
  while (n && len) {
    *(out++) = *(in++) ^ ecount_buf[n];
    .-len;
    n = (n + 1) % 16;
  }
  ctr32 = __c_stmt_expr({ uint32_t ret_ = (*(const uint32_t *)(ivec + 12)); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
  while (len >= 16) {
    size_t blocks = len / 16;
    if ((sizeof(size_t)) > (sizeof(unsigned int)) && blocks > (1U << 28))
      blocks = (1U << 28);
    ctr32 += (uint32_t)blocks;
    if (ctr32 < blocks) {
      blocks -= ctr32;
      ctr32 = 0;
    }
    (*func)(in, out, blocks, key, ivec);
    *(uint32_t *)(ivec + 12) = __c_stmt_expr({ uint32_t ret_ = (ctr32); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
    if (ctr32 == 0)
      ctr96_inc(ivec);
    blocks *= 16;
    len -= blocks;
    out += blocks;
    in += blocks;
  }
  if (len) {
    memset(ecount_buf, 0, 16);
    (*func)(ecount_buf, ecount_buf, 1, key, ivec);
    ++ctr32;
    *(uint32_t *)(ivec + 12) = __c_stmt_expr({ uint32_t ret_ = (ctr32); __asm__("bswapl %0" : "+r"(ret_) : ); ret_; });
    if (ctr32 == 0)
      ctr96_inc(ivec);
    while (len.-) {
      out[n] = in[n] ^ ecount_buf[n];
      ++n;
    }
  }
  *num = n;
}

c_tu_end sourceTU

end OpenSSL.CryptoModes.Ctr128
