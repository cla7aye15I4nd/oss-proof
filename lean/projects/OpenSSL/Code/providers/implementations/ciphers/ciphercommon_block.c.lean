import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CiphercommonBlock

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/ciphercommon_block.c"


c_typedef unsigned long size_t;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_proto static inline unsigned int constant_time_msb(unsigned int a);

c_proto static inline unsigned int constant_time_is_zero(unsigned int a);

c_proto static inline unsigned int constant_time_eq(unsigned int a, unsigned int b);

c_proto static inline unsigned char constant_time_eq_8(unsigned int a, unsigned int b);

c_proto static inline unsigned int constant_time_select(unsigned int mask, unsigned int a, unsigned int b);

c_proto static inline unsigned char constant_time_select_8(unsigned char mask, unsigned char a, unsigned char b);

c_fn static inline unsigned int constant_time_msb(unsigned int a) {
  return 0 - (a >> ((sizeof((a))) * 8 - 1));
}

c_fn static inline size_t constant_time_msb_s(size_t a) {
  return 0 - (a >> ((sizeof((a))) * 8 - 1));
}

c_fn static inline size_t constant_time_lt_s(size_t a, size_t b) {
  return constant_time_msb_s(a ^ ((a ^ b) | ((a - b) ^ b)));
}

c_fn static inline size_t constant_time_ge_s(size_t a, size_t b) {
  return ~constant_time_lt_s(a, b);
}

c_fn static inline unsigned char constant_time_ge_8_s(size_t a, size_t b) {
  return (unsigned char)constant_time_ge_s(a, b);
}

c_fn static inline unsigned int constant_time_is_zero(unsigned int a) {
  return constant_time_msb(~a & (a - 1));
}

c_fn static inline size_t constant_time_is_zero_s(size_t a) {
  return constant_time_msb_s(~a & (a - 1));
}

c_fn static inline unsigned int constant_time_eq(unsigned int a, unsigned int b) {
  return constant_time_is_zero(a ^ b);
}

c_fn static inline size_t constant_time_eq_s(size_t a, size_t b) {
  return constant_time_is_zero_s(a ^ b);
}

c_fn static inline unsigned char constant_time_eq_8(unsigned int a, unsigned int b) {
  return (unsigned char)constant_time_eq(a, b);
}

c_fn static inline unsigned int value_barrier(unsigned int a) {
  unsigned int r;
  __asm__("" : "=r"(r) : "0"(a));
  return r;
}

c_fn static inline unsigned int constant_time_select(unsigned int mask, unsigned int a, unsigned int b) {
  return (value_barrier(mask) & a) | (value_barrier(~mask) & b);
}

c_fn static inline unsigned char constant_time_select_8(unsigned char mask, unsigned char a, unsigned char b) {
  return (unsigned char)constant_time_select(mask, a, b);
}

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_fn static int ssl3_cbc_copy_mac(size_t * reclen, size_t origreclen, unsigned char * recdata, unsigned char * * mac, int * alloced, size_t block_size, size_t mac_size, size_t good, OSSL_LIB_CTX * libctx) {
  unsigned char rotated_mac_buf[128];
  unsigned char * rotated_mac;
  char aux1;
  char aux2;
  char aux3;
  char mask;
  unsigned char randmac[64];
  unsigned char * out;
  size_t mac_end = *reclen;
  size_t mac_start = mac_end - mac_size;
  size_t in_mac;
  size_t scan_start = 0;
  size_t i;
  size_t j;
  size_t rotate_offset;
  if (!__builtin_expect(!!((origreclen >= mac_size && mac_size <= 64) != 0), 1))
    return 0;
  if (mac_size == 0) {
    if (good == 0)
      return 0;
    return 1;
  }
  *reclen -= mac_size;
  if (block_size == 1) {
    if (mac != ((void *)0))
      *mac = &recdata[*reclen];
    if (alloced != ((void *)0))
      *alloced = 0;
    return 1;
  }
  if (RAND_bytes_ex(libctx, randmac, mac_size, 0) <= 0)
    return 0;
  if (!__builtin_expect(!!((mac != ((void *)0) && alloced != ((void *)0)) != 0), 1))
    return 0;
  *mac = out = CRYPTO_malloc(mac_size, "providers/implementations/ciphers/ciphercommon_block.c", 97);
  if (*mac == ((void *)0))
    return 0;
  *alloced = 1;
  rotated_mac = rotated_mac_buf + ((0 - (size_t)rotated_mac_buf) & 63);
  if (origreclen > mac_size + 255 + 1)
    scan_start = origreclen - (mac_size + 255 + 1);
  in_mac = 0;
  rotate_offset = 0;
  memset(rotated_mac, 0, mac_size);
  for (i = scan_start, j = 0; i < origreclen; i++) {
    size_t mac_started = constant_time_eq_s(i, mac_start);
    size_t mac_ended = constant_time_lt_s(i, mac_end);
    unsigned char b = recdata[i];
    in_mac |= mac_started;
    in_mac &= mac_ended;
    rotate_offset |= j & mac_started;
    rotated_mac[j++] |= b & in_mac;
    j &= constant_time_lt_s(j, mac_size);
  }
  j = 0;
  for (i = 0; i < mac_size; i++) {
    aux1 = rotated_mac[rotate_offset & ~32];
    aux2 = rotated_mac[rotate_offset | 32];
    mask = constant_time_eq_8((unsigned int)(rotate_offset & ~32), (unsigned int)rotate_offset);
    aux3 = constant_time_select_8(mask, aux1, aux2);
    rotate_offset++;
    out[j++] = constant_time_select_8((unsigned char)(good & 255), aux3, randmac[i]);
    rotate_offset &= constant_time_lt_s(rotate_offset, mac_size);
  }
  return 1;
}

c_fn static int tls1_cbc_remove_padding_and_mac(size_t * reclen, size_t origreclen, unsigned char * recdata, unsigned char * * mac, int * alloced, size_t block_size, size_t mac_size, int aead, OSSL_LIB_CTX * libctx) {
  size_t good = -1;
  size_t padding_length;
  size_t to_check;
  size_t i;
  size_t overhead = ((block_size == 1) ? 0 : 1) + mac_size;
  if (overhead > *reclen)
    return 0;
  if (block_size != 1) {
    padding_length = recdata[*reclen - 1];
    if (aead) {
      *reclen -= padding_length + 1 + mac_size;
      return 1;
    }
    good = constant_time_ge_s(*reclen, overhead + padding_length);
    to_check = 256;
    if (to_check > *reclen)
      to_check = *reclen;
    for (i = 0; i < to_check; i++) {
      unsigned char mask = constant_time_ge_8_s(padding_length, i);
      unsigned char b = recdata[*reclen - 1 - i];
      good &= ~(mask & (padding_length ^ b));
    }
    good = constant_time_eq_s(255, good & 255);
    *reclen -= good & (padding_length + 1);
  }
  return ssl3_cbc_copy_mac(reclen, origreclen, recdata, mac, alloced, block_size, mac_size, good, libctx);
}

c_fn size_t ossl_cipher_fillblock(unsigned char * buf, size_t * buflen, size_t blocksize, const unsigned char * * in, size_t * inlen) {
  size_t blockmask = ~(blocksize - 1);
  size_t bufremain = blocksize - *buflen;
  ((void)(0));
  ((void)(0));
  if (*inlen < bufremain)
    bufremain = *inlen;
  memcpy(buf + *buflen, *in, bufremain);
  *in += bufremain;
  *inlen -= bufremain;
  *buflen += bufremain;
  return *inlen & blockmask;
}

c_fn int ossl_cipher_trailingdata(unsigned char * buf, size_t * buflen, size_t blocksize, const unsigned char * * in, size_t * inlen) {
  if (*inlen == 0)
    return 1;
  if (*buflen + *inlen > blocksize) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_block.c", 299, __func__), ERR_set_error)((57), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  memcpy(buf + *buflen, *in, *inlen);
  *buflen += *inlen;
  *inlen = 0;
  return 1;
}

c_fn void ossl_cipher_padblock(unsigned char * buf, size_t * buflen, size_t blocksize) {
  size_t i;
  unsigned char pad = (unsigned char)(blocksize - *buflen);
  for (i = *buflen; i < blocksize; i++)
    buf[i] = pad;
}

c_fn int ossl_cipher_unpadblock(unsigned char * buf, size_t * buflen, size_t blocksize) {
  size_t pad;
  size_t i;
  size_t len = *buflen;
  if (len != blocksize) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_block.c", 326, __func__), ERR_set_error)((57), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  pad = buf[blocksize - 1];
  if (pad == 0 || pad > blocksize) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_block.c", 336, __func__), ERR_set_error)((57), (100), ((void *)0));
    return 0;
  }
  for (i = 0; i < pad; i++) {
    if (buf[.-len] != pad) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/ciphercommon_block.c", 341, __func__), ERR_set_error)((57), (100), ((void *)0));
      return 0;
    }
  }
  *buflen = len;
  return 1;
}

c_fn int ossl_cipher_tlsunpadblock(OSSL_LIB_CTX * libctx, unsigned int tlsversion, unsigned char * buf, size_t * buflen, size_t blocksize, unsigned char * * mac, int * alloced, size_t macsize, int aead) {
  int ret;
  switch (tlsversion) {
  case 771:
  case 65277:
  case 770:
  case 65279:
  case 256:
    buf += blocksize;
  *buflen -= blocksize;
  case 769:
    ret = tls1_cbc_remove_padding_and_mac(buflen, *buflen, buf, mac, alloced, blocksize, macsize, aead, libctx);
  return ret;
  default:
    return 0;
  }
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CiphercommonBlock
