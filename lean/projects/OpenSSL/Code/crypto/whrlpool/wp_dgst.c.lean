import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoWhrlpool.WpDgst

open C99

c_tu_begin sourceTU "crypto/whrlpool/wp_dgst.c"


c_typedef unsigned long size_t;

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_typedef struct {
  union {
    unsigned char c[64];
    double q[8];
  } H;
  unsigned char data[64];
  unsigned int bitoff;
  size_t bitlen[4];
} WHIRLPOOL_CTX;

c_proto extern int WHIRLPOOL_Init(WHIRLPOOL_CTX * c);

c_proto extern int WHIRLPOOL_Update(WHIRLPOOL_CTX * c, const void * inp, size_t bytes);

c_proto extern void WHIRLPOOL_BitUpdate(WHIRLPOOL_CTX * c, const void * inp, size_t bits);

c_proto extern int WHIRLPOOL_Final(unsigned char * md, WHIRLPOOL_CTX * c);

c_proto void whirlpool_block(WHIRLPOOL_CTX * arg0, const void * arg1, size_t arg2);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_fn int WHIRLPOOL_Init(WHIRLPOOL_CTX * c) {
  memset(c, 0, (sizeof((*c))));
  return 1;
}

c_fn int WHIRLPOOL_Update(WHIRLPOOL_CTX * c, const void * _inp, size_t bytes) {
  size_t chunk = ((size_t)1) << ((sizeof(size_t)) * 8 - 4);
  const unsigned char * inp = _inp;
  while (bytes >= chunk) {
    WHIRLPOOL_BitUpdate(c, inp, chunk * 8);
    bytes -= chunk;
    inp += chunk;
  }
  if (bytes)
    WHIRLPOOL_BitUpdate(c, inp, bytes * 8);
  return 1;
}

c_fn void WHIRLPOOL_BitUpdate(WHIRLPOOL_CTX * c, const void * _inp, size_t bits) {
  size_t n;
  unsigned int bitoff = c->bitoff;
  unsigned int bitrem = bitoff % 8;
  unsigned int inpgap = (8 - (unsigned int)bits % 8) & 7;
  const unsigned char * inp = _inp;
  c->bitlen[0] += bits;
  if (c->bitlen[0] < bits) {
    n = 1;
    do {
      c->bitlen[n]++;
    } while (c->bitlen[n] == 0 && ++n < ((256 / 8) / (sizeof(size_t))));
  }
  reconsider:
  if (inpgap == 0 && bitrem == 0) {
    while (bits) {
      if (bitoff == 0 && (n = bits / 512)) {
        whirlpool_block(c, inp, n);
        inp += n * 512 / 8;
        bits %= 512;
      } else {
        unsigned int byteoff = bitoff / 8;
        bitrem = 512 - bitoff;
        if (bits >= bitrem) {
          bits -= bitrem;
          bitrem /= 8;
          memcpy(c->data + byteoff, inp, bitrem);
          inp += bitrem;
          whirlpool_block(c, c->data, 1);
          bitoff = 0;
        } else {
          memcpy(c->data + byteoff, inp, bits / 8);
          bitoff += (unsigned int)bits;
          bits = 0;
        }
        c->bitoff = bitoff;
      }
    }
  } else {
    while (bits) {
      unsigned int byteoff = bitoff / 8;
      unsigned char b;
      if (bitrem == inpgap) {
        c->data[byteoff++] |= inp[0] & (255 >> inpgap);
        inpgap = 8 - inpgap;
        bitoff += inpgap;
        bitrem = 0;
        bits -= inpgap;
        inpgap = 0;
        inp++;
        if (bitoff == 512) {
          whirlpool_block(c, c->data, 1);
          bitoff = 0;
        }
        c->bitoff = bitoff;
        goto reconsider;
      } else
        if (bits > 8) {
          b = ((inp[0] << inpgap) | (inp[1] >> (8 - inpgap)));
          b &= 255;
          if (bitrem)
            c->data[byteoff++] |= b >> bitrem;
          else
            c->data[byteoff++] = b;
          bitoff += 8;
          bits -= 8;
          inp++;
          if (bitoff >= 512) {
            whirlpool_block(c, c->data, 1);
            byteoff = 0;
            bitoff %= 512;
          }
          if (bitrem)
            c->data[byteoff] = b << (8 - bitrem);
        } else {
          b = (inp[0] << inpgap) & 255;
          if (bitrem)
            c->data[byteoff++] |= b >> bitrem;
          else
            c->data[byteoff++] = b;
          bitoff += (unsigned int)bits;
          if (bitoff == 512) {
            whirlpool_block(c, c->data, 1);
            byteoff = 0;
            bitoff %= 512;
          }
          if (bitrem)
            c->data[byteoff] = b << (8 - bitrem);
          bits = 0;
        }
      c->bitoff = bitoff;
    }
  }
}

c_fn int WHIRLPOOL_Final(unsigned char * md, WHIRLPOOL_CTX * c) {
  unsigned int bitoff = c->bitoff;
  unsigned int byteoff = bitoff / 8;
  size_t i;
  size_t j;
  size_t v;
  unsigned char * p;
  bitoff %= 8;
  if (bitoff)
    c->data[byteoff] |= 128 >> bitoff;
  else
    c->data[byteoff] = 128;
  byteoff++;
  if (byteoff > (512 / 8 - (256 / 8))) {
    if (byteoff < 512 / 8)
      memset(&c->data[byteoff], 0, 512 / 8 - byteoff);
    whirlpool_block(c, c->data, 1);
    byteoff = 0;
  }
  if (byteoff < (512 / 8 - (256 / 8)))
    memset(&c->data[byteoff], 0, (512 / 8 - (256 / 8)) - byteoff);
  p = &c->data[512 / 8 - 1];
  for (i = 0; i < (256 / 8) / (sizeof(size_t)); i++)
    for (v = c->bitlen[i], j = 0; j < (sizeof(size_t)); j++, v >>= 8)
      *p.- = (unsigned char)(v & 255);
  whirlpool_block(c, c->data, 1);
  if (md) {
    memcpy(md, c->H.c, (512 / 8));
    OPENSSL_cleanse(c, (sizeof((*c))));
    return 1;
  }
  return 0;
}

c_fn unsigned char * WHIRLPOOL(const void * inp, size_t bytes, unsigned char * md) {
  WHIRLPOOL_CTX ctx;
  static unsigned char m[64];
  if (md == ((void *)0))
    md = m;
  WHIRLPOOL_Init(&ctx);
  WHIRLPOOL_Update(&ctx, inp, bytes);
  WHIRLPOOL_Final(md, &ctx);
  return md;
}

c_tu_end sourceTU

end OpenSSL.CryptoWhrlpool.WpDgst
