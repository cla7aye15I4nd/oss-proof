import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.Punycode

open C99

c_tu_begin sourceTU "crypto/punycode.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_proto int ossl_punycode_decode(const char * pEncoded, const size_t enc_len, unsigned int * pDecoded, unsigned int * pout_length);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

c_fwd struct wpacket_sub;

c_typedef struct wpacket_sub WPACKET_SUB;

c_struct wpacket_sub {
  WPACKET_SUB * parent;
  size_t packet_len;
  size_t lenbytes;
  size_t pwritten;
  unsigned int flags;
};

c_fwd struct wpacket_st;

c_typedef struct wpacket_st WPACKET;

c_struct wpacket_st {
  BUF_MEM * buf;
  unsigned char * staticbuf;
  size_t curr;
  size_t written;
  size_t maxsize;
  WPACKET_SUB * subs;
  WPACKET_SUB inline_subs[6];
  unsigned int nsubs;
  unsigned int endfirst : 1;
};

c_pp "__attribute__((unused))"
c_fn static inline size_t maxmaxsize(size_t lenbytes) {
  if (lenbytes >= (sizeof(size_t)) || lenbytes == 0)
    return (18446744073709551615UL);
  return ((size_t)1 << (lenbytes * 8)) - 1 + lenbytes;
}

c_pp "__attribute__((unused))"
c_fn static inline WPACKET_SUB * wpacket_sub_new(WPACKET * pkt) {
  WPACKET_SUB * sub;
  uint32_t idx;
  if (pkt->nsubs != 0) {
    idx = __builtin_ffs(pkt->nsubs) - 1;
    pkt->nsubs &= (~(1 << idx));
    sub = &pkt->inline_subs[idx];
    memset(sub, 0, (sizeof((*sub))));
    sub->flags = 8;
  } else {
    sub = CRYPTO_zalloc((sizeof((*sub))), "include/internal/packet_inline.h", 143);
    if (sub == ((void *)0))
      return ((void *)0);
  }
  return sub;
}

c_pp "__attribute__((unused))"
c_fn static inline void wpacket_sub_free(WPACKET * pkt, WPACKET_SUB * sub) {
  if (sub == ((void *)0))
    return;
  if (sub->flags & 8) {
    uintptr_t idx = ((uintptr_t)sub - (uintptr_t)pkt->inline_subs) / (sizeof(WPACKET_SUB));
    pkt->nsubs |= (1 << idx);
    return;
  }
  CRYPTO_free(sub, "include/internal/packet_inline.h", 160);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned char * WPACKET_get_curr_int(WPACKET * pkt) {
  unsigned char * buf = (((pkt)->staticbuf != ((void *)0)) ? (pkt)->staticbuf : ((pkt)->buf != ((void *)0) ? (unsigned char *)(pkt)->buf->data : ((void *)0)));
  if (buf == ((void *)0))
    return ((void *)0);
  if (pkt->endfirst)
    return buf + pkt->maxsize - pkt->curr;
  return buf + pkt->curr;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_reserve_bytes_int(WPACKET * pkt, size_t len, unsigned char * * allocbytes) {
  if (!__builtin_expect(!!((pkt->subs != ((void *)0) && len != 0) != 0), 1))
    return 0;
  if (pkt->maxsize - pkt->written < len)
    return 0;
  if (pkt->buf != ((void *)0) && (pkt->buf->length - pkt->written < len)) {
    size_t newlen;
    size_t reflen;
    reflen = (len > pkt->buf->length) ? len : pkt->buf->length;
    if (reflen > (18446744073709551615UL) / 2) {
      newlen = (18446744073709551615UL);
    } else {
      newlen = reflen * 2;
      if (newlen < 256)
        newlen = 256;
    }
    if (BUF_MEM_grow(pkt->buf, newlen) == 0)
      return 0;
  }
  if (allocbytes != ((void *)0)) {
    *allocbytes = WPACKET_get_curr_int(pkt);
    if (pkt->endfirst && *allocbytes != ((void *)0))
      *allocbytes -= len;
  }
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_allocate_bytes_int(WPACKET * pkt, size_t len, unsigned char * * allocbytes) {
  if (!WPACKET_reserve_bytes_int(pkt, len, allocbytes))
    return 0;
  pkt->written += len;
  pkt->curr += len;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int wpacket_intern_init_len(WPACKET * pkt, size_t lenbytes) {
  unsigned char * lenchars;
  pkt->curr = 0;
  pkt->written = 0;
  pkt->nsubs = (1 << 6) - 1;
  if ((pkt->subs = wpacket_sub_new(pkt)) == ((void *)0))
    return 0;
  if (lenbytes == 0)
    return 1;
  pkt->subs->pwritten = lenbytes;
  pkt->subs->lenbytes = lenbytes;
  if (!WPACKET_allocate_bytes_int(pkt, lenbytes, &lenchars)) {
    wpacket_sub_free(pkt, pkt->subs);
    pkt->subs = ((void *)0);
    return 0;
  }
  pkt->subs->packet_len = 0;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_init_static_len_int(WPACKET * pkt, unsigned char * buf, size_t len, size_t lenbytes) {
  size_t max = maxmaxsize(lenbytes);
  pkt->staticbuf = buf;
  pkt->buf = ((void *)0);
  pkt->maxsize = (max < len) ? max : len;
  pkt->endfirst = 0;
  pkt->subs = ((void *)0);
  if (!__builtin_expect(!!((buf != ((void *)0) && len > 0) != 0), 1))
    return 0;
  return wpacket_intern_init_len(pkt, lenbytes);
}

c_pp "__attribute__((unused))"
c_fn static inline int put_value(unsigned char * data, uint64_t value, size_t len) {
  if (data == ((void *)0))
    return 1;
  for (data += len - 1; len > 0; len.-) {
    *data = (unsigned char)(value & 255);
    data.-;
    value >>= 8;
  }
  if (value > 0)
    return 0;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_put_bytes___int(WPACKET * pkt, uint64_t val, size_t size) {
  unsigned char * data;
  if (!__builtin_expect(!!((size <= (sizeof(uint64_t))) != 0), 1) || !WPACKET_allocate_bytes_int(pkt, size, &data) || !put_value(data, val, size))
    return 0;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_memcpy_int(WPACKET * pkt, const void * src, size_t len) {
  unsigned char * dest;
  if (len == 0)
    return 1;
  if (!WPACKET_allocate_bytes_int(pkt, len, &dest))
    return 0;
  if (dest != ((void *)0))
    memcpy(dest, src, len);
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline void WPACKET_cleanup_int(WPACKET * pkt) {
  WPACKET_SUB * sub;
  WPACKET_SUB * parent;
  for (sub = pkt->subs; sub != ((void *)0); sub = parent) {
    parent = sub->parent;
    wpacket_sub_free(pkt, sub);
  }
  pkt->subs = ((void *)0);
}

c_fn static inline int WPACKET_init_static_len(WPACKET * pkt, unsigned char * buf, size_t len, size_t lenbytes) {
  return WPACKET_init_static_len_int(pkt, buf, len, lenbytes);
}

c_fn static inline int WPACKET_put_bytes__(WPACKET * pkt, uint64_t val, size_t bytes) {
  return WPACKET_put_bytes___int(pkt, val, bytes);
}

c_fn static inline int WPACKET_memcpy(WPACKET * pkt, const void * src, size_t len) {
  return WPACKET_memcpy_int(pkt, src, len);
}

c_fn static inline void WPACKET_cleanup(WPACKET * pkt) {
  WPACKET_cleanup_int(pkt);
}

c_global static const unsigned int base = 36;

c_global static const unsigned int tmin = 1;

c_global static const unsigned int tmax = 26;

c_global static const unsigned int skew = 38;

c_global static const unsigned int damp = 700;

c_global static const unsigned int initial_bias = 72;

c_global static const unsigned int initial_n = 128;

c_global static const unsigned int maxint = 4294967295U;

c_global static const char delimiter = '-';

c_fn static int adapt(unsigned int delta, unsigned int numpoints, unsigned int firsttime) {
  unsigned int k = 0;
  delta = (firsttime) ? delta / damp : delta / 2;
  delta = delta + delta / numpoints;
  while (delta > ((base - tmin) * tmax) / 2) {
    delta = delta / (base - tmin);
    k = k + base;
  }
  return k + (((base - tmin + 1) * delta) / (delta + skew));
}

c_fn static inline int is_basic(unsigned int a) {
  return (a < 128) ? 1 : 0;
}

c_fn static inline int digit_decoded(const unsigned char a) {
  if (a >= 65 && a <= 90)
    return a - 65;
  if (a >= 97 && a <= 122)
    return a - 97;
  if (a >= 48 && a <= 57)
    return a - 48 + 26;
  return -1;
}

c_fn int ossl_punycode_decode(const char * pEncoded, const size_t enc_len, unsigned int * pDecoded, unsigned int * pout_length) {
  unsigned int n = initial_n;
  unsigned int i = 0;
  unsigned int bias = initial_bias;
  unsigned int processed_in = 0;
  unsigned int written_out = 0;
  unsigned int max_out = *pout_length;
  unsigned int basic_count = 0;
  unsigned int loop;
  if (enc_len >= (2147483647 * 2U + 1U))
    return 0;
  for (loop = 0; loop < (unsigned int)enc_len; loop++) {
    if (pEncoded[loop] == delimiter)
      basic_count = loop;
  }
  if (basic_count > 0) {
    if (basic_count > max_out)
      return 0;
    for (loop = 0; loop < basic_count; loop++) {
      if (is_basic(pEncoded[loop]) == 0)
        return 0;
      pDecoded[loop] = pEncoded[loop];
      written_out++;
    }
    processed_in = basic_count + 1;
  }
  for (loop = processed_in; loop < (unsigned int)enc_len; ) {
    unsigned int oldi = i;
    unsigned int w = 1;
    unsigned int k;
    unsigned int t;
    int digit;
    for (k = base; ; k += base) {
      if (loop >= enc_len)
        return 0;
      digit = digit_decoded(pEncoded[loop]);
      loop++;
      if (digit < 0)
        return 0;
      if ((unsigned int)digit > (maxint - i) / w)
        return 0;
      i = i + digit * w;
      t = (k <= bias) ? tmin : (k >= bias + tmax) ? tmax : k - bias;
      if ((unsigned int)digit < t)
        break;
      if (w > maxint / (base - t))
        return 0;
      w = w * (base - t);
    }
    bias = adapt(i - oldi, written_out + 1, (oldi == 0));
    if (i / (written_out + 1) > maxint - n)
      return 0;
    n = n + i / (written_out + 1);
    i %= (written_out + 1);
    if (written_out >= max_out)
      return 0;
    memmove(pDecoded + i + 1, pDecoded + i, (written_out - i) * (sizeof((*pDecoded))));
    pDecoded[i] = n;
    i++;
    written_out++;
  }
  *pout_length = written_out;
  return 1;
}

c_fn static int codepoint2utf8(unsigned char * out, unsigned long utf) {
  if (utf <= 127) {
    out[0] = (unsigned char)utf;
    out[1] = 0;
    return 1;
  } else
    if (utf <= 2047) {
      out[0] = (unsigned char)(((utf >> 6) & 31) | 192);
      out[1] = (unsigned char)(((utf >> 0) & 63) | 128);
      out[2] = 0;
      return 2;
    } else
      if (utf <= 65535) {
        out[0] = (unsigned char)(((utf >> 12) & 15) | 224);
        out[1] = (unsigned char)(((utf >> 6) & 63) | 128);
        out[2] = (unsigned char)(((utf >> 0) & 63) | 128);
        out[3] = 0;
        return 3;
      } else
        if (utf <= 1114111) {
          out[0] = (unsigned char)(((utf >> 18) & 7) | 240);
          out[1] = (unsigned char)(((utf >> 12) & 63) | 128);
          out[2] = (unsigned char)(((utf >> 6) & 63) | 128);
          out[3] = (unsigned char)(((utf >> 0) & 63) | 128);
          out[4] = 0;
          return 4;
        } else {
          out[0] = (unsigned char)239;
          out[1] = (unsigned char)191;
          out[2] = (unsigned char)189;
          out[3] = 0;
          return 0;
        }
}

c_fn int ossl_a2ulabel(const char * in, char * out, size_t outlen) {
  const char * inptr = in;
  int result = 1;
  unsigned int i;
  unsigned int buf[512];
  WPACKET pkt;
  if (!__builtin_expect(!!((out != ((void *)0)) != 0), 1))
    return -1;
  if (!WPACKET_init_static_len(&pkt, (unsigned char *)out, outlen, 0))
    return -1;
  while (1) {
    const char * tmpptr = strchr(inptr, '.');
    size_t delta = tmpptr != ((void *)0) ? (size_t)(tmpptr - inptr) : strlen(inptr);
    if (!(strncmp(inptr, "xn--", (sizeof(("xn--"))) - 1) == 0)) {
      if (!WPACKET_memcpy(&pkt, inptr, delta))
        result = 0;
    } else {
      unsigned int bufsize = 512;
      if (ossl_punycode_decode(inptr + 4, delta - 4, buf, &bufsize) <= 0) {
        result = -1;
        goto end;
      }
      for (i = 0; i < bufsize; i++) {
        unsigned char seed[6];
        size_t utfsize = codepoint2utf8(seed, buf[i]);
        if (utfsize == 0) {
          result = -1;
          goto end;
        }
        if (!WPACKET_memcpy(&pkt, seed, utfsize))
          result = 0;
      }
    }
    if (tmpptr == ((void *)0))
      break;
    if (!WPACKET_put_bytes__((&pkt), ('.'), 1))
      result = 0;
    inptr = tmpptr + 1;
  }
  if (!WPACKET_put_bytes__((&pkt), ('\x00'), 1))
    result = 0;
  end:
  WPACKET_cleanup(&pkt);
  return result;
}

c_tu_end sourceTU

end OpenSSL.Crypto.Punycode
