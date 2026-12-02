import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.DerWriter

open C99

c_tu_begin sourceTU "crypto/der_writer.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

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

c_typedef unsigned long BN_ULONG;

c_proto int BN_is_zero(const BIGNUM * a);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto int BN_bn2bin(const BIGNUM * a, unsigned char * to);

c_proto int BN_is_negative(const BIGNUM * b);

c_pp "__attribute__((unused))"
c_fn static inline size_t ossl_quic_vlint_encode_len(uint64_t v) {
  if (v < 64)
    return 1;
  if (v < 16384)
    return 2;
  if (v < 1073741824)
    return 4;
  if (v <= (((uint64_t)1 << 62) - 1))
    return 8;
  return 0;
}

c_proto void ossl_quic_vlint_encode_n(unsigned char * buf, uint64_t v, int n);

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
c_fn static inline int WPACKET_start_sub_packet_at_offset_len___int(WPACKET * pkt, size_t lenbytes, size_t offset) {
  WPACKET_SUB * sub;
  unsigned char * lenchars;
  if (!__builtin_expect(!!((pkt->subs != ((void *)0)) != 0), 1))
    return 0;
  if (lenbytes > 0 && pkt->endfirst)
    return 0;
  if ((sub = wpacket_sub_new(pkt)) == ((void *)0))
    return 0;
  sub->parent = pkt->subs;
  pkt->subs = sub;
  sub->pwritten = pkt->written + lenbytes + offset;
  sub->lenbytes = lenbytes;
  if (lenbytes == 0) {
    sub->packet_len = 0;
    return 1;
  }
  sub->packet_len = pkt->written;
  if (!WPACKET_allocate_bytes_int(pkt, lenbytes, &lenchars) || (offset > 0 && !WPACKET_allocate_bytes_int(pkt, offset, &lenchars)))
    return 0;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_start_sub_packet_len___int(WPACKET * pkt, size_t lenbytes) {
  return WPACKET_start_sub_packet_at_offset_len___int(pkt, lenbytes, 0);
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_start_sub_packet_int(WPACKET * pkt) {
  return WPACKET_start_sub_packet_len___int(pkt, 0);
}

c_pp "__attribute__((unused))"
c_fn static inline int put_quic_value(unsigned char * data, size_t value, size_t len) {
  if (data == ((void *)0))
    return 1;
  if (ossl_quic_vlint_encode_len(value) > len)
    return 0;
  ossl_quic_vlint_encode_n(data, value, (int)len);
  return 1;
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
c_fn static inline int wpacket_intern_close(WPACKET * pkt, WPACKET_SUB * sub, int doclose) {
  size_t packlen = pkt->written - sub->pwritten;
  if (packlen == 0 && (sub->flags & 1) != 0)
    return 0;
  if (packlen == 0 && sub->flags & 2) {
    if (!doclose)
      return 0;
    if ((pkt->curr - sub->lenbytes) == sub->packet_len) {
      pkt->written -= sub->lenbytes;
      pkt->curr -= sub->lenbytes;
    }
    sub->packet_len = 0;
    sub->lenbytes = 0;
  }
  if (sub->lenbytes > 0) {
    unsigned char * buf = (((pkt)->staticbuf != ((void *)0)) ? (pkt)->staticbuf : ((pkt)->buf != ((void *)0) ? (unsigned char *)(pkt)->buf->data : ((void *)0)));
    if (buf != ((void *)0)) {
      if ((sub->flags & 4) == 0) {
        if (!put_value(&buf[sub->packet_len], packlen, sub->lenbytes))
          return 0;
      } else {
        if (!put_quic_value(&buf[sub->packet_len], packlen, sub->lenbytes))
          return 0;
      }
    }
  } else
    if (pkt->endfirst && sub->parent != ((void *)0) && (packlen != 0 || (sub->flags & 2) == 0)) {
      size_t tmplen = packlen;
      size_t numlenbytes = 1;
      while ((tmplen = tmplen >> 8) > 0)
        numlenbytes++;
      if (!WPACKET_put_bytes___int(pkt, packlen, numlenbytes))
        return 0;
      if (packlen > 127) {
        numlenbytes |= 128;
        if (!WPACKET_put_bytes___int(pkt, numlenbytes, 1))
          return 0;
      }
    }
  if (doclose) {
    pkt->subs = sub->parent;
    wpacket_sub_free(pkt, sub);
  }
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_close_int(WPACKET * pkt) {
  if (pkt->subs == ((void *)0) || pkt->subs->parent == ((void *)0))
    return 0;
  return wpacket_intern_close(pkt, pkt->subs, 1);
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
c_fn static inline int WPACKET_set_flags_int(WPACKET * pkt, unsigned int flags) {
  if (!__builtin_expect(!!((pkt->subs != ((void *)0)) != 0), 1))
    return 0;
  pkt->subs->flags = (pkt->subs->flags & 8) | flags;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_get_total_written_int(WPACKET * pkt, size_t * written) {
  if (!__builtin_expect(!!((written != ((void *)0)) != 0), 1))
    return 0;
  *written = pkt->written;
  return 1;
}

c_fn static inline int WPACKET_set_flags(WPACKET * pkt, unsigned int flags) {
  return WPACKET_set_flags_int(pkt, flags);
}

c_fn static inline int WPACKET_close(WPACKET * pkt) {
  return WPACKET_close_int(pkt);
}

c_fn static inline int WPACKET_start_sub_packet(WPACKET * pkt) {
  return WPACKET_start_sub_packet_int(pkt);
}

c_fn static inline int WPACKET_allocate_bytes(WPACKET * pkt, size_t len, unsigned char * * allocbytes) {
  return WPACKET_allocate_bytes_int(pkt, len, allocbytes);
}

c_fn static inline int WPACKET_put_bytes__(WPACKET * pkt, uint64_t val, size_t bytes) {
  return WPACKET_put_bytes___int(pkt, val, bytes);
}

c_fn static inline int WPACKET_memcpy(WPACKET * pkt, const void * src, size_t len) {
  return WPACKET_memcpy_int(pkt, src, len);
}

c_fn static inline int WPACKET_get_total_written(WPACKET * pkt, size_t * written) {
  return WPACKET_get_total_written_int(pkt, written);
}

c_proto int ossl_DER_w_uint32(WPACKET * pkt, int tag, uint32_t v);

c_proto int ossl_DER_w_octet_string(WPACKET * pkt, int tag, const unsigned char * data, size_t data_n);

c_proto BN_ULONG * bn_get_words(const BIGNUM * a);

c_fn static int int_start_context(WPACKET * pkt, int tag) {
  if (tag < 0)
    return 1;
  if (!__builtin_expect(!!((tag <= 30) != 0), 1))
    return 0;
  return WPACKET_start_sub_packet(pkt);
}

c_fn static int int_end_context(WPACKET * pkt, int tag) {
  size_t size1;
  size_t size2;
  if (tag < 0)
    return 1;
  if (!__builtin_expect(!!((tag <= 30) != 0), 1))
    return 0;
  tag |= 32 | 128;
  return WPACKET_get_total_written(pkt, &size1) && WPACKET_close(pkt) && WPACKET_get_total_written(pkt, &size2) && (size1 == size2 || WPACKET_put_bytes__((pkt), (tag), 1));
}

c_fn int ossl_DER_w_precompiled(WPACKET * pkt, int tag, const unsigned char * precompiled, size_t precompiled_n) {
  return int_start_context(pkt, tag) && WPACKET_memcpy(pkt, precompiled, precompiled_n) && int_end_context(pkt, tag);
}

c_fn int ossl_DER_w_boolean(WPACKET * pkt, int tag, int b) {
  return int_start_context(pkt, tag) && WPACKET_start_sub_packet(pkt) && (!b || WPACKET_put_bytes__((pkt), (255), 1)) && !WPACKET_close(pkt) && !WPACKET_put_bytes__((pkt), (1), 1) && int_end_context(pkt, tag);
}

c_fn int ossl_DER_w_octet_string(WPACKET * pkt, int tag, const unsigned char * data, size_t data_n) {
  return int_start_context(pkt, tag) && WPACKET_start_sub_packet(pkt) && WPACKET_memcpy(pkt, data, data_n) && WPACKET_close(pkt) && WPACKET_put_bytes__((pkt), (4), 1) && int_end_context(pkt, tag);
}

c_fn int ossl_DER_w_octet_string_uint32(WPACKET * pkt, int tag, uint32_t value) {
  unsigned char tmp[4] = { 0, 0, 0, 0 };
  unsigned char * pbuf = tmp + ((sizeof((tmp))) - 1);
  while (value > 0) {
    *pbuf.- = (value & 255);
    value >>= 8;
  }
  return ossl_DER_w_octet_string(pkt, tag, tmp, (sizeof((tmp))));
}

c_fn static int int_der_w_integer(WPACKET * pkt, int tag, int (*put_bytes)(WPACKET *, const void *, unsigned int *), const void * v) {
  unsigned int top_byte = 0;
  return int_start_context(pkt, tag) && WPACKET_start_sub_packet(pkt) && put_bytes(pkt, v, &top_byte) && ((top_byte & 128) == 0 || WPACKET_put_bytes__((pkt), (0), 1)) && WPACKET_close(pkt) && WPACKET_put_bytes__((pkt), (2), 1) && int_end_context(pkt, tag);
}

c_fn static int int_put_bytes_uint32(WPACKET * pkt, const void * v, unsigned int * top_byte) {
  const uint32_t * value = v;
  uint32_t tmp = *value;
  size_t n = 0;
  while (tmp != 0) {
    n++;
    *top_byte = (tmp & 255);
    tmp >>= 8;
  }
  if (n == 0)
    n = 1;
  return WPACKET_put_bytes__(pkt, *value, n);
}

c_fn int ossl_DER_w_uint32(WPACKET * pkt, int tag, uint32_t v) {
  return int_der_w_integer(pkt, tag, int_put_bytes_uint32, &v);
}

c_fn static int int_put_bytes_bn(WPACKET * pkt, const void * v, unsigned int * top_byte) {
  unsigned char * p = ((void *)0);
  size_t n = ((BN_num_bits(v) + 7) / 8);
  *top_byte = ((bn_get_words(v)[(n - 1) / 8]) >> (8 * ((n - 1) % 8))) & 255;
  if (!WPACKET_allocate_bytes(pkt, n, &p))
    return 0;
  if (p != ((void *)0))
    BN_bn2bin(v, p);
  return 1;
}

c_fn int ossl_DER_w_bn(WPACKET * pkt, int tag, const BIGNUM * v) {
  if (v == ((void *)0) || BN_is_negative(v))
    return 0;
  if (BN_is_zero(v))
    return ossl_DER_w_uint32(pkt, tag, 0);
  return int_der_w_integer(pkt, tag, int_put_bytes_bn, v);
}

c_fn int ossl_DER_w_null(WPACKET * pkt, int tag) {
  return int_start_context(pkt, tag) && WPACKET_start_sub_packet(pkt) && WPACKET_close(pkt) && WPACKET_put_bytes__((pkt), (5), 1) && int_end_context(pkt, tag);
}

c_fn int ossl_DER_w_begin_sequence(WPACKET * pkt, int tag) {
  return int_start_context(pkt, tag) && WPACKET_start_sub_packet(pkt);
}

c_fn int ossl_DER_w_end_sequence(WPACKET * pkt, int tag) {
  size_t size1;
  size_t size2;
  return WPACKET_get_total_written(pkt, &size1) && WPACKET_close(pkt) && WPACKET_get_total_written(pkt, &size2) && (size1 == size2 ? WPACKET_set_flags(pkt, 2) : WPACKET_put_bytes__((pkt), (32 | 16), 1)) && int_end_context(pkt, tag);
}

c_tu_end sourceTU

end OpenSSL.Crypto.DerWriter
