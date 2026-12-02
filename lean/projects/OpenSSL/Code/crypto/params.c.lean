import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.Params

open C99

c_tu_begin sourceTU "crypto/params.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef long __time_t;

c_typedef __int32_t int32_t;

c_typedef __int64_t int64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_typedef __time_t time_t;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_proto size_t OPENSSL_strnlen(const char * str, size_t maxlen);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_native2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto BIGNUM * BN_signed_native2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto int BN_bn2nativepad(const BIGNUM * a, unsigned char * to, int tolen);

c_proto int BN_signed_bn2native(const BIGNUM * a, unsigned char * to, int tolen);

c_proto int BN_is_negative(const BIGNUM * b);

c_proto OSSL_PARAM * OSSL_PARAM_locate(OSSL_PARAM * p, const char * key);

c_proto const OSSL_PARAM * OSSL_PARAM_locate_const(const OSSL_PARAM * p, const char * key);

c_proto int OSSL_PARAM_get_int32(const OSSL_PARAM * p, int32_t * val);

c_proto int OSSL_PARAM_get_uint32(const OSSL_PARAM * p, uint32_t * val);

c_proto int OSSL_PARAM_get_int64(const OSSL_PARAM * p, int64_t * val);

c_proto int OSSL_PARAM_get_uint64(const OSSL_PARAM * p, uint64_t * val);

c_proto int OSSL_PARAM_set_int32(OSSL_PARAM * p, int32_t val);

c_proto int OSSL_PARAM_set_uint32(OSSL_PARAM * p, uint32_t val);

c_proto int OSSL_PARAM_set_int64(OSSL_PARAM * p, int64_t val);

c_proto int OSSL_PARAM_set_uint64(OSSL_PARAM * p, uint64_t val);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_proto int OSSL_PARAM_set_octet_string(OSSL_PARAM * p, const void * val, size_t len);

c_proto int OSSL_PARAM_set_octet_ptr(OSSL_PARAM * p, const void * val, size_t used_len);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ossl_param_get1_octet_string_from_param(const OSSL_PARAM * p, unsigned char * * out, size_t * out_len);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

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
c_fn static inline int WPACKET_init_null_int(WPACKET * pkt, size_t lenbytes) {
  pkt->staticbuf = ((void *)0);
  pkt->buf = ((void *)0);
  pkt->maxsize = maxmaxsize(lenbytes);
  pkt->endfirst = 0;
  return wpacket_intern_init_len(pkt, 0);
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
c_fn static inline int WPACKET_finish_int(WPACKET * pkt) {
  int ret;
  if (pkt->subs == ((void *)0) || pkt->subs->parent != ((void *)0))
    return 0;
  ret = wpacket_intern_close(pkt, pkt->subs, 1);
  if (ret) {
    wpacket_sub_free(pkt, pkt->subs);
    pkt->subs = ((void *)0);
  }
  return ret;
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
c_fn static inline int WPACKET_get_total_written_int(WPACKET * pkt, size_t * written) {
  if (!__builtin_expect(!!((written != ((void *)0)) != 0), 1))
    return 0;
  *written = pkt->written;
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

c_fn static inline int WPACKET_init_null(WPACKET * pkt, size_t lenbytes) {
  return WPACKET_init_null_int(pkt, lenbytes);
}

c_fn static inline int WPACKET_init_static_len(WPACKET * pkt, unsigned char * buf, size_t len, size_t lenbytes) {
  return WPACKET_init_static_len_int(pkt, buf, len, lenbytes);
}

c_fn static inline int WPACKET_finish(WPACKET * pkt) {
  return WPACKET_finish_int(pkt);
}

c_fn static inline int WPACKET_memcpy(WPACKET * pkt, const void * src, size_t len) {
  return WPACKET_memcpy_int(pkt, src, len);
}

c_fn static inline int WPACKET_get_total_written(WPACKET * pkt, size_t * written) {
  return WPACKET_get_total_written_int(pkt, written);
}

c_fn static inline void WPACKET_cleanup(WPACKET * pkt) {
  WPACKET_cleanup_int(pkt);
}

c_fn static unsigned int real_shift(void) {
  return (sizeof(double)) == 4 ? 24 : 53;
}

c_fn OSSL_PARAM * OSSL_PARAM_locate(OSSL_PARAM * p, const char * key) {
  if (__builtin_expect(!!(p != ((void *)0) && key != ((void *)0)), 1))
    for (; p->key != ((void *)0); p++)
      if (strcmp(key, p->key) == 0)
        return p;
  return ((void *)0);
}

c_fn const OSSL_PARAM * OSSL_PARAM_locate_const(const OSSL_PARAM * p, const char * key) {
  return OSSL_PARAM_locate((OSSL_PARAM *)p, key);
}

c_fn static OSSL_PARAM ossl_param_construct(const char * key, unsigned int data_type, void * data, size_t data_size) {
  OSSL_PARAM res;
  res.key = key;
  res.data_type = data_type;
  res.data = data;
  res.data_size = data_size;
  res.return_size = ((size_t)-1);
  return res;
}

c_fn int OSSL_PARAM_modified(const OSSL_PARAM * p) {
  return p != ((void *)0) && p->return_size != ((size_t)-1);
}

c_fn void OSSL_PARAM_set_all_unmodified(OSSL_PARAM * p) {
  if (p != ((void *)0))
    while (p->key != ((void *)0))
      p++->return_size = ((size_t)-1);
}

c_fn static int is_negative(const void * number, size_t s) {
  const unsigned char * n = number;
  const int ossl_is_little_endian = 1234 == 1234;
  return 128 & ((!ossl_is_little_endian) ? n[0] : n[s - 1]);
}

c_fn static int check_sign_bytes(const unsigned char * p, size_t n, unsigned char s) {
  size_t i;
  for (i = 0; i < n; i++)
    if (p[i] != s)
      return 0;
  return 1;
}

c_fn static int copy_integer(unsigned char * dest, size_t dest_len, const unsigned char * src, size_t src_len, unsigned char pad, int signed_int) {
  size_t n;
  const int ossl_is_little_endian = 1234 == 1234;
  if ((!ossl_is_little_endian)) {
    if (src_len < dest_len) {
      n = dest_len - src_len;
      memset(dest, pad, n);
      memcpy(dest + n, src, src_len);
    } else {
      n = src_len - dest_len;
      if (!check_sign_bytes(src, n, pad) || (signed_int && ((pad ^ src[n]) & 128) != 0)) {
        (ERR_new(), ERR_set_debug("crypto/params.c", 138, __func__), ERR_set_error)((15), (126), ((void *)0));
        return 0;
      }
      memcpy(dest, src + n, dest_len);
    }
  } else {
    if (src_len < dest_len) {
      n = dest_len - src_len;
      memset(dest + src_len, pad, n);
      memcpy(dest, src, src_len);
    } else {
      n = src_len - dest_len;
      if (!check_sign_bytes(src + dest_len, n, pad) || (signed_int && ((pad ^ src[dest_len - 1]) & 128) != 0)) {
        (ERR_new(), ERR_set_debug("crypto/params.c", 156, __func__), ERR_set_error)((15), (126), ((void *)0));
        return 0;
      }
      memcpy(dest, src, dest_len);
    }
  }
  return 1;
}

c_fn static int signed_from_signed(void * dest, size_t dest_len, const void * src, size_t src_len) {
  return copy_integer(dest, dest_len, src, src_len, is_negative(src, src_len) ? 255 : 0, 1);
}

c_fn static int signed_from_unsigned(void * dest, size_t dest_len, const void * src, size_t src_len) {
  return copy_integer(dest, dest_len, src, src_len, 0, 1);
}

c_fn static int unsigned_from_signed(void * dest, size_t dest_len, const void * src, size_t src_len) {
  if (is_negative(src, src_len)) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 185, __func__), ERR_set_error)((15), (125), ((void *)0));
    return 0;
  }
  return copy_integer(dest, dest_len, src, src_len, 0, 0);
}

c_fn static int unsigned_from_unsigned(void * dest, size_t dest_len, const void * src, size_t src_len) {
  return copy_integer(dest, dest_len, src, src_len, 0, 0);
}

c_fn static int general_get_int(const OSSL_PARAM * p, void * val, size_t val_size) {
  if (p->data == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 202, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (p->data_type == 1)
    return signed_from_signed(val, val_size, p->data, p->data_size);
  if (p->data_type == 2)
    return signed_from_unsigned(val, val_size, p->data, p->data_size);
  (ERR_new(), ERR_set_debug("crypto/params.c", 209, __func__), ERR_set_error)((15), (124), ((void *)0));
  return 0;
}

c_fn static int general_set_int(OSSL_PARAM * p, void * val, size_t val_size) {
  int r = 0;
  if (p->data == ((void *)0)) {
    p->return_size = val_size;
    return 1;
  }
  if (p->data_type == 1)
    r = signed_from_signed(p->data, p->data_size, val, val_size);
  else
    if (p->data_type == 2)
      r = unsigned_from_signed(p->data, p->data_size, val, val_size);
    else
      (ERR_new(), ERR_set_debug("crypto/params.c", 227, __func__), ERR_set_error)((15), (124), ((void *)0));
  p->return_size = r ? p->data_size : val_size;
  return r;
}

c_fn static int general_get_uint(const OSSL_PARAM * p, void * val, size_t val_size) {
  if (p->data == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 237, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (p->data_type == 1)
    return unsigned_from_signed(val, val_size, p->data, p->data_size);
  if (p->data_type == 2)
    return unsigned_from_unsigned(val, val_size, p->data, p->data_size);
  (ERR_new(), ERR_set_debug("crypto/params.c", 244, __func__), ERR_set_error)((15), (124), ((void *)0));
  return 0;
}

c_fn static int general_set_uint(OSSL_PARAM * p, void * val, size_t val_size) {
  int r = 0;
  if (p->data == ((void *)0)) {
    p->return_size = val_size;
    return 1;
  }
  if (p->data_type == 1)
    r = signed_from_unsigned(p->data, p->data_size, val, val_size);
  else
    if (p->data_type == 2)
      r = unsigned_from_unsigned(p->data, p->data_size, val, val_size);
    else
      (ERR_new(), ERR_set_debug("crypto/params.c", 262, __func__), ERR_set_error)((15), (124), ((void *)0));
  p->return_size = r ? p->data_size : val_size;
  return r;
}

c_fn int OSSL_PARAM_get_int(const OSSL_PARAM * p, int * val) {
  switch ((sizeof(int))) {
  case (sizeof(int32_t)):
    return OSSL_PARAM_get_int32(p, (int32_t *)val);
  case (sizeof(int64_t)):
    return OSSL_PARAM_get_int64(p, (int64_t *)val);
  }
  return general_get_int(p, val, (sizeof((*val))));
}

c_fn int OSSL_PARAM_set_int(OSSL_PARAM * p, int val) {
  switch ((sizeof(int))) {
  case (sizeof(int32_t)):
    return OSSL_PARAM_set_int32(p, (int32_t)val);
  case (sizeof(int64_t)):
    return OSSL_PARAM_set_int64(p, (int64_t)val);
  }
  return general_set_int(p, &val, (sizeof((val))));
}

c_fn OSSL_PARAM OSSL_PARAM_construct_int(const char * key, int * buf) {
  return ossl_param_construct(key, 1, buf, (sizeof(int)));
}

c_fn int OSSL_PARAM_get_uint(const OSSL_PARAM * p, unsigned int * val) {
  switch ((sizeof(unsigned int))) {
  case (sizeof(uint32_t)):
    return OSSL_PARAM_get_uint32(p, (uint32_t *)val);
  case (sizeof(uint64_t)):
    return OSSL_PARAM_get_uint64(p, (uint64_t *)val);
  }
  return general_get_uint(p, val, (sizeof((*val))));
}

c_fn int OSSL_PARAM_set_uint(OSSL_PARAM * p, unsigned int val) {
  switch ((sizeof(unsigned int))) {
  case (sizeof(uint32_t)):
    return OSSL_PARAM_set_uint32(p, (uint32_t)val);
  case (sizeof(uint64_t)):
    return OSSL_PARAM_set_uint64(p, (uint64_t)val);
  }
  return general_set_uint(p, &val, (sizeof((val))));
}

c_fn OSSL_PARAM OSSL_PARAM_construct_uint(const char * key, unsigned int * buf) {
  return ossl_param_construct(key, 2, buf, (sizeof(unsigned int)));
}

c_fn int OSSL_PARAM_get_long(const OSSL_PARAM * p, long * val) {
  switch ((sizeof(long))) {
  case (sizeof(int32_t)):
    return OSSL_PARAM_get_int32(p, (int32_t *)val);
  case (sizeof(int64_t)):
    return OSSL_PARAM_get_int64(p, (int64_t *)val);
  }
  return general_get_int(p, val, (sizeof((*val))));
}

c_fn int OSSL_PARAM_set_long(OSSL_PARAM * p, long val) {
  switch ((sizeof(long))) {
  case (sizeof(int32_t)):
    return OSSL_PARAM_set_int32(p, (int32_t)val);
  case (sizeof(int64_t)):
    return OSSL_PARAM_set_int64(p, (int64_t)val);
  }
  return general_set_int(p, &val, (sizeof((val))));
}

c_fn OSSL_PARAM OSSL_PARAM_construct_long(const char * key, long * buf) {
  return ossl_param_construct(key, 1, buf, (sizeof(long)));
}

c_fn int OSSL_PARAM_get_ulong(const OSSL_PARAM * p, unsigned long * val) {
  switch ((sizeof(unsigned long))) {
  case (sizeof(uint32_t)):
    return OSSL_PARAM_get_uint32(p, (uint32_t *)val);
  case (sizeof(uint64_t)):
    return OSSL_PARAM_get_uint64(p, (uint64_t *)val);
  }
  return general_get_uint(p, val, (sizeof((*val))));
}

c_fn int OSSL_PARAM_set_ulong(OSSL_PARAM * p, unsigned long val) {
  switch ((sizeof(unsigned long))) {
  case (sizeof(uint32_t)):
    return OSSL_PARAM_set_uint32(p, (uint32_t)val);
  case (sizeof(uint64_t)):
    return OSSL_PARAM_set_uint64(p, (uint64_t)val);
  }
  return general_set_uint(p, &val, (sizeof((val))));
}

c_fn OSSL_PARAM OSSL_PARAM_construct_ulong(const char * key, unsigned long * buf) {
  return ossl_param_construct(key, 2, buf, (sizeof(unsigned long)));
}

c_fn int OSSL_PARAM_get_int32(const OSSL_PARAM * p, int32_t * val) {
  if (val == ((void *)0) || p == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 396, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (p->data == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 401, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (p->data_type == 1) {
    int64_t i64;
    switch (p->data_size) {
    case (sizeof(int32_t)):
      *val = *(const int32_t *)p->data;
    return 1;
    case (sizeof(int64_t)):
      i64 = *(const int64_t *)p->data;
    if (i64 >= (-2147483647 - 1) && i64 <= (2147483647)) {
      *val = (int32_t)i64;
      return 1;
    }
    (ERR_new(), ERR_set_debug("crypto/params.c", 419, __func__), ERR_set_error)((15), (126), ((void *)0));
    return 0;
    }
    return general_get_int(p, val, (sizeof((*val))));
  } else
    if (p->data_type == 2) {
      uint32_t u32;
      uint64_t u64;
      switch (p->data_size) {
      case (sizeof(uint32_t)):
        u32 = *(const uint32_t *)p->data;
      if (u32 <= (2147483647)) {
        *val = (int32_t)u32;
        return 1;
      }
      (ERR_new(), ERR_set_debug("crypto/params.c", 437, __func__), ERR_set_error)((15), (126), ((void *)0));
      return 0;
      case (sizeof(uint64_t)):
        u64 = *(const uint64_t *)p->data;
      if (u64 <= (2147483647)) {
        *val = (int32_t)u64;
        return 1;
      }
      (ERR_new(), ERR_set_debug("crypto/params.c", 445, __func__), ERR_set_error)((15), (126), ((void *)0));
      return 0;
      }
      return general_get_int(p, val, (sizeof((*val))));
    } else
      if (p->data_type == 3) {
        double d;
        switch (p->data_size) {
        case (sizeof(double)):
          d = *(const double *)p->data;
        if (d >= (-2147483647 - 1) && d <= (2147483647) && d == (int32_t)d) {
          *val = (int32_t)d;
          return 1;
        }
        (ERR_new(), ERR_set_debug("crypto/params.c", 462, __func__), ERR_set_error)((15), (126), ((void *)0));
        return 0;
        }
        (ERR_new(), ERR_set_debug("crypto/params.c", 465, __func__), ERR_set_error)((15), (130), ((void *)0));
        return 0;
      }
  (ERR_new(), ERR_set_debug("crypto/params.c", 469, __func__), ERR_set_error)((15), (129), ((void *)0));
  return 0;
}

c_fn int OSSL_PARAM_set_int32(OSSL_PARAM * p, int32_t val) {
  if (p == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 476, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  p->return_size = 0;
  if (p->data_type == 1) {
    p->return_size = (sizeof(int32_t));
    if (p->data == ((void *)0))
      return 1;
    switch (p->data_size) {
    case (sizeof(int32_t)):
      *(int32_t *)p->data = val;
    return 1;
    case (sizeof(int64_t)):
      p->return_size = (sizeof(int64_t));
    *(int64_t *)p->data = (int64_t)val;
    return 1;
    }
    return general_set_int(p, &val, (sizeof((val))));
  } else
    if (p->data_type == 2 && val >= 0) {
      p->return_size = (sizeof(uint32_t));
      if (p->data == ((void *)0))
        return 1;
      switch (p->data_size) {
      case (sizeof(uint32_t)):
        *(uint32_t *)p->data = (uint32_t)val;
      return 1;
      case (sizeof(uint64_t)):
        p->return_size = (sizeof(uint64_t));
      *(uint64_t *)p->data = (uint64_t)val;
      return 1;
      }
      return general_set_int(p, &val, (sizeof((val))));
    } else
      if (p->data_type == 3) {
        uint32_t u32;
        unsigned int shift;
        p->return_size = (sizeof(double));
        if (p->data == ((void *)0))
          return 1;
        switch (p->data_size) {
        case (sizeof(double)):
          shift = real_shift();
        if (shift < 8 * (sizeof((val))) - 1) {
          u32 = val < 0 ? -val : val;
          if ((u32 >> shift) != 0) {
            (ERR_new(), ERR_set_debug("crypto/params.c", 526, __func__), ERR_set_error)((15), (123), ((void *)0));
            return 0;
          }
        }
        *(double *)p->data = (double)val;
        return 1;
        }
        (ERR_new(), ERR_set_debug("crypto/params.c", 533, __func__), ERR_set_error)((15), (130), ((void *)0));
        return 0;
      }
  (ERR_new(), ERR_set_debug("crypto/params.c", 537, __func__), ERR_set_error)((15), (129), ((void *)0));
  return 0;
}

c_fn OSSL_PARAM OSSL_PARAM_construct_int32(const char * key, int32_t * buf) {
  return ossl_param_construct(key, 1, buf, (sizeof(int32_t)));
}

c_fn int OSSL_PARAM_get_uint32(const OSSL_PARAM * p, uint32_t * val) {
  if (val == ((void *)0) || p == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 550, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (p->data == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 555, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (p->data_type == 2) {
    uint64_t u64;
    switch (p->data_size) {
    case (sizeof(uint32_t)):
      *val = *(const uint32_t *)p->data;
    return 1;
    case (sizeof(uint64_t)):
      u64 = *(const uint64_t *)p->data;
    if (u64 <= (4294967295U)) {
      *val = (uint32_t)u64;
      return 1;
    }
    (ERR_new(), ERR_set_debug("crypto/params.c", 573, __func__), ERR_set_error)((15), (126), ((void *)0));
    return 0;
    }
    return general_get_uint(p, val, (sizeof((*val))));
  } else
    if (p->data_type == 1) {
      int32_t i32;
      int64_t i64;
      switch (p->data_size) {
      case (sizeof(int32_t)):
        i32 = *(const int32_t *)p->data;
      if (i32 >= 0) {
        *val = i32;
        return 1;
      }
      (ERR_new(), ERR_set_debug("crypto/params.c", 590, __func__), ERR_set_error)((15), (125), ((void *)0));
      return 0;
      case (sizeof(int64_t)):
        i64 = *(const int64_t *)p->data;
      if (i64 >= 0 && i64 <= (4294967295U)) {
        *val = (uint32_t)i64;
        return 1;
      }
      if (i64 < 0)
        (ERR_new(), ERR_set_debug("crypto/params.c", 599, __func__), ERR_set_error)((15), (125), ((void *)0));
      else
        (ERR_new(), ERR_set_debug("crypto/params.c", 601, __func__), ERR_set_error)((15), (126), ((void *)0));
      return 0;
      }
      return general_get_uint(p, val, (sizeof((*val))));
    } else
      if (p->data_type == 3) {
        double d;
        switch (p->data_size) {
        case (sizeof(double)):
          d = *(const double *)p->data;
        if (d >= 0 && d <= (4294967295U) && d == (uint32_t)d) {
          *val = (uint32_t)d;
          return 1;
        }
        (ERR_new(), ERR_set_debug("crypto/params.c", 617, __func__), ERR_set_error)((15), (123), ((void *)0));
        return 0;
        }
        (ERR_new(), ERR_set_debug("crypto/params.c", 620, __func__), ERR_set_error)((15), (130), ((void *)0));
        return 0;
      }
  (ERR_new(), ERR_set_debug("crypto/params.c", 624, __func__), ERR_set_error)((15), (129), ((void *)0));
  return 0;
}

c_fn int OSSL_PARAM_set_uint32(OSSL_PARAM * p, uint32_t val) {
  if (p == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 631, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  p->return_size = 0;
  if (p->data_type == 2) {
    p->return_size = (sizeof(uint32_t));
    if (p->data == ((void *)0))
      return 1;
    switch (p->data_size) {
    case (sizeof(uint32_t)):
      *(uint32_t *)p->data = val;
    return 1;
    case (sizeof(uint64_t)):
      p->return_size = (sizeof(uint64_t));
    *(uint64_t *)p->data = val;
    return 1;
    }
    return general_set_uint(p, &val, (sizeof((val))));
  } else
    if (p->data_type == 1) {
      p->return_size = (sizeof(int32_t));
      if (p->data == ((void *)0))
        return 1;
      switch (p->data_size) {
      case (sizeof(int32_t)):
        if (val <= (2147483647)) {
          *(int32_t *)p->data = (int32_t)val;
          return 1;
        }
      (ERR_new(), ERR_set_debug("crypto/params.c", 663, __func__), ERR_set_error)((15), (126), ((void *)0));
      return 0;
      case (sizeof(int64_t)):
        p->return_size = (sizeof(int64_t));
      *(int64_t *)p->data = (int64_t)val;
      return 1;
      }
      return general_set_uint(p, &val, (sizeof((val))));
    } else
      if (p->data_type == 3) {
        unsigned int shift;
        if (p->data == ((void *)0)) {
          p->return_size = (sizeof(double));
          return 1;
        }
        switch (p->data_size) {
        case (sizeof(double)):
          shift = real_shift();
        if (shift < 8 * (sizeof((val))) && (val >> shift) != 0) {
          (ERR_new(), ERR_set_debug("crypto/params.c", 684, __func__), ERR_set_error)((15), (123), ((void *)0));
          return 0;
        }
        *(double *)p->data = (double)val;
        p->return_size = (sizeof(double));
        return 1;
        }
        (ERR_new(), ERR_set_debug("crypto/params.c", 691, __func__), ERR_set_error)((15), (130), ((void *)0));
        return 0;
      }
  (ERR_new(), ERR_set_debug("crypto/params.c", 695, __func__), ERR_set_error)((15), (129), ((void *)0));
  return 0;
}

c_fn OSSL_PARAM OSSL_PARAM_construct_uint32(const char * key, uint32_t * buf) {
  return ossl_param_construct(key, 2, buf, (sizeof(uint32_t)));
}

c_fn int OSSL_PARAM_get_int64(const OSSL_PARAM * p, int64_t * val) {
  if (val == ((void *)0) || p == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 708, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (p->data == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 713, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (p->data_type == 1) {
    switch (p->data_size) {
    case (sizeof(int32_t)):
      *val = *(const int32_t *)p->data;
    return 1;
    case (sizeof(int64_t)):
      *val = *(const int64_t *)p->data;
    return 1;
    }
    return general_get_int(p, val, (sizeof((*val))));
  } else
    if (p->data_type == 2) {
      uint64_t u64;
      switch (p->data_size) {
      case (sizeof(uint32_t)):
        *val = *(const uint32_t *)p->data;
      return 1;
      case (sizeof(uint64_t)):
        u64 = *(const uint64_t *)p->data;
      if (u64 <= (9223372036854775807L)) {
        *val = (int64_t)u64;
        return 1;
      }
      (ERR_new(), ERR_set_debug("crypto/params.c", 743, __func__), ERR_set_error)((15), (126), ((void *)0));
      return 0;
      }
      return general_get_int(p, val, (sizeof((*val))));
    } else
      if (p->data_type == 3) {
        double d;
        switch (p->data_size) {
        case (sizeof(double)):
          d = *(const double *)p->data;
        if (d >= (-9223372036854775807L - 1) && d < (double)((9223372036854775807L) - 65535) + __c_flt "65536.0" && d == (int64_t)d) {
          *val = (int64_t)d;
          return 1;
        }
        (ERR_new(), ERR_set_debug("crypto/params.c", 766, __func__), ERR_set_error)((15), (123), ((void *)0));
        return 0;
        }
        (ERR_new(), ERR_set_debug("crypto/params.c", 769, __func__), ERR_set_error)((15), (130), ((void *)0));
        return 0;
      }
  (ERR_new(), ERR_set_debug("crypto/params.c", 773, __func__), ERR_set_error)((15), (129), ((void *)0));
  return 0;
}

c_fn int OSSL_PARAM_set_int64(OSSL_PARAM * p, int64_t val) {
  if (p == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 780, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  p->return_size = 0;
  if (p->data_type == 1) {
    if (p->data == ((void *)0)) {
      p->return_size = (sizeof(int64_t));
      return 1;
    }
    switch (p->data_size) {
    case (sizeof(int32_t)):
      if (val >= (-2147483647 - 1) && val <= (2147483647)) {
        p->return_size = (sizeof(int32_t));
        *(int32_t *)p->data = (int32_t)val;
        return 1;
      }
    (ERR_new(), ERR_set_debug("crypto/params.c", 797, __func__), ERR_set_error)((15), (126), ((void *)0));
    return 0;
    case (sizeof(int64_t)):
      p->return_size = (sizeof(int64_t));
    *(int64_t *)p->data = val;
    return 1;
    }
    return general_set_int(p, &val, (sizeof((val))));
  } else
    if (p->data_type == 2 && val >= 0) {
      if (p->data == ((void *)0)) {
        p->return_size = (sizeof(uint64_t));
        return 1;
      }
      switch (p->data_size) {
      case (sizeof(uint32_t)):
        if (val <= (4294967295U)) {
          p->return_size = (sizeof(uint32_t));
          *(uint32_t *)p->data = (uint32_t)val;
          return 1;
        }
      (ERR_new(), ERR_set_debug("crypto/params.c", 819, __func__), ERR_set_error)((15), (126), ((void *)0));
      return 0;
      case (sizeof(uint64_t)):
        p->return_size = (sizeof(uint64_t));
      *(uint64_t *)p->data = (uint64_t)val;
      return 1;
      }
      return general_set_int(p, &val, (sizeof((val))));
    } else
      if (p->data_type == 3) {
        uint64_t u64;
        if (p->data == ((void *)0)) {
          p->return_size = (sizeof(double));
          return 1;
        }
        switch (p->data_size) {
        case (sizeof(double)):
          u64 = val < 0 ? -val : val;
        if ((u64 >> real_shift()) == 0) {
          p->return_size = (sizeof(double));
          *(double *)p->data = (double)val;
          return 1;
        }
        (ERR_new(), ERR_set_debug("crypto/params.c", 844, __func__), ERR_set_error)((15), (123), ((void *)0));
        return 0;
        }
        (ERR_new(), ERR_set_debug("crypto/params.c", 847, __func__), ERR_set_error)((15), (130), ((void *)0));
        return 0;
      }
  (ERR_new(), ERR_set_debug("crypto/params.c", 851, __func__), ERR_set_error)((15), (129), ((void *)0));
  return 0;
}

c_fn OSSL_PARAM OSSL_PARAM_construct_int64(const char * key, int64_t * buf) {
  return ossl_param_construct(key, 1, buf, (sizeof(int64_t)));
}

c_fn int OSSL_PARAM_get_uint64(const OSSL_PARAM * p, uint64_t * val) {
  if (val == ((void *)0) || p == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 863, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (p->data == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 868, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (__builtin_expect(!!(p->data_type == 2), 1)) {
    switch (p->data_size) {
    case (sizeof(uint32_t)):
      *val = *(const uint32_t *)p->data;
    return 1;
    case (sizeof(uint64_t)):
      *val = *(const uint64_t *)p->data;
    return 1;
    }
    return general_get_uint(p, val, (sizeof((*val))));
  } else
    if (p->data_type == 1) {
      int32_t i32;
      int64_t i64;
      switch (p->data_size) {
      case (sizeof(int32_t)):
        i32 = *(const int32_t *)p->data;
      if (i32 >= 0) {
        *val = (uint64_t)i32;
        return 1;
      }
      (ERR_new(), ERR_set_debug("crypto/params.c", 896, __func__), ERR_set_error)((15), (125), ((void *)0));
      return 0;
      case (sizeof(int64_t)):
        i64 = *(const int64_t *)p->data;
      if (i64 >= 0) {
        *val = (uint64_t)i64;
        return 1;
      }
      (ERR_new(), ERR_set_debug("crypto/params.c", 904, __func__), ERR_set_error)((15), (125), ((void *)0));
      return 0;
      }
      return general_get_uint(p, val, (sizeof((*val))));
    } else
      if (p->data_type == 3) {
        double d;
        switch (p->data_size) {
        case (sizeof(double)):
          d = *(const double *)p->data;
        if (d >= 0 && d < (double)((18446744073709551615UL) - 65535) + __c_flt "65536.0" && d == (uint64_t)d) {
          *val = (uint64_t)d;
          return 1;
        }
        (ERR_new(), ERR_set_debug("crypto/params.c", 927, __func__), ERR_set_error)((15), (123), ((void *)0));
        return 0;
        }
        (ERR_new(), ERR_set_debug("crypto/params.c", 930, __func__), ERR_set_error)((15), (130), ((void *)0));
        return 0;
      }
  (ERR_new(), ERR_set_debug("crypto/params.c", 934, __func__), ERR_set_error)((15), (129), ((void *)0));
  return 0;
}

c_fn int OSSL_PARAM_set_uint64(OSSL_PARAM * p, uint64_t val) {
  if (p == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 941, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  p->return_size = 0;
  if (p->data_type == 2) {
    if (p->data == ((void *)0)) {
      p->return_size = (sizeof(uint64_t));
      return 1;
    }
    switch (p->data_size) {
    case (sizeof(uint32_t)):
      if (val <= (4294967295U)) {
        p->return_size = (sizeof(uint32_t));
        *(uint32_t *)p->data = (uint32_t)val;
        return 1;
      }
    (ERR_new(), ERR_set_debug("crypto/params.c", 959, __func__), ERR_set_error)((15), (126), ((void *)0));
    return 0;
    case (sizeof(uint64_t)):
      p->return_size = (sizeof(uint64_t));
    *(uint64_t *)p->data = val;
    return 1;
    }
    return general_set_uint(p, &val, (sizeof((val))));
  } else
    if (p->data_type == 1) {
      if (p->data == ((void *)0)) {
        p->return_size = (sizeof(int64_t));
        return 1;
      }
      switch (p->data_size) {
      case (sizeof(int32_t)):
        if (val <= (2147483647)) {
          p->return_size = (sizeof(int32_t));
          *(int32_t *)p->data = (int32_t)val;
          return 1;
        }
      (ERR_new(), ERR_set_debug("crypto/params.c", 981, __func__), ERR_set_error)((15), (126), ((void *)0));
      return 0;
      case (sizeof(int64_t)):
        if (val <= (9223372036854775807L)) {
          p->return_size = (sizeof(int64_t));
          *(int64_t *)p->data = (int64_t)val;
          return 1;
        }
      (ERR_new(), ERR_set_debug("crypto/params.c", 989, __func__), ERR_set_error)((15), (126), ((void *)0));
      return 0;
      }
      return general_set_uint(p, &val, (sizeof((val))));
    } else
      if (p->data_type == 3) {
        switch (p->data_size) {
        case (sizeof(double)):
          if ((val >> real_shift()) == 0) {
            p->return_size = (sizeof(double));
            *(double *)p->data = (double)val;
            return 1;
          }
        (ERR_new(), ERR_set_debug("crypto/params.c", 1003, __func__), ERR_set_error)((15), (123), ((void *)0));
        return 0;
        }
        (ERR_new(), ERR_set_debug("crypto/params.c", 1006, __func__), ERR_set_error)((15), (130), ((void *)0));
        return 0;
      }
  (ERR_new(), ERR_set_debug("crypto/params.c", 1010, __func__), ERR_set_error)((15), (129), ((void *)0));
  return 0;
}

c_fn OSSL_PARAM OSSL_PARAM_construct_uint64(const char * key, uint64_t * buf) {
  return ossl_param_construct(key, 2, buf, (sizeof(uint64_t)));
}

c_fn int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val) {
  switch ((sizeof(size_t))) {
  case (sizeof(uint32_t)):
    return OSSL_PARAM_get_uint32(p, (uint32_t *)val);
  case (sizeof(uint64_t)):
    return OSSL_PARAM_get_uint64(p, (uint64_t *)val);
  }
  return general_get_uint(p, val, (sizeof((*val))));
}

c_fn int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val) {
  switch ((sizeof(size_t))) {
  case (sizeof(uint32_t)):
    return OSSL_PARAM_set_uint32(p, (uint32_t)val);
  case (sizeof(uint64_t)):
    return OSSL_PARAM_set_uint64(p, (uint64_t)val);
  }
  return general_set_uint(p, &val, (sizeof((val))));
}

c_fn OSSL_PARAM OSSL_PARAM_construct_size_t(const char * key, size_t * buf) {
  return ossl_param_construct(key, 2, buf, (sizeof(size_t)));
}

c_fn int OSSL_PARAM_get_time_t(const OSSL_PARAM * p, time_t * val) {
  switch ((sizeof(time_t))) {
  case (sizeof(int32_t)):
    return OSSL_PARAM_get_int32(p, (int32_t *)val);
  case (sizeof(int64_t)):
    return OSSL_PARAM_get_int64(p, (int64_t *)val);
  }
  return general_get_int(p, val, (sizeof((*val))));
}

c_fn int OSSL_PARAM_set_time_t(OSSL_PARAM * p, time_t val) {
  switch ((sizeof(time_t))) {
  case (sizeof(int32_t)):
    return OSSL_PARAM_set_int32(p, (int32_t)val);
  case (sizeof(int64_t)):
    return OSSL_PARAM_set_int64(p, (int64_t)val);
  }
  return general_set_int(p, &val, (sizeof((val))));
}

c_fn OSSL_PARAM OSSL_PARAM_construct_time_t(const char * key, time_t * buf) {
  return ossl_param_construct(key, 1, buf, (sizeof(time_t)));
}

c_fn int OSSL_PARAM_get_BN(const OSSL_PARAM * p, BIGNUM * * val) {
  BIGNUM * b = ((void *)0);
  if (val == ((void *)0) || p == ((void *)0) || p->data == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 1088, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  switch (p->data_type) {
  case 2:
    b = BN_native2bn(p->data, (int)p->data_size, *val);
  break;
  case 1:
    b = BN_signed_native2bn(p->data, (int)p->data_size, *val);
  break;
  default:
    (ERR_new(), ERR_set_debug("crypto/params.c", 1100, __func__), ERR_set_error)((15), (129), ((void *)0));
  break;
  }
  if (b == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 1105, __func__), ERR_set_error)((15), ((3 | (2 << 18L))), ((void *)0));
    return 0;
  }
  *val = b;
  return 1;
}

c_fn int OSSL_PARAM_set_BN(OSSL_PARAM * p, const BIGNUM * val) {
  size_t bytes;
  if (p == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 1118, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  p->return_size = 0;
  if (val == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 1123, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (p->data_type == 2 && BN_is_negative(val)) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 1127, __func__), ERR_set_error)((15), (129), ((void *)0));
    return 0;
  }
  bytes = (size_t)((BN_num_bits(val) + 7) / 8);
  if (p->data_type == 1)
    bytes++;
  if (bytes == 0)
    bytes++;
  if (p->data == ((void *)0)) {
    p->return_size = bytes;
    return 1;
  }
  if (p->data_size >= bytes) {
    switch (p->data_type) {
    case 2:
      if (BN_bn2nativepad(val, p->data, (int)p->data_size) < 0) {
        (ERR_new(), ERR_set_debug("crypto/params.c", 1148, __func__), ERR_set_error)((15), (127), ((void *)0));
        return 0;
      }
    break;
    case 1:
      if (BN_signed_bn2native(val, p->data, (int)p->data_size) < 0) {
        (ERR_new(), ERR_set_debug("crypto/params.c", 1154, __func__), ERR_set_error)((15), (127), ((void *)0));
        return 0;
      }
    break;
    default:
      (ERR_new(), ERR_set_debug("crypto/params.c", 1159, __func__), ERR_set_error)((15), (129), ((void *)0));
    return 0;
    }
    p->return_size = p->data_size;
    return 1;
  }
  p->return_size = bytes;
  (ERR_new(), ERR_set_debug("crypto/params.c", 1166, __func__), ERR_set_error)((15), (116), ((void *)0));
  return 0;
}

c_fn OSSL_PARAM OSSL_PARAM_construct_BN(const char * key, unsigned char * buf, size_t bsize) {
  return ossl_param_construct(key, 2, buf, bsize);
}

c_fn int OSSL_PARAM_get_double(const OSSL_PARAM * p, double * val) {
  int64_t i64;
  uint64_t u64;
  if (val == ((void *)0) || p == ((void *)0) || p->data == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 1184, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (p->data_type == 3) {
    switch (p->data_size) {
    case (sizeof(double)):
      *val = *(const double *)p->data;
    return 1;
    }
    (ERR_new(), ERR_set_debug("crypto/params.c", 1194, __func__), ERR_set_error)((15), (130), ((void *)0));
    return 0;
  } else
    if (p->data_type == 2) {
      switch (p->data_size) {
      case (sizeof(uint32_t)):
        *val = *(const uint32_t *)p->data;
      return 1;
      case (sizeof(uint64_t)):
        u64 = *(const uint64_t *)p->data;
      if ((u64 >> real_shift()) == 0) {
        *val = (double)u64;
        return 1;
      }
      (ERR_new(), ERR_set_debug("crypto/params.c", 1207, __func__), ERR_set_error)((15), (123), ((void *)0));
      return 0;
      }
    } else
      if (p->data_type == 1) {
        switch (p->data_size) {
        case (sizeof(int32_t)):
          *val = *(const int32_t *)p->data;
        return 1;
        case (sizeof(int64_t)):
          i64 = *(const int64_t *)p->data;
        u64 = i64 < 0 ? -i64 : i64;
        if ((u64 >> real_shift()) == 0) {
          *val = __c_flt "0.0" + i64;
          return 1;
        }
        (ERR_new(), ERR_set_debug("crypto/params.c", 1222, __func__), ERR_set_error)((15), (123), ((void *)0));
        return 0;
        }
      }
  (ERR_new(), ERR_set_debug("crypto/params.c", 1226, __func__), ERR_set_error)((15), (129), ((void *)0));
  return 0;
}

c_fn int OSSL_PARAM_set_double(OSSL_PARAM * p, double val) {
  const double d_pow_31 = ((double)(((uint32_t)1) << 31));
  const double d_pow_32 = __c_flt "2.0" * ((double)(((uint32_t)1) << 31));
  const double d_pow_63 = __c_flt "2.0" * ((double)(((uint32_t)1) << 31)) * ((double)(((uint32_t)1) << 31));
  const double d_pow_64 = __c_flt "4.0" * ((double)(((uint32_t)1) << 31)) * ((double)(((uint32_t)1) << 31));
  if (p == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 1239, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  p->return_size = 0;
  if (p->data_type == 3) {
    if (p->data == ((void *)0)) {
      p->return_size = (sizeof(double));
      return 1;
    }
    switch (p->data_size) {
    case (sizeof(double)):
      p->return_size = (sizeof(double));
    *(double *)p->data = val;
    return 1;
    }
    (ERR_new(), ERR_set_debug("crypto/params.c", 1255, __func__), ERR_set_error)((15), (130), ((void *)0));
    return 0;
  } else
    if (p->data_type == 2) {
      if (p->data == ((void *)0)) {
        p->return_size = (sizeof(double));
        return 1;
      }
      if (val != (uint64_t)val) {
        (ERR_new(), ERR_set_debug("crypto/params.c", 1267, __func__), ERR_set_error)((15), (123), ((void *)0));
        return 0;
      }
      switch (p->data_size) {
      case (sizeof(uint32_t)):
        if (val >= 0 && val < d_pow_32) {
          p->return_size = (sizeof(uint32_t));
          *(uint32_t *)p->data = (uint32_t)val;
          return 1;
        }
      (ERR_new(), ERR_set_debug("crypto/params.c", 1277, __func__), ERR_set_error)((15), (126), ((void *)0));
      return 0;
      case (sizeof(uint64_t)):
        if (val >= 0 && val < d_pow_64) {
          p->return_size = (sizeof(uint64_t));
          *(uint64_t *)p->data = (uint64_t)val;
          return 1;
        }
      (ERR_new(), ERR_set_debug("crypto/params.c", 1285, __func__), ERR_set_error)((15), (126), ((void *)0));
      return 0;
      }
    } else
      if (p->data_type == 1) {
        if (p->data == ((void *)0)) {
          p->return_size = (sizeof(double));
          return 1;
        }
        if (val != (int64_t)val) {
          (ERR_new(), ERR_set_debug("crypto/params.c", 1298, __func__), ERR_set_error)((15), (123), ((void *)0));
          return 0;
        }
        switch (p->data_size) {
        case (sizeof(int32_t)):
          if (val >= -d_pow_31 && val < d_pow_31) {
            p->return_size = (sizeof(int32_t));
            *(int32_t *)p->data = (int32_t)val;
            return 1;
          }
        (ERR_new(), ERR_set_debug("crypto/params.c", 1308, __func__), ERR_set_error)((15), (126), ((void *)0));
        return 0;
        case (sizeof(int64_t)):
          if (val >= -d_pow_63 && val < d_pow_63) {
            p->return_size = (sizeof(int64_t));
            *(int64_t *)p->data = (int64_t)val;
            return 1;
          }
        (ERR_new(), ERR_set_debug("crypto/params.c", 1316, __func__), ERR_set_error)((15), (126), ((void *)0));
        return 0;
        }
      }
  (ERR_new(), ERR_set_debug("crypto/params.c", 1320, __func__), ERR_set_error)((15), (129), ((void *)0));
  return 0;
}

c_fn OSSL_PARAM OSSL_PARAM_construct_double(const char * key, double * buf) {
  return ossl_param_construct(key, 3, buf, (sizeof(double)));
}

c_fn static int get_string_internal(const OSSL_PARAM * p, void * * val, size_t * max_len, size_t * used_len, unsigned int type) {
  size_t sz;
  size_t alloc_sz;
  if ((val == ((void *)0) && used_len == ((void *)0)) || p == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 1337, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (p->data_type != type) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 1341, __func__), ERR_set_error)((15), (129), ((void *)0));
    return 0;
  }
  sz = p->data_size;
  alloc_sz = sz + (type == 4 || sz == 0);
  if (used_len != ((void *)0))
    *used_len = sz;
  if (p->data == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 1356, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (val == ((void *)0))
    return 1;
  if (*val == ((void *)0)) {
    char *const q = CRYPTO_malloc(alloc_sz, "crypto/params.c", 1364);
    if (q == ((void *)0))
      return 0;
    *val = q;
    *max_len = alloc_sz;
  }
  if (*max_len < sz) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 1373, __func__), ERR_set_error)((15), (116), ((void *)0));
    return 0;
  }
  memcpy(*val, p->data, sz);
  return 1;
}

c_fn int OSSL_PARAM_get_utf8_string(const OSSL_PARAM * p, char * * val, size_t max_len) {
  int ret = get_string_internal(p, (void * *)val, &max_len, ((void *)0), 4);
  size_t data_length = p->data_size;
  if (ret == 0)
    return 0;
  if (data_length >= max_len)
    data_length = OPENSSL_strnlen(p->data, data_length);
  if (data_length >= max_len) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 1403, __func__), ERR_set_error)((15), (128), ((void *)0));
    return 0;
  }
  (*val)[data_length] = '\x00';
  return ret;
}

c_fn int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len) {
  return get_string_internal(p, val, &max_len, used_len, 5);
}

c_fn static int set_string_internal(OSSL_PARAM * p, const void * val, size_t len, unsigned int type) {
  if (p->data_type != type) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 1422, __func__), ERR_set_error)((15), (129), ((void *)0));
    return 0;
  }
  p->return_size = len;
  if (p->data == ((void *)0))
    return 1;
  if (p->data_size < len) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 1429, __func__), ERR_set_error)((15), (116), ((void *)0));
    return 0;
  }
  memcpy(p->data, val, len);
  if (type == 4 && p->data_size > len)
    ((char *)p->data)[len] = '\x00';
  return 1;
}

c_fn int OSSL_PARAM_set_utf8_string(OSSL_PARAM * p, const char * val) {
  if (p == ((void *)0) || val == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 1443, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  p->return_size = 0;
  return set_string_internal(p, val, strlen(val), 4);
}

c_fn int OSSL_PARAM_set_octet_string(OSSL_PARAM * p, const void * val, size_t len) {
  if (p == ((void *)0) || val == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 1454, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  p->return_size = 0;
  return set_string_internal(p, val, len, 5);
}

c_fn OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize) {
  if (buf != ((void *)0) && bsize == 0)
    bsize = strlen(buf);
  return ossl_param_construct(key, 4, buf, bsize);
}

c_fn OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize) {
  return ossl_param_construct(key, 5, buf, bsize);
}

c_fn static int get_ptr_internal_skip_checks(const OSSL_PARAM * p, const void * * val, size_t * used_len) {
  if (used_len != ((void *)0))
    *used_len = p->data_size;
  *val = *(const void * *)p->data;
  return 1;
}

c_fn static int get_ptr_internal(const OSSL_PARAM * p, const void * * val, size_t * used_len, unsigned int type) {
  if (val == ((void *)0) || p == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 1488, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (p->data_type != type) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 1492, __func__), ERR_set_error)((15), (129), ((void *)0));
    return 0;
  }
  return get_ptr_internal_skip_checks(p, val, used_len);
}

c_fn int OSSL_PARAM_get_utf8_ptr(const OSSL_PARAM * p, const char * * val) {
  return get_ptr_internal(p, (const void * *)val, ((void *)0), 6);
}

c_fn int OSSL_PARAM_get_octet_ptr(const OSSL_PARAM * p, const void * * val, size_t * used_len) {
  return get_ptr_internal(p, val, used_len, 7);
}

c_fn static int set_ptr_internal(OSSL_PARAM * p, const void * val, unsigned int type, size_t len) {
  if (p->data_type != type) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 1513, __func__), ERR_set_error)((15), (129), ((void *)0));
    return 0;
  }
  p->return_size = len;
  if (p->data != ((void *)0))
    *(const void * *)p->data = val;
  return 1;
}

c_fn int OSSL_PARAM_set_utf8_ptr(OSSL_PARAM * p, const char * val) {
  if (p == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 1525, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  p->return_size = 0;
  return set_ptr_internal(p, val, 6, val == ((void *)0) ? 0 : strlen(val));
}

c_fn int OSSL_PARAM_set_octet_ptr(OSSL_PARAM * p, const void * val, size_t used_len) {
  if (p == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 1537, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  p->return_size = 0;
  return set_ptr_internal(p, val, 7, used_len);
}

c_fn OSSL_PARAM OSSL_PARAM_construct_utf8_ptr(const char * key, char * * buf, size_t bsize) {
  return ossl_param_construct(key, 6, buf, bsize);
}

c_fn OSSL_PARAM OSSL_PARAM_construct_octet_ptr(const char * key, void * * buf, size_t bsize) {
  return ossl_param_construct(key, 7, buf, bsize);
}

c_fn int ossl_param_get1_octet_string_from_param(const OSSL_PARAM * p, unsigned char * * out, size_t * out_len) {
  void * buf = ((void *)0);
  size_t len = 0;
  if (p == ((void *)0))
    return -1;
  if (p->data != ((void *)0) && p->data_size > 0 && !OSSL_PARAM_get_octet_string(p, &buf, 0, &len))
    return 0;
  CRYPTO_clear_free(*out, *out_len, "crypto/params.c", 1580);
  *out = buf;
  *out_len = len;
  return 1;
}

c_fn int ossl_param_get1_octet_string(const OSSL_PARAM * params, const char * name, unsigned char * * out, size_t * out_len) {
  const OSSL_PARAM * p = OSSL_PARAM_locate_const(params, name);
  return ossl_param_get1_octet_string_from_param(p, out, out_len);
}

c_fn static int setbuf_fromparams(size_t n, OSSL_PARAM * * p, unsigned char * out, size_t * outlen) {
  int ret = 0;
  WPACKET pkt;
  size_t i;
  if (out == ((void *)0)) {
    if (!WPACKET_init_null(&pkt, 0))
      return 0;
  } else {
    if (!WPACKET_init_static_len(&pkt, out, *outlen, 0))
      return 0;
  }
  for (i = 0; i < n; i++) {
    if (p[i]->data_type != 5)
      goto err;
    if (p[i]->data != ((void *)0) && p[i]->data_size != 0 && !WPACKET_memcpy(&pkt, p[i]->data, p[i]->data_size))
      goto err;
  }
  if (!WPACKET_get_total_written(&pkt, outlen) || !WPACKET_finish(&pkt))
    goto err;
  ret = 1;
  err:
  WPACKET_cleanup(&pkt);
  return ret;
}

c_fn int ossl_param_get1_concat_octet_string(size_t n, OSSL_PARAM * * params, unsigned char * * out, size_t * out_len) {
  unsigned char * res;
  size_t sz = 0;
  if (n == 0)
    return 1;
  if (!setbuf_fromparams(n, params, ((void *)0), &sz))
    return 0;
  if (sz == 0) {
    if ((res = CRYPTO_zalloc(1, "crypto/params.c", 1641)) == ((void *)0))
      return 0;
    goto fin;
  }
  res = CRYPTO_malloc(sz, "crypto/params.c", 1647);
  if (res == ((void *)0))
    return 0;
  if (!setbuf_fromparams(n, params, res, &sz)) {
    CRYPTO_clear_free(res, sz, "crypto/params.c", 1653);
    return 0;
  }
  fin:
  CRYPTO_clear_free(*out, *out_len, "crypto/params.c", 1658);
  *out = res;
  *out_len = sz;
  return 1;
}

c_fn OSSL_PARAM OSSL_PARAM_construct_end(void) {
  OSSL_PARAM end = { ((void *)0), 0, ((void *)0), 0, 0 };
  return end;
}

c_fn static int get_string_ptr_internal(const OSSL_PARAM * p, const void * * val, size_t * used_len, unsigned int ref_type, unsigned int type) {
  if (val == ((void *)0) || p == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 1676, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (p->data_type == ref_type)
    return get_ptr_internal_skip_checks(p, (const void * *)val, used_len);
  if (p->data_type != type) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 1684, __func__), ERR_set_error)((15), (129), ((void *)0));
    return 0;
  }
  if (used_len != ((void *)0))
    *used_len = p->data_size;
  *val = p->data;
  return 1;
}

c_fn int OSSL_PARAM_get_utf8_string_ptr(const OSSL_PARAM * p, const char * * val) {
  return get_string_ptr_internal(p, (const void * *)val, ((void *)0), 6, 4);
}

c_fn int OSSL_PARAM_get_octet_string_ptr(const OSSL_PARAM * p, const void * * val, size_t * used_len) {
  return get_string_ptr_internal(p, (const void * *)val, used_len, 7, 5);
}

c_fn int OSSL_PARAM_set_octet_string_or_ptr(OSSL_PARAM * p, const void * val, size_t len) {
  if (p == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/params.c", 1712, __func__), ERR_set_error)((15), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (p->data_type == 5)
    return OSSL_PARAM_set_octet_string(p, val, len);
  else
    if (p->data_type == 7)
      return OSSL_PARAM_set_octet_ptr(p, val, len);
  (ERR_new(), ERR_set_debug("crypto/params.c", 1721, __func__), ERR_set_error)((15), (129), ((void *)0));
  return 0;
}

c_tu_end sourceTU

end OpenSSL.Crypto.Params
