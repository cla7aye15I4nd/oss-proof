import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslRecordMethods.TlsCommon

open C99

c_tu_begin sourceTU "ssl/record/methods/tls_common.c"

c_include "stdarg.h"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_typedef unsigned long size_t;

c_fwd struct __va_list_tag;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_cipher_ctx_st;

c_typedef struct evp_cipher_ctx_st EVP_CIPHER_CTX;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct evp_mac_ctx_st;

c_typedef struct evp_mac_ctx_st EVP_MAC_CTX;

c_fwd struct comp_ctx_st;

c_typedef struct comp_ctx_st COMP_CTX;

c_fwd struct comp_method_st;

c_typedef struct comp_method_st COMP_METHOD;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_dispatch_st {
  int function_id;
  void (*function)(void);
};

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_calloc(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_calloc(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int CRYPTO_memcmp(const void * in_a, const void * in_b, size_t len);

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_proto int BIO_test_flags(const BIO * b, int flags);

c_struct bio_msg_st {
  void * data;
  size_t data_len;
  BIO_ADDR * peer;
  BIO_ADDR * local;
  uint64_t flags;
};

c_typedef struct bio_msg_st BIO_MSG;

c_proto int BIO_free(BIO * a);

c_proto int BIO_up_ref(BIO * a);

c_proto int BIO_read(BIO * b, void * data, int dlen);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto int BIO_write_ex(BIO * b, const void * data, size_t dlen, size_t * written);

c_proto int BIO_sendmmsg(BIO * b, BIO_MSG * msg, size_t stride, size_t num_msg, uint64_t flags, size_t * msgs_processed);

c_proto int BIO_eof(BIO * b);

c_proto void BIO_free_all(BIO * a);

c_proto int BIO_err_is_non_fatal(unsigned int errcode);

c_proto int BIO_dump_indent(BIO * b, const void * bytes, int len, int indent);

c_proto int BIO_ADDR_copy(BIO_ADDR * dst, const BIO_ADDR * src);

c_proto void BIO_ADDR_clear(BIO_ADDR * ap);

c_proto int BIO_ADDR_family(const BIO_ADDR * ap);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_proto const COMP_METHOD * COMP_CTX_get_method(const COMP_CTX * ctx);

c_proto void COMP_CTX_free(COMP_CTX * ctx);

c_proto int COMP_compress_block(COMP_CTX * ctx, unsigned char * out, int olen, unsigned char * in, int ilen);

c_proto int COMP_expand_block(COMP_CTX * ctx, unsigned char * out, int olen, unsigned char * in, int ilen);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto OSSL_PARAM OSSL_PARAM_construct_int(const char * key, int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_size_t(const char * key, size_t * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto int OSSL_PARAM_get_int(const OSSL_PARAM * p, int * val);

c_proto int OSSL_PARAM_get_uint(const OSSL_PARAM * p, unsigned int * val);

c_proto int OSSL_PARAM_get_uint32(const OSSL_PARAM * p, uint32_t * val);

c_proto int OSSL_PARAM_get_uint64(const OSSL_PARAM * p, uint64_t * val);

c_proto int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val);

c_proto int EVP_MD_get_type(const EVP_MD * md);

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto const EVP_MD * EVP_MD_CTX_get0_md(const EVP_MD_CTX * ctx);

c_proto int EVP_MD_CTX_get_size_ex(const EVP_MD_CTX * ctx);

c_proto int EVP_CIPHER_is_a(const EVP_CIPHER * cipher, const char * name);

c_proto unsigned long EVP_CIPHER_get_flags(const EVP_CIPHER * cipher);

c_proto const EVP_CIPHER * EVP_CIPHER_CTX_get0_cipher(const EVP_CIPHER_CTX * ctx);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto void EVP_CIPHER_CTX_free(EVP_CIPHER_CTX * c);

c_proto int EVP_CIPHER_CTX_set_params(EVP_CIPHER_CTX * ctx, const OSSL_PARAM * params);

c_proto void EVP_MAC_CTX_free(EVP_MAC_CTX * ctx);

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void ERR_vset_error(int lib, int reason, const char * fmt, va_list args);

c_proto unsigned long ERR_peek_last_error(void);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

c_global extern const char *const OSSL_CIPHER_PARAM_tls_mac_size;

c_global extern const char *const OSSL_CIPHER_PARAM_tls_version;

c_global extern const char *const OSSL_LIBSSL_RECORD_LAYER_PARAM_block_padding;

c_global extern const char *const OSSL_LIBSSL_RECORD_LAYER_PARAM_hs_padding;

c_global extern const char *const OSSL_LIBSSL_RECORD_LAYER_PARAM_mode;

c_global extern const char *const OSSL_LIBSSL_RECORD_LAYER_PARAM_options;

c_global extern const char *const OSSL_LIBSSL_RECORD_LAYER_PARAM_read_ahead;

c_global extern const char *const OSSL_LIBSSL_RECORD_LAYER_read_buffer_len;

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
c_fn static inline int WPACKET_get_length_int(WPACKET * pkt, size_t * len) {
  if (!__builtin_expect(!!((pkt->subs != ((void *)0) && len != ((void *)0)) != 0), 1))
    return 0;
  *len = pkt->written - pkt->subs->pwritten;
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

c_typedef struct {
  const unsigned char * curr;
  const unsigned char * msgstart;
  size_t remaining;
} PACKET;

c_fn static inline void packet_forward(PACKET * pkt, size_t len) {
  pkt->curr += len;
  pkt->remaining -= len;
}

c_fn static inline size_t PACKET_remaining(const PACKET * pkt) {
  return pkt->remaining;
}

c_fn static inline int PACKET_buf_init(PACKET * pkt, const unsigned char * buf, size_t len) {
  if (len > (size_t)((18446744073709551615UL) / 2))
    return 0;
  pkt->curr = pkt->msgstart = buf;
  pkt->remaining = len;
  return 1;
}

c_fn static inline int PACKET_peek_net_2(const PACKET * pkt, unsigned int * data) {
  if (PACKET_remaining(pkt) < 2)
    return 0;
  *data = ((unsigned int)(*pkt->curr)) << 8;
  *data |= *(pkt->curr + 1);
  return 1;
}

c_fn static inline int PACKET_get_net_2(PACKET * pkt, unsigned int * data) {
  if (!PACKET_peek_net_2(pkt, data))
    return 0;
  packet_forward(pkt, 2);
  return 1;
}

c_fn static inline int PACKET_get_net_2_len(PACKET * pkt, size_t * data) {
  unsigned int i;
  int ret = PACKET_get_net_2(pkt, &i);
  if (ret)
    *data = (size_t)i;
  return ret;
}

c_fn static inline int PACKET_peek_1(const PACKET * pkt, unsigned int * data) {
  if (!PACKET_remaining(pkt))
    return 0;
  *data = *pkt->curr;
  return 1;
}

c_fn static inline int PACKET_get_1(PACKET * pkt, unsigned int * data) {
  if (!PACKET_peek_1(pkt, data))
    return 0;
  packet_forward(pkt, 1);
  return 1;
}

c_fn static inline int WPACKET_init_static_len(WPACKET * pkt, unsigned char * buf, size_t len, size_t lenbytes) {
  return WPACKET_init_static_len_int(pkt, buf, len, lenbytes);
}

c_fn static inline int WPACKET_close(WPACKET * pkt) {
  return WPACKET_close_int(pkt);
}

c_fn static inline int WPACKET_finish(WPACKET * pkt) {
  return WPACKET_finish_int(pkt);
}

c_fn static inline int WPACKET_start_sub_packet_len__(WPACKET * pkt, size_t lenbytes) {
  return WPACKET_start_sub_packet_len___int(pkt, lenbytes);
}

c_fn static inline int WPACKET_allocate_bytes(WPACKET * pkt, size_t len, unsigned char * * allocbytes) {
  return WPACKET_allocate_bytes_int(pkt, len, allocbytes);
}

c_fn static inline int WPACKET_reserve_bytes(WPACKET * pkt, size_t len, unsigned char * * allocbytes) {
  return WPACKET_reserve_bytes_int(pkt, len, allocbytes);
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

c_fn static inline int WPACKET_get_length(WPACKET * pkt, size_t * len) {
  return WPACKET_get_length_int(pkt, len);
}

c_fn static inline unsigned char * WPACKET_get_curr(WPACKET * pkt) {
  return WPACKET_get_curr_int(pkt);
}

c_fn static inline void WPACKET_cleanup(WPACKET * pkt) {
  WPACKET_cleanup_int(pkt);
}

c_typedef unsigned short sa_family_t;

c_pp "struct __attribute__((may_alias)) sockaddr;"
c_struct sockaddr {
  sa_family_t sa_family;
  char sa_data[14];
};

c_typedef uint32_t in_addr_t;

c_struct in_addr {
  in_addr_t s_addr;
};

c_typedef uint16_t in_port_t;

c_struct in6_addr {
  union {
    uint8_t __u6_addr8[16];
    uint16_t __u6_addr16[8];
    uint32_t __u6_addr32[4];
  } __in6_u;
};

c_pp "struct __attribute__((may_alias)) sockaddr_in;"
c_struct sockaddr_in {
  sa_family_t sin_family;
  in_port_t sin_port;
  struct in_addr sin_addr;
  unsigned char sin_zero[8];
};

c_pp "struct __attribute__((may_alias)) sockaddr_in6;"
c_struct sockaddr_in6 {
  sa_family_t sin6_family;
  in_port_t sin6_port;
  uint32_t sin6_flowinfo;
  struct in6_addr sin6_addr;
  uint32_t sin6_scope_id;
};

c_pp "struct __attribute__((may_alias)) sockaddr_un;"
c_struct sockaddr_un {
  sa_family_t sun_family;
  char sun_path[108];
};

c_union bio_addr_st {
  struct sockaddr sa;
  struct sockaddr_in6 s_in6;
  struct sockaddr_in s_in;
  struct sockaddr_un s_un;
};

c_fwd struct ossl_record_method_st;

c_typedef struct ossl_record_method_st OSSL_RECORD_METHOD;

c_fwd struct ossl_record_layer_st;

c_typedef struct ossl_record_layer_st OSSL_RECORD_LAYER;

c_struct ossl_record_template_st {
  unsigned char type;
  unsigned int version;
  uint64_t sequence_number;
  uint64_t epoch;
  const unsigned char * buf;
  size_t buflen;
};

c_typedef struct ossl_record_template_st OSSL_RECORD_TEMPLATE;

c_struct ossl_record_method_st {
  int (*new_record_layer)(OSSL_LIB_CTX *, const char *, int, int, int, int, uint64_t, unsigned char *, size_t, unsigned char *, unsigned char *, size_t, unsigned char *, size_t, unsigned char *, size_t, const EVP_CIPHER *, const EVP_CIPHER *, size_t, int, const EVP_MD *, COMP_METHOD *, const EVP_MD *, BIO *, BIO *, BIO *, int, const OSSL_PARAM *, const OSSL_PARAM *, const OSSL_DISPATCH *, void *, void *, OSSL_RECORD_LAYER * *);
  int (*free)(OSSL_RECORD_LAYER *);
  int (*unprocessed_read_pending)(OSSL_RECORD_LAYER *);
  int (*processed_read_pending)(OSSL_RECORD_LAYER *);
  size_t (*app_data_pending)(OSSL_RECORD_LAYER *);
  size_t (*get_max_records)(OSSL_RECORD_LAYER *, uint8_t, size_t, size_t, size_t *);
  int (*write_records)(OSSL_RECORD_LAYER *, OSSL_RECORD_TEMPLATE *, size_t);
  int (*retry_write_records)(OSSL_RECORD_LAYER *);
  int (*read_record)(OSSL_RECORD_LAYER *, void * *, int *, uint8_t *, const unsigned char * *, size_t *, uint64_t *, uint64_t *);
  int (*release_record)(OSSL_RECORD_LAYER *, void *, size_t);
  int (*get_alert_code)(OSSL_RECORD_LAYER *);
  int (*set1_bio)(OSSL_RECORD_LAYER *, BIO *);
  int (*set1_peer)(OSSL_RECORD_LAYER *, const BIO_ADDR *);
  void (*set_use_urxe)(OSSL_RECORD_LAYER *, int);
  int (*set_protocol_version)(OSSL_RECORD_LAYER *, int);
  void (*set_plain_alerts)(OSSL_RECORD_LAYER *, int);
  void (*set_first_handshake)(OSSL_RECORD_LAYER *, int);
  void (*set_max_pipelines)(OSSL_RECORD_LAYER *, size_t);
  void (*set_in_init)(OSSL_RECORD_LAYER *, int);
  void (*get_state)(OSSL_RECORD_LAYER *, const char * *, const char * *);
  int (*set_options)(OSSL_RECORD_LAYER *, const OSSL_PARAM *);
  const COMP_METHOD * (*get_compression)(OSSL_RECORD_LAYER *);
  void (*set_max_frag_len)(OSSL_RECORD_LAYER *, size_t);
  size_t (*get_max_record_overhead)(OSSL_RECORD_LAYER *);
  int (*increment_sequence_ctr)(OSSL_RECORD_LAYER *);
  int (*get_sequence)(OSSL_RECORD_LAYER *, uint64_t *);
  int (*set_sequence)(OSSL_RECORD_LAYER *, uint64_t);
  int (*get_epoch)(OSSL_RECORD_LAYER *, uint64_t *);
  int (*set_curr_mtu)(OSSL_RECORD_LAYER *, size_t);
  size_t (*unprocessed_records)(OSSL_RECORD_LAYER *);
  int (*alloc_buffers)(OSSL_RECORD_LAYER *);
  int (*free_buffers)(OSSL_RECORD_LAYER *);
  int (*set_prev_epoch_rl)(OSSL_RECORD_LAYER *, OSSL_RECORD_LAYER *);
};

c_typedef_fn int OSSL_FUNC_rlayer_skip_early_data_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rlayer_skip_early_data_fn * OSSL_FUNC_rlayer_skip_early_data(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rlayer_skip_early_data_fn *)opf->function;
}

c_typedef_fn void OSSL_FUNC_rlayer_msg_callback_fn(int, int, int, const void *, size_t, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rlayer_msg_callback_fn * OSSL_FUNC_rlayer_msg_callback(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rlayer_msg_callback_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_rlayer_security_fn(void *, int, int, int, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rlayer_security_fn * OSSL_FUNC_rlayer_security(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rlayer_security_fn *)opf->function;
}

c_typedef_fn size_t OSSL_FUNC_rlayer_padding_fn(void *, int, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rlayer_padding_fn * OSSL_FUNC_rlayer_padding(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rlayer_padding_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_rlayer_get_urxe_packet_fn(void *, unsigned char * *, size_t *, void * *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rlayer_get_urxe_packet_fn * OSSL_FUNC_rlayer_get_urxe_packet(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rlayer_get_urxe_packet_fn *)opf->function;
}

c_typedef_fn void OSSL_FUNC_rlayer_release_urxe_packet_fn(void *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rlayer_release_urxe_packet_fn * OSSL_FUNC_rlayer_release_urxe_packet(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rlayer_release_urxe_packet_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_rlayer_block_for_write_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rlayer_block_for_write_fn * OSSL_FUNC_rlayer_block_for_write(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rlayer_block_for_write_fn *)opf->function;
}

c_fwd struct pqueue_st;

c_typedef struct pqueue_st pqueue;

c_fwd struct pitem_st;

c_typedef struct pitem_st pitem;

c_struct pqueue_st {
  pitem * items;
  size_t count;
};

c_struct pitem_st {
  unsigned char priority[8];
  void * data;
  pitem * next;
};

c_struct dtls_bitmap_st {
  uint64_t map;
  uint64_t max_seq_num;
};

c_typedef struct dtls_bitmap_st DTLS_BITMAP;

c_struct tls_buffer_st {
  unsigned char * buf;
  size_t default_len;
  size_t len;
  size_t offset;
  size_t left;
  int app_buffer;
  int type;
};

c_typedef struct tls_buffer_st TLS_BUFFER;

c_struct tls_rl_record_st {
  int rec_version;
  int type;
  size_t length;
  size_t orig_len;
  size_t off;
  unsigned char * data;
  unsigned char * input;
  unsigned char * comp;
  uint64_t epoch;
  uint64_t seq_num;
};

c_typedef struct tls_rl_record_st TLS_RL_RECORD;

c_struct record_functions_st {
  int (*set_crypto_state)(OSSL_RECORD_LAYER *, int, unsigned char *, unsigned char *, size_t, unsigned char *, size_t, unsigned char *, size_t, const EVP_CIPHER *, const EVP_CIPHER *, size_t, int, const EVP_MD *, COMP_METHOD *);
  int (*cipher)(OSSL_RECORD_LAYER *, TLS_RL_RECORD *, size_t, int, unsigned char * *, size_t);
  int (*mac)(OSSL_RECORD_LAYER *, TLS_RL_RECORD *, unsigned char *, int);
  int (*set_protocol_version)(OSSL_RECORD_LAYER *, int);
  int (*read_n)(OSSL_RECORD_LAYER *, size_t, size_t, int, int, size_t *);
  int (*get_more_records)(OSSL_RECORD_LAYER *);
  int (*validate_record_header)(OSSL_RECORD_LAYER *, TLS_RL_RECORD *);
  int (*post_process_record)(OSSL_RECORD_LAYER *, TLS_RL_RECORD *);
  size_t (*get_max_records)(OSSL_RECORD_LAYER *, uint8_t, size_t, size_t, size_t *);
  int (*write_records)(OSSL_RECORD_LAYER *, OSSL_RECORD_TEMPLATE *, size_t);
  int (*allocate_write_buffers)(OSSL_RECORD_LAYER *, OSSL_RECORD_TEMPLATE *, size_t, size_t *);
  int (*initialise_write_packets)(OSSL_RECORD_LAYER *, OSSL_RECORD_TEMPLATE *, size_t, OSSL_RECORD_TEMPLATE *, WPACKET *, TLS_BUFFER *, size_t *);
  uint8_t (*get_record_type)(OSSL_RECORD_LAYER *, OSSL_RECORD_TEMPLATE *);
  int (*prepare_record_header)(OSSL_RECORD_LAYER *, WPACKET *, OSSL_RECORD_TEMPLATE *, uint8_t, unsigned char * *);
  int (*add_record_padding)(OSSL_RECORD_LAYER *, OSSL_RECORD_TEMPLATE *, WPACKET *, TLS_RL_RECORD *);
  int (*prepare_for_encryption)(OSSL_RECORD_LAYER *, size_t, WPACKET *, TLS_RL_RECORD *);
  int (*post_encryption_processing)(OSSL_RECORD_LAYER *, size_t, OSSL_RECORD_TEMPLATE *, WPACKET *, TLS_RL_RECORD *);
  int (*prepare_write_bio)(OSSL_RECORD_LAYER *, int);
};

c_struct ossl_record_layer_st {
  OSSL_LIB_CTX * libctx;
  const char * propq;
  int isdtls;
  int version;
  int role;
  int direction;
  int level;
  const EVP_MD * md;
  uint64_t epoch;
  BIO * prev;
  BIO * bio;
  BIO * next;
  uint64_t options;
  uint32_t mode;
  TLS_BUFFER wbuf[33];
  size_t nextwbuf;
  size_t numwpipes;
  TLS_BUFFER rbuf;
  TLS_RL_RECORD rrec[32];
  size_t num_recs;
  size_t curr_rec;
  size_t num_released;
  int rstate;
  unsigned char * packet;
  size_t packet_length;
  uint64_t sequence;
  int alert;
  int read_ahead;
  size_t empty_record_count;
  int need_empty_fragments;
  EVP_CIPHER_CTX * enc_ctx;
  EVP_CIPHER_CTX * sn_enc_ctx;
  EVP_MAC_CTX * mac_ctx;
  size_t eivlen;
  EVP_MD_CTX * md_ctx;
  COMP_CTX * compctx;
  int is_first_handshake;
  unsigned int max_frag_len;
  uint32_t max_early_data;
  size_t early_data_count;
  size_t block_padding;
  size_t hs_padding;
  int use_etm;
  int stream_mac;
  int tlstree;
  unsigned char * iv;
  unsigned char * nonce;
  int allow_plain_alerts;
  unsigned int is_first_record;
  size_t taglen;
  pqueue unprocessed_rcds;
  DTLS_BITMAP bitmap;
  OSSL_RECORD_LAYER * prev_epoch_rl;
  size_t curr_mtu;
  BIO_ADDR peer;
  unsigned int use_urxe : 1;
  int in_init;
  int dtls13_epoch_1_seq;
  int dtls13_epoch_2_seq;
  void * cbarg;
  OSSL_FUNC_rlayer_skip_early_data_fn * skip_early_data;
  OSSL_FUNC_rlayer_msg_callback_fn * msg_callback;
  OSSL_FUNC_rlayer_security_fn * security;
  OSSL_FUNC_rlayer_padding_fn * padding;
  OSSL_FUNC_rlayer_get_urxe_packet_fn * get_urxe_packet;
  OSSL_FUNC_rlayer_release_urxe_packet_fn * release_urxe_packet;
  OSSL_FUNC_rlayer_block_for_write_fn * block_for_write;
  size_t max_pipelines;
  const struct record_functions_st * funcs;
};

c_global extern const struct record_functions_st tls_1_funcs;

c_global extern const struct record_functions_st tls_1_3_funcs;

c_global extern const struct record_functions_st tls_any_funcs;

c_proto void ossl_rlayer_fatal(OSSL_RECORD_LAYER * rl, int al, int reason, const char * fmt, ...);

c_proto int tls_increment_sequence_ctr(OSSL_RECORD_LAYER * rl);

c_proto int tls_alloc_buffers(OSSL_RECORD_LAYER * rl);

c_proto int tls_free_buffers(OSSL_RECORD_LAYER * rl);

c_proto size_t dtls_get_rec_header_size(uint8_t hdr_first_byte);

c_proto int dtls_crypt_sequence_number(EVP_CIPHER_CTX * ctx, unsigned char * seq, size_t seqlen, unsigned char * rec_data);

c_proto size_t tls_get_record_header_len(OSSL_RECORD_LAYER * rl);

c_proto int tls_do_compress(OSSL_RECORD_LAYER * rl, TLS_RL_RECORD * wr);

c_proto int tls_do_uncompress(OSSL_RECORD_LAYER * rl, TLS_RL_RECORD * rec);

c_proto int tls_int_new_record_layer(OSSL_LIB_CTX * libctx, const char * propq, int vers, int role, int direction, int level, const EVP_CIPHER * ciph, size_t taglen, const EVP_MD * md, COMP_METHOD * comp, BIO * prev, BIO * transport, BIO * next, const OSSL_PARAM * settings, const OSSL_PARAM * options, const OSSL_DISPATCH * fns, void * cbarg, OSSL_RECORD_LAYER * * retrl);

c_proto int tls_free(OSSL_RECORD_LAYER * rl);

c_proto int tls_unprocessed_read_pending(OSSL_RECORD_LAYER * rl);

c_proto int tls_processed_read_pending(OSSL_RECORD_LAYER * rl);

c_proto size_t tls_app_data_pending(OSSL_RECORD_LAYER * rl);

c_proto size_t tls_get_max_records(OSSL_RECORD_LAYER * rl, uint8_t type, size_t len, size_t maxfrag, size_t * preffrag);

c_proto int tls_write_records(OSSL_RECORD_LAYER * rl, OSSL_RECORD_TEMPLATE * templates, size_t numtempl);

c_proto int tls_retry_write_records(OSSL_RECORD_LAYER * rl);

c_proto int tls_get_alert_code(OSSL_RECORD_LAYER * rl);

c_proto int tls_set1_bio(OSSL_RECORD_LAYER * rl, BIO * bio);

c_proto int tls_read_record(OSSL_RECORD_LAYER * rl, void * * rechandle, int * rversion, uint8_t * type, const unsigned char * * data, size_t * datalen, uint64_t * epoch, uint64_t * seq_num);

c_proto int tls_release_record(OSSL_RECORD_LAYER * rl, void * rechandle, size_t length);

c_proto int tls_set_protocol_version(OSSL_RECORD_LAYER * rl, int version);

c_proto void tls_set_plain_alerts(OSSL_RECORD_LAYER * rl, int allow);

c_proto void tls_set_first_handshake(OSSL_RECORD_LAYER * rl, int first);

c_proto void tls_set_max_pipelines(OSSL_RECORD_LAYER * rl, size_t max_pipelines);

c_proto void tls_get_state(OSSL_RECORD_LAYER * rl, const char * * shortstr, const char * * longstr);

c_proto int tls_set_options(OSSL_RECORD_LAYER * rl, const OSSL_PARAM * options);

c_proto const COMP_METHOD * tls_get_compression(OSSL_RECORD_LAYER * rl);

c_proto void tls_set_max_frag_len(OSSL_RECORD_LAYER * rl, size_t max_frag_len);

c_proto int tls_setup_read_buffer(OSSL_RECORD_LAYER * rl);

c_proto int tls_release_read_buffer(OSSL_RECORD_LAYER * rl);

c_proto int tls_setup_write_buffer(OSSL_RECORD_LAYER * rl, size_t numwpipes, size_t firstlen, size_t nextlen);

c_proto size_t tls_get_record_body_alignment_offset(OSSL_RECORD_LAYER * rl, const unsigned char * rec);

c_proto void ossl_tls_buffer_release(TLS_BUFFER * b);

c_struct tls_set_options_params_st {
  OSSL_PARAM * blockpad;
  OSSL_PARAM * hspad;
  OSSL_PARAM * mode;
  OSSL_PARAM * options;
  OSSL_PARAM * rbuf_len;
  OSSL_PARAM * readahead;
};

c_pp "__attribute__((unused))"
c_fn static int tls_set_options_params_decoder(const OSSL_PARAM * p, struct tls_set_options_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_LIBSSL_RECORD_LAYER_PARAM_block_padding ? 2257 : s == OSSL_LIBSSL_RECORD_LAYER_PARAM_hs_padding ? 3204 : s == OSSL_LIBSSL_RECORD_LAYER_PARAM_mode ? 934 : s == OSSL_LIBSSL_RECORD_LAYER_PARAM_options ? 3738 : s == OSSL_LIBSSL_RECORD_LAYER_PARAM_read_ahead ? 3215 : s == OSSL_LIBSSL_RECORD_LAYER_read_buffer_len ? 1674 : -1) {
        default:
          break;
        case 2257:
          goto ossl_libssl_record_layer_param_block_padding;
        case 3204:
          goto ossl_libssl_record_layer_param_hs_padding;
        case 934:
          goto ossl_libssl_record_layer_param_mode;
        case 3738:
          goto ossl_libssl_record_layer_param_options;
        case 3215:
          goto ossl_libssl_record_layer_param_read_ahead;
        case 1674:
          goto ossl_libssl_record_layer_read_buffer_len;
        }
      switch (s[0]) {
      default:
        break;
      case 'b':
        if (__builtin_expect(!!(strcmp("lock_padding", s + 1) == 0), 1)) {
          ossl_libssl_record_layer_param_block_padding:
          if (__builtin_expect(!!(r->blockpad != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./ssl/record/methods/tls_common.inc", 85, __func__), ERR_set_error)(20, (262 | (2 << 18L)), "param %s is repeated", s);
            return 0;
          }
          r->blockpad = (OSSL_PARAM *)p;
        }
      break;
      case 'h':
        if (__builtin_expect(!!(strcmp("s_padding", s + 1) == 0), 1)) {
          ossl_libssl_record_layer_param_hs_padding:
          if (__builtin_expect(!!(r->hspad != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./ssl/record/methods/tls_common.inc", 97, __func__), ERR_set_error)(20, (262 | (2 << 18L)), "param %s is repeated", s);
            return 0;
          }
          r->hspad = (OSSL_PARAM *)p;
        }
      break;
      case 'm':
        if (__builtin_expect(!!(strcmp("ode", s + 1) == 0), 1)) {
          ossl_libssl_record_layer_param_mode:
          if (__builtin_expect(!!(r->mode != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./ssl/record/methods/tls_common.inc", 109, __func__), ERR_set_error)(20, (262 | (2 << 18L)), "param %s is repeated", s);
            return 0;
          }
          r->mode = (OSSL_PARAM *)p;
        }
      break;
      case 'o':
        if (__builtin_expect(!!(strcmp("ptions", s + 1) == 0), 1)) {
          ossl_libssl_record_layer_param_options:
          if (__builtin_expect(!!(r->options != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./ssl/record/methods/tls_common.inc", 121, __func__), ERR_set_error)(20, (262 | (2 << 18L)), "param %s is repeated", s);
            return 0;
          }
          r->options = (OSSL_PARAM *)p;
        }
      break;
      case 'r':
        switch (s[1]) {
        default:
          break;
        case 'e':
          switch (s[2]) {
          default:
            break;
          case 'a':
            switch (s[3]) {
            default:
              break;
            case 'd':
              switch (s[4]) {
              default:
                break;
              case '_':
                switch (s[5]) {
                default:
                  break;
                case 'a':
                  if (__builtin_expect(!!(strcmp("head", s + 6) == 0), 1)) {
                    ossl_libssl_record_layer_param_read_ahead:
                    if (__builtin_expect(!!(r->readahead != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("./ssl/record/methods/tls_common.inc", 153, __func__), ERR_set_error)(20, (262 | (2 << 18L)), "param %s is repeated", s);
                      return 0;
                    }
                    r->readahead = (OSSL_PARAM *)p;
                  }
                break;
                case 'b':
                  if (__builtin_expect(!!(strcmp("uffer_len", s + 6) == 0), 1)) {
                    ossl_libssl_record_layer_read_buffer_len:
                    if (__builtin_expect(!!(r->rbuf_len != ((void *)0)), 0)) {
                      (ERR_new(), ERR_set_debug("./ssl/record/methods/tls_common.inc", 165, __func__), ERR_set_error)(20, (262 | (2 << 18L)), "param %s is repeated", s);
                      return 0;
                    }
                    r->rbuf_len = (OSSL_PARAM *)p;
                  }
                }
              }
            }
          }
        }
      }
    }
  return 1;
}

c_proto static void tls_int_free(OSSL_RECORD_LAYER * rl);

c_fn void ossl_tls_buffer_release(TLS_BUFFER * b) {
  CRYPTO_free(b->buf, "ssl/record/methods/tls_common.c", 30);
  b->buf = ((void *)0);
}

c_fn static void TLS_RL_RECORD_release(TLS_RL_RECORD * r, size_t num_recs) {
  size_t i;
  for (i = 0; i < num_recs; i++) {
    CRYPTO_free(r[i].comp, "ssl/record/methods/tls_common.c", 39);
    r[i].comp = ((void *)0);
  }
}

c_fn void ossl_rlayer_fatal(OSSL_RECORD_LAYER * rl, int al, int reason, const char * fmt, ...) {
  va_list args;
  __builtin_va_start(args, fmt);
  ERR_vset_error(20, reason, fmt, args);
  __builtin_va_end(args);
  rl->alert = al;
}

c_fn int ossl_set_tls_provider_parameters(OSSL_RECORD_LAYER * rl, EVP_CIPHER_CTX * ctx, const EVP_CIPHER * ciph, const EVP_MD * md) {
  OSSL_PARAM params[3];
  OSSL_PARAM * pprm = params;
  size_t macsize = 0;
  int imacsize = -1;
  if ((EVP_CIPHER_get_flags(ciph) & 2097152) == 0 && !rl->use_etm)
    imacsize = EVP_MD_get_size(md);
  if (imacsize > 0)
    macsize = (size_t)imacsize;
  *pprm++ = OSSL_PARAM_construct_int(OSSL_CIPHER_PARAM_tls_version, &rl->version);
  *pprm++ = OSSL_PARAM_construct_size_t(OSSL_CIPHER_PARAM_tls_mac_size, &macsize);
  *pprm = OSSL_PARAM_construct_end();
  if (!EVP_CIPHER_CTX_set_params(ctx, params)) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 82, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn char ssl3_cbc_record_digest_supported(const EVP_MD_CTX * ctx) {
  switch (EVP_MD_get_type(EVP_MD_CTX_get0_md(ctx))) {
  case 4:
  case 64:
  case 675:
  case 672:
  case 673:
  case 674:
    return 1;
  default:
    return 0;
  }
}

c_fn static int tls_allow_compression(OSSL_RECORD_LAYER * rl) {
  if (rl->options & ((uint64_t)1 << (uint64_t)17))
    return 0;
  return rl->security == ((void *)0) || rl->security(rl->cbarg, (15 | 0), 0, 0, ((void *)0));
}

c_fn static void tls_release_write_buffer_int(OSSL_RECORD_LAYER * rl, size_t start) {
  TLS_BUFFER * wb;
  size_t pipes;
  pipes = rl->numwpipes;
  while (pipes > start) {
    wb = &rl->wbuf[pipes - 1];
    if (((wb)->app_buffer))
      ((wb)->app_buffer = (0));
    else
      CRYPTO_free(wb->buf, "ssl/record/methods/tls_common.c", 132);
    wb->buf = ((void *)0);
    pipes.-;
  }
}

c_fn int tls_setup_write_buffer(OSSL_RECORD_LAYER * rl, size_t numwpipes, size_t firstlen, size_t nextlen) {
  unsigned char * p;
  size_t maxalign = 0;
  size_t headerlen;
  TLS_BUFFER * wb;
  size_t currpipe;
  size_t defltlen = 0;
  size_t contenttypelen = 0;
  const int version1_3 = rl->isdtls ? 65276 : 772;
  if (firstlen == 0 || (numwpipes > 1 && nextlen == 0)) {
    headerlen = tls_get_record_header_len(rl);
    if (rl->version == version1_3)
      contenttypelen = 1;
    maxalign = 8 - 1;
    defltlen = maxalign + headerlen + rl->eivlen + rl->max_frag_len + contenttypelen + (16 + 64);
    if (tls_allow_compression(rl))
      defltlen += 1024;
    if ((rl->options & ((uint64_t)1 << (uint64_t)11)) == 0)
      defltlen += headerlen + maxalign + (16 + 64);
  }
  wb = rl->wbuf;
  for (currpipe = 0; currpipe < numwpipes; currpipe++) {
    TLS_BUFFER * thiswb = &wb[currpipe];
    size_t len = (currpipe == 0) ? firstlen : nextlen;
    if (len == 0)
      len = defltlen;
    if (thiswb->len != len) {
      CRYPTO_free(thiswb->buf, "ssl/record/methods/tls_common.c", 184);
      thiswb->buf = ((void *)0);
    }
    p = thiswb->buf;
    if (p == ((void *)0)) {
      p = CRYPTO_malloc(len, "ssl/record/methods/tls_common.c", 190);
      if (p == ((void *)0)) {
        if (rl->numwpipes < currpipe)
          rl->numwpipes = currpipe;
        (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 199, __func__), ossl_rlayer_fatal)((rl), (-1), ((15 | (2 << 18L))), ((void *)0));
        return 0;
      }
    }
    memset(thiswb, 0, (sizeof(TLS_BUFFER)));
    thiswb->buf = p;
    thiswb->len = len;
  }
  tls_release_write_buffer_int(rl, currpipe);
  rl->numwpipes = numwpipes;
  return 1;
}

c_fn static void tls_release_write_buffer(OSSL_RECORD_LAYER * rl) {
  tls_release_write_buffer_int(rl, 0);
  rl->numwpipes = 0;
}

c_fn int tls_setup_read_buffer(OSSL_RECORD_LAYER * rl) {
  unsigned char * p;
  size_t len;
  size_t maxalign = 0;
  size_t headerlen;
  TLS_BUFFER * b;
  b = &rl->rbuf;
  headerlen = tls_get_record_header_len(rl);
  maxalign = 8 - 1;
  if (b->buf == ((void *)0)) {
    len = rl->max_frag_len + (256 + 64) + headerlen + maxalign;
    if (tls_allow_compression(rl))
      len += 1024;
    if (rl->max_pipelines > 1)
      len *= rl->max_pipelines;
    if (b->default_len > len)
      len = b->default_len;
    if ((p = CRYPTO_malloc(len, "ssl/record/methods/tls_common.c", 252)) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 258, __func__), ossl_rlayer_fatal)((rl), (-1), ((15 | (2 << 18L))), ((void *)0));
      return 0;
    }
    b->buf = p;
    b->len = len;
  }
  return 1;
}

c_fn int tls_release_read_buffer(OSSL_RECORD_LAYER * rl) {
  TLS_BUFFER * b;
  b = &rl->rbuf;
  if (b->buf == ((void *)0))
    return 1;
  if ((rl->options & ((uint64_t)1 << (uint64_t)1)) != 0)
    OPENSSL_cleanse(b->buf, b->len);
  CRYPTO_free(b->buf, "ssl/record/methods/tls_common.c", 277);
  b->buf = ((void *)0);
  b->len = 0;
  rl->packet = ((void *)0);
  rl->packet_length = 0;
  return 1;
}

c_fn int tls_default_read_n(OSSL_RECORD_LAYER * rl, size_t n, size_t max, int extend, int clearold, size_t * readbytes) {
  size_t len;
  size_t left;
  size_t align = 0;
  unsigned char * pkt;
  TLS_BUFFER * rb;
  if (n == 0)
    return -1;
  rb = &rl->rbuf;
  left = rb->left;
  align = (size_t)rb->buf + 5;
  align = 8 - 1 - ((align - 1) % 8);
  if (!extend) {
    if (left == 0)
      rb->offset = align;
    rl->packet = rb->buf + rb->offset;
    rl->packet_length = 0;
  }
  if (!__builtin_expect(!!((rl->packet != ((void *)0)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 326, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -2;
  }
  len = rl->packet_length;
  pkt = rb->buf + align;
  if (rl->packet != pkt && clearold == 1) {
    memmove(pkt, rl->packet, len + left);
    rl->packet = pkt;
    rb->offset = len + align;
  }
  if (rl->isdtls) {
    if (left == 0 && extend) {
      return -1;
    }
    if (left > 0 && n > left)
      n = left;
  }
  if (left >= n) {
    rl->packet_length += n;
    rb->left = left - n;
    rb->offset += n;
    *readbytes = n;
    return 1;
  }
  if (n > rb->len - rb->offset) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 372, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -2;
  }
  if (!rl->read_ahead && !rl->isdtls) {
    max = n;
  } else {
    if (max < n)
      max = n;
    if (max > rb->len - rb->offset)
      max = rb->len - rb->offset;
  }
  while (left < n) {
    size_t bioread = 0;
    int ret;
    BIO * bio = rl->prev != ((void *)0) ? rl->prev : rl->bio;
    (*__errno_location()) = 0;
    if (rl->isdtls && rl->use_urxe && rl->prev == ((void *)0) && rl->get_urxe_packet != ((void *)0)) {
      unsigned char * pkt_data = ((void *)0);
      size_t pkt_len = 0;
      void * pkt_handle = ((void *)0);
      if (rl->get_urxe_packet(rl->cbarg, &pkt_data, &pkt_len, &pkt_handle)) {
        size_t urxe_data_read = pkt_len;
        if (urxe_data_read > max - left)
          urxe_data_read = max - left;
        memcpy(pkt + len + left, pkt_data, urxe_data_read);
        bioread = urxe_data_read;
        ret = 1;
        if (rl->release_urxe_packet != ((void *)0))
          rl->release_urxe_packet(rl->cbarg, pkt_handle);
      } else {
        ret = 0;
      }
    } else
      if (bio != ((void *)0)) {
        ret = BIO_read(bio, pkt + len + left, (int)(max - left));
        if (ret > 0) {
          bioread = ret;
          ret = 1;
        } else
          if (BIO_test_flags(bio, 8)) {
            if (rl->prev != ((void *)0)) {
              BIO_free(rl->prev);
              rl->prev = ((void *)0);
              continue;
            }
            ret = 0;
          } else
            if (BIO_eof(bio)) {
              ret = -3;
            } else {
              ret = -2;
            }
      } else {
        (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 457, __func__), ossl_rlayer_fatal)((rl), (80), (211), ((void *)0));
        ret = -2;
      }
    if (ret <= 0) {
      rb->left = left;
      if ((rl->mode & 16U) != 0 && !rl->isdtls)
        if (len + left == 0)
          tls_release_read_buffer(rl);
      return ret;
    }
    left += bioread;
    if (rl->isdtls) {
      if (n > left)
        n = left;
    }
  }
  rb->offset += n;
  rb->left = left - n;
  rl->packet_length += n;
  *readbytes = n;
  return 1;
}

c_fn static int tls_record_app_data_waiting(OSSL_RECORD_LAYER * rl) {
  TLS_BUFFER * rbuf;
  size_t left;
  size_t len;
  unsigned char * p;
  rbuf = &rl->rbuf;
  p = ((rbuf)->buf);
  if (p == ((void *)0))
    return 0;
  left = ((rbuf)->left);
  if (left < 5)
    return 0;
  p += ((rbuf)->offset);
  if (*p != 23)
    return 0;
  p += 3;
  ((len = (((unsigned int)((p)[0])) << 8) | (((unsigned int)((p)[1])))), (p) += 2);
  if (left < 5 + len)
    return 0;
  return 1;
}

c_fn static int rlayer_early_data_count_ok(OSSL_RECORD_LAYER * rl, size_t length, size_t overhead, int send) {
  uint64_t max_early_data = rl->max_early_data;
  if (max_early_data == 0) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 534, __func__), ossl_rlayer_fatal)((rl), (send ? 80 : 10), (164), ((void *)0));
    return 0;
  }
  max_early_data += overhead;
  if (rl->early_data_count + length > max_early_data) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 543, __func__), ossl_rlayer_fatal)((rl), (send ? 80 : 10), (164), ((void *)0));
    return 0;
  }
  rl->early_data_count += length;
  return 1;
}

c_fn int tls_get_more_records(OSSL_RECORD_LAYER * rl) {
  int enc_err;
  int rret;
  int i;
  size_t more;
  size_t n;
  TLS_RL_RECORD * rr;
  TLS_RL_RECORD * thisrr;
  TLS_BUFFER * rbuf;
  unsigned char * p;
  unsigned char md[64];
  unsigned int version;
  size_t mac_size = 0;
  int imac_size;
  size_t num_recs = 0;
  size_t max_recs;
  size_t j;
  PACKET pkt;
  unsigned char * * macbufs = ((void *)0);
  int ret = -2;
  rr = rl->rrec;
  rbuf = &rl->rbuf;
  if (rbuf->buf == ((void *)0)) {
    if (!tls_setup_read_buffer(rl)) {
      return -2;
    }
  }
  max_recs = rl->max_pipelines;
  if (max_recs == 0)
    max_recs = 1;
  do {
    thisrr = &rr[num_recs];
    if ((rl->rstate != 241) || (rl->packet_length < 5)) {
      unsigned int type;
      rret = rl->funcs->read_n(rl, 5, ((rbuf)->len), 0, num_recs == 0 ? 1 : 0, &n);
      if (rret < 1)
        return rret;
      rl->rstate = 241;
      p = rl->packet;
      if (!PACKET_buf_init(&pkt, p, rl->packet_length)) {
        (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 620, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return -2;
      }
      if (!PACKET_get_1(&pkt, &type) || !PACKET_get_net_2(&pkt, &version) || !PACKET_get_net_2_len(&pkt, &thisrr->length)) {
        if (rl->msg_callback != ((void *)0))
          rl->msg_callback(0, 0, 256, p, 5, rl->cbarg);
        (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 630, __func__), ossl_rlayer_fatal)((rl), (50), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return -2;
      }
      thisrr->type = type;
      thisrr->rec_version = version;
      if (rl->msg_callback != ((void *)0))
        rl->msg_callback(0, version, 256, p, 5, rl->cbarg);
      if (!rl->funcs->validate_record_header(rl, thisrr)) {
        return -2;
      }
      if (thisrr->length > ((rbuf)->len) - 5) {
        (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 646, __func__), ossl_rlayer_fatal)((rl), (22), (198), ((void *)0));
        return -2;
      }
    }
    more = thisrr->length;
    if (more > 0) {
      rret = rl->funcs->read_n(rl, more, more, 1, 0, &n);
      if (rret < 1)
        return rret;
    }
    rl->rstate = 240;
    thisrr->input = &(rl->packet[5]);
    thisrr->data = thisrr->input;
    thisrr->orig_len = thisrr->length;
    num_recs++;
    rl->packet_length = 0;
    rl->is_first_record = 0;
  } while (num_recs < max_recs && thisrr->type == 23 && ((rl)->version == 770 || (rl)->version == 771 || (rl)->version == 256 || (rl)->version == 65279 || (rl)->version == 65277) && rl->enc_ctx != ((void *)0) && (EVP_CIPHER_get_flags(EVP_CIPHER_CTX_get0_cipher(rl->enc_ctx)) & 8388608) != 0 && tls_record_app_data_waiting(rl));
  if (num_recs == 1 && thisrr->type == 20 && rl->version == 772 && rl->is_first_handshake) {
    if (thisrr->length != 1 || thisrr->data[0] != 1) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 717, __func__), ossl_rlayer_fatal)((rl), (10), (260), ((void *)0));
      return -2;
    }
    if (rl->msg_callback != ((void *)0))
      rl->msg_callback(0, 772, 20, thisrr->data, 1, rl->cbarg);
    thisrr->type = 22;
    if (++(rl->empty_record_count) > 32) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 730, __func__), ossl_rlayer_fatal)((rl), (10), (262), ((void *)0));
      return -2;
    }
    rl->num_recs = 0;
    rl->curr_rec = 0;
    rl->num_released = 0;
    return 1;
  }
  if (rl->md_ctx != ((void *)0)) {
    const EVP_MD * tmpmd = EVP_MD_CTX_get0_md(rl->md_ctx);
    if (tmpmd != ((void *)0)) {
      imac_size = EVP_MD_get_size(tmpmd);
      if (!__builtin_expect(!!((imac_size > 0 && imac_size <= 64) != 0), 1)) {
        (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 746, __func__), ossl_rlayer_fatal)((rl), (80), ((6 | (2 << 18L))), ((void *)0));
        return -2;
      }
      mac_size = (size_t)imac_size;
    }
  }
  if (rl->use_etm && rl->md_ctx != ((void *)0)) {
    unsigned char * mac;
    for (j = 0; j < num_recs; j++) {
      thisrr = &rr[j];
      if (thisrr->length < mac_size) {
        (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 764, __func__), ossl_rlayer_fatal)((rl), (50), (160), ((void *)0));
        return -2;
      }
      thisrr->length -= mac_size;
      mac = thisrr->data + thisrr->length;
      i = rl->funcs->mac(rl, thisrr, md, 0);
      if (i == 0 || CRYPTO_memcmp(md, mac, mac_size) != 0) {
        (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 772, __func__), ossl_rlayer_fatal)((rl), (20), (281), ((void *)0));
        return -2;
      }
    }
    mac_size = 0;
  }
  if (mac_size > 0) {
    macbufs = CRYPTO_calloc(num_recs, (sizeof((*macbufs))), "ssl/record/methods/tls_common.c", 784);
    if (macbufs == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 786, __func__), ossl_rlayer_fatal)((rl), (80), ((15 | (2 << 18L))), ((void *)0));
      return -2;
    }
  }
  ERR_set_mark();
  enc_err = rl->funcs->cipher(rl, rr, num_recs, 0, macbufs, mac_size);
  if (enc_err == 0) {
    if (rl->alert != -1) {
      ERR_clear_last_mark();
      goto end;
    }
    if (num_recs == 1 && rl->skip_early_data != ((void *)0) && rl->skip_early_data(rl->cbarg)) {
      ERR_pop_to_mark();
      thisrr = &rr[0];
      if (!rlayer_early_data_count_ok(rl, thisrr->length, ((6 * (16 + 1)) + 2), 0)) {
        goto end;
      }
      thisrr->length = 0;
      rl->num_recs = 0;
      rl->curr_rec = 0;
      rl->num_released = 0;
      rl->sequence = 0;
      ret = 1;
      goto end;
    }
    ERR_clear_last_mark();
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 839, __func__), ossl_rlayer_fatal)((rl), (20), (281), ((void *)0));
    goto end;
  } else {
    ERR_clear_last_mark();
  }
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      BIO_printf(trc_out, "dec %zu\x0a", rr[0].length);
      BIO_dump_indent(trc_out, rr[0].data, (int)rr[0].length, 4);
    }
  } while (0);
  if (rl->enc_ctx != ((void *)0) && !rl->use_etm && EVP_MD_CTX_get0_md(rl->md_ctx) != ((void *)0)) {
    for (j = 0; j < num_recs; j++) {
      unsigned char * thismb = macbufs[j];
      thisrr = &rr[j];
      i = rl->funcs->mac(rl, thisrr, md, 0);
      if (i == 0 || thismb == ((void *)0) || CRYPTO_memcmp(md, thismb, (size_t)mac_size) != 0)
        enc_err = 0;
      if (thisrr->length > (16384 + 1024) + mac_size)
        enc_err = 0;
    }
  }
  if (enc_err == 0) {
    if (rl->alert != -1) {
      goto end;
    }
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 887, __func__), ossl_rlayer_fatal)((rl), (20), (281), ((void *)0));
    goto end;
  }
  for (j = 0; j < num_recs; j++) {
    thisrr = &rr[j];
    if (!rl->funcs->post_process_record(rl, thisrr)) {
      goto end;
    }
    if (rl->max_frag_len != 16384 && thisrr->length > rl->max_frag_len) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 911, __func__), ossl_rlayer_fatal)((rl), (22), (146), ((void *)0));
      goto end;
    }
    thisrr->off = 0;
    if (thisrr->length == 0) {
      if (++(rl->empty_record_count) > 32) {
        (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 928, __func__), ossl_rlayer_fatal)((rl), (10), (298), ((void *)0));
        goto end;
      }
    } else {
      rl->empty_record_count = 0;
    }
  }
  if (rl->level == 1) {
    thisrr = &rr[0];
    if (thisrr->type == 23 && !rlayer_early_data_count_ok(rl, thisrr->length, 0, 0)) {
      goto end;
    }
  }
  rl->num_recs = num_recs;
  rl->curr_rec = 0;
  rl->num_released = 0;
  ret = 1;
  end:
  if (macbufs != ((void *)0))
    CRYPTO_free(macbufs, "ssl/record/methods/tls_common.c", 951);
  return ret;
}

c_fn int tls_default_validate_record_header(OSSL_RECORD_LAYER * rl, TLS_RL_RECORD * rec) {
  size_t len = ((256 + 64) + (16384 + 1024));
  if (rec->rec_version != rl->version) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 962, __func__), ossl_rlayer_fatal)((rl), (70), (267), ((void *)0));
    return 0;
  }
  if (rl->compctx == ((void *)0))
    len -= 1024;
  if (rec->length > len) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 977, __func__), ossl_rlayer_fatal)((rl), (22), (150), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int tls_do_compress(OSSL_RECORD_LAYER * rl, TLS_RL_RECORD * wr) {
  int i;
  i = COMP_compress_block(rl->compctx, wr->data, (int)(wr->length + 1024), wr->input, (int)wr->length);
  if (i < 0)
    return 0;
  wr->length = i;
  wr->input = wr->data;
  return 1;
}

c_fn int tls_do_uncompress(OSSL_RECORD_LAYER * rl, TLS_RL_RECORD * rec) {
  int i;
  if (rec->comp == ((void *)0)) {
    rec->comp = (unsigned char *)CRYPTO_malloc(((256 + 64) + (16384 + 1024)), "ssl/record/methods/tls_common.c", 1010);
  }
  if (rec->comp == ((void *)0))
    return 0;
  i = COMP_expand_block(rl->compctx, rec->comp, 16384, rec->data, (int)rec->length);
  if (i < 0)
    return 0;
  else
    rec->length = i;
  rec->data = rec->comp;
  return 1;
}

c_fn int tls_default_post_process_record(OSSL_RECORD_LAYER * rl, TLS_RL_RECORD * rec) {
  if (rl->compctx != ((void *)0)) {
    if (rec->length > (16384 + 1024)) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1034, __func__), ossl_rlayer_fatal)((rl), (22), (140), ((void *)0));
      return 0;
    }
    if (!tls_do_uncompress(rl, rec)) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1039, __func__), ossl_rlayer_fatal)((rl), (30), (107), ((void *)0));
      return 0;
    }
  }
  if (rec->length > 16384) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1045, __func__), ossl_rlayer_fatal)((rl), (22), (146), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int tls13_common_post_process_record(OSSL_RECORD_LAYER * rl, TLS_RL_RECORD * rec) {
  if (rec->type != 23 && rec->type != 21 && rec->type != 22 && (!rl->isdtls || rec->type != 26)) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1059, __func__), ossl_rlayer_fatal)((rl), (10), (443), ((void *)0));
    return 0;
  }
  if (rl->msg_callback != ((void *)0)) {
    unsigned char ctype = (unsigned char)rec->type;
    rl->msg_callback(0, rl->version, 257, &ctype, 1, rl->cbarg);
  }
  if ((rec->type == 22 || rec->type == 21) && rec->length == 0) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1076, __func__), ossl_rlayer_fatal)((rl), (10), (271), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int tls_read_record(OSSL_RECORD_LAYER * rl, void * * rechandle, int * rversion, uint8_t * type, const unsigned char * * data, size_t * datalen, uint64_t * epoch, uint64_t * seq_num) {
  TLS_RL_RECORD * rec;
  while (rl->curr_rec >= rl->num_recs) {
    int ret;
    if (rl->num_released != rl->num_recs) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1099, __func__), ossl_rlayer_fatal)((rl), (80), (321), ((void *)0));
      return -2;
    }
    ret = rl->funcs->get_more_records(rl);
    if (ret != 1)
      return ret;
  }
  rec = &rl->rrec[rl->curr_rec++];
  *rechandle = rec;
  *rversion = rec->rec_version;
  *type = rec->type;
  *data = rec->data + rec->off;
  *datalen = rec->length;
  if (rl->isdtls) {
    *epoch = rec->epoch;
    *seq_num = rec->seq_num;
  }
  return 1;
}

c_fn int tls_release_record(OSSL_RECORD_LAYER * rl, void * rechandle, size_t length) {
  TLS_RL_RECORD * rec = &rl->rrec[rl->num_released];
  if (!__builtin_expect(!!((rl->num_released < rl->curr_rec) != 0), 1) || !__builtin_expect(!!((rechandle == rec) != 0), 1)) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1135, __func__), ossl_rlayer_fatal)((rl), (80), (317), ((void *)0));
    return -2;
  }
  if (rec->length < length) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1141, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -2;
  }
  if ((rl->options & ((uint64_t)1 << (uint64_t)1)) != 0)
    OPENSSL_cleanse(rec->data + rec->off, length);
  rec->off += length;
  rec->length -= length;
  if (rec->length > 0)
    return 1;
  rl->num_released++;
  if (rl->curr_rec == rl->num_released && (rl->mode & 16U) != 0 && ((&rl->rbuf)->left) == 0)
    tls_release_read_buffer(rl);
  return 1;
}

c_fn int tls_set_options(OSSL_RECORD_LAYER * rl, const OSSL_PARAM * options) {
  struct tls_set_options_params_st prms;
  const OSSL_PARAM * p;
  if (!tls_set_options_params_decoder(options, &prms))
    return 0;
  p = prms.options;
  if (p != ((void *)0) && !OSSL_PARAM_get_uint64(p, &rl->options)) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1174, __func__), ERR_set_error)((20), (316), ((void *)0));
    return 0;
  }
  p = prms.mode;
  if (p != ((void *)0) && !OSSL_PARAM_get_uint32(p, &rl->mode)) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1180, __func__), ERR_set_error)((20), (316), ((void *)0));
    return 0;
  }
  if (rl->direction == 0) {
    p = prms.rbuf_len;
    if (p != ((void *)0) && !OSSL_PARAM_get_size_t(p, &rl->rbuf.default_len)) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1187, __func__), ERR_set_error)((20), (316), ((void *)0));
      return 0;
    }
  } else {
    p = prms.blockpad;
    if (p != ((void *)0) && !OSSL_PARAM_get_size_t(p, &rl->block_padding)) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1193, __func__), ERR_set_error)((20), (316), ((void *)0));
      return 0;
    }
    p = prms.hspad;
    if (p != ((void *)0) && !OSSL_PARAM_get_size_t(p, &rl->hs_padding)) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1198, __func__), ERR_set_error)((20), (316), ((void *)0));
      return 0;
    }
  }
  if (rl->level == 3) {
    p = prms.readahead;
    if (p != ((void *)0) && !OSSL_PARAM_get_int(p, &rl->read_ahead)) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1212, __func__), ERR_set_error)((20), (316), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_fn int tls_int_new_record_layer(OSSL_LIB_CTX * libctx, const char * propq, int vers, int role, int direction, int level, const EVP_CIPHER * ciph, size_t taglen, const EVP_MD * md, COMP_METHOD * comp, BIO * prev, BIO * transport, BIO * next, const OSSL_PARAM * settings, const OSSL_PARAM * options, const OSSL_DISPATCH * fns, void * cbarg, OSSL_RECORD_LAYER * * retrl) {
  OSSL_RECORD_LAYER * rl = CRYPTO_zalloc((sizeof((*rl))), "ssl/record/methods/tls_common.c", 1229);
  const OSSL_PARAM * p;
  *retrl = ((void *)0);
  if (rl == ((void *)0))
    return -2;
  rl->max_frag_len = 16384;
  rl->curr_mtu = 0;
  if (settings != ((void *)0)) {
    for (p = settings; p->key != ((void *)0); p++) {
      if (strcmp(p->key, "use_etm") == 0) {
        if (!OSSL_PARAM_get_int(p, &rl->use_etm)) {
          (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1250, __func__), ERR_set_error)((20), (316), ((void *)0));
          goto err;
        }
      } else
        if (strcmp(p->key, "max_frag_len") == 0) {
          if (!OSSL_PARAM_get_uint(p, &rl->max_frag_len)) {
            (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1257, __func__), ERR_set_error)((20), (316), ((void *)0));
            goto err;
          }
        } else
          if (strcmp(p->key, "max_early_data") == 0) {
            if (!OSSL_PARAM_get_uint32(p, &rl->max_early_data)) {
              (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1264, __func__), ERR_set_error)((20), (316), ((void *)0));
              goto err;
            }
          } else
            if (strcmp(p->key, "stream_mac") == 0) {
              if (!OSSL_PARAM_get_int(p, &rl->stream_mac)) {
                (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1271, __func__), ERR_set_error)((20), (316), ((void *)0));
                goto err;
              }
            } else
              if (strcmp(p->key, "tlstree") == 0) {
                if (!OSSL_PARAM_get_int(p, &rl->tlstree)) {
                  (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1278, __func__), ERR_set_error)((20), (316), ((void *)0));
                  goto err;
                }
              } else {
                (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1282, __func__), ERR_set_error)((20), (323), ((void *)0));
                goto err;
              }
    }
  }
  rl->libctx = libctx;
  rl->propq = propq;
  rl->version = vers;
  rl->role = role;
  rl->direction = direction;
  rl->level = level;
  rl->taglen = taglen;
  rl->md = md;
  rl->alert = -1;
  rl->rstate = 240;
  if (level == 0)
    rl->is_first_record = 1;
  if (!tls_set1_bio(rl, transport))
    goto err;
  if (prev != ((void *)0) && !BIO_up_ref(prev))
    goto err;
  rl->prev = prev;
  if (next != ((void *)0) && !BIO_up_ref(next))
    goto err;
  rl->next = next;
  rl->cbarg = cbarg;
  if (fns != ((void *)0)) {
    for (; fns->function_id != 0; fns++) {
      switch (fns->function_id) {
      case 1:
        rl->skip_early_data = OSSL_FUNC_rlayer_skip_early_data(fns);
      break;
      case 2:
        rl->msg_callback = OSSL_FUNC_rlayer_msg_callback(fns);
      break;
      case 3:
        rl->security = OSSL_FUNC_rlayer_security(fns);
      break;
      case 4:
        rl->padding = OSSL_FUNC_rlayer_padding(fns);
      break;
      case 5:
        rl->get_urxe_packet = OSSL_FUNC_rlayer_get_urxe_packet(fns);
      break;
      case 6:
        rl->release_urxe_packet = OSSL_FUNC_rlayer_release_urxe_packet(fns);
      break;
      case 7:
        rl->block_for_write = OSSL_FUNC_rlayer_block_for_write(fns);
      break;
      default:
        break;
      }
    }
  }
  if (!tls_set_options(rl, options)) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1348, __func__), ERR_set_error)((20), (316), ((void *)0));
    goto err;
  }
  if ((rl->options & ((uint64_t)1 << (uint64_t)11)) == 0 && rl->version == 769 && !EVP_CIPHER_is_a(ciph, "NULL") && !EVP_CIPHER_is_a(ciph, "RC4")) {
    rl->need_empty_fragments = 1;
  }
  *retrl = rl;
  return 1;
  err:
  tls_int_free(rl);
  return -2;
}

c_fn static int tls_new_record_layer(OSSL_LIB_CTX * libctx, const char * propq, int vers, int role, int direction, int level, uint64_t epoch, unsigned char * secret, size_t secretlen, unsigned char * snkey, unsigned char * key, size_t keylen, unsigned char * iv, size_t ivlen, unsigned char * mackey, size_t mackeylen, const EVP_CIPHER * snciph, const EVP_CIPHER * ciph, size_t taglen, int mactype, const EVP_MD * md, COMP_METHOD * comp, const EVP_MD * kdfdigest, BIO * prev, BIO * transport, BIO * next, int use_urxe, const OSSL_PARAM * settings, const OSSL_PARAM * options, const OSSL_DISPATCH * fns, void * cbarg, void * rlarg, OSSL_RECORD_LAYER * * retrl) {
  int ret;
  ret = tls_int_new_record_layer(libctx, propq, vers, role, direction, level, ciph, taglen, md, comp, prev, transport, next, settings, options, fns, cbarg, retrl);
  if (ret != 1)
    return ret;
  switch (vers) {
  case 65536:
    (*retrl)->funcs = &tls_any_funcs;
  break;
  case 772:
    (*retrl)->funcs = &tls_1_3_funcs;
  break;
  case 771:
  case 770:
  case 769:
    (*retrl)->funcs = &tls_1_funcs;
  break;
  default:
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1412, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  ret = -2;
  goto err;
  }
  ret = (*retrl)->funcs->set_crypto_state(*retrl, level, snkey, key, keylen, iv, ivlen, mackey, mackeylen, snciph, ciph, taglen, mactype, md, comp);
  err:
  if (ret != 1) {
    tls_int_free(*retrl);
    *retrl = ((void *)0);
  }
  return ret;
}

c_fn static void tls_int_free(OSSL_RECORD_LAYER * rl) {
  BIO_free(rl->prev);
  BIO_free_all(rl->bio);
  BIO_free(rl->next);
  ossl_tls_buffer_release(&rl->rbuf);
  tls_release_write_buffer(rl);
  EVP_CIPHER_CTX_free(rl->enc_ctx);
  EVP_CIPHER_CTX_free(rl->sn_enc_ctx);
  EVP_MAC_CTX_free(rl->mac_ctx);
  EVP_MD_CTX_free(rl->md_ctx);
  COMP_CTX_free(rl->compctx);
  CRYPTO_free(rl->iv, "ssl/record/methods/tls_common.c", 1446);
  CRYPTO_free(rl->nonce, "ssl/record/methods/tls_common.c", 1447);
  TLS_RL_RECORD_release(rl->rrec, 32);
  CRYPTO_free(rl, "ssl/record/methods/tls_common.c", 1451);
}

c_fn int tls_free(OSSL_RECORD_LAYER * rl) {
  TLS_BUFFER * rbuf;
  size_t left;
  size_t written;
  int ret = 1;
  if (rl == ((void *)0))
    return 1;
  rbuf = &rl->rbuf;
  left = ((rbuf)->left);
  if (left > 0) {
    ret = BIO_write_ex(rl->next, rbuf->buf + rbuf->offset, left, &written);
  }
  tls_int_free(rl);
  return ret;
}

c_fn int tls_unprocessed_read_pending(OSSL_RECORD_LAYER * rl) {
  return ((&rl->rbuf)->left) != 0;
}

c_fn int tls_processed_read_pending(OSSL_RECORD_LAYER * rl) {
  return rl->curr_rec < rl->num_recs;
}

c_fn size_t tls_app_data_pending(OSSL_RECORD_LAYER * rl) {
  size_t i;
  size_t num = 0;
  for (i = rl->curr_rec; i < rl->num_recs; i++) {
    if (rl->rrec[i].type != 23)
      return num;
    num += rl->rrec[i].length;
  }
  return num;
}

c_fn size_t tls_get_max_records_default(OSSL_RECORD_LAYER * rl, uint8_t type, size_t len, size_t maxfrag, size_t * preffrag) {
  if (rl->max_pipelines > 0 && rl->enc_ctx != ((void *)0) && (EVP_CIPHER_get_flags(EVP_CIPHER_CTX_get0_cipher(rl->enc_ctx)) & 8388608) != 0 && ((rl)->version == 770 || (rl)->version == 771 || (rl)->version == 256 || (rl)->version == 65279 || (rl)->version == 65277)) {
    size_t pipes;
    if (len == 0)
      return 1;
    pipes = ((len - 1) / *preffrag) + 1;
    return (pipes < rl->max_pipelines) ? pipes : rl->max_pipelines;
  }
  return 1;
}

c_fn size_t tls_get_max_records(OSSL_RECORD_LAYER * rl, uint8_t type, size_t len, size_t maxfrag, size_t * preffrag) {
  return rl->funcs->get_max_records(rl, type, len, maxfrag, preffrag);
}

c_fn int tls_allocate_write_buffers_default(OSSL_RECORD_LAYER * rl, OSSL_RECORD_TEMPLATE * templates, size_t numtempl, size_t * prefix) {
  if (!tls_setup_write_buffer(rl, numtempl, 0, 0)) {
    return 0;
  }
  return 1;
}

c_fn size_t tls_get_record_body_alignment_offset(OSSL_RECORD_LAYER * rl, const unsigned char * rec) {
  size_t alignoffset = 0;
  size_t headersize = tls_get_record_header_len(rl);
  alignoffset = (size_t)rec;
  alignoffset += headersize;
  alignoffset = 8 - 1 - ((alignoffset - 1) % 8);
  return alignoffset;
}

c_fn int tls_initialise_write_packets_default(OSSL_RECORD_LAYER * rl, OSSL_RECORD_TEMPLATE * templates, size_t numtempl, OSSL_RECORD_TEMPLATE * prefixtempl, WPACKET * pkt, TLS_BUFFER * bufs, size_t * wpinited) {
  WPACKET * thispkt;
  size_t j;
  size_t align;
  TLS_BUFFER * wb;
  for (j = 0; j < numtempl; j++) {
    thispkt = &pkt[j];
    wb = &bufs[j];
    wb->type = templates[j].type;
    align = tls_get_record_body_alignment_offset(rl, ((wb)->buf));
    ((wb)->offset = (align));
    if (!WPACKET_init_static_len(thispkt, ((wb)->buf), ((wb)->len), 0)) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1583, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    (*wpinited)++;
    if (!WPACKET_allocate_bytes(thispkt, align, ((void *)0))) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1588, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_fn int tls_prepare_record_header_default(OSSL_RECORD_LAYER * rl, WPACKET * thispkt, OSSL_RECORD_TEMPLATE * templ, uint8_t rectype, unsigned char * * recdata) {
  size_t maxcomplen;
  *recdata = ((void *)0);
  maxcomplen = templ->buflen;
  if (rl->compctx != ((void *)0))
    maxcomplen += 1024;
  if (!WPACKET_put_bytes__((thispkt), (rectype), 1) || !WPACKET_put_bytes__((thispkt), (templ->version), 2) || !WPACKET_start_sub_packet_len__((thispkt), 2) || (rl->eivlen > 0 && !WPACKET_allocate_bytes(thispkt, rl->eivlen, ((void *)0))) || (maxcomplen > 0 && !WPACKET_reserve_bytes(thispkt, maxcomplen, recdata))) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1618, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int tls_prepare_for_encryption_default(OSSL_RECORD_LAYER * rl, size_t mac_size, WPACKET * thispkt, TLS_RL_RECORD * thiswr) {
  size_t len;
  unsigned char * recordstart;
  if (!rl->use_etm && mac_size != 0) {
    unsigned char * mac;
    if (!WPACKET_allocate_bytes(thispkt, mac_size, &mac) || !rl->funcs->mac(rl, thiswr, mac, 1)) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1644, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
  }
  if (!WPACKET_reserve_bytes(thispkt, (16 + 64) - mac_size, ((void *)0)) || !WPACKET_get_length(thispkt, &len)) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1661, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  recordstart = WPACKET_get_curr(thispkt) - len;
  ((thiswr)->data = (recordstart));
  ((thiswr)->input = (thiswr)->data);
  ((thiswr)->length = (len));
  return 1;
}

c_fn int tls_post_encryption_processing_default(OSSL_RECORD_LAYER * rl, size_t mac_size, OSSL_RECORD_TEMPLATE * thistempl, WPACKET * thispkt, TLS_RL_RECORD * thiswr) {
  size_t origlen;
  size_t len;
  unsigned char * recordstart;
  size_t rechdrlen;
  size_t written;
  if (!WPACKET_get_length(thispkt, &origlen) || !__builtin_expect(!!((origlen + (16 + 64) - mac_size >= thiswr->length) != 0), 1) || origlen > thiswr->length || (thiswr->length > origlen && !WPACKET_allocate_bytes(thispkt, thiswr->length - origlen, ((void *)0)))) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1697, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (rl->use_etm && mac_size != 0) {
    unsigned char * mac;
    if (!WPACKET_allocate_bytes(thispkt, mac_size, &mac) || !rl->funcs->mac(rl, thiswr, mac, 1)) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1705, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    ((thiswr)->length += (mac_size));
  }
  if (!WPACKET_get_length(thispkt, &len) || !WPACKET_close(thispkt) || !WPACKET_get_total_written(thispkt, &written)) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1715, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  recordstart = WPACKET_get_curr(thispkt) - written;
  recordstart += tls_get_record_body_alignment_offset(rl, recordstart);
  if (rl->isdtls)
    rechdrlen = dtls_get_rec_header_size(*recordstart);
  else
    rechdrlen = 5;
  if (rl->isdtls && (((*recordstart) & 224) == 32)) {
    size_t seqnumlen = (((*recordstart) & 8) == 8) ? 2 : 1;
    if (!__builtin_expect(!!((1 + seqnumlen <= rechdrlen) != 0), 1) || (rl->sn_enc_ctx != ((void *)0) && !dtls_crypt_sequence_number(rl->sn_enc_ctx, recordstart + 1, seqnumlen, recordstart + rechdrlen))) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1734, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
  }
  if (rl->msg_callback != ((void *)0)) {
    const int version1_3 = rl->isdtls ? 65276 : 772;
    rl->msg_callback(1, thiswr->rec_version, 256, recordstart, rechdrlen, rl->cbarg);
    if (rl->version == version1_3 && rl->enc_ctx != ((void *)0)) {
      unsigned char ctype = thistempl->type;
      rl->msg_callback(1, thiswr->rec_version, 257, &ctype, 1, rl->cbarg);
    }
  }
  if (!WPACKET_finish(thispkt)) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1754, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  ((thiswr)->length += (rechdrlen));
  return 1;
}

c_fn int tls_write_records_default(OSSL_RECORD_LAYER * rl, OSSL_RECORD_TEMPLATE * templates, size_t numtempl) {
  WPACKET pkt[33];
  TLS_RL_RECORD wr[33];
  WPACKET * thispkt;
  TLS_RL_RECORD * thiswr;
  int mac_size = 0;
  int ret = 0;
  size_t wpinited = 0;
  size_t j;
  size_t prefix = 0;
  OSSL_RECORD_TEMPLATE prefixtempl;
  OSSL_RECORD_TEMPLATE * thistempl;
  if (rl->md_ctx != ((void *)0) && EVP_MD_CTX_get0_md(rl->md_ctx) != ((void *)0)) {
    mac_size = EVP_MD_CTX_get_size_ex(rl->md_ctx);
    if (mac_size < 0) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1780, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
  }
  if (!rl->funcs->allocate_write_buffers(rl, templates, numtempl, &prefix)) {
    goto err;
  }
  if (!rl->funcs->initialise_write_packets(rl, templates, numtempl, &prefixtempl, pkt, rl->wbuf, &wpinited)) {
    goto err;
  }
  memset(wr, 0, (sizeof((wr))));
  for (j = 0; j < numtempl + prefix; j++) {
    unsigned char * compressdata = ((void *)0);
    uint8_t rectype;
    thispkt = &pkt[j];
    thiswr = &wr[j];
    thistempl = (j < prefix) ? &prefixtempl : &templates[j - prefix];
    if (rl->funcs->get_record_type != ((void *)0))
      rectype = rl->funcs->get_record_type(rl, thistempl);
    else
      rectype = thistempl->type;
    ((thiswr)->type = (rectype));
    ((thiswr)->rec_version = (thistempl->version));
    if (!rl->funcs->prepare_record_header(rl, thispkt, thistempl, rectype, &compressdata)) {
      goto err;
    }
    ((thiswr)->data = (compressdata));
    ((thiswr)->length = (thistempl->buflen));
    ((thiswr)->input = ((unsigned char *)thistempl->buf));
    if (rl->compctx != ((void *)0)) {
      if (!tls_do_compress(rl, thiswr) || !WPACKET_allocate_bytes(thispkt, thiswr->length, ((void *)0))) {
        (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1840, __func__), ossl_rlayer_fatal)((rl), (80), (141), ((void *)0));
        goto err;
      }
    } else
      if (compressdata != ((void *)0)) {
        if (!WPACKET_memcpy(thispkt, thiswr->input, thiswr->length)) {
          (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1845, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
          goto err;
        }
        ((&wr[j])->input = (&wr[j])->data);
      }
    if (rl->funcs->add_record_padding != ((void *)0) && !rl->funcs->add_record_padding(rl, thistempl, thispkt, thiswr)) {
      goto err;
    }
    if (!rl->funcs->prepare_for_encryption(rl, mac_size, thispkt, thiswr)) {
      goto err;
    }
  }
  if (prefix) {
    if (rl->funcs->cipher(rl, wr, 1, 1, ((void *)0), mac_size) < 1) {
      if (rl->alert == -1) {
        (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1867, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      }
      goto err;
    }
  }
  if (rl->funcs->cipher(rl, wr + prefix, numtempl, 1, ((void *)0), mac_size) < 1) {
    if (rl->alert == -1) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1875, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    }
    goto err;
  }
  for (j = 0; j < numtempl + prefix; j++) {
    thispkt = &pkt[j];
    thiswr = &wr[j];
    thistempl = (j < prefix) ? &prefixtempl : &templates[j - prefix];
    if (!rl->funcs->post_encryption_processing(rl, mac_size, thistempl, thispkt, thiswr)) {
      goto err;
    }
    ((&rl->wbuf[j])->left = (((thiswr)->length)));
  }
  ret = 1;
  err:
  for (j = 0; j < wpinited; j++)
    WPACKET_cleanup(&pkt[j]);
  return ret;
}

c_fn int tls_write_records(OSSL_RECORD_LAYER * rl, OSSL_RECORD_TEMPLATE * templates, size_t numtempl) {
  if (!__builtin_expect(!!((rl->nextwbuf >= rl->numwpipes || ((&rl->wbuf[rl->nextwbuf])->left) == 0) != 0), 1)) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1908, __func__), ossl_rlayer_fatal)((rl), (80), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -2;
  }
  if (!rl->funcs->write_records(rl, templates, numtempl)) {
    return -2;
  }
  rl->nextwbuf = 0;
  return tls_retry_write_records(rl);
}

c_fn int tls_retry_write_records(OSSL_RECORD_LAYER * rl) {
  int i;
  int ret;
  TLS_BUFFER * thiswb;
  size_t tmpwrit = 0;
  size_t left;
  if (rl->nextwbuf >= rl->numwpipes)
    return 1;
  for (; ; ) {
    thiswb = &rl->wbuf[rl->nextwbuf];
    left = ((thiswb)->left);
    (*__errno_location()) = 0;
    if (rl->bio != ((void *)0)) {
      if (rl->funcs->prepare_write_bio != ((void *)0)) {
        ret = rl->funcs->prepare_write_bio(rl, thiswb->type);
        if (ret != 1)
          return ret;
      }
      if (rl->isdtls && BIO_ADDR_family(&rl->peer) != 0) {
        BIO_MSG msg;
        size_t processed = 0;
        memset(&msg, 0, (sizeof((msg))));
        msg.data = (char *)&(((thiswb)->buf)[((thiswb)->offset)]);
        msg.data_len = left;
        msg.peer = &rl->peer;
        ERR_set_mark();
        if (BIO_sendmmsg(rl->bio, &msg, (sizeof((msg))), 1, 0, &processed) && processed == 1) {
          ERR_clear_last_mark();
          tmpwrit = msg.data_len;
          ret = 1;
          i = (int)tmpwrit;
        } else {
          unsigned long err = ERR_peek_last_error();
          if (BIO_err_is_non_fatal(err)) {
            ERR_pop_to_mark();
            if (rl->block_for_write != ((void *)0) && rl->block_for_write(rl->cbarg))
              continue;
            ret = 0;
            i = 0;
            tmpwrit = 0;
          } else {
            ERR_clear_last_mark();
            (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 1994, __func__), ERR_set_error)(2, (*__errno_location()), "tls_retry_write_records BIO_sendmmsg failure");
            ret = -2;
            i = -1;
          }
        }
      } else {
        i = BIO_write(rl->bio, (char *)&(((thiswb)->buf)[((thiswb)->offset)]), (unsigned int)left);
        if (i >= 0) {
          tmpwrit = i;
          if (i == 0 && left != 0) {
            if (BIO_test_flags(rl->bio, 8)) {
              ret = 0;
            } else {
              ret = -2;
            }
          } else {
            ret = 1;
          }
        } else {
          if (BIO_test_flags(rl->bio, 8)) {
            ret = 0;
          } else {
            (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 2026, __func__), ERR_set_error)(2, (*__errno_location()), "tls_retry_write_records failure");
            ret = -2;
          }
        }
      }
    } else {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 2033, __func__), ossl_rlayer_fatal)((rl), (80), (128), ((void *)0));
      ret = -2;
      i = -1;
    }
    if (i >= 0 && tmpwrit == left) {
      ((thiswb)->left = (0));
      ((thiswb)->offset += (tmpwrit));
      if (++(rl->nextwbuf) < rl->numwpipes)
        continue;
      if (rl->nextwbuf == rl->numwpipes && (rl->mode & 16U) != 0)
        tls_release_write_buffer(rl);
      return 1;
    } else
      if (i <= 0) {
        if (((thiswb)->app_buffer) && (rl->mode & 2U) != 0) {
          unsigned char * buf;
          left = ((thiswb)->left);
          buf = CRYPTO_malloc(left, "ssl/record/methods/tls_common.c", 2066);
          if (buf == ((void *)0)) {
            (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 2068, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
            return -2;
          }
          memcpy(buf, ((thiswb)->buf) + ((thiswb)->offset), left);
          ((thiswb)->buf = (buf));
          ((thiswb)->offset = (0));
          ((thiswb)->app_buffer = (0));
        }
        if (rl->isdtls) {
          ((thiswb)->left = (0));
          if (++(rl->nextwbuf) == rl->numwpipes && (rl->mode & 16U) != 0)
            tls_release_write_buffer(rl);
        }
        return ret;
      }
    ((thiswb)->offset += (tmpwrit));
    ((thiswb)->left -= (tmpwrit));
  }
}

c_fn int tls_get_alert_code(OSSL_RECORD_LAYER * rl) {
  return rl->alert;
}

c_fn int tls_set1_bio(OSSL_RECORD_LAYER * rl, BIO * bio) {
  if (bio != ((void *)0) && !BIO_up_ref(bio))
    return 0;
  BIO_free_all(rl->bio);
  rl->bio = bio;
  return 1;
}

c_fn int tls_set1_peer(OSSL_RECORD_LAYER * rl, const BIO_ADDR * peer) {
  if (!rl->isdtls) {
    return 1;
  }
  if (peer != ((void *)0))
    return BIO_ADDR_copy(&rl->peer, peer);
  BIO_ADDR_clear(&rl->peer);
  return 1;
}

c_fn void tls_set_use_urxe(OSSL_RECORD_LAYER * rl, int use_urxe) {
  rl->use_urxe = use_urxe;
}

c_fn size_t tls_get_record_header_len(OSSL_RECORD_LAYER * rl) {
  size_t headerlen;
  if (rl->isdtls) {
    if (rl->version == 65276 && rl->epoch > 0)
      headerlen = 5;
    else
      headerlen = 13;
  } else {
    headerlen = 5;
  }
  return headerlen;
}

c_fn int tls_default_set_protocol_version(OSSL_RECORD_LAYER * rl, int version) {
  if (rl->version != version)
    return 0;
  return 1;
}

c_fn int tls_set_protocol_version(OSSL_RECORD_LAYER * rl, int version) {
  return rl->funcs->set_protocol_version(rl, version);
}

c_fn void tls_set_plain_alerts(OSSL_RECORD_LAYER * rl, int allow) {
  rl->allow_plain_alerts = allow;
}

c_fn void tls_set_first_handshake(OSSL_RECORD_LAYER * rl, int first) {
  rl->is_first_handshake = first;
}

c_fn void tls_set_max_pipelines(OSSL_RECORD_LAYER * rl, size_t max_pipelines) {
  rl->max_pipelines = max_pipelines;
  if (max_pipelines > 1)
    rl->read_ahead = 1;
}

c_fn void tls_get_state(OSSL_RECORD_LAYER * rl, const char * * shortstr, const char * * longstr) {
  const char * shrt;
  const char * lng;
  switch (rl->rstate) {
  case 240:
    shrt = "RH";
  lng = "read header";
  break;
  case 241:
    shrt = "RB";
  lng = "read body";
  break;
  default:
    shrt = lng = "unknown";
  break;
  }
  if (shortstr != ((void *)0))
    *shortstr = shrt;
  if (longstr != ((void *)0))
    *longstr = lng;
}

c_fn const COMP_METHOD * tls_get_compression(OSSL_RECORD_LAYER * rl) {
  return (rl->compctx == ((void *)0)) ? ((void *)0) : COMP_CTX_get_method(rl->compctx);
}

c_fn void tls_set_max_frag_len(OSSL_RECORD_LAYER * rl, size_t max_frag_len) {
  rl->max_frag_len = (unsigned int)max_frag_len;
}

c_fn int tls_increment_sequence_ctr(OSSL_RECORD_LAYER * rl) {
  if (++rl->sequence == 0) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls_common.c", 2228, __func__), ossl_rlayer_fatal)((rl), (80), (327), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int tls_alloc_buffers(OSSL_RECORD_LAYER * rl) {
  if (rl->direction == 1) {
    if (rl->nextwbuf < rl->numwpipes)
      return 1;
    if (!tls_setup_write_buffer(rl, 1, 0, 0))
      return 0;
    ((&rl->wbuf[0])->left = (0));
    return 1;
  }
  if (rl->curr_rec < rl->num_recs || ((&rl->rbuf)->left) != 0)
    return 1;
  return tls_setup_read_buffer(rl);
}

c_fn int tls_free_buffers(OSSL_RECORD_LAYER * rl) {
  if (rl->direction == 1) {
    if (rl->nextwbuf < rl->numwpipes) {
      if (rl->nextwbuf != 0 || rl->numwpipes != 1 || ((&rl->wbuf[0])->left) != 0)
        return 0;
    }
    tls_release_write_buffer(rl);
    return 1;
  }
  if (rl->curr_rec < rl->num_recs || rl->curr_rec != rl->num_released || ((&rl->rbuf)->left) != 0 || rl->rstate == 241)
    return 0;
  return tls_release_read_buffer(rl);
}

c_global const OSSL_RECORD_METHOD ossl_tls_record_method = {
  tls_new_record_layer, tls_free, tls_unprocessed_read_pending, tls_processed_read_pending, tls_app_data_pending, tls_get_max_records, tls_write_records, tls_retry_write_records,
  tls_read_record, tls_release_record, tls_get_alert_code, tls_set1_bio, ((void *)0), ((void *)0), tls_set_protocol_version, tls_set_plain_alerts,
  tls_set_first_handshake, tls_set_max_pipelines, ((void *)0), tls_get_state, tls_set_options, tls_get_compression, tls_set_max_frag_len, ((void *)0),
  tls_increment_sequence_ctr, ((void *)0), ((void *)0), ((void *)0), ((void *)0), ((void *)0), tls_alloc_buffers, tls_free_buffers,
  ((void *)0)
};

c_tu_end sourceTU

end OpenSSL.SslRecordMethods.TlsCommon
