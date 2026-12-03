import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslEch.EchStore

open C99

c_tu_begin sourceTU "ssl/ech/ech_store.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef long __time_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_typedef __time_t time_t;

c_typedef unsigned long size_t;

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto void * OPENSSL_sk_delete(OPENSSL_STACK * st, int loc);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct X509_VERIFY_PARAM_st;

c_typedef struct X509_VERIFY_PARAM_st X509_VERIFY_PARAM;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef_fn int pem_password_cb(char *, int, int, void *);

c_fwd struct ossl_echstore_st;

c_typedef struct ossl_echstore_st OSSL_ECHSTORE;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_malloc_array(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc_array(size_t num, size_t size, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto char * CRYPTO_strndup(const char * str, size_t s, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void * CRYPTO_realloc(void * addr, size_t num, const char * file, int line);

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_proto void BIO_set_flags(BIO * b, int flags);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_typedef_fn int BIO_info_cb(BIO *, int, int);

c_struct bio_msg_st {
  void * data;
  size_t data_len;
  BIO_ADDR * peer;
  BIO_ADDR * local;
  uint64_t flags;
};

c_typedef struct bio_msg_st BIO_MSG;

c_proto BIO * BIO_new(const BIO_METHOD * type);

c_proto int BIO_free(BIO * a);

c_proto int BIO_read(BIO * b, void * data, int dlen);

c_proto int BIO_read_ex(BIO * b, void * data, size_t dlen, size_t * readbytes);

c_proto int BIO_write(BIO * b, const void * data, int dlen);

c_proto long BIO_ctrl(BIO * bp, int cmd, long larg, void * parg);

c_proto int BIO_eof(BIO * b);

c_proto BIO * BIO_push(BIO * b, BIO * append);

c_proto BIO * BIO_pop(BIO * b);

c_proto void BIO_free_all(BIO * a);

c_proto const BIO_METHOD * BIO_s_mem(void);

c_proto BIO * BIO_new_mem_buf(const void * buf, int len);

c_proto const BIO_METHOD * BIO_f_buffer(void);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto BUF_MEM * BUF_MEM_new(void);

c_proto void BUF_MEM_free(BUF_MEM * a);

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern void * memchr(const void *, int, size_t) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern void * memchr(const void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strrchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strrchr(const char * __s, int __c);

c_pp "extern unsigned long strspn(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern unsigned long strspn(const char * __s, const char * __accept);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_proto const BIO_METHOD * BIO_f_base64(void);

c_proto int EVP_PKEY_up_ref(EVP_PKEY * pkey);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto int EVP_PKEY_eq(const EVP_PKEY * a, const EVP_PKEY * b);

c_proto int EVP_PKEY_get_octet_string_param(const EVP_PKEY * pkey, const char * key_name, unsigned char * buf, size_t max_buf_sz, size_t * out_sz);

c_proto X509_VERIFY_PARAM * X509_VERIFY_PARAM_new(void);

c_proto void X509_VERIFY_PARAM_free(X509_VERIFY_PARAM * param);

c_proto int X509_VERIFY_PARAM_add1_host(X509_VERIFY_PARAM * param, const char * name, size_t namelen);

c_proto int PEM_read_bio(BIO * bp, char * * name, char * * header, unsigned char * * data, long * len);

c_proto int PEM_write_bio(BIO * bp, const char * name, const char * hdr, const unsigned char * data, long len);

c_proto extern EVP_PKEY * PEM_read_bio_PrivateKey_ex(BIO * out, EVP_PKEY * * x, pem_password_cb * cb, void * u, OSSL_LIB_CTX * libctx, const char * propq);

c_proto extern int PEM_write_bio_PrivateKey(BIO * out, const EVP_PKEY * x, const EVP_CIPHER * enc, const unsigned char * kstr, int klen, pem_password_cb * cb, void * u);

c_typedef struct {
  uint16_t kem_id;
  uint16_t kdf_id;
  uint16_t aead_id;
} OSSL_HPKE_SUITE;

c_proto int OSSL_HPKE_keygen(OSSL_HPKE_SUITE suite, unsigned char * pub, size_t * publen, EVP_PKEY * * priv, const unsigned char * ikm, size_t ikmlen, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int OSSL_HPKE_suite_check(OSSL_HPKE_SUITE suite);

c_proto int OSSL_ECHSTORE_set1_key_and_read_pem(OSSL_ECHSTORE * es, EVP_PKEY * priv, BIO * in, int for_retry);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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
c_fn static inline int WPACKET_init_len_int(WPACKET * pkt, BUF_MEM * buf, size_t lenbytes) {
  if (!__builtin_expect(!!((buf != ((void *)0)) != 0), 1))
    return 0;
  pkt->staticbuf = ((void *)0);
  pkt->buf = buf;
  pkt->maxsize = maxmaxsize(lenbytes);
  pkt->endfirst = 0;
  return wpacket_intern_init_len(pkt, lenbytes);
}

c_pp "__attribute__((unused))"
c_fn static inline int WPACKET_init_int(WPACKET * pkt, BUF_MEM * buf) {
  return WPACKET_init_len_int(pkt, buf, 0);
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

c_fn static inline const unsigned char * PACKET_data(const PACKET * pkt) {
  return pkt->curr;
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

c_fn static inline int PACKET_peek_bytes(const PACKET * pkt, const unsigned char * * data, size_t len) {
  if (PACKET_remaining(pkt) < len)
    return 0;
  *data = pkt->curr;
  return 1;
}

c_fn static inline int PACKET_get_bytes(PACKET * pkt, const unsigned char * * data, size_t len) {
  if (!PACKET_peek_bytes(pkt, data, len))
    return 0;
  packet_forward(pkt, len);
  return 1;
}

c_fn static inline int PACKET_peek_copy_bytes(const PACKET * pkt, unsigned char * data, size_t len) {
  if (PACKET_remaining(pkt) < len)
    return 0;
  memcpy(data, pkt->curr, len);
  return 1;
}

c_fn static inline int PACKET_copy_bytes(PACKET * pkt, unsigned char * data, size_t len) {
  if (!PACKET_peek_copy_bytes(pkt, data, len))
    return 0;
  packet_forward(pkt, len);
  return 1;
}

c_fn static inline int PACKET_memdup(const PACKET * pkt, unsigned char * * data, size_t * len) {
  size_t length;
  CRYPTO_free(*data, "include/internal/packet.h", 519);
  *data = ((void *)0);
  *len = 0;
  length = PACKET_remaining(pkt);
  if (length == 0)
    return 1;
  *data = CRYPTO_memdup((pkt->curr), length, "include/internal/packet.h", 528);
  if (*data == ((void *)0))
    return 0;
  *len = length;
  return 1;
}

c_fn static inline int PACKET_strndup(const PACKET * pkt, char * * data) {
  CRYPTO_free(*data, "include/internal/packet.h", 548);
  *data = CRYPTO_strndup((const char *)pkt->curr, PACKET_remaining(pkt), "include/internal/packet.h", 551);
  return (*data != ((void *)0));
}

c_fn static inline int PACKET_contains_zero_byte(const PACKET * pkt) {
  return memchr(pkt->curr, 0, pkt->remaining) != ((void *)0);
}

c_fn static inline int PACKET_forward(PACKET * pkt, size_t len) {
  if (PACKET_remaining(pkt) < len)
    return 0;
  packet_forward(pkt, len);
  return 1;
}

c_fn static inline int PACKET_get_length_prefixed_1(PACKET * pkt, PACKET * subpkt) {
  unsigned int length;
  const unsigned char * data;
  PACKET tmp = *pkt;
  if (!PACKET_get_1(&tmp, &length) || !PACKET_get_bytes(&tmp, &data, (size_t)length)) {
    return 0;
  }
  *pkt = tmp;
  subpkt->curr = data;
  subpkt->msgstart = pkt->msgstart;
  subpkt->remaining = length;
  return 1;
}

c_fn static inline int PACKET_get_length_prefixed_2(PACKET * pkt, PACKET * subpkt) {
  unsigned int length;
  const unsigned char * data;
  PACKET tmp = *pkt;
  if (!PACKET_get_net_2(&tmp, &length) || !PACKET_get_bytes(&tmp, &data, (size_t)length)) {
    return 0;
  }
  *pkt = tmp;
  subpkt->curr = data;
  subpkt->msgstart = pkt->msgstart;
  subpkt->remaining = length;
  return 1;
}

c_fn static inline int WPACKET_init(WPACKET * pkt, BUF_MEM * buf) {
  return WPACKET_init_int(pkt, buf);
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

c_fn static inline int WPACKET_put_bytes__(WPACKET * pkt, uint64_t val, size_t bytes) {
  return WPACKET_put_bytes___int(pkt, val, bytes);
}

c_fn static inline int WPACKET_memcpy(WPACKET * pkt, const void * src, size_t len) {
  return WPACKET_memcpy_int(pkt, src, len);
}

c_fn static inline int WPACKET_get_total_written(WPACKET * pkt, size_t * written) {
  return WPACKET_get_total_written_int(pkt, written);
}

c_fn static inline unsigned char * WPACKET_get_curr(WPACKET * pkt) {
  return WPACKET_get_curr_int(pkt);
}

c_fn static inline void WPACKET_cleanup(WPACKET * pkt) {
  WPACKET_cleanup_int(pkt);
}

c_struct bio_method_st {
  int type;
  char * name;
  int (*bwrite)(BIO *, const char *, size_t, size_t *);
  int (*bwrite_old)(BIO *, const char *, int);
  int (*bread)(BIO *, char *, size_t, size_t *);
  int (*bread_old)(BIO *, char *, int);
  int (*bputs)(BIO *, const char *);
  int (*bgets)(BIO *, char *, int);
  long (*ctrl)(BIO *, int, long, void *);
  int (*create)(BIO *);
  int (*destroy)(BIO *);
  long (*callback_ctrl)(BIO *, int, BIO_info_cb *);
  int (*bsendmmsg)(BIO *, BIO_MSG *, size_t, size_t, uint64_t, size_t *);
  int (*brecvmmsg)(BIO *, BIO_MSG *, size_t, size_t, uint64_t, size_t *);
};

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

c_struct ossl_echext_st {
  uint16_t type;
  uint16_t len;
  unsigned char * val;
};

c_typedef struct ossl_echext_st OSSL_ECHEXT;

c_fwd struct stack_st_OSSL_ECHEXT;

c_typedef void (*sk_OSSL_ECHEXT_freefunc)(OSSL_ECHEXT *);

c_typedef OSSL_ECHEXT * (*sk_OSSL_ECHEXT_copyfunc)(const OSSL_ECHEXT *);

c_fn static inline void sk_OSSL_ECHEXT_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OSSL_ECHEXT_freefunc freefunc = (sk_OSSL_ECHEXT_freefunc)freefunc_arg;
  freefunc((OSSL_ECHEXT *)ptr);
}

c_fn static inline void * sk_OSSL_ECHEXT_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OSSL_ECHEXT_copyfunc copyfunc = (sk_OSSL_ECHEXT_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OSSL_ECHEXT *)ptr);
}

c_fn static inline int sk_OSSL_ECHEXT_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OSSL_ECHEXT *const *, const OSSL_ECHEXT *const *) = (int (*)(const OSSL_ECHEXT *const *, const OSSL_ECHEXT *const *))(cmp);
  const OSSL_ECHEXT *const * at = (const OSSL_ECHEXT *const *)a;
  const OSSL_ECHEXT *const * bt = (const OSSL_ECHEXT *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_ECHEXT_num(const struct stack_st_OSSL_ECHEXT * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_ECHEXT * sk_OSSL_ECHEXT_value(const struct stack_st_OSSL_ECHEXT * sk, int idx) {
  return (OSSL_ECHEXT *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_ECHEXT * sk_OSSL_ECHEXT_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_ECHEXT_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_ECHEXT_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_ECHEXT_copyfunc_thunk);
  return (struct stack_st_OSSL_ECHEXT *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_ECHEXT_push(struct stack_st_OSSL_ECHEXT * sk, OSSL_ECHEXT * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_ECHEXT_pop_free(struct stack_st_OSSL_ECHEXT * sk, sk_OSSL_ECHEXT_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_ECHEXT_freefunc_thunk;
  sk = (struct stack_st_OSSL_ECHEXT *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_struct ossl_echstore_entry_st {
  uint16_t version;
  char * public_name;
  size_t pub_len;
  unsigned char * pub;
  unsigned int nsuites;
  OSSL_HPKE_SUITE * suites;
  uint8_t max_name_length;
  uint8_t config_id;
  struct stack_st_OSSL_ECHEXT * exts;
  time_t loadtime;
  EVP_PKEY * keyshare;
  int for_retry;
  size_t encoded_len;
  unsigned char * encoded;
};

c_typedef struct ossl_echstore_entry_st OSSL_ECHSTORE_ENTRY;

c_fwd struct stack_st_OSSL_ECHSTORE_ENTRY;

c_typedef void (*sk_OSSL_ECHSTORE_ENTRY_freefunc)(OSSL_ECHSTORE_ENTRY *);

c_typedef OSSL_ECHSTORE_ENTRY * (*sk_OSSL_ECHSTORE_ENTRY_copyfunc)(const OSSL_ECHSTORE_ENTRY *);

c_fn static inline void sk_OSSL_ECHSTORE_ENTRY_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OSSL_ECHSTORE_ENTRY_freefunc freefunc = (sk_OSSL_ECHSTORE_ENTRY_freefunc)freefunc_arg;
  freefunc((OSSL_ECHSTORE_ENTRY *)ptr);
}

c_fn static inline void * sk_OSSL_ECHSTORE_ENTRY_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_OSSL_ECHSTORE_ENTRY_copyfunc copyfunc = (sk_OSSL_ECHSTORE_ENTRY_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const OSSL_ECHSTORE_ENTRY *)ptr);
}

c_fn static inline int sk_OSSL_ECHSTORE_ENTRY_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const OSSL_ECHSTORE_ENTRY *const *, const OSSL_ECHSTORE_ENTRY *const *) = (int (*)(const OSSL_ECHSTORE_ENTRY *const *, const OSSL_ECHSTORE_ENTRY *const *))(cmp);
  const OSSL_ECHSTORE_ENTRY *const * at = (const OSSL_ECHSTORE_ENTRY *const *)a;
  const OSSL_ECHSTORE_ENTRY *const * bt = (const OSSL_ECHSTORE_ENTRY *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_ECHSTORE_ENTRY_num(const struct stack_st_OSSL_ECHSTORE_ENTRY * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_ECHSTORE_ENTRY * sk_OSSL_ECHSTORE_ENTRY_value(const struct stack_st_OSSL_ECHSTORE_ENTRY * sk, int idx) {
  return (OSSL_ECHSTORE_ENTRY *)OPENSSL_sk_value((const OPENSSL_STACK *)sk, idx);
}

c_pp "__attribute__((unused))"
c_fn static inline struct stack_st_OSSL_ECHSTORE_ENTRY * sk_OSSL_ECHSTORE_ENTRY_new_null(void) {
  OPENSSL_STACK * ret = OPENSSL_sk_new_null();
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_ECHSTORE_ENTRY_freefunc_thunk;
  OPENSSL_sk_set_cmp_thunks(ret, sk_OSSL_ECHSTORE_ENTRY_cmpfunc_thunk);
  OPENSSL_sk_set_copy_thunks(ret, sk_OSSL_ECHSTORE_ENTRY_copyfunc_thunk);
  return (struct stack_st_OSSL_ECHSTORE_ENTRY *)OPENSSL_sk_set_thunks(ret, f_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_ECHSTORE_ENTRY * sk_OSSL_ECHSTORE_ENTRY_delete(struct stack_st_OSSL_ECHSTORE_ENTRY * sk, int i) {
  return (OSSL_ECHSTORE_ENTRY *)OPENSSL_sk_delete((OPENSSL_STACK *)sk, i);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_ECHSTORE_ENTRY_push(struct stack_st_OSSL_ECHSTORE_ENTRY * sk, OSSL_ECHSTORE_ENTRY * ptr) {
  return OPENSSL_sk_push((OPENSSL_STACK *)sk, (const void *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_ECHSTORE_ENTRY_pop_free(struct stack_st_OSSL_ECHSTORE_ENTRY * sk, sk_OSSL_ECHSTORE_ENTRY_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_ECHSTORE_ENTRY_freefunc_thunk;
  sk = (struct stack_st_OSSL_ECHSTORE_ENTRY *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_struct ossl_echstore_st {
  struct stack_st_OSSL_ECHSTORE_ENTRY * entries;
  OSSL_LIB_CTX * libctx;
  char * propq;
};

c_proto void ossl_echstore_entry_free(OSSL_ECHSTORE_ENTRY * ee);

c_proto void ossl_echext_free(OSSL_ECHEXT * e);

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_global extern const char *const OSSL_PKEY_PARAM_encoded_public_key;

c_global static const char B64_alphabet[67] = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/=;";

c_fn void ossl_echext_free(OSSL_ECHEXT * e) {
  if (e == ((void *)0))
    return;
  CRYPTO_free(e->val, "ssl/ech/ech_store.c", 60);
  CRYPTO_free(e, "ssl/ech/ech_store.c", 61);
  return;
}

c_fn OSSL_ECHEXT * ossl_echext_dup(const OSSL_ECHEXT * src) {
  OSSL_ECHEXT * ext = CRYPTO_zalloc((sizeof((*src))), "ssl/ech/ech_store.c", 67);
  if (ext == ((void *)0))
    return ((void *)0);
  *ext = *src;
  ext->val = ((void *)0);
  if (ext->len != 0) {
    ext->val = CRYPTO_memdup((src->val), src->len, "ssl/ech/ech_store.c", 74);
    if (ext->val == ((void *)0)) {
      ossl_echext_free(ext);
      return ((void *)0);
    }
  }
  return ext;
}

c_fn void ossl_echstore_entry_free(OSSL_ECHSTORE_ENTRY * ee) {
  if (ee == ((void *)0))
    return;
  CRYPTO_free(ee->public_name, "ssl/ech/ech_store.c", 87);
  CRYPTO_free(ee->pub, "ssl/ech/ech_store.c", 88);
  EVP_PKEY_free(ee->keyshare);
  CRYPTO_free(ee->encoded, "ssl/ech/ech_store.c", 90);
  CRYPTO_free(ee->suites, "ssl/ech/ech_store.c", 91);
  sk_OSSL_ECHEXT_pop_free(ee->exts, ossl_echext_free);
  CRYPTO_free(ee, "ssl/ech/ech_store.c", 93);
  return;
}

c_fn static int ech_bio2buf(BIO * in, unsigned char * * buf, size_t * len) {
  unsigned char * lptr = ((void *)0);
  unsigned char * lbuf = ((void *)0);
  unsigned char * tmp = ((void *)0);
  size_t sofar = 0;
  size_t readbytes = 0;
  int done = 0;
  int brv;
  int iter = 0;
  if (buf == ((void *)0) || len == ((void *)0))
    return 0;
  sofar = 512;
  lbuf = CRYPTO_zalloc(sofar, "ssl/ech/ech_store.c", 115);
  if (lbuf == ((void *)0))
    return 0;
  lptr = lbuf;
  while (!BIO_eof(in) && !done && iter++ < 32) {
    brv = BIO_read_ex(in, lptr, 512, &readbytes);
    if (brv != 1)
      goto err;
    if (BIO_eof(in) || readbytes < 512) {
      done = 1;
      break;
    }
    sofar += 512;
    tmp = CRYPTO_realloc(lbuf, sofar, "ssl/ech/ech_store.c", 128);
    if (tmp == ((void *)0))
      goto err;
    lbuf = tmp;
    lptr = lbuf + sofar - 512;
  }
  if (BIO_eof(in) && done == 1) {
    *len = sofar + readbytes - 512;
    *buf = lbuf;
    return 1;
  }
  err:
  CRYPTO_free(lbuf, "ssl/ech/ech_store.c", 140);
  return 0;
}

c_fn static int ech_check_format(const unsigned char * val, size_t len, int * fmt) {
  size_t span = 0;
  char * copy_with_NUL = ((void *)0);
  if (fmt == ((void *)0) || len <= 4 || val == ((void *)0))
    return 0;
  if (len == 2 + ((size_t)(val[0]) * 256 + (size_t)(val[1])) && val[2] == ((65037 / 256) & 255) && val[3] == ((65037 % 256) & 255)) {
    *fmt = 1;
    return 1;
  }
  copy_with_NUL = CRYPTO_malloc(len + 1, "ssl/ech/ech_store.c", 166);
  if (copy_with_NUL == ((void *)0))
    return 0;
  memcpy(copy_with_NUL, val, len);
  copy_with_NUL[len] = '\x00';
  span = strspn(copy_with_NUL, B64_alphabet);
  CRYPTO_free(copy_with_NUL, "ssl/ech/ech_store.c", 172);
  if (len <= span) {
    *fmt = 2;
    return 1;
  }
  return 0;
}

c_fn static int ech_decode_echconfig_exts(OSSL_ECHSTORE_ENTRY * ee, PACKET * exts) {
  unsigned int exttype = 0;
  size_t extlen = 0;
  unsigned char * extval = ((void *)0);
  OSSL_ECHEXT * oe = ((void *)0);
  PACKET ext;
  while (PACKET_remaining(exts) > 0) {
    exttype = 0, extlen = 0;
    extval = ((void *)0);
    oe = ((void *)0);
    if (!PACKET_get_net_2(exts, &exttype) || !PACKET_get_length_prefixed_2(exts, &ext)) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 206, __func__), ERR_set_error)((20), (425), ((void *)0));
      goto err;
    }
    if (PACKET_remaining(&ext) >= 512) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 210, __func__), ERR_set_error)((20), (425), ((void *)0));
      goto err;
    }
    if (!PACKET_memdup(&ext, &extval, &extlen)) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 214, __func__), ERR_set_error)((20), (425), ((void *)0));
      goto err;
    }
    oe = CRYPTO_malloc((sizeof((*oe))), "ssl/ech/ech_store.c", 217);
    if (oe == ((void *)0))
      goto err;
    oe->type = (uint16_t)exttype;
    oe->val = extval;
    extval = ((void *)0);
    oe->len = (uint16_t)extlen;
    if (ee->exts == ((void *)0))
      ee->exts = sk_OSSL_ECHEXT_new_null();
    if (ee->exts == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 227, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    if (!sk_OSSL_ECHEXT_push(ee->exts, oe)) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 231, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
  }
  return 1;
  err:
  sk_OSSL_ECHEXT_pop_free(ee->exts, ossl_echext_free);
  ee->exts = ((void *)0);
  ossl_echext_free(oe);
  CRYPTO_free(extval, "ssl/ech/ech_store.c", 240);
  return 0;
}

c_fn static int ech_final_config_checks(OSSL_ECHSTORE_ENTRY * ee) {
  OSSL_HPKE_SUITE hpke_suite;
  int ind;
  int num;
  int rv = 0;
  int goodsuitefound = 0;
  X509_VERIFY_PARAM * vpm = X509_VERIFY_PARAM_new();
  char * lastlabel = ((void *)0);
  size_t lllen;
  if (vpm == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 258, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  for (ind = 0; ind != (int)ee->nsuites; ind++) {
    hpke_suite = ee->suites[ind];
    if (OSSL_HPKE_suite_check(hpke_suite) == 1 && hpke_suite.aead_id != 65535) {
      goodsuitefound = 1;
      break;
    }
  }
  if (goodsuitefound == 0) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 275, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    goto err;
  }
  num = (ee->exts == ((void *)0) ? 0 : sk_OSSL_ECHEXT_num(ee->exts));
  for (ind = 0; ind != num; ind++) {
    OSSL_ECHEXT * oe = sk_OSSL_ECHEXT_value(ee->exts, (int)ind);
    if (oe->type & 32768) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 284, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
      goto err;
    }
  }
  if (ee->public_name == ((void *)0) || ee->public_name[0] == '\x00' || ee->public_name[0] == '.' || ee->public_name[strlen(ee->public_name) - 1] == '.' || strlen(ee->public_name) > 255)
    goto err;
  if (X509_VERIFY_PARAM_add1_host(vpm, ee->public_name, 0) == 0)
    goto err;
  lastlabel = strrchr(ee->public_name, '.');
  if (lastlabel == ((void *)0))
    lastlabel = ee->public_name;
  lllen = strlen(lastlabel);
  if (lllen < 2)
    goto err;
  if (lastlabel[0] == '.') {
    lastlabel++;
    lllen.-;
  }
  if (strspn(lastlabel, "0123456789") == lllen)
    goto err;
  if (lastlabel[0] == '0' && lllen > 2 && (lastlabel[1] == 'x' || lastlabel[1] == 'X') && strspn(lastlabel + 2, "0123456789abcdefABCDEF") == (lllen - 2))
    goto err;
  rv = 1;
  err:
  X509_VERIFY_PARAM_free(vpm);
  return rv;
}

c_fn static int ech_decode_one_entry(OSSL_ECHSTORE_ENTRY * * rent, PACKET * pkt, EVP_PKEY * priv, int for_retry) {
  size_t ech_content_length = 0;
  unsigned int tmpi;
  const unsigned char * tmpecp = ((void *)0);
  size_t tmpeclen = 0;
  size_t test_publen = 0;
  PACKET ver_pkt;
  PACKET pub_pkt;
  PACKET cipher_suites;
  PACKET public_name_pkt;
  PACKET exts;
  uint16_t thiskemid;
  size_t suiteoctets = 0;
  unsigned int ci = 0;
  unsigned char cipher[4];
  unsigned char max_name_len;
  unsigned char test_pub[2048];
  OSSL_ECHSTORE_ENTRY * ee = ((void *)0);
  if (rent == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 353, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (pkt == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 357, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  ee = CRYPTO_zalloc((sizeof((*ee))), "ssl/ech/ech_store.c", 360);
  if (ee == ((void *)0))
    goto err;
  tmpeclen = PACKET_remaining(pkt);
  if (PACKET_peek_bytes(pkt, &tmpecp, tmpeclen) != 1 || !PACKET_get_net_2(pkt, &tmpi)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 367, __func__), ERR_set_error)((20), (426), ((void *)0));
    goto err;
  }
  ee->version = (uint16_t)tmpi;
  if (!PACKET_get_length_prefixed_2(pkt, &ver_pkt)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 374, __func__), ERR_set_error)((20), (426), ((void *)0));
    goto err;
  }
  ech_content_length = (unsigned int)PACKET_remaining(&ver_pkt);
  switch (ee->version) {
  case 65037:
    break;
  default:
    if (!PACKET_forward(&ver_pkt, ech_content_length)) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 384, __func__), ERR_set_error)((20), (426), ((void *)0));
      goto err;
    }
  ossl_echstore_entry_free(ee);
  *rent = ((void *)0);
  return 1;
  }
  if (!PACKET_copy_bytes(&ver_pkt, &ee->config_id, 1) || !PACKET_get_net_2(&ver_pkt, &tmpi) || !PACKET_get_length_prefixed_2(&ver_pkt, &pub_pkt) || !PACKET_memdup(&pub_pkt, &ee->pub, &ee->pub_len) || !PACKET_get_length_prefixed_2(&ver_pkt, &cipher_suites) || (suiteoctets = PACKET_remaining(&cipher_suites)) <= 0 || (suiteoctets % 2) == 1 || suiteoctets / 4 > (2147483647 * 2U + 1U)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 400, __func__), ERR_set_error)((20), (426), ((void *)0));
    goto err;
  }
  thiskemid = (uint16_t)tmpi;
  ee->nsuites = (unsigned int)(suiteoctets / 4);
  ee->suites = CRYPTO_malloc_array(ee->nsuites, (sizeof((*ee->suites))), "ssl/ech/ech_store.c", 405);
  if (ee->suites == ((void *)0))
    goto err;
  while (PACKET_copy_bytes(&cipher_suites, cipher, 4)) {
    ee->suites[ci].kem_id = thiskemid;
    ee->suites[ci].kdf_id = cipher[0] << 8 | cipher[1];
    ee->suites[ci].aead_id = cipher[2] << 8 | cipher[3];
    if (ci++ >= ee->nsuites) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 414, __func__), ERR_set_error)((20), (426), ((void *)0));
      goto err;
    }
  }
  if (PACKET_remaining(&cipher_suites) > 0 || !PACKET_copy_bytes(&ver_pkt, &max_name_len, 1)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 420, __func__), ERR_set_error)((20), (426), ((void *)0));
    goto err;
  }
  ee->max_name_length = max_name_len;
  if (!PACKET_get_length_prefixed_1(&ver_pkt, &public_name_pkt)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 425, __func__), ERR_set_error)((20), (426), ((void *)0));
    goto err;
  }
  if (PACKET_contains_zero_byte(&public_name_pkt) || PACKET_remaining(&public_name_pkt) < 4 || !PACKET_strndup(&public_name_pkt, &ee->public_name)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 431, __func__), ERR_set_error)((20), (426), ((void *)0));
    goto err;
  }
  if (!PACKET_get_length_prefixed_2(&ver_pkt, &exts)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 442, __func__), ERR_set_error)((20), (426), ((void *)0));
    goto err;
  }
  if (PACKET_remaining(&exts) > 0 && ech_decode_echconfig_exts(ee, &exts) != 1) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 447, __func__), ERR_set_error)((20), (426), ((void *)0));
    goto err;
  }
  ee->encoded_len = PACKET_data(&ver_pkt) - tmpecp;
  ee->encoded = CRYPTO_memdup((tmpecp), ee->encoded_len, "ssl/ech/ech_store.c", 453);
  if (ee->encoded == ((void *)0))
    goto err;
  if (priv != ((void *)0)) {
    if (EVP_PKEY_get_octet_string_param(priv, OSSL_PKEY_PARAM_encoded_public_key, test_pub, 2048, &test_publen) != 1) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 462, __func__), ERR_set_error)((20), (426), ((void *)0));
      goto err;
    }
    if (test_publen == ee->pub_len && !memcmp(test_pub, ee->pub, ee->pub_len)) {
      EVP_PKEY_up_ref(priv);
      ee->keyshare = priv;
      ee->for_retry = for_retry;
    }
  }
  ee->loadtime = time(0);
  *rent = ee;
  return 1;
  err:
  ossl_echstore_entry_free(ee);
  *rent = ((void *)0);
  return 0;
}

c_fn static int ech_decode_and_flatten(OSSL_ECHSTORE * es, EVP_PKEY * priv, int for_retry, unsigned char * binbuf, size_t binblen) {
  int rv = 0;
  size_t remaining = 0;
  PACKET opkt;
  PACKET pkt;
  OSSL_ECHSTORE_ENTRY * ee = ((void *)0);
  if (binbuf == ((void *)0) || binblen == 0 || binblen < 32 || binblen >= 1500) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 509, __func__), ERR_set_error)((20), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (PACKET_buf_init(&opkt, binbuf, binblen) != 1 || !PACKET_get_length_prefixed_2(&opkt, &pkt)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 514, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  remaining = PACKET_remaining(&pkt);
  while (remaining > 0) {
    if (ech_decode_one_entry(&ee, &pkt, priv, for_retry) != 1) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 520, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    remaining = PACKET_remaining(&pkt);
    if (ee == ((void *)0))
      continue;
    if (ech_final_config_checks(ee) != 1)
      goto err;
    if (es->entries == ((void *)0))
      es->entries = sk_OSSL_ECHSTORE_ENTRY_new_null();
    if (es->entries == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 534, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    if (!sk_OSSL_ECHSTORE_ENTRY_push(es->entries, ee)) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 538, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    ee = ((void *)0);
  }
  rv = 1;
  err:
  ossl_echstore_entry_free(ee);
  return rv;
}

c_fn static int check_priv_matches(OSSL_ECHSTORE * es, EVP_PKEY * priv) {
  int num;
  int ent;
  int gotone = 0;
  OSSL_ECHSTORE_ENTRY * ee = ((void *)0);
  num = (es->entries == ((void *)0) ? 0 : sk_OSSL_ECHSTORE_ENTRY_num(es->entries));
  for (ent = 0; ent != num; ent++) {
    ee = sk_OSSL_ECHSTORE_ENTRY_value(es->entries, ent);
    if (ee == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 564, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
      return 0;
    }
    if (EVP_PKEY_eq(ee->keyshare, priv)) {
      gotone = 1;
      break;
    }
  }
  return gotone;
}

c_fn static int ech_read_priv_echconfiglist(OSSL_ECHSTORE * es, BIO * in, EVP_PKEY * priv, int for_retry) {
  int rv = 0;
  int detfmt;
  int tdeclen = 0;
  size_t encodedlen = 0;
  size_t binlen = 0;
  unsigned char * encodedval = ((void *)0);
  unsigned char * binbuf = ((void *)0);
  BIO * btmp = ((void *)0);
  BIO * btmp1 = ((void *)0);
  if (es == ((void *)0) || in == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 591, __func__), ERR_set_error)((20), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ech_bio2buf(in, &encodedval, &encodedlen) != 1) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 595, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (encodedlen >= 1500) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 599, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (ech_check_format(encodedval, encodedlen, &detfmt) != 1) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 603, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (detfmt == 1) {
    binbuf = CRYPTO_memdup((encodedval), encodedlen, "ssl/ech/ech_store.c", 607);
    if (binbuf == ((void *)0))
      goto err;
    binlen = encodedlen;
  }
  if (detfmt == 2) {
    btmp = BIO_new_mem_buf(encodedval, (int)encodedlen);
    if (btmp == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 615, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    btmp1 = BIO_new(BIO_f_base64());
    if (btmp1 == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 620, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    BIO_set_flags(btmp1, 256);
    btmp = BIO_push(btmp1, btmp);
    binbuf = CRYPTO_malloc(encodedlen, "ssl/ech/ech_store.c", 626);
    if (binbuf == ((void *)0))
      goto err;
    tdeclen = BIO_read(btmp, binbuf, (int)encodedlen);
    if (tdeclen <= 0) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 631, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    binlen = tdeclen;
  }
  if (ech_decode_and_flatten(es, priv, for_retry, binbuf, binlen) != 1) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 637, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (priv != ((void *)0) && check_priv_matches(es, priv) == 0)
    goto err;
  rv = 1;
  err:
  BIO_free_all(btmp);
  CRYPTO_free(binbuf, "ssl/ech/ech_store.c", 645);
  CRYPTO_free(encodedval, "ssl/ech/ech_store.c", 646);
  return rv;
}

c_fn OSSL_ECHSTORE * OSSL_ECHSTORE_new(OSSL_LIB_CTX * libctx, const char * propq) {
  OSSL_ECHSTORE * es = ((void *)0);
  es = CRYPTO_zalloc((sizeof((*es))), "ssl/ech/ech_store.c", 658);
  if (es == ((void *)0))
    return 0;
  es->libctx = libctx;
  if (propq != ((void *)0)) {
    es->propq = CRYPTO_strdup(propq, "ssl/ech/ech_store.c", 663);
    if (es->propq == ((void *)0)) {
      CRYPTO_free(es, "ssl/ech/ech_store.c", 665);
      return 0;
    }
  }
  return es;
}

c_fn void OSSL_ECHSTORE_free(OSSL_ECHSTORE * es) {
  if (es == ((void *)0))
    return;
  sk_OSSL_ECHSTORE_ENTRY_pop_free(es->entries, ossl_echstore_entry_free);
  CRYPTO_free(es->propq, "ssl/ech/ech_store.c", 678);
  CRYPTO_free(es, "ssl/ech/ech_store.c", 679);
  return;
}

c_fn int OSSL_ECHSTORE_new_config(OSSL_ECHSTORE * es, uint16_t echversion, uint8_t max_name_length, const char * public_name, OSSL_HPKE_SUITE suite) {
  size_t pnlen = 0;
  size_t publen = 2048;
  unsigned char pub[2048];
  int rv = 0;
  unsigned char * bp = ((void *)0);
  size_t bblen = 0;
  EVP_PKEY * privp = ((void *)0);
  uint8_t config_id = 0;
  WPACKET epkt;
  BUF_MEM * epkt_mem = ((void *)0);
  OSSL_ECHSTORE_ENTRY * ee = ((void *)0);
  if (es == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 700, __func__), ERR_set_error)((20), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  pnlen = (public_name == ((void *)0) ? 0 : strlen(public_name));
  if (pnlen == 0 || pnlen > 255) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 705, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  switch (echversion) {
  case 65037:
    break;
  default:
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 713, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
  return 0;
  }
  if ((epkt_mem = BUF_MEM_new()) == ((void *)0) || !BUF_MEM_grow(epkt_mem, 1500) || !WPACKET_init(&epkt, epkt_mem)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 751, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err_no_epkt;
  }
  if (RAND_bytes_ex(es->libctx, (unsigned char *)&config_id, 1, 0) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 756, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (OSSL_HPKE_keygen(suite, pub, &publen, &privp, ((void *)0), 0, es->libctx, es->propq) != 1) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 763, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if ((bp = WPACKET_get_curr(&epkt)) == ((void *)0) || !WPACKET_start_sub_packet_len__((&epkt), 2) || !WPACKET_put_bytes__((&epkt), (echversion), 2) || !WPACKET_start_sub_packet_len__((&epkt), 2) || !WPACKET_put_bytes__((&epkt), (config_id), 1) || !WPACKET_put_bytes__((&epkt), (suite.kem_id), 2) || !WPACKET_start_sub_packet_len__((&epkt), 2) || !WPACKET_memcpy(&epkt, pub, publen) || !WPACKET_close(&epkt) || !WPACKET_start_sub_packet_len__((&epkt), 2) || !WPACKET_put_bytes__((&epkt), (suite.kdf_id), 2) || !WPACKET_put_bytes__((&epkt), (suite.aead_id), 2) || !WPACKET_close(&epkt) || !WPACKET_put_bytes__((&epkt), (max_name_length), 1) || !WPACKET_start_sub_packet_len__((&epkt), 1) || !WPACKET_memcpy(&epkt, public_name, pnlen) || !WPACKET_close(&epkt) || !WPACKET_start_sub_packet_len__((&epkt), 2) || !WPACKET_memcpy(&epkt, ((void *)0), 0) || !WPACKET_close(&epkt) || !WPACKET_close(&epkt) || !WPACKET_close(&epkt)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 789, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (!WPACKET_get_total_written(&epkt, &bblen)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 794, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if ((ee = CRYPTO_zalloc((sizeof((*ee))), "ssl/ech/ech_store.c", 797)) == ((void *)0))
    goto err;
  ee->suites = CRYPTO_malloc((sizeof((*ee->suites))), "ssl/ech/ech_store.c", 799);
  if (ee->suites == ((void *)0))
    goto err;
  ee->version = echversion;
  ee->pub_len = publen;
  ee->pub = CRYPTO_memdup((pub), publen, "ssl/ech/ech_store.c", 804);
  if (ee->pub == ((void *)0))
    goto err;
  ee->nsuites = 1;
  ee->suites[0] = suite;
  ee->public_name = CRYPTO_strdup(public_name, "ssl/ech/ech_store.c", 809);
  if (ee->public_name == ((void *)0))
    goto err;
  ee->max_name_length = max_name_length;
  ee->config_id = config_id;
  ee->keyshare = privp;
  privp = ((void *)0);
  ee->encoded = (unsigned char *)epkt_mem->data;
  ee->encoded_len = bblen;
  epkt_mem->data = ((void *)0);
  epkt_mem->length = 0;
  ee->loadtime = time(0);
  if (ech_final_config_checks(ee) != 1)
    goto err;
  if (es->entries == ((void *)0))
    es->entries = sk_OSSL_ECHSTORE_ENTRY_new_null();
  if (es->entries == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 828, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (!sk_OSSL_ECHSTORE_ENTRY_push(es->entries, ee)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 832, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  WPACKET_finish(&epkt);
  BUF_MEM_free(epkt_mem);
  return 1;
  err:
  ossl_echstore_entry_free(ee);
  EVP_PKEY_free(privp);
  WPACKET_cleanup(&epkt);
  err_no_epkt:
  BUF_MEM_free(epkt_mem);
  return rv;
}

c_fn int OSSL_ECHSTORE_write_pem(OSSL_ECHSTORE * es, int index, BIO * out) {
  OSSL_ECHSTORE_ENTRY * ee = ((void *)0);
  int rv = 0;
  int num = 0;
  int chosen = 0;
  int doall = 0;
  WPACKET epkt;
  BUF_MEM * epkt_mem = ((void *)0);
  size_t allencoded_len;
  if (es == ((void *)0) || out == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 857, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  num = (es->entries == ((void *)0) ? 0 : sk_OSSL_ECHSTORE_ENTRY_num(es->entries));
  if (num <= 0) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 862, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (index >= num) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 866, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (index == -2)
    doall = 1;
  else
    if (index == -1)
      chosen = num - 1;
    else
      chosen = index;
  memset(&epkt, 0, (sizeof((epkt))));
  if (doall == 0) {
    ee = sk_OSSL_ECHSTORE_ENTRY_value(es->entries, chosen);
    if (ee == ((void *)0) || ee->encoded == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 879, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
      return 0;
    }
    if (ee->keyshare != ((void *)0) && !PEM_write_bio_PrivateKey(out, ee->keyshare, ((void *)0), ((void *)0), 0, ((void *)0), ((void *)0))) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 886, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    if (PEM_write_bio(out, "ECHCONFIG", ((void *)0), ee->encoded, (long)ee->encoded_len) <= 0) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 892, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
  } else {
    if ((epkt_mem = BUF_MEM_new()) == ((void *)0) || !BUF_MEM_grow(epkt_mem, 1500) || !WPACKET_init(&epkt, epkt_mem) || !WPACKET_start_sub_packet_len__((&epkt), 2)) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 901, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    for (chosen = 0; chosen != num; chosen++) {
      ee = sk_OSSL_ECHSTORE_ENTRY_value(es->entries, chosen);
      if (ee == ((void *)0) || ee->encoded == ((void *)0)) {
        (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 907, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
        goto err;
      }
      if (!WPACKET_memcpy(&epkt, ee->encoded, ee->encoded_len)) {
        (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 911, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        goto err;
      }
    }
    if (!WPACKET_close(&epkt)) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 916, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    if (!WPACKET_get_total_written(&epkt, &allencoded_len)) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 920, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
    if (PEM_write_bio(out, "ECHCONFIG", ((void *)0), (unsigned char *)epkt_mem->data, (long)allencoded_len) <= 0) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 927, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto err;
    }
  }
  rv = 1;
  err:
  WPACKET_cleanup(&epkt);
  BUF_MEM_free(epkt_mem);
  return rv;
}

c_fn int OSSL_ECHSTORE_read_echconfiglist(OSSL_ECHSTORE * es, BIO * in) {
  return ech_read_priv_echconfiglist(es, in, ((void *)0), 0);
}

c_fn int OSSL_ECHSTORE_get1_info(OSSL_ECHSTORE * es, int index, time_t * loaded_secs, char * * public_name, char * * echconfig, int * has_private, int * for_retry) {
  OSSL_ECHSTORE_ENTRY * ee = ((void *)0);
  unsigned int j = 0;
  int num = 0;
  BIO * out = ((void *)0);
  time_t now = time(0);
  size_t ehlen;
  unsigned char * ignore = ((void *)0);
  if (es == ((void *)0) || loaded_secs == ((void *)0) || public_name == ((void *)0) || echconfig == ((void *)0) || has_private == ((void *)0) || for_retry == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 957, __func__), ERR_set_error)((20), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  num = (es->entries == ((void *)0) ? 0 : sk_OSSL_ECHSTORE_ENTRY_num(es->entries));
  if (num == 0 || index < 0 || index >= num) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 962, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  ee = sk_OSSL_ECHSTORE_ENTRY_value(es->entries, index);
  if (ee == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 967, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  *loaded_secs = now - ee->loadtime;
  *public_name = ((void *)0);
  *echconfig = ((void *)0);
  if (ee->public_name != ((void *)0)) {
    *public_name = CRYPTO_strdup(ee->public_name, "ssl/ech/ech_store.c", 974);
    if (*public_name == ((void *)0))
      goto err;
  }
  *has_private = (ee->keyshare == ((void *)0) ? 0 : 1);
  *for_retry = ee->for_retry;
  out = BIO_new(BIO_s_mem());
  if (out == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 983, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  if (ee->version != 65037) {
    BIO_printf(out, "[Unsupported version (%04x)]", ee->version);
  } else {
    BIO_printf(out, "[%04x,%02x,%s,[", ee->version, ee->config_id, ee->public_name != ((void *)0) ? (char *)ee->public_name : "NULL");
    for (j = 0; j != ee->nsuites; j++) {
      BIO_printf(out, "%04x,%04x,%04x", ee->suites[j].kem_id, ee->suites[j].kdf_id, ee->suites[j].aead_id);
      if (j < (ee->nsuites - 1))
        BIO_printf(out, ",");
    }
    BIO_printf(out, "],");
    for (j = 0; j != ee->pub_len; j++)
      BIO_printf(out, "%02x", ee->pub[j]);
    BIO_printf(out, ",%02x,%02x]", ee->max_name_length, ee->exts == ((void *)0) ? 0 : sk_OSSL_ECHEXT_num(ee->exts));
  }
  ehlen = BIO_ctrl(out, 3, 0, (char *)(&ignore));
  if (ehlen > 2147483647)
    goto err;
  *echconfig = CRYPTO_malloc(ehlen + 1, "ssl/ech/ech_store.c", 1011);
  if (*echconfig == ((void *)0))
    goto err;
  if (BIO_read(out, *echconfig, (int)ehlen) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 1015, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  (*echconfig)[ehlen] = '\x00';
  BIO_free(out);
  return 1;
  err:
  BIO_free(out);
  CRYPTO_free(*public_name, "ssl/ech/ech_store.c", 1023);
  *public_name = ((void *)0);
  CRYPTO_free(*echconfig, "ssl/ech/ech_store.c", 1025);
  *echconfig = ((void *)0);
  return 0;
}

c_fn int OSSL_ECHSTORE_downselect(OSSL_ECHSTORE * es, int index) {
  OSSL_ECHSTORE_ENTRY * ee = ((void *)0);
  int i;
  int num = 0;
  int chosen = -2;
  if (es == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 1036, __func__), ERR_set_error)((20), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  num = (es->entries == ((void *)0) ? 0 : sk_OSSL_ECHSTORE_ENTRY_num(es->entries));
  if (num == 0) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 1041, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (index <= -2) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 1045, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (index == -1) {
    chosen = num - 1;
  } else
    if (index >= num) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 1051, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
      return 0;
    } else {
      chosen = index;
    }
  for (i = num - 1; i >= 0; i.-) {
    if (i == chosen)
      continue;
    ee = sk_OSSL_ECHSTORE_ENTRY_value(es->entries, i);
    ossl_echstore_entry_free(ee);
    sk_OSSL_ECHSTORE_ENTRY_delete(es->entries, i);
  }
  return 1;
}

c_fn int OSSL_ECHSTORE_set1_key_and_read_pem(OSSL_ECHSTORE * es, EVP_PKEY * priv, BIO * in, int for_retry) {
  unsigned char * b64 = ((void *)0);
  long b64len = 0;
  BIO * b64bio = ((void *)0);
  int rv = 0;
  char * pname = ((void *)0);
  char * pheader = ((void *)0);
  if (es == ((void *)0) || in == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 1077, __func__), ERR_set_error)((20), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (PEM_read_bio(in, &pname, &pheader, &b64, &b64len) != 1) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 1081, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (pname == ((void *)0) || strcmp(pname, "ECHCONFIG") != 0) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 1085, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  b64bio = BIO_new(BIO_s_mem());
  if (b64bio == ((void *)0) || BIO_write(b64bio, b64, b64len) <= 0 || ech_read_priv_echconfiglist(es, b64bio, priv, for_retry) != 1) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 1092, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  rv = 1;
  err:
  CRYPTO_free(pname, "ssl/ech/ech_store.c", 1097);
  CRYPTO_free(pheader, "ssl/ech/ech_store.c", 1098);
  BIO_free_all(b64bio);
  CRYPTO_free(b64, "ssl/ech/ech_store.c", 1100);
  return rv;
}

c_fn int OSSL_ECHSTORE_read_pem(OSSL_ECHSTORE * es, BIO * in, int for_retry) {
  EVP_PKEY * priv = ((void *)0);
  int rv = 0;
  BIO * fbio = BIO_new(BIO_f_buffer());
  if (fbio == ((void *)0) || es == ((void *)0) || in == ((void *)0)) {
    BIO_free_all(fbio);
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 1112, __func__), ERR_set_error)((20), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  BIO_push(fbio, in);
  if (!PEM_read_bio_PrivateKey_ex(fbio, &priv, ((void *)0), ((void *)0), es->libctx, es->propq) && (int)BIO_ctrl(fbio, 128, 0, ((void *)0)) < 0) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 1123, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  rv = OSSL_ECHSTORE_set1_key_and_read_pem(es, priv, fbio, for_retry);
  err:
  EVP_PKEY_free(priv);
  BIO_pop(fbio);
  BIO_free_all(fbio);
  return rv;
}

c_fn int OSSL_ECHSTORE_num_entries(const OSSL_ECHSTORE * es, int * numentries) {
  if (es == ((void *)0) || numentries == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 1137, __func__), ERR_set_error)((20), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  *numentries = (es->entries == ((void *)0) ? 0 : sk_OSSL_ECHSTORE_ENTRY_num(es->entries));
  return 1;
}

c_fn int OSSL_ECHSTORE_num_keys(OSSL_ECHSTORE * es, int * numkeys) {
  int i;
  int num = 0;
  int count = 0;
  OSSL_ECHSTORE_ENTRY * ee = ((void *)0);
  if (es == ((void *)0) || numkeys == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 1150, __func__), ERR_set_error)((20), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  num = (es->entries == ((void *)0) ? 0 : sk_OSSL_ECHSTORE_ENTRY_num(es->entries));
  for (i = 0; i != num; i++) {
    ee = sk_OSSL_ECHSTORE_ENTRY_value(es->entries, i);
    if (ee == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 1157, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    count += (ee->keyshare != ((void *)0));
  }
  *numkeys = count;
  return 1;
}

c_fn int OSSL_ECHSTORE_flush_keys(OSSL_ECHSTORE * es, time_t age) {
  OSSL_ECHSTORE_ENTRY * ee = ((void *)0);
  int i;
  int num = 0;
  time_t now = time(0);
  if (es == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 1173, __func__), ERR_set_error)((20), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  num = (es->entries == ((void *)0) ? 0 : sk_OSSL_ECHSTORE_ENTRY_num(es->entries));
  if (num == 0) {
    (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 1178, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  for (i = num - 1; i >= 0; i.-) {
    ee = sk_OSSL_ECHSTORE_ENTRY_value(es->entries, i);
    if (ee == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/ech/ech_store.c", 1184, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
      return 0;
    }
    if (ee->keyshare != ((void *)0) && ((age < 0 && ee->loadtime < (-9223372036854775807L - 1L) - age) || (!(age > 0 && ee->loadtime > 9223372036854775807L - age) && ee->loadtime + age <= now))) {
      ossl_echstore_entry_free(ee);
      sk_OSSL_ECHSTORE_ENTRY_delete(es->entries, i);
    }
  }
  return 1;
}

c_tu_end sourceTU

end OpenSSL.SslEch.EchStore
