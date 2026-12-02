import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslRecordMethods.Tls13Meth

open C99

c_tu_begin sourceTU "ssl/record/methods/tls13_meth.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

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

c_fwd struct evp_mac_st;

c_typedef struct evp_mac_st EVP_MAC;

c_fwd struct evp_mac_ctx_st;

c_typedef struct evp_mac_ctx_st EVP_MAC_CTX;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct comp_ctx_st;

c_typedef struct comp_ctx_st COMP_CTX;

c_fwd struct comp_method_st;

c_typedef struct comp_method_st COMP_METHOD;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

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

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int CRYPTO_memcmp(const void * in_a, const void * in_b, size_t len);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto int EVP_CIPHER_is_a(const EVP_CIPHER * cipher, const char * name);

c_proto int EVP_CIPHER_get_mode(const EVP_CIPHER * cipher);

c_proto const EVP_CIPHER * EVP_CIPHER_CTX_get0_cipher(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_get_iv_length(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CipherInit_ex(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, ENGINE * impl, const unsigned char * key, const unsigned char * iv, int enc);

c_proto int EVP_CipherUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto int EVP_CipherFinal_ex(EVP_CIPHER_CTX * ctx, unsigned char * outm, int * outl);

c_proto EVP_CIPHER_CTX * EVP_CIPHER_CTX_new(void);

c_proto int EVP_CIPHER_CTX_set_padding(EVP_CIPHER_CTX * c, int pad);

c_proto int EVP_CIPHER_CTX_ctrl(EVP_CIPHER_CTX * ctx, int type, int arg, void * ptr);

c_proto EVP_MAC * EVP_MAC_fetch(OSSL_LIB_CTX * libctx, const char * algorithm, const char * properties);

c_proto void EVP_MAC_free(EVP_MAC * mac);

c_proto EVP_MAC_CTX * EVP_MAC_CTX_new(EVP_MAC * mac);

c_proto void EVP_MAC_CTX_free(EVP_MAC_CTX * ctx);

c_proto EVP_MAC_CTX * EVP_MAC_CTX_dup(const EVP_MAC_CTX * src);

c_proto size_t EVP_MAC_CTX_get_mac_size(EVP_MAC_CTX * ctx);

c_proto int EVP_MAC_init(EVP_MAC_CTX * ctx, const unsigned char * key, size_t keylen, const OSSL_PARAM * params);

c_proto int EVP_MAC_update(EVP_MAC_CTX * ctx, const unsigned char * data, size_t datalen);

c_proto int EVP_MAC_final(EVP_MAC_CTX * ctx, unsigned char * out, size_t * outl, size_t outsize);

c_global extern const char *const OSSL_MAC_PARAM_digest;

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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
c_fn static inline int WPACKET_memset_int(WPACKET * pkt, int ch, size_t len) {
  unsigned char * dest;
  if (len == 0)
    return 1;
  if (!WPACKET_allocate_bytes_int(pkt, len, &dest))
    return 0;
  if (dest != ((void *)0))
    memset(dest, ch, len);
  return 1;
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

c_fn static inline int WPACKET_init_static_len(WPACKET * pkt, unsigned char * buf, size_t len, size_t lenbytes) {
  return WPACKET_init_static_len_int(pkt, buf, len, lenbytes);
}

c_fn static inline int WPACKET_finish(WPACKET * pkt) {
  return WPACKET_finish_int(pkt);
}

c_fn static inline int WPACKET_put_bytes__(WPACKET * pkt, uint64_t val, size_t bytes) {
  return WPACKET_put_bytes___int(pkt, val, bytes);
}

c_fn static inline int WPACKET_memset(WPACKET * pkt, int ch, size_t len) {
  return WPACKET_memset_int(pkt, ch, len);
}

c_fn static inline int WPACKET_get_total_written(WPACKET * pkt, size_t * written) {
  return WPACKET_get_total_written_int(pkt, written);
}

c_fn static inline void WPACKET_cleanup(WPACKET * pkt) {
  WPACKET_cleanup_int(pkt);
}

c_typedef_fn int OSSL_FUNC_rlayer_skip_early_data_fn(void *);

c_typedef_fn void OSSL_FUNC_rlayer_msg_callback_fn(int, int, int, const void *, size_t, void *);

c_typedef_fn int OSSL_FUNC_rlayer_security_fn(void *, int, int, int, void *);

c_typedef_fn size_t OSSL_FUNC_rlayer_padding_fn(void *, int, size_t);

c_typedef_fn int OSSL_FUNC_rlayer_get_urxe_packet_fn(void *, unsigned char * *, size_t *, void * *);

c_typedef_fn void OSSL_FUNC_rlayer_release_urxe_packet_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_rlayer_block_for_write_fn(void *);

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

c_proto void ossl_rlayer_fatal(OSSL_RECORD_LAYER * rl, int al, int reason, const char * fmt, ...);

c_proto int tls_increment_sequence_ctr(OSSL_RECORD_LAYER * rl);

c_proto int tls_default_read_n(OSSL_RECORD_LAYER * rl, size_t n, size_t max, int extend, int clearold, size_t * readbytes);

c_proto int tls_get_more_records(OSSL_RECORD_LAYER * rl);

c_proto size_t dtls_get_rec_header_size(uint8_t hdr_first_byte);

c_proto int dtls_get_more_records(OSSL_RECORD_LAYER * rl);

c_proto int dtls_prepare_record_header(OSSL_RECORD_LAYER * rl, WPACKET * thispkt, OSSL_RECORD_TEMPLATE * templ, uint8_t rectype, unsigned char * * recdata);

c_proto int dtls_post_encryption_processing(OSSL_RECORD_LAYER * rl, size_t mac_size, OSSL_RECORD_TEMPLATE * thistempl, WPACKET * thispkt, TLS_RL_RECORD * thiswr);

c_proto int tls_default_set_protocol_version(OSSL_RECORD_LAYER * rl, int version);

c_proto int tls13_common_post_process_record(OSSL_RECORD_LAYER * rl, TLS_RL_RECORD * rec);

c_proto size_t tls_get_max_records_default(OSSL_RECORD_LAYER * rl, uint8_t type, size_t len, size_t maxfrag, size_t * preffrag);

c_proto int tls_allocate_write_buffers_default(OSSL_RECORD_LAYER * rl, OSSL_RECORD_TEMPLATE * templates, size_t numtempl, size_t * prefix);

c_proto int tls_initialise_write_packets_default(OSSL_RECORD_LAYER * rl, OSSL_RECORD_TEMPLATE * templates, size_t numtempl, OSSL_RECORD_TEMPLATE * prefixtempl, WPACKET * pkt, TLS_BUFFER * bufs, size_t * wpinited);

c_proto int tls_prepare_record_header_default(OSSL_RECORD_LAYER * rl, WPACKET * thispkt, OSSL_RECORD_TEMPLATE * templ, uint8_t rectype, unsigned char * * recdata);

c_proto int tls_prepare_for_encryption_default(OSSL_RECORD_LAYER * rl, size_t mac_size, WPACKET * thispkt, TLS_RL_RECORD * thiswr);

c_proto int tls_post_encryption_processing_default(OSSL_RECORD_LAYER * rl, size_t mac_size, OSSL_RECORD_TEMPLATE * thistempl, WPACKET * thispkt, TLS_RL_RECORD * thiswr);

c_proto int tls_write_records_default(OSSL_RECORD_LAYER * rl, OSSL_RECORD_TEMPLATE * templates, size_t numtempl);

c_fn static int tls13_set_crypto_state(OSSL_RECORD_LAYER * rl, int level, unsigned char * snkey, unsigned char * key, size_t keylen, unsigned char * iv, size_t ivlen, unsigned char * mackey, size_t mackeylen, const EVP_CIPHER * snciph, const EVP_CIPHER * ciph, size_t taglen, int mactype, const EVP_MD * md, COMP_METHOD * comp) {
  EVP_CIPHER_CTX * ciph_ctx;
  EVP_MAC_CTX * mac_ctx;
  EVP_MAC * mac;
  OSSL_PARAM params[2];
  OSSL_PARAM * p = params;
  int mode;
  int enc = (rl->direction == 1) ? 1 : 0;
  rl->iv = CRYPTO_malloc(ivlen, "ssl/record/methods/tls13_meth.c", 35);
  if (rl->iv == ((void *)0))
    return -2;
  rl->nonce = CRYPTO_malloc(ivlen, "ssl/record/methods/tls13_meth.c", 39);
  if (rl->nonce == ((void *)0))
    return -2;
  memcpy(rl->iv, iv, ivlen);
  if (EVP_CIPHER_is_a(ciph, "NULL") && mactype == 855 && md != ((void *)0)) {
    mac = EVP_MAC_fetch(rl->libctx, "HMAC", rl->propq);
    if (mac == ((void *)0) || (mac_ctx = rl->mac_ctx = EVP_MAC_CTX_new(mac)) == ((void *)0)) {
      EVP_MAC_free(mac);
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls13_meth.c", 51, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return -2;
    }
    EVP_MAC_free(mac);
    *p++ = OSSL_PARAM_construct_utf8_string(OSSL_MAC_PARAM_digest, (char *)EVP_MD_get0_name(md), 0);
    *p = OSSL_PARAM_construct_end();
    if (!EVP_MAC_init(mac_ctx, key, keylen, params)) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls13_meth.c", 59, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return -2;
    }
    goto end;
  }
  ciph_ctx = rl->enc_ctx = EVP_CIPHER_CTX_new();
  if (ciph_ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls13_meth.c", 67, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -2;
  }
  mode = EVP_CIPHER_get_mode(ciph);
  if (EVP_CipherInit_ex(ciph_ctx, ciph, ((void *)0), ((void *)0), ((void *)0), enc) <= 0 || EVP_CIPHER_CTX_ctrl(ciph_ctx, 9, (int)ivlen, ((void *)0)) <= 0 || (mode == 7 && EVP_CIPHER_CTX_ctrl(ciph_ctx, 17, (int)taglen, ((void *)0)) <= 0) || EVP_CipherInit_ex(ciph_ctx, ((void *)0), ((void *)0), key, ((void *)0), enc) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls13_meth.c", 82, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -2;
  }
  if (rl->isdtls && snciph != ((void *)0)) {
    EVP_CIPHER_CTX * sn_ciph_ctx;
    sn_ciph_ctx = rl->sn_enc_ctx = EVP_CIPHER_CTX_new();
    if (sn_ciph_ctx == ((void *)0)) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls13_meth.c", 92, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return -2;
    }
    if (EVP_CIPHER_CTX_set_padding(sn_ciph_ctx, 0) || EVP_CipherInit_ex(sn_ciph_ctx, snciph, ((void *)0), snkey, ((void *)0), 1) <= 0) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls13_meth.c", 100, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return -2;
    }
  }
  end:
  return 1;
}

c_fn static int tls13_cipher(OSSL_RECORD_LAYER * rl, TLS_RL_RECORD * recs, size_t n_recs, int sending, unsigned char * * mac, size_t macsize) {
  EVP_CIPHER_CTX * enc_ctx;
  unsigned char recheader[5];
  unsigned char tag[64];
  size_t nonce_len;
  size_t offset;
  size_t loop;
  size_t hdrlen;
  size_t taglen;
  size_t exphdrlen;
  int isdtls;
  int sbit = 0;
  int addlen;
  unsigned char * staticiv;
  unsigned char * nonce;
  unsigned char seq[8];
  unsigned char * p_seq = seq;
  uint64_t seqnum = 0;
  int lenu;
  int lenf;
  TLS_RL_RECORD * rec = &recs[0];
  WPACKET wpkt;
  const EVP_CIPHER * cipher;
  EVP_MAC_CTX * mac_ctx = ((void *)0);
  int mode;
  if (n_recs != 1) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls13_meth.c", 131, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  enc_ctx = rl->enc_ctx;
  staticiv = rl->iv;
  nonce = rl->nonce;
  isdtls = rl->isdtls;
  (*((p_seq)++) = (unsigned char)(((rl->sequence) >> 56) & 255), *((p_seq)++) = (unsigned char)(((rl->sequence) >> 48) & 255), *((p_seq)++) = (unsigned char)(((rl->sequence) >> 40) & 255), *((p_seq)++) = (unsigned char)(((rl->sequence) >> 32) & 255), *((p_seq)++) = (unsigned char)(((rl->sequence) >> 24) & 255), *((p_seq)++) = (unsigned char)(((rl->sequence) >> 16) & 255), *((p_seq)++) = (unsigned char)(((rl->sequence) >> 8) & 255), *((p_seq)++) = (unsigned char)(((rl->sequence)) & 255));
  if (enc_ctx == ((void *)0) && rl->mac_ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls13_meth.c", 142, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (rec->type == 21) {
    if (!rl->allow_plain_alerts)
      return 0;
    memmove(rec->data, rec->input, rec->length);
    rec->input = rec->data;
    return 1;
  }
  if (isdtls && !(((rec->type) & 224) == 32))
    return 0;
  if (rl->mac_ctx != ((void *)0)) {
    nonce_len = EVP_MAC_CTX_get_mac_size(rl->mac_ctx);
  } else {
    int ivlen = EVP_CIPHER_CTX_get_iv_length(enc_ctx);
    if (ivlen < 0) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls13_meth.c", 170, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    nonce_len = (size_t)ivlen;
  }
  if (!sending) {
    if (rec->length < rl->taglen + 1)
      return 0;
    rec->length -= rl->taglen;
  }
  if (nonce_len < 8) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls13_meth.c", 189, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  offset = nonce_len - 8;
  memcpy(nonce, staticiv, offset);
  for (loop = 0; loop < 8; loop++)
    nonce[offset + loop] = staticiv[offset + loop] ^ seq[loop];
  if (!isdtls && !tls_increment_sequence_ctr(rl)) {
    return 0;
  }
  if (isdtls) {
    exphdrlen = dtls_get_rec_header_size(rec->type);
    sbit = (((rec->type) & 8) == 8);
    addlen = (((rec->type) & 4) == 4);
    seqnum = rl->sequence & ((((uint64_t)1) << ((sbit ? 2 : 1) * 8)) - 1);
  } else {
    exphdrlen = 5;
    addlen = 1;
  }
  if (isdtls && !__builtin_expect(!!((!(((rec->type) & 16) == 16)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls13_meth.c", 235, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!WPACKET_init_static_len(&wpkt, recheader, (sizeof((recheader))), 0) || !WPACKET_put_bytes__((&wpkt), (rec->type), 1) || (isdtls && (sbit ? !WPACKET_put_bytes__((&wpkt), (seqnum), 2) : !WPACKET_put_bytes__((&wpkt), (seqnum), 1))) || (!isdtls && !WPACKET_put_bytes__((&wpkt), (rec->rec_version), 2)) || (addlen && !WPACKET_put_bytes__((&wpkt), (rec->length + rl->taglen), 2)) || !WPACKET_get_total_written(&wpkt, &hdrlen) || hdrlen != exphdrlen || !WPACKET_finish(&wpkt)) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls13_meth.c", 249, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    WPACKET_cleanup(&wpkt);
    return 0;
  }
  if (rl->mac_ctx != ((void *)0)) {
    int ret = 0;
    if ((mac_ctx = EVP_MAC_CTX_dup(rl->mac_ctx)) == ((void *)0) || !EVP_MAC_update(mac_ctx, nonce, nonce_len) || !EVP_MAC_update(mac_ctx, recheader, hdrlen) || !EVP_MAC_update(mac_ctx, rec->input, rec->length) || !EVP_MAC_final(mac_ctx, tag, &taglen, rl->taglen)) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls13_meth.c", 262, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      goto end_mac;
    }
    if (sending) {
      memcpy(rec->data + rec->length, tag, rl->taglen);
      rec->length += rl->taglen;
    } else
      if (CRYPTO_memcmp(tag, rec->data + rec->length, rl->taglen) != 0) {
        goto end_mac;
      }
    ret = 1;
    end_mac:
    EVP_MAC_CTX_free(mac_ctx);
    return ret;
  }
  cipher = EVP_CIPHER_CTX_get0_cipher(enc_ctx);
  if (cipher == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls13_meth.c", 282, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  mode = EVP_CIPHER_get_mode(cipher);
  if (EVP_CipherInit_ex(enc_ctx, ((void *)0), ((void *)0), ((void *)0), nonce, sending) <= 0 || (!sending && EVP_CIPHER_CTX_ctrl(enc_ctx, 17, (int)rl->taglen, rec->data + rec->length) <= 0)) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls13_meth.c", 289, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if ((mode == 7 && EVP_CipherUpdate(enc_ctx, ((void *)0), &lenu, ((void *)0), (int)rec->length) <= 0) || EVP_CipherUpdate(enc_ctx, ((void *)0), &lenu, recheader, (int)hdrlen) <= 0 || EVP_CipherUpdate(enc_ctx, rec->data, &lenu, rec->input, (int)rec->length) <= 0 || EVP_CipherFinal_ex(enc_ctx, rec->data + lenu, &lenf) <= 0 || (size_t)lenu + lenf != rec->length) {
    return 0;
  }
  if (sending) {
    if (EVP_CIPHER_CTX_ctrl(enc_ctx, 16, (int)rl->taglen, rec->data + rec->length) <= 0) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls13_meth.c", 310, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    rec->length += rl->taglen;
  }
  return 1;
}

c_fn static int tls13_validate_record_header(OSSL_RECORD_LAYER * rl, TLS_RL_RECORD * rec) {
  if (rec->type != 23 && (rec->type != 20 || !rl->is_first_handshake) && (rec->type != 21 || !rl->allow_plain_alerts)) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls13_meth.c", 326, __func__), ossl_rlayer_fatal)((rl), (10), (443), ((void *)0));
    return 0;
  }
  if (rec->rec_version != 771) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls13_meth.c", 331, __func__), ossl_rlayer_fatal)((rl), (50), (267), ((void *)0));
    return 0;
  }
  if (rec->length > (16384 + 256)) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls13_meth.c", 337, __func__), ossl_rlayer_fatal)((rl), (22), (150), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static int tls13_post_process_record(OSSL_RECORD_LAYER * rl, TLS_RL_RECORD * rec) {
  if (rec->type != 21) {
    size_t end;
    if (rec->length == 0 || (rl->isdtls ? !(((rec->type) & 224) == 32) : rec->type != 23)) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/tls13_meth.c", 354, __func__), ossl_rlayer_fatal)((rl), (10), (443), ((void *)0));
      return 0;
    }
    for (end = rec->length - 1; end > 0 && rec->data[end] == 0; end.-)
      continue;
    rec->length = end;
    rec->type = rec->data[end];
  }
  if (rec->length > 16384) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls13_meth.c", 367, __func__), ossl_rlayer_fatal)((rl), (22), (146), ((void *)0));
    return 0;
  }
  if (!tls13_common_post_process_record(rl, rec)) {
    return 0;
  }
  return 1;
}

c_fn static uint8_t tls13_get_record_type(OSSL_RECORD_LAYER * rl, OSSL_RECORD_TEMPLATE * template) {
  if (rl->allow_plain_alerts && template->type == 21)
    return 21;
  if (rl->isdtls) {
    const unsigned char fixed = 32;
    const unsigned char sbit = 8;
    const unsigned char lbit = 4;
    const unsigned char epochbits = 3 & rl->epoch;
    return fixed | sbit | lbit | epochbits;
  }
  return 23;
}

c_fn static int tls13_add_record_padding(OSSL_RECORD_LAYER * rl, OSSL_RECORD_TEMPLATE * thistempl, WPACKET * thispkt, TLS_RL_RECORD * thiswr) {
  size_t rlen;
  size_t max_frag_len = rl->max_frag_len;
  int isdtls = rl->isdtls;
  size_t mac_size = 0;
  size_t taglen = rl->taglen;
  if (rl->allow_plain_alerts && thistempl->type != 21)
    return 1;
  if (!WPACKET_put_bytes__((thispkt), (thistempl->type), 1)) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls13_meth.c", 418, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  ((thiswr)->length += (1));
  if (rl->isdtls && rl->curr_mtu != 0 && rl->curr_mtu < max_frag_len)
    max_frag_len = rl->curr_mtu;
  rlen = ((thiswr)->length);
  if (rlen < max_frag_len) {
    size_t padding = 0;
    size_t max_padding = max_frag_len - rlen;
    if (rl->padding != ((void *)0)) {
      padding = rl->padding(rl->cbarg, thistempl->type, rlen);
    } else
      if (rl->block_padding > 0 || rl->hs_padding > 0) {
        size_t mask;
        size_t bp = 0;
        size_t remainder;
        if (thistempl->type == 22 && rl->hs_padding > 0)
          bp = rl->hs_padding;
        else
          if (thistempl->type == 21 && rl->hs_padding > 0)
            bp = rl->hs_padding;
          else
            if (thistempl->type == 23 && rl->block_padding > 0)
              bp = rl->block_padding;
        if (bp > 0) {
          mask = bp - 1;
          if ((bp & mask) == 0)
            remainder = rlen & mask;
          else
            remainder = rlen % bp;
          if (remainder == 0)
            padding = 0;
          else
            padding = bp - remainder;
        }
      }
    if (isdtls) {
      if (rl->mac_ctx != ((void *)0))
        mac_size = EVP_MAC_CTX_get_mac_size(rl->mac_ctx);
      if (padding + rlen + taglen + mac_size < 16)
        padding += 16 - (padding + rlen + taglen + mac_size);
    }
    if (padding > 0) {
      if (padding > max_padding)
        padding = max_padding;
      if (!WPACKET_memset(thispkt, 0, padding)) {
        (ERR_new(), ERR_set_debug("ssl/record/methods/tls13_meth.c", 497, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
        return 0;
      }
      ((thiswr)->length += (padding));
    }
  }
  return 1;
}

c_global const struct record_functions_st tls_1_3_funcs = {
  tls13_set_crypto_state, tls13_cipher, ((void *)0), tls_default_set_protocol_version, tls_default_read_n, tls_get_more_records, tls13_validate_record_header, tls13_post_process_record,
  tls_get_max_records_default, tls_write_records_default, tls_allocate_write_buffers_default, tls_initialise_write_packets_default, tls13_get_record_type, tls_prepare_record_header_default, tls13_add_record_padding, tls_prepare_for_encryption_default,
  tls_post_encryption_processing_default, ((void *)0)
};

c_global const struct record_functions_st dtls_1_3_funcs = {
  tls13_set_crypto_state, tls13_cipher, ((void *)0), tls_default_set_protocol_version, tls_default_read_n, dtls_get_more_records, ((void *)0), tls13_post_process_record,
  ((void *)0), tls_write_records_default, tls_allocate_write_buffers_default, tls_initialise_write_packets_default, tls13_get_record_type, dtls_prepare_record_header, tls13_add_record_padding, tls_prepare_for_encryption_default,
  dtls_post_encryption_processing, ((void *)0)
};

c_tu_end sourceTU

end OpenSSL.SslRecordMethods.Tls13Meth
