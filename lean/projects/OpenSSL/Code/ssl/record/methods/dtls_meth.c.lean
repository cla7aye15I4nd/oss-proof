import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslRecordMethods.DtlsMeth

open C99

c_tu_begin sourceTU "ssl/record/methods/dtls_meth.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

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

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int CRYPTO_memcmp(const void * in_a, const void * in_b, size_t len);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_proto int BIO_write_ex(BIO * b, const void * data, size_t dlen, size_t * written);

c_proto int BIO_dump_indent(BIO * b, const void * bytes, int len, int indent);

c_proto int BIO_printf(BIO * bio, const char * format, ...);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto const EVP_MD * EVP_MD_CTX_get0_md(const EVP_MD_CTX * ctx);

c_proto int EVP_CIPHER_get_mode(const EVP_CIPHER * cipher);

c_proto const EVP_CIPHER * EVP_CIPHER_CTX_get0_cipher(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_get_nid(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_get_block_size(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CipherInit_ex2(EVP_CIPHER_CTX * ctx, const EVP_CIPHER * cipher, const unsigned char * key, const unsigned char * iv, int enc, const OSSL_PARAM * params);

c_proto int EVP_CipherUpdate(EVP_CIPHER_CTX * ctx, unsigned char * out, int * outl, const unsigned char * in, int inl);

c_proto int EVP_CipherFinal_ex(EVP_CIPHER_CTX * ctx, unsigned char * outm, int * outl);

c_proto int EVP_CIPHER_CTX_set_padding(EVP_CIPHER_CTX * c, int pad);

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

c_proto pitem * pitem_new_u64(uint64_t prio, void * data);

c_proto void pitem_free(pitem * item);

c_proto pitem * pqueue_insert(pqueue * pq, pitem * item);

c_proto pitem * pqueue_pop(pqueue * pq);

c_proto size_t pqueue_size(pqueue * pq);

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

c_struct dtls_rlayer_record_data_st {
  unsigned char * packet;
  size_t packet_length;
  TLS_RL_RECORD rrec;
};

c_typedef struct dtls_rlayer_record_data_st DTLS_RLAYER_RECORD_DATA;

c_global extern const struct record_functions_st dtls_1_funcs;

c_global extern const struct record_functions_st dtls_1_3_funcs;

c_global extern const struct record_functions_st dtls_any_funcs;

c_proto void ossl_rlayer_fatal(OSSL_RECORD_LAYER * rl, int al, int reason, const char * fmt, ...);

c_proto int tls_increment_sequence_ctr(OSSL_RECORD_LAYER * rl);

c_proto int tls_alloc_buffers(OSSL_RECORD_LAYER * rl);

c_proto int tls_free_buffers(OSSL_RECORD_LAYER * rl);

c_proto uint64_t dtls13_reconstruct_seq_num(uint64_t max_seq_num, uint64_t truncated, size_t seqlen);

c_proto size_t dtls_get_rec_header_size(uint8_t hdr_first_byte);

c_proto int dtls_crypt_sequence_number(EVP_CIPHER_CTX * ctx, unsigned char * seq, size_t seqlen, unsigned char * rec_data);

c_proto int dtls_prev_epoch_allows_type(const OSSL_RECORD_LAYER * crypto_rl, int type);

c_proto size_t tls_get_record_header_len(OSSL_RECORD_LAYER * rl);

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

c_proto int tls_set1_peer(OSSL_RECORD_LAYER * rl, const BIO_ADDR * peer);

c_proto void tls_set_use_urxe(OSSL_RECORD_LAYER * rl, int use_urxe);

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

c_proto int tls_post_encryption_processing_default(OSSL_RECORD_LAYER * rl, size_t mac_size, OSSL_RECORD_TEMPLATE * thistempl, WPACKET * thispkt, TLS_RL_RECORD * thiswr);

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_add_uint64_t(uint64_t a, uint64_t b, int * err) {
  uint64_t r;
  if (!__builtin_add_overflow(a, b, &r))
    return r;
  *err |= 1;
  return a + b;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_sub_uint64_t(uint64_t a, uint64_t b, int * err) {
  if (b > a)
    *err |= 1;
  return a - b;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_mul_uint64_t(uint64_t a, uint64_t b, int * err) {
  uint64_t r;
  if (!__builtin_mul_overflow(a, b, &r))
    return r;
  *err |= 1;
  return r;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_div_uint64_t(uint64_t a, uint64_t b, int * err) {
  if (b != 0)
    return a / b;
  *err |= 1;
  return ((uint64_t)~(uint64_t)0);
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_mod_uint64_t(uint64_t a, uint64_t b, int * err) {
  if (b != 0)
    return a % b;
  *err |= 1;
  return 0;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_div_round_up_uint64_t(uint64_t a, uint64_t b, int * errp) {
  uint64_t x;
  int * err;
  int err_local = 0;
  err = errp != ((void *)0) ? errp : &err_local;
  if (b > 0 && a > 0) {
    if (a < ((uint64_t)~(uint64_t)0) - b)
      return (a + b - 1) / b;
    return a / b + (a % b != 0);
  }
  if (b == 0) {
    *err |= 1;
    return a == 0 ? 0 : ((uint64_t)~(uint64_t)0);
  }
  if (a == 0)
    return 0;
  x = safe_mod_uint64_t(a, b, err);
  return safe_add_uint64_t(safe_div_uint64_t(a, b, err), x != 0, err);
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_muldiv_uint64_t(uint64_t a, uint64_t b, uint64_t c, int * err) {
  int e2 = 0;
  uint64_t q;
  uint64_t r;
  uint64_t x;
  uint64_t y;
  if (c == 0) {
    *err |= 1;
    return a == 0 || b == 0 ? 0 : ((uint64_t)~(uint64_t)0);
  }
  x = safe_mul_uint64_t(a, b, &e2);
  if (!e2)
    return x / c;
  x = a / c;
  y = a % c;
  q = r = 0;
  e2 = 0;
  while (b != 0) {
    if (b % 2 != 0) {
      q = safe_add_uint64_t(q, x, &e2);
      if (r >= c - y) {
        r -= c - y;
        q = safe_add_uint64_t(q, 1, &e2);
      } else {
        r += y;
      }
      if (e2)
        goto overflow;
    }
    b /= 2;
    if (b == 0)
      break;
    x = safe_add_uint64_t(x, x, &e2);
    if (y >= c - y) {
      y -= c - y;
      x = safe_add_uint64_t(x, 1, &e2);
    } else {
      y += y;
    }
    if (e2)
      goto overflow;
  }
  return q;
  overflow:
  *err |= 1;
  return ((uint64_t)~(uint64_t)0);
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_neg_uint64_t(uint64_t a, int * err) {
  if (a == 0)
    return a;
  *err |= 1;
  return 1 + ~a;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_abs_uint64_t(uint64_t a, int * err) {
  return a;
}

c_proto static int dtls_increment_sequence_ctr(OSSL_RECORD_LAYER * rl);

c_fn static int satsub64(uint64_t l1, uint64_t l2) {
  uint64_t max;
  uint64_t min;
  int sign;
  if (l1 > l2) {
    max = l1;
    min = l2;
    sign = 1;
  } else {
    max = l2;
    min = l1;
    sign = -1;
  }
  if (max - min > 128)
    return sign * 128;
  return sign * ((int)(max - min));
}

c_fn static int dtls_record_replay_check(OSSL_RECORD_LAYER * rl, DTLS_BITMAP * bitmap) {
  int cmp;
  unsigned int shift;
  cmp = satsub64(rl->sequence, bitmap->max_seq_num);
  if (cmp > 0) {
    rl->rrec[0].seq_num = rl->sequence;
    return 1;
  }
  shift = -cmp;
  if (shift >= (sizeof((bitmap->map))) * 8)
    return 0;
  else
    if (bitmap->map & ((uint64_t)1 << shift))
      return 0;
  rl->rrec[0].seq_num = rl->sequence;
  return 1;
}

c_fn static void dtls_record_bitmap_update(OSSL_RECORD_LAYER * rl, DTLS_BITMAP * bitmap) {
  int cmp;
  unsigned int shift;
  cmp = satsub64(rl->sequence, bitmap->max_seq_num);
  if (cmp > 0) {
    shift = cmp;
    if (shift < (sizeof((bitmap->map))) * 8)
      bitmap->map <<= shift, bitmap->map |= 1UL;
    else
      bitmap->map = 1UL;
    bitmap->max_seq_num = rl->sequence;
  } else {
    shift = -cmp;
    if (shift < (sizeof((bitmap->map))) * 8)
      bitmap->map |= (uint64_t)1 << shift;
  }
}

c_fn static DTLS_BITMAP * dtls_get_bitmap(OSSL_RECORD_LAYER * rl, TLS_RL_RECORD * rr, unsigned int * is_next_epoch) {
  *is_next_epoch = 0;
  if (rr->epoch == rl->epoch) {
    return &rl->bitmap;
  } else
    if ((rl->version == 65276 || rl->version == 131071) && rl->epoch == 0 && rr->epoch == 2) {
      *is_next_epoch = 1;
    } else
      if (rr->epoch == rl->epoch + 1) {
        *is_next_epoch = 1;
      }
  return ((void *)0);
}

c_fn static void dtls_set_in_init(OSSL_RECORD_LAYER * rl, int in_init) {
  rl->in_init = in_init;
}

c_fn size_t dtls_get_rec_header_size(uint8_t hdr_first_byte) {
  size_t size = 0;
  if ((((hdr_first_byte) & 224) == 32) && __builtin_expect(!!((!(((hdr_first_byte) & 16) == 16)) != 0), 1)) {
    size = 1;
    size += (((hdr_first_byte) & 8) == 8) ? 2 : 1;
    size += (((hdr_first_byte) & 4) == 4) ? 2 : 0;
  } else {
    size = 13;
  }
  return size;
}

c_fn static int dtls_process_record(OSSL_RECORD_LAYER * rl, DTLS_BITMAP * bitmap) {
  int i;
  int enc_err;
  TLS_RL_RECORD * rr;
  int imac_size;
  size_t mac_size = 0;
  size_t rechdrsize = dtls_get_rec_header_size(rl->packet[0]);
  unsigned char md[64];
  unsigned char * macbuf = ((void *)0);
  int ret = 0;
  rr = &rl->rrec[0];
  rr->input = rl->packet + rechdrsize;
  if (rr->length > ((256 + 64) + (16384 + 1024))) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/dtls_meth.c", 168, __func__), ossl_rlayer_fatal)((rl), (22), (150), ((void *)0));
    return 0;
  }
  rr->data = rr->input;
  rr->orig_len = rr->length;
  if (rl->md_ctx != ((void *)0)) {
    const EVP_MD * tmpmd = EVP_MD_CTX_get0_md(rl->md_ctx);
    if (tmpmd != ((void *)0)) {
      imac_size = EVP_MD_get_size(tmpmd);
      if (!__builtin_expect(!!((imac_size > 0 && imac_size <= 64) != 0), 1)) {
        (ERR_new(), ERR_set_debug("ssl/record/methods/dtls_meth.c", 182, __func__), ossl_rlayer_fatal)((rl), (80), ((6 | (2 << 18L))), ((void *)0));
        return 0;
      }
      mac_size = (size_t)imac_size;
    }
  }
  if (rl->use_etm && rl->md_ctx != ((void *)0)) {
    unsigned char * mac;
    if (rr->orig_len < mac_size) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/dtls_meth.c", 193, __func__), ossl_rlayer_fatal)((rl), (50), (160), ((void *)0));
      return 0;
    }
    rr->length -= mac_size;
    mac = rr->data + rr->length;
    i = rl->funcs->mac(rl, rr, md, 0);
    if (i == 0 || CRYPTO_memcmp(md, mac, (size_t)mac_size) != 0) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/dtls_meth.c", 201, __func__), ossl_rlayer_fatal)((rl), (20), (281), ((void *)0));
      return 0;
    }
    mac_size = 0;
  }
  ERR_set_mark();
  enc_err = rl->funcs->cipher(rl, rr, 1, 0, &macbuf, mac_size);
  if (enc_err == 0) {
    ERR_pop_to_mark();
    if (rl->alert != -1) {
      goto end;
    }
    rr->length = 0;
    rl->packet_length = 0;
    goto end;
  }
  ERR_clear_last_mark();
  do {
    BIO * trc_out = ((void *)0);
    if (0) {
      BIO_printf(trc_out, "dec %zd\x0a", rr->length);
      BIO_dump_indent(trc_out, rr->data, (int)rr->length, 4);
    }
  } while (0);
  if (!rl->use_etm && (rl->enc_ctx != ((void *)0)) && (EVP_MD_CTX_get0_md(rl->md_ctx) != ((void *)0))) {
    i = rl->funcs->mac(rl, rr, md, 0);
    if (i == 0 || macbuf == ((void *)0) || CRYPTO_memcmp(md, macbuf, mac_size) != 0)
      enc_err = 0;
    if (rr->length > (16384 + 1024) + mac_size)
      enc_err = 0;
  }
  if (enc_err == 0) {
    rr->length = 0;
    rl->packet_length = 0;
    goto end;
  }
  if (rl->compctx != ((void *)0)) {
    if (rr->length > (16384 + 1024)) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/dtls_meth.c", 269, __func__), ossl_rlayer_fatal)((rl), (22), (140), ((void *)0));
      goto end;
    }
    if (!tls_do_uncompress(rl, rr)) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/dtls_meth.c", 273, __func__), ossl_rlayer_fatal)((rl), (30), (107), ((void *)0));
      goto end;
    }
  }
  if (rr->length > rl->max_frag_len) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/dtls_meth.c", 283, __func__), ossl_rlayer_fatal)((rl), (22), (146), ((void *)0));
    goto end;
  }
  rr->off = 0;
  rl->packet_length = 0;
  dtls_record_bitmap_update(rl, bitmap);
  ret = 1;
  end:
  return ret;
}

c_fn static int dtls_rlayer_buffer_record(OSSL_RECORD_LAYER * rl, struct pqueue_st * queue, uint64_t priority) {
  DTLS_RLAYER_RECORD_DATA * rdata;
  pitem * item;
  if (pqueue_size(queue) >= 16)
    return 0;
  rdata = CRYPTO_malloc((sizeof((*rdata))), "ssl/record/methods/dtls_meth.c", 318);
  item = pitem_new_u64(priority, rdata);
  if (rdata == ((void *)0) || item == ((void *)0)) {
    CRYPTO_free(rdata, "ssl/record/methods/dtls_meth.c", 321);
    pitem_free(item);
    (ERR_new(), ERR_set_debug("ssl/record/methods/dtls_meth.c", 323, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  rdata->packet_length = rl->packet_length;
  rdata->packet = CRYPTO_memdup((rl->packet), rl->packet_length, "ssl/record/methods/dtls_meth.c", 333);
  if (rdata->packet == ((void *)0)) {
    CRYPTO_free(rdata, "ssl/record/methods/dtls_meth.c", 335);
    pitem_free(item);
    (ERR_new(), ERR_set_debug("ssl/record/methods/dtls_meth.c", 337, __func__), ossl_rlayer_fatal)((rl), (80), ((15 | (2 << 18L))), ((void *)0));
    return -1;
  }
  memcpy(&(rdata->rrec), &rl->rrec[0], (sizeof(TLS_RL_RECORD)));
  item->data = rdata;
  if (pqueue_insert(queue, item) == ((void *)0)) {
    CRYPTO_free(rdata->packet, "ssl/record/methods/dtls_meth.c", 346);
    CRYPTO_free(rdata, "ssl/record/methods/dtls_meth.c", 347);
    pitem_free(item);
  }
  return 1;
}

c_fn int dtls_crypt_sequence_number(EVP_CIPHER_CTX * ctx, unsigned char * seq, size_t seqlen, unsigned char * rec_data) {
  unsigned char mask[16];
  int outlen;
  int inlen;
  unsigned char * in;
  unsigned char * iv;
  size_t i;
  unsigned char zeros[16] = { 0 };
  inlen = (int)((sizeof((mask))));
  in = rec_data;
  iv = ((void *)0);
  memset(mask, 0, (sizeof((mask))));
  if (EVP_CIPHER_CTX_get_nid(ctx) == 1019) {
    iv = rec_data;
    in = zeros;
    inlen = (sizeof((zeros)));
  }
  if (!__builtin_expect(!!((inlen >= 0) != 0), 1) || (size_t)inlen > (sizeof((mask))) || !EVP_CIPHER_CTX_set_padding(ctx, 0) || EVP_CipherInit_ex2(ctx, ((void *)0), ((void *)0), iv, 1, ((void *)0)) <= 0 || EVP_CipherUpdate(ctx, mask, &outlen, in, inlen) <= 0 || outlen != inlen || EVP_CipherFinal_ex(ctx, mask + outlen, &outlen) <= 0 || outlen != 0)
    return 0;
  if (!__builtin_expect(!!((seqlen <= (sizeof((mask)))) != 0), 1))
    return 0;
  for (i = 0; i < seqlen; i++)
    seq[i] ^= mask[i];
  OPENSSL_cleanse(mask, (sizeof((mask))));
  return 1;
}

c_fn uint64_t dtls13_reconstruct_seq_num(uint64_t max_seq_num, uint64_t truncated, size_t seqlen) {
  uint64_t mask;
  uint64_t period;
  uint64_t expected;
  uint64_t candidate;
  uint64_t alt;
  uint64_t best;
  uint64_t best_dist;
  uint64_t dist;
  mask = ((((uint64_t)1) << ((seqlen) * 8)) - 1);
  period = mask + 1;
  if (max_seq_num == (18446744073709551615UL))
    return ((18446744073709551615UL) & ~mask) | truncated;
  expected = max_seq_num + 1;
  candidate = (expected & ~mask) | truncated;
  best = candidate;
  best_dist = candidate > expected ? candidate - expected : expected - candidate;
  if (candidate >= period) {
    alt = candidate - period;
    dist = alt > expected ? alt - expected : expected - alt;
    if (dist < best_dist) {
      best = alt;
      best_dist = dist;
    }
  }
  if (candidate <= (18446744073709551615UL) - period) {
    alt = candidate + period;
    dist = alt > expected ? alt - expected : expected - alt;
    if (dist <= best_dist) {
      best = alt;
      best_dist = dist;
    }
  }
  return best;
}

c_fn int dtls_prev_epoch_allows_type(const OSSL_RECORD_LAYER * crypto_rl, int type) {
  return !(crypto_rl->epoch == 2 && type == 23);
}

c_fn static int dtls13_plaintext_allows_type(const OSSL_RECORD_LAYER * rl, int type) {
  return rl->version != 65276 || rl->epoch != 0 || !rl->allow_plain_alerts || type == 21 || (type == 26 && rl->role == 1);
}

c_fn int dtls_get_more_records(OSSL_RECORD_LAYER * rl) {
  int rret;
  size_t more;
  size_t nread = 0;
  TLS_RL_RECORD * rr;
  DTLS_BITMAP * bitmap;
  unsigned int is_next_epoch;
  unsigned char recseqnum[6];
  size_t recseqnumlen = 0;
  size_t rechdrlen = 0;
  size_t recseqnumoffs = 0;
  int buffered_record = 0;
  OSSL_RECORD_LAYER * crypto_rl;
  rl->num_recs = 0;
  rl->curr_rec = 0;
  rl->num_released = 0;
  rr = rl->rrec;
  if (rl->rbuf.buf == ((void *)0)) {
    if (!tls_setup_read_buffer(rl)) {
      return -2;
    }
  }
  again:
  crypto_rl = rl;
  memset(recseqnum, 0, (sizeof((recseqnum))));
  if (rl->rstate != 241 || rl->packet_length < 13) {
    PACKET dtlsrecord;
    unsigned int record_type;
    unsigned int record_version;
    unsigned int epoch;
    unsigned int length;
    uint64_t epoch64;
    if (rl->version == 65276 && buffered_record == 1 && rl->rbuf.left == 0) {
      return 0;
    }
    rret = rl->funcs->read_n(rl, 13, ((&rl->rbuf)->len), 0, 1, &nread);
    if (rret < 1) {
      return rret;
    }
    if (rl->packet_length != 13) {
      rl->packet_length = 0;
      goto again;
    }
    rl->rstate = 241;
    if (!PACKET_buf_init(&dtlsrecord, rl->packet, rl->packet_length) || !PACKET_get_1(&dtlsrecord, &record_type)) {
      rl->packet_length = 0;
      goto again;
    }
    rr->type = (int)record_type;
    if (rl->version == 65276 && rr->type != 21 && rr->type != 22 && rr->type != 26 && !(((rr->type) & 224) == 32)) {
      rr->length = 0;
      rl->packet_length = 0;
      goto again;
    }
    if (((rr->type) & 224) == 32) {
      int cbitisset = (((rr->type) & 16) == 16);
      int sbitisset = (((rr->type) & 8) == 8);
      int lbitisset = (((rr->type) & 4) == 4);
      uint16_t eebits = rr->type & 3;
      record_version = 65277;
      epoch64 = rl->epoch;
      recseqnumlen = sbitisset ? 2 : 1;
      recseqnumoffs = (sizeof((recseqnum))) - recseqnumlen;
      if (cbitisset || !PACKET_copy_bytes(&dtlsrecord, recseqnum + recseqnumoffs, recseqnumlen) || (lbitisset ? !PACKET_get_net_2(&dtlsrecord, &length) : (length = (unsigned int)((&rl->rbuf)->len)) > 0)) {
        rr->length = 0;
        rl->packet_length = 0;
        goto again;
      }
      if ((epoch64 & 3) != eebits) {
        if (eebits == 2 && (epoch64 == 1 || epoch64 == 0)) {
          epoch64 = 2;
        } else
          if (rl->prev_epoch_rl != ((void *)0) && (rl->prev_epoch_rl->epoch & 3) == eebits) {
            epoch64 = rl->prev_epoch_rl->epoch;
            crypto_rl = rl->prev_epoch_rl;
          } else {
            rr->length = 0;
            rl->packet_length = 0;
            goto again;
          }
      }
    } else {
      if (!PACKET_get_net_2(&dtlsrecord, &record_version) || !PACKET_get_net_2(&dtlsrecord, &epoch) || !PACKET_copy_bytes(&dtlsrecord, recseqnum, 6) || !PACKET_get_net_2(&dtlsrecord, &length)) {
        rr->length = 0;
        rl->packet_length = 0;
        goto again;
      }
      epoch64 = epoch;
      recseqnumoffs = 0;
      recseqnumlen = 6;
    }
    rechdrlen = PACKET_data(&dtlsrecord) - rl->packet;
    rr->rec_version = (int)record_version;
    rr->epoch = epoch64;
    rr->length = length;
    if (rl->msg_callback != ((void *)0))
      rl->msg_callback(0, rr->rec_version, 256, rl->packet, rechdrlen, rl->cbarg);
    if (!rl->is_first_record && rr->type != 21 && !(rr->rec_version == 65277 && rl->version == 65276)) {
      if (rr->rec_version != rl->version) {
        rr->length = 0;
        rl->packet_length = 0;
        goto again;
      }
    }
    if (rr->rec_version >> 8 != (rl->version == 131071 ? 254 : rl->version >> 8)) {
      rr->length = 0;
      rl->packet_length = 0;
      goto again;
    }
    if (rr->length > ((256 + 64) + (16384 + 1024))) {
      rr->length = 0;
      rl->packet_length = 0;
      goto again;
    }
    if (rr->length > rl->max_frag_len + (256 + 64)) {
      rr->length = 0;
      rl->packet_length = 0;
      goto again;
    }
  }
  if (rr->length > rl->packet_length - 13) {
    more = rr->length - (nread - rechdrlen);
    rret = rl->funcs->read_n(rl, more, more, 1, 1, &nread);
    if (rret < 1 || nread != more) {
      if (rl->alert != -1) {
        return -2;
      }
      rr->length = 0;
      rl->packet_length = 0;
      goto again;
    }
  }
  rl->rstate = 240;
  if (rl->version == 65276 && rl->epoch != 0 && !(((rr->type) & 224) == 32)) {
    rr->length = 0;
    rl->packet_length = 0;
    goto again;
  }
  if ((((rr->type) & 224) == 32) && rl->version == 65276 && !(rl->in_init && rl->epoch == 0) && ((rl->packet_length < rechdrlen + 16) || (crypto_rl->sn_enc_ctx == ((void *)0) && crypto_rl->mac_ctx == ((void *)0)) || (crypto_rl->sn_enc_ctx != ((void *)0) && !dtls_crypt_sequence_number(crypto_rl->sn_enc_ctx, recseqnum + recseqnumoffs, recseqnumlen, rl->packet + rechdrlen)))) {
    rr->length = 0;
    rl->packet_length = 0;
    goto again;
  }
  if (rl->version == 65276 && rr->epoch == crypto_rl->epoch && (((rr->type) & 224) == 32)) {
    uint64_t truncated = 0;
    size_t i;
    if (!__builtin_expect(!!((recseqnumlen == 1 || recseqnumlen == 2) != 0), 1)) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/dtls_meth.c", 790, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return -2;
    }
    for (i = 0; i < recseqnumlen; i++)
      truncated = (truncated << 8) | recseqnum[recseqnumoffs + i];
    crypto_rl->sequence = dtls13_reconstruct_seq_num(crypto_rl->bitmap.max_seq_num, truncated, recseqnumlen);
  } else {
    rl->sequence = ((uint64_t)recseqnum[0]) << 40;
    rl->sequence |= ((uint64_t)recseqnum[1]) << 32;
    rl->sequence |= ((uint64_t)recseqnum[2]) << 24;
    rl->sequence |= ((uint64_t)recseqnum[3]) << 16;
    rl->sequence |= ((uint64_t)recseqnum[4]) << 8;
    rl->sequence |= ((uint64_t)recseqnum[5]) << 0;
  }
  bitmap = dtls_get_bitmap(crypto_rl, rr, &is_next_epoch);
  if (bitmap == ((void *)0) && !is_next_epoch) {
    rr->length = 0;
    rl->packet_length = 0;
    goto again;
  }
  if (is_next_epoch) {
    if ((rl->in_init && rl->version != 65276) || (rl->in_init && rl->epoch == 0 && rr->epoch == 2) || (rl->version == 65276 && ((rl->in_init && rl->epoch == 0 && rr->epoch == 2) || (rl->epoch == 1 && rr->epoch == 2)))) {
      uint64_t unprocessed_record_priority = rr->seq_num;
      if (rl->version == 65276 || (rr->epoch == 2 && rl->epoch == 0)) {
        if (rr->epoch == 1)
          unprocessed_record_priority = rl->dtls13_epoch_1_seq++;
        else
          if (rr->epoch == 2)
            unprocessed_record_priority = rl->dtls13_epoch_2_seq++;
      }
      if (dtls_rlayer_buffer_record(rl, &rl->unprocessed_rcds, unprocessed_record_priority) < 0) {
        return -2;
      }
      buffered_record = 1;
    }
    rr->length = 0;
    rl->packet_length = 0;
    goto again;
  }
  if (!dtls13_plaintext_allows_type(rl, rr->type)) {
    rr->length = 0;
    rl->packet_length = 0;
    goto again;
  }
  if (crypto_rl != rl) {
    crypto_rl->packet = rl->packet;
    crypto_rl->packet_length = rl->packet_length;
    crypto_rl->rrec[0] = *rr;
  }
  if (!dtls_record_replay_check(crypto_rl, bitmap)) {
    rr->length = 0;
    rl->packet_length = 0;
    goto again;
  }
  if (rr->length == 0)
    goto again;
  if (!dtls_process_record(crypto_rl, bitmap)) {
    if (crypto_rl->alert != -1) {
      rl->alert = crypto_rl->alert;
      return -2;
    }
    rr->length = 0;
    rl->packet_length = 0;
    goto again;
  }
  if (crypto_rl != rl) {
    *rr = crypto_rl->rrec[0];
    rl->packet_length = 0;
  }
  if (rl->funcs->post_process_record && !rl->funcs->post_process_record(rl, rr)) {
    return -2;
  }
  if (crypto_rl != rl && !dtls_prev_epoch_allows_type(crypto_rl, rr->type)) {
    rr->length = 0;
    goto again;
  }
  if (rr->length == 0) {
    rl->packet_length = 0;
    goto again;
  }
  rl->num_recs = 1;
  return 1;
}

c_fn static int dtls_forward_pending_records(OSSL_RECORD_LAYER * rl) {
  TLS_BUFFER * rbuf = &rl->rbuf;
  size_t left;
  size_t written;
  pitem * item;
  DTLS_RLAYER_RECORD_DATA * rdata;
  int ret = 1;
  left = rbuf->left;
  if (left > 0) {
    ret = BIO_write_ex(rl->next, rbuf->buf + rbuf->offset, left, &written);
    rbuf->left = 0;
  }
  while ((item = pqueue_pop(&rl->unprocessed_rcds)) != ((void *)0)) {
    rdata = (DTLS_RLAYER_RECORD_DATA *)item->data;
    ret &= BIO_write_ex(rl->next, rdata->packet, rdata->packet_length, &written);
    CRYPTO_free(rdata->packet, "ssl/record/methods/dtls_meth.c", 971);
    CRYPTO_free(item->data, "ssl/record/methods/dtls_meth.c", 972);
    pitem_free(item);
  }
  return ret;
}

c_fn static int dtls_free(OSSL_RECORD_LAYER * rl) {
  int ret = dtls_forward_pending_records(rl);
  if (rl->prev_epoch_rl != ((void *)0)) {
    ret &= dtls_free(rl->prev_epoch_rl);
    rl->prev_epoch_rl = ((void *)0);
  }
  return tls_free(rl) && ret;
}

c_fn static int dtls_set_prev_epoch_rl(OSSL_RECORD_LAYER * rl, OSSL_RECORD_LAYER * prev) {
  int ret = dtls_forward_pending_records(prev);
  if (prev->prev_epoch_rl != ((void *)0)) {
    ret &= dtls_free(prev->prev_epoch_rl);
    prev->prev_epoch_rl = ((void *)0);
  }
  ret &= tls_release_read_buffer(prev);
  rl->prev_epoch_rl = prev;
  return ret;
}

c_fn static int dtls_new_record_layer(OSSL_LIB_CTX * libctx, const char * propq, int vers, int role, int direction, int level, uint64_t epoch, unsigned char * secret, size_t secretlen, unsigned char * snkey, unsigned char * key, size_t keylen, unsigned char * iv, size_t ivlen, unsigned char * mackey, size_t mackeylen, const EVP_CIPHER * snciph, const EVP_CIPHER * ciph, size_t taglen, int mactype, const EVP_MD * md, COMP_METHOD * comp, const EVP_MD * kdfdigest, BIO * prev, BIO * transport, BIO * next, int use_urxe, const OSSL_PARAM * settings, const OSSL_PARAM * options, const OSSL_DISPATCH * fns, void * cbarg, void * rlarg, OSSL_RECORD_LAYER * * retrl) {
  int ret;
  ret = tls_int_new_record_layer(libctx, propq, vers, role, direction, level, ciph, taglen, md, comp, prev, transport, next, settings, options, fns, cbarg, retrl);
  if (ret != 1)
    return ret;
  (*retrl)->isdtls = 1;
  (*retrl)->epoch = epoch;
  (*retrl)->in_init = 1;
  (*retrl)->dtls13_epoch_1_seq = 0;
  (*retrl)->dtls13_epoch_2_seq = 100;
  (*retrl)->use_urxe = use_urxe;
  switch (vers) {
  case 131071:
    (*retrl)->funcs = &dtls_any_funcs;
  break;
  case 65276:
    (*retrl)->funcs = &dtls_1_3_funcs;
  break;
  case 65277:
  case 65279:
  case 256:
    (*retrl)->funcs = &dtls_1_funcs;
  break;
  default:
    (ERR_new(), ERR_set_debug("ssl/record/methods/dtls_meth.c", 1066, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  ret = -2;
  goto err;
  }
  ret = (*retrl)->funcs->set_crypto_state(*retrl, level, snkey, key, keylen, iv, ivlen, mackey, mackeylen, snciph, ciph, taglen, mactype, md, comp);
  err:
  if (ret != 1) {
    dtls_free(*retrl);
    *retrl = ((void *)0);
  }
  return ret;
}

c_fn int dtls_prepare_record_header(OSSL_RECORD_LAYER * rl, WPACKET * thispkt, OSSL_RECORD_TEMPLATE * templ, uint8_t rectype, unsigned char * * recdata) {
  size_t maxcomplen;
  int unifiedheader = rl->version == 65276 && rl->epoch > 0;
  templ->sequence_number = rl->sequence;
  templ->epoch = rl->epoch;
  *recdata = ((void *)0);
  maxcomplen = templ->buflen;
  if (rl->compctx != ((void *)0))
    maxcomplen += 1024;
  if (unifiedheader) {
    uint8_t fixedbits = 32;
    uint8_t cbit = 0;
    uint8_t sbit = 8;
    uint8_t lbit = 4;
    uint8_t ebits = rl->epoch & 3;
    uint8_t unifiedhdrbits = fixedbits | cbit | sbit | lbit | ebits;
    uint64_t seqnum;
    seqnum = rl->sequence & ((((uint64_t)1) << ((sbit ? 2 : 1) * 8)) - 1);
    if (!WPACKET_put_bytes__((thispkt), (unifiedhdrbits), 1) || (sbit ? !WPACKET_put_bytes__((thispkt), (seqnum), 2) : !WPACKET_put_bytes__((thispkt), (seqnum), 1)) || !WPACKET_start_sub_packet_len__((thispkt), 2) || (rl->eivlen > 0 && !WPACKET_allocate_bytes(thispkt, rl->eivlen, ((void *)0))) || (maxcomplen > 0 && !WPACKET_reserve_bytes(thispkt, maxcomplen, recdata))) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/dtls_meth.c", 1121, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
  } else {
    if (!WPACKET_put_bytes__((thispkt), (rectype), 1) || !WPACKET_put_bytes__((thispkt), (templ->version), 2) || !WPACKET_put_bytes__((thispkt), (templ->epoch), 2) || !WPACKET_put_bytes__((thispkt), (templ->sequence_number), 6) || !WPACKET_start_sub_packet_len__((thispkt), 2) || (rl->eivlen > 0 && !WPACKET_allocate_bytes(thispkt, rl->eivlen, ((void *)0))) || (maxcomplen > 0 && !WPACKET_reserve_bytes(thispkt, maxcomplen, recdata))) {
      (ERR_new(), ERR_set_debug("ssl/record/methods/dtls_meth.c", 1134, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_fn int dtls_post_encryption_processing(OSSL_RECORD_LAYER * rl, size_t mac_size, OSSL_RECORD_TEMPLATE * thistempl, WPACKET * thispkt, TLS_RL_RECORD * thiswr) {
  if (!tls_post_encryption_processing_default(rl, mac_size, thistempl, thispkt, thiswr)) {
    return 0;
  }
  return dtls_increment_sequence_ctr(rl);
}

c_fn static int dtls_increment_sequence_ctr(OSSL_RECORD_LAYER * rl) {
  if (rl->version == 65276)
    return tls_increment_sequence_ctr(rl);
  if (rl->sequence >= 281474976710655ULL) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/dtls_meth.c", 1163, __func__), ossl_rlayer_fatal)((rl), (80), (327), ((void *)0));
    return 0;
  }
  rl->sequence++;
  return 1;
}

c_fn static size_t dtls_get_max_record_overhead(OSSL_RECORD_LAYER * rl) {
  size_t blocksize = 0;
  size_t contenttypelen = 0;
  size_t rchdrlen = tls_get_record_header_len(rl);
  if (rl->enc_ctx != ((void *)0) && (EVP_CIPHER_get_mode(EVP_CIPHER_CTX_get0_cipher(rl->enc_ctx)) == 2))
    blocksize = EVP_CIPHER_CTX_get_block_size(rl->enc_ctx);
  if (rl->version == 65276)
    contenttypelen = 1;
  ((void)(0));
  ((void)(0));
  return rchdrlen + rl->eivlen + blocksize + rl->taglen + contenttypelen;
}

c_fn static int dtls_get_sequence_number(OSSL_RECORD_LAYER * rl, uint64_t * sequence) {
  *sequence = rl->sequence;
  return 1;
}

c_fn static int dtls_set_sequence_number(OSSL_RECORD_LAYER * rl, uint64_t sequence) {
  rl->sequence = sequence;
  return 1;
}

c_fn static int dtls_get_epoch(OSSL_RECORD_LAYER * rl, uint64_t * epoch) {
  *epoch = rl->epoch;
  return 1;
}

c_fn static int dtls_set_curr_mtu(OSSL_RECORD_LAYER * rl, size_t mtu) {
  rl->curr_mtu = mtu;
  return 1;
}

c_fn static size_t dtls_unprocessed_records(OSSL_RECORD_LAYER * rl) {
  return pqueue_size(&rl->unprocessed_rcds);
}

c_global const OSSL_RECORD_METHOD ossl_dtls_record_method = {
  dtls_new_record_layer, dtls_free, tls_unprocessed_read_pending, tls_processed_read_pending, tls_app_data_pending, tls_get_max_records, tls_write_records, tls_retry_write_records,
  tls_read_record, tls_release_record, tls_get_alert_code, tls_set1_bio, tls_set1_peer, tls_set_use_urxe, tls_set_protocol_version, tls_set_plain_alerts,
  tls_set_first_handshake, tls_set_max_pipelines, dtls_set_in_init, tls_get_state, tls_set_options, tls_get_compression, tls_set_max_frag_len, dtls_get_max_record_overhead,
  dtls_increment_sequence_ctr, dtls_get_sequence_number, dtls_set_sequence_number, dtls_get_epoch, dtls_set_curr_mtu, dtls_unprocessed_records, tls_alloc_buffers, tls_free_buffers,
  dtls_set_prev_epoch_rl
};

c_tu_end sourceTU

end OpenSSL.SslRecordMethods.DtlsMeth
