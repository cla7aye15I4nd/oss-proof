import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslRecordMethods.TlsMultib

open C99

c_tu_begin sourceTU "ssl/record/methods/tls_multib.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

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

c_fwd struct evp_mac_ctx_st;

c_typedef struct evp_mac_ctx_st EVP_MAC_CTX;

c_fwd struct comp_ctx_st;

c_typedef struct comp_ctx_st COMP_CTX;

c_fwd struct comp_method_st;

c_typedef struct comp_method_st COMP_METHOD;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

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

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_typedef struct {
  unsigned char * out;
  const unsigned char * inp;
  size_t len;
  unsigned int interleave;
} EVP_CTRL_TLS1_1_MULTIBLOCK_PARAM;

c_proto unsigned long EVP_CIPHER_get_flags(const EVP_CIPHER * cipher);

c_proto const EVP_CIPHER * EVP_CIPHER_CTX_get0_cipher(const EVP_CIPHER_CTX * ctx);

c_proto int EVP_CIPHER_CTX_ctrl(EVP_CIPHER_CTX * ctx, int type, int arg, void * ptr);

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

c_proto int tls_setup_write_buffer(OSSL_RECORD_LAYER * rl, size_t numwpipes, size_t firstlen, size_t nextlen);

c_proto size_t tls_get_max_records_default(OSSL_RECORD_LAYER * rl, uint8_t type, size_t len, size_t maxfrag, size_t * preffrag);

c_proto int tls_write_records_default(OSSL_RECORD_LAYER * rl, OSSL_RECORD_TEMPLATE * templates, size_t numtempl);

c_fn static int tls_is_multiblock_capable(OSSL_RECORD_LAYER * rl, uint8_t type, size_t len, size_t fraglen) {
  if (type == 23 && len >= 4 * fraglen && rl->compctx == ((void *)0) && rl->msg_callback == ((void *)0) && !rl->use_etm && ((rl)->version == 770 || (rl)->version == 771 || (rl)->version == 256 || (rl)->version == 65279 || (rl)->version == 65277) && !(0) && (EVP_CIPHER_get_flags(EVP_CIPHER_CTX_get0_cipher(rl->enc_ctx)) & 4194304) != 0)
    return 1;
  return 0;
}

c_fn size_t tls_get_max_records_multiblock(OSSL_RECORD_LAYER * rl, uint8_t type, size_t len, size_t maxfrag, size_t * preffrag) {
  if (tls_is_multiblock_capable(rl, type, len, *preffrag)) {
    if ((*preffrag & 4095) == 0)
      *preffrag -= 512;
    if (len >= 8 * (*preffrag))
      return 8;
    return 4;
  }
  return tls_get_max_records_default(rl, type, len, maxfrag, preffrag);
}

c_fn static int tls_write_records_multiblock_int(OSSL_RECORD_LAYER * rl, OSSL_RECORD_TEMPLATE * templates, size_t numtempl) {
  size_t i;
  size_t totlen;
  size_t aad_written;
  TLS_BUFFER * wb;
  unsigned char aad[13];
  WPACKET aad_pkt;
  EVP_CTRL_TLS1_1_MULTIBLOCK_PARAM mb_param;
  size_t packlen;
  int packleni;
  if (numtempl != 4 && numtempl != 8)
    return 0;
  for (i = 1; i < numtempl; i++) {
    if (templates[i - 1].type != templates[i].type || templates[i - 1].buflen != templates[i].buflen || templates[i - 1].buf + templates[i - 1].buflen != templates[i].buf)
      return 0;
  }
  totlen = templates[0].buflen * numtempl;
  if (!tls_is_multiblock_capable(rl, templates[0].type, totlen, templates[0].buflen))
    return 0;
  packlen = EVP_CIPHER_CTX_ctrl(rl->enc_ctx, 28, (int)templates[0].buflen, ((void *)0));
  packlen *= numtempl;
  if (!tls_setup_write_buffer(rl, 1, packlen, packlen)) {
    return -1;
  }
  wb = &rl->wbuf[0];
  if (!WPACKET_init_static_len(&aad_pkt, aad, (sizeof((aad))), 0) || !WPACKET_put_bytes__((&aad_pkt), (rl->sequence), 8) || !WPACKET_put_bytes__((&aad_pkt), (templates[0].type), 1) || !WPACKET_put_bytes__((&aad_pkt), (templates[0].version), 2) || !WPACKET_put_bytes__((&aad_pkt), (0), 2) || !WPACKET_get_total_written(&aad_pkt, &aad_written) || aad_written != (sizeof((aad))) || !WPACKET_finish(&aad_pkt)) {
    WPACKET_cleanup(&aad_pkt);
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls_multib.c", 129, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  mb_param.interleave = (unsigned int)numtempl;
  mb_param.out = ((void *)0);
  mb_param.inp = aad;
  mb_param.len = totlen;
  packleni = EVP_CIPHER_CTX_ctrl(rl->enc_ctx, 25, (sizeof((mb_param))), &mb_param);
  packlen = (size_t)packleni;
  if (packleni <= 0 || packlen > wb->len) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls_multib.c", 143, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  mb_param.out = wb->buf;
  mb_param.inp = templates[0].buf;
  mb_param.len = totlen;
  if (EVP_CIPHER_CTX_ctrl(rl->enc_ctx, 26, (sizeof((mb_param))), &mb_param) <= 0) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls_multib.c", 155, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  if (rl->sequence > (18446744073709551615UL) - mb_param.interleave) {
    (ERR_new(), ERR_set_debug("ssl/record/methods/tls_multib.c", 160, __func__), ossl_rlayer_fatal)((rl), (80), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return -1;
  }
  rl->sequence += mb_param.interleave;
  wb->offset = 0;
  wb->left = packlen;
  return 1;
}

c_fn int tls_write_records_multiblock(OSSL_RECORD_LAYER * rl, OSSL_RECORD_TEMPLATE * templates, size_t numtempl) {
  int ret;
  ret = tls_write_records_multiblock_int(rl, templates, numtempl);
  if (ret < 0) {
    return 0;
  }
  if (ret == 0) {
    if (!tls_write_records_default(rl, templates, numtempl)) {
      return 0;
    }
  }
  return 1;
}

c_tu_end sourceTU

end OpenSSL.SslRecordMethods.TlsMultib
