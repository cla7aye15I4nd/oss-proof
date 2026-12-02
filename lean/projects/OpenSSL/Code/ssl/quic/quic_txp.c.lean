import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.QuicTxp

open C99

c_tu_begin sourceTU "ssl/quic/quic_txp.c"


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

c_fwd struct buf_mem_st;

c_typedef struct buf_mem_st BUF_MEM;

c_fwd struct ssl_st;

c_typedef struct ssl_st SSL;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void * CRYPTO_realloc(void * addr, size_t num, const char * file, int line);

c_proto void * CRYPTO_realloc_array(void * addr, size_t num, size_t size, const char * file, int line);

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_proto int BIO_ADDR_copy(BIO_ADDR * dst, const BIO_ADDR * src);

c_proto void BIO_ADDR_clear(BIO_ADDR * ap);

c_proto int BIO_ADDR_family(const BIO_ADDR * ap);

c_struct buf_mem_st {
  size_t length;
  char * data;
  size_t max;
  unsigned long flags;
};

c_proto size_t BUF_MEM_grow(BUF_MEM * str, size_t len);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef void (*ossl_msg_cb)(int, int, int, const void *, size_t, SSL *, void *);

c_enum {
  QUIC_ENC_LEVEL_INITIAL = 0,
  QUIC_ENC_LEVEL_0RTT,
  QUIC_ENC_LEVEL_HANDSHAKE,
  QUIC_ENC_LEVEL_1RTT,
  QUIC_ENC_LEVEL_NUM
};

c_enum { QUIC_PN_SPACE_INITIAL = 0, QUIC_PN_SPACE_HANDSHAKE, QUIC_PN_SPACE_APP, QUIC_PN_SPACE_NUM };

c_pp "__attribute__((unused))"
c_fn static inline uint32_t ossl_quic_enc_level_to_pn_space(uint32_t enc_level) {
  switch (enc_level) {
  case QUIC_ENC_LEVEL_INITIAL:
    return QUIC_PN_SPACE_INITIAL;
  case QUIC_ENC_LEVEL_HANDSHAKE:
    return QUIC_PN_SPACE_HANDSHAKE;
  case QUIC_ENC_LEVEL_0RTT:
  case QUIC_ENC_LEVEL_1RTT:
    return QUIC_PN_SPACE_APP;
  default:
    ((void)(0));
  return QUIC_PN_SPACE_APP;
  }
}

c_typedef uint64_t QUIC_PN;

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_pn_valid(QUIC_PN pn) {
  return pn < (((QUIC_PN)1) << 62);
}

c_struct quic_conn_id_st {
  unsigned char id_len;
  unsigned char id[20];
};

c_typedef struct quic_conn_id_st QUIC_CONN_ID;

c_fwd struct quic_channel_st;

c_typedef struct quic_channel_st QUIC_CHANNEL;

c_fwd struct quic_txpim_st;

c_typedef struct quic_txpim_st QUIC_TXPIM;

c_fwd struct quic_fifd_st;

c_typedef struct quic_fifd_st QUIC_FIFD;

c_fwd struct quic_cfq_st;

c_typedef struct quic_cfq_st QUIC_CFQ;

c_fwd struct ossl_quic_tx_packetiser_st;

c_typedef struct ossl_quic_tx_packetiser_st OSSL_QUIC_TX_PACKETISER;

c_fwd struct ossl_ackm_st;

c_typedef struct ossl_ackm_st OSSL_ACKM;

c_fwd struct ossl_cc_data_st;

c_typedef struct ossl_cc_data_st OSSL_CC_DATA;

c_fwd struct ossl_cc_method_st;

c_typedef struct ossl_cc_method_st OSSL_CC_METHOD;

c_fwd struct quic_stream_map_st;

c_typedef struct quic_stream_map_st QUIC_STREAM_MAP;

c_fwd struct quic_stream_st;

c_typedef struct quic_stream_st QUIC_STREAM;

c_fwd struct quic_sstream_st;

c_typedef struct quic_sstream_st QUIC_SSTREAM;

c_fwd struct quic_rstream_st;

c_typedef struct quic_rstream_st QUIC_RSTREAM;

c_fwd struct ossl_qtx_pkt_st;

c_typedef struct ossl_qtx_pkt_st OSSL_QTX_PKT;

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
c_fn static inline int WPACKET_set_max_size_int(WPACKET * pkt, size_t maxsize) {
  WPACKET_SUB * sub;
  size_t lenbytes;
  if (!__builtin_expect(!!((pkt->subs != ((void *)0)) != 0), 1))
    return 0;
  for (sub = pkt->subs; sub->parent != ((void *)0); sub = sub->parent)
    continue;
  lenbytes = sub->lenbytes;
  if (lenbytes == 0)
    lenbytes = (sizeof((pkt->maxsize)));
  if (maxmaxsize(lenbytes) < maxsize || maxsize < pkt->written)
    return 0;
  pkt->maxsize = maxsize;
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

c_fn static inline int PACKET_buf_init(PACKET * pkt, const unsigned char * buf, size_t len) {
  if (len > (size_t)((18446744073709551615UL) / 2))
    return 0;
  pkt->curr = pkt->msgstart = buf;
  pkt->remaining = len;
  return 1;
}

c_fn static inline int WPACKET_init_static_len(WPACKET * pkt, unsigned char * buf, size_t len, size_t lenbytes) {
  return WPACKET_init_static_len_int(pkt, buf, len, lenbytes);
}

c_fn static inline int WPACKET_finish(WPACKET * pkt) {
  return WPACKET_finish_int(pkt);
}

c_fn static inline int WPACKET_set_max_size(WPACKET * pkt, size_t maxsize) {
  return WPACKET_set_max_size_int(pkt, maxsize);
}

c_fn static inline int WPACKET_get_total_written(WPACKET * pkt, size_t * written) {
  return WPACKET_get_total_written_int(pkt, written);
}

c_fn static inline void WPACKET_cleanup(WPACKET * pkt) {
  WPACKET_cleanup_int(pkt);
}

c_pp "__attribute__((unused))"
c_fn static inline uint32_t ossl_quic_enc_level_to_pkt_type(uint32_t enc_level) {
  switch (enc_level) {
  case QUIC_ENC_LEVEL_INITIAL:
    return 1;
  case QUIC_ENC_LEVEL_HANDSHAKE:
    return 3;
  case QUIC_ENC_LEVEL_0RTT:
    return 2;
  case QUIC_ENC_LEVEL_1RTT:
    return 5;
  default:
    return (4294967295U);
  }
}

c_struct quic_pkt_hdr_st {
  unsigned int type : 8;
  unsigned int spin_bit : 1;
  unsigned int key_phase : 1;
  unsigned int pn_len : 4;
  unsigned int partial : 1;
  unsigned int fixed : 1;
  unsigned int unused : 4;
  unsigned int reserved : 2;
  uint32_t version;
  QUIC_CONN_ID dst_conn_id;
  QUIC_CONN_ID src_conn_id;
  unsigned char pn[4];
  const unsigned char * token;
  size_t token_len;
  size_t len;
  const unsigned char * data;
};

c_typedef struct quic_pkt_hdr_st QUIC_PKT_HDR;

c_proto size_t ossl_quic_wire_get_encoded_pkt_hdr_len(size_t short_conn_id_len, const QUIC_PKT_HDR * hdr);

c_fwd struct ossl_qtx_st;

c_typedef struct {
  uint64_t t;
} OSSL_TIME;

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_ticks2time(uint64_t ticks) {
  OSSL_TIME r;
  r.t = ticks;
  return r;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_zero(void) {
  return ossl_ticks2time(0);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_infinite(void) {
  return ossl_ticks2time(~(uint64_t)0);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_min(OSSL_TIME a, OSSL_TIME b) {
  return a.t < b.t ? a : b;
}

c_fwd struct qlog_st;

c_typedef struct qlog_st QLOG;

c_struct ossl_qtx_iovec_st {
  const unsigned char * buf;
  size_t buf_len;
};

c_typedef struct ossl_qtx_iovec_st OSSL_QTX_IOVEC;

c_typedef struct ossl_qtx_st OSSL_QTX;

c_proto int ossl_qtx_is_enc_level_provisioned(OSSL_QTX * qtx, uint32_t enc_level);

c_proto int ossl_qtx_calculate_plaintext_payload_len(OSSL_QTX * qtx, uint32_t enc_level, size_t ciphertext_len, size_t * plaintext_len);

c_proto int ossl_qtx_calculate_ciphertext_payload_len(OSSL_QTX * qtx, uint32_t enc_level, size_t plaintext_len, size_t * ciphertext_len);

c_struct ossl_qtx_pkt_st {
  QUIC_PKT_HDR * hdr;
  const OSSL_QTX_IOVEC * iovec;
  size_t num_iovec;
  const BIO_ADDR * peer;
  const BIO_ADDR * local;
  QUIC_PN pn;
  uint32_t flags;
};

c_proto int ossl_qtx_write_pkt(OSSL_QTX * qtx, const OSSL_QTX_PKT * pkt);

c_proto void ossl_qtx_finish_dgram(OSSL_QTX * qtx);

c_proto size_t ossl_qtx_get_mdpl(OSSL_QTX * qtx);

c_fwd struct quic_cfq_item_st;

c_typedef struct quic_cfq_item_st QUIC_CFQ_ITEM;

c_struct quic_cfq_item_st {
  QUIC_CFQ_ITEM * pkt_prev;
  QUIC_CFQ_ITEM * pkt_next;
};

c_proto uint64_t ossl_quic_cfq_item_get_frame_type(const QUIC_CFQ_ITEM * item);

c_proto const unsigned char * ossl_quic_cfq_item_get_encoded(const QUIC_CFQ_ITEM * item);

c_proto size_t ossl_quic_cfq_item_get_encoded_len(const QUIC_CFQ_ITEM * item);

c_proto QUIC_CFQ_ITEM * ossl_quic_cfq_get_priority_head(const QUIC_CFQ * cfq, uint32_t pn_space);

c_proto QUIC_CFQ_ITEM * ossl_quic_cfq_item_get_priority_next(const QUIC_CFQ_ITEM * item, uint32_t pn_space);

c_struct ossl_cc_ack_info_st {
  OSSL_TIME tx_time;
  size_t tx_size;
};

c_typedef struct ossl_cc_ack_info_st OSSL_CC_ACK_INFO;

c_struct ossl_cc_loss_info_st {
  OSSL_TIME tx_time;
  size_t tx_size;
};

c_typedef struct ossl_cc_loss_info_st OSSL_CC_LOSS_INFO;

c_struct ossl_cc_ecn_info_st {
  OSSL_TIME largest_acked_time;
};

c_typedef struct ossl_cc_ecn_info_st OSSL_CC_ECN_INFO;

c_typedef OSSL_TIME (*c2lean_fp_1)(void *);

c_struct ossl_cc_method_st {
  OSSL_CC_DATA * (*new)(c2lean_fp_1, void *);
  void (*free)(OSSL_CC_DATA *);
  void (*reset)(OSSL_CC_DATA *);
  int (*set_input_params)(OSSL_CC_DATA *, const OSSL_PARAM *);
  int (*bind_diagnostics)(OSSL_CC_DATA *, OSSL_PARAM *);
  int (*unbind_diagnostics)(OSSL_CC_DATA *, OSSL_PARAM *);
  uint64_t (*get_tx_allowance)(OSSL_CC_DATA *);
  OSSL_TIME (*get_wakeup_deadline)(OSSL_CC_DATA *);
  int (*on_data_sent)(OSSL_CC_DATA *, uint64_t);
  int (*on_data_acked)(OSSL_CC_DATA *, const OSSL_CC_ACK_INFO *);
  int (*on_data_lost)(OSSL_CC_DATA *, const OSSL_CC_LOSS_INFO *);
  int (*on_data_lost_finished)(OSSL_CC_DATA *, uint32_t);
  int (*on_data_invalidated)(OSSL_CC_DATA *, uint64_t);
  int (*on_ecn)(OSSL_CC_DATA *, const OSSL_CC_ECN_INFO *);
};

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_frame_type_is_ack_eliciting(uint64_t frame_type) {
  switch (frame_type) {
  case 0:
  case 2:
  case 3:
  case 28:
  case 29:
    return 0;
  default:
    return 1;
  }
}

c_struct ossl_quic_ack_range_st {
  QUIC_PN start;
  QUIC_PN end;
};

c_typedef struct ossl_quic_ack_range_st OSSL_QUIC_ACK_RANGE;

c_struct ossl_quic_frame_ack_st {
  OSSL_QUIC_ACK_RANGE * ack_ranges;
  size_t num_ack_ranges;
  OSSL_TIME delay_time;
  uint64_t ect0;
  uint64_t ect1;
  uint64_t ecnce;
  unsigned int ecn_present : 1;
};

c_typedef struct ossl_quic_frame_ack_st OSSL_QUIC_FRAME_ACK;

c_struct ossl_quic_frame_stream_st {
  uint64_t stream_id;
  uint64_t offset;
  uint64_t len;
  const unsigned char * data;
  unsigned int has_explicit_len : 1;
  unsigned int is_fin : 1;
};

c_typedef struct ossl_quic_frame_stream_st OSSL_QUIC_FRAME_STREAM;

c_struct ossl_quic_frame_crypto_st {
  uint64_t offset;
  uint64_t len;
  const unsigned char * data;
};

c_typedef struct ossl_quic_frame_crypto_st OSSL_QUIC_FRAME_CRYPTO;

c_struct ossl_quic_frame_reset_stream_st {
  uint64_t stream_id;
  uint64_t app_error_code;
  uint64_t final_size;
};

c_typedef struct ossl_quic_frame_reset_stream_st OSSL_QUIC_FRAME_RESET_STREAM;

c_struct ossl_quic_frame_stop_sending_st {
  uint64_t stream_id;
  uint64_t app_error_code;
};

c_typedef struct ossl_quic_frame_stop_sending_st OSSL_QUIC_FRAME_STOP_SENDING;

c_struct ossl_quic_frame_conn_close_st {
  unsigned int is_app : 1;
  uint64_t error_code;
  uint64_t frame_type;
  char * reason;
  size_t reason_len;
};

c_typedef struct ossl_quic_frame_conn_close_st OSSL_QUIC_FRAME_CONN_CLOSE;

c_proto int ossl_quic_wire_encode_padding(WPACKET * pkt, size_t num_bytes);

c_proto int ossl_quic_wire_encode_frame_ping(WPACKET * pkt);

c_proto int ossl_quic_wire_encode_frame_ack(WPACKET * pkt, uint32_t ack_delay_exponent, const OSSL_QUIC_FRAME_ACK * ack);

c_proto int ossl_quic_wire_encode_frame_reset_stream(WPACKET * pkt, const OSSL_QUIC_FRAME_RESET_STREAM * f);

c_proto int ossl_quic_wire_encode_frame_stop_sending(WPACKET * pkt, const OSSL_QUIC_FRAME_STOP_SENDING * f);

c_proto int ossl_quic_wire_encode_frame_crypto_hdr(WPACKET * hdr, const OSSL_QUIC_FRAME_CRYPTO * f);

c_proto size_t ossl_quic_wire_get_encoded_frame_len_crypto_hdr(const OSSL_QUIC_FRAME_CRYPTO * f);

c_proto int ossl_quic_wire_encode_frame_stream_hdr(WPACKET * pkt, const OSSL_QUIC_FRAME_STREAM * f);

c_proto size_t ossl_quic_wire_get_encoded_frame_len_stream_hdr(const OSSL_QUIC_FRAME_STREAM * f);

c_proto int ossl_quic_wire_encode_frame_max_data(WPACKET * pkt, uint64_t max_data);

c_proto int ossl_quic_wire_encode_frame_max_stream_data(WPACKET * pkt, uint64_t stream_id, uint64_t max_data);

c_proto int ossl_quic_wire_encode_frame_max_streams(WPACKET * pkt, char is_uni, uint64_t max_streams);

c_proto int ossl_quic_wire_encode_frame_conn_close(WPACKET * pkt, const OSSL_QUIC_FRAME_CONN_CLOSE * f);

c_proto int ossl_quic_wire_encode_frame_handshake_done(WPACKET * pkt);

c_proto int ossl_quic_wire_peek_frame_header(PACKET * pkt, uint64_t * type, int * was_minimal);

c_fwd struct ossl_ackm_tx_pkt_st;

c_typedef struct ossl_ackm_tx_pkt_st OSSL_ACKM_TX_PKT;

c_struct ossl_ackm_tx_pkt_st {
  QUIC_PN pkt_num;
  size_t num_bytes;
  OSSL_TIME time;
  QUIC_PN largest_acked;
  unsigned int pkt_space : 2;
  unsigned int is_inflight : 1;
  unsigned int is_ack_eliciting : 1;
  unsigned int is_pto_probe : 1;
  unsigned int is_mtu_probe : 1;
  void (*on_lost)(void *);
  void (*on_acked)(void *);
  void (*on_discarded)(void *);
  void * cb_arg;
  struct {
    OSSL_ACKM_TX_PKT * next;
    OSSL_ACKM_TX_PKT * prev;
  } ossl_list_tx_history;
  struct ossl_ackm_tx_pkt_st * anext;
  struct ossl_ackm_tx_pkt_st * lnext;
};

c_proto int ossl_ackm_on_tx_ack_only_packet(OSSL_ACKM * ackm, OSSL_ACKM_TX_PKT * pkt);

c_proto const OSSL_QUIC_FRAME_ACK * ossl_ackm_get_ack_frame(OSSL_ACKM * ackm, int pkt_space);

c_proto OSSL_TIME ossl_ackm_get_ack_deadline(OSSL_ACKM * ackm, int pkt_space);

c_proto int ossl_ackm_is_ack_desired(OSSL_ACKM * ackm, int pkt_space);

c_struct ossl_ackm_probe_info_st {
  uint32_t anti_deadlock_initial;
  uint32_t anti_deadlock_handshake;
  uint32_t pto[3];
};

c_typedef struct ossl_ackm_probe_info_st OSSL_ACKM_PROBE_INFO;

c_proto OSSL_ACKM_PROBE_INFO * ossl_ackm_get0_probe_request(OSSL_ACKM * ackm);

c_struct quic_txpim_pkt_st {
  OSSL_ACKM_TX_PKT ackm_pkt;
  QUIC_CFQ_ITEM * retx_head;
  QUIC_FIFD * fifd;
  unsigned char pkt_type;
  unsigned int had_handshake_done_frame : 1;
  unsigned int had_max_data_frame : 1;
  unsigned int had_max_streams_bidi_frame : 1;
  unsigned int had_max_streams_uni_frame : 1;
  unsigned int had_ack_frame : 1;
  unsigned int had_conn_close : 1;
};

c_typedef struct quic_txpim_pkt_st QUIC_TXPIM_PKT;

c_struct quic_txpim_chunk_st {
  uint64_t stream_id;
  uint64_t start;
  uint64_t end;
  unsigned int has_fin : 1;
  unsigned int has_stop_sending : 1;
  unsigned int has_reset_stream : 1;
};

c_typedef struct quic_txpim_chunk_st QUIC_TXPIM_CHUNK;

c_proto QUIC_TXPIM_PKT * ossl_quic_txpim_pkt_alloc(QUIC_TXPIM * txpim);

c_proto void ossl_quic_txpim_pkt_release(QUIC_TXPIM * txpim, QUIC_TXPIM_PKT * fpkt);

c_proto int ossl_quic_txpim_pkt_append_chunk(QUIC_TXPIM_PKT * fpkt, const QUIC_TXPIM_CHUNK * chunk);

c_proto void ossl_quic_txpim_pkt_add_cfq_item(QUIC_TXPIM_PKT * fpkt, QUIC_CFQ_ITEM * item);

c_proto size_t ossl_quic_txpim_pkt_get_num_chunks(const QUIC_TXPIM_PKT * fpkt);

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

c_fwd struct quic_txfc_st;

c_typedef struct quic_txfc_st QUIC_TXFC;

c_struct quic_txfc_st {
  QUIC_TXFC * parent;
  uint64_t swm;
  uint64_t cwm;
  char has_become_blocked;
};

c_proto uint64_t ossl_quic_txfc_get_credit(QUIC_TXFC * txfc, uint64_t consumed);

c_proto int ossl_quic_txfc_consume_credit(QUIC_TXFC * txfc, uint64_t num_bytes);

c_proto uint64_t ossl_quic_txfc_get_swm(QUIC_TXFC * txfc);

c_fwd struct quic_rxfc_st;

c_typedef struct quic_rxfc_st QUIC_RXFC;

c_struct quic_rxfc_st {
  uint64_t cwm;
  uint64_t swm;
  uint64_t rwm;
  uint64_t esrwm;
  uint64_t hwm;
  uint64_t cur_window_size;
  uint64_t max_window_size;
  OSSL_TIME epoch_start;
  OSSL_TIME (*now)(void *);
  void * now_arg;
  QUIC_RXFC * parent;
  unsigned char error_code;
  unsigned char has_cwm_changed;
  unsigned char is_fin;
  unsigned char standalone;
};

c_proto uint64_t ossl_quic_rxfc_get_cwm(const QUIC_RXFC * rxfc);

c_proto int ossl_quic_rxfc_has_cwm_changed(QUIC_RXFC * rxfc, int clear);

c_proto int ossl_quic_sstream_get_stream_frame(QUIC_SSTREAM * qss, size_t skip, OSSL_QUIC_FRAME_STREAM * hdr, OSSL_QTX_IOVEC * iov, size_t * num_iov);

c_proto int ossl_quic_sstream_has_pending(QUIC_SSTREAM * qss);

c_proto int ossl_quic_sstream_get_final_size(QUIC_SSTREAM * qss, uint64_t * final_size);

c_proto void ossl_quic_sstream_adjust_iov(size_t len, OSSL_QTX_IOVEC * iov, size_t num_iov);

c_fwd struct quic_stream_list_node_st;

c_typedef struct quic_stream_list_node_st QUIC_STREAM_LIST_NODE;

c_struct quic_stream_list_node_st {
  QUIC_STREAM_LIST_NODE * prev;
  QUIC_STREAM_LIST_NODE * next;
};

c_struct quic_stream_st {
  QUIC_STREAM_LIST_NODE active_node;
  QUIC_STREAM_LIST_NODE accept_node;
  QUIC_STREAM_LIST_NODE ready_for_gc_node;
  QUIC_STREAM * txp_next;
  uint64_t id;
  uint64_t stop_sending_aec;
  uint64_t reset_stream_aec;
  uint64_t peer_stop_sending_aec;
  uint64_t peer_reset_stream_aec;
  uint64_t txp_txfc_new_credit_consumed;
  uint64_t send_final_size;
  QUIC_SSTREAM * sstream;
  QUIC_RSTREAM * rstream;
  QUIC_TXFC txfc;
  QUIC_RXFC rxfc;
  unsigned int type : 8;
  unsigned int send_state : 8;
  unsigned int recv_state : 8;
  unsigned int active : 1;
  unsigned int as_server : 1;
  unsigned int stop_sending : 1;
  unsigned int peer_stop_sending : 1;
  unsigned int txp_sent_fc : 1;
  unsigned int txp_sent_stop_sending : 1;
  unsigned int txp_sent_reset_stream : 1;
  unsigned int txp_drained : 1;
  unsigned int txp_blocked : 1;
  unsigned int want_max_stream_data : 1;
  unsigned int want_stop_sending : 1;
  unsigned int want_reset_stream : 1;
  unsigned int acked_stop_sending : 1;
  unsigned int deleted : 1;
  unsigned int ready_for_gc : 1;
  unsigned int shutdown_flush : 1;
  unsigned int have_final_size : 1;
};

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_stream_has_send_buffer(const QUIC_STREAM * s) {
  switch (s->send_state) {
  case 1:
  case 2:
  case 3:
    return 1;
  default:
    return 0;
  }
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_stream_send_is_reset(const QUIC_STREAM * s) {
  return s->send_state == 5 || s->send_state == 6;
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_stream_send_get_final_size(const QUIC_STREAM * s, uint64_t * final_size) {
  switch (s->send_state) {
  default:
  case 0:
    return 0;
  case 2:
    return ossl_quic_sstream_get_final_size(s->sstream, final_size);
  case 3:
  case 4:
  case 5:
  case 6:
    if (final_size != ((void *)0))
      *final_size = s->send_final_size;
  return 1;
  }
}

c_fwd struct lhash_st_QUIC_STREAM;

c_struct quic_stream_map_st {
  struct lhash_st_QUIC_STREAM * map;
  QUIC_CHANNEL * ch;
  QUIC_STREAM_LIST_NODE active_list;
  QUIC_STREAM_LIST_NODE accept_list;
  QUIC_STREAM_LIST_NODE ready_for_gc_list;
  size_t rr_stepping;
  size_t rr_counter;
  size_t num_accept_bidi;
  size_t num_accept_uni;
  size_t num_shutdown_flush;
  QUIC_STREAM * rr_cur;
  uint64_t (*get_stream_limit_cb)(int, void *);
  void * get_stream_limit_cb_arg;
  QUIC_RXFC * max_streams_bidi_rxfc;
  QUIC_RXFC * max_streams_uni_rxfc;
};

c_proto QUIC_STREAM * ossl_quic_stream_map_get_by_id(QUIC_STREAM_MAP * qsm, uint64_t stream_id);

c_proto void ossl_quic_stream_map_update_state(QUIC_STREAM_MAP * qsm, QUIC_STREAM * s);

c_proto int ossl_quic_stream_map_notify_all_data_sent(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs);

c_proto int ossl_quic_stream_map_notify_reset_stream_acked(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs);

c_proto int ossl_quic_stream_map_schedule_stop_sending(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs);

c_struct quic_stream_iter_st {
  QUIC_STREAM_MAP * qsm;
  QUIC_STREAM * first_stream;
  QUIC_STREAM * stream;
};

c_typedef struct quic_stream_iter_st QUIC_STREAM_ITER;

c_proto void ossl_quic_stream_iter_init(QUIC_STREAM_ITER * it, QUIC_STREAM_MAP * qsm, int advance_rr);

c_proto void ossl_quic_stream_iter_next(QUIC_STREAM_ITER * it);

c_struct ossl_quic_tx_packetiser_args_st {
  QUIC_CONN_ID cur_scid;
  QUIC_CONN_ID cur_dcid;
  BIO_ADDR peer;
  uint32_t ack_delay_exponent;
  OSSL_QTX * qtx;
  QUIC_TXPIM * txpim;
  QUIC_CFQ * cfq;
  OSSL_ACKM * ackm;
  QUIC_STREAM_MAP * qsm;
  QUIC_TXFC * conn_txfc;
  QUIC_RXFC * conn_rxfc;
  QUIC_RXFC * max_streams_bidi_rxfc;
  QUIC_RXFC * max_streams_uni_rxfc;
  const OSSL_CC_METHOD * cc_method;
  OSSL_CC_DATA * cc_data;
  OSSL_TIME (*now)(void *);
  void * now_arg;
  QLOG * (*get_qlog_cb)(void *);
  void * get_qlog_cb_arg;
  uint32_t protocol_version;
  QUIC_SSTREAM * crypto[3];
};

c_typedef struct ossl_quic_tx_packetiser_args_st OSSL_QUIC_TX_PACKETISER_ARGS;

c_proto void ossl_quic_tx_packetiser_consume_unvalidated_credit(OSSL_QUIC_TX_PACKETISER * txp, size_t credit);

c_proto int ossl_quic_tx_packetiser_check_unvalidated_credit(OSSL_QUIC_TX_PACKETISER * txp, size_t req_credit);

c_typedef_fn void ossl_quic_initial_token_free_fn(const unsigned char *, size_t, void *);

c_struct quic_txp_status_st {
  int sent_ack_eliciting;
  int sent_handshake;
  size_t sent_pkt;
};

c_typedef struct quic_txp_status_st QUIC_TXP_STATUS;

c_proto int ossl_quic_tx_packetiser_set_initial_token(OSSL_QUIC_TX_PACKETISER * txp, const unsigned char * token, size_t token_len, ossl_quic_initial_token_free_fn * free_cb, void * free_cb_arg);

c_struct quic_fifd_st {
  QUIC_CFQ * cfq;
  OSSL_ACKM * ackm;
  QUIC_TXPIM * txpim;
  QUIC_SSTREAM * (*get_sstream_by_id)(uint64_t, uint32_t, void *);
  void * get_sstream_by_id_arg;
  void (*regen_frame)(uint64_t, uint64_t, QUIC_TXPIM_PKT *, void *);
  void * regen_frame_arg;
  void (*confirm_frame)(uint64_t, uint64_t, QUIC_TXPIM_PKT *, void *);
  void * confirm_frame_arg;
  void (*sstream_updated)(uint64_t, void *);
  void * sstream_updated_arg;
  QLOG * (*get_qlog_cb)(void *);
  void * get_qlog_cb_arg;
};

c_proto int ossl_quic_fifd_init(QUIC_FIFD * fifd, QUIC_CFQ * cfq, OSSL_ACKM * ackm, QUIC_TXPIM * txpim, QUIC_SSTREAM * (*get_sstream_by_id)(uint64_t, uint32_t, void *), void * get_sstream_by_id_arg, void (*regen_frame)(uint64_t, uint64_t, QUIC_TXPIM_PKT *, void *), void * regen_frame_arg, void (*confirm_frame)(uint64_t, uint64_t, QUIC_TXPIM_PKT *, void *), void * confirm_frame_arg, void (*sstream_updated)(uint64_t, void *), void * sstream_updated_arg, QLOG * (*get_qlog_cb)(void *), void * get_qlog_cb_arg);

c_proto void ossl_quic_fifd_cleanup(QUIC_FIFD * fifd);

c_proto int ossl_quic_fifd_pkt_commit(QUIC_FIFD * fifd, QUIC_TXPIM_PKT * pkt);

c_proto void ossl_quic_fifd_set_qlog_cb(QUIC_FIFD * fifd, QLOG * (*get_qlog_cb)(void *), void * arg);

c_proto void ossl_quic_fifd_pkt_discard_unreliable(QUIC_FIFD * fifd, QUIC_TXPIM_PKT * tpkt);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_fwd struct txp_el;

c_struct txp_el {
  unsigned char * scratch;
  size_t scratch_len;
  OSSL_QTX_IOVEC * iovec;
  size_t alloc_iovec;
};

c_struct ossl_quic_tx_packetiser_st {
  OSSL_QUIC_TX_PACKETISER_ARGS args;
  const unsigned char * initial_token;
  size_t initial_token_len;
  ossl_quic_initial_token_free_fn * initial_token_free_cb;
  void * initial_token_free_cb_arg;
  QUIC_FIFD fifd;
  uint64_t next_pn[3];
  OSSL_TIME last_tx_time;
  size_t unvalidated_credit;
  unsigned int want_handshake_done : 1;
  unsigned int want_max_data : 1;
  unsigned int want_max_streams_bidi : 1;
  unsigned int want_max_streams_uni : 1;
  unsigned int want_ack : 3;
  unsigned int force_ack_eliciting : 3;
  unsigned int want_conn_close : 1;
  unsigned int handshake_complete : 1;
  OSSL_QUIC_FRAME_CONN_CLOSE conn_close_frame;
  uint64_t closing_bytes_recv;
  uint64_t closing_bytes_xmit;
  struct txp_el el[4];
  ossl_msg_cb msg_callback;
  void * msg_callback_arg;
  SSL * msg_callback_ssl;
  void (*ack_tx_cb)(const OSSL_QUIC_FRAME_ACK *, uint32_t, void *);
  void * ack_tx_cb_arg;
};

c_struct tx_helper {
  OSSL_QUIC_TX_PACKETISER * txp;
  size_t max_ppl;
  size_t bytes_appended;
  size_t scratch_bytes;
  size_t reserve;
  size_t num_iovec;
  uint32_t enc_level;
  unsigned int reserve_allowed : 1;
  unsigned int done_implicit : 1;
  struct {
    unsigned char * data;
    WPACKET wpkt;
    unsigned int active : 1;
  } txn;
};

c_proto static void tx_helper_rollback(struct tx_helper * h);

c_proto static int txp_el_ensure_iovec(struct txp_el * el, size_t num);

c_fn static int tx_helper_init(struct tx_helper * h, OSSL_QUIC_TX_PACKETISER * txp, uint32_t enc_level, size_t max_ppl, size_t reserve) {
  if (reserve > max_ppl)
    return 0;
  h->txp = txp;
  h->enc_level = enc_level;
  h->max_ppl = max_ppl;
  h->reserve = reserve;
  h->num_iovec = 0;
  h->bytes_appended = 0;
  h->scratch_bytes = 0;
  h->reserve_allowed = 0;
  h->done_implicit = 0;
  h->txn.data = ((void *)0);
  h->txn.active = 0;
  if (max_ppl > h->txp->el[enc_level].scratch_len) {
    unsigned char * scratch;
    scratch = CRYPTO_realloc(h->txp->el[enc_level].scratch, max_ppl, "ssl/quic/quic_txp.c", 210);
    if (scratch == ((void *)0))
      return 0;
    h->txp->el[enc_level].scratch = scratch;
    h->txp->el[enc_level].scratch_len = max_ppl;
  }
  return 1;
}

c_fn static void tx_helper_cleanup(struct tx_helper * h) {
  if (h->txn.active)
    tx_helper_rollback(h);
  h->txp = ((void *)0);
}

c_fn static void tx_helper_unrestrict(struct tx_helper * h) {
  h->reserve_allowed = 1;
}

c_fn static int tx_helper_append_iovec(struct tx_helper * h, const unsigned char * buf, size_t buf_len) {
  struct txp_el * el = &h->txp->el[h->enc_level];
  if (buf_len == 0)
    return 1;
  if (!__builtin_expect(!!((!h->done_implicit) != 0), 1))
    return 0;
  if (!txp_el_ensure_iovec(el, h->num_iovec + 1))
    return 0;
  el->iovec[h->num_iovec].buf = buf;
  el->iovec[h->num_iovec].buf_len = buf_len;
  ++h->num_iovec;
  h->bytes_appended += buf_len;
  return 1;
}

c_fn static size_t tx_helper_get_space_left(struct tx_helper * h) {
  return h->max_ppl - (h->reserve_allowed ? 0 : h->reserve) - h->bytes_appended;
}

c_fn static WPACKET * tx_helper_begin(struct tx_helper * h) {
  size_t space_left;
  size_t len;
  unsigned char * data;
  struct txp_el * el = &h->txp->el[h->enc_level];
  if (!__builtin_expect(!!((!h->txn.active) != 0), 1))
    return ((void *)0);
  if (!__builtin_expect(!!((!h->done_implicit) != 0), 1))
    return ((void *)0);
  data = (unsigned char *)el->scratch + h->scratch_bytes;
  len = el->scratch_len - h->scratch_bytes;
  space_left = tx_helper_get_space_left(h);
  if (!__builtin_expect(!!((space_left <= len) != 0), 1))
    return ((void *)0);
  if (!WPACKET_init_static_len(&h->txn.wpkt, data, len, 0))
    return ((void *)0);
  if (!WPACKET_set_max_size(&h->txn.wpkt, space_left)) {
    WPACKET_cleanup(&h->txn.wpkt);
    return ((void *)0);
  }
  h->txn.data = data;
  h->txn.active = 1;
  return &h->txn.wpkt;
}

c_fn static void tx_helper_end(struct tx_helper * h, int success) {
  if (success)
    WPACKET_finish(&h->txn.wpkt);
  else
    WPACKET_cleanup(&h->txn.wpkt);
  h->txn.active = 0;
  h->txn.data = ((void *)0);
}

c_fn static void tx_helper_rollback(struct tx_helper * h) {
  if (!h->txn.active)
    return;
  tx_helper_end(h, 0);
}

c_fn static int tx_helper_commit(struct tx_helper * h) {
  size_t l = 0;
  if (!h->txn.active)
    return 0;
  if (!WPACKET_get_total_written(&h->txn.wpkt, &l)) {
    tx_helper_end(h, 0);
    return 0;
  }
  if (!tx_helper_append_iovec(h, h->txn.data, l)) {
    tx_helper_end(h, 0);
    return 0;
  }
  if (h->txp->msg_callback != ((void *)0) && l > 0) {
    uint64_t ftype;
    int ctype = 514;
    PACKET pkt;
    if (!PACKET_buf_init(&pkt, h->txn.data, l) || !ossl_quic_wire_peek_frame_header(&pkt, &ftype, ((void *)0))) {
      tx_helper_end(h, 0);
      return 0;
    }
    if (ftype == 0)
      ctype = 516;
    else
      if ((((ftype) & ~((uint64_t)7)) == 8) || ftype == 6)
        ctype = 515;
    h->txp->msg_callback(1, 1, ctype, h->txn.data, l, h->txp->msg_callback_ssl, h->txp->msg_callback_arg);
  }
  h->scratch_bytes += l;
  tx_helper_end(h, 1);
  return 1;
}

c_struct archetype_data {
  unsigned int allow_ack : 1;
  unsigned int allow_ping : 1;
  unsigned int allow_crypto : 1;
  unsigned int allow_handshake_done : 1;
  unsigned int allow_path_challenge : 1;
  unsigned int allow_path_response : 1;
  unsigned int allow_new_conn_id : 1;
  unsigned int allow_retire_conn_id : 1;
  unsigned int allow_stream_rel : 1;
  unsigned int allow_conn_fc : 1;
  unsigned int allow_conn_close : 1;
  unsigned int allow_cfq_other : 1;
  unsigned int allow_new_token : 1;
  unsigned int allow_force_ack_eliciting : 1;
  unsigned int allow_padding : 1;
  unsigned int require_ack_eliciting : 1;
  unsigned int bypass_cc : 1;
};

c_struct txp_pkt_geom {
  size_t cmpl;
  size_t cmppl;
  size_t hwm;
  size_t pkt_overhead;
  uint32_t archetype;
  struct archetype_data adata;
};

c_struct txp_pkt {
  struct tx_helper h;
  int h_valid;
  QUIC_TXPIM_PKT * tpkt;
  QUIC_STREAM * stream_head;
  QUIC_PKT_HDR phdr;
  struct txp_pkt_geom geom;
  int force_pad;
};

c_proto static QUIC_SSTREAM * get_sstream_by_id(uint64_t stream_id, uint32_t pn_space, void * arg);

c_proto static void on_regen_notify(uint64_t frame_type, uint64_t stream_id, QUIC_TXPIM_PKT * pkt, void * arg);

c_proto static void on_confirm_notify(uint64_t frame_type, uint64_t stream_id, QUIC_TXPIM_PKT * pkt, void * arg);

c_proto static void on_sstream_updated(uint64_t stream_id, void * arg);

c_proto static int sstream_is_pending(QUIC_SSTREAM * sstream);

c_proto static int txp_should_try_staging(OSSL_QUIC_TX_PACKETISER * txp, uint32_t enc_level, uint32_t archetype, uint64_t cc_limit, uint32_t * conn_close_enc_level);

c_proto static size_t txp_determine_pn_len(OSSL_QUIC_TX_PACKETISER * txp);

c_proto static int txp_determine_ppl_from_pl(OSSL_QUIC_TX_PACKETISER * txp, size_t pl, uint32_t enc_level, size_t hdr_len, size_t * r);

c_proto static size_t txp_get_mdpl(OSSL_QUIC_TX_PACKETISER * txp);

c_proto static int txp_generate_for_el(OSSL_QUIC_TX_PACKETISER * txp, struct txp_pkt * pkt, int chosen_for_conn_close);

c_proto static int txp_pkt_init(struct txp_pkt * pkt, OSSL_QUIC_TX_PACKETISER * txp, uint32_t enc_level, uint32_t archetype, size_t running_total);

c_proto static void txp_pkt_cleanup(struct txp_pkt * pkt, OSSL_QUIC_TX_PACKETISER * txp);

c_proto static int txp_pkt_postgen_update_pkt_overhead(struct txp_pkt * pkt, OSSL_QUIC_TX_PACKETISER * txp);

c_proto static int txp_pkt_append_padding(struct txp_pkt * pkt, OSSL_QUIC_TX_PACKETISER * txp, size_t num_bytes);

c_proto static int txp_pkt_commit(OSSL_QUIC_TX_PACKETISER * txp, struct txp_pkt * pkt, uint32_t archetype, int * txpim_pkt_reffed);

c_proto static uint32_t txp_determine_archetype(OSSL_QUIC_TX_PACKETISER * txp, uint64_t cc_limit);

c_fn void ossl_quic_tx_packetiser_set_validated(OSSL_QUIC_TX_PACKETISER * txp) {
  txp->unvalidated_credit = (18446744073709551615UL);
  return;
}

c_fn void ossl_quic_tx_packetiser_add_unvalidated_credit(OSSL_QUIC_TX_PACKETISER * txp, size_t credit) {
  if (txp->unvalidated_credit != (18446744073709551615UL)) {
    if (((18446744073709551615UL) - txp->unvalidated_credit) > (credit * 3))
      txp->unvalidated_credit += credit * 3;
    else
      txp->unvalidated_credit = (18446744073709551615UL) - 1;
  }
  return;
}

c_fn void ossl_quic_tx_packetiser_consume_unvalidated_credit(OSSL_QUIC_TX_PACKETISER * txp, size_t credit) {
  if (txp->unvalidated_credit != (18446744073709551615UL)) {
    if (txp->unvalidated_credit < credit)
      txp->unvalidated_credit = 0;
    else
      txp->unvalidated_credit -= credit;
  }
}

c_fn int ossl_quic_tx_packetiser_check_unvalidated_credit(OSSL_QUIC_TX_PACKETISER * txp, size_t req_credit) {
  return (txp->unvalidated_credit >= req_credit);
}

c_fn OSSL_QUIC_TX_PACKETISER * ossl_quic_tx_packetiser_new(const OSSL_QUIC_TX_PACKETISER_ARGS * args) {
  OSSL_QUIC_TX_PACKETISER * txp;
  if (args == ((void *)0) || args->qtx == ((void *)0) || args->txpim == ((void *)0) || args->cfq == ((void *)0) || args->ackm == ((void *)0) || args->qsm == ((void *)0) || args->conn_txfc == ((void *)0) || args->conn_rxfc == ((void *)0) || args->max_streams_bidi_rxfc == ((void *)0) || args->max_streams_uni_rxfc == ((void *)0) || args->protocol_version == 0) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_txp.c", 556, __func__), ERR_set_error)((20), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  txp = CRYPTO_zalloc((sizeof((*txp))), "ssl/quic/quic_txp.c", 560);
  if (txp == ((void *)0))
    return ((void *)0);
  txp->args = *args;
  txp->last_tx_time = ossl_time_zero();
  if (!ossl_quic_fifd_init(&txp->fifd, txp->args.cfq, txp->args.ackm, txp->args.txpim, get_sstream_by_id, txp, on_regen_notify, txp, on_confirm_notify, txp, on_sstream_updated, txp, args->get_qlog_cb, args->get_qlog_cb_arg)) {
    CRYPTO_free(txp, "ssl/quic/quic_txp.c", 575);
    return ((void *)0);
  }
  return txp;
}

c_fn void ossl_quic_tx_packetiser_free(OSSL_QUIC_TX_PACKETISER * txp) {
  uint32_t enc_level;
  if (txp == ((void *)0))
    return;
  ossl_quic_tx_packetiser_set_initial_token(txp, ((void *)0), 0, ((void *)0), ((void *)0));
  ossl_quic_fifd_cleanup(&txp->fifd);
  CRYPTO_free(txp->conn_close_frame.reason, "ssl/quic/quic_txp.c", 591);
  for (enc_level = QUIC_ENC_LEVEL_INITIAL; enc_level < QUIC_ENC_LEVEL_NUM; ++enc_level) {
    CRYPTO_free(txp->el[enc_level].iovec, "ssl/quic/quic_txp.c", 596);
    CRYPTO_free(txp->el[enc_level].scratch, "ssl/quic/quic_txp.c", 597);
  }
  CRYPTO_free(txp, "ssl/quic/quic_txp.c", 600);
}

c_fn static int txp_check_token_len(size_t token_len, size_t mdpl) {
  if (token_len == 0)
    return 1;
  if (token_len >= mdpl)
    return 0;
  if (160 >= mdpl)
    return 0;
  if (token_len > mdpl - 160)
    return 0;
  return 1;
}

c_fn int ossl_quic_tx_packetiser_set_initial_token(OSSL_QUIC_TX_PACKETISER * txp, const unsigned char * token, size_t token_len, ossl_quic_initial_token_free_fn * free_cb, void * free_cb_arg) {
  if (!txp_check_token_len(token_len, txp_get_mdpl(txp)))
    return 0;
  if (txp->initial_token != ((void *)0) && txp->initial_token_free_cb != ((void *)0))
    txp->initial_token_free_cb(txp->initial_token, txp->initial_token_len, txp->initial_token_free_cb_arg);
  txp->initial_token = token;
  txp->initial_token_len = token_len;
  txp->initial_token_free_cb = free_cb;
  txp->initial_token_free_cb_arg = free_cb_arg;
  return 1;
}

c_fn int ossl_quic_tx_packetiser_set_protocol_version(OSSL_QUIC_TX_PACKETISER * txp, uint32_t protocol_version) {
  txp->args.protocol_version = protocol_version;
  return 1;
}

c_fn int ossl_quic_tx_packetiser_set_cur_dcid(OSSL_QUIC_TX_PACKETISER * txp, const QUIC_CONN_ID * dcid) {
  if (dcid == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_txp.c", 682, __func__), ERR_set_error)((20), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  txp->args.cur_dcid = *dcid;
  return 1;
}

c_fn int ossl_quic_tx_packetiser_set_cur_scid(OSSL_QUIC_TX_PACKETISER * txp, const QUIC_CONN_ID * scid) {
  if (scid == ((void *)0)) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_txp.c", 694, __func__), ERR_set_error)((20), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  txp->args.cur_scid = *scid;
  return 1;
}

c_fn int ossl_quic_tx_packetiser_set_peer(OSSL_QUIC_TX_PACKETISER * txp, const BIO_ADDR * peer) {
  if (peer == ((void *)0)) {
    BIO_ADDR_clear(&txp->args.peer);
    return 1;
  }
  return BIO_ADDR_copy(&txp->args.peer, peer);
}

c_fn int ossl_quic_tx_packetiser_set_ack_delay_exponent(OSSL_QUIC_TX_PACKETISER * txp, uint32_t exp) {
  if (exp > 20) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_txp.c", 718, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  txp->args.ack_delay_exponent = exp;
  return 1;
}

c_fn void ossl_quic_tx_packetiser_set_ack_tx_cb(OSSL_QUIC_TX_PACKETISER * txp, void (*cb)(const OSSL_QUIC_FRAME_ACK *, uint32_t, void *), void * cb_arg) {
  txp->ack_tx_cb = cb;
  txp->ack_tx_cb_arg = cb_arg;
}

c_fn void ossl_quic_tx_packetiser_set_qlog_cb(OSSL_QUIC_TX_PACKETISER * txp, QLOG * (*get_qlog_cb)(void *), void * get_qlog_cb_arg) {
  ossl_quic_fifd_set_qlog_cb(&txp->fifd, get_qlog_cb, get_qlog_cb_arg);
}

c_fn int ossl_quic_tx_packetiser_discard_enc_level(OSSL_QUIC_TX_PACKETISER * txp, uint32_t enc_level) {
  if (enc_level >= QUIC_ENC_LEVEL_NUM) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_txp.c", 747, __func__), ERR_set_error)((20), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (enc_level != QUIC_ENC_LEVEL_0RTT)
    txp->args.crypto[ossl_quic_enc_level_to_pn_space(enc_level)] = ((void *)0);
  return 1;
}

c_fn void ossl_quic_tx_packetiser_notify_handshake_complete(OSSL_QUIC_TX_PACKETISER * txp) {
  txp->handshake_complete = 1;
}

c_fn void ossl_quic_tx_packetiser_schedule_handshake_done(OSSL_QUIC_TX_PACKETISER * txp) {
  txp->want_handshake_done = 1;
}

c_fn void ossl_quic_tx_packetiser_schedule_ack_eliciting(OSSL_QUIC_TX_PACKETISER * txp, uint32_t pn_space) {
  txp->force_ack_eliciting |= (1UL << pn_space);
}

c_fn void ossl_quic_tx_packetiser_schedule_ack(OSSL_QUIC_TX_PACKETISER * txp, uint32_t pn_space) {
  txp->want_ack |= (1UL << pn_space);
}

c_fn int ossl_quic_tx_packetiser_generate(OSSL_QUIC_TX_PACKETISER * txp, QUIC_TXP_STATUS * status) {
  int res = 0;
  int rc;
  uint32_t archetype;
  uint32_t enc_level;
  uint32_t conn_close_enc_level = QUIC_ENC_LEVEL_NUM;
  struct txp_pkt pkt[4];
  size_t pkts_done = 0;
  uint64_t cc_limit = txp->args.cc_method->get_tx_allowance(txp->args.cc_data);
  int need_padding = 0;
  int txpim_pkt_reffed;
  memset(status, 0, (sizeof((*status))));
  for (enc_level = QUIC_ENC_LEVEL_INITIAL; enc_level < QUIC_ENC_LEVEL_NUM; ++enc_level)
    pkt[enc_level].h_valid = 0;
  ossl_qtx_finish_dgram(txp->args.qtx);
  archetype = txp_determine_archetype(txp, cc_limit);
  for (enc_level = QUIC_ENC_LEVEL_INITIAL; enc_level < QUIC_ENC_LEVEL_NUM; ++enc_level) {
    size_t running_total = (enc_level > QUIC_ENC_LEVEL_INITIAL) ? pkt[enc_level - 1].geom.hwm : 0;
    pkt[enc_level].geom.hwm = running_total;
    if (!txp_should_try_staging(txp, enc_level, archetype, cc_limit, &conn_close_enc_level))
      continue;
    if (!txp_pkt_init(&pkt[enc_level], txp, enc_level, archetype, running_total))
      break;
    rc = txp_generate_for_el(txp, &pkt[enc_level], conn_close_enc_level == enc_level);
    if (rc != 1)
      goto out;
    if (pkt[enc_level].force_pad)
      need_padding = 1;
    pkt[enc_level].geom.hwm = running_total + pkt[enc_level].h.bytes_appended + pkt[enc_level].geom.pkt_overhead;
  }
  if (pkt[QUIC_ENC_LEVEL_INITIAL].h_valid && pkt[QUIC_ENC_LEVEL_INITIAL].h.bytes_appended > 0)
    need_padding = 1;
  if (need_padding) {
    size_t total_dgram_size = 0;
    const size_t min_dpl = 1200;
    uint32_t pad_el = QUIC_ENC_LEVEL_NUM;
    for (enc_level = QUIC_ENC_LEVEL_INITIAL; enc_level < QUIC_ENC_LEVEL_NUM; ++enc_level)
      if (pkt[enc_level].h_valid && pkt[enc_level].h.bytes_appended > 0) {
        if (pad_el == QUIC_ENC_LEVEL_NUM && pkt[enc_level].geom.adata.allow_padding && !pkt[enc_level].h.done_implicit)
          pad_el = enc_level;
        txp_pkt_postgen_update_pkt_overhead(&pkt[enc_level], txp);
        total_dgram_size += pkt[enc_level].geom.pkt_overhead + pkt[enc_level].h.bytes_appended;
      }
    if (pad_el != QUIC_ENC_LEVEL_NUM && total_dgram_size < min_dpl) {
      size_t deficit = min_dpl - total_dgram_size;
      if (!txp_pkt_append_padding(&pkt[pad_el], txp, deficit))
        goto out;
      total_dgram_size += deficit;
      pkt[pad_el].tpkt->ackm_pkt.is_inflight = 1;
    }
    if (total_dgram_size < min_dpl) {
      res = 1;
      goto out;
    }
  }
  for (enc_level = QUIC_ENC_LEVEL_INITIAL; enc_level < QUIC_ENC_LEVEL_NUM; ++enc_level) {
    if (!pkt[enc_level].h_valid)
      continue;
    if (pkt[enc_level].h.bytes_appended == 0)
      continue;
    if (!ossl_quic_tx_packetiser_check_unvalidated_credit(txp, pkt[enc_level].h.bytes_appended + pkt[enc_level].geom.pkt_overhead)) {
      res = 2;
      goto out;
    }
    ossl_quic_tx_packetiser_consume_unvalidated_credit(txp, pkt[enc_level].h.bytes_appended + pkt[enc_level].geom.pkt_overhead);
    rc = txp_pkt_commit(txp, &pkt[enc_level], archetype, &txpim_pkt_reffed);
    if (rc) {
      status->sent_ack_eliciting = status->sent_ack_eliciting || pkt[enc_level].tpkt->ackm_pkt.is_ack_eliciting;
      if (enc_level == QUIC_ENC_LEVEL_HANDSHAKE)
        status->sent_handshake = (pkt[enc_level].h_valid && pkt[enc_level].h.bytes_appended > 0);
    }
    if (txpim_pkt_reffed)
      pkt[enc_level].tpkt = ((void *)0);
    if (!rc)
      goto out;
    ++pkts_done;
  }
  res = 1;
  out:
  ossl_qtx_finish_dgram(txp->args.qtx);
  for (enc_level = QUIC_ENC_LEVEL_INITIAL; enc_level < QUIC_ENC_LEVEL_NUM; ++enc_level)
    txp_pkt_cleanup(&pkt[enc_level], txp);
  status->sent_pkt = pkts_done;
  return res;
}

c_global static const struct archetype_data archetypes[4][3] = { { {
      1, 1, 1, 0, 0, 0, 0, 0,
      0, 0, 1, 0, 0, 1, 1, 0,
      0
    }, {
      1, 1, 1, 0, 0, 0, 0, 0,
      0, 0, 1, 0, 0, 1, 1, 1,
      1
    }, {
      1, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 1, 0, 0,
      1
    } }, { {
      0, 1, 0, 0, 0, 0, 1, 1,
      1, 1, 1, 0, 0, 0, 1, 0,
      0
    }, {
      0, 1, 0, 0, 0, 0, 1, 1,
      1, 1, 1, 0, 0, 0, 1, 1,
      1
    }, {
      0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0,
      1
    } }, { {
      1, 1, 1, 0, 0, 0, 0, 0,
      0, 0, 1, 0, 0, 1, 1, 0,
      0
    }, {
      1, 1, 1, 0, 0, 0, 0, 0,
      0, 0, 1, 0, 0, 1, 1, 1,
      1
    }, {
      1, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 1, 0, 0,
      1
    } }, { {
      1, 1, 1, 1, 0, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 0,
      0
    }, {
      1, 1, 1, 1, 0, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1,
      1
    }, {
      1, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 1, 0, 0,
      1
    } } };

c_fn static int txp_get_archetype_data(uint32_t enc_level, uint32_t archetype, struct archetype_data * a) {
  if (enc_level >= QUIC_ENC_LEVEL_NUM || archetype >= 3)
    return 0;
  *a = archetypes[enc_level][archetype];
  return 1;
}

c_fn static int txp_determine_geometry(OSSL_QUIC_TX_PACKETISER * txp, uint32_t archetype, uint32_t enc_level, size_t running_total, QUIC_PKT_HDR * phdr, struct txp_pkt_geom * geom) {
  size_t mdpl;
  size_t cmpl;
  size_t hdr_len;
  if (!txp_get_archetype_data(enc_level, archetype, &geom->adata))
    return 0;
  phdr->type = ossl_quic_enc_level_to_pkt_type(enc_level);
  phdr->spin_bit = 0;
  phdr->pn_len = (unsigned int)txp_determine_pn_len(txp);
  phdr->partial = 0;
  phdr->fixed = 1;
  phdr->reserved = 0;
  phdr->version = txp->args.protocol_version;
  phdr->dst_conn_id = txp->args.cur_dcid;
  phdr->src_conn_id = txp->args.cur_scid;
  phdr->len = (16384 - 1) - phdr->pn_len;
  if (enc_level == QUIC_ENC_LEVEL_INITIAL) {
    phdr->token = txp->initial_token;
    phdr->token_len = txp->initial_token_len;
  } else {
    phdr->token = ((void *)0);
    phdr->token_len = 0;
  }
  hdr_len = ossl_quic_wire_get_encoded_pkt_hdr_len(phdr->dst_conn_id.id_len, phdr);
  if (hdr_len == 0)
    return 0;
  mdpl = txp_get_mdpl(txp);
  if (running_total > mdpl)
    cmpl = 0;
  else
    cmpl = mdpl - running_total;
  if (!txp_determine_ppl_from_pl(txp, cmpl, enc_level, hdr_len, &geom->cmppl))
    return 0;
  geom->cmpl = cmpl;
  geom->pkt_overhead = cmpl - geom->cmppl;
  geom->archetype = archetype;
  return 1;
}

c_fn static uint32_t txp_determine_archetype(OSSL_QUIC_TX_PACKETISER * txp, uint64_t cc_limit) {
  OSSL_ACKM_PROBE_INFO * probe_info = ossl_ackm_get0_probe_request(txp->args.ackm);
  uint32_t pn_space;
  if (probe_info->anti_deadlock_initial > 0 || probe_info->anti_deadlock_handshake > 0)
    return 1;
  for (pn_space = QUIC_PN_SPACE_INITIAL; pn_space < QUIC_PN_SPACE_NUM; ++pn_space)
    if (probe_info->pto[pn_space] > 0)
      return 1;
  if (cc_limit == 0)
    return 2;
  return 0;
}

c_fn static int txp_should_try_staging(OSSL_QUIC_TX_PACKETISER * txp, uint32_t enc_level, uint32_t archetype, uint64_t cc_limit, uint32_t * conn_close_enc_level) {
  struct archetype_data a;
  uint32_t pn_space = ossl_quic_enc_level_to_pn_space(enc_level);
  QUIC_CFQ_ITEM * cfq_item;
  if (!ossl_qtx_is_enc_level_provisioned(txp->args.qtx, enc_level))
    return 0;
  if (!txp_get_archetype_data(enc_level, archetype, &a))
    return 0;
  if (!a.bypass_cc && cc_limit == 0)
    return 0;
  if (*conn_close_enc_level > enc_level && *conn_close_enc_level != QUIC_ENC_LEVEL_1RTT)
    *conn_close_enc_level = enc_level;
  if (a.allow_force_ack_eliciting) {
    OSSL_ACKM_PROBE_INFO * probe_info = ossl_ackm_get0_probe_request(txp->args.ackm);
    if ((enc_level == QUIC_ENC_LEVEL_INITIAL && probe_info->anti_deadlock_initial > 0) || (enc_level == QUIC_ENC_LEVEL_HANDSHAKE && probe_info->anti_deadlock_handshake > 0) || probe_info->pto[pn_space] > 0)
      return 1;
  }
  if (a.allow_crypto && sstream_is_pending(txp->args.crypto[pn_space]))
    return 1;
  if (a.allow_ack && (ossl_ackm_is_ack_desired(txp->args.ackm, pn_space) || (txp->want_ack & (1UL << pn_space)) != 0))
    return 1;
  if (a.allow_force_ack_eliciting && (txp->force_ack_eliciting & (1UL << pn_space)) != 0)
    return 1;
  if (a.allow_conn_fc && (txp->want_max_data || ossl_quic_rxfc_has_cwm_changed(txp->args.conn_rxfc, 0)))
    return 1;
  if (a.allow_conn_fc && (txp->want_max_streams_bidi || ossl_quic_rxfc_has_cwm_changed(txp->args.max_streams_bidi_rxfc, 0) || txp->want_max_streams_uni || ossl_quic_rxfc_has_cwm_changed(txp->args.max_streams_uni_rxfc, 0)))
    return 1;
  if (a.allow_handshake_done && txp->want_handshake_done)
    return 1;
  if (a.allow_conn_close && txp->want_conn_close && *conn_close_enc_level == enc_level)
    return 1;
  if (enc_level != QUIC_ENC_LEVEL_0RTT)
    for (cfq_item = ossl_quic_cfq_get_priority_head(txp->args.cfq, pn_space); cfq_item != ((void *)0); cfq_item = ossl_quic_cfq_item_get_priority_next(cfq_item, pn_space)) {
      uint64_t frame_type = ossl_quic_cfq_item_get_frame_type(cfq_item);
      switch (frame_type) {
      case 24:
        if (a.allow_new_conn_id)
          return 1;
      break;
      case 25:
        if (a.allow_retire_conn_id)
          return 1;
      break;
      case 7:
        if (a.allow_new_token)
          return 1;
      break;
      case 27:
        if (a.allow_path_response)
          return 1;
      break;
      default:
        if (a.allow_cfq_other)
          return 1;
      break;
      }
    }
  if (a.allow_stream_rel && txp->handshake_complete) {
    QUIC_STREAM_ITER it;
    ossl_quic_stream_iter_init(&it, txp->args.qsm, 0);
    if (it.stream != ((void *)0))
      return 1;
  }
  return 0;
}

c_fn static int sstream_is_pending(QUIC_SSTREAM * sstream) {
  OSSL_QUIC_FRAME_STREAM hdr;
  OSSL_QTX_IOVEC iov[2];
  size_t num_iov = ((sizeof((iov))) / (sizeof(((iov)[0]))));
  return ossl_quic_sstream_get_stream_frame(sstream, 0, &hdr, iov, &num_iov);
}

c_fn static size_t txp_determine_pn_len(OSSL_QUIC_TX_PACKETISER * txp) {
  return 4;
}

c_fn static int txp_determine_ppl_from_pl(OSSL_QUIC_TX_PACKETISER * txp, size_t pl, uint32_t enc_level, size_t hdr_len, size_t * r) {
  if (pl < hdr_len)
    return 0;
  pl -= hdr_len;
  if (!ossl_qtx_calculate_plaintext_payload_len(txp->args.qtx, enc_level, pl, &pl))
    return 0;
  *r = pl;
  return 1;
}

c_fn static size_t txp_get_mdpl(OSSL_QUIC_TX_PACKETISER * txp) {
  return ossl_qtx_get_mdpl(txp->args.qtx);
}

c_fn static QUIC_SSTREAM * get_sstream_by_id(uint64_t stream_id, uint32_t pn_space, void * arg) {
  OSSL_QUIC_TX_PACKETISER * txp = arg;
  QUIC_STREAM * s;
  if (stream_id == (18446744073709551615UL))
    return txp->args.crypto[pn_space];
  s = ossl_quic_stream_map_get_by_id(txp->args.qsm, stream_id);
  if (s == ((void *)0))
    return ((void *)0);
  return s->sstream;
}

c_fn static void on_regen_notify(uint64_t frame_type, uint64_t stream_id, QUIC_TXPIM_PKT * pkt, void * arg) {
  OSSL_QUIC_TX_PACKETISER * txp = arg;
  switch (frame_type) {
  case 30:
    txp->want_handshake_done = 1;
  break;
  case 16:
    txp->want_max_data = 1;
  break;
  case 18:
    txp->want_max_streams_bidi = 1;
  break;
  case 19:
    txp->want_max_streams_uni = 1;
  break;
  case 3:
    txp->want_ack |= (1UL << pkt->ackm_pkt.pkt_space);
  break;
  case 17:
    {
      QUIC_STREAM * s = ossl_quic_stream_map_get_by_id(txp->args.qsm, stream_id);
      if (s == ((void *)0))
        return;
      s->want_max_stream_data = 1;
      ossl_quic_stream_map_update_state(txp->args.qsm, s);
    }
  break;
  case 5:
    {
      QUIC_STREAM * s = ossl_quic_stream_map_get_by_id(txp->args.qsm, stream_id);
      if (s == ((void *)0))
        return;
      ossl_quic_stream_map_schedule_stop_sending(txp->args.qsm, s);
    }
  break;
  case 4:
    {
      QUIC_STREAM * s = ossl_quic_stream_map_get_by_id(txp->args.qsm, stream_id);
      if (s == ((void *)0))
        return;
      s->want_reset_stream = 1;
      ossl_quic_stream_map_update_state(txp->args.qsm, s);
    }
  break;
  default:
    ((void)(0));
  break;
  }
}

c_fn static int txp_need_ping(OSSL_QUIC_TX_PACKETISER * txp, uint32_t pn_space, const struct archetype_data * adata) {
  return adata->allow_ping && (adata->require_ack_eliciting || (txp->force_ack_eliciting & (1UL << pn_space)) != 0);
}

c_fn static int txp_pkt_init(struct txp_pkt * pkt, OSSL_QUIC_TX_PACKETISER * txp, uint32_t enc_level, uint32_t archetype, size_t running_total) {
  uint32_t pn_space = ossl_quic_enc_level_to_pn_space(enc_level);
  if (!txp_determine_geometry(txp, archetype, enc_level, running_total, &pkt->phdr, &pkt->geom))
    return 0;
  if (!tx_helper_init(&pkt->h, txp, enc_level, pkt->geom.cmppl, txp_need_ping(txp, pn_space, &pkt->geom.adata) ? 1 : 0))
    return 0;
  pkt->h_valid = 1;
  pkt->tpkt = ((void *)0);
  pkt->stream_head = ((void *)0);
  pkt->force_pad = 0;
  return 1;
}

c_fn static void txp_pkt_cleanup(struct txp_pkt * pkt, OSSL_QUIC_TX_PACKETISER * txp) {
  if (!pkt->h_valid)
    return;
  tx_helper_cleanup(&pkt->h);
  pkt->h_valid = 0;
  if (pkt->tpkt != ((void *)0)) {
    ossl_quic_txpim_pkt_release(txp->args.txpim, pkt->tpkt);
    pkt->tpkt = ((void *)0);
  }
}

c_fn static int txp_pkt_postgen_update_pkt_overhead(struct txp_pkt * pkt, OSSL_QUIC_TX_PACKETISER * txp) {
  size_t hdr_len;
  size_t ciphertext_len;
  if (pkt->h.enc_level == QUIC_ENC_LEVEL_INITIAL)
    return 1;
  if (!ossl_qtx_calculate_ciphertext_payload_len(txp->args.qtx, pkt->h.enc_level, pkt->h.bytes_appended, &ciphertext_len))
    return 0;
  pkt->phdr.len = ciphertext_len;
  hdr_len = ossl_quic_wire_get_encoded_pkt_hdr_len(pkt->phdr.dst_conn_id.id_len, &pkt->phdr);
  pkt->geom.pkt_overhead = hdr_len + ciphertext_len - pkt->h.bytes_appended;
  return 1;
}

c_fn static void on_confirm_notify(uint64_t frame_type, uint64_t stream_id, QUIC_TXPIM_PKT * pkt, void * arg) {
  OSSL_QUIC_TX_PACKETISER * txp = arg;
  switch (frame_type) {
  case 5:
    {
      QUIC_STREAM * s = ossl_quic_stream_map_get_by_id(txp->args.qsm, stream_id);
      if (s == ((void *)0))
        return;
      s->acked_stop_sending = 1;
      ossl_quic_stream_map_update_state(txp->args.qsm, s);
    }
  break;
  case 4:
    {
      QUIC_STREAM * s = ossl_quic_stream_map_get_by_id(txp->args.qsm, stream_id);
      if (s == ((void *)0))
        return;
      ossl_quic_stream_map_notify_reset_stream_acked(txp->args.qsm, s);
      ossl_quic_stream_map_update_state(txp->args.qsm, s);
    }
  break;
  default:
    ((void)(0));
  break;
  }
}

c_fn static int txp_pkt_append_padding(struct txp_pkt * pkt, OSSL_QUIC_TX_PACKETISER * txp, size_t num_bytes) {
  WPACKET * wpkt;
  if (num_bytes == 0)
    return 1;
  if (!__builtin_expect(!!((pkt->h_valid) != 0), 1))
    return 0;
  if (!__builtin_expect(!!((pkt->tpkt != ((void *)0)) != 0), 1))
    return 0;
  wpkt = tx_helper_begin(&pkt->h);
  if (wpkt == ((void *)0))
    return 0;
  if (!ossl_quic_wire_encode_padding(wpkt, num_bytes)) {
    tx_helper_rollback(&pkt->h);
    return 0;
  }
  if (!tx_helper_commit(&pkt->h))
    return 0;
  pkt->tpkt->ackm_pkt.num_bytes += num_bytes;
  pkt->tpkt->ackm_pkt.is_inflight = 1;
  return 1;
}

c_fn static void on_sstream_updated(uint64_t stream_id, void * arg) {
  OSSL_QUIC_TX_PACKETISER * txp = arg;
  QUIC_STREAM * s;
  s = ossl_quic_stream_map_get_by_id(txp->args.qsm, stream_id);
  if (s == ((void *)0))
    return;
  ossl_quic_stream_map_update_state(txp->args.qsm, s);
}

c_fn static int try_commit_conn_close(OSSL_QUIC_TX_PACKETISER * txp, size_t n) {
  int res;
  if (txp->closing_bytes_recv == 0)
    return 1;
  res = txp->closing_bytes_xmit + n <= txp->closing_bytes_recv * 3;
  if (res && txp->closing_bytes_recv != 0)
    txp->closing_bytes_xmit += n;
  return res;
}

c_fn void ossl_quic_tx_packetiser_record_received_closing_bytes(OSSL_QUIC_TX_PACKETISER * txp, size_t n) {
  txp->closing_bytes_recv += n;
}

c_fn static int txp_generate_pre_token(OSSL_QUIC_TX_PACKETISER * txp, struct txp_pkt * pkt, int chosen_for_conn_close, int * can_be_non_inflight) {
  const uint32_t enc_level = pkt->h.enc_level;
  const uint32_t pn_space = ossl_quic_enc_level_to_pn_space(enc_level);
  const struct archetype_data * a = &pkt->geom.adata;
  QUIC_TXPIM_PKT * tpkt = pkt->tpkt;
  struct tx_helper * h = &pkt->h;
  const OSSL_QUIC_FRAME_ACK * ack;
  OSSL_QUIC_FRAME_ACK ack2;
  tpkt->ackm_pkt.largest_acked = (18446744073709551615UL);
  if (a->allow_ack && tx_helper_get_space_left(h) >= 5 && (((txp->want_ack & (1UL << pn_space)) != 0) || ossl_ackm_is_ack_desired(txp->args.ackm, pn_space)) && (ack = ossl_ackm_get_ack_frame(txp->args.ackm, pn_space)) != ((void *)0)) {
    WPACKET * wpkt = tx_helper_begin(h);
    if (wpkt == ((void *)0))
      return 0;
    ack2 = *ack;
    ack2.ecn_present = 0;
    if (ossl_quic_wire_encode_frame_ack(wpkt, txp->args.ack_delay_exponent, &ack2)) {
      if (!tx_helper_commit(h))
        return 0;
      tpkt->had_ack_frame = 1;
      if (ack->num_ack_ranges > 0)
        tpkt->ackm_pkt.largest_acked = ack->ack_ranges[0].end;
      if (txp->ack_tx_cb != ((void *)0))
        txp->ack_tx_cb(&ack2, pn_space, txp->ack_tx_cb_arg);
    } else {
      tx_helper_rollback(h);
    }
  }
  if (a->allow_conn_close && txp->want_conn_close && chosen_for_conn_close) {
    WPACKET * wpkt = tx_helper_begin(h);
    OSSL_QUIC_FRAME_CONN_CLOSE f;
    OSSL_QUIC_FRAME_CONN_CLOSE * pf = &txp->conn_close_frame;
    size_t l;
    if (wpkt == ((void *)0))
      return 0;
    if (pn_space != QUIC_PN_SPACE_APP && pf->is_app) {
      pf = &f;
      pf->is_app = 0;
      pf->frame_type = 0;
      pf->error_code = 12;
      pf->reason = ((void *)0);
      pf->reason_len = 0;
    }
    if (ossl_quic_wire_encode_frame_conn_close(wpkt, pf) && WPACKET_get_total_written(wpkt, &l) && try_commit_conn_close(txp, l)) {
      if (!tx_helper_commit(h))
        return 0;
      tpkt->had_conn_close = 1;
      *can_be_non_inflight = 0;
    } else {
      tx_helper_rollback(h);
    }
  }
  return 1;
}

c_fn static int try_len(size_t space_left, size_t orig_len, size_t base_hdr_len, size_t lenbytes, uint64_t maxn, size_t * hdr_len, size_t * payload_len) {
  size_t n;
  size_t maxn_ = maxn > (18446744073709551615UL) ? (18446744073709551615UL) : (size_t)maxn;
  *hdr_len = base_hdr_len + lenbytes;
  if (orig_len == 0 && space_left >= *hdr_len) {
    *payload_len = 0;
    return 1;
  }
  n = orig_len;
  if (n > maxn_)
    n = maxn_;
  if (n + *hdr_len > space_left)
    n = (space_left >= *hdr_len) ? space_left - *hdr_len : 0;
  *payload_len = n;
  return n > 0;
}

c_fn static int determine_len(size_t space_left, size_t orig_len, size_t base_hdr_len, uint64_t * hlen, uint64_t * len) {
  int ok = 0;
  size_t chosen_payload_len = 0;
  size_t chosen_hdr_len = 0;
  size_t payload_len[4];
  size_t hdr_len[4];
  int i;
  int valid[4] = { 0 };
  valid[0] = try_len(space_left, orig_len, base_hdr_len, 1, (64 - 1), &hdr_len[0], &payload_len[0]);
  valid[1] = try_len(space_left, orig_len, base_hdr_len, 2, (16384 - 1), &hdr_len[1], &payload_len[1]);
  valid[2] = try_len(space_left, orig_len, base_hdr_len, 4, (1073741824 - 1), &hdr_len[2], &payload_len[2]);
  valid[3] = try_len(space_left, orig_len, base_hdr_len, 8, (((uint64_t)1 << 62) - 1), &hdr_len[3], &payload_len[3]);
  for (i = ((sizeof((valid))) / (sizeof(((valid)[0])))) - 1; i >= 0; .-i)
    if (valid[i] && payload_len[i] >= chosen_payload_len) {
      chosen_payload_len = payload_len[i];
      chosen_hdr_len = hdr_len[i];
      ok = 1;
    }
  *hlen = chosen_hdr_len;
  *len = chosen_payload_len;
  return ok;
}

c_fn static int determine_crypto_len(struct tx_helper * h, OSSL_QUIC_FRAME_CRYPTO * chdr, size_t space_left, uint64_t * hlen, uint64_t * len) {
  size_t orig_len;
  size_t base_hdr_len;
  if (chdr->len > (18446744073709551615UL))
    return 0;
  orig_len = (size_t)chdr->len;
  chdr->len = 0;
  base_hdr_len = ossl_quic_wire_get_encoded_frame_len_crypto_hdr(chdr);
  chdr->len = orig_len;
  if (base_hdr_len == 0)
    return 0;
  .-base_hdr_len;
  return determine_len(space_left, orig_len, base_hdr_len, hlen, len);
}

c_fn static int determine_stream_len(struct tx_helper * h, OSSL_QUIC_FRAME_STREAM * shdr, size_t space_left, uint64_t * hlen, uint64_t * len) {
  size_t orig_len;
  size_t base_hdr_len;
  if (shdr->len > (18446744073709551615UL))
    return 0;
  orig_len = (size_t)shdr->len;
  shdr->len = 0;
  base_hdr_len = ossl_quic_wire_get_encoded_frame_len_stream_hdr(shdr);
  shdr->len = orig_len;
  if (base_hdr_len == 0)
    return 0;
  if (shdr->has_explicit_len)
    .-base_hdr_len;
  return determine_len(space_left, orig_len, base_hdr_len, hlen, len);
}

c_fn static int txp_generate_crypto_frames(OSSL_QUIC_TX_PACKETISER * txp, struct txp_pkt * pkt, int * have_ack_eliciting) {
  const uint32_t enc_level = pkt->h.enc_level;
  const uint32_t pn_space = ossl_quic_enc_level_to_pn_space(enc_level);
  QUIC_TXPIM_PKT * tpkt = pkt->tpkt;
  struct tx_helper * h = &pkt->h;
  size_t num_stream_iovec;
  OSSL_QUIC_FRAME_STREAM shdr = { 0 };
  OSSL_QUIC_FRAME_CRYPTO chdr = { 0 };
  OSSL_QTX_IOVEC iov[2];
  uint64_t hdr_bytes;
  WPACKET * wpkt;
  QUIC_TXPIM_CHUNK chunk = { 0 };
  size_t i;
  size_t space_left;
  for (i = 0; ; ++i) {
    space_left = tx_helper_get_space_left(h);
    if (space_left < (3 + 1))
      return 1;
    num_stream_iovec = ((sizeof((iov))) / (sizeof(((iov)[0]))));
    if (!ossl_quic_sstream_get_stream_frame(txp->args.crypto[pn_space], i, &shdr, iov, &num_stream_iovec))
      return 1;
    chdr.offset = shdr.offset;
    chdr.len = shdr.len;
    if (chdr.len == 0)
      return 1;
    if (!determine_crypto_len(h, &chdr, space_left, &hdr_bytes, &chdr.len))
      return 1;
    ossl_quic_sstream_adjust_iov((size_t)chdr.len, iov, num_stream_iovec);
    if (!txp_el_ensure_iovec(&txp->el[enc_level], h->num_iovec + 3))
      return 0;
    wpkt = tx_helper_begin(h);
    if (wpkt == ((void *)0))
      return 0;
    if (!ossl_quic_wire_encode_frame_crypto_hdr(wpkt, &chdr)) {
      tx_helper_rollback(h);
      return 1;
    }
    if (!tx_helper_commit(h))
      return 0;
    for (i = 0; i < num_stream_iovec; ++i)
      tx_helper_append_iovec(h, iov[i].buf, iov[i].buf_len);
    *have_ack_eliciting = 1;
    tx_helper_unrestrict(h);
    chunk.stream_id = (18446744073709551615UL);
    chunk.start = chdr.offset;
    chunk.end = chdr.offset + chdr.len - 1;
    chunk.has_fin = 0;
    if (!ossl_quic_txpim_pkt_append_chunk(tpkt, &chunk))
      return 0;
  }
}

c_struct chunk_info {
  OSSL_QUIC_FRAME_STREAM shdr;
  uint64_t orig_len;
  OSSL_QTX_IOVEC iov[2];
  size_t num_stream_iovec;
  int valid;
};

c_fn static int txp_plan_stream_chunk(OSSL_QUIC_TX_PACKETISER * txp, struct tx_helper * h, QUIC_SSTREAM * sstream, QUIC_TXFC * stream_txfc, size_t skip, struct chunk_info * chunk, uint64_t consumed) {
  uint64_t fc_credit;
  uint64_t fc_swm;
  uint64_t fc_limit;
  chunk->num_stream_iovec = ((sizeof((chunk->iov))) / (sizeof(((chunk->iov)[0]))));
  chunk->valid = ossl_quic_sstream_get_stream_frame(sstream, skip, &chunk->shdr, chunk->iov, &chunk->num_stream_iovec);
  if (!chunk->valid)
    return 1;
  if (!__builtin_expect(!!((chunk->shdr.len > 0 || chunk->shdr.is_fin) != 0), 1))
    return 0;
  chunk->orig_len = chunk->shdr.len;
  fc_credit = ossl_quic_txfc_get_credit(stream_txfc, consumed);
  fc_swm = ossl_quic_txfc_get_swm(stream_txfc);
  fc_limit = fc_swm + fc_credit;
  if (chunk->shdr.len > 0 && chunk->shdr.offset + chunk->shdr.len > fc_limit) {
    chunk->shdr.len = (fc_limit <= chunk->shdr.offset) ? 0 : fc_limit - chunk->shdr.offset;
    chunk->shdr.is_fin = 0;
  }
  if (chunk->shdr.len == 0 && !chunk->shdr.is_fin) {
    chunk->valid = 0;
    return 1;
  }
  return 1;
}

c_fn static int txp_generate_stream_frames(OSSL_QUIC_TX_PACKETISER * txp, struct txp_pkt * pkt, uint64_t id, QUIC_SSTREAM * sstream, QUIC_TXFC * stream_txfc, QUIC_STREAM * next_stream, int * have_ack_eliciting, int * packet_full, uint64_t * new_credit_consumed, uint64_t conn_consumed) {
  int rc = 0;
  struct chunk_info chunks[2] = { { { 0 } } };
  const uint32_t enc_level = pkt->h.enc_level;
  QUIC_TXPIM_PKT * tpkt = pkt->tpkt;
  struct tx_helper * h = &pkt->h;
  OSSL_QUIC_FRAME_STREAM * shdr;
  WPACKET * wpkt;
  QUIC_TXPIM_CHUNK chunk;
  size_t i;
  size_t j;
  size_t space_left;
  int can_fill_payload;
  int use_explicit_len;
  int could_have_following_chunk;
  uint64_t orig_len;
  uint64_t hdr_len_implicit;
  uint64_t payload_len_implicit;
  uint64_t hdr_len_explicit;
  uint64_t payload_len_explicit;
  uint64_t fc_swm;
  uint64_t fc_new_hwm;
  fc_swm = ossl_quic_txfc_get_swm(stream_txfc);
  fc_new_hwm = fc_swm;
  for (i = 0; i < 2; ++i) {
    if (!txp_plan_stream_chunk(txp, h, sstream, stream_txfc, i, &chunks[i], conn_consumed))
      goto err;
    if (i == 0 && !chunks[i].valid) {
      rc = 1;
      goto err;
    }
    chunks[i].shdr.stream_id = id;
  }
  for (i = 0; ; ++i) {
    space_left = tx_helper_get_space_left(h);
    if (!chunks[i % 2].valid) {
      rc = 1;
      goto err;
    }
    if (space_left < 3) {
      *packet_full = 1;
      rc = 1;
      goto err;
    }
    if (!__builtin_expect(!!((!h->done_implicit) != 0), 1))
      goto err;
    shdr = &chunks[i % 2].shdr;
    orig_len = chunks[i % 2].orig_len;
    if (i > 0)
      if (!txp_plan_stream_chunk(txp, h, sstream, stream_txfc, i + 1, &chunks[(i + 1) % 2], conn_consumed))
        goto err;
    shdr->has_explicit_len = 0;
    hdr_len_implicit = payload_len_implicit = 0;
    if (!determine_stream_len(h, shdr, space_left, &hdr_len_implicit, &payload_len_implicit)) {
      *packet_full = 1;
      rc = 1;
      goto err;
    }
    can_fill_payload = (hdr_len_implicit + payload_len_implicit >= space_left);
    could_have_following_chunk = (next_stream != ((void *)0) || chunks[(i + 1) % 2].valid);
    use_explicit_len = !((can_fill_payload || !could_have_following_chunk) && !pkt->force_pad);
    if (use_explicit_len) {
      shdr->has_explicit_len = 1;
      hdr_len_explicit = payload_len_explicit = 0;
      if (!determine_stream_len(h, shdr, space_left, &hdr_len_explicit, &payload_len_explicit)) {
        *packet_full = 1;
        rc = 1;
        goto err;
      }
      shdr->len = payload_len_explicit;
    } else {
      *packet_full = 1;
      shdr->has_explicit_len = 0;
      shdr->len = payload_len_implicit;
    }
    if (shdr->is_fin)
      chunks[(i + 1) % 2].valid = 0;
    if (shdr->len < orig_len)
      shdr->is_fin = 0;
    ossl_quic_sstream_adjust_iov((size_t)shdr->len, chunks[i % 2].iov, chunks[i % 2].num_stream_iovec);
    if (!txp_el_ensure_iovec(&txp->el[enc_level], h->num_iovec + 3))
      goto err;
    wpkt = tx_helper_begin(h);
    if (wpkt == ((void *)0))
      goto err;
    if (!__builtin_expect(!!((ossl_quic_wire_encode_frame_stream_hdr(wpkt, shdr)) != 0), 1)) {
      tx_helper_rollback(h);
      *packet_full = 1;
      rc = 1;
      goto err;
    }
    if (!tx_helper_commit(h))
      goto err;
    for (j = 0; j < chunks[i % 2].num_stream_iovec; ++j)
      tx_helper_append_iovec(h, chunks[i % 2].iov[j].buf, chunks[i % 2].iov[j].buf_len);
    *have_ack_eliciting = 1;
    tx_helper_unrestrict(h);
    if (!shdr->has_explicit_len)
      h->done_implicit = 1;
    if (shdr->len > 0 && shdr->offset + shdr->len > fc_new_hwm)
      fc_new_hwm = shdr->offset + shdr->len;
    chunk.stream_id = shdr->stream_id;
    chunk.start = shdr->offset;
    chunk.end = shdr->offset + shdr->len - 1;
    chunk.has_fin = shdr->is_fin;
    chunk.has_stop_sending = 0;
    chunk.has_reset_stream = 0;
    if (!ossl_quic_txpim_pkt_append_chunk(tpkt, &chunk))
      goto err;
    if (shdr->len < orig_len) {
      rc = 1;
      goto err;
    }
  }
  err:
  *new_credit_consumed = fc_new_hwm - fc_swm;
  return rc;
}

c_fn static void txp_enlink_tmp(QUIC_STREAM * * tmp_head, QUIC_STREAM * stream) {
  stream->txp_next = *tmp_head;
  *tmp_head = stream;
}

c_fn static int txp_generate_stream_related(OSSL_QUIC_TX_PACKETISER * txp, struct txp_pkt * pkt, int * have_ack_eliciting, QUIC_STREAM * * tmp_head) {
  QUIC_STREAM_ITER it;
  WPACKET * wpkt;
  uint64_t cwm;
  QUIC_STREAM * stream;
  QUIC_STREAM * snext;
  struct tx_helper * h = &pkt->h;
  uint64_t conn_consumed = 0;
  for (ossl_quic_stream_iter_init(&it, txp->args.qsm, 1); it.stream != ((void *)0); ) {
    stream = it.stream;
    ossl_quic_stream_iter_next(&it);
    snext = it.stream;
    stream->txp_sent_fc = 0;
    stream->txp_sent_stop_sending = 0;
    stream->txp_sent_reset_stream = 0;
    stream->txp_blocked = 0;
    stream->txp_txfc_new_credit_consumed = 0;
    if (stream->want_stop_sending) {
      OSSL_QUIC_FRAME_STOP_SENDING f;
      wpkt = tx_helper_begin(h);
      if (wpkt == ((void *)0))
        return 0;
      f.stream_id = stream->id;
      f.app_error_code = stream->stop_sending_aec;
      if (!ossl_quic_wire_encode_frame_stop_sending(wpkt, &f)) {
        tx_helper_rollback(h);
        txp_enlink_tmp(tmp_head, stream);
        break;
      }
      if (!tx_helper_commit(h))
        return 0;
      *have_ack_eliciting = 1;
      tx_helper_unrestrict(h);
      stream->txp_sent_stop_sending = 1;
    }
    if (stream->want_reset_stream) {
      OSSL_QUIC_FRAME_RESET_STREAM f;
      if (!__builtin_expect(!!((stream->send_state == 5) != 0), 1))
        return 0;
      wpkt = tx_helper_begin(h);
      if (wpkt == ((void *)0))
        return 0;
      f.stream_id = stream->id;
      f.app_error_code = stream->reset_stream_aec;
      if (!ossl_quic_stream_send_get_final_size(stream, &f.final_size))
        return 0;
      if (!ossl_quic_wire_encode_frame_reset_stream(wpkt, &f)) {
        tx_helper_rollback(h);
        txp_enlink_tmp(tmp_head, stream);
        break;
      }
      if (!tx_helper_commit(h))
        return 0;
      *have_ack_eliciting = 1;
      tx_helper_unrestrict(h);
      stream->txp_sent_reset_stream = 1;
      if (!__builtin_expect(!!((f.final_size <= ossl_quic_txfc_get_swm(&stream->txfc)) != 0), 1))
        return 0;
      stream->txp_txfc_new_credit_consumed = f.final_size - ossl_quic_txfc_get_swm(&stream->txfc);
    }
    if (stream->recv_state == 1 && (stream->want_max_stream_data || ossl_quic_rxfc_has_cwm_changed(&stream->rxfc, 0))) {
      wpkt = tx_helper_begin(h);
      if (wpkt == ((void *)0))
        return 0;
      cwm = ossl_quic_rxfc_get_cwm(&stream->rxfc);
      if (!ossl_quic_wire_encode_frame_max_stream_data(wpkt, stream->id, cwm)) {
        tx_helper_rollback(h);
        txp_enlink_tmp(tmp_head, stream);
        break;
      }
      if (!tx_helper_commit(h))
        return 0;
      *have_ack_eliciting = 1;
      tx_helper_unrestrict(h);
      stream->txp_sent_fc = 1;
    }
    if (ossl_quic_stream_has_send_buffer(stream) && !ossl_quic_stream_send_is_reset(stream)) {
      int packet_full = 0;
      if (!__builtin_expect(!!((!stream->want_reset_stream) != 0), 1))
        return 0;
      if (!txp_generate_stream_frames(txp, pkt, stream->id, stream->sstream, &stream->txfc, snext, have_ack_eliciting, &packet_full, &stream->txp_txfc_new_credit_consumed, conn_consumed)) {
        txp_enlink_tmp(tmp_head, stream);
        return 0;
      }
      conn_consumed += stream->txp_txfc_new_credit_consumed;
      if (packet_full) {
        txp_enlink_tmp(tmp_head, stream);
        break;
      }
    }
    txp_enlink_tmp(tmp_head, stream);
  }
  return 1;
}

c_fn static int txp_generate_for_el(OSSL_QUIC_TX_PACKETISER * txp, struct txp_pkt * pkt, int chosen_for_conn_close) {
  int rc = 1;
  const uint32_t enc_level = pkt->h.enc_level;
  const uint32_t pn_space = ossl_quic_enc_level_to_pn_space(enc_level);
  int have_ack_eliciting = 0;
  int done_pre_token = 0;
  const struct archetype_data a = pkt->geom.adata;
  int can_be_non_inflight = 1;
  QUIC_CFQ_ITEM * cfq_item;
  QUIC_TXPIM_PKT * tpkt = ((void *)0);
  struct tx_helper * h = &pkt->h;
  if (!ossl_quic_pn_valid(txp->next_pn[pn_space]))
    goto fatal_err;
  if (!__builtin_expect(!!((pkt->tpkt == ((void *)0)) != 0), 1))
    goto fatal_err;
  if ((pkt->tpkt = tpkt = ossl_quic_txpim_pkt_alloc(txp->args.txpim)) == ((void *)0))
    goto fatal_err;
  if (a.allow_handshake_done && txp->want_handshake_done && tx_helper_get_space_left(h) >= 1) {
    WPACKET * wpkt = tx_helper_begin(h);
    if (wpkt == ((void *)0))
      goto fatal_err;
    if (ossl_quic_wire_encode_frame_handshake_done(wpkt)) {
      tpkt->had_handshake_done_frame = 1;
      have_ack_eliciting = 1;
      if (!tx_helper_commit(h))
        goto fatal_err;
      tx_helper_unrestrict(h);
    } else {
      tx_helper_rollback(h);
    }
  }
  if (a.allow_conn_fc && (txp->want_max_data || ossl_quic_rxfc_has_cwm_changed(txp->args.conn_rxfc, 0)) && tx_helper_get_space_left(h) >= 2) {
    WPACKET * wpkt = tx_helper_begin(h);
    uint64_t cwm = ossl_quic_rxfc_get_cwm(txp->args.conn_rxfc);
    if (wpkt == ((void *)0))
      goto fatal_err;
    if (ossl_quic_wire_encode_frame_max_data(wpkt, cwm)) {
      tpkt->had_max_data_frame = 1;
      have_ack_eliciting = 1;
      if (!tx_helper_commit(h))
        goto fatal_err;
      tx_helper_unrestrict(h);
    } else {
      tx_helper_rollback(h);
    }
  }
  if (a.allow_conn_fc && (txp->want_max_streams_bidi || ossl_quic_rxfc_has_cwm_changed(txp->args.max_streams_bidi_rxfc, 0)) && tx_helper_get_space_left(h) >= 2) {
    WPACKET * wpkt = tx_helper_begin(h);
    uint64_t max_streams = ossl_quic_rxfc_get_cwm(txp->args.max_streams_bidi_rxfc);
    if (wpkt == ((void *)0))
      goto fatal_err;
    if (ossl_quic_wire_encode_frame_max_streams(wpkt, 0, max_streams)) {
      tpkt->had_max_streams_bidi_frame = 1;
      have_ack_eliciting = 1;
      if (!tx_helper_commit(h))
        goto fatal_err;
      tx_helper_unrestrict(h);
    } else {
      tx_helper_rollback(h);
    }
  }
  if (a.allow_conn_fc && (txp->want_max_streams_uni || ossl_quic_rxfc_has_cwm_changed(txp->args.max_streams_uni_rxfc, 0)) && tx_helper_get_space_left(h) >= 2) {
    WPACKET * wpkt = tx_helper_begin(h);
    uint64_t max_streams = ossl_quic_rxfc_get_cwm(txp->args.max_streams_uni_rxfc);
    if (wpkt == ((void *)0))
      goto fatal_err;
    if (ossl_quic_wire_encode_frame_max_streams(wpkt, 1, max_streams)) {
      tpkt->had_max_streams_uni_frame = 1;
      have_ack_eliciting = 1;
      if (!tx_helper_commit(h))
        goto fatal_err;
      tx_helper_unrestrict(h);
    } else {
      tx_helper_rollback(h);
    }
  }
  for (cfq_item = ossl_quic_cfq_get_priority_head(txp->args.cfq, pn_space); cfq_item != ((void *)0); cfq_item = ossl_quic_cfq_item_get_priority_next(cfq_item, pn_space)) {
    uint64_t frame_type = ossl_quic_cfq_item_get_frame_type(cfq_item);
    const unsigned char * encoded = ossl_quic_cfq_item_get_encoded(cfq_item);
    size_t encoded_len = ossl_quic_cfq_item_get_encoded_len(cfq_item);
    switch (frame_type) {
    case 24:
      if (!a.allow_new_conn_id)
        continue;
    break;
    case 25:
      if (!a.allow_retire_conn_id)
        continue;
    break;
    case 7:
      if (!a.allow_new_token)
        continue;
    if (!done_pre_token)
      if (txp_generate_pre_token(txp, pkt, chosen_for_conn_close, &can_be_non_inflight))
        done_pre_token = 1;
    break;
    case 27:
      if (!a.allow_path_response)
        continue;
    pkt->force_pad = 1;
    break;
    default:
      if (!a.allow_cfq_other)
        continue;
    break;
    }
    if (encoded_len > tx_helper_get_space_left(h))
      break;
    if (!tx_helper_append_iovec(h, encoded, encoded_len))
      goto fatal_err;
    ossl_quic_txpim_pkt_add_cfq_item(tpkt, cfq_item);
    if (ossl_quic_frame_type_is_ack_eliciting(frame_type)) {
      have_ack_eliciting = 1;
      tx_helper_unrestrict(h);
    }
  }
  if (!done_pre_token)
    if (txp_generate_pre_token(txp, pkt, chosen_for_conn_close, &can_be_non_inflight))
      done_pre_token = 1;
  if (a.allow_crypto)
    if (!txp_generate_crypto_frames(txp, pkt, &have_ack_eliciting))
      goto fatal_err;
  if (a.allow_stream_rel && txp->handshake_complete)
    if (!txp_generate_stream_related(txp, pkt, &have_ack_eliciting, &pkt->stream_head))
      goto fatal_err;
  tx_helper_unrestrict(h);
  if (!have_ack_eliciting && txp_need_ping(txp, pn_space, &a)) {
    WPACKET * wpkt;
    ((void)(0));
    wpkt = tx_helper_begin(h);
    if (wpkt == ((void *)0))
      goto fatal_err;
    if (!ossl_quic_wire_encode_frame_ping(wpkt) || !tx_helper_commit(h))
      goto fatal_err;
    have_ack_eliciting = 1;
  }
  if (have_ack_eliciting)
    can_be_non_inflight = 0;
  tpkt->ackm_pkt.num_bytes = h->bytes_appended + pkt->geom.pkt_overhead;
  tpkt->ackm_pkt.pkt_num = txp->next_pn[pn_space];
  tpkt->ackm_pkt.pkt_space = pn_space;
  tpkt->ackm_pkt.is_inflight = !can_be_non_inflight;
  tpkt->ackm_pkt.is_ack_eliciting = have_ack_eliciting;
  tpkt->ackm_pkt.is_pto_probe = 0;
  tpkt->ackm_pkt.is_mtu_probe = 0;
  tpkt->ackm_pkt.time = txp->args.now(txp->args.now_arg);
  tpkt->pkt_type = pkt->phdr.type;
  return rc;
  fatal_err:
  if (tpkt != ((void *)0)) {
    ossl_quic_txpim_pkt_release(txp->args.txpim, tpkt);
    pkt->tpkt = ((void *)0);
  }
  return 0;
}

c_fn static int txp_pkt_is_ack_only(const QUIC_TXPIM_PKT * tpkt) {
  return tpkt->had_ack_frame && !tpkt->ackm_pkt.is_inflight && !tpkt->ackm_pkt.is_ack_eliciting && !tpkt->had_handshake_done_frame && !tpkt->had_max_data_frame && !tpkt->had_max_streams_bidi_frame && !tpkt->had_max_streams_uni_frame && !tpkt->had_conn_close && tpkt->retx_head == ((void *)0) && ossl_quic_txpim_pkt_get_num_chunks(tpkt) == 0;
}

c_fn static int txp_pkt_commit(OSSL_QUIC_TX_PACKETISER * txp, struct txp_pkt * pkt, uint32_t archetype, int * txpim_pkt_reffed) {
  int ack_only;
  int rc = 1;
  uint32_t enc_level = pkt->h.enc_level;
  uint32_t pn_space = ossl_quic_enc_level_to_pn_space(enc_level);
  QUIC_TXPIM_PKT * tpkt = pkt->tpkt;
  QUIC_STREAM * stream;
  OSSL_QTX_PKT txpkt;
  struct archetype_data a;
  *txpim_pkt_reffed = 0;
  if (pkt->h.bytes_appended == 0)
    return 0;
  if (!txp_get_archetype_data(enc_level, archetype, &a))
    return 0;
  txpkt.hdr = &pkt->phdr;
  txpkt.iovec = txp->el[enc_level].iovec;
  txpkt.num_iovec = pkt->h.num_iovec;
  txpkt.local = ((void *)0);
  txpkt.peer = BIO_ADDR_family(&txp->args.peer) == 0 ? ((void *)0) : &txp->args.peer;
  txpkt.pn = txp->next_pn[pn_space];
  txpkt.flags = (1U << 0);
  for (stream = pkt->stream_head; stream != ((void *)0); stream = stream->txp_next)
    if (stream->txp_sent_stop_sending || stream->txp_sent_reset_stream) {
      QUIC_TXPIM_CHUNK chunk;
      chunk.stream_id = stream->id;
      chunk.start = (18446744073709551615UL);
      chunk.end = 0;
      chunk.has_fin = 0;
      chunk.has_stop_sending = stream->txp_sent_stop_sending;
      chunk.has_reset_stream = stream->txp_sent_reset_stream;
      if (!ossl_quic_txpim_pkt_append_chunk(tpkt, &chunk))
        return 0;
    }
  ack_only = txp_pkt_is_ack_only(tpkt);
  if (!ack_only && !ossl_quic_fifd_pkt_commit(&txp->fifd, tpkt))
    return 0;
  ++txp->next_pn[pn_space];
  if (!ack_only)
    *txpim_pkt_reffed = 1;
  if (!ossl_qtx_write_pkt(txp->args.qtx, &txpkt))
    return 0;
  if (ack_only && !ossl_ackm_on_tx_ack_only_packet(txp->args.ackm, &tpkt->ackm_pkt))
    rc = 0;
  for (stream = pkt->stream_head; stream != ((void *)0); stream = stream->txp_next) {
    if (stream->txp_sent_fc) {
      stream->want_max_stream_data = 0;
      ossl_quic_rxfc_has_cwm_changed(&stream->rxfc, 1);
    }
    if (stream->txp_sent_stop_sending)
      stream->want_stop_sending = 0;
    if (stream->txp_sent_reset_stream)
      stream->want_reset_stream = 0;
    if (stream->txp_txfc_new_credit_consumed > 0) {
      if (!__builtin_expect(!!((ossl_quic_txfc_consume_credit(&stream->txfc, stream->txp_txfc_new_credit_consumed)) != 0), 1))
        rc = 0;
      stream->txp_txfc_new_credit_consumed = 0;
    }
    ossl_quic_stream_map_update_state(txp->args.qsm, stream);
    if (ossl_quic_stream_has_send_buffer(stream) && !ossl_quic_sstream_has_pending(stream->sstream) && ossl_quic_sstream_get_final_size(stream->sstream, ((void *)0)))
      ossl_quic_stream_map_notify_all_data_sent(txp->args.qsm, stream);
  }
  if (tpkt->ackm_pkt.is_ack_eliciting)
    txp->force_ack_eliciting &= ~(1UL << pn_space);
  if (tpkt->had_handshake_done_frame)
    txp->want_handshake_done = 0;
  if (tpkt->had_max_data_frame) {
    txp->want_max_data = 0;
    ossl_quic_rxfc_has_cwm_changed(txp->args.conn_rxfc, 1);
  }
  if (tpkt->had_max_streams_bidi_frame) {
    txp->want_max_streams_bidi = 0;
    ossl_quic_rxfc_has_cwm_changed(txp->args.max_streams_bidi_rxfc, 1);
  }
  if (tpkt->had_max_streams_uni_frame) {
    txp->want_max_streams_uni = 0;
    ossl_quic_rxfc_has_cwm_changed(txp->args.max_streams_uni_rxfc, 1);
  }
  if (tpkt->had_ack_frame)
    txp->want_ack &= ~(1UL << pn_space);
  if (tpkt->had_conn_close)
    txp->want_conn_close = 0;
  if (tpkt->ackm_pkt.is_ack_eliciting) {
    OSSL_ACKM_PROBE_INFO * probe_info = ossl_ackm_get0_probe_request(txp->args.ackm);
    if (enc_level == QUIC_ENC_LEVEL_INITIAL && probe_info->anti_deadlock_initial > 0)
      .-probe_info->anti_deadlock_initial;
    if (enc_level == QUIC_ENC_LEVEL_HANDSHAKE && probe_info->anti_deadlock_handshake > 0)
      .-probe_info->anti_deadlock_handshake;
    if (a.allow_force_ack_eliciting && probe_info->pto[pn_space] > 0)
      .-probe_info->pto[pn_space];
  }
  ossl_quic_fifd_pkt_discard_unreliable(&txp->fifd, tpkt);
  return rc;
}

c_fn static int txp_el_ensure_iovec(struct txp_el * el, size_t num) {
  OSSL_QTX_IOVEC * iovec;
  if (el->alloc_iovec >= num)
    return 1;
  num = el->alloc_iovec != 0 ? el->alloc_iovec * 2 : 8;
  iovec = CRYPTO_realloc_array(el->iovec, num, (sizeof(OSSL_QTX_IOVEC)), "ssl/quic/quic_txp.c", 3197);
  if (iovec == ((void *)0))
    return 0;
  el->iovec = iovec;
  el->alloc_iovec = num;
  return 1;
}

c_fn int ossl_quic_tx_packetiser_schedule_conn_close(OSSL_QUIC_TX_PACKETISER * txp, const OSSL_QUIC_FRAME_CONN_CLOSE * f) {
  char * reason = ((void *)0);
  size_t reason_len = f->reason_len;
  size_t max_reason_len = txp_get_mdpl(txp) / 2;
  if (txp->want_conn_close)
    return 0;
  if (reason_len > max_reason_len)
    reason_len = max_reason_len;
  if (reason_len > 0) {
    reason = CRYPTO_memdup((f->reason), reason_len, "ssl/quic/quic_txp.c", 3224);
    if (reason == ((void *)0))
      return 0;
  }
  txp->conn_close_frame = *f;
  txp->conn_close_frame.reason = reason;
  txp->conn_close_frame.reason_len = reason_len;
  txp->want_conn_close = 1;
  return 1;
}

c_fn void ossl_quic_tx_packetiser_set_msg_callback(OSSL_QUIC_TX_PACKETISER * txp, ossl_msg_cb msg_callback, SSL * msg_callback_ssl) {
  txp->msg_callback = msg_callback;
  txp->msg_callback_ssl = msg_callback_ssl;
}

c_fn void ossl_quic_tx_packetiser_set_msg_callback_arg(OSSL_QUIC_TX_PACKETISER * txp, void * msg_callback_arg) {
  txp->msg_callback_arg = msg_callback_arg;
}

c_fn QUIC_PN ossl_quic_tx_packetiser_get_next_pn(OSSL_QUIC_TX_PACKETISER * txp, uint32_t pn_space) {
  if (pn_space >= QUIC_PN_SPACE_NUM)
    return (18446744073709551615UL);
  return txp->next_pn[pn_space];
}

c_fn OSSL_TIME ossl_quic_tx_packetiser_get_deadline(OSSL_QUIC_TX_PACKETISER * txp) {
  OSSL_TIME deadline = ossl_time_infinite();
  uint32_t enc_level;
  uint32_t pn_space;
  for (enc_level = QUIC_ENC_LEVEL_INITIAL; enc_level < QUIC_ENC_LEVEL_NUM; ++enc_level)
    if (ossl_qtx_is_enc_level_provisioned(txp->args.qtx, enc_level)) {
      pn_space = ossl_quic_enc_level_to_pn_space(enc_level);
      deadline = ossl_time_min(deadline, ossl_ackm_get_ack_deadline(txp->args.ackm, pn_space));
    }
  if (txp->args.cc_method->get_tx_allowance(txp->args.cc_data) == 0)
    deadline = ossl_time_min(deadline, txp->args.cc_method->get_wakeup_deadline(txp->args.cc_data));
  return deadline;
}

c_tu_end sourceTU

end OpenSSL.SslQuic.QuicTxp
