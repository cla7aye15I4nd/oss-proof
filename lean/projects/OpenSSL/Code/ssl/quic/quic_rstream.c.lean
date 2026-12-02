import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.QuicRstream

open C99

c_tu_begin sourceTU "ssl/quic/quic_rstream.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd union bio_addr_st;

c_typedef union bio_addr_st BIO_ADDR;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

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

c_typedef uint64_t QUIC_PN;

c_struct quic_conn_id_st {
  unsigned char id_len;
  unsigned char id[20];
};

c_typedef struct quic_conn_id_st QUIC_CONN_ID;

c_fwd struct quic_rstream_st;

c_typedef struct quic_rstream_st QUIC_RSTREAM;

c_fwd struct ossl_statm_st;

c_typedef struct ossl_statm_st OSSL_STATM;

c_fwd struct ossl_qrx_st;

c_typedef struct ossl_qrx_st OSSL_QRX;

c_fwd struct ossl_qrx_pkt_st;

c_typedef struct ossl_qrx_pkt_st OSSL_QRX_PKT;

c_fwd struct quic_rstream_qparm_st;

c_typedef struct quic_rstream_qparm_st QUIC_RSTREAM_QPARM;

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

c_struct ossl_qrx_pkt_st {
  QUIC_PKT_HDR * hdr;
  const BIO_ADDR * peer;
  const BIO_ADDR * local;
  size_t datagram_len;
  QUIC_PN pn;
  OSSL_TIME time;
  OSSL_QRX * qrx;
  uint64_t key_epoch;
  uint64_t datagram_id;
};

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

c_proto int ossl_quic_rxfc_on_retire(QUIC_RXFC * rxfc, uint64_t num_bytes, OSSL_TIME rtt);

c_struct ossl_statm_st {
  OSSL_TIME smoothed_rtt;
  OSSL_TIME latest_rtt;
  OSSL_TIME min_rtt;
  OSSL_TIME rtt_variance;
  char have_first_sample;
};

c_struct ossl_rtt_info_st {
  OSSL_TIME smoothed_rtt;
  OSSL_TIME latest_rtt;
  OSSL_TIME rtt_variance;
  OSSL_TIME min_rtt;
};

c_typedef struct ossl_rtt_info_st OSSL_RTT_INFO;

c_proto void ossl_statm_get_rtt_info(OSSL_STATM * statm, OSSL_RTT_INFO * rtt_info);

c_struct uint_range_st {
  uint64_t start;
  uint64_t end;
};

c_typedef struct uint_range_st UINT_RANGE;

c_fwd struct ossl_rbt_entry;

c_struct ossl_rbt_tree {
  struct ossl_rbt_entry * rb_root;
};

c_struct ossl_rbt_entry {
  struct ossl_rbt_entry * rb_parent;
  struct ossl_rbt_entry * rb_left;
  struct ossl_rbt_entry * rb_right;
  unsigned int rb_color;
};

c_fwd struct srange;

c_struct srange {
  struct ossl_rbt_tree rbh_root;
};

c_struct sframe_set_t {
  struct srange ranges;
  unsigned int fin;
  uint64_t fin_off;
  size_t stream_ranges;
  size_t stream_chunks;
  uint64_t offset;
  UINT_RANGE locked_range;
  unsigned int range_locked;
  int cleanse;
  int move_buffers;
  QUIC_RSTREAM_QPARM * rsqp;
};

c_typedef struct sframe_set_t SFRAME_SET;

c_proto void ossl_sframe_set_init(SFRAME_SET * fs, QUIC_RSTREAM_QPARM * rsqp);

c_proto void ossl_sframe_set_destroy_ranges(SFRAME_SET * fs);

c_proto int ossl_sframe_set_insert(SFRAME_SET * fs, UINT_RANGE * range, OSSL_QRX_PKT * pkt, const unsigned char * data, int fin);

c_proto int ossl_sframe_set_peek(SFRAME_SET * fs, void * * iter, UINT_RANGE * range, const unsigned char * * data, int * fin);

c_proto int ossl_sframe_set_lock_range(SFRAME_SET * fs, const UINT_RANGE * range);

c_proto void ossl_sframe_set_unlock_range(SFRAME_SET * fs);

c_proto int ossl_sframe_set_move_offset(SFRAME_SET * fs, uint64_t offset);

c_proto int ossl_sframe_set_avail(SFRAME_SET * fs, uint64_t * avail, int * fin);

c_struct quic_rstream_st {
  SFRAME_SET fs;
  QUIC_RXFC * rxfc;
  OSSL_STATM * statm;
  UINT_RANGE head_range;
};

c_fn QUIC_RSTREAM * ossl_quic_rstream_new(QUIC_RXFC * rxfc, OSSL_STATM * statm, QUIC_RSTREAM_QPARM * rsqp) {
  QUIC_RSTREAM * ret = CRYPTO_zalloc((sizeof((*ret))), "ssl/quic/quic_rstream.c", 33);
  if (ret == ((void *)0))
    return ((void *)0);
  ossl_sframe_set_init(&ret->fs, rsqp);
  ret->rxfc = rxfc;
  ret->statm = statm;
  return ret;
}

c_fn void ossl_quic_rstream_free(QUIC_RSTREAM * qrs) {
  if (qrs == ((void *)0))
    return;
  ossl_sframe_set_destroy_ranges(&qrs->fs);
  CRYPTO_free(qrs, "ssl/quic/quic_rstream.c", 50);
}

c_fn int ossl_quic_rstream_queue_data(QUIC_RSTREAM * qrs, OSSL_QRX_PKT * pkt, uint64_t offset, const unsigned char * data, uint64_t data_len, int fin) {
  UINT_RANGE range;
  if ((data == ((void *)0) && data_len != 0) || (data_len == 0 && fin == 0)) {
    (ERR_new(), ERR_set_debug("ssl/quic/quic_rstream.c", 62, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  range.start = offset;
  range.end = offset + data_len;
  return ossl_sframe_set_insert(&qrs->fs, &range, pkt, data, fin);
}

c_fn static int read_internal(QUIC_RSTREAM * qrs, unsigned char * buf, size_t size, size_t * readbytes, int * fin, int drop) {
  void * iter = ((void *)0);
  UINT_RANGE range;
  const unsigned char * data;
  uint64_t offset = 0;
  size_t readbytes_ = 0;
  int fin_ = 0;
  int ret = 1;
  (void)(0);
  while (ossl_sframe_set_peek(&qrs->fs, &iter, &range, &data, &fin_)) {
    size_t l = (size_t)(range.end - range.start);
    (void)(0);
    if (l > size) {
      l = size;
      fin_ = 0;
    }
    offset = range.start + l;
    if (l == 0)
      break;
    memcpy(buf, data, l);
    size -= l;
    buf += l;
    readbytes_ += l;
    if (size == 0)
      break;
  }
  if (drop && offset != 0)
    ret = ossl_sframe_set_move_offset(&qrs->fs, offset);
  if (ret) {
    (void)(0);
    *readbytes = readbytes_;
    *fin = fin_;
  } else {
    (void)(0);
  }
  return ret;
}

c_fn static OSSL_TIME get_rtt(QUIC_RSTREAM * qrs) {
  OSSL_TIME rtt;
  if (qrs->statm != ((void *)0)) {
    OSSL_RTT_INFO rtt_info;
    ossl_statm_get_rtt_info(qrs->statm, &rtt_info);
    rtt = rtt_info.smoothed_rtt;
  } else {
    rtt = ossl_time_zero();
  }
  return rtt;
}

c_fn int ossl_quic_rstream_read(QUIC_RSTREAM * qrs, unsigned char * buf, size_t size, size_t * readbytes, int * fin) {
  OSSL_TIME rtt = get_rtt(qrs);
  if (qrs->fs.range_locked)
    return 0;
  if (!read_internal(qrs, buf, size, readbytes, fin, 1))
    return 0;
  if (qrs->rxfc != ((void *)0) && !ossl_quic_rxfc_on_retire(qrs->rxfc, *readbytes, rtt))
    return 0;
  return 1;
}

c_fn int ossl_quic_rstream_peek(QUIC_RSTREAM * qrs, unsigned char * buf, size_t size, size_t * readbytes, int * fin) {
  return read_internal(qrs, buf, size, readbytes, fin, 0);
}

c_fn int ossl_quic_rstream_available(QUIC_RSTREAM * qrs, size_t * avail, int * fin) {
  uint64_t avail_ = 0;
  ossl_sframe_set_avail(&qrs->fs, &avail_, fin);
  *avail = (size_t)avail_;
  return 1;
}

c_fn int ossl_quic_rstream_get_record(QUIC_RSTREAM * qrs, const unsigned char * * record, size_t * rec_len, int * fin) {
  const unsigned char * record_ = ((void *)0);
  void * iterator = ((void *)0);
  size_t rec_len_;
  int ok;
  if (qrs->fs.range_locked)
    return 0;
  ok = ossl_sframe_set_peek(&qrs->fs, &iterator, &qrs->head_range, &record_, fin);
  if (ok == 0) {
    *record = ((void *)0);
    *rec_len = 0;
    return 1;
  }
  (void)(0);
  if (qrs->head_range.end == qrs->head_range.start) {
    if (!__builtin_expect(!!((*fin) != 0), 1))
      return 0;
    if (!ossl_sframe_set_move_offset(&qrs->fs, qrs->head_range.end))
      return 0;
  }
  rec_len_ = (size_t)(qrs->head_range.end - qrs->head_range.start);
  if (!ossl_sframe_set_lock_range(&qrs->fs, &qrs->head_range))
    return 0;
  *rec_len = rec_len_;
  *record = record_;
  return 1;
}

c_fn int ossl_quic_rstream_release_record(QUIC_RSTREAM * qrs, size_t read_len) {
  uint64_t offset;
  if (read_len > qrs->head_range.end - qrs->head_range.start) {
    if (read_len != (18446744073709551615UL))
      return 0;
    offset = qrs->head_range.end;
  } else {
    offset = qrs->head_range.start + read_len;
  }
  if (!qrs->fs.range_locked)
    return 0;
  ossl_sframe_set_unlock_range(&qrs->fs);
  if (!ossl_sframe_set_move_offset(&qrs->fs, offset))
    return 0;
  if (qrs->rxfc != ((void *)0)) {
    OSSL_TIME rtt = get_rtt(qrs);
    if (!ossl_quic_rxfc_on_retire(qrs->rxfc, offset, rtt))
      return 0;
  }
  return 1;
}

c_fn void ossl_quic_rstream_set_cleanse(QUIC_RSTREAM * qrs, int cleanse) {
  qrs->fs.cleanse = cleanse;
}

c_fn size_t ossl_quic_rstream_get_chunk_count(QUIC_RSTREAM * qrs) {
  return qrs->fs.stream_chunks;
}

c_fn size_t ossl_quic_rstream_get_range_count(QUIC_RSTREAM * qrs) {
  return qrs->fs.stream_ranges;
}

c_tu_end sourceTU

end OpenSSL.SslQuic.QuicRstream
