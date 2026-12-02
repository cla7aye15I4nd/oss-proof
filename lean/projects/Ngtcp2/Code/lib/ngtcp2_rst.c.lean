import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Rst

open C99

c_tu_begin sourceTU "lib/ngtcp2_rst.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int64_t int64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef void * (*ngtcp2_malloc)(size_t, void *);

c_typedef void (*ngtcp2_free)(void *, void *);

c_typedef void * (*ngtcp2_calloc)(size_t, size_t, void *);

c_typedef void * (*ngtcp2_realloc)(void *, size_t, void *);

c_struct ngtcp2_mem {
  void * user_data;
  ngtcp2_malloc malloc;
  ngtcp2_free free;
  ngtcp2_calloc calloc;
  ngtcp2_realloc realloc;
};

c_typedef struct ngtcp2_mem ngtcp2_mem;

c_typedef uint64_t ngtcp2_tstamp;

c_typedef uint64_t ngtcp2_duration;

c_fwd struct ngtcp2_rtb_entry;

c_typedef struct ngtcp2_rtb_entry ngtcp2_rtb_entry;

c_fwd struct ngtcp2_conn_stat;

c_typedef struct ngtcp2_conn_stat ngtcp2_conn_stat;

c_struct ngtcp2_rs {
  ngtcp2_duration interval;
  uint64_t delivered;
  uint64_t prior_delivered;
  ngtcp2_tstamp prior_ts;
  uint64_t tx_in_flight;
  uint64_t prior_lost;
  uint64_t lost;
  ngtcp2_duration send_elapsed;
  ngtcp2_duration ack_elapsed;
  int64_t last_acked_pkt_id;
  int is_app_limited;
};

c_typedef struct ngtcp2_rs ngtcp2_rs;

c_proto void ngtcp2_rs_init(ngtcp2_rs * rs);

c_struct ngtcp2_rst {
  ngtcp2_rs rs;
  uint64_t delivered;
  ngtcp2_tstamp delivered_ts;
  ngtcp2_tstamp first_sent_ts;
  uint64_t app_limited;
  uint64_t lost;
  int64_t pkt_id;
  uint64_t loss_recovery_id;
  size_t loss_recovery_pending;
  int loss_recovery_undo;
  int is_cwnd_limited;
  int reset_ts_next_on_pkt_sent;
};

c_typedef struct ngtcp2_rst ngtcp2_rst;

c_proto void ngtcp2_rst_init(ngtcp2_rst * rst);

c_proto void ngtcp2_rst_reset(ngtcp2_rst * rst);

c_proto void ngtcp2_rst_reset_rate_sample(ngtcp2_rst * rst, ngtcp2_conn_stat * cstat);

c_proto void ngtcp2_rst_on_pkt_sent(ngtcp2_rst * rst, ngtcp2_rtb_entry * ent, const ngtcp2_conn_stat * cstat, int has_retained_lost_pkts);

c_proto void ngtcp2_rst_on_ack_recv(ngtcp2_rst * rst, ngtcp2_conn_stat * cstat);

c_proto void ngtcp2_rst_update_rate_sample(ngtcp2_rst * rst, const ngtcp2_rtb_entry * ent, ngtcp2_tstamp ts);

c_struct ngtcp2_buf {
  uint8_t * begin;
  uint8_t * end;
  uint8_t * pos;
  uint8_t * last;
};

c_typedef struct ngtcp2_buf ngtcp2_buf;

c_fn static inline size_t ngtcp2_buf_left(const ngtcp2_buf * buf) {
  return (size_t)(buf->end - buf->last);
}

c_fwd struct ngtcp2_memblock_hd;

c_typedef struct ngtcp2_memblock_hd ngtcp2_memblock_hd;

c_struct ngtcp2_memblock_hd {
  union {
    ngtcp2_memblock_hd * next;
    uint64_t pad;
  } ;
};

c_struct ngtcp2_balloc {
  const ngtcp2_mem * mem;
  size_t blklen;
  ngtcp2_memblock_hd * head;
  ngtcp2_buf buf;
};

c_typedef struct ngtcp2_balloc ngtcp2_balloc;

c_fwd struct ngtcp2_opl_entry;

c_typedef struct ngtcp2_opl_entry ngtcp2_opl_entry;

c_struct ngtcp2_opl_entry {
  ngtcp2_opl_entry * next;
};

c_struct ngtcp2_opl {
  ngtcp2_opl_entry * head;
};

c_typedef struct ngtcp2_opl ngtcp2_opl;

c_proto void ngtcp2_opl_push(ngtcp2_opl * opl, ngtcp2_opl_entry * ent);

c_fn static inline long long ngtcp2_max_long_long_int(long long a, long long b) {
  return a < b ? b : a;
}

c_fn static inline long ngtcp2_max_long_int(long a, long b) {
  return a < b ? b : a;
}

c_fn static inline int ngtcp2_max_int(int a, int b) {
  return a < b ? b : a;
}

c_fn static inline short ngtcp2_max_short_int(short a, short b) {
  return a < b ? b : a;
}

c_fn static inline signed char ngtcp2_max_signed_char(signed char a, signed char b) {
  return a < b ? b : a;
}

c_fn static inline char ngtcp2_max_char(char a, char b) {
  return a < b ? b : a;
}

c_fn static inline unsigned long long ngtcp2_max_unsigned_long_long_int(unsigned long long a, unsigned long long b) {
  return a < b ? b : a;
}

c_fn static inline unsigned long ngtcp2_max_unsigned_long_int(unsigned long a, unsigned long b) {
  return a < b ? b : a;
}

c_fn static inline unsigned int ngtcp2_max_unsigned_int(unsigned int a, unsigned int b) {
  return a < b ? b : a;
}

c_fn static inline unsigned short ngtcp2_max_unsigned_short_int(unsigned short a, unsigned short b) {
  return a < b ? b : a;
}

c_fn static inline unsigned char ngtcp2_max_unsigned_char(unsigned char a, unsigned char b) {
  return a < b ? b : a;
}

c_fn static inline long long ngtcp2_min_long_long_int(long long a, long long b) {
  return a < b ? a : b;
}

c_fn static inline long ngtcp2_min_long_int(long a, long b) {
  return a < b ? a : b;
}

c_fn static inline int ngtcp2_min_int(int a, int b) {
  return a < b ? a : b;
}

c_fn static inline short ngtcp2_min_short_int(short a, short b) {
  return a < b ? a : b;
}

c_fn static inline signed char ngtcp2_min_signed_char(signed char a, signed char b) {
  return a < b ? a : b;
}

c_fn static inline char ngtcp2_min_char(char a, char b) {
  return a < b ? a : b;
}

c_fn static inline unsigned long long ngtcp2_min_unsigned_long_long_int(unsigned long long a, unsigned long long b) {
  return a < b ? a : b;
}

c_fn static inline unsigned long ngtcp2_min_unsigned_long_int(unsigned long a, unsigned long b) {
  return a < b ? a : b;
}

c_fn static inline unsigned int ngtcp2_min_unsigned_int(unsigned int a, unsigned int b) {
  return a < b ? a : b;
}

c_fn static inline unsigned short ngtcp2_min_unsigned_short_int(unsigned short a, unsigned short b) {
  return a < b ? a : b;
}

c_fn static inline unsigned char ngtcp2_min_unsigned_char(unsigned char a, unsigned char b) {
  return a < b ? a : b;
}

c_struct ngtcp2_objalloc {
  ngtcp2_balloc balloc;
  ngtcp2_opl opl;
};

c_typedef struct ngtcp2_objalloc ngtcp2_objalloc;

c_proto void ngtcp2_objalloc_init(ngtcp2_objalloc * objalloc, size_t blklen, const ngtcp2_mem * mem);

c_struct ngtcp2_range {
  uint64_t begin;
  uint64_t end;
};

c_typedef struct ngtcp2_range ngtcp2_range;

c_typedef void ngtcp2_ksl_key;

c_fwd struct ngtcp2_ksl_node;

c_typedef struct ngtcp2_ksl_node ngtcp2_ksl_node;

c_fwd struct ngtcp2_ksl_blk;

c_typedef struct ngtcp2_ksl_blk ngtcp2_ksl_blk;

c_struct ngtcp2_ksl_node {
  union {
    ngtcp2_ksl_blk * blk;
    void * data;
  } ;
};

c_struct ngtcp2_ksl_blk {
  union {
    struct {
      ngtcp2_ksl_blk * next;
      ngtcp2_ksl_blk * prev;
      ngtcp2_ksl_node nodes[32];
      uint8_t * keys;
      uint32_t n;
      uint16_t aligned_keylen;
      uint8_t leaf;
    } ;
    ngtcp2_opl_entry oplent;
  } ;
};

c_fn static inline void ngtcp2_objalloc_ksl_blk_init(ngtcp2_objalloc * objalloc, size_t nmemb, const ngtcp2_mem * mem) {
  ngtcp2_objalloc_init(objalloc, (((sizeof(ngtcp2_ksl_blk)) + 15U) & ~(size_t)15U) * nmemb, mem);
}

c_fn static inline void ngtcp2_objalloc_ksl_blk_release(ngtcp2_objalloc * objalloc, ngtcp2_ksl_blk * obj) {
  ngtcp2_opl_push(&objalloc->opl, &obj->oplent);
}

c_fwd struct ngtcp2_ksl_it;

c_typedef struct ngtcp2_ksl_it ngtcp2_ksl_it;

c_struct ngtcp2_ksl_it {
  ngtcp2_ksl_blk * blk;
  size_t i;
};

c_fn static inline const ngtcp2_ksl_key * ngtcp2_ksl_blk_nth_key(const ngtcp2_ksl_blk * blk, size_t n) {
  return blk->keys + n * blk->aligned_keylen;
}

c_fn static inline void * ngtcp2_ksl_it_get(const ngtcp2_ksl_it * it) {
  return it->blk->nodes[it->i].data;
}

c_fn static inline void ngtcp2_ksl_it_next(ngtcp2_ksl_it * it) {
  if (++it->i == it->blk->n && it->blk->next) {
    it->blk = it->blk->next;
    it->i = 0;
  }
}

c_fn static inline int ngtcp2_ksl_it_end(const ngtcp2_ksl_it * it) {
  return it->blk->n == it->i && it->blk->next == ((void *)0);
}

c_fn static inline const ngtcp2_ksl_key * ngtcp2_ksl_it_key(const ngtcp2_ksl_it * it) {
  return ngtcp2_ksl_blk_nth_key(it->blk, it->i);
}

c_fn static inline int ngtcp2_ksl_range_compar(const ngtcp2_ksl_key * lhs, const ngtcp2_ksl_key * rhs) {
  const ngtcp2_range * a = (const ngtcp2_range *)lhs;
  const ngtcp2_range * b = (const ngtcp2_range *)rhs;
  return a->begin < b->begin;
}

c_fn static inline int ngtcp2_ksl_range_exclusive_compar(const ngtcp2_ksl_key * lhs, const ngtcp2_ksl_key * rhs) {
  const ngtcp2_range * a = (const ngtcp2_range *)lhs;
  const ngtcp2_range * b = (const ngtcp2_range *)rhs;
  return a->begin < b->begin && !(ngtcp2_max_unsigned_long_int((a->begin), (b->begin)) < ngtcp2_min_unsigned_long_int((a->end), (b->end)));
}

c_fn static inline int ngtcp2_ksl_uint64_less(const ngtcp2_ksl_key * lhs, const ngtcp2_ksl_key * rhs) {
  return *(const uint64_t *)lhs < *(const uint64_t *)rhs;
}

c_fn static inline int ngtcp2_ksl_int64_greater(const ngtcp2_ksl_key * lhs, const ngtcp2_ksl_key * rhs) {
  return *(const int64_t *)lhs > *(const int64_t *)rhs;
}

c_fwd struct ngtcp2_frame_chain;

c_typedef struct ngtcp2_frame_chain ngtcp2_frame_chain;

c_struct ngtcp2_rtb_entry {
  union {
    struct {
      ngtcp2_rtb_entry * next;
      struct {
        int64_t pkt_num;
        uint8_t type;
        uint8_t flags;
      } hd;
      ngtcp2_frame_chain * frc;
      ngtcp2_tstamp ts;
      ngtcp2_tstamp lost_ts;
      uint64_t loss_recovery_id;
      size_t pktlen;
      struct {
        uint64_t delivered;
        ngtcp2_tstamp delivered_ts;
        ngtcp2_tstamp first_sent_ts;
        uint64_t tx_in_flight;
        uint64_t lost;
        int64_t pkt_id;
        int is_app_limited;
      } rst;
      uint16_t flags;
    } ;
    ngtcp2_opl_entry oplent;
  } ;
};

c_fn static inline void ngtcp2_objalloc_rtb_entry_init(ngtcp2_objalloc * objalloc, size_t nmemb, const ngtcp2_mem * mem) {
  ngtcp2_objalloc_init(objalloc, (((sizeof(ngtcp2_rtb_entry)) + 15U) & ~(size_t)15U) * nmemb, mem);
}

c_fn static inline void ngtcp2_objalloc_rtb_entry_release(ngtcp2_objalloc * objalloc, ngtcp2_rtb_entry * obj) {
  ngtcp2_opl_push(&objalloc->opl, &obj->oplent);
}

c_struct ngtcp2_conn_stat {
  ngtcp2_duration latest_rtt;
  ngtcp2_duration min_rtt;
  ngtcp2_duration smoothed_rtt;
  ngtcp2_duration rttvar;
  ngtcp2_duration initial_rtt;
  ngtcp2_tstamp first_rtt_sample_ts;
  size_t pto_count;
  ngtcp2_tstamp loss_detection_timer;
  ngtcp2_tstamp last_tx_pkt_ts[3];
  ngtcp2_tstamp loss_time[3];
  uint64_t cwnd;
  uint64_t ssthresh;
  ngtcp2_tstamp congestion_recovery_start_ts;
  uint64_t bytes_in_flight;
  size_t max_tx_udp_payload_size;
  uint64_t delivery_rate_sec;
  uint64_t pacing_interval_m;
  size_t send_quantum;
  uint64_t pkt_sent;
  uint64_t bytes_sent;
  uint64_t pkt_recv;
  uint64_t bytes_recv;
  uint64_t pkt_lost;
  uint64_t bytes_lost;
  uint64_t ping_recv;
  uint64_t pkt_discarded;
};

c_fn void ngtcp2_rs_init(ngtcp2_rs * rs) {
  *rs = (ngtcp2_rs){
  (18446744073709551615UL), 0, 0, (18446744073709551615UL), 0, 0, 0, 0,
  0, -1, 0
};
}

c_fn void ngtcp2_rst_init(ngtcp2_rst * rst) {
  rst->pkt_id = -1;
  rst->loss_recovery_id = 0;
  ngtcp2_rst_reset(rst);
}

c_fn void ngtcp2_rst_reset(ngtcp2_rst * rst) {
  ngtcp2_rs_init(&rst->rs);
  rst->delivered = 0;
  rst->delivered_ts = 0;
  rst->first_sent_ts = 0;
  rst->app_limited = 0;
  rst->is_cwnd_limited = 0;
  rst->lost = 0;
  rst->loss_recovery_pending = 0;
  rst->loss_recovery_undo = 0;
  rst->reset_ts_next_on_pkt_sent = 1;
}

c_fn void ngtcp2_rst_reset_rate_sample(ngtcp2_rst * rst, ngtcp2_conn_stat * cstat) {
  ngtcp2_rs * rs = &rst->rs;
  rs->interval = (18446744073709551615UL);
  rs->prior_ts = (18446744073709551615UL);
  rs->tx_in_flight = 0;
  rs->lost = 0;
  cstat->delivery_rate_sec = 0;
}

c_fn void ngtcp2_rst_on_pkt_sent(ngtcp2_rst * rst, ngtcp2_rtb_entry * ent, const ngtcp2_conn_stat * cstat, int has_retained_lost_pkts) {
  if (ent->flags & 512U) {
    return;
  }
  if (rst->reset_ts_next_on_pkt_sent || (cstat->bytes_in_flight == ent->pktlen && !has_retained_lost_pkts)) {
    rst->first_sent_ts = rst->delivered_ts = ent->ts;
    rst->reset_ts_next_on_pkt_sent = 0;
  }
  ent->rst.first_sent_ts = rst->first_sent_ts;
  ent->rst.delivered_ts = rst->delivered_ts;
  ent->rst.delivered = rst->delivered;
  ent->rst.is_app_limited = rst->app_limited != 0;
  ent->rst.tx_in_flight = cstat->bytes_in_flight;
  ent->rst.lost = rst->lost;
  ent->rst.pkt_id = ++rst->pkt_id;
}

c_fn static uint64_t compute_delivery_rate(uint64_t delivered, ngtcp2_duration interval) {
  const uint64_t scale = ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL)))))));
  const uint64_t limit = (18446744073709551615UL) / scale;
  uint64_t whole;
  uint64_t remainder;
  uint64_t fractional;
  if (delivered <= limit) {
    return delivered * scale / interval;
  }
  whole = delivered / interval;
  if (whole > limit) {
    return 0;
  }
  whole *= scale;
  remainder = delivered % interval;
  if (remainder <= limit) {
    fractional = remainder * scale / interval;
  } else {
    fractional = (uint64_t)((double)remainder / (double)interval * (double)scale);
    fractional = ngtcp2_min_unsigned_long_int((fractional), (scale - 1));
  }
  return fractional <= (18446744073709551615UL) - whole ? whole + fractional : 0;
}

c_fn void ngtcp2_rst_on_ack_recv(ngtcp2_rst * rst, ngtcp2_conn_stat * cstat) {
  ngtcp2_rs * rs = &rst->rs;
  if (rst->app_limited && rst->delivered > rst->app_limited) {
    rst->app_limited = 0;
  }
  if (rs->prior_ts == (18446744073709551615UL)) {
    return;
  }
  rs->interval = ngtcp2_max_unsigned_long_int((rs->send_elapsed), (rs->ack_elapsed));
  rs->delivered = rst->delivered - rs->prior_delivered;
  if (rs->interval < cstat->min_rtt) {
    return;
  }
  if (!rs->interval) {
    return;
  }
  cstat->delivery_rate_sec = compute_delivery_rate(rs->delivered, rs->interval);
}

c_fn static int is_newest_pkt(const ngtcp2_rtb_entry * ent, const ngtcp2_rs * rs) {
  return ent->rst.pkt_id > rs->last_acked_pkt_id;
}

c_fn void ngtcp2_rst_update_rate_sample(ngtcp2_rst * rst, const ngtcp2_rtb_entry * ent, ngtcp2_tstamp ts) {
  ngtcp2_rs * rs = &rst->rs;
  if (ent->flags & 512U) {
    return;
  }
  rst->delivered += ent->pktlen;
  rst->delivered_ts = ts;
  if (rs->prior_ts == (18446744073709551615UL) || is_newest_pkt(ent, rs)) {
    rs->prior_delivered = ent->rst.delivered;
    rs->prior_ts = ent->rst.delivered_ts;
    rs->tx_in_flight = ent->rst.tx_in_flight;
    rs->prior_lost = ent->rst.lost;
    rs->is_app_limited = ent->rst.is_app_limited;
    rs->send_elapsed = ent->ts - ent->rst.first_sent_ts;
    rs->ack_elapsed = rst->delivered_ts - ent->rst.delivered_ts;
    rs->last_acked_pkt_id = ent->rst.pkt_id;
    rst->first_sent_ts = ent->ts;
  }
}

c_tu_end sourceTU

end Ngtcp2.Rst
