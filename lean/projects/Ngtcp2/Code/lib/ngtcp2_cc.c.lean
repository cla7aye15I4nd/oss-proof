import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Cc

open C99

c_tu_begin sourceTU "lib/ngtcp2_cc.c"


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

c_typedef uint32_t in_addr_t;

c_struct in_addr {
  in_addr_t s_addr;
};

c_struct in6_addr {
  union {
    uint8_t __u6_addr8[16];
    uint16_t __u6_addr16[8];
    uint32_t __u6_addr32[4];
  } __in6_u;
};

c_typedef uint64_t ngtcp2_tstamp;

c_typedef uint64_t ngtcp2_duration;

c_struct ngtcp2_cid {
  size_t datalen;
  uint8_t data[20];
};

c_typedef struct ngtcp2_cid ngtcp2_cid;

c_struct ngtcp2_stateless_reset_token {
  uint8_t data[16];
};

c_typedef struct ngtcp2_stateless_reset_token ngtcp2_stateless_reset_token;

c_typedef struct in_addr ngtcp2_in_addr;

c_typedef struct in6_addr ngtcp2_in6_addr;

c_typedef void (*ngtcp2_printf)(void *, const char *, ...);

c_typedef void (*ngtcp2_log_write)(void *, char *, size_t);

c_struct ngtcp2_path_challenge_data {
  uint8_t data[8];
};

c_typedef struct ngtcp2_path_challenge_data ngtcp2_path_challenge_data;

c_enum ngtcp2_pktns_id { NGTCP2_PKTNS_ID_INITIAL, NGTCP2_PKTNS_ID_HANDSHAKE, NGTCP2_PKTNS_ID_APPLICATION, NGTCP2_PKTNS_ID_MAX };

c_typedef enum ngtcp2_pktns_id ngtcp2_pktns_id;

c_fwd struct ngtcp2_log;

c_typedef struct ngtcp2_log ngtcp2_log;

c_fwd struct ngtcp2_conn_stat;

c_typedef struct ngtcp2_conn_stat ngtcp2_conn_stat;

c_fwd struct ngtcp2_rst;

c_typedef struct ngtcp2_rst ngtcp2_rst;

c_struct ngtcp2_cc_pkt {
  int64_t pkt_num;
  size_t pktlen;
  ngtcp2_pktns_id pktns_id;
  ngtcp2_tstamp sent_ts;
  uint64_t lost;
  uint64_t tx_in_flight;
  int is_app_limited;
};

c_typedef struct ngtcp2_cc_pkt ngtcp2_cc_pkt;

c_struct ngtcp2_cc_ack {
  uint64_t bytes_delivered;
  uint64_t bytes_lost;
  uint64_t pkt_delivered;
  ngtcp2_tstamp largest_pkt_sent_ts;
  ngtcp2_tstamp latest_acked_pkt_sent_ts;
  ngtcp2_duration rtt;
  ngtcp2_duration latest_rtt;
  int ecn_ce;
};

c_typedef struct ngtcp2_cc_ack ngtcp2_cc_ack;

c_fwd struct ngtcp2_cc;

c_typedef struct ngtcp2_cc ngtcp2_cc;

c_typedef void (*ngtcp2_cc_on_pkt_acked)(ngtcp2_cc *, ngtcp2_conn_stat *, const ngtcp2_cc_pkt *, ngtcp2_tstamp);

c_typedef void (*ngtcp2_cc_on_pkt_lost)(ngtcp2_cc *, ngtcp2_conn_stat *, const ngtcp2_cc_pkt *, ngtcp2_tstamp);

c_typedef int (*ngtcp2_cc_on_loss_recovery_start)(ngtcp2_cc *, ngtcp2_conn_stat *, ngtcp2_tstamp);

c_typedef void (*ngtcp2_cc_congestion_event)(ngtcp2_cc *, ngtcp2_conn_stat *, ngtcp2_tstamp, const ngtcp2_cc_ack *, ngtcp2_tstamp);

c_typedef void (*ngtcp2_cc_on_spurious_congestion)(ngtcp2_cc *, ngtcp2_conn_stat *, ngtcp2_tstamp);

c_typedef void (*ngtcp2_cc_on_persistent_congestion)(ngtcp2_cc *, ngtcp2_conn_stat *, ngtcp2_tstamp);

c_typedef void (*ngtcp2_cc_on_pkt_lost_confirmed)(ngtcp2_cc *, ngtcp2_conn_stat *, ngtcp2_tstamp);

c_typedef void (*ngtcp2_cc_on_ack_recv)(ngtcp2_cc *, ngtcp2_conn_stat *, const ngtcp2_cc_ack *, ngtcp2_tstamp);

c_typedef void (*ngtcp2_cc_on_pkt_sent)(ngtcp2_cc *, ngtcp2_conn_stat *, const ngtcp2_cc_pkt *);

c_typedef void (*ngtcp2_cc_reset)(ngtcp2_cc *, ngtcp2_conn_stat *, ngtcp2_tstamp);

c_struct ngtcp2_cc {
  ngtcp2_log * log;
  ngtcp2_cc_on_pkt_acked on_pkt_acked;
  ngtcp2_cc_on_pkt_lost on_pkt_lost;
  ngtcp2_cc_on_loss_recovery_start on_loss_recovery_start;
  ngtcp2_cc_congestion_event congestion_event;
  ngtcp2_cc_on_spurious_congestion on_spurious_congestion;
  ngtcp2_cc_on_persistent_congestion on_persistent_congestion;
  ngtcp2_cc_on_pkt_lost_confirmed on_pkt_lost_confirmed;
  ngtcp2_cc_on_ack_recv on_ack_recv;
  ngtcp2_cc_on_pkt_sent on_pkt_sent;
  ngtcp2_cc_reset reset;
};

c_proto uint64_t ngtcp2_cc_compute_initcwnd(size_t max_packet_size);

c_proto ngtcp2_cc_pkt * ngtcp2_cc_pkt_init(ngtcp2_cc_pkt * pkt, int64_t pkt_num, size_t pktlen, ngtcp2_pktns_id pktns_id, ngtcp2_tstamp sent_ts, uint64_t lost, uint64_t tx_in_flight, int is_app_limited);

c_struct ngtcp2_cc_reno {
  ngtcp2_cc cc;
  uint64_t pending_add;
};

c_typedef struct ngtcp2_cc_reno ngtcp2_cc_reno;

c_proto void ngtcp2_cc_reno_init(ngtcp2_cc_reno * reno, ngtcp2_log * log, ngtcp2_conn_stat * cstat);

c_proto void ngtcp2_cc_reno_cc_on_pkt_acked(ngtcp2_cc * cc, ngtcp2_conn_stat * cstat, const ngtcp2_cc_pkt * pkt, ngtcp2_tstamp ts);

c_proto void ngtcp2_cc_reno_cc_congestion_event(ngtcp2_cc * cc, ngtcp2_conn_stat * cstat, ngtcp2_tstamp sent_ts, const ngtcp2_cc_ack * ack, ngtcp2_tstamp ts);

c_proto void ngtcp2_cc_reno_cc_on_persistent_congestion(ngtcp2_cc * cc, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts);

c_proto void ngtcp2_cc_reno_cc_reset(ngtcp2_cc * cc, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts);

c_struct ngtcp2_cubic_vars {
  uint64_t cwnd_prior;
  uint64_t w_max;
  uint64_t k_m;
  ngtcp2_tstamp epoch_start;
  uint64_t w_est;
  ngtcp2_tstamp app_limited_start_ts;
  ngtcp2_duration app_limited_duration;
  uint64_t pending_bytes_acked;
  uint64_t pending_est_bytes_acked;
};

c_typedef struct ngtcp2_cubic_vars ngtcp2_cubic_vars;

c_struct ngtcp2_cc_cubic {
  ngtcp2_cc cc;
  ngtcp2_rst * rst;
  ngtcp2_cubic_vars current;
  struct {
    ngtcp2_cubic_vars v;
    uint64_t cwnd;
    uint64_t ssthresh;
  } undo;
  struct {
    ngtcp2_duration current_round_min_rtt;
    ngtcp2_duration last_round_min_rtt;
    ngtcp2_duration curr_rtt;
    size_t rtt_sample_count;
    ngtcp2_duration css_baseline_min_rtt;
    size_t css_round;
  } hs;
  uint64_t next_round_delivered;
};

c_typedef struct ngtcp2_cc_cubic ngtcp2_cc_cubic;

c_proto void ngtcp2_cc_cubic_init(ngtcp2_cc_cubic * cc, ngtcp2_log * log, ngtcp2_conn_stat * cstat, ngtcp2_rst * rst);

c_proto void ngtcp2_cc_cubic_cc_on_ack_recv(ngtcp2_cc * cc, ngtcp2_conn_stat * cstat, const ngtcp2_cc_ack * ack, ngtcp2_tstamp ts);

c_proto void ngtcp2_cc_cubic_cc_congestion_event(ngtcp2_cc * cc, ngtcp2_conn_stat * cstat, ngtcp2_tstamp sent_ts, const ngtcp2_cc_ack * ack, ngtcp2_tstamp ts);

c_proto void ngtcp2_cc_cubic_cc_on_spurious_congestion(ngtcp2_cc * ccx, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts);

c_proto void ngtcp2_cc_cubic_cc_on_persistent_congestion(ngtcp2_cc * cc, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts);

c_proto void ngtcp2_cc_cubic_cc_reset(ngtcp2_cc * cc, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts);

c_proto uint64_t ngtcp2_cbrt(uint64_t n);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_struct ngtcp2_fmt_hex {
  uint64_t n;
};

c_typedef struct ngtcp2_fmt_hex ngtcp2_fmt_hex;

c_fn static inline ngtcp2_fmt_hex ngtcp2_fmt_hex_init(uint64_t n) {
  return (ngtcp2_fmt_hex){ n };
}

c_fn static inline ngtcp2_fmt_hex ngtcp2_fmt_hex_signed_init(int64_t n) {
  return ngtcp2_fmt_hex_init((uint64_t)n);
}

c_fn static inline ngtcp2_fmt_hex ngtcp2_fmt_hex_long_int_init(long n) {
  return ngtcp2_fmt_hex_init((unsigned long)n);
}

c_fn static inline ngtcp2_fmt_hex ngtcp2_fmt_hex_int_init(int n) {
  return ngtcp2_fmt_hex_init((unsigned int)n);
}

c_fn static inline ngtcp2_fmt_hex ngtcp2_fmt_hex_short_int_init(short n) {
  return ngtcp2_fmt_hex_init((unsigned short)n);
}

c_fn static inline ngtcp2_fmt_hex ngtcp2_fmt_hex_signed_char_init(signed char n) {
  return ngtcp2_fmt_hex_init((unsigned char)n);
}

c_fn static inline ngtcp2_fmt_hex ngtcp2_fmt_hex_char_init(char n) {
  return ngtcp2_fmt_hex_init((unsigned char)n);
}

c_struct ngtcp2_fmt_hexw {
  uint64_t n;
  size_t width;
};

c_typedef struct ngtcp2_fmt_hexw ngtcp2_fmt_hexw;

c_fn static inline ngtcp2_fmt_hexw ngtcp2_fmt_hexw_init(uint64_t n, size_t width) {
  return (ngtcp2_fmt_hexw){ n, width };
}

c_fn static inline ngtcp2_fmt_hexw ngtcp2_fmt_hexw_signed_init(int64_t n, size_t width) {
  return ngtcp2_fmt_hexw_init((uint64_t)n, width);
}

c_fn static inline ngtcp2_fmt_hexw ngtcp2_fmt_hexw_long_int_init(long n, size_t width) {
  return ngtcp2_fmt_hexw_init((unsigned long)n, width);
}

c_fn static inline ngtcp2_fmt_hexw ngtcp2_fmt_hexw_int_init(int n, size_t width) {
  return ngtcp2_fmt_hexw_init((unsigned int)n, width);
}

c_fn static inline ngtcp2_fmt_hexw ngtcp2_fmt_hexw_short_int_init(short n, size_t width) {
  return ngtcp2_fmt_hexw_init((unsigned short)n, width);
}

c_fn static inline ngtcp2_fmt_hexw ngtcp2_fmt_hexw_signed_char_init(signed char n, size_t width) {
  return ngtcp2_fmt_hexw_init((unsigned char)n, width);
}

c_fn static inline ngtcp2_fmt_hexw ngtcp2_fmt_hexw_char_init(char n, size_t width) {
  return ngtcp2_fmt_hexw_init((unsigned char)n, width);
}

c_struct ngtcp2_fmt_uint64w {
  uint64_t n;
  size_t width;
};

c_typedef struct ngtcp2_fmt_uint64w ngtcp2_fmt_uint64w;

c_fn static inline ngtcp2_fmt_uint64w uintw(uint64_t n, size_t width) {
  return (ngtcp2_fmt_uint64w){ n, width };
}

c_struct ngtcp2_fmt_bhex {
  const uint8_t * data;
  size_t len;
};

c_typedef struct ngtcp2_fmt_bhex ngtcp2_fmt_bhex;

c_fn static inline ngtcp2_fmt_bhex bhex(const uint8_t * data, size_t len) {
  return (ngtcp2_fmt_bhex){ data, len };
}

c_struct ngtcp2_fmt_printable_ascii {
  const uint8_t * data;
  size_t len;
};

c_typedef struct ngtcp2_fmt_printable_ascii ngtcp2_fmt_printable_ascii;

c_fn static inline ngtcp2_fmt_printable_ascii ascii(const uint8_t * data, size_t len) {
  return (ngtcp2_fmt_printable_ascii){ data, len };
}

c_proto char * ngtcp2_fmt_write_int64(char * dest, int64_t n);

c_proto char * ngtcp2_fmt_write_uint64(char * dest, uint64_t n);

c_proto char * ngtcp2_fmt_write_char(char * dest, char c);

c_proto char * ngtcp2_fmt_write_str(char * dest, const char * s);

c_proto char * ngtcp2_fmt_write_uint64w(char * dest, ngtcp2_fmt_uint64w f);

c_proto char * ngtcp2_fmt_write_hex(char * dest, ngtcp2_fmt_hex f);

c_proto char * ngtcp2_fmt_write_hexw(char * dest, ngtcp2_fmt_hexw f);

c_proto char * ngtcp2_fmt_write_cid(char * dest, const ngtcp2_cid * cid);

c_proto char * ngtcp2_fmt_write_stateless_reset_token(char * dest, const ngtcp2_stateless_reset_token * token);

c_proto char * ngtcp2_fmt_write_path_challenge_data(char * dest, const ngtcp2_path_challenge_data * data);

c_proto char * ngtcp2_fmt_write_bhex(char * dest, ngtcp2_fmt_bhex f);

c_proto char * ngtcp2_fmt_write_in_addr(char * dest, const ngtcp2_in_addr * addr);

c_proto char * ngtcp2_fmt_write_in6_addr(char * dest, const ngtcp2_in6_addr * addr);

c_proto char * ngtcp2_fmt_write_printable_ascii(char * dest, const ngtcp2_fmt_printable_ascii f);

c_struct ngtcp2_log {
  ngtcp2_log_write log_write;
  ngtcp2_printf log_printf;
  uint8_t events;
  ngtcp2_tstamp ts;
  ngtcp2_tstamp last_ts;
  void * user_data;
  char scid[41];
  char * buf;
};

c_enum ngtcp2_log_event {
  NGTCP2_LOG_EVENT_NONE,
  NGTCP2_LOG_EVENT_CON = 1,
  NGTCP2_LOG_EVENT_PKT = 2,
  NGTCP2_LOG_EVENT_FRM = 4,
  NGTCP2_LOG_EVENT_LDC = 8,
  NGTCP2_LOG_EVENT_CRY = 16,
  NGTCP2_LOG_EVENT_PTV = 32,
  NGTCP2_LOG_EVENT_CCA = 64
};

c_typedef enum ngtcp2_log_event ngtcp2_log_event;

c_proto uint64_t ngtcp2_log_timestamp(const ngtcp2_log * log);

c_fn static inline const char * ngtcp2_log_event_str(ngtcp2_log_event ev) {
  switch (ev) {
  case NGTCP2_LOG_EVENT_CON:
    return "con";
  case NGTCP2_LOG_EVENT_PKT:
    return "pkt";
  case NGTCP2_LOG_EVENT_FRM:
    return "frm";
  case NGTCP2_LOG_EVENT_LDC:
    return "ldc";
  case NGTCP2_LOG_EVENT_CRY:
    return "cry";
  case NGTCP2_LOG_EVENT_PTV:
    return "ptv";
  case NGTCP2_LOG_EVENT_CCA:
    return "cca";
  case NGTCP2_LOG_EVENT_NONE:
  default:
    return "non";
  }
}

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

c_fn uint64_t ngtcp2_cc_compute_initcwnd(size_t max_udp_payload_size) {
  size_t n = ngtcp2_max_unsigned_long_int((2 * max_udp_payload_size), (14720));
  return ngtcp2_min_unsigned_long_int((10 * max_udp_payload_size), (n));
}

c_fn static void init_pacing_rate(ngtcp2_conn_stat * cstat) {
  ((void)(sizeof(((cstat->cwnd) ? 1 : 0))), __c_stmt_expr({ if (cstat->cwnd) { } else __assert_fail("cstat->cwnd", __FILE__, 51, __PRETTY_FUNCTION__); }));
  cstat->pacing_interval_m = ngtcp2_max_unsigned_long_int(((((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))) << 10) * 100 / 200 / cstat->cwnd), (1));
  cstat->send_quantum = 10 * cstat->max_tx_udp_payload_size;
}

c_fn static void set_pacing_rate(ngtcp2_conn_stat * cstat) {
  size_t send_quantum = 64 * 1024;
  uint64_t pacing_gain_h;
  ((void)(sizeof(((cstat->cwnd) ? 1 : 0))), __c_stmt_expr({ if (cstat->cwnd) { } else __assert_fail("cstat->cwnd", __FILE__, 64, __PRETTY_FUNCTION__); }));
  if (cstat->cwnd < cstat->ssthresh) {
    pacing_gain_h = 200;
  } else {
    pacing_gain_h = 125;
  }
  cstat->pacing_interval_m = ((cstat->first_rtt_sample_ts == (18446744073709551615UL) ? ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))) : cstat->smoothed_rtt) << 10) * 100 / pacing_gain_h / cstat->cwnd;
  cstat->pacing_interval_m = ngtcp2_max_unsigned_long_int((cstat->pacing_interval_m), (1));
  send_quantum = ngtcp2_min_unsigned_long_int((send_quantum), ((size_t)((((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))) << 10) / cstat->pacing_interval_m)));
  cstat->send_quantum = ngtcp2_max_unsigned_long_int((send_quantum), (10 * cstat->max_tx_udp_payload_size));
}

c_fn ngtcp2_cc_pkt * ngtcp2_cc_pkt_init(ngtcp2_cc_pkt * pkt, int64_t pkt_num, size_t pktlen, ngtcp2_pktns_id pktns_id, ngtcp2_tstamp sent_ts, uint64_t lost, uint64_t tx_in_flight, int is_app_limited) {
  pkt->pkt_num = pkt_num;
  pkt->pktlen = pktlen;
  pkt->pktns_id = pktns_id;
  pkt->sent_ts = sent_ts;
  pkt->lost = lost;
  pkt->tx_in_flight = tx_in_flight;
  pkt->is_app_limited = is_app_limited;
  return pkt;
}

c_fn static void reno_cc_reset(ngtcp2_cc_reno * reno, ngtcp2_conn_stat * cstat) {
  reno->pending_add = 0;
  init_pacing_rate(cstat);
}

c_fn void ngtcp2_cc_reno_init(ngtcp2_cc_reno * reno, ngtcp2_log * log, ngtcp2_conn_stat * cstat) {
  *reno = (ngtcp2_cc_reno){ {
    log, ngtcp2_cc_reno_cc_on_pkt_acked, 0, 0, ngtcp2_cc_reno_cc_congestion_event, 0, ngtcp2_cc_reno_cc_on_persistent_congestion, 0,
    0, 0, ngtcp2_cc_reno_cc_reset
  }, 0 };
  reno_cc_reset(reno, cstat);
}

c_fn static int in_congestion_recovery(const ngtcp2_conn_stat * cstat, ngtcp2_tstamp sent_time) {
  return sent_time != (18446744073709551615UL) && cstat->congestion_recovery_start_ts != (18446744073709551615UL) && sent_time <= cstat->congestion_recovery_start_ts;
}

c_fn void ngtcp2_cc_reno_cc_on_pkt_acked(ngtcp2_cc * cc, ngtcp2_conn_stat * cstat, const ngtcp2_cc_pkt * pkt, ngtcp2_tstamp ts) {
  ngtcp2_cc_reno * reno = ((ngtcp2_cc_reno *)(void *)((char *)(cc) - __builtin_offsetof(ngtcp2_cc_reno, cc)));
  uint64_t m;
  (void)ts;
  if (in_congestion_recovery(cstat, pkt->sent_ts) || pkt->is_app_limited) {
    return;
  }
  if (cstat->cwnd < cstat->ssthresh) {
    cstat->cwnd += pkt->pktlen;
    set_pacing_rate(cstat);
    do {
      if ((!(reno->cc.log)->log_write && !(reno->cc.log)->log_printf) || !((reno->cc.log)->events & (NGTCP2_LOG_EVENT_CCA))) {
        break;
      }
      do {
        size_t log_nwrite;
        do {
          char * fmt_destp = (char *)(((reno->cc.log))->buf);
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
          (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((reno->cc.log))), 8))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((reno->cc.log)))->scid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_CCA))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("pkn=")));
          (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), ((pkt->pkt_num)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" acked, slow start cwnd=")));
          (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((cstat->cwnd)));
          *fmt_destp = '\x00';
          *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((reno->cc.log))->buf));
        } while (0);
        if (((reno->cc.log))->log_write) {
          ((reno->cc.log))->log_write(((reno->cc.log))->user_data, ((reno->cc.log))->buf, log_nwrite);
        } else {
          ((reno->cc.log))->log_printf(((reno->cc.log))->user_data, "%s", ((reno->cc.log))->buf);
        }
      } while (0);
    } while (0);
    return;
  }
  m = cstat->max_tx_udp_payload_size * pkt->pktlen + reno->pending_add;
  reno->pending_add = m % cstat->cwnd;
  cstat->cwnd += m / cstat->cwnd;
  set_pacing_rate(cstat);
}

c_fn void ngtcp2_cc_reno_cc_congestion_event(ngtcp2_cc * cc, ngtcp2_conn_stat * cstat, ngtcp2_tstamp sent_ts, const ngtcp2_cc_ack * ack, ngtcp2_tstamp ts) {
  ngtcp2_cc_reno * reno = ((ngtcp2_cc_reno *)(void *)((char *)(cc) - __builtin_offsetof(ngtcp2_cc_reno, cc)));
  uint64_t min_cwnd;
  (void)ack;
  if (in_congestion_recovery(cstat, sent_ts)) {
    return;
  }
  cstat->congestion_recovery_start_ts = ts;
  cstat->cwnd >>= 1;
  min_cwnd = 2 * cstat->max_tx_udp_payload_size;
  cstat->cwnd = ngtcp2_max_unsigned_long_int((cstat->cwnd), (min_cwnd));
  cstat->ssthresh = cstat->cwnd;
  reno->pending_add = 0;
  set_pacing_rate(cstat);
  do {
    if ((!(reno->cc.log)->log_write && !(reno->cc.log)->log_printf) || !((reno->cc.log)->events & (NGTCP2_LOG_EVENT_CCA))) {
      break;
    }
    do {
      size_t log_nwrite;
      do {
        char * fmt_destp = (char *)(((reno->cc.log))->buf);
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
        (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((reno->cc.log))), 8))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((reno->cc.log)))->scid)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_CCA))))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("reduce cwnd because of packet loss cwnd=")));
        (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((cstat->cwnd)));
        *fmt_destp = '\x00';
        *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((reno->cc.log))->buf));
      } while (0);
      if (((reno->cc.log))->log_write) {
        ((reno->cc.log))->log_write(((reno->cc.log))->user_data, ((reno->cc.log))->buf, log_nwrite);
      } else {
        ((reno->cc.log))->log_printf(((reno->cc.log))->user_data, "%s", ((reno->cc.log))->buf);
      }
    } while (0);
  } while (0);
}

c_fn void ngtcp2_cc_reno_cc_on_persistent_congestion(ngtcp2_cc * cc, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts) {
  (void)cc;
  (void)ts;
  cstat->cwnd = 2 * cstat->max_tx_udp_payload_size;
  cstat->congestion_recovery_start_ts = (18446744073709551615UL);
  set_pacing_rate(cstat);
}

c_fn void ngtcp2_cc_reno_cc_reset(ngtcp2_cc * cc, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts) {
  ngtcp2_cc_reno * reno = ((ngtcp2_cc_reno *)(void *)((char *)(cc) - __builtin_offsetof(ngtcp2_cc_reno, cc)));
  (void)ts;
  reno_cc_reset(reno, cstat);
}

c_fn static void cubic_vars_reset(ngtcp2_cubic_vars * v) {
  v->cwnd_prior = 0;
  v->w_max = 0;
  v->k_m = 0;
  v->epoch_start = (18446744073709551615UL);
  v->w_est = 0;
  v->app_limited_start_ts = (18446744073709551615UL);
  v->app_limited_duration = 0;
  v->pending_bytes_acked = 0;
  v->pending_est_bytes_acked = 0;
}

c_fn static void cubic_cc_reset(ngtcp2_cc_cubic * cubic, ngtcp2_conn_stat * cstat) {
  cubic_vars_reset(&cubic->current);
  cubic_vars_reset(&cubic->undo.v);
  cubic->undo.cwnd = 0;
  cubic->undo.ssthresh = 0;
  cubic->hs.current_round_min_rtt = (18446744073709551615UL);
  cubic->hs.last_round_min_rtt = (18446744073709551615UL);
  cubic->hs.curr_rtt = (18446744073709551615UL);
  cubic->hs.rtt_sample_count = 0;
  cubic->hs.css_baseline_min_rtt = (18446744073709551615UL);
  cubic->hs.css_round = 0;
  cubic->next_round_delivered = 0;
  init_pacing_rate(cstat);
}

c_fn static void cubic_cc_end_app_limited(ngtcp2_cubic_vars * v, ngtcp2_tstamp ts) {
  if (v->app_limited_start_ts == (18446744073709551615UL)) {
    return;
  }
  v->app_limited_duration += ts - v->app_limited_start_ts;
  v->app_limited_start_ts = (18446744073709551615UL);
}

c_fn static void cubic_cc_on_pkt_sent(ngtcp2_cc * cc, ngtcp2_conn_stat * cstat, const ngtcp2_cc_pkt * pkt) {
  ngtcp2_cc_cubic * cubic = ((ngtcp2_cc_cubic *)(void *)((char *)(cc) - __builtin_offsetof(ngtcp2_cc_cubic, cc)));
  ngtcp2_cubic_vars * v = &cubic->current;
  ngtcp2_tstamp idle_start_ts;
  size_t i;
  if (cstat->bytes_in_flight || v->epoch_start == (18446744073709551615UL)) {
    return;
  }
  idle_start_ts = ngtcp2_max_unsigned_long_int((cubic->rst->delivered_ts), (v->epoch_start));
  for (i = NGTCP2_PKTNS_ID_INITIAL; i < NGTCP2_PKTNS_ID_MAX; ++i) {
    if (cstat->last_tx_pkt_ts[i] != (18446744073709551615UL)) {
      idle_start_ts = ngtcp2_max_unsigned_long_int((idle_start_ts), (cstat->last_tx_pkt_ts[i]));
    }
  }
  v->app_limited_start_ts = ngtcp2_min_unsigned_long_int((v->app_limited_start_ts), (idle_start_ts));
  cubic_cc_end_app_limited(v, pkt->sent_ts);
}

c_fn static int cubic_cc_on_loss_recovery_start(ngtcp2_cc * cc, ngtcp2_conn_stat * cstat, ngtcp2_tstamp sent_ts) {
  ngtcp2_cc_cubic * cubic = ((ngtcp2_cc_cubic *)(void *)((char *)(cc) - __builtin_offsetof(ngtcp2_cc_cubic, cc)));
  if (in_congestion_recovery(cstat, sent_ts)) {
    return 0;
  }
  cubic->undo.v = cubic->current;
  cubic->undo.cwnd = cstat->cwnd;
  cubic->undo.ssthresh = cstat->ssthresh;
  return 1;
}

c_fn void ngtcp2_cc_cubic_init(ngtcp2_cc_cubic * cubic, ngtcp2_log * log, ngtcp2_conn_stat * cstat, ngtcp2_rst * rst) {
  *cubic = (ngtcp2_cc_cubic){ {
    log, 0, 0, cubic_cc_on_loss_recovery_start, ngtcp2_cc_cubic_cc_congestion_event, ngtcp2_cc_cubic_cc_on_spurious_congestion, ngtcp2_cc_cubic_cc_on_persistent_congestion, 0,
    ngtcp2_cc_cubic_cc_on_ack_recv, cubic_cc_on_pkt_sent, ngtcp2_cc_cubic_cc_reset
  }, rst, { 0 }, { 0 }, { 0 }, 0 };
  cubic_cc_reset(cubic, cstat);
}

c_fn uint64_t ngtcp2_cbrt(uint64_t n) {
  size_t s;
  uint64_t y = 0;
  uint64_t b;
  for (s = 63; s > 0; s -= 3) {
    y <<= 1;
    b = 3 * y * (y + 1) + 1;
    if ((n >> s) >= b) {
      n -= b << s;
      y++;
    }
  }
  y <<= 1;
  b = 3 * y * (y + 1) + 1;
  if (n >= b) {
    y++;
  }
  return y;
}

c_fn static uint64_t cubic_cc_compute_w_cubic(ngtcp2_cc_cubic * cubic, const ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts) {
  ngtcp2_duration t = ts - cubic->current.epoch_start;
  uint64_t tx_m = (t << 10) / ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL)))))));
  int neg = tx_m < cubic->current.k_m;
  uint64_t time_delta_m;
  uint64_t delta;
  if (neg) {
    time_delta_m = cubic->current.k_m - tx_m;
  } else {
    time_delta_m = tx_m - cubic->current.k_m;
  }
  time_delta_m = ngtcp2_min_unsigned_long_int((time_delta_m), (3600 << 10));
  delta = ((((time_delta_m * time_delta_m) >> 10) * time_delta_m) >> 10) * cstat->max_tx_udp_payload_size * 4 / 10;
  delta >>= 10;
  if (neg) {
    if (cubic->current.w_max < delta) {
      return 0;
    }
    return cubic->current.w_max - delta;
  }
  return cubic->current.w_max + delta;
}

c_fn void ngtcp2_cc_cubic_cc_on_ack_recv(ngtcp2_cc * cc, ngtcp2_conn_stat * cstat, const ngtcp2_cc_ack * ack, ngtcp2_tstamp ts) {
  ngtcp2_cc_cubic * cubic = ((ngtcp2_cc_cubic *)(void *)((char *)(cc) - __builtin_offsetof(ngtcp2_cc_cubic, cc)));
  uint64_t w_cubic;
  uint64_t w_cubic_next;
  uint64_t target;
  uint64_t m;
  uint64_t bytes_acked;
  ngtcp2_duration rtt_thresh;
  int round_start;
  int is_app_limited = cubic->rst->rs.is_app_limited && !cubic->rst->is_cwnd_limited;
  uint64_t weight;
  if (ack->bytes_delivered == 0 || in_congestion_recovery(cstat, ack->latest_acked_pkt_sent_ts)) {
    return;
  }
  round_start = ack->pkt_delivered >= cubic->next_round_delivered;
  if (round_start) {
    cubic->next_round_delivered = cubic->rst->delivered;
    cubic->rst->is_cwnd_limited = 0;
  }
  if (cstat->cwnd < cstat->ssthresh) {
    if (!is_app_limited) {
      if (cubic->hs.css_round && cstat->ssthresh == (18446744073709551615UL)) {
        cstat->cwnd += ack->bytes_delivered / 4;
      } else {
        cstat->cwnd += ack->bytes_delivered;
      }
      set_pacing_rate(cstat);
      do {
        if ((!(cubic->cc.log)->log_write && !(cubic->cc.log)->log_printf) || !((cubic->cc.log)->events & (NGTCP2_LOG_EVENT_CCA))) {
          break;
        }
        do {
          size_t log_nwrite;
          do {
            char * fmt_destp = (char *)(((cubic->cc.log))->buf);
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
            (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((cubic->cc.log))), 8))));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((cubic->cc.log)))->scid)));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_CCA))))));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
            (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((ack->bytes_delivered)));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" bytes acked, slow start cwnd=")));
            (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((cstat->cwnd)));
            *fmt_destp = '\x00';
            *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((cubic->cc.log))->buf));
          } while (0);
          if (((cubic->cc.log))->log_write) {
            ((cubic->cc.log))->log_write(((cubic->cc.log))->user_data, ((cubic->cc.log))->buf, log_nwrite);
          } else {
            ((cubic->cc.log))->log_printf(((cubic->cc.log))->user_data, "%s", ((cubic->cc.log))->buf);
          }
        } while (0);
      } while (0);
    }
    if (cstat->ssthresh != (18446744073709551615UL)) {
      return;
    }
    if (round_start) {
      cubic->hs.last_round_min_rtt = cubic->hs.current_round_min_rtt;
      cubic->hs.current_round_min_rtt = (18446744073709551615UL);
      cubic->hs.rtt_sample_count = 0;
      if (cubic->hs.css_round) {
        ++cubic->hs.css_round;
      }
    }
    if (ack->rtt != (18446744073709551615UL)) {
      cubic->hs.current_round_min_rtt = ngtcp2_min_unsigned_long_int((cubic->hs.current_round_min_rtt), (ack->rtt));
      ++cubic->hs.rtt_sample_count;
    }
    if (cubic->hs.css_round) {
      if (cubic->hs.rtt_sample_count >= 8 && cubic->hs.current_round_min_rtt < cubic->hs.css_baseline_min_rtt) {
        cubic->hs.css_baseline_min_rtt = (18446744073709551615UL);
        cubic->hs.css_round = 0;
        return;
      }
      if (cubic->hs.css_round > 5) {
        do {
          if ((!((cubic->cc.log))->log_write && !((cubic->cc.log))->log_printf) || !(((cubic->cc.log))->events & ((NGTCP2_LOG_EVENT_CCA)))) {
            break;
          }
          do {
            size_t log_nwrite;
            do {
              char * fmt_destp = (char *)((((cubic->cc.log)))->buf);
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
              (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((((cubic->cc.log)))), 8))));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((((cubic->cc.log))))->scid)));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_CCA)))))));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("HyStart++ exit slow start"))));
              *fmt_destp = '\x00';
              *(&log_nwrite) = (size_t)(fmt_destp - (char *)((((cubic->cc.log)))->buf));
            } while (0);
            if ((((cubic->cc.log)))->log_write) {
              (((cubic->cc.log)))->log_write((((cubic->cc.log)))->user_data, (((cubic->cc.log)))->buf, log_nwrite);
            } else {
              (((cubic->cc.log)))->log_printf((((cubic->cc.log)))->user_data, "%s", (((cubic->cc.log)))->buf);
            }
          } while (0);
        } while (0);
        cubic->current.epoch_start = ts;
        cubic->current.w_max = cstat->cwnd;
        cstat->ssthresh = cstat->cwnd;
        cubic->current.cwnd_prior = cstat->cwnd;
        cubic->current.w_est = cstat->cwnd;
        set_pacing_rate(cstat);
      }
      return;
    }
    if (cubic->hs.rtt_sample_count >= 8 && cubic->hs.current_round_min_rtt != (18446744073709551615UL) && cubic->hs.last_round_min_rtt != (18446744073709551615UL)) {
      rtt_thresh = ngtcp2_max_unsigned_long_int(((4 * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))))), (ngtcp2_min_unsigned_long_int((cubic->hs.last_round_min_rtt / 8), ((16 * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))))))));
      if (cubic->hs.current_round_min_rtt >= cubic->hs.last_round_min_rtt + rtt_thresh) {
        cubic->hs.css_baseline_min_rtt = cubic->hs.current_round_min_rtt;
        cubic->hs.css_round = 1;
      }
    }
    return;
  }
  if (cubic->current.epoch_start == (18446744073709551615UL)) {
    cubic->current.epoch_start = ts;
    if (cubic->current.w_max == 0) {
      cubic->current.epoch_start = ts;
      cubic->current.w_max = cstat->cwnd;
      cubic->current.k_m = 0;
      if (cubic->current.cwnd_prior == 0) {
        cubic->current.cwnd_prior = cstat->cwnd;
      }
      cubic->current.w_est = cstat->cwnd;
    }
  }
  if (is_app_limited) {
    if (cubic->current.app_limited_start_ts == (18446744073709551615UL)) {
      cubic->current.app_limited_start_ts = ts;
    }
    return;
  }
  cubic_cc_end_app_limited(&cubic->current, ts);
  w_cubic = cubic_cc_compute_w_cubic(cubic, cstat, ts - cubic->current.app_limited_duration);
  w_cubic_next = cubic_cc_compute_w_cubic(cubic, cstat, ts - cubic->current.app_limited_duration + cstat->smoothed_rtt);
  if (w_cubic_next < cstat->cwnd) {
    target = cstat->cwnd;
  } else
    if (2 * w_cubic_next > 3 * cstat->cwnd) {
      target = cstat->cwnd * 3 / 2;
    } else {
      target = w_cubic_next;
    }
  weight = cubic->current.w_est < cubic->current.cwnd_prior ? 9 : 17;
  m = cubic->current.pending_est_bytes_acked + weight * ack->bytes_delivered * cstat->max_tx_udp_payload_size;
  cubic->current.pending_est_bytes_acked = m % (17 * cstat->cwnd);
  cubic->current.w_est += m / (17 * cstat->cwnd);
  if (cubic->current.w_est > w_cubic) {
    cstat->cwnd = ngtcp2_max_unsigned_long_int((cstat->cwnd), (cubic->current.w_est));
  } else {
    bytes_acked = (target - cstat->cwnd) * ack->bytes_delivered;
    m = (bytes_acked + cubic->current.pending_bytes_acked) / cstat->cwnd;
    cubic->current.pending_bytes_acked += bytes_acked;
    cubic->current.pending_bytes_acked -= m * cstat->cwnd;
    ((void)(sizeof(((cubic->current.pending_bytes_acked < cstat->cwnd) ? 1 : 0))), __c_stmt_expr({ if (cubic->current.pending_bytes_acked < cstat->cwnd) { } else __assert_fail("cubic->current.pending_bytes_acked < cstat->cwnd", __FILE__, 535, __PRETTY_FUNCTION__); }));
    cstat->cwnd += m;
  }
  set_pacing_rate(cstat);
  do {
    if ((!(cubic->cc.log)->log_write && !(cubic->cc.log)->log_printf) || !((cubic->cc.log)->events & (NGTCP2_LOG_EVENT_CCA))) {
      break;
    }
    do {
      size_t log_nwrite;
      do {
        char * fmt_destp = (char *)(((cubic->cc.log))->buf);
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
        (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((cubic->cc.log))), 8))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((cubic->cc.log)))->scid)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_CCA))))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((ack->bytes_delivered)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" bytes acked, cubic-ca cwnd=")));
        (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((cstat->cwnd)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" k_m=")));
        (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((cubic->current.k_m)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" target=")));
        (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((target)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" w_est=")));
        (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((cubic->current.w_est)));
        *fmt_destp = '\x00';
        *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((cubic->cc.log))->buf));
      } while (0);
      if (((cubic->cc.log))->log_write) {
        ((cubic->cc.log))->log_write(((cubic->cc.log))->user_data, ((cubic->cc.log))->buf, log_nwrite);
      } else {
        ((cubic->cc.log))->log_printf(((cubic->cc.log))->user_data, "%s", ((cubic->cc.log))->buf);
      }
    } while (0);
  } while (0);
}

c_fn static uint64_t compute_k_radicand(uint64_t cwnd_delta, size_t max_udp_payload_size) {
  const uint64_t scale = 5ULL << 29;
  uint64_t q = cwnd_delta / max_udp_payload_size;
  uint64_t r = cwnd_delta % max_udp_payload_size;
  return q * scale + r * scale / max_udp_payload_size;
}

c_fn void ngtcp2_cc_cubic_cc_congestion_event(ngtcp2_cc * cc, ngtcp2_conn_stat * cstat, ngtcp2_tstamp sent_ts, const ngtcp2_cc_ack * ack, ngtcp2_tstamp ts) {
  ngtcp2_cc_cubic * cubic = ((ngtcp2_cc_cubic *)(void *)((char *)(cc) - __builtin_offsetof(ngtcp2_cc_cubic, cc)));
  uint64_t flight_size;
  uint64_t cwnd_delta;
  if (in_congestion_recovery(cstat, sent_ts)) {
    return;
  }
  cstat->congestion_recovery_start_ts = ts;
  cubic->current.epoch_start = (18446744073709551615UL);
  cubic->current.app_limited_start_ts = (18446744073709551615UL);
  cubic->current.app_limited_duration = 0;
  cubic->current.pending_bytes_acked = 0;
  cubic->current.pending_est_bytes_acked = 0;
  if (cstat->cwnd < cubic->current.w_max) {
    cubic->current.w_max = cstat->cwnd * 17 / 20;
  } else {
    cubic->current.w_max = cstat->cwnd;
  }
  cubic->current.w_max = ngtcp2_max_unsigned_long_int((cubic->current.w_max), (2 * cstat->max_tx_udp_payload_size));
  cstat->ssthresh = cstat->cwnd * 7 / 10;
  if (cubic->rst->rs.delivered * 2 < cstat->cwnd) {
    flight_size = cstat->bytes_in_flight + ack->bytes_lost;
    cstat->ssthresh = ngtcp2_min_unsigned_long_int((cstat->ssthresh), (ngtcp2_max_unsigned_long_int((cubic->rst->rs.delivered), (flight_size))));
  }
  cstat->ssthresh = ngtcp2_max_unsigned_long_int((cstat->ssthresh), (2 * cstat->max_tx_udp_payload_size));
  cubic->current.cwnd_prior = cstat->cwnd;
  cstat->cwnd = cstat->ssthresh;
  cubic->current.w_est = cstat->cwnd;
  ((void)(sizeof(((cubic->current.w_max >= cstat->cwnd) ? 1 : 0))), __c_stmt_expr({ if (cubic->current.w_max >= cstat->cwnd) { } else __assert_fail("cubic->current.w_max >= cstat->cwnd", __FILE__, 602, __PRETTY_FUNCTION__); }));
  cwnd_delta = cubic->current.w_max - cstat->cwnd;
  cubic->current.k_m = ngtcp2_cbrt(compute_k_radicand(cwnd_delta, cstat->max_tx_udp_payload_size));
  set_pacing_rate(cstat);
  do {
    if ((!(cubic->cc.log)->log_write && !(cubic->cc.log)->log_printf) || !((cubic->cc.log)->events & (NGTCP2_LOG_EVENT_CCA))) {
      break;
    }
    do {
      size_t log_nwrite;
      do {
        char * fmt_destp = (char *)(((cubic->cc.log))->buf);
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
        (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((cubic->cc.log))), 8))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((cubic->cc.log)))->scid)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_CCA))))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("reduce cwnd because of packet loss cwnd=")));
        (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((cstat->cwnd)));
        *fmt_destp = '\x00';
        *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((cubic->cc.log))->buf));
      } while (0);
      if (((cubic->cc.log))->log_write) {
        ((cubic->cc.log))->log_write(((cubic->cc.log))->user_data, ((cubic->cc.log))->buf, log_nwrite);
      } else {
        ((cubic->cc.log))->log_printf(((cubic->cc.log))->user_data, "%s", ((cubic->cc.log))->buf);
      }
    } while (0);
  } while (0);
}

c_fn void ngtcp2_cc_cubic_cc_on_spurious_congestion(ngtcp2_cc * cc, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts) {
  ngtcp2_cc_cubic * cubic = ((ngtcp2_cc_cubic *)(void *)((char *)(cc) - __builtin_offsetof(ngtcp2_cc_cubic, cc)));
  (void)ts;
  cstat->congestion_recovery_start_ts = (18446744073709551615UL);
  if (cstat->cwnd < cubic->undo.cwnd) {
    cubic->current = cubic->undo.v;
    cstat->cwnd = cubic->undo.cwnd;
    cstat->ssthresh = cubic->undo.ssthresh;
    set_pacing_rate(cstat);
    do {
      if ((!(cubic->cc.log)->log_write && !(cubic->cc.log)->log_printf) || !((cubic->cc.log)->events & (NGTCP2_LOG_EVENT_CCA))) {
        break;
      }
      do {
        size_t log_nwrite;
        do {
          char * fmt_destp = (char *)(((cubic->cc.log))->buf);
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
          (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((cubic->cc.log))), 8))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((cubic->cc.log)))->scid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_CCA))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("spurious congestion is detected and congestion state is restored cwnd=")));
          (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((cstat->cwnd)));
          *fmt_destp = '\x00';
          *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((cubic->cc.log))->buf));
        } while (0);
        if (((cubic->cc.log))->log_write) {
          ((cubic->cc.log))->log_write(((cubic->cc.log))->user_data, ((cubic->cc.log))->buf, log_nwrite);
        } else {
          ((cubic->cc.log))->log_printf(((cubic->cc.log))->user_data, "%s", ((cubic->cc.log))->buf);
        }
      } while (0);
    } while (0);
  }
  cubic_vars_reset(&cubic->undo.v);
  cubic->undo.cwnd = 0;
  cubic->undo.ssthresh = 0;
}

c_fn void ngtcp2_cc_cubic_cc_on_persistent_congestion(ngtcp2_cc * cc, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts) {
  ngtcp2_cc_cubic * cubic = ((ngtcp2_cc_cubic *)(void *)((char *)(cc) - __builtin_offsetof(ngtcp2_cc_cubic, cc)));
  uint64_t cwnd_prior = cubic->current.cwnd_prior;
  (void)ts;
  cubic_cc_reset(cubic, cstat);
  cubic->current.cwnd_prior = cwnd_prior;
  cstat->cwnd = 2 * cstat->max_tx_udp_payload_size;
  cstat->congestion_recovery_start_ts = (18446744073709551615UL);
  set_pacing_rate(cstat);
}

c_fn void ngtcp2_cc_cubic_cc_reset(ngtcp2_cc * cc, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts) {
  ngtcp2_cc_cubic * cubic = ((ngtcp2_cc_cubic *)(void *)((char *)(cc) - __builtin_offsetof(ngtcp2_cc_cubic, cc)));
  (void)ts;
  cubic_cc_reset(cubic, cstat);
}

c_tu_end sourceTU

end Ngtcp2.Cc
