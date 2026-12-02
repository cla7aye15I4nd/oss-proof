import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Bbr

open C99

c_tu_begin sourceTU "lib/ngtcp2_bbr.c"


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

c_struct ngtcp2_wf_sample {
  uint64_t value;
  uint64_t ts;
};

c_typedef struct ngtcp2_wf_sample ngtcp2_wf_sample;

c_struct ngtcp2_wf {
  uint64_t win;
  ngtcp2_wf_sample samples[3];
};

c_typedef struct ngtcp2_wf ngtcp2_wf;

c_proto void ngtcp2_wf_init(ngtcp2_wf * wf, uint64_t win);

c_proto void ngtcp2_wf_update(ngtcp2_wf * wf, uint64_t value, uint64_t ts);

c_proto uint64_t ngtcp2_wf_get_best(const ngtcp2_wf * wf);

c_fwd struct ngtcp2_pcg32;

c_typedef struct ngtcp2_pcg32 ngtcp2_pcg32;

c_enum ngtcp2_bbr_state {
  NGTCP2_BBR_STATE_NONE,
  NGTCP2_BBR_STATE_STARTUP,
  NGTCP2_BBR_STATE_DRAIN,
  NGTCP2_BBR_STATE_PROBE_BW_DOWN,
  NGTCP2_BBR_STATE_PROBE_BW_CRUISE,
  NGTCP2_BBR_STATE_PROBE_BW_REFILL,
  NGTCP2_BBR_STATE_PROBE_BW_UP,
  NGTCP2_BBR_STATE_PROBE_RTT
};

c_typedef enum ngtcp2_bbr_state ngtcp2_bbr_state;

c_struct ngtcp2_cc_bbr {
  ngtcp2_cc cc;
  uint64_t initial_cwnd;
  ngtcp2_rst * rst;
  ngtcp2_pcg32 * pcg;
  ngtcp2_wf max_bw_filter;
  ngtcp2_wf extra_acked_filter;
  ngtcp2_duration min_rtt;
  ngtcp2_tstamp min_rtt_stamp;
  int min_rtt_expired;
  ngtcp2_tstamp probe_rtt_done_stamp;
  int probe_rtt_round_done;
  uint64_t probe_rtt_cwnd;
  int idle_restart;
  uint64_t prior_cwnd;
  ngtcp2_tstamp extra_acked_interval_start;
  uint64_t extra_acked_delivered;
  int is_bw_probe_stopping;
  int check_probe_loss;
  int is_loss_in_round;
  uint64_t bw_latest;
  uint64_t inflight_latest;
  uint64_t bw_shortterm;
  uint64_t inflight_shortterm;
  ngtcp2_tstamp ecn_recovery_start_ts;
  uint64_t next_round_delivered;
  uint64_t round_count;
  int round_start;
  uint64_t full_bw;
  size_t full_bw_count;
  int full_bw_reached;
  int full_bw_now;
  uint64_t pacing_gain_h;
  ngtcp2_bbr_state state;
  uint64_t cwnd_gain_h;
  ngtcp2_bbr_state undo_state;
  uint64_t undo_bw_shortterm;
  uint64_t undo_inflight_shortterm;
  uint64_t undo_inflight_longterm;
  uint64_t loss_round_delivered;
  uint64_t rounds_since_probe_up;
  uint64_t max_bw;
  uint64_t bw;
  uint64_t cycle_count;
  uint64_t extra_acked;
  uint64_t bytes_lost_in_round;
  size_t loss_events_in_round;
  uint64_t offload_budget;
  uint64_t probe_up_acked_per_inc;
  ngtcp2_tstamp cycle_stamp;
  ngtcp2_duration bw_probe_wait;
  size_t bw_probe_up_rounds;
  uint64_t bw_probe_up_acked;
  uint64_t inflight_longterm;
  uint64_t round_count_at_recovery;
  uint64_t max_inflight;
  uint64_t bdp;
  uint64_t drain_start_round;
  int loss_round_start;
  int probe_rtt_expired;
  int in_loss_recovery;
  int prev_probe_too_high;
  int prev_probe_precautionary;
};

c_typedef struct ngtcp2_cc_bbr ngtcp2_cc_bbr;

c_proto void ngtcp2_cc_bbr_init(ngtcp2_cc_bbr * bbr, ngtcp2_log * log, ngtcp2_conn_stat * cstat, ngtcp2_rst * rst, ngtcp2_tstamp initial_ts, ngtcp2_pcg32 * pcg);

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

c_struct ngtcp2_pcg32 {
  uint64_t state;
};

c_proto uint32_t ngtcp2_pcg32_rand_n(ngtcp2_pcg32 * pcg, uint32_t n);

c_fn static inline int ngtcp2_tstamp_elapsed(ngtcp2_tstamp base, ngtcp2_duration d, ngtcp2_tstamp ts) {
  return base != (18446744073709551615UL) && base < (18446744073709551615UL) - d && base + d <= ts;
}

c_fn static inline int ngtcp2_tstamp_not_elapsed(ngtcp2_tstamp base, ngtcp2_duration d, ngtcp2_tstamp ts) {
  return base != (18446744073709551615UL) && (base >= (18446744073709551615UL) - d || base + d > ts);
}

c_proto static void bbr_on_init(ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat, ngtcp2_tstamp initial_ts);

c_proto static void bbr_on_transmit(ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts);

c_proto static void bbr_reset_congestion_signals(ngtcp2_cc_bbr * bbr);

c_proto static void bbr_reset_shortterm_model(ngtcp2_cc_bbr * bbr);

c_proto static void bbr_init_round_counting(ngtcp2_cc_bbr * bbr);

c_proto static void bbr_reset_full_bw(ngtcp2_cc_bbr * bbr);

c_proto static void bbr_init_pacing_rate(const ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat);

c_proto static void bbr_set_pacing_rate_with_gain(const ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat, uint64_t pacing_gain_h);

c_proto static void bbr_set_pacing_rate(const ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat);

c_proto static void bbr_enter_startup(ngtcp2_cc_bbr * bbr);

c_proto static void bbr_check_startup_done(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat, const ngtcp2_cc_ack * ack);

c_proto static void bbr_update_on_ack(ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat, const ngtcp2_cc_ack * ack, ngtcp2_tstamp ts);

c_proto static void bbr_update_model_and_state(ngtcp2_cc_bbr * cc, ngtcp2_conn_stat * cstat, const ngtcp2_cc_ack * ack, ngtcp2_tstamp ts);

c_proto static void bbr_update_control_parameters(ngtcp2_cc_bbr * cc, ngtcp2_conn_stat * cstat, const ngtcp2_cc_ack * ack);

c_proto static void bbr_update_latest_delivery_signals(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat);

c_proto static void bbr_advance_latest_delivery_signals(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat);

c_proto static void bbr_update_congestion_signals(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat, const ngtcp2_cc_ack * ack);

c_proto static void bbr_adapt_lower_bounds_from_congestion(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat);

c_proto static void bbr_init_lower_bounds(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat);

c_proto static void bbr_loss_lower_bounds(ngtcp2_cc_bbr * bbr);

c_proto static void bbr_bound_bw_for_model(ngtcp2_cc_bbr * bbr);

c_proto static void bbr_update_max_bw(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat, const ngtcp2_cc_ack * ack);

c_proto static void bbr_update_round(ngtcp2_cc_bbr * bbr, const ngtcp2_cc_ack * ack);

c_proto static void bbr_start_round(ngtcp2_cc_bbr * bbr);

c_proto static int bbr_is_in_probe_bw_state(const ngtcp2_cc_bbr * bbr);

c_proto static int bbr_is_probing_bw(const ngtcp2_cc_bbr * bbr);

c_proto static void bbr_update_ack_aggregation(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat, const ngtcp2_cc_ack * ack, ngtcp2_tstamp ts);

c_proto static void bbr_enter_drain(ngtcp2_cc_bbr * bbr);

c_proto static void bbr_check_drain_done(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts);

c_proto static void bbr_enter_probe_bw(ngtcp2_cc_bbr * bbr, ngtcp2_tstamp ts);

c_proto static void bbr_start_probe_bw_down(ngtcp2_cc_bbr * bbr, ngtcp2_tstamp ts);

c_proto static void bbr_start_probe_bw_cruise(ngtcp2_cc_bbr * bbr);

c_proto static void bbr_start_probe_bw_refill(ngtcp2_cc_bbr * bbr);

c_proto static void bbr_start_probe_bw_up(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat);

c_proto static void bbr_update_probe_bw_cycle_phase(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat, const ngtcp2_cc_ack * ack, ngtcp2_tstamp ts);

c_proto static int bbr_is_time_to_cruise(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat);

c_proto static int bbr_is_time_to_go_down(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat);

c_proto static int bbr_has_elapsed_in_phase(const ngtcp2_cc_bbr * bbr, ngtcp2_duration interval, ngtcp2_tstamp ts);

c_proto static uint64_t bbr_inflight_with_headroom(const ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat);

c_proto static void bbr_raise_inflight_longterm_slope(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat);

c_proto static void bbr_probe_inflight_longterm_upward(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat, const ngtcp2_cc_ack * ack);

c_proto static int bbr_adapt_longterm_model(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat, const ngtcp2_cc_ack * ack);

c_proto static int bbr_is_time_to_probe_bw(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts);

c_proto static void bbr_pick_probe_wait(ngtcp2_cc_bbr * bbr);

c_proto static int bbr_is_reno_coexistence_probe_time(const ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat);

c_proto static uint64_t bbr_target_inflight(const ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat);

c_proto static int bbr_is_inflight_too_high(const ngtcp2_cc_bbr * bbr, const ngtcp2_rs * rs);

c_proto static void bbr_handle_inflight_too_high(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat, const ngtcp2_rs * rs, ngtcp2_tstamp ts);

c_proto static void bbr_note_loss(ngtcp2_cc_bbr * bbr);

c_proto static void bbr_save_state_upon_loss(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat);

c_proto static void bbr_handle_spurious_loss_detection(ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat);

c_proto static void bbr_handle_lost_packet(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat, const ngtcp2_cc_pkt * pkt, ngtcp2_tstamp ts);

c_proto static uint64_t bbr_inflight_at_loss(const ngtcp2_cc_bbr * bbr, const ngtcp2_cc_pkt * pkt, const ngtcp2_rs * rs);

c_proto static void bbr_update_min_rtt(ngtcp2_cc_bbr * bbr, const ngtcp2_cc_ack * ack, ngtcp2_tstamp ts);

c_proto static void bbr_check_probe_rtt(ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts);

c_proto static void bbr_enter_probe_rtt(ngtcp2_cc_bbr * bbr);

c_proto static void bbr_handle_probe_rtt(ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts);

c_proto static void bbr_check_probe_rtt_done(ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts);

c_proto static void bbr_mark_connection_app_limited(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat);

c_proto static void bbr_exit_probe_rtt(ngtcp2_cc_bbr * bbr, ngtcp2_tstamp ts);

c_proto static void bbr_handle_restart_from_idle(ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts);

c_proto static uint64_t bbr_bdp_multiple(ngtcp2_cc_bbr * bbr, uint64_t gain_h);

c_proto static uint64_t bbr_quantization_budget(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat, uint64_t inflight);

c_proto static uint64_t bbr_inflight(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat, uint64_t gain_h);

c_proto static void bbr_update_max_inflight(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat);

c_proto static void bbr_update_offload_budget(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat);

c_proto static uint64_t min_pipe_cwnd(size_t max_udp_payload_size);

c_proto static void bbr_advance_max_bw_filter(ngtcp2_cc_bbr * bbr);

c_proto static void bbr_save_cwnd(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat);

c_proto static void bbr_restore_cwnd(const ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat);

c_proto static uint64_t bbr_probe_rtt_cwnd(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat);

c_proto static void bbr_bound_cwnd_for_probe_rtt(ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat);

c_proto static void bbr_set_cwnd(ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat, const ngtcp2_cc_ack * ack);

c_proto static void bbr_bound_cwnd_for_model(const ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat);

c_proto static void bbr_set_send_quantum(const ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat);

c_proto static int in_congestion_recovery(const ngtcp2_conn_stat * cstat, ngtcp2_tstamp sent_time);

c_proto static void bbr_handle_recovery(ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat, const ngtcp2_cc_ack * ack);

c_fn static void bbr_on_init(ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat, ngtcp2_tstamp initial_ts) {
  ngtcp2_wf_init(&bbr->max_bw_filter, 2 - 1);
  ngtcp2_wf_init(&bbr->extra_acked_filter, 10 - 1);
  bbr->min_rtt = cstat->first_rtt_sample_ts == (18446744073709551615UL) ? (18446744073709551615UL) : cstat->smoothed_rtt;
  bbr->min_rtt_stamp = initial_ts;
  bbr->min_rtt_expired = 0;
  bbr->probe_rtt_done_stamp = (18446744073709551615UL);
  bbr->probe_rtt_round_done = 0;
  bbr->probe_rtt_cwnd = (18446744073709551615UL);
  bbr->prior_cwnd = 0;
  bbr->idle_restart = 0;
  bbr->extra_acked_interval_start = initial_ts;
  bbr->extra_acked_delivered = 0;
  bbr->full_bw_reached = 0;
  bbr_reset_congestion_signals(bbr);
  bbr_reset_shortterm_model(bbr);
  bbr_init_round_counting(bbr);
  bbr_reset_full_bw(bbr);
  bbr_init_pacing_rate(bbr, cstat);
  bbr_enter_startup(bbr);
  cstat->send_quantum = cstat->max_tx_udp_payload_size * 10;
  bbr->loss_round_start = 0;
  bbr->loss_round_delivered = (18446744073709551615UL);
  bbr->rounds_since_probe_up = 0;
  bbr->max_bw = 0;
  bbr->bw = 0;
  bbr->cycle_count = 0;
  bbr->extra_acked = 0;
  bbr->bytes_lost_in_round = 0;
  bbr->loss_events_in_round = 0;
  bbr->offload_budget = 0;
  bbr->probe_up_acked_per_inc = (18446744073709551615UL);
  bbr->cycle_stamp = (18446744073709551615UL);
  bbr->bw_probe_wait = 0;
  bbr->check_probe_loss = 0;
  bbr->bw_probe_up_rounds = 0;
  bbr->bw_probe_up_acked = 0;
  bbr->prev_probe_too_high = 0;
  bbr->prev_probe_precautionary = 0;
  bbr->is_bw_probe_stopping = 0;
  bbr->inflight_longterm = (18446744073709551615UL);
  bbr->probe_rtt_expired = 0;
  bbr->in_loss_recovery = 0;
  bbr->round_count_at_recovery = (18446744073709551615UL);
  bbr->ecn_recovery_start_ts = (18446744073709551615UL);
  bbr->max_inflight = 0;
  bbr->bdp = 0;
  bbr->drain_start_round = 0;
  bbr->undo_state = NGTCP2_BBR_STATE_NONE;
  bbr->undo_bw_shortterm = 0;
  bbr->undo_inflight_shortterm = 0;
  bbr->undo_inflight_longterm = 0;
}

c_fn static void bbr_reset_congestion_signals(ngtcp2_cc_bbr * bbr) {
  bbr->is_loss_in_round = 0;
  bbr->loss_events_in_round = 0;
  bbr->bw_latest = 0;
  bbr->inflight_latest = 0;
}

c_fn static void bbr_reset_shortterm_model(ngtcp2_cc_bbr * bbr) {
  bbr->bw_shortterm = (18446744073709551615UL);
  bbr->inflight_shortterm = (18446744073709551615UL);
}

c_fn static void bbr_init_round_counting(ngtcp2_cc_bbr * bbr) {
  bbr->next_round_delivered = 0;
  bbr->round_start = 0;
  bbr->round_count = 0;
}

c_fn static void bbr_reset_full_bw(ngtcp2_cc_bbr * bbr) {
  bbr->full_bw = 0;
  bbr->full_bw_count = 0;
  bbr->full_bw_now = 0;
}

c_fn static void bbr_check_full_bw_reached(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat) {
  if (bbr->full_bw_now || !bbr->round_start || bbr->rst->rs.is_app_limited) {
    return;
  }
  if (cstat->delivery_rate_sec * 100 >= bbr->full_bw * 125) {
    bbr_reset_full_bw(bbr);
    bbr->full_bw = cstat->delivery_rate_sec;
    return;
  }
  ++bbr->full_bw_count;
  bbr->full_bw_now = bbr->full_bw_count >= 3;
  if (!bbr->full_bw_now) {
    return;
  }
  bbr->full_bw_reached = 1;
  do {
    if ((!(bbr->cc.log)->log_write && !(bbr->cc.log)->log_printf) || !((bbr->cc.log)->events & (NGTCP2_LOG_EVENT_CCA))) {
      break;
    }
    do {
      size_t log_nwrite;
      do {
        char * fmt_destp = (char *)(((bbr->cc.log))->buf);
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
        (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((bbr->cc.log))), 8))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((bbr->cc.log)))->scid)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_CCA))))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("bbr reached full bandwidth, full_bw=")));
        (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((bbr->full_bw)));
        *fmt_destp = '\x00';
        *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((bbr->cc.log))->buf));
      } while (0);
      if (((bbr->cc.log))->log_write) {
        ((bbr->cc.log))->log_write(((bbr->cc.log))->user_data, ((bbr->cc.log))->buf, log_nwrite);
      } else {
        ((bbr->cc.log))->log_printf(((bbr->cc.log))->user_data, "%s", ((bbr->cc.log))->buf);
      }
    } while (0);
  } while (0);
}

c_fn static void bbr_check_startup_high_loss(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat, const ngtcp2_cc_ack * ack) {
  if (bbr->full_bw_reached || !bbr->loss_round_start || !bbr->in_loss_recovery || ack->latest_acked_pkt_sent_ts == (18446744073709551615UL) || ack->latest_acked_pkt_sent_ts <= cstat->congestion_recovery_start_ts) {
    return;
  }
  if (bbr->loss_events_in_round < 6) {
    return;
  }
  if (!bbr_is_inflight_too_high(bbr, &bbr->rst->rs)) {
    return;
  }
  bbr->undo_state = NGTCP2_BBR_STATE_STARTUP;
  bbr->full_bw_reached = 1;
  bbr->inflight_longterm = ngtcp2_max_unsigned_long_int((bbr->bdp), (bbr->inflight_latest));
}

c_fn static void bbr_init_pacing_rate(const ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat) {
  cstat->pacing_interval_m = ngtcp2_max_unsigned_long_int((((cstat->first_rtt_sample_ts == (18446744073709551615UL) ? ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))) : cstat->smoothed_rtt) << 10) * 100 / 277 / bbr->initial_cwnd), (1));
}

c_fn static void bbr_set_pacing_rate_with_gain(const ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat, uint64_t pacing_gain_h) {
  uint64_t interval_m;
  if (bbr->bw == 0) {
    return;
  }
  interval_m = (((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))))) << 10) * 100 * 100 / pacing_gain_h / bbr->bw / (100 - 1);
  interval_m = ngtcp2_max_unsigned_long_int((interval_m), (1));
  if (bbr->full_bw_reached || interval_m < cstat->pacing_interval_m) {
    cstat->pacing_interval_m = interval_m;
  }
}

c_fn static void bbr_set_pacing_rate(const ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat) {
  bbr_set_pacing_rate_with_gain(bbr, cstat, bbr->pacing_gain_h);
}

c_fn static void bbr_enter_startup(ngtcp2_cc_bbr * bbr) {
  do {
    if ((!((bbr->cc.log))->log_write && !((bbr->cc.log))->log_printf) || !(((bbr->cc.log))->events & ((NGTCP2_LOG_EVENT_CCA)))) {
      break;
    }
    do {
      size_t log_nwrite;
      do {
        char * fmt_destp = (char *)((((bbr->cc.log)))->buf);
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
        (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((((bbr->cc.log)))), 8))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((((bbr->cc.log))))->scid)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_CCA)))))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("bbr enter Startup"))));
        *fmt_destp = '\x00';
        *(&log_nwrite) = (size_t)(fmt_destp - (char *)((((bbr->cc.log)))->buf));
      } while (0);
      if ((((bbr->cc.log)))->log_write) {
        (((bbr->cc.log)))->log_write((((bbr->cc.log)))->user_data, (((bbr->cc.log)))->buf, log_nwrite);
      } else {
        (((bbr->cc.log)))->log_printf((((bbr->cc.log)))->user_data, "%s", (((bbr->cc.log)))->buf);
      }
    } while (0);
  } while (0);
  bbr->state = NGTCP2_BBR_STATE_STARTUP;
  bbr->pacing_gain_h = 277;
  bbr->cwnd_gain_h = 200;
}

c_fn static void bbr_check_startup_done(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat, const ngtcp2_cc_ack * ack) {
  bbr_check_startup_high_loss(bbr, cstat, ack);
  if (bbr->state == NGTCP2_BBR_STATE_STARTUP && bbr->full_bw_reached) {
    bbr_enter_drain(bbr);
  }
}

c_fn static void bbr_on_transmit(ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts) {
  bbr_handle_restart_from_idle(bbr, cstat, ts);
}

c_fn static void bbr_handle_ecn(ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat, const ngtcp2_cc_ack * ack, uint64_t prior_cwnd, ngtcp2_tstamp ts) {
  ngtcp2_tstamp start_ts = bbr->ecn_recovery_start_ts;
  ngtcp2_tstamp sent_ts = ack->largest_pkt_sent_ts;
  uint64_t cap;
  if (start_ts != (18446744073709551615UL) && (sent_ts == (18446744073709551615UL) ? !ngtcp2_tstamp_elapsed(start_ts, ngtcp2_max_unsigned_long_int((cstat->smoothed_rtt), (((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))))), ts) : sent_ts <= start_ts)) {
    return;
  }
  bbr->ecn_recovery_start_ts = ts;
  cap = ngtcp2_max_unsigned_long_int((prior_cwnd * 7 / 10), (min_pipe_cwnd(cstat->max_tx_udp_payload_size)));
  bbr->inflight_shortterm = ngtcp2_min_unsigned_long_int((bbr->inflight_shortterm), (cap));
  if (!ack->bytes_delivered) {
    bbr_bound_cwnd_for_model(bbr, cstat);
  }
}

c_fn static void bbr_update_on_ack(ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat, const ngtcp2_cc_ack * ack, ngtcp2_tstamp ts) {
  uint64_t prior_cwnd = cstat->cwnd;
  if (ack->bytes_delivered) {
    bbr_update_model_and_state(bbr, cstat, ack, ts);
  }
  bbr_handle_recovery(bbr, cstat, ack);
  if (ack->ecn_ce) {
    bbr_handle_ecn(bbr, cstat, ack, prior_cwnd, ts);
  }
  if (ack->bytes_delivered) {
    bbr_update_control_parameters(bbr, cstat, ack);
  }
}

c_fn static void bbr_update_model_and_state(ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat, const ngtcp2_cc_ack * ack, ngtcp2_tstamp ts) {
  bbr_update_latest_delivery_signals(bbr, cstat);
  bbr_update_congestion_signals(bbr, cstat, ack);
  bbr_update_ack_aggregation(bbr, cstat, ack, ts);
  bbr_check_full_bw_reached(bbr, cstat);
  bbr_check_startup_done(bbr, cstat, ack);
  bbr_check_drain_done(bbr, cstat, ts);
  bbr_update_probe_bw_cycle_phase(bbr, cstat, ack, ts);
  if (bbr->round_start) {
    bbr->rst->is_cwnd_limited = 0;
  }
  bbr_update_min_rtt(bbr, ack, ts);
  bbr_check_probe_rtt(bbr, cstat, ts);
  bbr_advance_latest_delivery_signals(bbr, cstat);
  bbr_bound_bw_for_model(bbr);
}

c_fn static void bbr_update_control_parameters(ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat, const ngtcp2_cc_ack * ack) {
  bbr_set_pacing_rate(bbr, cstat);
  bbr_set_send_quantum(bbr, cstat);
  bbr_set_cwnd(bbr, cstat, ack);
}

c_fn static void bbr_update_latest_delivery_signals(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat) {
  bbr->loss_round_start = 0;
  bbr->bw_latest = ngtcp2_max_unsigned_long_int((bbr->bw_latest), (cstat->delivery_rate_sec));
  bbr->inflight_latest = ngtcp2_max_unsigned_long_int((bbr->inflight_latest), (bbr->rst->rs.delivered));
  if (bbr->rst->rs.prior_delivered >= bbr->loss_round_delivered) {
    bbr->loss_round_delivered = bbr->rst->delivered;
    bbr->loss_round_start = 1;
  }
}

c_fn static void bbr_advance_latest_delivery_signals(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat) {
  if (bbr->loss_round_start) {
    bbr->bw_latest = cstat->delivery_rate_sec;
    bbr->inflight_latest = bbr->rst->rs.delivered;
    bbr->loss_events_in_round = 0;
  }
}

c_fn static void bbr_update_congestion_signals(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat, const ngtcp2_cc_ack * ack) {
  bbr_update_max_bw(bbr, cstat, ack);
  if (ack->bytes_lost) {
    bbr->bytes_lost_in_round += ack->bytes_lost;
  }
  if (!bbr->loss_round_start) {
    return;
  }
  bbr_adapt_lower_bounds_from_congestion(bbr, cstat);
  bbr->is_loss_in_round = 0;
}

c_fn static void bbr_adapt_lower_bounds_from_congestion(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat) {
  if (bbr_is_probing_bw(bbr)) {
    return;
  }
  if (bbr->is_loss_in_round) {
    bbr_init_lower_bounds(bbr, cstat);
    bbr_loss_lower_bounds(bbr);
  }
}

c_fn static void bbr_init_lower_bounds(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat) {
  if (bbr->bw_shortterm == (18446744073709551615UL)) {
    bbr->bw_shortterm = bbr->max_bw;
  }
  if (bbr->inflight_shortterm == (18446744073709551615UL)) {
    bbr->inflight_shortterm = cstat->cwnd;
  }
}

c_fn static void bbr_loss_lower_bounds(ngtcp2_cc_bbr * bbr) {
  bbr->bw_shortterm = ngtcp2_max_unsigned_long_int((bbr->bw_latest), (bbr->bw_shortterm * 7 / 10));
  bbr->inflight_shortterm = ngtcp2_max_unsigned_long_int((bbr->inflight_latest), (bbr->inflight_shortterm * 7 / 10));
}

c_fn static void bbr_bound_bw_for_model(ngtcp2_cc_bbr * bbr) {
  bbr->bw = ngtcp2_min_unsigned_long_int((bbr->max_bw), (bbr->bw_shortterm));
}

c_fn static void bbr_update_max_bw(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat, const ngtcp2_cc_ack * ack) {
  bbr_update_round(bbr, ack);
  if (cstat->delivery_rate_sec && (cstat->delivery_rate_sec >= bbr->max_bw || !bbr->rst->rs.is_app_limited)) {
    ngtcp2_wf_update(&bbr->max_bw_filter, cstat->delivery_rate_sec, bbr->cycle_count);
    bbr->max_bw = ngtcp2_wf_get_best(&bbr->max_bw_filter);
  }
}

c_fn static void bbr_update_round(ngtcp2_cc_bbr * bbr, const ngtcp2_cc_ack * ack) {
  if (ack->pkt_delivered >= bbr->next_round_delivered) {
    bbr_start_round(bbr);
    ++bbr->round_count;
    ++bbr->rounds_since_probe_up;
    bbr->round_start = 1;
    bbr->bytes_lost_in_round = 0;
    return;
  }
  bbr->round_start = 0;
}

c_fn static void bbr_start_round(ngtcp2_cc_bbr * bbr) {
  bbr->next_round_delivered = bbr->rst->delivered;
}

c_fn static int bbr_is_in_probe_bw_state(const ngtcp2_cc_bbr * bbr) {
  switch (bbr->state) {
  case NGTCP2_BBR_STATE_PROBE_BW_DOWN:
  case NGTCP2_BBR_STATE_PROBE_BW_CRUISE:
  case NGTCP2_BBR_STATE_PROBE_BW_REFILL:
  case NGTCP2_BBR_STATE_PROBE_BW_UP:
    return 1;
  default:
    return 0;
  }
}

c_fn static int bbr_is_probing_bw(const ngtcp2_cc_bbr * bbr) {
  switch (bbr->state) {
  case NGTCP2_BBR_STATE_STARTUP:
  case NGTCP2_BBR_STATE_PROBE_BW_REFILL:
  case NGTCP2_BBR_STATE_PROBE_BW_UP:
    return 1;
  default:
    return 0;
  }
}

c_fn static uint64_t bbr_expected_delivered(uint64_t bw, ngtcp2_duration interval, uint64_t limit) {
  const uint64_t scale = ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL)))))));
  uint64_t whole;
  uint64_t remainder;
  uint64_t fraction;
  if (bw == 0 || interval <= (18446744073709551615UL) / bw) {
    return ngtcp2_min_unsigned_long_int((bw * interval / scale), (limit));
  }
  whole = bw / scale;
  if (whole > limit / interval) {
    return limit;
  }
  whole *= interval;
  remainder = bw % scale;
  fraction = remainder * (interval / scale) + remainder * (interval % scale) / scale;
  return whole + ngtcp2_min_unsigned_long_int((fraction), (limit - whole));
}

c_fn static void bbr_update_ack_aggregation(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat, const ngtcp2_cc_ack * ack, ngtcp2_tstamp ts) {
  ngtcp2_duration interval = ts - bbr->extra_acked_interval_start;
  uint64_t expected_delivered = bbr_expected_delivered(bbr->bw, interval, bbr->extra_acked_delivered);
  uint64_t extra;
  if (bbr->extra_acked_delivered <= expected_delivered) {
    bbr->extra_acked_delivered = 0;
    bbr->extra_acked_interval_start = ts;
    expected_delivered = 0;
  }
  bbr->extra_acked_delivered += ack->bytes_delivered;
  if (bbr->extra_acked_delivered <= expected_delivered) {
    extra = 0;
  } else {
    extra = bbr->extra_acked_delivered - expected_delivered;
    extra = ngtcp2_min_unsigned_long_int((extra), (cstat->cwnd));
  }
  if (bbr->full_bw_reached) {
    bbr->extra_acked_filter.win = 10 - 1;
  } else {
    bbr->extra_acked_filter.win = 0;
  }
  ngtcp2_wf_update(&bbr->extra_acked_filter, extra, bbr->round_count);
  bbr->extra_acked = ngtcp2_wf_get_best(&bbr->extra_acked_filter);
}

c_fn static void bbr_enter_drain(ngtcp2_cc_bbr * bbr) {
  do {
    if ((!((bbr->cc.log))->log_write && !((bbr->cc.log))->log_printf) || !(((bbr->cc.log))->events & ((NGTCP2_LOG_EVENT_CCA)))) {
      break;
    }
    do {
      size_t log_nwrite;
      do {
        char * fmt_destp = (char *)((((bbr->cc.log)))->buf);
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
        (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((((bbr->cc.log)))), 8))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((((bbr->cc.log))))->scid)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_CCA)))))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("bbr enter Drain"))));
        *fmt_destp = '\x00';
        *(&log_nwrite) = (size_t)(fmt_destp - (char *)((((bbr->cc.log)))->buf));
      } while (0);
      if ((((bbr->cc.log)))->log_write) {
        (((bbr->cc.log)))->log_write((((bbr->cc.log)))->user_data, (((bbr->cc.log)))->buf, log_nwrite);
      } else {
        (((bbr->cc.log)))->log_printf((((bbr->cc.log)))->user_data, "%s", (((bbr->cc.log)))->buf);
      }
    } while (0);
  } while (0);
  bbr->state = NGTCP2_BBR_STATE_DRAIN;
  bbr->pacing_gain_h = 50;
  bbr->cwnd_gain_h = 200;
  bbr->drain_start_round = bbr->round_count;
}

c_fn static void bbr_check_drain_done(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts) {
  if (bbr->state == NGTCP2_BBR_STATE_DRAIN && (cstat->bytes_in_flight <= bbr_inflight(bbr, cstat, 100) || bbr->round_count > bbr->drain_start_round + 3)) {
    bbr_enter_probe_bw(bbr, ts);
  }
}

c_fn static void bbr_enter_probe_bw(ngtcp2_cc_bbr * bbr, ngtcp2_tstamp ts) {
  bbr_start_probe_bw_down(bbr, ts);
}

c_fn static void bbr_start_probe_bw_down(ngtcp2_cc_bbr * bbr, ngtcp2_tstamp ts) {
  do {
    if ((!((bbr->cc.log))->log_write && !((bbr->cc.log))->log_printf) || !(((bbr->cc.log))->events & ((NGTCP2_LOG_EVENT_CCA)))) {
      break;
    }
    do {
      size_t log_nwrite;
      do {
        char * fmt_destp = (char *)((((bbr->cc.log)))->buf);
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
        (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((((bbr->cc.log)))), 8))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((((bbr->cc.log))))->scid)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_CCA)))))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("bbr start ProbeBW_DOWN"))));
        *fmt_destp = '\x00';
        *(&log_nwrite) = (size_t)(fmt_destp - (char *)((((bbr->cc.log)))->buf));
      } while (0);
      if ((((bbr->cc.log)))->log_write) {
        (((bbr->cc.log)))->log_write((((bbr->cc.log)))->user_data, (((bbr->cc.log)))->buf, log_nwrite);
      } else {
        (((bbr->cc.log)))->log_printf((((bbr->cc.log)))->user_data, "%s", (((bbr->cc.log)))->buf);
      }
    } while (0);
  } while (0);
  bbr_reset_congestion_signals(bbr);
  bbr->probe_up_acked_per_inc = (18446744073709551615UL);
  bbr_pick_probe_wait(bbr);
  bbr->cycle_stamp = ts;
  bbr->is_bw_probe_stopping = 1;
  bbr_start_round(bbr);
  bbr->state = NGTCP2_BBR_STATE_PROBE_BW_DOWN;
  bbr->pacing_gain_h = 90;
  bbr->cwnd_gain_h = 200;
}

c_fn static void bbr_start_probe_bw_cruise(ngtcp2_cc_bbr * bbr) {
  do {
    if ((!((bbr->cc.log))->log_write && !((bbr->cc.log))->log_printf) || !(((bbr->cc.log))->events & ((NGTCP2_LOG_EVENT_CCA)))) {
      break;
    }
    do {
      size_t log_nwrite;
      do {
        char * fmt_destp = (char *)((((bbr->cc.log)))->buf);
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
        (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((((bbr->cc.log)))), 8))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((((bbr->cc.log))))->scid)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_CCA)))))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("bbr start ProbeBW_CRUISE"))));
        *fmt_destp = '\x00';
        *(&log_nwrite) = (size_t)(fmt_destp - (char *)((((bbr->cc.log)))->buf));
      } while (0);
      if ((((bbr->cc.log)))->log_write) {
        (((bbr->cc.log)))->log_write((((bbr->cc.log)))->user_data, (((bbr->cc.log)))->buf, log_nwrite);
      } else {
        (((bbr->cc.log)))->log_printf((((bbr->cc.log)))->user_data, "%s", (((bbr->cc.log)))->buf);
      }
    } while (0);
  } while (0);
  bbr->state = NGTCP2_BBR_STATE_PROBE_BW_CRUISE;
  bbr->pacing_gain_h = 100;
  bbr->cwnd_gain_h = 200;
}

c_fn static void bbr_start_probe_bw_refill(ngtcp2_cc_bbr * bbr) {
  do {
    if ((!((bbr->cc.log))->log_write && !((bbr->cc.log))->log_printf) || !(((bbr->cc.log))->events & ((NGTCP2_LOG_EVENT_CCA)))) {
      break;
    }
    do {
      size_t log_nwrite;
      do {
        char * fmt_destp = (char *)((((bbr->cc.log)))->buf);
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
        (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((((bbr->cc.log)))), 8))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((((bbr->cc.log))))->scid)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_CCA)))))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("bbr start ProbeBW_REFILL"))));
        *fmt_destp = '\x00';
        *(&log_nwrite) = (size_t)(fmt_destp - (char *)((((bbr->cc.log)))->buf));
      } while (0);
      if ((((bbr->cc.log)))->log_write) {
        (((bbr->cc.log)))->log_write((((bbr->cc.log)))->user_data, (((bbr->cc.log)))->buf, log_nwrite);
      } else {
        (((bbr->cc.log)))->log_printf((((bbr->cc.log)))->user_data, "%s", (((bbr->cc.log)))->buf);
      }
    } while (0);
  } while (0);
  bbr_reset_shortterm_model(bbr);
  bbr->bw_probe_up_rounds = 0;
  bbr->bw_probe_up_acked = 0;
  bbr->prev_probe_precautionary = 0;
  bbr->is_bw_probe_stopping = 0;
  bbr_start_round(bbr);
  bbr->state = NGTCP2_BBR_STATE_PROBE_BW_REFILL;
  bbr->pacing_gain_h = 100;
  bbr->cwnd_gain_h = 200;
}

c_fn static void bbr_start_probe_bw_up(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat) {
  do {
    if ((!((bbr->cc.log))->log_write && !((bbr->cc.log))->log_printf) || !(((bbr->cc.log))->events & ((NGTCP2_LOG_EVENT_CCA)))) {
      break;
    }
    do {
      size_t log_nwrite;
      do {
        char * fmt_destp = (char *)((((bbr->cc.log)))->buf);
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
        (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((((bbr->cc.log)))), 8))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((((bbr->cc.log))))->scid)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_CCA)))))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("bbr start ProbeBW_UP"))));
        *fmt_destp = '\x00';
        *(&log_nwrite) = (size_t)(fmt_destp - (char *)((((bbr->cc.log)))->buf));
      } while (0);
      if ((((bbr->cc.log)))->log_write) {
        (((bbr->cc.log)))->log_write((((bbr->cc.log)))->user_data, (((bbr->cc.log)))->buf, log_nwrite);
      } else {
        (((bbr->cc.log)))->log_printf((((bbr->cc.log)))->user_data, "%s", (((bbr->cc.log)))->buf);
      }
    } while (0);
  } while (0);
  bbr_start_round(bbr);
  bbr_reset_full_bw(bbr);
  bbr->full_bw = cstat->delivery_rate_sec;
  bbr->state = NGTCP2_BBR_STATE_PROBE_BW_UP;
  bbr->pacing_gain_h = 125;
  bbr->cwnd_gain_h = 225;
  bbr_raise_inflight_longterm_slope(bbr, cstat);
}

c_fn static void bbr_update_probe_bw_cycle_phase(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat, const ngtcp2_cc_ack * ack, ngtcp2_tstamp ts) {
  if (!bbr->full_bw_reached) {
    return;
  }
  if (bbr_adapt_longterm_model(bbr, cstat, ack)) {
    return;
  }
  if (!bbr_is_in_probe_bw_state(bbr)) {
    return;
  }
  switch (bbr->state) {
  case NGTCP2_BBR_STATE_PROBE_BW_DOWN:
    if (bbr_is_time_to_probe_bw(bbr, cstat, ts)) {
      return;
    }
  if (bbr_is_time_to_cruise(bbr, cstat)) {
    bbr_start_probe_bw_cruise(bbr);
  }
  break;
  case NGTCP2_BBR_STATE_PROBE_BW_CRUISE:
    if (bbr_is_time_to_probe_bw(bbr, cstat, ts)) {
      return;
    }
  break;
  case NGTCP2_BBR_STATE_PROBE_BW_REFILL:
    if (bbr->round_start) {
      bbr->check_probe_loss = 1;
      bbr_start_probe_bw_up(bbr, cstat);
    }
  break;
  case NGTCP2_BBR_STATE_PROBE_BW_UP:
    if (bbr_is_time_to_go_down(bbr, cstat)) {
      bbr->prev_probe_too_high = 0;
      bbr_start_probe_bw_down(bbr, ts);
    }
  break;
  default:
    break;
  }
}

c_fn static int bbr_is_time_to_cruise(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat) {
  uint64_t inflight = ngtcp2_min_unsigned_long_int((bbr_inflight_with_headroom(bbr, cstat)), (bbr_inflight(bbr, cstat, 100)));
  return cstat->bytes_in_flight <= inflight;
}

c_fn static int bbr_is_time_to_go_down(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat) {
  if (bbr->prev_probe_too_high && cstat->bytes_in_flight >= bbr->inflight_longterm) {
    bbr->prev_probe_precautionary = 1;
    return 1;
  }
  if (bbr->rst->is_cwnd_limited && cstat->cwnd >= bbr->inflight_longterm) {
    bbr_reset_full_bw(bbr);
    bbr->full_bw = cstat->delivery_rate_sec;
    return 0;
  }
  return bbr->full_bw_now;
}

c_fn static int bbr_has_elapsed_in_phase(const ngtcp2_cc_bbr * bbr, ngtcp2_duration interval, ngtcp2_tstamp ts) {
  return ts > bbr->cycle_stamp + interval;
}

c_fn static uint64_t bbr_inflight_with_headroom(const ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat) {
  uint64_t headroom;
  uint64_t mpcwnd;
  if (bbr->inflight_longterm == (18446744073709551615UL)) {
    return (18446744073709551615UL);
  }
  headroom = ngtcp2_max_unsigned_long_int(((uint64_t)cstat->max_tx_udp_payload_size), (bbr->inflight_longterm * 15 / 100));
  mpcwnd = min_pipe_cwnd(cstat->max_tx_udp_payload_size);
  if (bbr->inflight_longterm > headroom) {
    return ngtcp2_max_unsigned_long_int((bbr->inflight_longterm - headroom), (mpcwnd));
  }
  return mpcwnd;
}

c_fn static void bbr_raise_inflight_longterm_slope(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat) {
  uint64_t growth_this_round = 1ULL << bbr->bw_probe_up_rounds;
  bbr->bw_probe_up_rounds = ngtcp2_min_unsigned_long_int((bbr->bw_probe_up_rounds + 1), (30));
  bbr->probe_up_acked_per_inc = ngtcp2_max_unsigned_long_int((cstat->cwnd / growth_this_round), (cstat->max_tx_udp_payload_size));
}

c_fn static void bbr_probe_inflight_longterm_upward(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat, const ngtcp2_cc_ack * ack) {
  uint64_t delta;
  if (!bbr->rst->is_cwnd_limited || cstat->cwnd < bbr->inflight_longterm) {
    return;
  }
  bbr->bw_probe_up_acked += ack->bytes_delivered;
  if (bbr->bw_probe_up_acked >= bbr->probe_up_acked_per_inc) {
    delta = bbr->bw_probe_up_acked / bbr->probe_up_acked_per_inc;
    bbr->bw_probe_up_acked -= delta * bbr->probe_up_acked_per_inc;
    bbr->inflight_longterm += delta * cstat->max_tx_udp_payload_size;
  }
  if (bbr->round_start) {
    bbr_raise_inflight_longterm_slope(bbr, cstat);
  }
}

c_fn static int bbr_adapt_longterm_model(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat, const ngtcp2_cc_ack * ack) {
  if (bbr->is_bw_probe_stopping && bbr->round_start) {
    bbr->check_probe_loss = 0;
    bbr->is_bw_probe_stopping = 0;
    if (bbr_is_in_probe_bw_state(bbr) && !bbr->rst->rs.is_app_limited) {
      bbr_advance_max_bw_filter(bbr);
    }
    if (bbr_is_in_probe_bw_state(bbr) && bbr->prev_probe_precautionary && !bbr->prev_probe_too_high) {
      bbr_start_probe_bw_refill(bbr);
      return 1;
    }
  }
  if (!bbr_is_inflight_too_high(bbr, &bbr->rst->rs)) {
    if (bbr->inflight_longterm == (18446744073709551615UL)) {
      return 0;
    }
    if (bbr->rst->rs.tx_in_flight > bbr->inflight_longterm) {
      bbr->inflight_longterm = bbr->rst->rs.tx_in_flight;
    }
    if (bbr->state == NGTCP2_BBR_STATE_PROBE_BW_UP) {
      bbr_probe_inflight_longterm_upward(bbr, cstat, ack);
    }
  }
  return 0;
}

c_fn static int bbr_is_time_to_probe_bw(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts) {
  if (bbr_has_elapsed_in_phase(bbr, bbr->bw_probe_wait, ts) || bbr_is_reno_coexistence_probe_time(bbr, cstat)) {
    bbr_start_probe_bw_refill(bbr);
    return 1;
  }
  return 0;
}

c_fn static void bbr_pick_probe_wait(ngtcp2_cc_bbr * bbr) {
  bbr->rounds_since_probe_up = ngtcp2_pcg32_rand_n(bbr->pcg, 2);
  bbr->bw_probe_wait = 2 * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))))) + ngtcp2_pcg32_rand_n(bbr->pcg, ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))))) + 1);
}

c_fn static int bbr_is_reno_coexistence_probe_time(const ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat) {
  uint64_t reno_rounds = bbr_target_inflight(bbr, cstat) / cstat->max_tx_udp_payload_size;
  return bbr->rounds_since_probe_up >= ngtcp2_min_unsigned_long_int((reno_rounds), (63));
}

c_fn static uint64_t bbr_target_inflight(const ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat) {
  return ngtcp2_min_unsigned_long_int((bbr->bdp), (cstat->cwnd));
}

c_fn static int bbr_is_inflight_too_high(const ngtcp2_cc_bbr * bbr, const ngtcp2_rs * rs) {
  (void)bbr;
  return rs->lost * 100 > rs->tx_in_flight * 2;
}

c_fn static void bbr_handle_inflight_too_high(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat, const ngtcp2_rs * rs, ngtcp2_tstamp ts) {
  bbr->prev_probe_too_high = 1;
  bbr->check_probe_loss = 0;
  if (!rs->is_app_limited) {
    bbr->inflight_longterm = ngtcp2_max_unsigned_long_int((rs->tx_in_flight), (bbr_target_inflight(bbr, cstat) * 7 / 10));
  }
  if (bbr->state == NGTCP2_BBR_STATE_PROBE_BW_UP) {
    if (bbr->undo_state == NGTCP2_BBR_STATE_NONE) {
      bbr->undo_state = NGTCP2_BBR_STATE_PROBE_BW_UP;
    }
    bbr_start_probe_bw_down(bbr, ts);
  }
}

c_fn static void bbr_note_loss(ngtcp2_cc_bbr * bbr) {
  if (!bbr->is_loss_in_round) {
    bbr->loss_round_delivered = bbr->rst->delivered;
  }
  bbr->is_loss_in_round = 1;
  ++bbr->loss_events_in_round;
}

c_fn static void bbr_save_state_upon_loss(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat) {
  bbr_save_cwnd(bbr, cstat);
  bbr->undo_state = NGTCP2_BBR_STATE_NONE;
  bbr->undo_bw_shortterm = bbr->bw_shortterm;
  bbr->undo_inflight_shortterm = bbr->inflight_shortterm;
  bbr->undo_inflight_longterm = bbr->inflight_longterm;
}

c_fn static void bbr_handle_spurious_loss_detection(ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat) {
  bbr_restore_cwnd(bbr, cstat);
  bbr->is_loss_in_round = 0;
  bbr->loss_events_in_round = 0;
  bbr_reset_full_bw(bbr);
  bbr->bw_shortterm = ngtcp2_max_unsigned_long_int((bbr->bw_shortterm), (bbr->undo_bw_shortterm));
  bbr->inflight_shortterm = ngtcp2_max_unsigned_long_int((bbr->inflight_shortterm), (bbr->undo_inflight_shortterm));
  bbr->inflight_longterm = ngtcp2_max_unsigned_long_int((bbr->inflight_longterm), (bbr->undo_inflight_longterm));
  if (bbr->undo_state == NGTCP2_BBR_STATE_STARTUP && bbr->state != NGTCP2_BBR_STATE_STARTUP) {
    bbr->full_bw_reached = 0;
    if (bbr->state != NGTCP2_BBR_STATE_PROBE_RTT) {
      bbr_enter_startup(bbr);
    }
  } else
    if (bbr->undo_state == NGTCP2_BBR_STATE_PROBE_BW_UP && bbr->state != NGTCP2_BBR_STATE_PROBE_BW_UP) {
      if (bbr->state != NGTCP2_BBR_STATE_PROBE_RTT) {
        bbr_start_probe_bw_refill(bbr);
      }
    }
  bbr->undo_state = NGTCP2_BBR_STATE_NONE;
}

c_fn static void bbr_handle_lost_packet(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat, const ngtcp2_cc_pkt * pkt, ngtcp2_tstamp ts) {
  ngtcp2_rs rs = {
    0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0
  };
  bbr_note_loss(bbr);
  if (!bbr->check_probe_loss) {
    return;
  }
  rs.tx_in_flight = pkt->tx_in_flight;
  ((void)(sizeof(((bbr->rst->lost >= pkt->lost) ? 1 : 0))), __c_stmt_expr({ if (bbr->rst->lost >= pkt->lost) { } else __assert_fail("bbr->rst->lost >= pkt->lost", __FILE__, 1153, __PRETTY_FUNCTION__); }));
  rs.lost = bbr->rst->lost - pkt->lost;
  rs.is_app_limited = pkt->is_app_limited;
  if (bbr_is_inflight_too_high(bbr, &rs)) {
    rs.tx_in_flight = bbr_inflight_at_loss(bbr, pkt, &rs);
    bbr_handle_inflight_too_high(bbr, cstat, &rs, ts);
  }
}

c_fn static uint64_t bbr_inflight_at_loss(const ngtcp2_cc_bbr * bbr, const ngtcp2_cc_pkt * pkt, const ngtcp2_rs * rs) {
  uint64_t inflight_prev;
  uint64_t lost_prev;
  uint64_t lost_prefix;
  (void)bbr;
  ((void)(sizeof(((rs->tx_in_flight >= pkt->pktlen) ? 1 : 0))), __c_stmt_expr({ if (rs->tx_in_flight >= pkt->pktlen) { } else __assert_fail("rs->tx_in_flight >= pkt->pktlen", __FILE__, 1170, __PRETTY_FUNCTION__); }));
  inflight_prev = rs->tx_in_flight - pkt->pktlen;
  ((void)(sizeof(((rs->lost >= pkt->pktlen) ? 1 : 0))), __c_stmt_expr({ if (rs->lost >= pkt->pktlen) { } else __assert_fail("rs->lost >= pkt->pktlen", __FILE__, 1174, __PRETTY_FUNCTION__); }));
  lost_prev = rs->lost - pkt->pktlen;
  if (inflight_prev * 2 < lost_prev * 100) {
    return inflight_prev;
  }
  lost_prefix = (inflight_prev * 2 - lost_prev * 100) / (100 - 2);
  return inflight_prev + lost_prefix;
}

c_fn static void bbr_update_min_rtt(ngtcp2_cc_bbr * bbr, const ngtcp2_cc_ack * ack, ngtcp2_tstamp ts) {
  bbr->min_rtt_expired = ts > bbr->min_rtt_stamp + (10 * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))))));
  if (bbr->min_rtt_expired) {
    bbr->probe_rtt_cwnd = bbr_bdp_multiple(bbr, 50);
  }
  if (ack->latest_rtt != (18446744073709551615UL) && (ack->latest_rtt < bbr->min_rtt || bbr->min_rtt_expired)) {
    bbr->min_rtt = ack->latest_rtt;
    bbr->min_rtt_stamp = ts;
    do {
      if ((!(bbr->cc.log)->log_write && !(bbr->cc.log)->log_printf) || !((bbr->cc.log)->events & (NGTCP2_LOG_EVENT_CCA))) {
        break;
      }
      do {
        size_t log_nwrite;
        do {
          char * fmt_destp = (char *)(((bbr->cc.log))->buf);
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
          (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((bbr->cc.log))), 8))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((bbr->cc.log)))->scid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_CCA))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("bbr update min_rtt=")));
          (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((bbr->min_rtt)));
          *fmt_destp = '\x00';
          *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((bbr->cc.log))->buf));
        } while (0);
        if (((bbr->cc.log))->log_write) {
          ((bbr->cc.log))->log_write(((bbr->cc.log))->user_data, ((bbr->cc.log))->buf, log_nwrite);
        } else {
          ((bbr->cc.log))->log_printf(((bbr->cc.log))->user_data, "%s", ((bbr->cc.log))->buf);
        }
      } while (0);
    } while (0);
  }
}

c_fn static void bbr_check_probe_rtt(ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts) {
  if (bbr->state != NGTCP2_BBR_STATE_PROBE_RTT && bbr->min_rtt_expired && !bbr->idle_restart) {
    bbr_save_cwnd(bbr, cstat);
    bbr_enter_probe_rtt(bbr);
    bbr->probe_rtt_done_stamp = (18446744073709551615UL);
    bbr->is_bw_probe_stopping = 1;
    bbr_start_round(bbr);
  }
  if (bbr->state == NGTCP2_BBR_STATE_PROBE_RTT) {
    bbr_handle_probe_rtt(bbr, cstat, ts);
  }
  if (bbr->rst->rs.delivered) {
    bbr->idle_restart = 0;
  }
}

c_fn static void bbr_enter_probe_rtt(ngtcp2_cc_bbr * bbr) {
  do {
    if ((!((bbr->cc.log))->log_write && !((bbr->cc.log))->log_printf) || !(((bbr->cc.log))->events & ((NGTCP2_LOG_EVENT_CCA)))) {
      break;
    }
    do {
      size_t log_nwrite;
      do {
        char * fmt_destp = (char *)((((bbr->cc.log)))->buf);
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
        (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((((bbr->cc.log)))), 8))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((((bbr->cc.log))))->scid)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_CCA)))))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("bbr enter ProbeRTT"))));
        *fmt_destp = '\x00';
        *(&log_nwrite) = (size_t)(fmt_destp - (char *)((((bbr->cc.log)))->buf));
      } while (0);
      if ((((bbr->cc.log)))->log_write) {
        (((bbr->cc.log)))->log_write((((bbr->cc.log)))->user_data, (((bbr->cc.log)))->buf, log_nwrite);
      } else {
        (((bbr->cc.log)))->log_printf((((bbr->cc.log)))->user_data, "%s", (((bbr->cc.log)))->buf);
      }
    } while (0);
  } while (0);
  bbr->state = NGTCP2_BBR_STATE_PROBE_RTT;
  bbr->pacing_gain_h = 100;
  bbr->cwnd_gain_h = 50;
}

c_fn static void bbr_handle_probe_rtt(ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts) {
  bbr_mark_connection_app_limited(bbr, cstat);
  if (bbr->probe_rtt_done_stamp == (18446744073709551615UL) && cstat->bytes_in_flight <= bbr_probe_rtt_cwnd(bbr, cstat)) {
    bbr->probe_rtt_done_stamp = ts + (200 * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))));
    bbr->probe_rtt_round_done = 0;
    bbr_start_round(bbr);
    return;
  }
  if (bbr->probe_rtt_done_stamp != (18446744073709551615UL)) {
    if (bbr->round_start) {
      bbr->probe_rtt_round_done = 1;
    }
    if (bbr->probe_rtt_round_done) {
      bbr_check_probe_rtt_done(bbr, cstat, ts);
    }
  }
}

c_fn static void bbr_check_probe_rtt_done(ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts) {
  if (bbr->probe_rtt_done_stamp != (18446744073709551615UL) && ts > bbr->probe_rtt_done_stamp) {
    bbr->min_rtt_stamp = ts;
    bbr_restore_cwnd(bbr, cstat);
    bbr_exit_probe_rtt(bbr, ts);
  }
}

c_fn static void bbr_mark_connection_app_limited(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat) {
  bbr->rst->app_limited = ngtcp2_max_unsigned_long_int((bbr->rst->delivered + cstat->bytes_in_flight), (1));
}

c_fn static void bbr_exit_probe_rtt(ngtcp2_cc_bbr * bbr, ngtcp2_tstamp ts) {
  bbr_reset_shortterm_model(bbr);
  if (bbr->full_bw_reached) {
    bbr_start_probe_bw_down(bbr, ts);
    bbr_start_probe_bw_cruise(bbr);
  } else {
    bbr_enter_startup(bbr);
  }
}

c_fn static void bbr_handle_restart_from_idle(ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts) {
  if (cstat->bytes_in_flight == 0 && bbr->rst->app_limited) {
    do {
      if ((!((bbr->cc.log))->log_write && !((bbr->cc.log))->log_printf) || !(((bbr->cc.log))->events & ((NGTCP2_LOG_EVENT_CCA)))) {
        break;
      }
      do {
        size_t log_nwrite;
        do {
          char * fmt_destp = (char *)((((bbr->cc.log)))->buf);
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
          (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((((bbr->cc.log)))), 8))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((((bbr->cc.log))))->scid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_CCA)))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("bbr restart from idle"))));
          *fmt_destp = '\x00';
          *(&log_nwrite) = (size_t)(fmt_destp - (char *)((((bbr->cc.log)))->buf));
        } while (0);
        if ((((bbr->cc.log)))->log_write) {
          (((bbr->cc.log)))->log_write((((bbr->cc.log)))->user_data, (((bbr->cc.log)))->buf, log_nwrite);
        } else {
          (((bbr->cc.log)))->log_printf((((bbr->cc.log)))->user_data, "%s", (((bbr->cc.log)))->buf);
        }
      } while (0);
    } while (0);
    bbr->idle_restart = 1;
    bbr->extra_acked_interval_start = ts;
    bbr->extra_acked_delivered = 0;
    if (bbr_is_in_probe_bw_state(bbr)) {
      bbr_set_pacing_rate_with_gain(bbr, cstat, 100);
    } else
      if (bbr->state == NGTCP2_BBR_STATE_PROBE_RTT) {
        bbr_check_probe_rtt_done(bbr, cstat, ts);
      }
  }
}

c_fn static uint64_t bbr_bdp_multiple(ngtcp2_cc_bbr * bbr, uint64_t gain_h) {
  if (bbr->min_rtt == (18446744073709551615UL)) {
    return bbr->initial_cwnd;
  }
  if (bbr->min_rtt && bbr->bw > (10 * (1ULL << 30)) * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))))) / bbr->min_rtt) {
    bbr->bdp = (10 * (1ULL << 30));
  } else {
    bbr->bdp = ngtcp2_max_unsigned_long_int((bbr->bw * bbr->min_rtt / ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL)))))))), (1));
  }
  return (uint64_t)(bbr->bdp * gain_h / 100);
}

c_fn static uint64_t min_pipe_cwnd(size_t max_udp_payload_size) {
  return max_udp_payload_size * 4;
}

c_fn static uint64_t bbr_quantization_budget(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat, uint64_t inflight) {
  bbr_update_offload_budget(bbr, cstat);
  inflight = ngtcp2_max_unsigned_long_int((inflight), (bbr->offload_budget));
  inflight = ngtcp2_max_unsigned_long_int((inflight), (min_pipe_cwnd(cstat->max_tx_udp_payload_size)));
  if (bbr->state == NGTCP2_BBR_STATE_PROBE_BW_UP) {
    inflight += 2 * cstat->max_tx_udp_payload_size;
  }
  return inflight;
}

c_fn static uint64_t bbr_inflight(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat, uint64_t gain_h) {
  uint64_t inflight = bbr_bdp_multiple(bbr, gain_h);
  return bbr_quantization_budget(bbr, cstat, inflight);
}

c_fn static void bbr_update_max_inflight(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat) {
  uint64_t inflight;
  inflight = bbr_bdp_multiple(bbr, bbr->cwnd_gain_h) + bbr->extra_acked;
  bbr->max_inflight = bbr_quantization_budget(bbr, cstat, inflight);
}

c_fn static void bbr_update_offload_budget(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat) {
  bbr->offload_budget = cstat->send_quantum;
}

c_fn static void bbr_advance_max_bw_filter(ngtcp2_cc_bbr * bbr) {
  ++bbr->cycle_count;
}

c_fn static void bbr_save_cwnd(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat) {
  if (!bbr->in_loss_recovery && bbr->state != NGTCP2_BBR_STATE_PROBE_RTT) {
    bbr->prior_cwnd = cstat->cwnd;
    return;
  }
  bbr->prior_cwnd = ngtcp2_max_unsigned_long_int((bbr->prior_cwnd), (cstat->cwnd));
}

c_fn static void bbr_restore_cwnd(const ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat) {
  cstat->cwnd = ngtcp2_max_unsigned_long_int((cstat->cwnd), (bbr->prior_cwnd));
}

c_fn static uint64_t bbr_probe_rtt_cwnd(ngtcp2_cc_bbr * bbr, const ngtcp2_conn_stat * cstat) {
  return ngtcp2_max_unsigned_long_int((ngtcp2_min_unsigned_long_int((bbr_bdp_multiple(bbr, 50)), (bbr->probe_rtt_cwnd))), (min_pipe_cwnd(cstat->max_tx_udp_payload_size)));
}

c_fn static void bbr_bound_cwnd_for_probe_rtt(ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat) {
  if (bbr->state == NGTCP2_BBR_STATE_PROBE_RTT) {
    cstat->cwnd = ngtcp2_min_unsigned_long_int((cstat->cwnd), (bbr_probe_rtt_cwnd(bbr, cstat)));
  }
}

c_fn static void bbr_set_cwnd(ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat, const ngtcp2_cc_ack * ack) {
  uint64_t mpcwnd;
  bbr_update_max_inflight(bbr, cstat);
  if (bbr->full_bw_reached) {
    cstat->cwnd += ack->bytes_delivered;
    cstat->cwnd = ngtcp2_min_unsigned_long_int((cstat->cwnd), (bbr->max_inflight));
  } else
    if (cstat->cwnd < bbr->max_inflight || bbr->rst->delivered < bbr->initial_cwnd) {
      cstat->cwnd += ack->bytes_delivered;
    }
  mpcwnd = min_pipe_cwnd(cstat->max_tx_udp_payload_size);
  cstat->cwnd = ngtcp2_max_unsigned_long_int((cstat->cwnd), (mpcwnd));
  bbr_bound_cwnd_for_probe_rtt(bbr, cstat);
  bbr_bound_cwnd_for_model(bbr, cstat);
}

c_fn static void bbr_bound_cwnd_for_model(const ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat) {
  uint64_t cap = (18446744073709551615UL);
  uint64_t mpcwnd = min_pipe_cwnd(cstat->max_tx_udp_payload_size);
  if (bbr_is_in_probe_bw_state(bbr) && bbr->state != NGTCP2_BBR_STATE_PROBE_BW_CRUISE) {
    cap = bbr->inflight_longterm;
  } else
    if (bbr->state == NGTCP2_BBR_STATE_PROBE_RTT || bbr->state == NGTCP2_BBR_STATE_PROBE_BW_CRUISE) {
      cap = bbr_inflight_with_headroom(bbr, cstat);
    }
  cap = ngtcp2_min_unsigned_long_int((cap), (bbr->inflight_shortterm));
  cap = ngtcp2_max_unsigned_long_int((cap), (mpcwnd));
  cstat->cwnd = ngtcp2_min_unsigned_long_int((cstat->cwnd), (cap));
}

c_fn static void bbr_set_send_quantum(const ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat) {
  size_t send_quantum = 64 * 1024;
  (void)bbr;
  send_quantum = ngtcp2_min_unsigned_long_int((send_quantum), ((size_t)((((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))) << 10) / cstat->pacing_interval_m)));
  cstat->send_quantum = ngtcp2_max_unsigned_long_int((send_quantum), (2 * cstat->max_tx_udp_payload_size));
}

c_fn static int in_congestion_recovery(const ngtcp2_conn_stat * cstat, ngtcp2_tstamp sent_time) {
  return cstat->congestion_recovery_start_ts != (18446744073709551615UL) && sent_time <= cstat->congestion_recovery_start_ts;
}

c_fn static void bbr_handle_recovery(ngtcp2_cc_bbr * bbr, ngtcp2_conn_stat * cstat, const ngtcp2_cc_ack * ack) {
  if (!bbr->in_loss_recovery) {
    return;
  }
  if (ack->latest_acked_pkt_sent_ts != (18446744073709551615UL) && !in_congestion_recovery(cstat, ack->latest_acked_pkt_sent_ts)) {
    bbr->in_loss_recovery = 0;
    bbr->round_count_at_recovery = (18446744073709551615UL);
    bbr_restore_cwnd(bbr, cstat);
  }
}

c_fn static void bbr_cc_on_pkt_lost(ngtcp2_cc * cc, ngtcp2_conn_stat * cstat, const ngtcp2_cc_pkt * pkt, ngtcp2_tstamp ts) {
  ngtcp2_cc_bbr * bbr = ((ngtcp2_cc_bbr *)(void *)((char *)(cc) - __builtin_offsetof(ngtcp2_cc_bbr, cc)));
  bbr_handle_lost_packet(bbr, cstat, pkt, ts);
}

c_fn static int bbr_cc_on_loss_recovery_start(ngtcp2_cc * cc, ngtcp2_conn_stat * cstat, ngtcp2_tstamp sent_ts) {
  ngtcp2_cc_bbr * bbr = ((ngtcp2_cc_bbr *)(void *)((char *)(cc) - __builtin_offsetof(ngtcp2_cc_bbr, cc)));
  if (bbr->in_loss_recovery || in_congestion_recovery(cstat, sent_ts)) {
    return 0;
  }
  bbr_save_state_upon_loss(bbr, cstat);
  return 1;
}

c_fn static void bbr_cc_congestion_event(ngtcp2_cc * cc, ngtcp2_conn_stat * cstat, ngtcp2_tstamp sent_ts, const ngtcp2_cc_ack * ack, ngtcp2_tstamp ts) {
  ngtcp2_cc_bbr * bbr = ((ngtcp2_cc_bbr *)(void *)((char *)(cc) - __builtin_offsetof(ngtcp2_cc_bbr, cc)));
  if (ack->ecn_ce || bbr->in_loss_recovery || in_congestion_recovery(cstat, sent_ts)) {
    return;
  }
  bbr->in_loss_recovery = 1;
  bbr->round_count_at_recovery = bbr->round_start ? bbr->round_count : bbr->round_count + 1;
  cstat->congestion_recovery_start_ts = ts;
}

c_fn static void bbr_cc_on_spurious_congestion(ngtcp2_cc * cc, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts) {
  ngtcp2_cc_bbr * bbr = ((ngtcp2_cc_bbr *)(void *)((char *)(cc) - __builtin_offsetof(ngtcp2_cc_bbr, cc)));
  (void)ts;
  cstat->congestion_recovery_start_ts = (18446744073709551615UL);
  bbr->in_loss_recovery = 0;
  bbr->round_count_at_recovery = (18446744073709551615UL);
  bbr_handle_spurious_loss_detection(bbr, cstat);
}

c_fn static void bbr_cc_on_persistent_congestion(ngtcp2_cc * cc, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts) {
  ngtcp2_cc_bbr * bbr = ((ngtcp2_cc_bbr *)(void *)((char *)(cc) - __builtin_offsetof(ngtcp2_cc_bbr, cc)));
  (void)ts;
  cstat->congestion_recovery_start_ts = (18446744073709551615UL);
  bbr->in_loss_recovery = 0;
  bbr->round_count_at_recovery = (18446744073709551615UL);
  cstat->cwnd = cstat->bytes_in_flight + cstat->max_tx_udp_payload_size;
  cstat->cwnd = ngtcp2_max_unsigned_long_int((cstat->cwnd), (min_pipe_cwnd(cstat->max_tx_udp_payload_size)));
}

c_fn static void bbr_cc_on_ack_recv(ngtcp2_cc * cc, ngtcp2_conn_stat * cstat, const ngtcp2_cc_ack * ack, ngtcp2_tstamp ts) {
  ngtcp2_cc_bbr * bbr = ((ngtcp2_cc_bbr *)(void *)((char *)(cc) - __builtin_offsetof(ngtcp2_cc_bbr, cc)));
  bbr_update_on_ack(bbr, cstat, ack, ts);
}

c_fn static void bbr_cc_on_pkt_sent(ngtcp2_cc * cc, ngtcp2_conn_stat * cstat, const ngtcp2_cc_pkt * pkt) {
  ngtcp2_cc_bbr * bbr = ((ngtcp2_cc_bbr *)(void *)((char *)(cc) - __builtin_offsetof(ngtcp2_cc_bbr, cc)));
  bbr_on_transmit(bbr, cstat, pkt->sent_ts);
}

c_fn static void bbr_cc_reset(ngtcp2_cc * cc, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts) {
  ngtcp2_cc_bbr * bbr = ((ngtcp2_cc_bbr *)(void *)((char *)(cc) - __builtin_offsetof(ngtcp2_cc_bbr, cc)));
  bbr_on_init(bbr, cstat, ts);
}

c_fn void ngtcp2_cc_bbr_init(ngtcp2_cc_bbr * bbr, ngtcp2_log * log, ngtcp2_conn_stat * cstat, ngtcp2_rst * rst, ngtcp2_tstamp initial_ts, ngtcp2_pcg32 * pcg) {
  *bbr = (ngtcp2_cc_bbr){
  {
    log, 0, bbr_cc_on_pkt_lost, bbr_cc_on_loss_recovery_start, bbr_cc_congestion_event, bbr_cc_on_spurious_congestion, bbr_cc_on_persistent_congestion, 0,
    bbr_cc_on_ack_recv, bbr_cc_on_pkt_sent, bbr_cc_reset
  }, cstat->cwnd, rst, pcg, { 0 }, { 0 }, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0
};
  bbr_on_init(bbr, cstat, initial_ts);
}

c_tu_end sourceTU

end Ngtcp2.Bbr
