import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.ConnInfo

open C99

c_tu_begin sourceTU "lib/ngtcp2_conn_info.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_typedef uint64_t ngtcp2_tstamp;

c_typedef uint64_t ngtcp2_duration;

c_struct ngtcp2_conn_info {
  ngtcp2_duration latest_rtt;
  ngtcp2_duration min_rtt;
  ngtcp2_duration smoothed_rtt;
  ngtcp2_duration rttvar;
  uint64_t cwnd;
  uint64_t ssthresh;
  uint64_t bytes_in_flight;
  uint64_t pkt_sent;
  uint64_t bytes_sent;
  uint64_t pkt_recv;
  uint64_t bytes_recv;
  uint64_t pkt_lost;
  uint64_t bytes_lost;
  uint64_t ping_recv;
  uint64_t pkt_discarded;
};

c_typedef struct ngtcp2_conn_info ngtcp2_conn_info;

c_fwd struct ngtcp2_conn_stat;

c_typedef struct ngtcp2_conn_stat ngtcp2_conn_stat;

c_proto void ngtcp2_conn_info_init_versioned(int conn_info_version, ngtcp2_conn_info * cinfo, const ngtcp2_conn_stat * cstat);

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

c_fn void ngtcp2_conn_info_init_versioned(int conn_info_version, ngtcp2_conn_info * cinfo, const ngtcp2_conn_stat * cstat) {
  cinfo->latest_rtt = cstat->latest_rtt;
  cinfo->min_rtt = cstat->min_rtt;
  cinfo->smoothed_rtt = cstat->smoothed_rtt;
  cinfo->rttvar = cstat->rttvar;
  cinfo->cwnd = cstat->cwnd;
  cinfo->ssthresh = cstat->ssthresh;
  cinfo->bytes_in_flight = cstat->bytes_in_flight;
  switch (conn_info_version) {
  case 2:
    cinfo->pkt_sent = cstat->pkt_sent;
  cinfo->bytes_sent = cstat->bytes_sent;
  cinfo->pkt_recv = cstat->pkt_recv;
  cinfo->bytes_recv = cstat->bytes_recv;
  cinfo->pkt_lost = cstat->pkt_lost;
  cinfo->bytes_lost = cstat->bytes_lost;
  cinfo->ping_recv = cstat->ping_recv;
  cinfo->pkt_discarded = cstat->pkt_discarded;
  }
}

c_tu_end sourceTU

end Ngtcp2.ConnInfo
