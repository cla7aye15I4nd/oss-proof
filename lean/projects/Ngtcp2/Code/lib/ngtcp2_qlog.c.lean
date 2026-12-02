import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Qlog

open C99

c_tu_begin sourceTU "lib/ngtcp2_qlog.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int64_t int64_t;

c_fn static inline __uint16_t __bswap_16(__uint16_t __bsx) {
  return ((__uint16_t)((((__bsx) >> 8) & 255) | (((__bsx) & 255) << 8)));
}

c_fn static inline __uint32_t __bswap_32(__uint32_t __bsx) {
  return ((((__bsx) & 4278190080U) >> 24) | (((__bsx) & 16711680U) >> 8) | (((__bsx) & 65280U) << 8) | (((__bsx) & 255U) << 24));
}

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned short sa_family_t;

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

c_struct sockaddr_in {
  sa_family_t sin_family;
  in_port_t sin_port;
  struct in_addr sin_addr;
  unsigned char sin_zero[8];
};

c_struct sockaddr_in6 {
  sa_family_t sin6_family;
  in_port_t sin6_port;
  uint32_t sin6_flowinfo;
  struct in6_addr sin6_addr;
  uint32_t sin6_scope_id;
};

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

c_enum ngtcp2_pkt_type {
  NGTCP2_PKT_VERSION_NEGOTIATION = 128,
  NGTCP2_PKT_STATELESS_RESET = 129,
  NGTCP2_PKT_INITIAL = 16,
  NGTCP2_PKT_0RTT = 17,
  NGTCP2_PKT_HANDSHAKE = 18,
  NGTCP2_PKT_RETRY = 19,
  NGTCP2_PKT_1RTT = 64
};

c_typedef uint64_t ngtcp2_tstamp;

c_typedef uint64_t ngtcp2_duration;

c_struct ngtcp2_cid {
  size_t datalen;
  uint8_t data[20];
};

c_typedef struct ngtcp2_cid ngtcp2_cid;

c_struct ngtcp2_vec {
  uint8_t * base;
  size_t len;
};

c_typedef struct ngtcp2_vec ngtcp2_vec;

c_struct ngtcp2_pkt_hd {
  ngtcp2_cid dcid;
  ngtcp2_cid scid;
  int64_t pkt_num;
  const uint8_t * token;
  size_t tokenlen;
  size_t pkt_numlen;
  size_t len;
  uint32_t version;
  uint8_t type;
  uint8_t flags;
};

c_typedef struct ngtcp2_pkt_hd ngtcp2_pkt_hd;

c_struct ngtcp2_stateless_reset_token {
  uint8_t data[16];
};

c_typedef struct ngtcp2_stateless_reset_token ngtcp2_stateless_reset_token;

c_struct ngtcp2_pkt_stateless_reset2 {
  ngtcp2_stateless_reset_token token;
  const uint8_t * rand;
  size_t randlen;
};

c_typedef struct ngtcp2_pkt_stateless_reset2 ngtcp2_pkt_stateless_reset2;

c_typedef struct sockaddr_in ngtcp2_sockaddr_in;

c_typedef struct in_addr ngtcp2_in_addr;

c_typedef struct sockaddr_in6 ngtcp2_sockaddr_in6;

c_typedef struct in6_addr ngtcp2_in6_addr;

c_struct ngtcp2_preferred_addr {
  ngtcp2_cid cid;
  ngtcp2_sockaddr_in ipv4;
  ngtcp2_sockaddr_in6 ipv6;
  uint8_t ipv4_present;
  uint8_t ipv6_present;
  uint8_t stateless_reset_token[16];
};

c_typedef struct ngtcp2_preferred_addr ngtcp2_preferred_addr;

c_struct ngtcp2_version_info {
  uint32_t chosen_version;
  const uint8_t * available_versions;
  size_t available_versionslen;
};

c_typedef struct ngtcp2_version_info ngtcp2_version_info;

c_struct ngtcp2_transport_params {
  ngtcp2_preferred_addr preferred_addr;
  ngtcp2_cid original_dcid;
  ngtcp2_cid initial_scid;
  ngtcp2_cid retry_scid;
  uint64_t initial_max_stream_data_bidi_local;
  uint64_t initial_max_stream_data_bidi_remote;
  uint64_t initial_max_stream_data_uni;
  uint64_t initial_max_data;
  uint64_t initial_max_streams_bidi;
  uint64_t initial_max_streams_uni;
  ngtcp2_duration max_idle_timeout;
  uint64_t max_udp_payload_size;
  uint64_t active_connection_id_limit;
  uint64_t ack_delay_exponent;
  ngtcp2_duration max_ack_delay;
  uint64_t max_datagram_frame_size;
  uint8_t stateless_reset_token_present;
  uint8_t disable_active_migration;
  uint8_t original_dcid_present;
  uint8_t initial_scid_present;
  uint8_t retry_scid_present;
  uint8_t preferred_addr_present;
  uint8_t stateless_reset_token[16];
  uint8_t grease_quic_bit;
  ngtcp2_version_info version_info;
  uint8_t version_info_present;
};

c_typedef struct ngtcp2_transport_params ngtcp2_transport_params;

c_typedef void (*ngtcp2_qlog_write)(void *, uint32_t, const void *, size_t);

c_struct ngtcp2_path_challenge_data {
  uint8_t data[8];
};

c_typedef struct ngtcp2_path_challenge_data ngtcp2_path_challenge_data;

c_struct ngtcp2_pkt_retry {
  ngtcp2_cid odcid;
  uint8_t * token;
  size_t tokenlen;
  uint8_t tag[16];
};

c_typedef struct ngtcp2_pkt_retry ngtcp2_pkt_retry;

c_struct ngtcp2_frame_hd {
  uint64_t type;
};

c_typedef struct ngtcp2_frame_hd ngtcp2_frame_hd;

c_struct ngtcp2_stream {
  uint64_t type;
  uint8_t flags;
  int fin;
  int64_t stream_id;
  uint64_t offset;
  size_t datacnt;
  ngtcp2_vec * data;
};

c_typedef struct ngtcp2_stream ngtcp2_stream;

c_struct ngtcp2_ack_range {
  uint64_t gap;
  uint64_t len;
};

c_typedef struct ngtcp2_ack_range ngtcp2_ack_range;

c_struct ngtcp2_ack {
  uint64_t type;
  int64_t largest_ack;
  uint64_t ack_delay;
  ngtcp2_duration ack_delay_unscaled;
  struct {
    uint64_t ect0;
    uint64_t ect1;
    uint64_t ce;
  } ecn;
  uint64_t first_ack_range;
  size_t rangecnt;
  ngtcp2_ack_range * ranges;
};

c_typedef struct ngtcp2_ack ngtcp2_ack;

c_struct ngtcp2_padding {
  uint64_t type;
  size_t len;
};

c_typedef struct ngtcp2_padding ngtcp2_padding;

c_struct ngtcp2_reset_stream {
  uint64_t type;
  int64_t stream_id;
  uint64_t app_error_code;
  uint64_t final_size;
};

c_typedef struct ngtcp2_reset_stream ngtcp2_reset_stream;

c_struct ngtcp2_connection_close {
  uint64_t type;
  uint64_t error_code;
  uint64_t frame_type;
  size_t reasonlen;
  uint8_t * reason;
};

c_typedef struct ngtcp2_connection_close ngtcp2_connection_close;

c_struct ngtcp2_max_data {
  uint64_t type;
  uint64_t max_data;
};

c_typedef struct ngtcp2_max_data ngtcp2_max_data;

c_struct ngtcp2_max_stream_data {
  uint64_t type;
  int64_t stream_id;
  uint64_t max_stream_data;
};

c_typedef struct ngtcp2_max_stream_data ngtcp2_max_stream_data;

c_struct ngtcp2_max_streams {
  uint64_t type;
  uint64_t max_streams;
};

c_typedef struct ngtcp2_max_streams ngtcp2_max_streams;

c_struct ngtcp2_ping {
  uint64_t type;
};

c_typedef struct ngtcp2_ping ngtcp2_ping;

c_struct ngtcp2_data_blocked {
  uint64_t type;
  uint64_t max_data;
};

c_typedef struct ngtcp2_data_blocked ngtcp2_data_blocked;

c_struct ngtcp2_stream_data_blocked {
  uint64_t type;
  int64_t stream_id;
  uint64_t max_stream_data;
};

c_typedef struct ngtcp2_stream_data_blocked ngtcp2_stream_data_blocked;

c_struct ngtcp2_streams_blocked {
  uint64_t type;
  uint64_t max_streams;
};

c_typedef struct ngtcp2_streams_blocked ngtcp2_streams_blocked;

c_struct ngtcp2_new_connection_id {
  uint64_t type;
  uint64_t seq;
  uint64_t retire_prior_to;
  ngtcp2_cid cid;
  ngtcp2_stateless_reset_token token;
};

c_typedef struct ngtcp2_new_connection_id ngtcp2_new_connection_id;

c_struct ngtcp2_stop_sending {
  uint64_t type;
  int64_t stream_id;
  uint64_t app_error_code;
};

c_typedef struct ngtcp2_stop_sending ngtcp2_stop_sending;

c_struct ngtcp2_path_challenge {
  uint64_t type;
  ngtcp2_path_challenge_data data;
};

c_typedef struct ngtcp2_path_challenge ngtcp2_path_challenge;

c_struct ngtcp2_path_response {
  uint64_t type;
  ngtcp2_path_challenge_data data;
};

c_typedef struct ngtcp2_path_response ngtcp2_path_response;

c_struct ngtcp2_new_token {
  uint64_t type;
  uint64_t seq;
  uint8_t * token;
  size_t tokenlen;
};

c_typedef struct ngtcp2_new_token ngtcp2_new_token;

c_struct ngtcp2_retire_connection_id {
  uint64_t type;
  uint64_t seq;
};

c_typedef struct ngtcp2_retire_connection_id ngtcp2_retire_connection_id;

c_struct ngtcp2_handshake_done {
  uint64_t type;
};

c_typedef struct ngtcp2_handshake_done ngtcp2_handshake_done;

c_struct ngtcp2_datagram {
  uint64_t type;
  uint64_t dgram_id;
  size_t datacnt;
  ngtcp2_vec * data;
};

c_typedef struct ngtcp2_datagram ngtcp2_datagram;

c_union ngtcp2_frame {
  ngtcp2_frame_hd hd;
  ngtcp2_stream stream;
  ngtcp2_ack ack;
  ngtcp2_padding padding;
  ngtcp2_reset_stream reset_stream;
  ngtcp2_connection_close connection_close;
  ngtcp2_max_data max_data;
  ngtcp2_max_stream_data max_stream_data;
  ngtcp2_max_streams max_streams;
  ngtcp2_ping ping;
  ngtcp2_data_blocked data_blocked;
  ngtcp2_stream_data_blocked stream_data_blocked;
  ngtcp2_streams_blocked streams_blocked;
  ngtcp2_new_connection_id new_connection_id;
  ngtcp2_stop_sending stop_sending;
  ngtcp2_path_challenge path_challenge;
  ngtcp2_path_response path_response;
  ngtcp2_new_token new_token;
  ngtcp2_retire_connection_id retire_connection_id;
  ngtcp2_handshake_done handshake_done;
  ngtcp2_datagram datagram;
};

c_typedef union ngtcp2_frame ngtcp2_frame;

c_fwd struct ngtcp2_conn_stat;

c_typedef struct ngtcp2_conn_stat ngtcp2_conn_stat;

c_struct ngtcp2_buf {
  uint8_t * begin;
  uint8_t * end;
  uint8_t * pos;
  uint8_t * last;
};

c_typedef struct ngtcp2_buf ngtcp2_buf;

c_proto void ngtcp2_buf_init(ngtcp2_buf * buf, uint8_t * begin, size_t len);

c_proto void ngtcp2_buf_reset(ngtcp2_buf * buf);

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

c_fwd struct ngtcp2_qlog;

c_typedef struct ngtcp2_qlog ngtcp2_qlog;

c_fwd struct ngtcp2_frame_chain;

c_typedef struct ngtcp2_frame_chain ngtcp2_frame_chain;

c_fwd struct ngtcp2_rtb_entry;

c_typedef struct ngtcp2_rtb_entry ngtcp2_rtb_entry;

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

c_enum ngtcp2_qlog_initiator { NGTCP2_QLOG_INITIATOR_LOCAL, NGTCP2_QLOG_INITIATOR_REMOTE };

c_typedef enum ngtcp2_qlog_initiator ngtcp2_qlog_initiator;

c_struct ngtcp2_qlog {
  ngtcp2_qlog_write write;
  ngtcp2_tstamp ts;
  ngtcp2_tstamp last_ts;
  ngtcp2_buf buf;
  void * user_data;
};

c_proto void ngtcp2_qlog_init(ngtcp2_qlog * qlog, ngtcp2_qlog_write write, ngtcp2_tstamp ts, void * user_data);

c_proto void ngtcp2_qlog_start(ngtcp2_qlog * qlog, const ngtcp2_cid * odcid, int server);

c_proto void ngtcp2_qlog_end(ngtcp2_qlog * qlog);

c_proto void ngtcp2_qlog_write_frame(ngtcp2_qlog * qlog, const ngtcp2_frame * fr);

c_proto void ngtcp2_qlog_pkt_received_start(ngtcp2_qlog * qlog);

c_proto void ngtcp2_qlog_pkt_received_end(ngtcp2_qlog * qlog, const ngtcp2_pkt_hd * hd, size_t pktlen);

c_proto void ngtcp2_qlog_pkt_sent_start(ngtcp2_qlog * qlog);

c_proto void ngtcp2_qlog_pkt_sent_end(ngtcp2_qlog * qlog, const ngtcp2_pkt_hd * hd, size_t pktlen);

c_proto void ngtcp2_qlog_parameters_set_transport_params(ngtcp2_qlog * qlog, const ngtcp2_transport_params * params, ngtcp2_qlog_initiator initiator);

c_proto void ngtcp2_qlog_metrics_updated(ngtcp2_qlog * qlog, const ngtcp2_conn_stat * cstat);

c_proto void ngtcp2_qlog_pkt_lost(ngtcp2_qlog * qlog, ngtcp2_rtb_entry * ent);

c_proto void ngtcp2_qlog_retry_pkt_received(ngtcp2_qlog * qlog, const ngtcp2_pkt_hd * hd, const ngtcp2_pkt_retry * retry);

c_proto void ngtcp2_qlog_stateless_reset_pkt_received(ngtcp2_qlog * qlog, const ngtcp2_pkt_stateless_reset2 * sr);

c_proto void ngtcp2_qlog_version_negotiation_pkt_received(ngtcp2_qlog * qlog, const ngtcp2_pkt_hd * hd, const uint32_t * sv, size_t nsv);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto void * ngtcp2_cpymem(void * dest, const void * src, size_t n);

c_proto uint8_t * ngtcp2_encode_hex(uint8_t * dest, const uint8_t * data, size_t len);

c_proto uint8_t * ngtcp2_encode_hex_byte(uint8_t * dest, uint8_t b);

c_proto uint8_t * ngtcp2_encode_ipv4(uint8_t * dest, const ngtcp2_in_addr * addr);

c_proto uint8_t * ngtcp2_encode_ipv6(uint8_t * dest, const ngtcp2_in6_addr * addr);

c_proto uint8_t * ngtcp2_encode_uint(uint8_t * dest, uint64_t n);

c_proto uint64_t ngtcp2_vec_len(const ngtcp2_vec * vec, size_t n);

c_fn static inline uint8_t * ngtcp2_vec_end(const ngtcp2_vec * v) {
  return v->base + v->len;
}

c_fn static inline void ngtcp2_vec_drop(ngtcp2_vec * v, size_t n) {
  v->base += n;
  v->len -= n;
}

c_proto const uint8_t * ngtcp2_get_uvarint(uint64_t * dest, const uint8_t * p);

c_fn static inline const uint8_t * ngtcp2_get_varint(int64_t * dest, const uint8_t * p) {
  uint64_t n;
  p = ngtcp2_get_uvarint(&n, p);
  *dest = (int64_t)n;
  return p;
}

c_pp "void ngtcp2_unreachable_fail(const char *, int, const char *) __attribute__((noreturn));"
c_proto void ngtcp2_unreachable_fail(const char * file, int line, const char * func);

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

c_fn void ngtcp2_qlog_init(ngtcp2_qlog * qlog, ngtcp2_qlog_write write, ngtcp2_tstamp ts, void * user_data) {
  qlog->write = write;
  qlog->ts = qlog->last_ts = ts;
  qlog->user_data = user_data;
}

c_fn static uint8_t * write_string_impl(uint8_t * p, const uint8_t * data, size_t datalen) {
  *p++ = '"';
  if (datalen) {
    p = ngtcp2_cpymem(p, data, datalen);
  }
  *p++ = '"';
  return p;
}

c_fn static uint8_t * write_hex(uint8_t * p, const uint8_t * data, size_t datalen) {
  *p++ = '"';
  p = ngtcp2_encode_hex(p, data, datalen);
  *p++ = '"';
  return p;
}

c_fn static uint8_t * write_cid(uint8_t * p, const ngtcp2_cid * cid) {
  return write_hex(p, cid->data, cid->datalen);
}

c_fn static uint8_t * write_tstamp(uint8_t * p, ngtcp2_tstamp ts) {
  return ngtcp2_encode_uint(p, ts / ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))));
}

c_fn static uint8_t * write_duration(uint8_t * p, ngtcp2_duration duration) {
  return ngtcp2_encode_uint(p, duration / ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))));
}

c_fn static uint8_t * write_bool(uint8_t * p, int b) {
  if (b) {
    return ngtcp2_cpymem(p, "true", ((sizeof(("true"))) - 1));
  }
  return ngtcp2_cpymem(p, "false", ((sizeof(("false"))) - 1));
}

c_fn static uint8_t * write_pair_impl(uint8_t * p, const uint8_t * name, size_t namelen, const ngtcp2_vec * value) {
  p = write_string_impl(p, name, namelen);
  *p++ = ':';
  return write_string_impl(p, value->base, value->len);
}

c_fn static uint8_t * write_pair_hex_impl(uint8_t * p, const uint8_t * name, size_t namelen, const uint8_t * value, size_t valuelen) {
  p = write_string_impl(p, name, namelen);
  *p++ = ':';
  return write_hex(p, value, valuelen);
}

c_fn static uint8_t * write_pair_number_impl(uint8_t * p, const uint8_t * name, size_t namelen, uint64_t value) {
  p = write_string_impl(p, name, namelen);
  *p++ = ':';
  return ngtcp2_encode_uint(p, value);
}

c_fn static uint8_t * write_pair_duration_impl(uint8_t * p, const uint8_t * name, size_t namelen, ngtcp2_duration duration) {
  p = write_string_impl(p, name, namelen);
  *p++ = ':';
  return write_duration(p, duration);
}

c_fn static uint8_t * write_pair_tstamp_impl(uint8_t * p, const uint8_t * name, size_t namelen, ngtcp2_tstamp ts) {
  p = write_string_impl(p, name, namelen);
  *p++ = ':';
  return write_tstamp(p, ts);
}

c_fn static uint8_t * write_pair_bool_impl(uint8_t * p, const uint8_t * name, size_t namelen, int b) {
  p = write_string_impl(p, name, namelen);
  *p++ = ':';
  return write_bool(p, b);
}

c_fn static uint8_t * write_pair_cid_impl(uint8_t * p, const uint8_t * name, size_t namelen, const ngtcp2_cid * cid) {
  p = write_string_impl(p, name, namelen);
  *p++ = ':';
  return write_cid(p, cid);
}

c_fn static uint8_t * write_common_fields(uint8_t * p, const ngtcp2_cid * odcid) {
  p = ngtcp2_cpymem((p), ("\"common_fields\":{\"time_format\":\"relative_to_epoch\",\"reference_time\":{\"clock_type\":\"monotonic\",\"epoch\":\"unknown\"},\"group_id\":"), ((sizeof(("\"common_fields\":{\"time_format\":\"relative_to_epoch\",\"reference_time\":{\"clock_type\":\"monotonic\",\"epoch\":\"unknown\"},\"group_id\":"))) - 1));
  p = write_cid(p, odcid);
  *p++ = '}';
  return p;
}

c_fn static uint8_t * write_trace(uint8_t * p, int server, const ngtcp2_cid * odcid) {
  p = ngtcp2_cpymem((p), ("\"trace\":{\"event_schemas\":[\"urn:ietf:params:qlog:events:quic-14\"],\"vantage_point\":{\"name\":\"ngtcp2\",\"type\":"), ((sizeof(("\"trace\":{\"event_schemas\":[\"urn:ietf:params:qlog:events:quic-14\"],\"vantage_point\":{\"name\":\"ngtcp2\",\"type\":"))) - 1));
  if (server) {
    p = write_string_impl((p), (const uint8_t *)("server"), ((sizeof(("server"))) - 1));
  } else {
    p = write_string_impl((p), (const uint8_t *)("client"), ((sizeof(("client"))) - 1));
  }
  p = ngtcp2_cpymem((p), ("},"), ((sizeof(("},"))) - 1));
  p = write_common_fields(p, odcid);
  *p++ = '}';
  return p;
}

c_fn void ngtcp2_qlog_start(ngtcp2_qlog * qlog, const ngtcp2_cid * odcid, int server) {
  uint8_t buf[1024];
  uint8_t * p = buf;
  if (!qlog->write) {
    return;
  }
  p = ngtcp2_cpymem((p), ("\x1e{\"file_schema\":\"urn:ietf:params:qlog:file:sequential\",\"serialization_format\":\"application/qlog+json-seq\","), ((sizeof(("\x1e{\"file_schema\":\"urn:ietf:params:qlog:file:sequential\",\"serialization_format\":\"application/qlog+json-seq\","))) - 1));
  p = write_trace(p, server, odcid);
  p = ngtcp2_cpymem((p), ("}\x0a"), ((sizeof(("}\x0a"))) - 1));
  qlog->write(qlog->user_data, 0U, buf, (size_t)(p - buf));
}

c_fn void ngtcp2_qlog_end(ngtcp2_qlog * qlog) {
  if (!qlog->write) {
    return;
  }
  qlog->write(qlog->user_data, 1U, "", 0);
}

c_global static const ngtcp2_vec vec_unknown = { (uint8_t *)("unknown"), ((sizeof((("unknown")))) - 1) };

c_global static const ngtcp2_vec vec_err_no_error = { (uint8_t *)("no_error"), ((sizeof((("no_error")))) - 1) };

c_global static const ngtcp2_vec vec_err_internal_error = { (uint8_t *)("internal_error"), ((sizeof((("internal_error")))) - 1) };

c_global static const ngtcp2_vec vec_err_connection_refused = { (uint8_t *)("connection_refused"), ((sizeof((("connection_refused")))) - 1) };

c_global static const ngtcp2_vec vec_err_flow_control_error = { (uint8_t *)("flow_control_error"), ((sizeof((("flow_control_error")))) - 1) };

c_global static const ngtcp2_vec vec_err_stream_limit_error = { (uint8_t *)("stream_limit_error"), ((sizeof((("stream_limit_error")))) - 1) };

c_global static const ngtcp2_vec vec_err_stream_state_error = { (uint8_t *)("stream_state_error"), ((sizeof((("stream_state_error")))) - 1) };

c_global static const ngtcp2_vec vec_err_final_size_error = { (uint8_t *)("final_size_error"), ((sizeof((("final_size_error")))) - 1) };

c_global static const ngtcp2_vec vec_err_frame_encoding_error = { (uint8_t *)("frame_encoding_error"), ((sizeof((("frame_encoding_error")))) - 1) };

c_global static const ngtcp2_vec vec_err_transport_parameter_error = { (uint8_t *)("transport_parameter_error"), ((sizeof((("transport_parameter_error")))) - 1) };

c_global static const ngtcp2_vec vec_err_connection_id_limit_error = { (uint8_t *)("connection_id_limit_error"), ((sizeof((("connection_id_limit_error")))) - 1) };

c_global static const ngtcp2_vec vec_err_protocol_violation = { (uint8_t *)("protocol_violation"), ((sizeof((("protocol_violation")))) - 1) };

c_global static const ngtcp2_vec vec_err_invalid_token = { (uint8_t *)("invalid_token"), ((sizeof((("invalid_token")))) - 1) };

c_global static const ngtcp2_vec vec_err_application_error = { (uint8_t *)("application_error"), ((sizeof((("application_error")))) - 1) };

c_global static const ngtcp2_vec vec_err_crypto_buffer_exceeded = { (uint8_t *)("crypto_buffer_exceeded"), ((sizeof((("crypto_buffer_exceeded")))) - 1) };

c_global static const ngtcp2_vec vec_err_key_update_error = { (uint8_t *)("key_update_error"), ((sizeof((("key_update_error")))) - 1) };

c_global static const ngtcp2_vec vec_err_aead_limit_reached = { (uint8_t *)("aead_limit_reached"), ((sizeof((("aead_limit_reached")))) - 1) };

c_global static const ngtcp2_vec vec_err_no_viable_path = { (uint8_t *)("no_viable_path"), ((sizeof((("no_viable_path")))) - 1) };

c_fn static const ngtcp2_vec * qlog_error(uint64_t error_code) {
  switch (error_code) {
  case 0U:
    return &vec_err_no_error;
  case 1U:
    return &vec_err_internal_error;
  case 2U:
    return &vec_err_connection_refused;
  case 3U:
    return &vec_err_flow_control_error;
  case 4U:
    return &vec_err_stream_limit_error;
  case 5U:
    return &vec_err_stream_state_error;
  case 6U:
    return &vec_err_final_size_error;
  case 7U:
    return &vec_err_frame_encoding_error;
  case 8U:
    return &vec_err_transport_parameter_error;
  case 9U:
    return &vec_err_connection_id_limit_error;
  case 10U:
    return &vec_err_protocol_violation;
  case 11U:
    return &vec_err_invalid_token;
  case 12U:
    return &vec_err_application_error;
  case 13U:
    return &vec_err_crypto_buffer_exceeded;
  case 14U:
    return &vec_err_key_update_error;
  case 15U:
    return &vec_err_aead_limit_reached;
  case 16U:
    return &vec_err_no_viable_path;
  default:
    return &vec_unknown;
  }
}

c_global static const ngtcp2_vec vec_pkt_type_initial = { (uint8_t *)("initial"), ((sizeof((("initial")))) - 1) };

c_global static const ngtcp2_vec vec_pkt_type_handshake = { (uint8_t *)("handshake"), ((sizeof((("handshake")))) - 1) };

c_global static const ngtcp2_vec vec_pkt_type_0rtt = { (uint8_t *)("0RTT"), ((sizeof((("0RTT")))) - 1) };

c_global static const ngtcp2_vec vec_pkt_type_1rtt = { (uint8_t *)("1RTT"), ((sizeof((("1RTT")))) - 1) };

c_global static const ngtcp2_vec vec_pkt_type_retry = { (uint8_t *)("retry"), ((sizeof((("retry")))) - 1) };

c_global static const ngtcp2_vec vec_pkt_type_version_negotiation = { (uint8_t *)("version_negotiation"), ((sizeof((("version_negotiation")))) - 1) };

c_global static const ngtcp2_vec vec_pkt_type_stateless_reset = { (uint8_t *)("stateless_reset"), ((sizeof((("stateless_reset")))) - 1) };

c_fn static const ngtcp2_vec * qlog_pkt_type(const ngtcp2_pkt_hd * hd) {
  switch (hd->type) {
  case NGTCP2_PKT_INITIAL:
    return &vec_pkt_type_initial;
  case NGTCP2_PKT_0RTT:
    return &vec_pkt_type_0rtt;
  case NGTCP2_PKT_HANDSHAKE:
    return &vec_pkt_type_handshake;
  case NGTCP2_PKT_RETRY:
    return &vec_pkt_type_retry;
  case NGTCP2_PKT_1RTT:
    return &vec_pkt_type_1rtt;
  case NGTCP2_PKT_VERSION_NEGOTIATION:
    return &vec_pkt_type_version_negotiation;
  case NGTCP2_PKT_STATELESS_RESET:
    return &vec_pkt_type_stateless_reset;
  default:
    return &vec_unknown;
  }
}

c_fn static int qlog_pkt_has_pkt_num(const ngtcp2_pkt_hd * hd) {
  if (hd->flags & 1U) {
    switch (hd->type) {
    case NGTCP2_PKT_INITIAL:
    case NGTCP2_PKT_HANDSHAKE:
    case NGTCP2_PKT_0RTT:
      return 1;
    default:
      return 0;
    }
  }
  return hd->type == NGTCP2_PKT_1RTT;
}

c_fn static int qlog_pkt_has_token(const ngtcp2_pkt_hd * hd) {
  return hd->tokenlen != 0 && (hd->flags & 1U) && (hd->type == NGTCP2_PKT_INITIAL || hd->type == NGTCP2_PKT_RETRY);
}

c_fn static uint8_t * write_pkt_hd(uint8_t * p, const ngtcp2_pkt_hd * hd) {
  *p++ = '{';
  p = write_pair_impl((p), (const uint8_t *)("packet_type"), ((sizeof(("packet_type"))) - 1), (qlog_pkt_type(hd)));
  if (qlog_pkt_has_pkt_num(hd)) {
    *p++ = ',';
    p = write_pair_number_impl((p), (const uint8_t *)("packet_number"), ((sizeof(("packet_number"))) - 1), ((uint64_t)hd->pkt_num));
  }
  if (qlog_pkt_has_token(hd)) {
    p = ngtcp2_cpymem((p), (",\"token\":{\"raw\":{"), ((sizeof((",\"token\":{\"raw\":{"))) - 1));
    p = write_pair_hex_impl((p), (const uint8_t *)("data"), ((sizeof(("data"))) - 1), (hd->token), (hd->tokenlen));
    *p++ = '}';
    *p++ = '}';
  }
  *p++ = '}';
  return p;
}

c_fn static uint8_t * write_padding_frame(uint8_t * p, const ngtcp2_padding * fr) {
  p = ngtcp2_cpymem((p), ("{\"frame_type\":\"padding\",\"raw\":{\"payload_length\":"), ((sizeof(("{\"frame_type\":\"padding\",\"raw\":{\"payload_length\":"))) - 1));
  p = ngtcp2_encode_uint(p, (uint64_t)fr->len);
  *p++ = '}';
  *p++ = '}';
  return p;
}

c_fn static uint8_t * write_ping_frame(uint8_t * p, const ngtcp2_ping * fr) {
  (void)fr;
  return ngtcp2_cpymem((p), ("{\"frame_type\":\"ping\"}"), ((sizeof(("{\"frame_type\":\"ping\"}"))) - 1));
}

c_fn static uint8_t * write_ack_frame(uint8_t * p, const ngtcp2_ack * fr) {
  int64_t largest_ack;
  int64_t min_ack;
  size_t i;
  const ngtcp2_ack_range * range;
  p = ngtcp2_cpymem((p), ("{\"frame_type\":\"ack\","), ((sizeof(("{\"frame_type\":\"ack\","))) - 1));
  p = write_pair_duration_impl((p), (const uint8_t *)("ack_delay"), ((sizeof(("ack_delay"))) - 1), (fr->ack_delay_unscaled));
  p = ngtcp2_cpymem((p), (",\"acked_ranges\":["), ((sizeof((",\"acked_ranges\":["))) - 1));
  largest_ack = fr->largest_ack;
  min_ack = fr->largest_ack - (int64_t)fr->first_ack_range;
  *p++ = '[';
  p = ngtcp2_encode_uint(p, (uint64_t)min_ack);
  if (largest_ack != min_ack) {
    *p++ = ',';
    p = ngtcp2_encode_uint(p, (uint64_t)largest_ack);
  }
  *p++ = ']';
  for (i = 0; i < fr->rangecnt; ++i) {
    range = &fr->ranges[i];
    largest_ack = min_ack - (int64_t)range->gap - 2;
    min_ack = largest_ack - (int64_t)range->len;
    *p++ = ',';
    *p++ = '[';
    p = ngtcp2_encode_uint(p, (uint64_t)min_ack);
    if (largest_ack != min_ack) {
      *p++ = ',';
      p = ngtcp2_encode_uint(p, (uint64_t)largest_ack);
    }
    *p++ = ']';
  }
  *p++ = ']';
  if (fr->type == 3U) {
    *p++ = ',';
    p = write_pair_number_impl((p), (const uint8_t *)("ect1"), ((sizeof(("ect1"))) - 1), (fr->ecn.ect1));
    *p++ = ',';
    p = write_pair_number_impl((p), (const uint8_t *)("ect0"), ((sizeof(("ect0"))) - 1), (fr->ecn.ect0));
    *p++ = ',';
    p = write_pair_number_impl((p), (const uint8_t *)("ce"), ((sizeof(("ce"))) - 1), (fr->ecn.ce));
  }
  *p++ = '}';
  return p;
}

c_fn static uint8_t * write_reset_stream_frame(uint8_t * p, const ngtcp2_reset_stream * fr) {
  p = ngtcp2_cpymem((p), ("{\"frame_type\":\"reset_stream\",\"error\":\"unknown\","), ((sizeof(("{\"frame_type\":\"reset_stream\",\"error\":\"unknown\","))) - 1));
  p = write_pair_number_impl((p), (const uint8_t *)("stream_id"), ((sizeof(("stream_id"))) - 1), ((uint64_t)fr->stream_id));
  *p++ = ',';
  p = write_pair_number_impl((p), (const uint8_t *)("error_code"), ((sizeof(("error_code"))) - 1), (fr->app_error_code));
  *p++ = ',';
  p = write_pair_number_impl((p), (const uint8_t *)("final_size"), ((sizeof(("final_size"))) - 1), (fr->final_size));
  *p++ = '}';
  return p;
}

c_fn static uint8_t * write_stop_sending_frame(uint8_t * p, const ngtcp2_stop_sending * fr) {
  p = ngtcp2_cpymem((p), ("{\"frame_type\":\"stop_sending\",\"error\":\"unknown\","), ((sizeof(("{\"frame_type\":\"stop_sending\",\"error\":\"unknown\","))) - 1));
  p = write_pair_number_impl((p), (const uint8_t *)("stream_id"), ((sizeof(("stream_id"))) - 1), ((uint64_t)fr->stream_id));
  *p++ = ',';
  p = write_pair_number_impl((p), (const uint8_t *)("error_code"), ((sizeof(("error_code"))) - 1), (fr->app_error_code));
  *p++ = '}';
  return p;
}

c_fn static uint8_t * write_crypto_frame(uint8_t * p, const ngtcp2_stream * fr) {
  p = ngtcp2_cpymem((p), ("{\"frame_type\":\"crypto\",\"raw\":{"), ((sizeof(("{\"frame_type\":\"crypto\",\"raw\":{"))) - 1));
  p = write_pair_number_impl((p), (const uint8_t *)("length"), ((sizeof(("length"))) - 1), (ngtcp2_vec_len(fr->data, fr->datacnt)));
  *p++ = '}';
  *p++ = ',';
  p = write_pair_number_impl((p), (const uint8_t *)("offset"), ((sizeof(("offset"))) - 1), (fr->offset));
  *p++ = '}';
  return p;
}

c_fn static uint8_t * write_new_token_frame(uint8_t * p, const ngtcp2_new_token * fr) {
  p = ngtcp2_cpymem((p), ("{\"frame_type\":\"new_token\",\"token\":{\"raw\":{"), ((sizeof(("{\"frame_type\":\"new_token\",\"token\":{\"raw\":{"))) - 1));
  p = write_pair_number_impl((p), (const uint8_t *)("length"), ((sizeof(("length"))) - 1), (fr->tokenlen));
  *p++ = ',';
  p = write_pair_hex_impl((p), (const uint8_t *)("data"), ((sizeof(("data"))) - 1), (fr->token), (fr->tokenlen));
  *p++ = '}';
  *p++ = '}';
  *p++ = '}';
  return p;
}

c_fn static uint8_t * write_stream_frame(uint8_t * p, const ngtcp2_stream * fr) {
  p = ngtcp2_cpymem((p), ("{\"frame_type\":\"stream\",\"raw\":{"), ((sizeof(("{\"frame_type\":\"stream\",\"raw\":{"))) - 1));
  p = write_pair_number_impl((p), (const uint8_t *)("length"), ((sizeof(("length"))) - 1), (ngtcp2_vec_len(fr->data, fr->datacnt)));
  *p++ = '}';
  *p++ = ',';
  p = write_pair_number_impl((p), (const uint8_t *)("stream_id"), ((sizeof(("stream_id"))) - 1), ((uint64_t)fr->stream_id));
  *p++ = ',';
  p = write_pair_number_impl((p), (const uint8_t *)("offset"), ((sizeof(("offset"))) - 1), (fr->offset));
  if (fr->fin) {
    *p++ = ',';
    p = write_pair_bool_impl((p), (const uint8_t *)("fin"), ((sizeof(("fin"))) - 1), (1));
  }
  *p++ = '}';
  return p;
}

c_fn static uint8_t * write_max_data_frame(uint8_t * p, const ngtcp2_max_data * fr) {
  p = ngtcp2_cpymem((p), ("{\"frame_type\":\"max_data\","), ((sizeof(("{\"frame_type\":\"max_data\","))) - 1));
  p = write_pair_number_impl((p), (const uint8_t *)("maximum"), ((sizeof(("maximum"))) - 1), (fr->max_data));
  *p++ = '}';
  return p;
}

c_fn static uint8_t * write_max_stream_data_frame(uint8_t * p, const ngtcp2_max_stream_data * fr) {
  p = ngtcp2_cpymem((p), ("{\"frame_type\":\"max_stream_data\","), ((sizeof(("{\"frame_type\":\"max_stream_data\","))) - 1));
  p = write_pair_number_impl((p), (const uint8_t *)("stream_id"), ((sizeof(("stream_id"))) - 1), ((uint64_t)fr->stream_id));
  *p++ = ',';
  p = write_pair_number_impl((p), (const uint8_t *)("maximum"), ((sizeof(("maximum"))) - 1), (fr->max_stream_data));
  *p++ = '}';
  return p;
}

c_fn static uint8_t * write_max_streams_frame(uint8_t * p, const ngtcp2_max_streams * fr) {
  p = ngtcp2_cpymem((p), ("{\"frame_type\":\"max_streams\",\"stream_type\":"), ((sizeof(("{\"frame_type\":\"max_streams\",\"stream_type\":"))) - 1));
  if (fr->type == 18U) {
    p = write_string_impl((p), (const uint8_t *)("bidirectional"), ((sizeof(("bidirectional"))) - 1));
  } else {
    p = write_string_impl((p), (const uint8_t *)("unidirectional"), ((sizeof(("unidirectional"))) - 1));
  }
  *p++ = ',';
  p = write_pair_number_impl((p), (const uint8_t *)("maximum"), ((sizeof(("maximum"))) - 1), (fr->max_streams));
  *p++ = '}';
  return p;
}

c_fn static uint8_t * write_data_blocked_frame(uint8_t * p, const ngtcp2_data_blocked * fr) {
  p = ngtcp2_cpymem((p), ("{\"frame_type\":\"data_blocked\","), ((sizeof(("{\"frame_type\":\"data_blocked\","))) - 1));
  p = write_pair_number_impl((p), (const uint8_t *)("limit"), ((sizeof(("limit"))) - 1), (fr->max_data));
  *p++ = '}';
  return p;
}

c_fn static uint8_t * write_stream_data_blocked_frame(uint8_t * p, const ngtcp2_stream_data_blocked * fr) {
  p = ngtcp2_cpymem((p), ("{\"frame_type\":\"stream_data_blocked\","), ((sizeof(("{\"frame_type\":\"stream_data_blocked\","))) - 1));
  p = write_pair_number_impl((p), (const uint8_t *)("stream_id"), ((sizeof(("stream_id"))) - 1), ((uint64_t)fr->stream_id));
  *p++ = ',';
  p = write_pair_number_impl((p), (const uint8_t *)("limit"), ((sizeof(("limit"))) - 1), (fr->max_stream_data));
  *p++ = '}';
  return p;
}

c_fn static uint8_t * write_streams_blocked_frame(uint8_t * p, const ngtcp2_streams_blocked * fr) {
  p = ngtcp2_cpymem((p), ("{\"frame_type\":\"streams_blocked\",\"stream_type\":"), ((sizeof(("{\"frame_type\":\"streams_blocked\",\"stream_type\":"))) - 1));
  if (fr->type == 22U) {
    p = write_string_impl((p), (const uint8_t *)("bidirectional"), ((sizeof(("bidirectional"))) - 1));
  } else {
    p = write_string_impl((p), (const uint8_t *)("unidirectional"), ((sizeof(("unidirectional"))) - 1));
  }
  *p++ = ',';
  p = write_pair_number_impl((p), (const uint8_t *)("limit"), ((sizeof(("limit"))) - 1), (fr->max_streams));
  *p++ = '}';
  return p;
}

c_fn static uint8_t * write_new_connection_id_frame(uint8_t * p, const ngtcp2_new_connection_id * fr) {
  p = ngtcp2_cpymem((p), ("{\"frame_type\":\"new_connection_id\","), ((sizeof(("{\"frame_type\":\"new_connection_id\","))) - 1));
  p = write_pair_number_impl((p), (const uint8_t *)("sequence_number"), ((sizeof(("sequence_number"))) - 1), (fr->seq));
  *p++ = ',';
  p = write_pair_number_impl((p), (const uint8_t *)("retire_prior_to"), ((sizeof(("retire_prior_to"))) - 1), (fr->retire_prior_to));
  *p++ = ',';
  p = write_pair_number_impl((p), (const uint8_t *)("connection_id_length"), ((sizeof(("connection_id_length"))) - 1), (fr->cid.datalen));
  *p++ = ',';
  p = write_pair_cid_impl((p), (const uint8_t *)("connection_id"), ((sizeof(("connection_id"))) - 1), (&fr->cid));
  *p++ = ',';
  p = write_pair_hex_impl((p), (const uint8_t *)("stateless_reset_token"), ((sizeof(("stateless_reset_token"))) - 1), (fr->token.data), ((sizeof((fr->token.data)))));
  *p++ = '}';
  return p;
}

c_fn static uint8_t * write_retire_connection_id_frame(uint8_t * p, const ngtcp2_retire_connection_id * fr) {
  p = ngtcp2_cpymem((p), ("{\"frame_type\":\"retire_connection_id\","), ((sizeof(("{\"frame_type\":\"retire_connection_id\","))) - 1));
  p = write_pair_number_impl((p), (const uint8_t *)("sequence_number"), ((sizeof(("sequence_number"))) - 1), (fr->seq));
  *p++ = '}';
  return p;
}

c_fn static uint8_t * write_path_challenge_frame(uint8_t * p, const ngtcp2_path_challenge * fr) {
  p = ngtcp2_cpymem((p), ("{\"frame_type\":\"path_challenge\","), ((sizeof(("{\"frame_type\":\"path_challenge\","))) - 1));
  p = write_pair_hex_impl((p), (const uint8_t *)("data"), ((sizeof(("data"))) - 1), (fr->data.data), ((sizeof((fr->data.data)))));
  *p++ = '}';
  return p;
}

c_fn static uint8_t * write_path_response_frame(uint8_t * p, const ngtcp2_path_response * fr) {
  p = ngtcp2_cpymem((p), ("{\"frame_type\":\"path_response\","), ((sizeof(("{\"frame_type\":\"path_response\","))) - 1));
  p = write_pair_hex_impl((p), (const uint8_t *)("data"), ((sizeof(("data"))) - 1), (fr->data.data), ((sizeof((fr->data.data)))));
  *p++ = '}';
  return p;
}

c_fn static uint8_t * write_connection_close_frame(uint8_t * p, const ngtcp2_connection_close * fr) {
  const ngtcp2_vec * err;
  p = ngtcp2_cpymem((p), ("{\"frame_type\":\"connection_close\",\"error_space\":"), ((sizeof(("{\"frame_type\":\"connection_close\",\"error_space\":"))) - 1));
  if (fr->type == 28U) {
    p = write_string_impl((p), (const uint8_t *)("transport"), ((sizeof(("transport"))) - 1));
    *p++ = ',';
    if ((fr->error_code & ~255ULL) == 256U) {
      p = ngtcp2_cpymem((p), ("\"error\":\"crypto_error_0x1"), ((sizeof(("\"error\":\"crypto_error_0x1"))) - 1));
      p = ngtcp2_encode_hex_byte(p, (uint8_t)fr->error_code);
      *p++ = '"';
    } else {
      err = qlog_error(fr->error_code);
      p = write_pair_impl((p), (const uint8_t *)("error"), ((sizeof(("error"))) - 1), (err));
      if (err == &vec_unknown) {
        *p++ = ',';
        p = write_pair_number_impl((p), (const uint8_t *)("error_code"), ((sizeof(("error_code"))) - 1), (fr->error_code));
      }
    }
  } else {
    p = ngtcp2_cpymem((p), ("\"application\",\"error\":\"unknown\","), ((sizeof(("\"application\",\"error\":\"unknown\","))) - 1));
    p = write_pair_number_impl((p), (const uint8_t *)("error_code"), ((sizeof(("error_code"))) - 1), (fr->error_code));
  }
  *p++ = '}';
  return p;
}

c_fn static uint8_t * write_handshake_done_frame(uint8_t * p, const ngtcp2_handshake_done * fr) {
  (void)fr;
  return ngtcp2_cpymem((p), ("{\"frame_type\":\"handshake_done\"}"), ((sizeof(("{\"frame_type\":\"handshake_done\"}"))) - 1));
}

c_fn static uint8_t * write_datagram_frame(uint8_t * p, const ngtcp2_datagram * fr) {
  p = ngtcp2_cpymem((p), ("{\"frame_type\":\"datagram\",\"raw\":{"), ((sizeof(("{\"frame_type\":\"datagram\",\"raw\":{"))) - 1));
  p = write_pair_number_impl((p), (const uint8_t *)("length"), ((sizeof(("length"))) - 1), (ngtcp2_vec_len(fr->data, fr->datacnt)));
  *p++ = '}';
  *p++ = '}';
  return p;
}

c_fn static uint8_t * qlog_write_time(ngtcp2_qlog * qlog, uint8_t * p) {
  return write_pair_tstamp_impl((p), (const uint8_t *)("time"), ((sizeof(("time"))) - 1), (qlog->last_ts - qlog->ts));
}

c_fn static void qlog_pkt_write_start(ngtcp2_qlog * qlog, int sent) {
  uint8_t * p;
  if (!qlog->write) {
    return;
  }
  ngtcp2_buf_reset(&qlog->buf);
  p = qlog->buf.last;
  *p++ = '\x1e';
  *p++ = '{';
  p = qlog_write_time(qlog, p);
  p = ngtcp2_cpymem((p), (",\"name\":"), ((sizeof((",\"name\":"))) - 1));
  if (sent) {
    p = write_string_impl((p), (const uint8_t *)("quic:packet_sent"), ((sizeof(("quic:packet_sent"))) - 1));
  } else {
    p = write_string_impl((p), (const uint8_t *)("quic:packet_received"), ((sizeof(("quic:packet_received"))) - 1));
  }
  p = ngtcp2_cpymem((p), (",\"data\":{\"frames\":["), ((sizeof((",\"data\":{\"frames\":["))) - 1));
  qlog->buf.last = p;
}

c_fn static void qlog_pkt_write_end(ngtcp2_qlog * qlog, const ngtcp2_pkt_hd * hd, size_t pktlen) {
  uint8_t * p = qlog->buf.last;
  if (!qlog->write) {
    return;
  }
  if (ngtcp2_buf_left(&qlog->buf) < (1 + 50 + 101) + hd->tokenlen * 2) {
    return;
  }
  ((void)(sizeof((((size_t)((&qlog->buf)->last - (&qlog->buf)->pos)) ? 1 : 0))), __c_stmt_expr({ if ((size_t)((&qlog->buf)->last - (&qlog->buf)->pos)) { } else __assert_fail("ngtcp2_buf_len(&qlog->buf)", __FILE__, 833, __PRETTY_FUNCTION__); }));
  if (*(p - 1) == ',') {
    .-p;
  }
  p = ngtcp2_cpymem((p), ("],\"header\":"), ((sizeof(("],\"header\":"))) - 1));
  p = write_pkt_hd(p, hd);
  p = ngtcp2_cpymem((p), (",\"raw\":{\"length\":"), ((sizeof((",\"raw\":{\"length\":"))) - 1));
  p = ngtcp2_encode_uint(p, pktlen);
  p = ngtcp2_cpymem((p), ("}}}\x0a"), ((sizeof(("}}}\x0a"))) - 1));
  qlog->buf.last = p;
  qlog->write(qlog->user_data, 0U, qlog->buf.pos, (size_t)((&qlog->buf)->last - (&qlog->buf)->pos));
}

c_fn void ngtcp2_qlog_write_frame(ngtcp2_qlog * qlog, const ngtcp2_frame * fr) {
  uint8_t * p = qlog->buf.last;
  if (!qlog->write) {
    return;
  }
  switch (fr->hd.type) {
  case 0U:
    if (ngtcp2_buf_left(&qlog->buf) < 69 + 1) {
      return;
    }
  p = write_padding_frame(p, &fr->padding);
  break;
  case 1U:
    if (ngtcp2_buf_left(&qlog->buf) < 21 + 1) {
      return;
    }
  p = write_ping_frame(p, &fr->ping);
  break;
  case 2U:
  case 3U:
    if (ngtcp2_buf_left(&qlog->buf) < 70 + (size_t)(fr->ack.type == 3U ? 79 : 0) + 42 * (1 + fr->ack.rangecnt) + 1) {
      return;
    }
  p = write_ack_frame(p, &fr->ack);
  break;
  case 4U:
    if (ngtcp2_buf_left(&qlog->buf) < 145 + 1) {
      return;
    }
  p = write_reset_stream_frame(p, &fr->reset_stream);
  break;
  case 5U:
    if (ngtcp2_buf_left(&qlog->buf) < 112 + 1) {
      return;
    }
  p = write_stop_sending_frame(p, &fr->stop_sending);
  break;
  case 6U:
    if (ngtcp2_buf_left(&qlog->buf) < 89 + 1) {
      return;
    }
  p = write_crypto_frame(p, &fr->stream);
  break;
  case 7U:
    if (ngtcp2_buf_left(&qlog->buf) < 83 + fr->new_token.tokenlen * 2 + 1) {
      return;
    }
  p = write_new_token_frame(p, &fr->new_token);
  break;
  case 8U:
    if (ngtcp2_buf_left(&qlog->buf) < 132 + 1) {
      return;
    }
  p = write_stream_frame(p, &fr->stream);
  break;
  case 16U:
    if (ngtcp2_buf_left(&qlog->buf) < 55 + 1) {
      return;
    }
  p = write_max_data_frame(p, &fr->max_data);
  break;
  case 17U:
    if (ngtcp2_buf_left(&qlog->buf) < 94 + 1) {
      return;
    }
  p = write_max_stream_data_frame(p, &fr->max_stream_data);
  break;
  case 18U:
  case 19U:
    if (ngtcp2_buf_left(&qlog->buf) < 89 + 1) {
      return;
    }
  p = write_max_streams_frame(p, &fr->max_streams);
  break;
  case 20U:
    if (ngtcp2_buf_left(&qlog->buf) < 57 + 1) {
      return;
    }
  p = write_data_blocked_frame(p, &fr->data_blocked);
  break;
  case 21U:
    if (ngtcp2_buf_left(&qlog->buf) < 96 + 1) {
      return;
    }
  p = write_stream_data_blocked_frame(p, &fr->stream_data_blocked);
  break;
  case 22U:
  case 23U:
    if (ngtcp2_buf_left(&qlog->buf) < 91 + 1) {
      return;
    }
  p = write_streams_blocked_frame(p, &fr->streams_blocked);
  break;
  case 24U:
    if (ngtcp2_buf_left(&qlog->buf) < 271 + 1) {
      return;
    }
  p = write_new_connection_id_frame(p, &fr->new_connection_id);
  break;
  case 25U:
    if (ngtcp2_buf_left(&qlog->buf) < 75 + 1) {
      return;
    }
  p = write_retire_connection_id_frame(p, &fr->retire_connection_id);
  break;
  case 26U:
    if (ngtcp2_buf_left(&qlog->buf) < 57 + 1) {
      return;
    }
  p = write_path_challenge_frame(p, &fr->path_challenge);
  break;
  case 27U:
    if (ngtcp2_buf_left(&qlog->buf) < 56 + 1) {
      return;
    }
  p = write_path_response_frame(p, &fr->path_response);
  break;
  case 28U:
  case 29U:
    if (ngtcp2_buf_left(&qlog->buf) < 130 + 1) {
      return;
    }
  p = write_connection_close_frame(p, &fr->connection_close);
  break;
  case 30U:
    if (ngtcp2_buf_left(&qlog->buf) < 31 + 1) {
      return;
    }
  p = write_handshake_done_frame(p, &fr->handshake_done);
  break;
  case 48U:
  case 49U:
    if (ngtcp2_buf_left(&qlog->buf) < 62 + 1) {
      return;
    }
  p = write_datagram_frame(p, &fr->datagram);
  break;
  default:
    ngtcp2_unreachable_fail("ngtcp2_qlog.c", 1011, __func__);
  }
  *p++ = ',';
  qlog->buf.last = p;
}

c_fn void ngtcp2_qlog_pkt_received_start(ngtcp2_qlog * qlog) {
  qlog_pkt_write_start(qlog, 0);
}

c_fn void ngtcp2_qlog_pkt_received_end(ngtcp2_qlog * qlog, const ngtcp2_pkt_hd * hd, size_t pktlen) {
  qlog_pkt_write_end(qlog, hd, pktlen);
}

c_fn void ngtcp2_qlog_pkt_sent_start(ngtcp2_qlog * qlog) {
  qlog_pkt_write_start(qlog, 1);
}

c_fn void ngtcp2_qlog_pkt_sent_end(ngtcp2_qlog * qlog, const ngtcp2_pkt_hd * hd, size_t pktlen) {
  qlog_pkt_write_end(qlog, hd, pktlen);
}

c_fn void ngtcp2_qlog_parameters_set_transport_params(ngtcp2_qlog * qlog, const ngtcp2_transport_params * params, ngtcp2_qlog_initiator initiator) {
  uint8_t buf[2048];
  uint8_t * p = buf;
  const ngtcp2_preferred_addr * paddr;
  const ngtcp2_sockaddr_in * sa_in;
  const ngtcp2_sockaddr_in6 * sa_in6;
  if (!qlog->write) {
    return;
  }
  *p++ = '\x1e';
  *p++ = '{';
  p = qlog_write_time(qlog, p);
  p = ngtcp2_cpymem((p), (",\"name\":\"quic:parameters_set\",\"data\":{\"initiator\":"), ((sizeof((",\"name\":\"quic:parameters_set\",\"data\":{\"initiator\":"))) - 1));
  if (initiator == NGTCP2_QLOG_INITIATOR_LOCAL) {
    p = write_string_impl((p), (const uint8_t *)("local"), ((sizeof(("local"))) - 1));
  } else {
    p = write_string_impl((p), (const uint8_t *)("remote"), ((sizeof(("remote"))) - 1));
  }
  *p++ = ',';
  p = write_pair_cid_impl((p), (const uint8_t *)("initial_source_connection_id"), ((sizeof(("initial_source_connection_id"))) - 1), (&params->initial_scid));
  if (params->original_dcid_present) {
    *p++ = ',';
    p = write_pair_cid_impl((p), (const uint8_t *)("original_destination_connection_id"), ((sizeof(("original_destination_connection_id"))) - 1), (&params->original_dcid));
  }
  if (params->retry_scid_present) {
    *p++ = ',';
    p = write_pair_cid_impl((p), (const uint8_t *)("retry_source_connection_id"), ((sizeof(("retry_source_connection_id"))) - 1), (&params->retry_scid));
  }
  if (params->stateless_reset_token_present) {
    *p++ = ',';
    p = write_pair_hex_impl((p), (const uint8_t *)("stateless_reset_token"), ((sizeof(("stateless_reset_token"))) - 1), (params->stateless_reset_token), ((sizeof((params->stateless_reset_token)))));
  }
  *p++ = ',';
  p = write_pair_bool_impl((p), (const uint8_t *)("disable_active_migration"), ((sizeof(("disable_active_migration"))) - 1), (params->disable_active_migration));
  *p++ = ',';
  p = write_pair_number_impl((p), (const uint8_t *)("max_idle_timeout"), ((sizeof(("max_idle_timeout"))) - 1), (params->max_idle_timeout / ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL)))))));
  *p++ = ',';
  p = write_pair_number_impl((p), (const uint8_t *)("max_udp_payload_size"), ((sizeof(("max_udp_payload_size"))) - 1), (params->max_udp_payload_size));
  *p++ = ',';
  p = write_pair_number_impl((p), (const uint8_t *)("ack_delay_exponent"), ((sizeof(("ack_delay_exponent"))) - 1), (params->ack_delay_exponent));
  *p++ = ',';
  p = write_pair_number_impl((p), (const uint8_t *)("max_ack_delay"), ((sizeof(("max_ack_delay"))) - 1), (params->max_ack_delay / ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL)))))));
  *p++ = ',';
  p = write_pair_number_impl((p), (const uint8_t *)("active_connection_id_limit"), ((sizeof(("active_connection_id_limit"))) - 1), (params->active_connection_id_limit));
  *p++ = ',';
  p = write_pair_number_impl((p), (const uint8_t *)("initial_max_data"), ((sizeof(("initial_max_data"))) - 1), (params->initial_max_data));
  *p++ = ',';
  p = write_pair_number_impl((p), (const uint8_t *)("initial_max_stream_data_bidi_local"), ((sizeof(("initial_max_stream_data_bidi_local"))) - 1), (params->initial_max_stream_data_bidi_local));
  *p++ = ',';
  p = write_pair_number_impl((p), (const uint8_t *)("initial_max_stream_data_bidi_remote"), ((sizeof(("initial_max_stream_data_bidi_remote"))) - 1), (params->initial_max_stream_data_bidi_remote));
  *p++ = ',';
  p = write_pair_number_impl((p), (const uint8_t *)("initial_max_stream_data_uni"), ((sizeof(("initial_max_stream_data_uni"))) - 1), (params->initial_max_stream_data_uni));
  *p++ = ',';
  p = write_pair_number_impl((p), (const uint8_t *)("initial_max_streams_bidi"), ((sizeof(("initial_max_streams_bidi"))) - 1), (params->initial_max_streams_bidi));
  *p++ = ',';
  p = write_pair_number_impl((p), (const uint8_t *)("initial_max_streams_uni"), ((sizeof(("initial_max_streams_uni"))) - 1), (params->initial_max_streams_uni));
  if (params->preferred_addr_present) {
    p = ngtcp2_cpymem((p), (",\"preferred_address\":{"), ((sizeof((",\"preferred_address\":{"))) - 1));
    paddr = &params->preferred_addr;
    p = write_pair_cid_impl((p), (const uint8_t *)("connection_id"), ((sizeof(("connection_id"))) - 1), (&paddr->cid));
    *p++ = ',';
    p = write_pair_hex_impl((p), (const uint8_t *)("stateless_reset_token"), ((sizeof(("stateless_reset_token"))) - 1), (paddr->stateless_reset_token), ((sizeof((paddr->stateless_reset_token)))));
    if (paddr->ipv4_present) {
      p = ngtcp2_cpymem((p), (",\"address_v4\":{\"ip\":"), ((sizeof((",\"address_v4\":{\"ip\":"))) - 1));
      sa_in = &paddr->ipv4;
      *p++ = '"';
      p = ngtcp2_encode_ipv4(p, &sa_in->sin_addr);
      *p++ = '"';
      *p++ = ',';
      p = write_pair_number_impl((p), (const uint8_t *)("port"), ((sizeof(("port"))) - 1), (__bswap_16(sa_in->sin_port)));
      *p++ = '}';
    }
    if (paddr->ipv6_present) {
      p = ngtcp2_cpymem((p), (",\"address_v6\":{\"ip\":"), ((sizeof((",\"address_v6\":{\"ip\":"))) - 1));
      sa_in6 = &paddr->ipv6;
      *p++ = '"';
      p = ngtcp2_encode_ipv6(p, &sa_in6->sin6_addr);
      *p++ = '"';
      *p++ = ',';
      p = write_pair_number_impl((p), (const uint8_t *)("port"), ((sizeof(("port"))) - 1), (__bswap_16(sa_in6->sin6_port)));
      *p++ = '}';
    }
    *p++ = '}';
  }
  *p++ = ',';
  p = write_pair_number_impl((p), (const uint8_t *)("max_datagram_frame_size"), ((sizeof(("max_datagram_frame_size"))) - 1), (params->max_datagram_frame_size));
  *p++ = ',';
  p = write_pair_bool_impl((p), (const uint8_t *)("grease_quic_bit"), ((sizeof(("grease_quic_bit"))) - 1), (params->grease_quic_bit));
  p = ngtcp2_cpymem((p), ("}}\x0a"), ((sizeof(("}}\x0a"))) - 1));
  qlog->write(qlog->user_data, 0U, buf, (size_t)(p - buf));
}

c_fn void ngtcp2_qlog_metrics_updated(ngtcp2_qlog * qlog, const ngtcp2_conn_stat * cstat) {
  uint8_t buf[1024];
  uint8_t * p = buf;
  if (!qlog->write) {
    return;
  }
  *p++ = '\x1e';
  *p++ = '{';
  p = qlog_write_time(qlog, p);
  p = ngtcp2_cpymem((p), (",\"name\":\"quic:recovery_metrics_updated\",\"data\":{"), ((sizeof((",\"name\":\"quic:recovery_metrics_updated\",\"data\":{"))) - 1));
  if (cstat->min_rtt != (18446744073709551615UL)) {
    p = write_pair_duration_impl((p), (const uint8_t *)("min_rtt"), ((sizeof(("min_rtt"))) - 1), (cstat->min_rtt));
    *p++ = ',';
  }
  p = write_pair_duration_impl((p), (const uint8_t *)("smoothed_rtt"), ((sizeof(("smoothed_rtt"))) - 1), (cstat->smoothed_rtt));
  *p++ = ',';
  p = write_pair_duration_impl((p), (const uint8_t *)("latest_rtt"), ((sizeof(("latest_rtt"))) - 1), (cstat->latest_rtt));
  *p++ = ',';
  p = write_pair_duration_impl((p), (const uint8_t *)("rtt_variance"), ((sizeof(("rtt_variance"))) - 1), (cstat->rttvar));
  *p++ = ',';
  p = write_pair_number_impl((p), (const uint8_t *)("pto_count"), ((sizeof(("pto_count"))) - 1), (cstat->pto_count));
  *p++ = ',';
  p = write_pair_number_impl((p), (const uint8_t *)("congestion_window"), ((sizeof(("congestion_window"))) - 1), (cstat->cwnd));
  *p++ = ',';
  p = write_pair_number_impl((p), (const uint8_t *)("bytes_in_flight"), ((sizeof(("bytes_in_flight"))) - 1), (cstat->bytes_in_flight));
  if (cstat->ssthresh != (18446744073709551615UL)) {
    *p++ = ',';
    p = write_pair_number_impl((p), (const uint8_t *)("ssthresh"), ((sizeof(("ssthresh"))) - 1), (cstat->ssthresh));
  }
  p = ngtcp2_cpymem((p), ("}}\x0a"), ((sizeof(("}}\x0a"))) - 1));
  qlog->write(qlog->user_data, 0U, buf, (size_t)(p - buf));
}

c_fn void ngtcp2_qlog_pkt_lost(ngtcp2_qlog * qlog, ngtcp2_rtb_entry * ent) {
  uint8_t buf[256];
  uint8_t * p = buf;
  if (!qlog->write) {
    return;
  }
  *p++ = '\x1e';
  *p++ = '{';
  p = qlog_write_time(qlog, p);
  p = ngtcp2_cpymem((p), (",\"name\":\"quic:packet_lost\",\"data\":{\"header\":"), ((sizeof((",\"name\":\"quic:packet_lost\",\"data\":{\"header\":"))) - 1));
  p = write_pkt_hd(p, &(ngtcp2_pkt_hd){
  { 0 }, { 0 }, ent->hd.pkt_num, 0, 0, 0, 0, 0,
  ent->hd.type, ent->hd.flags
});
  p = ngtcp2_cpymem((p), ("}}\x0a"), ((sizeof(("}}\x0a"))) - 1));
  qlog->write(qlog->user_data, 0U, buf, (size_t)(p - buf));
}

c_fn void ngtcp2_qlog_retry_pkt_received(ngtcp2_qlog * qlog, const ngtcp2_pkt_hd * hd, const ngtcp2_pkt_retry * retry) {
  uint8_t rawbuf[1024];
  ngtcp2_buf buf;
  ngtcp2_pkt_hd loghd;
  if (!qlog->write) {
    return;
  }
  ngtcp2_buf_init(&buf, rawbuf, (sizeof((rawbuf))));
  *buf.last++ = '\x1e';
  *buf.last++ = '{';
  buf.last = qlog_write_time(qlog, buf.last);
  buf.last = ngtcp2_cpymem((buf.last), (",\"name\":\"quic:packet_received\",\"data\":{\"header\":"), ((sizeof((",\"name\":\"quic:packet_received\",\"data\":{\"header\":"))) - 1));
  if (ngtcp2_buf_left(&buf) < 101 + retry->tokenlen * 2 + 3) {
    return;
  }
  loghd = *hd;
  loghd.token = retry->token;
  loghd.tokenlen = retry->tokenlen;
  buf.last = write_pkt_hd(buf.last, &loghd);
  buf.last = ngtcp2_cpymem((buf.last), ("}}\x0a"), ((sizeof(("}}\x0a"))) - 1));
  qlog->write(qlog->user_data, 0U, buf.pos, (size_t)((&buf)->last - (&buf)->pos));
}

c_fn void ngtcp2_qlog_stateless_reset_pkt_received(ngtcp2_qlog * qlog, const ngtcp2_pkt_stateless_reset2 * sr) {
  uint8_t buf[256];
  uint8_t * p = buf;
  if (!qlog->write) {
    return;
  }
  *p++ = '\x1e';
  *p++ = '{';
  p = qlog_write_time(qlog, p);
  p = ngtcp2_cpymem((p), (",\"name\":\"quic:packet_received\",\"data\":{\"header\":"), ((sizeof((",\"name\":\"quic:packet_received\",\"data\":{\"header\":"))) - 1));
  p = write_pkt_hd(p, &(ngtcp2_pkt_hd){
  { 0 }, { 0 }, 0, 0, 0, 0, 0, 0,
  NGTCP2_PKT_STATELESS_RESET, 0
});
  *p++ = ',';
  p = write_pair_hex_impl((p), (const uint8_t *)("stateless_reset_token"), ((sizeof(("stateless_reset_token"))) - 1), (sr->token.data), ((sizeof((sr->token.data)))));
  p = ngtcp2_cpymem((p), ("}}\x0a"), ((sizeof(("}}\x0a"))) - 1));
  qlog->write(qlog->user_data, 0U, buf, (size_t)(p - buf));
}

c_fn void ngtcp2_qlog_version_negotiation_pkt_received(ngtcp2_qlog * qlog, const ngtcp2_pkt_hd * hd, const uint32_t * sv, size_t nsv) {
  uint8_t rawbuf[512];
  ngtcp2_buf buf;
  size_t i;
  uint32_t v;
  if (!qlog->write) {
    return;
  }
  ngtcp2_buf_init(&buf, rawbuf, (sizeof((rawbuf))));
  *buf.last++ = '\x1e';
  *buf.last++ = '{';
  buf.last = qlog_write_time(qlog, buf.last);
  buf.last = ngtcp2_cpymem((buf.last), (",\"name\":\"quic:packet_received\",\"data\":{\"header\":"), ((sizeof((",\"name\":\"quic:packet_received\",\"data\":{\"header\":"))) - 1));
  buf.last = write_pkt_hd(buf.last, hd);
  buf.last = ngtcp2_cpymem((buf.last), (",\"supported_versions\":["), ((sizeof((",\"supported_versions\":["))) - 1));
  if (nsv) {
    if (ngtcp2_buf_left(&buf) < ((sizeof(("\"xxxxxxxx\","))) - 1) * nsv - 1 + ((sizeof(("]}}\x0a"))) - 1)) {
      return;
    }
    v = __bswap_32(sv[0]);
    buf.last = write_hex(buf.last, (const uint8_t *)&v, (sizeof((v))));
    for (i = 1; i < nsv; ++i) {
      *buf.last++ = ',';
      v = __bswap_32(sv[i]);
      buf.last = write_hex(buf.last, (const uint8_t *)&v, (sizeof((v))));
    }
  }
  buf.last = ngtcp2_cpymem((buf.last), ("]}}\x0a"), ((sizeof(("]}}\x0a"))) - 1));
  qlog->write(qlog->user_data, 0U, buf.pos, (size_t)((&buf)->last - (&buf)->pos));
}

c_tu_end sourceTU

end Ngtcp2.Qlog
