import C99.DSL
import Ngtcp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Log

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred struct_valid [tags, m] := Ngtcp2.Spec.StructValid
c_spec_pred struct_valid_out [tags, m'] := Ngtcp2.Spec.StructValid
c_spec_pred struct_writable [tags, owned, m] := Ngtcp2.Spec.StructWritable
c_spec_pred struct_mut_valid [tags, owned, m] := Ngtcp2.Spec.StructMutValid

c_tu_begin sourceTU "lib/ngtcp2_log.c"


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

c_typedef void (*ngtcp2_printf)(void *, const char *, ...);

c_typedef void (*ngtcp2_log_write)(void *, char *, size_t);

c_struct ngtcp2_path_challenge_data {
  uint8_t data[8];
};

c_typedef struct ngtcp2_path_challenge_data ngtcp2_path_challenge_data;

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

c_typedef struct ngtcp2_log ngtcp2_log;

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

c_proto void ngtcp2_log_init(ngtcp2_log * log, const ngtcp2_cid * scid, ngtcp2_log_write log_write, ngtcp2_printf log_printf, char * buf, ngtcp2_tstamp ts, void * user_data);

c_proto void ngtcp2_log_rx_fr(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const ngtcp2_frame * fr);

c_proto void ngtcp2_log_tx_fr(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const ngtcp2_frame * fr);

c_proto void ngtcp2_log_rx_vn(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const uint32_t * sv, size_t nsv);

c_proto void ngtcp2_log_rx_sr(ngtcp2_log * log, const ngtcp2_pkt_stateless_reset2 * sr);

c_proto void ngtcp2_log_remote_tp(ngtcp2_log * log, const ngtcp2_transport_params * params);

c_proto void ngtcp2_log_pkt_lost(ngtcp2_log * log, int64_t pkt_num, uint8_t type, uint8_t flags, ngtcp2_tstamp sent_ts);

c_proto void ngtcp2_log_rx_pkt_hd(ngtcp2_log * log, const ngtcp2_pkt_hd * hd);

c_proto void ngtcp2_log_tx_pkt_hd(ngtcp2_log * log, const ngtcp2_pkt_hd * hd);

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

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto uint8_t * ngtcp2_encode_hex(uint8_t * dest, const uint8_t * data, size_t len);

c_proto uint64_t ngtcp2_vec_len(const ngtcp2_vec * vec, size_t n);

c_fn static inline uint8_t * ngtcp2_vec_end(const ngtcp2_vec * v) {
  return v->base + v->len;
}

c_fn static inline void ngtcp2_vec_drop(ngtcp2_vec * v, size_t n) {
  v->base += n;
  v->len -= n;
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

c_proto const uint8_t * ngtcp2_get_uint32be(uint32_t * dest, const uint8_t * p);

c_proto const uint8_t * ngtcp2_get_uvarint(uint64_t * dest, const uint8_t * p);

c_fn static inline const uint8_t * ngtcp2_get_varint(int64_t * dest, const uint8_t * p) {
  uint64_t n;
  p = ngtcp2_get_uvarint(&n, p);
  *dest = (int64_t)n;
  return p;
}

c_pp "void ngtcp2_unreachable_fail(const char *, int, const char *) __attribute__((noreturn));"
c_proto void ngtcp2_unreachable_fail(const char * file, int line, const char * func);

c_fn void ngtcp2_log_init(ngtcp2_log * log, const ngtcp2_cid * scid, ngtcp2_log_write log_write, ngtcp2_printf log_printf, char * buf, ngtcp2_tstamp ts, void * user_data) {
  if (scid) {
    *ngtcp2_encode_hex((uint8_t *)log->scid, scid->data, scid->datalen) = '\x00';
  } else {
    log->scid[0] = '\x00';
  }
  log->log_write = log_write;
  log->log_printf = log_printf;
  log->events = 255;
  log->ts = log->last_ts = ts;
  log->user_data = user_data;
  log->buf = buf;
}

c_fn static const char * strerrorcode(uint64_t error_code) {
  switch (error_code) {
  case 0U:
    return "NO_ERROR";
  case 1U:
    return "INTERNAL_ERROR";
  case 2U:
    return "CONNECTION_REFUSED";
  case 3U:
    return "FLOW_CONTROL_ERROR";
  case 4U:
    return "STREAM_LIMIT_ERROR";
  case 5U:
    return "STREAM_STATE_ERROR";
  case 6U:
    return "FINAL_SIZE_ERROR";
  case 7U:
    return "FRAME_ENCODING_ERROR";
  case 8U:
    return "TRANSPORT_PARAMETER_ERROR";
  case 9U:
    return "CONNECTION_ID_LIMIT_ERROR";
  case 10U:
    return "PROTOCOL_VIOLATION";
  case 11U:
    return "INVALID_TOKEN";
  case 12U:
    return "APPLICATION_ERROR";
  case 13U:
    return "CRYPTO_BUFFER_EXCEEDED";
  case 14U:
    return "KEY_UPDATE_ERROR";
  case 15U:
    return "AEAD_LIMIT_REACHED";
  case 16U:
    return "NO_VIABLE_PATH";
  case 17:
    return "VERSION_NEGOTIATION_ERROR";
  default:
    if (256U <= error_code && error_code <= 511U) {
      return "CRYPTO_ERROR";
    }
  return "(unknown)";
  }
}

c_fn static const char * strapperrorcode(uint64_t app_error_code) {
  (void)app_error_code;
  return "(unknown)";
}

c_fn static const char * strpkttype(const ngtcp2_pkt_hd * hd) {
  switch (hd->type) {
  case NGTCP2_PKT_INITIAL:
    return "Initial";
  case NGTCP2_PKT_0RTT:
    return "0RTT";
  case NGTCP2_PKT_HANDSHAKE:
    return "Handshake";
  case NGTCP2_PKT_RETRY:
    return "Retry";
  case NGTCP2_PKT_1RTT:
    return "1RTT";
  case NGTCP2_PKT_VERSION_NEGOTIATION:
    return "VN";
  case NGTCP2_PKT_STATELESS_RESET:
    return "SR";
  default:
    return "(unknown)";
  }
}

c_fn static const char * strpkttype_type_flags(uint8_t type, uint8_t flags) {
  return strpkttype(&(ngtcp2_pkt_hd){
  { 0 }, { 0 }, 0, 0, 0, 0, 0, 0,
  type, flags
});
}

c_fn static void log_fr_stream(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const ngtcp2_stream * fr, const char * dir) {
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_FRM)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((dir))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), (((hd)->pkt_num)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((strpkttype((hd)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" STREAM(0x")));
      (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_init((fr->type | fr->flags)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((") id=0x")));
      (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_long_int_init((fr->stream_id)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" fin=")));
      (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), ((fr->fin)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" offset=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((fr->offset)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" len=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((ngtcp2_vec_len(fr->data, fr->datacnt))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" uni=")));
      (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), (((fr->stream_id & 2) != 0)));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
}

c_fn static void log_fr_ack(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const ngtcp2_ack * fr, const char * dir) {
  int64_t largest_ack;
  int64_t min_ack;
  size_t i;
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_FRM)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((dir))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), (((hd)->pkt_num)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((strpkttype((hd)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ACK(0x")));
      (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_init((fr->type)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((") largest_ack=")));
      (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), ((fr->largest_ack)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ack_delay=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((fr->ack_delay_unscaled / ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("(")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((fr->ack_delay)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((") ack_range_count=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((fr->rangecnt)));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
  largest_ack = fr->largest_ack;
  min_ack = fr->largest_ack - (int64_t)fr->first_ack_range;
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_FRM)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((dir))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), (((hd)->pkt_num)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((strpkttype((hd)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ACK(0x")));
      (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_init((fr->type)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((") range=[")));
      (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), ((largest_ack)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("..")));
      (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), ((min_ack)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("] len=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((fr->first_ack_range)));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
  for (i = 0; i < fr->rangecnt; ++i) {
    const ngtcp2_ack_range * range = &fr->ranges[i];
    largest_ack = min_ack - (int64_t)range->gap - 2;
    min_ack = largest_ack - (int64_t)range->len;
    do {
      size_t log_nwrite;
      do {
        char * fmt_destp = (char *)((log)->buf);
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
        (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_FRM)))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((dir))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), (((hd)->pkt_num)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((strpkttype((hd)))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ACK(0x")));
        (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_init((fr->type)))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((") range=[")));
        (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), ((largest_ack)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("..")));
        (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), ((min_ack)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("] gap=")));
        (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((range->gap)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" len=")));
        (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((range->len)));
        *fmt_destp = '\x00';
        *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
      } while (0);
      if ((log)->log_write) {
        (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
      } else {
        (log)->log_printf((log)->user_data, "%s", (log)->buf);
      }
    } while (0);
  }
  if (fr->type == 3U) {
    do {
      size_t log_nwrite;
      do {
        char * fmt_destp = (char *)((log)->buf);
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
        (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_FRM)))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((dir))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), (((hd)->pkt_num)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((strpkttype((hd)))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ACK(0x")));
        (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_init((fr->type)))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((") ect0=")));
        (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((fr->ecn.ect0)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ect1=")));
        (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((fr->ecn.ect1)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ce=")));
        (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((fr->ecn.ce)));
        *fmt_destp = '\x00';
        *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
      } while (0);
      if ((log)->log_write) {
        (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
      } else {
        (log)->log_printf((log)->user_data, "%s", (log)->buf);
      }
    } while (0);
  }
}

c_fn static void log_fr_padding(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const ngtcp2_padding * fr, const char * dir) {
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_FRM)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((dir))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), (((hd)->pkt_num)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((strpkttype((hd)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" PADDING(0x")));
      (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_init((fr->type)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((") len=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((fr->len)));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
}

c_fn static void log_fr_reset_stream(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const ngtcp2_reset_stream * fr, const char * dir) {
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_FRM)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((dir))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), (((hd)->pkt_num)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((strpkttype((hd)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" RESET_STREAM(0x")));
      (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_init((fr->type)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((") id=0x")));
      (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_long_int_init((fr->stream_id)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" app_error_code=")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((strapperrorcode(fr->app_error_code))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("(0x")));
      (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_init((fr->app_error_code)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((") final_size=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((fr->final_size)));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
}

c_fn static void log_fr_connection_close(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const ngtcp2_connection_close * fr, const char * dir) {
  size_t reasonlen = ngtcp2_min_unsigned_long_int((64), (fr->reasonlen));
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_FRM)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((dir))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), (((hd)->pkt_num)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((strpkttype((hd)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" CONNECTION_CLOSE(0x")));
      (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_init((fr->type)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((") error_code=")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((fr->type == 28U ? strerrorcode(fr->error_code) : strapperrorcode(fr->error_code))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("(0x")));
      (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_init((fr->error_code)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((") frame_type=0x")));
      (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_init((fr->frame_type)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" reason_len=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((fr->reasonlen)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" reason=[")));
      (fmt_destp) = ngtcp2_fmt_write_printable_ascii(((fmt_destp)), ((ascii(fr->reason, reasonlen))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("]")));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
}

c_fn static void log_fr_max_data(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const ngtcp2_max_data * fr, const char * dir) {
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_FRM)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((dir))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), (((hd)->pkt_num)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((strpkttype((hd)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" MAX_DATA(0x")));
      (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_init((fr->type)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((") max_data=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((fr->max_data)));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
}

c_fn static void log_fr_max_stream_data(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const ngtcp2_max_stream_data * fr, const char * dir) {
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_FRM)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((dir))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), (((hd)->pkt_num)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((strpkttype((hd)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" MAX_STREAM_DATA(0x")));
      (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_init((fr->type)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((") id=0x")));
      (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_long_int_init((fr->stream_id)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" max_stream_data=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((fr->max_stream_data)));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
}

c_fn static void log_fr_max_streams(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const ngtcp2_max_streams * fr, const char * dir) {
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_FRM)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((dir))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), (((hd)->pkt_num)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((strpkttype((hd)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" MAX_STREAMS(0x")));
      (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_init((fr->type)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((") max_streams=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((fr->max_streams)));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
}

c_fn static void log_fr_ping(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const ngtcp2_ping * fr, const char * dir) {
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_FRM)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((dir))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), (((hd)->pkt_num)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((strpkttype((hd)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" PING(0x")));
      (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_init((fr->type)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((")")));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
}

c_fn static void log_fr_data_blocked(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const ngtcp2_data_blocked * fr, const char * dir) {
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_FRM)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((dir))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), (((hd)->pkt_num)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((strpkttype((hd)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" DATA_BLOCKED(0x")));
      (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_init((fr->type)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((") max_data=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((fr->max_data)));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
}

c_fn static void log_fr_stream_data_blocked(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const ngtcp2_stream_data_blocked * fr, const char * dir) {
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_FRM)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((dir))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), (((hd)->pkt_num)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((strpkttype((hd)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" STREAM_DATA_BLOCKED(0x")));
      (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_init((fr->type)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((") id=0x")));
      (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_long_int_init((fr->stream_id)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" max_stream_data=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((fr->max_stream_data)));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
}

c_fn static void log_fr_streams_blocked(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const ngtcp2_streams_blocked * fr, const char * dir) {
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_FRM)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((dir))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), (((hd)->pkt_num)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((strpkttype((hd)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" STREAMS_BLOCKED(0x")));
      (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_init((fr->type)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((") max_streams=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((fr->max_streams)));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
}

c_fn static void log_fr_new_connection_id(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const ngtcp2_new_connection_id * fr, const char * dir) {
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_FRM)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((dir))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), (((hd)->pkt_num)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((strpkttype((hd)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" NEW_CONNECTION_ID(0x")));
      (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_init((fr->type)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((") seq=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((fr->seq)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" cid=0x")));
      (fmt_destp) = ngtcp2_fmt_write_cid(((fmt_destp)), ((&fr->cid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" retire_prior_to=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((fr->retire_prior_to)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" stateless_reset_token=0x")));
      (fmt_destp) = ngtcp2_fmt_write_stateless_reset_token(((fmt_destp)), ((&fr->token)));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
}

c_fn static void log_fr_stop_sending(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const ngtcp2_stop_sending * fr, const char * dir) {
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_FRM)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((dir))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), (((hd)->pkt_num)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((strpkttype((hd)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" STOP_SENDING(0x")));
      (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_init((fr->type)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((") id=0x")));
      (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_long_int_init((fr->stream_id)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" app_error_code=")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((strapperrorcode(fr->app_error_code))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("(0x")));
      (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_init((fr->app_error_code)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((")")));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
}

c_fn static void log_fr_path_challenge(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const ngtcp2_path_challenge * fr, const char * dir) {
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_FRM)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((dir))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), (((hd)->pkt_num)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((strpkttype((hd)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" PATH_CHALLENGE(0x")));
      (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_init((fr->type)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((") data=0x")));
      (fmt_destp) = ngtcp2_fmt_write_path_challenge_data(((fmt_destp)), ((&fr->data)));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
}

c_fn static void log_fr_path_response(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const ngtcp2_path_response * fr, const char * dir) {
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_FRM)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((dir))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), (((hd)->pkt_num)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((strpkttype((hd)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" PATH_RESPONSE(0x")));
      (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_init((fr->type)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((") data=0x")));
      (fmt_destp) = ngtcp2_fmt_write_path_challenge_data(((fmt_destp)), ((&fr->data)));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
}

c_fn static void log_fr_crypto(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const ngtcp2_stream * fr, const char * dir) {
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_FRM)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((dir))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), (((hd)->pkt_num)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((strpkttype((hd)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" CRYPTO(0x")));
      (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_init((fr->type)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((") offset=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((fr->offset)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" len=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((ngtcp2_vec_len(fr->data, fr->datacnt))));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
}

c_fn static void log_fr_new_token(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const ngtcp2_new_token * fr, const char * dir) {
  size_t tokenlen = ngtcp2_min_unsigned_long_int((fr->tokenlen), (64));
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_FRM)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((dir))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), (((hd)->pkt_num)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((strpkttype((hd)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" NEW_TOKEN(0x")));
      (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_init((fr->type)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((") token=0x")));
      (fmt_destp) = ngtcp2_fmt_write_bhex(((fmt_destp)), ((bhex(fr->token, tokenlen))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((fr->tokenlen > 64 ? "*" : "")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" len=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((fr->tokenlen)));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
}

c_fn static void log_fr_retire_connection_id(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const ngtcp2_retire_connection_id * fr, const char * dir) {
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_FRM)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((dir))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), (((hd)->pkt_num)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((strpkttype((hd)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" RETIRE_CONNECTION_ID(0x")));
      (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_init((fr->type)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((") seq=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((fr->seq)));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
}

c_fn static void log_fr_handshake_done(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const ngtcp2_handshake_done * fr, const char * dir) {
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_FRM)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((dir))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), (((hd)->pkt_num)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((strpkttype((hd)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" HANDSHAKE_DONE(0x")));
      (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_init((fr->type)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((")")));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
}

c_fn static void log_fr_datagram(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const ngtcp2_datagram * fr, const char * dir) {
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_FRM)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((dir))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), (((hd)->pkt_num)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((strpkttype((hd)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" DATAGRAM(0x")));
      (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_init((fr->type)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((") len=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((ngtcp2_vec_len(fr->data, fr->datacnt))));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
}

c_fn static void log_fr(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const ngtcp2_frame * fr, const char * dir) {
  switch (fr->hd.type) {
  case 8U:
    log_fr_stream(log, hd, &fr->stream, dir);
  break;
  case 2U:
  case 3U:
    log_fr_ack(log, hd, &fr->ack, dir);
  break;
  case 0U:
    log_fr_padding(log, hd, &fr->padding, dir);
  break;
  case 4U:
    log_fr_reset_stream(log, hd, &fr->reset_stream, dir);
  break;
  case 28U:
  case 29U:
    log_fr_connection_close(log, hd, &fr->connection_close, dir);
  break;
  case 16U:
    log_fr_max_data(log, hd, &fr->max_data, dir);
  break;
  case 17U:
    log_fr_max_stream_data(log, hd, &fr->max_stream_data, dir);
  break;
  case 18U:
  case 19U:
    log_fr_max_streams(log, hd, &fr->max_streams, dir);
  break;
  case 1U:
    log_fr_ping(log, hd, &fr->ping, dir);
  break;
  case 20U:
    log_fr_data_blocked(log, hd, &fr->data_blocked, dir);
  break;
  case 21U:
    log_fr_stream_data_blocked(log, hd, &fr->stream_data_blocked, dir);
  break;
  case 22U:
  case 23U:
    log_fr_streams_blocked(log, hd, &fr->streams_blocked, dir);
  break;
  case 24U:
    log_fr_new_connection_id(log, hd, &fr->new_connection_id, dir);
  break;
  case 5U:
    log_fr_stop_sending(log, hd, &fr->stop_sending, dir);
  break;
  case 26U:
    log_fr_path_challenge(log, hd, &fr->path_challenge, dir);
  break;
  case 27U:
    log_fr_path_response(log, hd, &fr->path_response, dir);
  break;
  case 6U:
    log_fr_crypto(log, hd, &fr->stream, dir);
  break;
  case 7U:
    log_fr_new_token(log, hd, &fr->new_token, dir);
  break;
  case 25U:
    log_fr_retire_connection_id(log, hd, &fr->retire_connection_id, dir);
  break;
  case 30U:
    log_fr_handshake_done(log, hd, &fr->handshake_done, dir);
  break;
  case 48U:
  case 49U:
    log_fr_datagram(log, hd, &fr->datagram, dir);
  break;
  default:
    ngtcp2_unreachable_fail("ngtcp2_log.c", 460, __func__);
  }
}

c_fn void ngtcp2_log_rx_fr(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const ngtcp2_frame * fr) {
  if ((!log->log_write && !log->log_printf) || !(log->events & NGTCP2_LOG_EVENT_FRM)) {
    return;
  }
  log_fr(log, hd, fr, "rx");
}

c_fn void ngtcp2_log_tx_fr(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const ngtcp2_frame * fr) {
  if ((!log->log_write && !log->log_printf) || !(log->events & NGTCP2_LOG_EVENT_FRM)) {
    return;
  }
  log_fr(log, hd, fr, "tx");
}

c_fn void ngtcp2_log_rx_vn(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const uint32_t * sv, size_t nsv) {
  size_t i;
  if ((!log->log_write && !log->log_printf) || !(log->events & NGTCP2_LOG_EVENT_PKT)) {
    return;
  }
  for (i = 0; i < nsv; ++i) {
    do {
      size_t log_nwrite;
      do {
        char * fmt_destp = (char *)((log)->buf);
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
        (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_PKT)))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("rx"))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), (((hd)->pkt_num)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((strpkttype((hd)))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" v=0x")));
        (fmt_destp) = ngtcp2_fmt_write_hexw(((fmt_destp)), ((ngtcp2_fmt_hexw_init((sv[i]), (8)))));
        *fmt_destp = '\x00';
        *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
      } while (0);
      if ((log)->log_write) {
        (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
      } else {
        (log)->log_printf((log)->user_data, "%s", (log)->buf);
      }
    } while (0);
  }
}

c_fn void ngtcp2_log_rx_sr(ngtcp2_log * log, const ngtcp2_pkt_stateless_reset2 * sr) {
  ngtcp2_pkt_hd hd;
  if ((!log->log_write && !log->log_printf) || !(log->events & NGTCP2_LOG_EVENT_PKT)) {
    return;
  }
  hd = (ngtcp2_pkt_hd){
  { 0 }, { 0 }, 0, 0, 0, 0, 0, 0,
  NGTCP2_PKT_STATELESS_RESET, 0
};
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_PKT)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("rx"))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), (((&hd)->pkt_num)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((strpkttype((&hd)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" token=0x")));
      (fmt_destp) = ngtcp2_fmt_write_stateless_reset_token(((fmt_destp)), ((&sr->token)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" randlen=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((sr->randlen)));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
}

c_fn void ngtcp2_log_remote_tp(ngtcp2_log * log, const ngtcp2_transport_params * params) {
  size_t i;
  const ngtcp2_sockaddr_in * sa_in;
  const ngtcp2_sockaddr_in6 * sa_in6;
  const uint8_t * p;
  uint32_t version;
  if ((!log->log_write && !log->log_printf) || !(log->events & NGTCP2_LOG_EVENT_CRY)) {
    return;
  }
  if (params->stateless_reset_token_present) {
    do {
      size_t log_nwrite;
      do {
        char * fmt_destp = (char *)((log)->buf);
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
        (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_CRY)))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("remote transport_parameters stateless_reset_token=0x")));
        (fmt_destp) = ngtcp2_fmt_write_bhex(((fmt_destp)), ((bhex((params->stateless_reset_token), (sizeof((params->stateless_reset_token)))))));
        *fmt_destp = '\x00';
        *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
      } while (0);
      if ((log)->log_write) {
        (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
      } else {
        (log)->log_printf((log)->user_data, "%s", (log)->buf);
      }
    } while (0);
  }
  if (params->preferred_addr_present) {
    if (params->preferred_addr.ipv4_present) {
      sa_in = &params->preferred_addr.ipv4;
      do {
        size_t log_nwrite;
        do {
          char * fmt_destp = (char *)((log)->buf);
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
          (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_CRY)))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("remote transport_parameters preferred_address.ipv4_addr=")));
          (fmt_destp) = ngtcp2_fmt_write_in_addr(((fmt_destp)), ((&sa_in->sin_addr)));
          *fmt_destp = '\x00';
          *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
        } while (0);
        if ((log)->log_write) {
          (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
        } else {
          (log)->log_printf((log)->user_data, "%s", (log)->buf);
        }
      } while (0);
      do {
        size_t log_nwrite;
        do {
          char * fmt_destp = (char *)((log)->buf);
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
          (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_CRY)))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("remote transport_parameters preferred_address.ipv4_port=")));
          (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((__bswap_16(sa_in->sin_port))));
          *fmt_destp = '\x00';
          *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
        } while (0);
        if ((log)->log_write) {
          (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
        } else {
          (log)->log_printf((log)->user_data, "%s", (log)->buf);
        }
      } while (0);
    }
    if (params->preferred_addr.ipv6_present) {
      sa_in6 = &params->preferred_addr.ipv6;
      do {
        size_t log_nwrite;
        do {
          char * fmt_destp = (char *)((log)->buf);
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
          (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_CRY)))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("remote transport_parameters preferred_address.ipv6_addr=")));
          (fmt_destp) = ngtcp2_fmt_write_in6_addr(((fmt_destp)), ((&sa_in6->sin6_addr)));
          *fmt_destp = '\x00';
          *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
        } while (0);
        if ((log)->log_write) {
          (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
        } else {
          (log)->log_printf((log)->user_data, "%s", (log)->buf);
        }
      } while (0);
      do {
        size_t log_nwrite;
        do {
          char * fmt_destp = (char *)((log)->buf);
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
          (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_CRY)))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("remote transport_parameters preferred_address.ipv6_port=")));
          (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((__bswap_16(sa_in6->sin6_port))));
          *fmt_destp = '\x00';
          *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
        } while (0);
        if ((log)->log_write) {
          (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
        } else {
          (log)->log_printf((log)->user_data, "%s", (log)->buf);
        }
      } while (0);
    }
    do {
      size_t log_nwrite;
      do {
        char * fmt_destp = (char *)((log)->buf);
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
        (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_CRY)))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("remote transport_parameters preferred_address.cid=0x")));
        (fmt_destp) = ngtcp2_fmt_write_cid(((fmt_destp)), ((&params->preferred_addr.cid)));
        *fmt_destp = '\x00';
        *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
      } while (0);
      if ((log)->log_write) {
        (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
      } else {
        (log)->log_printf((log)->user_data, "%s", (log)->buf);
      }
    } while (0);
    do {
      size_t log_nwrite;
      do {
        char * fmt_destp = (char *)((log)->buf);
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
        (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_CRY)))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("remote transport_parameters preferred_address.stateless_reset_token=0x")));
        (fmt_destp) = ngtcp2_fmt_write_bhex(((fmt_destp)), ((bhex((params->preferred_addr.stateless_reset_token), (sizeof((params->preferred_addr.stateless_reset_token)))))));
        *fmt_destp = '\x00';
        *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
      } while (0);
      if ((log)->log_write) {
        (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
      } else {
        (log)->log_printf((log)->user_data, "%s", (log)->buf);
      }
    } while (0);
  }
  if (params->original_dcid_present) {
    do {
      size_t log_nwrite;
      do {
        char * fmt_destp = (char *)((log)->buf);
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
        (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_CRY)))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("remote transport_parameters original_destination_connection_id=0x")));
        (fmt_destp) = ngtcp2_fmt_write_cid(((fmt_destp)), ((&params->original_dcid)));
        *fmt_destp = '\x00';
        *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
      } while (0);
      if ((log)->log_write) {
        (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
      } else {
        (log)->log_printf((log)->user_data, "%s", (log)->buf);
      }
    } while (0);
  }
  if (params->retry_scid_present) {
    do {
      size_t log_nwrite;
      do {
        char * fmt_destp = (char *)((log)->buf);
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
        (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_CRY)))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("remote transport_parameters retry_source_connection_id=0x")));
        (fmt_destp) = ngtcp2_fmt_write_cid(((fmt_destp)), ((&params->retry_scid)));
        *fmt_destp = '\x00';
        *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
      } while (0);
      if ((log)->log_write) {
        (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
      } else {
        (log)->log_printf((log)->user_data, "%s", (log)->buf);
      }
    } while (0);
  }
  if (params->initial_scid_present) {
    do {
      size_t log_nwrite;
      do {
        char * fmt_destp = (char *)((log)->buf);
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
        (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_CRY)))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("remote transport_parameters initial_source_connection_id=0x")));
        (fmt_destp) = ngtcp2_fmt_write_cid(((fmt_destp)), ((&params->initial_scid)));
        *fmt_destp = '\x00';
        *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
      } while (0);
      if ((log)->log_write) {
        (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
      } else {
        (log)->log_printf((log)->user_data, "%s", (log)->buf);
      }
    } while (0);
  }
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_CRY)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("remote transport_parameters initial_max_stream_data_bidi_local=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((params->initial_max_stream_data_bidi_local)));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_CRY)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("remote transport_parameters initial_max_stream_data_bidi_remote=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((params->initial_max_stream_data_bidi_remote)));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_CRY)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("remote transport_parameters initial_max_stream_data_uni=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((params->initial_max_stream_data_uni)));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_CRY)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("remote transport_parameters initial_max_data=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((params->initial_max_data)));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_CRY)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("remote transport_parameters initial_max_streams_bidi=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((params->initial_max_streams_bidi)));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_CRY)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("remote transport_parameters initial_max_streams_uni=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((params->initial_max_streams_uni)));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_CRY)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("remote transport_parameters max_idle_timeout=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((params->max_idle_timeout / ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))))));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_CRY)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("remote transport_parameters max_udp_payload_size=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((params->max_udp_payload_size)));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_CRY)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("remote transport_parameters ack_delay_exponent=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((params->ack_delay_exponent)));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_CRY)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("remote transport_parameters max_ack_delay=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((params->max_ack_delay / ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))))));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_CRY)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("remote transport_parameters active_connection_id_limit=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((params->active_connection_id_limit)));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_CRY)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("remote transport_parameters disable_active_migration=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((params->disable_active_migration)));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_CRY)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("remote transport_parameters max_datagram_frame_size=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((params->max_datagram_frame_size)));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
  do {
    size_t log_nwrite;
    do {
      char * fmt_destp = (char *)((log)->buf);
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
      (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_CRY)))));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
      (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("remote transport_parameters grease_quic_bit=")));
      (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((params->grease_quic_bit)));
      *fmt_destp = '\x00';
      *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
    } while (0);
    if ((log)->log_write) {
      (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
    } else {
      (log)->log_printf((log)->user_data, "%s", (log)->buf);
    }
  } while (0);
  if (params->version_info_present) {
    do {
      size_t log_nwrite;
      do {
        char * fmt_destp = (char *)((log)->buf);
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
        (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_CRY)))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("remote transport_parameters version_information.chosen_version=0x")));
        (fmt_destp) = ngtcp2_fmt_write_hexw(((fmt_destp)), ((ngtcp2_fmt_hexw_init((params->version_info.chosen_version), (8)))));
        *fmt_destp = '\x00';
        *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
      } while (0);
      if ((log)->log_write) {
        (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
      } else {
        (log)->log_printf((log)->user_data, "%s", (log)->buf);
      }
    } while (0);
    ((void)(sizeof(((!(params->version_info.available_versionslen & 3)) ? 1 : 0))), __c_stmt_expr({ if (!(params->version_info.available_versionslen & 3)) { } else __assert_fail("!(params->version_info.available_versionslen & 0x3)", __FILE__, 632, __PRETTY_FUNCTION__); }));
    for (i = 0, p = params->version_info.available_versions; i < params->version_info.available_versionslen; i += (sizeof(uint32_t))) {
      p = ngtcp2_get_uint32be(&version, p);
      do {
        size_t log_nwrite;
        do {
          char * fmt_destp = (char *)((log)->buf);
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
          (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((log)), 8))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((log))->scid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((NGTCP2_LOG_EVENT_CRY)))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("remote transport_parameters version_information.available_versions[")));
          (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((i >> 2)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("]=0x")));
          (fmt_destp) = ngtcp2_fmt_write_hexw(((fmt_destp)), ((ngtcp2_fmt_hexw_init((version), (8)))));
          *fmt_destp = '\x00';
          *(&log_nwrite) = (size_t)(fmt_destp - (char *)((log)->buf));
        } while (0);
        if ((log)->log_write) {
          (log)->log_write((log)->user_data, (log)->buf, log_nwrite);
        } else {
          (log)->log_printf((log)->user_data, "%s", (log)->buf);
        }
      } while (0);
    }
  }
}

c_fn void ngtcp2_log_pkt_lost(ngtcp2_log * log, int64_t pkt_num, uint8_t type, uint8_t flags, ngtcp2_tstamp sent_ts) {
  if ((!log->log_write && !log->log_printf) || !(log->events & NGTCP2_LOG_EVENT_LDC)) {
    return;
  }
  do {
    if ((!(log)->log_write && !(log)->log_printf) || !((log)->events & (NGTCP2_LOG_EVENT_LDC))) {
      break;
    }
    do {
      size_t log_nwrite;
      do {
        char * fmt_destp = (char *)(((log))->buf);
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
        (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((log))), 8))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((log)))->scid)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_LDC))))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("pkn=")));
        (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), ((pkt_num)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" lost type=")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((strpkttype_type_flags(type, flags))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" sent_ts=")));
        (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((sent_ts)));
        *fmt_destp = '\x00';
        *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((log))->buf));
      } while (0);
      if (((log))->log_write) {
        ((log))->log_write(((log))->user_data, ((log))->buf, log_nwrite);
      } else {
        ((log))->log_printf(((log))->user_data, "%s", ((log))->buf);
      }
    } while (0);
  } while (0);
}

c_fn static void log_pkt_hd(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const char * dir) {
  if ((!log->log_write && !log->log_printf) || !(log->events & NGTCP2_LOG_EVENT_PKT)) {
    return;
  }
  if (hd->type == NGTCP2_PKT_1RTT) {
    do {
      if ((!(log)->log_write && !(log)->log_printf) || !((log)->events & (NGTCP2_LOG_EVENT_PKT))) {
        break;
      }
      do {
        size_t log_nwrite;
        do {
          char * fmt_destp = (char *)(((log))->buf);
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
          (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((log))), 8))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((log)))->scid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_PKT))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((dir)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" pkn=")));
          (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), ((hd->pkt_num)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" dcid=0x")));
          (fmt_destp) = ngtcp2_fmt_write_cid(((fmt_destp)), ((&hd->dcid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" type=")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((strpkttype(hd))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" k=")));
          (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), (((hd->flags & 4U) != 0)));
          *fmt_destp = '\x00';
          *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((log))->buf));
        } while (0);
        if (((log))->log_write) {
          ((log))->log_write(((log))->user_data, ((log))->buf, log_nwrite);
        } else {
          ((log))->log_printf(((log))->user_data, "%s", ((log))->buf);
        }
      } while (0);
    } while (0);
  } else {
    do {
      if ((!(log)->log_write && !(log)->log_printf) || !((log)->events & (NGTCP2_LOG_EVENT_PKT))) {
        break;
      }
      do {
        size_t log_nwrite;
        do {
          char * fmt_destp = (char *)(((log))->buf);
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
          (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((log))), 8))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((log)))->scid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_PKT))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((dir)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" pkn=")));
          (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), ((hd->pkt_num)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" dcid=0x")));
          (fmt_destp) = ngtcp2_fmt_write_cid(((fmt_destp)), ((&hd->dcid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" scid=0x")));
          (fmt_destp) = ngtcp2_fmt_write_cid(((fmt_destp)), ((&hd->scid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" version=0x")));
          (fmt_destp) = ngtcp2_fmt_write_hexw(((fmt_destp)), ((ngtcp2_fmt_hexw_init((hd->version), (8)))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" type=")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((strpkttype(hd))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" len=")));
          (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((hd->len)));
          *fmt_destp = '\x00';
          *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((log))->buf));
        } while (0);
        if (((log))->log_write) {
          ((log))->log_write(((log))->user_data, ((log))->buf, log_nwrite);
        } else {
          ((log))->log_printf(((log))->user_data, "%s", ((log))->buf);
        }
      } while (0);
    } while (0);
  }
}

c_fn void ngtcp2_log_rx_pkt_hd(ngtcp2_log * log, const ngtcp2_pkt_hd * hd) {
  log_pkt_hd(log, hd, "rx");
}

c_fn void ngtcp2_log_tx_pkt_hd(ngtcp2_log * log, const ngtcp2_pkt_hd * hd) {
  log_pkt_hd(log, hd, "tx");
}

c_fn uint64_t ngtcp2_log_timestamp(const ngtcp2_log * log)
  requires struct_valid(log, lean("ngtcp2_log"));
  ensures true;
{
  return (log->last_ts - log->ts) / ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL)))));
}

c_tu_end sourceTU

end Ngtcp2.Log
