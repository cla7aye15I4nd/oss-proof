import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Rtb

open C99

c_tu_begin sourceTU "lib/ngtcp2_rtb.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned int __socklen_t;

c_typedef __int64_t int64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef long ptrdiff_t;

c_typedef __socklen_t socklen_t;

c_typedef unsigned short sa_family_t;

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

c_typedef ptrdiff_t ngtcp2_ssize;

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

c_struct ngtcp2_pkt_info {
  uint8_t ecn;
} c_aligned(8);

c_typedef struct ngtcp2_pkt_info ngtcp2_pkt_info;

c_enum ngtcp2_pkt_type {
  NGTCP2_PKT_VERSION_NEGOTIATION = 128,
  NGTCP2_PKT_STATELESS_RESET = 129,
  NGTCP2_PKT_INITIAL = 16,
  NGTCP2_PKT_0RTT = 17,
  NGTCP2_PKT_HANDSHAKE = 18,
  NGTCP2_PKT_RETRY = 19,
  NGTCP2_PKT_1RTT = 64
};

c_enum ngtcp2_path_validation_result { NGTCP2_PATH_VALIDATION_RESULT_SUCCESS, NGTCP2_PATH_VALIDATION_RESULT_FAILURE, NGTCP2_PATH_VALIDATION_RESULT_ABORTED };

c_typedef enum ngtcp2_path_validation_result ngtcp2_path_validation_result;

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

c_struct ngtcp2_pkt_stateless_reset {
  uint8_t stateless_reset_token[16];
  const uint8_t * rand;
  size_t randlen;
};

c_typedef struct ngtcp2_pkt_stateless_reset ngtcp2_pkt_stateless_reset;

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

c_typedef struct sockaddr ngtcp2_sockaddr;

c_typedef struct sockaddr_in ngtcp2_sockaddr_in;

c_typedef struct in_addr ngtcp2_in_addr;

c_typedef struct sockaddr_in6 ngtcp2_sockaddr_in6;

c_typedef struct in6_addr ngtcp2_in6_addr;

c_typedef socklen_t ngtcp2_socklen;

c_union ngtcp2_sockaddr_union {
  ngtcp2_sockaddr sa;
  ngtcp2_sockaddr_in in;
  ngtcp2_sockaddr_in6 in6;
};

c_typedef union ngtcp2_sockaddr_union ngtcp2_sockaddr_union;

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

c_enum ngtcp2_cc_algo { NGTCP2_CC_ALGO_RENO = 0, NGTCP2_CC_ALGO_CUBIC = 1, NGTCP2_CC_ALGO_BBR = 2 };

c_typedef enum ngtcp2_cc_algo ngtcp2_cc_algo;

c_typedef void (*ngtcp2_printf)(void *, const char *, ...);

c_typedef void (*ngtcp2_log_write)(void *, char *, size_t);

c_struct ngtcp2_rand_ctx {
  void * native_handle;
};

c_typedef struct ngtcp2_rand_ctx ngtcp2_rand_ctx;

c_typedef void (*ngtcp2_qlog_write)(void *, uint32_t, const void *, size_t);

c_enum ngtcp2_token_type { NGTCP2_TOKEN_TYPE_UNKNOWN, NGTCP2_TOKEN_TYPE_RETRY, NGTCP2_TOKEN_TYPE_NEW_TOKEN };

c_typedef enum ngtcp2_token_type ngtcp2_token_type;

c_struct ngtcp2_settings {
  ngtcp2_qlog_write qlog_write;
  ngtcp2_cc_algo cc_algo;
  ngtcp2_tstamp initial_ts;
  ngtcp2_duration initial_rtt;
  ngtcp2_printf log_printf;
  size_t max_tx_udp_payload_size;
  const uint8_t * token;
  size_t tokenlen;
  ngtcp2_token_type token_type;
  ngtcp2_rand_ctx rand_ctx;
  uint64_t max_window;
  uint64_t max_stream_window;
  size_t ack_thresh;
  uint8_t no_tx_udp_payload_size_shaping;
  ngtcp2_duration handshake_timeout;
  const uint32_t * preferred_versions;
  size_t preferred_versionslen;
  const uint32_t * available_versions;
  size_t available_versionslen;
  uint32_t original_version;
  uint8_t no_pmtud;
  uint32_t initial_pkt_num;
  const uint16_t * pmtud_probes;
  size_t pmtud_probeslen;
  uint64_t glitch_ratelim_burst;
  uint64_t glitch_ratelim_rate;
  ngtcp2_log_write log_write;
  size_t write_stream_data_thresh;
};

c_typedef struct ngtcp2_settings ngtcp2_settings;

c_struct ngtcp2_addr {
  ngtcp2_sockaddr * addr;
  ngtcp2_socklen addrlen;
};

c_typedef struct ngtcp2_addr ngtcp2_addr;

c_struct ngtcp2_path {
  ngtcp2_addr local;
  ngtcp2_addr remote;
  void * user_data;
};

c_typedef struct ngtcp2_path ngtcp2_path;

c_struct ngtcp2_path_storage {
  ngtcp2_path path;
  ngtcp2_sockaddr_union local_addrbuf;
  ngtcp2_sockaddr_union remote_addrbuf;
};

c_typedef struct ngtcp2_path_storage ngtcp2_path_storage;

c_struct ngtcp2_crypto_md {
  void * native_handle;
};

c_typedef struct ngtcp2_crypto_md ngtcp2_crypto_md;

c_struct ngtcp2_crypto_aead {
  void * native_handle;
  size_t max_overhead;
};

c_typedef struct ngtcp2_crypto_aead ngtcp2_crypto_aead;

c_struct ngtcp2_crypto_cipher {
  void * native_handle;
};

c_typedef struct ngtcp2_crypto_cipher ngtcp2_crypto_cipher;

c_struct ngtcp2_crypto_aead_ctx {
  void * native_handle;
};

c_typedef struct ngtcp2_crypto_aead_ctx ngtcp2_crypto_aead_ctx;

c_struct ngtcp2_crypto_cipher_ctx {
  void * native_handle;
};

c_typedef struct ngtcp2_crypto_cipher_ctx ngtcp2_crypto_cipher_ctx;

c_struct ngtcp2_crypto_ctx {
  ngtcp2_crypto_aead aead;
  ngtcp2_crypto_md md;
  ngtcp2_crypto_cipher hp;
  uint64_t max_encryption;
  uint64_t max_decryption_failure;
};

c_typedef struct ngtcp2_crypto_ctx ngtcp2_crypto_ctx;

c_fwd struct ngtcp2_conn;

c_typedef struct ngtcp2_conn ngtcp2_conn;

c_typedef int (*ngtcp2_client_initial)(ngtcp2_conn *, void *);

c_typedef int (*ngtcp2_recv_client_initial)(ngtcp2_conn *, const ngtcp2_cid *, void *);

c_enum ngtcp2_encryption_level { NGTCP2_ENCRYPTION_LEVEL_INITIAL, NGTCP2_ENCRYPTION_LEVEL_HANDSHAKE, NGTCP2_ENCRYPTION_LEVEL_1RTT, NGTCP2_ENCRYPTION_LEVEL_0RTT };

c_typedef enum ngtcp2_encryption_level ngtcp2_encryption_level;

c_typedef int (*ngtcp2_recv_crypto_data)(ngtcp2_conn *, ngtcp2_encryption_level, uint64_t, const uint8_t *, size_t, void *);

c_typedef int (*ngtcp2_handshake_completed)(ngtcp2_conn *, void *);

c_typedef int (*ngtcp2_handshake_confirmed)(ngtcp2_conn *, void *);

c_typedef int (*ngtcp2_recv_version_negotiation)(ngtcp2_conn *, const ngtcp2_pkt_hd *, const uint32_t *, size_t, void *);

c_typedef int (*ngtcp2_recv_retry)(ngtcp2_conn *, const ngtcp2_pkt_hd *, void *);

c_typedef int (*ngtcp2_encrypt)(uint8_t *, const ngtcp2_crypto_aead *, const ngtcp2_crypto_aead_ctx *, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t);

c_typedef int (*ngtcp2_decrypt)(uint8_t *, const ngtcp2_crypto_aead *, const ngtcp2_crypto_aead_ctx *, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t);

c_typedef int (*ngtcp2_hp_mask)(uint8_t *, const ngtcp2_crypto_cipher *, const ngtcp2_crypto_cipher_ctx *, const uint8_t *);

c_typedef int (*ngtcp2_recv_stream_data)(ngtcp2_conn *, uint32_t, int64_t, uint64_t, const uint8_t *, size_t, void *, void *);

c_typedef int (*ngtcp2_stream_open)(ngtcp2_conn *, int64_t, void *);

c_typedef int (*ngtcp2_stream_close)(ngtcp2_conn *, uint32_t, int64_t, uint64_t, void *, void *);

c_typedef int (*ngtcp2_stream_reset)(ngtcp2_conn *, int64_t, uint64_t, uint64_t, void *, void *);

c_typedef int (*ngtcp2_acked_stream_data_offset)(ngtcp2_conn *, int64_t, uint64_t, uint64_t, void *, void *);

c_typedef int (*ngtcp2_recv_stateless_reset)(ngtcp2_conn *, const ngtcp2_pkt_stateless_reset *, void *);

c_typedef int (*ngtcp2_extend_max_streams)(ngtcp2_conn *, uint64_t, void *);

c_typedef int (*ngtcp2_extend_max_stream_data)(ngtcp2_conn *, int64_t, uint64_t, void *, void *);

c_typedef void (*ngtcp2_rand)(uint8_t *, size_t, const ngtcp2_rand_ctx *);

c_typedef int (*ngtcp2_get_new_connection_id)(ngtcp2_conn *, ngtcp2_cid *, uint8_t *, size_t, void *);

c_typedef int (*ngtcp2_remove_connection_id)(ngtcp2_conn *, const ngtcp2_cid *, void *);

c_typedef int (*ngtcp2_update_key)(ngtcp2_conn *, uint8_t *, uint8_t *, ngtcp2_crypto_aead_ctx *, uint8_t *, ngtcp2_crypto_aead_ctx *, uint8_t *, const uint8_t *, const uint8_t *, size_t, void *);

c_typedef int (*ngtcp2_begin_path_validation)(ngtcp2_conn *, uint32_t, const ngtcp2_path *, const ngtcp2_path *, void *);

c_typedef int (*ngtcp2_path_validation)(ngtcp2_conn *, uint32_t, const ngtcp2_path *, const ngtcp2_path *, ngtcp2_path_validation_result, void *);

c_typedef int (*ngtcp2_select_preferred_addr)(ngtcp2_conn *, ngtcp2_path *, const ngtcp2_preferred_addr *, void *);

c_enum ngtcp2_connection_id_status_type { NGTCP2_CONNECTION_ID_STATUS_TYPE_ACTIVATE, NGTCP2_CONNECTION_ID_STATUS_TYPE_DEACTIVATE };

c_typedef enum ngtcp2_connection_id_status_type ngtcp2_connection_id_status_type;

c_typedef int (*ngtcp2_connection_id_status)(ngtcp2_conn *, ngtcp2_connection_id_status_type, uint64_t, const ngtcp2_cid *, const uint8_t *, void *);

c_typedef int (*ngtcp2_recv_new_token)(ngtcp2_conn *, const uint8_t *, size_t, void *);

c_typedef void (*ngtcp2_delete_crypto_aead_ctx)(ngtcp2_conn *, ngtcp2_crypto_aead_ctx *, void *);

c_typedef void (*ngtcp2_delete_crypto_cipher_ctx)(ngtcp2_conn *, ngtcp2_crypto_cipher_ctx *, void *);

c_typedef int (*ngtcp2_recv_datagram)(ngtcp2_conn *, uint32_t, const uint8_t *, size_t, void *);

c_typedef int (*ngtcp2_ack_datagram)(ngtcp2_conn *, uint64_t, void *);

c_typedef int (*ngtcp2_lost_datagram)(ngtcp2_conn *, uint64_t, void *);

c_typedef int (*ngtcp2_get_path_challenge_data)(ngtcp2_conn *, uint8_t *, void *);

c_typedef int (*ngtcp2_stream_stop_sending)(ngtcp2_conn *, int64_t, uint64_t, void *, void *);

c_typedef int (*ngtcp2_recv_stop_sending)(ngtcp2_conn *, int64_t, uint64_t, void *, void *);

c_typedef int (*ngtcp2_version_negotiation)(ngtcp2_conn *, uint32_t, const ngtcp2_cid *, void *);

c_typedef int (*ngtcp2_recv_key)(ngtcp2_conn *, ngtcp2_encryption_level, void *);

c_typedef int (*ngtcp2_tls_early_data_rejected)(ngtcp2_conn *, void *);

c_typedef int (*ngtcp2_recv_stateless_reset2)(ngtcp2_conn *, const ngtcp2_pkt_stateless_reset2 *, void *);

c_typedef int (*ngtcp2_get_new_connection_id2)(ngtcp2_conn *, ngtcp2_cid *, ngtcp2_stateless_reset_token *, size_t, void *);

c_typedef int (*ngtcp2_connection_id_status2)(ngtcp2_conn *, ngtcp2_connection_id_status_type, uint64_t, const ngtcp2_cid *, const ngtcp2_stateless_reset_token *, void *);

c_struct ngtcp2_path_challenge_data {
  uint8_t data[8];
};

c_typedef struct ngtcp2_path_challenge_data ngtcp2_path_challenge_data;

c_typedef int (*ngtcp2_get_path_challenge_data2)(ngtcp2_conn *, ngtcp2_path_challenge_data *, void *);

c_typedef int (*ngtcp2_stream_close2)(ngtcp2_conn *, uint32_t, int64_t, uint64_t, uint64_t, void *, void *);

c_typedef int (*ngtcp2_extend_max_data)(ngtcp2_conn *, uint64_t, void *);

c_struct ngtcp2_callbacks {
  ngtcp2_client_initial client_initial;
  ngtcp2_recv_client_initial recv_client_initial;
  ngtcp2_recv_crypto_data recv_crypto_data;
  ngtcp2_handshake_completed handshake_completed;
  ngtcp2_recv_version_negotiation recv_version_negotiation;
  ngtcp2_encrypt encrypt;
  ngtcp2_decrypt decrypt;
  ngtcp2_hp_mask hp_mask;
  ngtcp2_recv_stream_data recv_stream_data;
  ngtcp2_acked_stream_data_offset acked_stream_data_offset;
  ngtcp2_stream_open stream_open;
  ngtcp2_stream_close stream_close;
  ngtcp2_recv_stateless_reset recv_stateless_reset;
  ngtcp2_recv_retry recv_retry;
  ngtcp2_extend_max_streams extend_max_local_streams_bidi;
  ngtcp2_extend_max_streams extend_max_local_streams_uni;
  ngtcp2_rand rand;
  ngtcp2_get_new_connection_id get_new_connection_id;
  ngtcp2_remove_connection_id remove_connection_id;
  ngtcp2_update_key update_key;
  ngtcp2_path_validation path_validation;
  ngtcp2_select_preferred_addr select_preferred_addr;
  ngtcp2_stream_reset stream_reset;
  ngtcp2_extend_max_streams extend_max_remote_streams_bidi;
  ngtcp2_extend_max_streams extend_max_remote_streams_uni;
  ngtcp2_extend_max_stream_data extend_max_stream_data;
  ngtcp2_connection_id_status dcid_status;
  ngtcp2_handshake_confirmed handshake_confirmed;
  ngtcp2_recv_new_token recv_new_token;
  ngtcp2_delete_crypto_aead_ctx delete_crypto_aead_ctx;
  ngtcp2_delete_crypto_cipher_ctx delete_crypto_cipher_ctx;
  ngtcp2_recv_datagram recv_datagram;
  ngtcp2_ack_datagram ack_datagram;
  ngtcp2_lost_datagram lost_datagram;
  ngtcp2_get_path_challenge_data get_path_challenge_data;
  ngtcp2_stream_stop_sending stream_stop_sending;
  ngtcp2_version_negotiation version_negotiation;
  ngtcp2_recv_key recv_rx_key;
  ngtcp2_recv_key recv_tx_key;
  ngtcp2_tls_early_data_rejected tls_early_data_rejected;
  ngtcp2_begin_path_validation begin_path_validation;
  ngtcp2_recv_stateless_reset2 recv_stateless_reset2;
  ngtcp2_get_new_connection_id2 get_new_connection_id2;
  ngtcp2_connection_id_status2 dcid_status2;
  ngtcp2_get_path_challenge_data2 get_path_challenge_data2;
  ngtcp2_recv_stop_sending recv_stop_sending;
  ngtcp2_stream_close2 stream_close2;
  ngtcp2_extend_max_data extend_max_data;
};

c_typedef struct ngtcp2_callbacks ngtcp2_callbacks;

c_struct ngtcp2_cid_token3 {
  uint64_t seq;
  ngtcp2_cid cid;
  ngtcp2_stateless_reset_token token;
  uint8_t token_present;
};

c_typedef struct ngtcp2_cid_token3 ngtcp2_cid_token3;

c_proto size_t ngtcp2_conn_get_path_max_tx_udp_payload_size2(const ngtcp2_conn * conn);

c_enum ngtcp2_ccerr_type {
  NGTCP2_CCERR_TYPE_TRANSPORT,
  NGTCP2_CCERR_TYPE_APPLICATION,
  NGTCP2_CCERR_TYPE_VERSION_NEGOTIATION,
  NGTCP2_CCERR_TYPE_IDLE_CLOSE,
  NGTCP2_CCERR_TYPE_DROP_CONN,
  NGTCP2_CCERR_TYPE_RETRY
};

c_typedef enum ngtcp2_ccerr_type ngtcp2_ccerr_type;

c_struct ngtcp2_ccerr {
  ngtcp2_ccerr_type type;
  uint64_t error_code;
  uint64_t frame_type;
  const uint8_t * reason;
  size_t reasonlen;
};

c_typedef struct ngtcp2_ccerr ngtcp2_ccerr;

c_fwd struct ngtcp2_pcg32;

c_typedef struct ngtcp2_pcg32 ngtcp2_pcg32;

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

c_fwd struct ngtcp2_pkt_chain;

c_typedef struct ngtcp2_pkt_chain ngtcp2_pkt_chain;

c_struct ngtcp2_pkt_chain {
  ngtcp2_path_storage path;
  ngtcp2_pkt_info pi;
  ngtcp2_pkt_chain * next;
  uint8_t * pkt;
  size_t pktlen;
  size_t dgramlen;
  ngtcp2_tstamp ts;
};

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

c_fwd struct ngtcp2_buf_chain;

c_typedef struct ngtcp2_buf_chain ngtcp2_buf_chain;

c_struct ngtcp2_buf_chain {
  ngtcp2_buf_chain * next;
  ngtcp2_buf buf;
};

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

c_proto int ngtcp2_balloc_get(ngtcp2_balloc * balloc, void * * pbuf, size_t n);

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

c_proto ngtcp2_opl_entry * ngtcp2_opl_pop(ngtcp2_opl * opl);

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

c_proto void ngtcp2_mem_free(const ngtcp2_mem * mem, void * ptr);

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

c_proto ngtcp2_range ngtcp2_range_intersect(const ngtcp2_range * a, const ngtcp2_range * b);

c_proto uint64_t ngtcp2_range_len(const ngtcp2_range * r);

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

c_typedef int (*ngtcp2_ksl_compar)(const ngtcp2_ksl_key *, const ngtcp2_ksl_key *);

c_fwd struct ngtcp2_ksl;

c_typedef struct ngtcp2_ksl ngtcp2_ksl;

c_typedef size_t (*ngtcp2_ksl_search)(const ngtcp2_ksl *, ngtcp2_ksl_blk *, const ngtcp2_ksl_key *);

c_fwd struct ngtcp2_ksl_it;

c_typedef struct ngtcp2_ksl_it ngtcp2_ksl_it;

c_struct ngtcp2_ksl_it {
  ngtcp2_ksl_blk * blk;
  size_t i;
};

c_struct ngtcp2_ksl {
  ngtcp2_objalloc blkalloc;
  ngtcp2_ksl_blk * root;
  ngtcp2_ksl_blk * front;
  ngtcp2_ksl_blk * back;
  ngtcp2_ksl_compar compar;
  ngtcp2_ksl_search search;
  size_t n;
  size_t keylen;
  size_t aligned_keylen;
};

c_proto void ngtcp2_ksl_init(ngtcp2_ksl * ksl, ngtcp2_ksl_compar compar, ngtcp2_ksl_search search, size_t keylen, const ngtcp2_mem * mem);

c_proto void ngtcp2_ksl_free(ngtcp2_ksl * ksl);

c_proto int ngtcp2_ksl_insert(ngtcp2_ksl * ksl, ngtcp2_ksl_it * it, const ngtcp2_ksl_key * key, void * data);

c_proto int ngtcp2_ksl_remove_hint(ngtcp2_ksl * ksl, ngtcp2_ksl_it * it, const ngtcp2_ksl_it * hint, const ngtcp2_ksl_key * key);

c_proto ngtcp2_ksl_it ngtcp2_ksl_lower_bound(const ngtcp2_ksl * ksl, const ngtcp2_ksl_key * key);

c_proto ngtcp2_ksl_it ngtcp2_ksl_begin(const ngtcp2_ksl * ksl);

c_proto ngtcp2_ksl_it ngtcp2_ksl_end(const ngtcp2_ksl * ksl);

c_proto size_t ngtcp2_ksl_len(const ngtcp2_ksl * ksl);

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

c_proto void ngtcp2_ksl_it_prev(ngtcp2_ksl_it * it);

c_fn static inline int ngtcp2_ksl_it_end(const ngtcp2_ksl_it * it) {
  return it->blk->n == it->i && it->blk->next == ((void *)0);
}

c_proto int ngtcp2_ksl_it_begin(const ngtcp2_ksl_it * it);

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

c_proto size_t ngtcp2_ksl_int64_greater_search(const ngtcp2_ksl * ksl, ngtcp2_ksl_blk * blk, const ngtcp2_ksl_key * key);

c_struct ngtcp2_pq_entry {
  size_t index;
};

c_typedef struct ngtcp2_pq_entry ngtcp2_pq_entry;

c_typedef int (*ngtcp2_pq_less)(const ngtcp2_pq_entry *, const ngtcp2_pq_entry *);

c_struct ngtcp2_pq {
  ngtcp2_pq_entry * * q;
  const ngtcp2_mem * mem;
  size_t length;
  size_t capacity;
  ngtcp2_pq_less less;
};

c_typedef struct ngtcp2_pq ngtcp2_pq;

c_enum ngtcp2_pktns_id { NGTCP2_PKTNS_ID_INITIAL, NGTCP2_PKTNS_ID_HANDSHAKE, NGTCP2_PKTNS_ID_APPLICATION, NGTCP2_PKTNS_ID_MAX };

c_typedef enum ngtcp2_pktns_id ngtcp2_pktns_id;

c_fwd struct ngtcp2_pktns;

c_typedef struct ngtcp2_pktns ngtcp2_pktns;

c_fwd struct ngtcp2_log;

c_typedef struct ngtcp2_log ngtcp2_log;

c_fwd struct ngtcp2_qlog;

c_typedef struct ngtcp2_qlog ngtcp2_qlog;

c_fwd struct ngtcp2_strm;

c_typedef struct ngtcp2_strm ngtcp2_strm;

c_fwd struct ngtcp2_rst;

c_typedef struct ngtcp2_rst ngtcp2_rst;

c_fwd struct ngtcp2_cc;

c_typedef struct ngtcp2_cc ngtcp2_cc;

c_fwd struct ngtcp2_conn_stat;

c_typedef struct ngtcp2_conn_stat ngtcp2_conn_stat;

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

c_proto ngtcp2_rtb_entry * ngtcp2_objalloc_rtb_entry_get(ngtcp2_objalloc * objalloc);

c_proto ngtcp2_rtb_entry * ngtcp2_objalloc_rtb_entry_len_get(ngtcp2_objalloc * objalloc, size_t len);

c_fn static inline void ngtcp2_objalloc_rtb_entry_release(ngtcp2_objalloc * objalloc, ngtcp2_rtb_entry * obj) {
  ngtcp2_opl_push(&objalloc->opl, &obj->oplent);
}

c_proto int ngtcp2_rtb_entry_objalloc_new(ngtcp2_rtb_entry * * pent, const ngtcp2_pkt_hd * hd, ngtcp2_frame_chain * frc, ngtcp2_tstamp ts, size_t pktlen, uint16_t flags, ngtcp2_objalloc * objalloc);

c_proto void ngtcp2_rtb_entry_objalloc_del(ngtcp2_rtb_entry * ent, ngtcp2_objalloc * objalloc, ngtcp2_objalloc * frc_objalloc, const ngtcp2_mem * mem);

c_struct ngtcp2_rtb {
  ngtcp2_objalloc * frc_objalloc;
  ngtcp2_objalloc * rtb_entry_objalloc;
  ngtcp2_ksl ents;
  ngtcp2_rst * rst;
  ngtcp2_cc * cc;
  ngtcp2_log * log;
  ngtcp2_qlog * qlog;
  const ngtcp2_mem * mem;
  int64_t largest_acked_tx_pkt_num;
  size_t num_ack_eliciting;
  size_t num_retransmittable;
  size_t num_pto_eliciting;
  size_t probe_pkt_left;
  int64_t cc_pkt_num;
  uint64_t cc_bytes_in_flight;
  size_t num_lost_pkts;
  size_t num_lost_ignore_pkts;
  int64_t pto_reclaim_pkt_num;
};

c_typedef struct ngtcp2_rtb ngtcp2_rtb;

c_proto void ngtcp2_rtb_init(ngtcp2_rtb * rtb, ngtcp2_rst * rst, ngtcp2_cc * cc, int64_t cc_pkt_num, ngtcp2_log * log, ngtcp2_qlog * qlog, ngtcp2_objalloc * rtb_entry_objalloc, ngtcp2_objalloc * frc_objalloc, const ngtcp2_mem * mem);

c_proto void ngtcp2_rtb_free(ngtcp2_rtb * rtb);

c_proto int ngtcp2_rtb_add(ngtcp2_rtb * rtb, ngtcp2_rtb_entry * ent, ngtcp2_conn_stat * cstat, int has_retained_lost_pkts);

c_proto ngtcp2_ksl_it ngtcp2_rtb_head(const ngtcp2_rtb * rtb);

c_proto ngtcp2_ssize ngtcp2_rtb_recv_ack(ngtcp2_rtb * rtb, const ngtcp2_ack * fr, ngtcp2_conn_stat * cstat, ngtcp2_conn * conn, ngtcp2_pktns * pktns, ngtcp2_tstamp pkt_ts, ngtcp2_tstamp ts);

c_proto int ngtcp2_rtb_detect_lost_pkt(ngtcp2_rtb * rtb, ngtcp2_conn * conn, ngtcp2_pktns * pktns, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts);

c_proto void ngtcp2_rtb_remove_expired_lost_pkt(ngtcp2_rtb * rtb, ngtcp2_duration timeout, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts);

c_proto ngtcp2_tstamp ngtcp2_rtb_lost_pkt_ts(const ngtcp2_rtb * rtb);

c_proto int ngtcp2_rtb_reclaim_on_retry(ngtcp2_rtb * rtb, ngtcp2_conn * conn, ngtcp2_pktns * pktns, ngtcp2_conn_stat * cstat);

c_proto void ngtcp2_rtb_remove_early_data(ngtcp2_rtb * rtb, ngtcp2_conn_stat * cstat);

c_proto int ngtcp2_rtb_empty(const ngtcp2_rtb * rtb);

c_proto void ngtcp2_rtb_reset_cc_state(ngtcp2_rtb * rtb, int64_t cc_pkt_num);

c_proto void ngtcp2_rtb_remove_excessive_lost_pkt(ngtcp2_rtb * rtb, size_t n, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts);

c_proto ngtcp2_ssize ngtcp2_rtb_reclaim_on_pto(ngtcp2_rtb * rtb, ngtcp2_conn * conn, ngtcp2_pktns * pktns, size_t num_pkts);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_struct ngtcp2_crypto_km {
  ngtcp2_vec secret;
  ngtcp2_crypto_aead_ctx aead_ctx;
  ngtcp2_vec iv;
  int64_t pkt_num;
  uint64_t use_count;
  uint8_t flags;
};

c_typedef struct ngtcp2_crypto_km ngtcp2_crypto_km;

c_struct ngtcp2_crypto_cc {
  ngtcp2_crypto_aead aead;
  ngtcp2_crypto_cipher hp;
  ngtcp2_crypto_km * ckm;
  ngtcp2_crypto_cipher_ctx hp_ctx;
  ngtcp2_encrypt encrypt;
  ngtcp2_decrypt decrypt;
  ngtcp2_hp_mask hp_mask;
};

c_typedef struct ngtcp2_crypto_cc ngtcp2_crypto_cc;

c_struct ngtcp2_ringbuf {
  uint8_t * buf;
  const ngtcp2_mem * mem;
  size_t mask;
  size_t size;
  size_t first;
  size_t len;
};

c_typedef struct ngtcp2_ringbuf ngtcp2_ringbuf;

c_proto void ngtcp2_ringbuf_buf_init(ngtcp2_ringbuf * rb, size_t nmemb, size_t size, uint8_t * buf, const ngtcp2_mem * mem);

c_fn static inline size_t ngtcp2_ringbuf_len(const ngtcp2_ringbuf * rb) {
  return rb->len;
}

c_struct ngtcp2_acktr_ack_entry {
  int64_t largest_ack;
  int64_t pkt_num;
};

c_typedef struct ngtcp2_acktr_ack_entry ngtcp2_acktr_ack_entry;

c_struct ngtcp2_static_ringbuf_acks {
  ngtcp2_ringbuf rb;
  uint8_t buf[512];
};

c_typedef struct ngtcp2_static_ringbuf_acks ngtcp2_static_ringbuf_acks;

c_fn static inline void ngtcp2_static_ringbuf_acks_init(ngtcp2_static_ringbuf_acks * srb) {
  ngtcp2_ringbuf_buf_init(&srb->rb, (32), ((sizeof(ngtcp2_acktr_ack_entry))), srb->buf, ((void *)0));
}

c_struct ngtcp2_acktr {
  ngtcp2_static_ringbuf_acks acks;
  ngtcp2_ksl ents;
  ngtcp2_log * log;
  ngtcp2_tstamp first_unacked_ts;
  size_t rx_npkt;
  int64_t max_pkt_num;
  ngtcp2_tstamp max_pkt_ts;
  struct {
    size_t ect0;
    size_t ect1;
    size_t ce;
    struct {
      uint64_t ect0;
      uint64_t ect1;
      uint64_t ce;
    } ack;
  } ecn;
  uint16_t flags;
};

c_typedef struct ngtcp2_acktr ngtcp2_acktr;

c_struct ngtcp2_rob {
  ngtcp2_ksl gapksl;
  ngtcp2_ksl dataksl;
  const ngtcp2_mem * mem;
  size_t chunk;
};

c_typedef struct ngtcp2_rob ngtcp2_rob;

c_typedef uint64_t ngtcp2_map_key_type;

c_struct ngtcp2_map {
  ngtcp2_map_key_type * keys;
  size_t * psl;
  void * * data;
  const ngtcp2_mem * mem;
  uint64_t seed;
  size_t size;
  size_t hashbits;
};

c_typedef struct ngtcp2_map ngtcp2_map;

c_struct ngtcp2_gaptr {
  ngtcp2_ksl gap;
  const ngtcp2_mem * mem;
};

c_typedef struct ngtcp2_gaptr ngtcp2_gaptr;

c_struct ngtcp2_strm {
  union {
    struct {
      ngtcp2_pq_entry pe;
      uint64_t cycle;
      ngtcp2_objalloc * frc_objalloc;
      struct {
        ngtcp2_gaptr * acked_offset;
        uint64_t cont_acked_offset;
        ngtcp2_ksl * streamfrq;
        uint64_t offset;
        uint64_t max_offset;
        uint64_t last_blocked_offset;
        ngtcp2_tstamp last_max_stream_data_ts;
        size_t loss_count;
        int64_t last_lost_pkt_num;
        uint64_t stop_sending_app_error_code;
        uint64_t reset_stream_app_error_code;
      } tx;
      struct {
        ngtcp2_rob * rob;
        uint64_t cont_offset;
        uint64_t last_offset;
        uint64_t max_offset;
        uint64_t unsent_max_offset;
        uint64_t window;
        uint64_t app_error_code;
      } rx;
      const ngtcp2_mem * mem;
      int64_t stream_id;
      void * stream_user_data;
      uint64_t app_error_code;
      uint32_t flags;
    } ;
    ngtcp2_opl_entry oplent;
  } ;
};

c_proto int ngtcp2_strm_streamfrq_push(ngtcp2_strm * strm, ngtcp2_frame_chain * frc);

c_proto ngtcp2_range ngtcp2_strm_get_unacked_range_after(const ngtcp2_strm * strm, uint64_t offset);

c_proto uint64_t ngtcp2_strm_get_acked_offset(const ngtcp2_strm * strm);

c_proto int ngtcp2_strm_ack_data(ngtcp2_strm * strm, uint64_t offset, uint64_t len);

c_proto int ngtcp2_strm_require_retransmit_reset_stream(const ngtcp2_strm * strm);

c_proto int ngtcp2_strm_require_retransmit_stop_sending(const ngtcp2_strm * strm);

c_proto int ngtcp2_strm_require_retransmit_max_stream_data(const ngtcp2_strm * strm, const ngtcp2_max_stream_data * fr);

c_proto int ngtcp2_strm_require_retransmit_stream_data_blocked(const ngtcp2_strm * strm, const ngtcp2_stream_data_blocked * fr);

c_struct ngtcp2_idtr {
  ngtcp2_gaptr gap;
};

c_typedef struct ngtcp2_idtr ngtcp2_idtr;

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

c_proto void ngtcp2_log_pkt_lost(ngtcp2_log * log, int64_t pkt_num, uint8_t type, uint8_t flags, ngtcp2_tstamp sent_ts);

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

c_typedef struct ngtcp2_conn_stat ngtcp2_conn_stat;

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

c_proto ngtcp2_cc_pkt * ngtcp2_cc_pkt_init(ngtcp2_cc_pkt * pkt, int64_t pkt_num, size_t pktlen, ngtcp2_pktns_id pktns_id, ngtcp2_tstamp sent_ts, uint64_t lost, uint64_t tx_in_flight, int is_app_limited);

c_struct ngtcp2_cc_reno {
  ngtcp2_cc cc;
  uint64_t pending_add;
};

c_typedef struct ngtcp2_cc_reno ngtcp2_cc_reno;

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

c_struct ngtcp2_dcid {
  uint64_t seq;
  ngtcp2_cid cid;
  ngtcp2_path_storage ps;
  ngtcp2_tstamp retired_ts;
  ngtcp2_tstamp bound_ts;
  uint64_t bytes_sent;
  uint64_t bytes_recv;
  size_t max_udp_payload_size;
  uint64_t scid_seq;
  uint8_t flags;
  ngtcp2_stateless_reset_token token;
};

c_typedef struct ngtcp2_dcid ngtcp2_dcid;

c_struct ngtcp2_path_history_entry {
  ngtcp2_path_storage ps;
  size_t max_udp_payload_size;
  ngtcp2_tstamp ts;
};

c_typedef struct ngtcp2_path_history_entry ngtcp2_path_history_entry;

c_struct ngtcp2_pv_entry {
  ngtcp2_tstamp expiry;
  uint8_t flags;
  ngtcp2_path_challenge_data data;
};

c_typedef struct ngtcp2_pv_entry ngtcp2_pv_entry;

c_fwd struct ngtcp2_pv;

c_typedef struct ngtcp2_pv ngtcp2_pv;

c_struct ngtcp2_static_ringbuf_pv_ents {
  ngtcp2_ringbuf rb;
  uint8_t buf[192];
};

c_typedef struct ngtcp2_static_ringbuf_pv_ents ngtcp2_static_ringbuf_pv_ents;

c_fn static inline void ngtcp2_static_ringbuf_pv_ents_init(ngtcp2_static_ringbuf_pv_ents * srb) {
  ngtcp2_ringbuf_buf_init(&srb->rb, (8), ((sizeof(ngtcp2_pv_entry))), srb->buf, ((void *)0));
}

c_struct ngtcp2_pv {
  const ngtcp2_mem * mem;
  ngtcp2_log * log;
  ngtcp2_dcid dcid;
  ngtcp2_dcid fallback_dcid;
  ngtcp2_static_ringbuf_pv_ents ents;
  ngtcp2_duration timeout;
  ngtcp2_duration fallback_pto;
  ngtcp2_tstamp started_ts;
  size_t round;
  size_t probe_pkt_left;
  uint8_t flags;
};

c_struct ngtcp2_pmtud {
  const ngtcp2_mem * mem;
  size_t mtu_idx;
  size_t num_pkts_sent;
  ngtcp2_tstamp expiry;
  int64_t tx_pkt_num;
  size_t max_udp_payload_size;
  size_t hard_max_udp_payload_size;
  size_t min_fail_udp_payload_size;
  const uint16_t * probes;
  size_t probeslen;
};

c_typedef struct ngtcp2_pmtud ngtcp2_pmtud;

c_proto void ngtcp2_pmtud_probe_success(ngtcp2_pmtud * pmtud, size_t payloadlen);

c_proto int ngtcp2_pmtud_finished(ngtcp2_pmtud * pmtud);

c_struct ngtcp2_ppe {
  ngtcp2_buf buf;
  ngtcp2_crypto_cc * cc;
  size_t dgram_offset;
  size_t hdlen;
  size_t len_offset;
  size_t pkt_num_offset;
  size_t pkt_numlen;
  int64_t pkt_num;
  uint8_t nonce[32];
};

c_typedef struct ngtcp2_ppe ngtcp2_ppe;

c_struct ngtcp2_qlog {
  ngtcp2_qlog_write write;
  ngtcp2_tstamp ts;
  ngtcp2_tstamp last_ts;
  ngtcp2_buf buf;
  void * user_data;
};

c_proto void ngtcp2_qlog_pkt_lost(ngtcp2_qlog * qlog, ngtcp2_rtb_entry * ent);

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

c_proto void ngtcp2_rst_reset_rate_sample(ngtcp2_rst * rst, ngtcp2_conn_stat * cstat);

c_proto void ngtcp2_rst_on_pkt_sent(ngtcp2_rst * rst, ngtcp2_rtb_entry * ent, const ngtcp2_conn_stat * cstat, int has_retained_lost_pkts);

c_proto void ngtcp2_rst_on_ack_recv(ngtcp2_rst * rst, ngtcp2_conn_stat * cstat);

c_proto void ngtcp2_rst_update_rate_sample(ngtcp2_rst * rst, const ngtcp2_rtb_entry * ent, ngtcp2_tstamp ts);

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

c_struct ngtcp2_static_ringbuf_dcid_bound {
  ngtcp2_ringbuf rb;
  uint8_t buf[832];
};

c_typedef struct ngtcp2_static_ringbuf_dcid_bound ngtcp2_static_ringbuf_dcid_bound;

c_fn static inline void ngtcp2_static_ringbuf_dcid_bound_init(ngtcp2_static_ringbuf_dcid_bound * srb) {
  ngtcp2_ringbuf_buf_init(&srb->rb, (4), ((sizeof(ngtcp2_dcid))), srb->buf, ((void *)0));
}

c_struct ngtcp2_static_ringbuf_dcid_unused {
  ngtcp2_ringbuf rb;
  uint8_t buf[1664];
};

c_typedef struct ngtcp2_static_ringbuf_dcid_unused ngtcp2_static_ringbuf_dcid_unused;

c_fn static inline void ngtcp2_static_ringbuf_dcid_unused_init(ngtcp2_static_ringbuf_dcid_unused * srb) {
  ngtcp2_ringbuf_buf_init(&srb->rb, (8), ((sizeof(ngtcp2_dcid))), srb->buf, ((void *)0));
}

c_struct ngtcp2_static_ringbuf_dcid_retired {
  ngtcp2_ringbuf rb;
  uint8_t buf[416];
};

c_typedef struct ngtcp2_static_ringbuf_dcid_retired ngtcp2_static_ringbuf_dcid_retired;

c_fn static inline void ngtcp2_static_ringbuf_dcid_retired_init(ngtcp2_static_ringbuf_dcid_retired * srb) {
  ngtcp2_ringbuf_buf_init(&srb->rb, (2), ((sizeof(ngtcp2_dcid))), srb->buf, ((void *)0));
}

c_struct ngtcp2_dcidtr {
  ngtcp2_static_ringbuf_dcid_unused unused;
  ngtcp2_static_ringbuf_dcid_bound bound;
  ngtcp2_static_ringbuf_dcid_retired retired;
  struct {
    uint64_t seqs[16];
    size_t len;
  } retire_unacked;
  struct {
    ngtcp2_cid_token3 cid_tokens[8];
    size_t len;
  } active;
};

c_typedef struct ngtcp2_dcidtr ngtcp2_dcidtr;

c_proto void ngtcp2_dcidtr_untrack_retired_seq(ngtcp2_dcidtr * dtr, uint64_t seq);

c_struct ngtcp2_pcg32 {
  uint64_t state;
};

c_struct ngtcp2_ratelim {
  uint64_t burst;
  uint64_t rate;
  uint64_t tokens;
  uint64_t carry;
  ngtcp2_tstamp ts;
};

c_typedef struct ngtcp2_ratelim ngtcp2_ratelim;

c_typedef enum { NGTCP2_CS_CLIENT_INITIAL, NGTCP2_CS_CLIENT_WAIT_HANDSHAKE, NGTCP2_CS_SERVER_INITIAL, NGTCP2_CS_SERVER_WAIT_HANDSHAKE, NGTCP2_CS_POST_HANDSHAKE, NGTCP2_CS_CLOSING, NGTCP2_CS_DRAINING } ngtcp2_conn_state;

c_struct ngtcp2_path_challenge_entry {
  ngtcp2_path_storage ps;
  ngtcp2_path_challenge_data data;
};

c_typedef struct ngtcp2_path_challenge_entry ngtcp2_path_challenge_entry;

c_struct ngtcp2_pktns {
  struct {
    int64_t last_pkt_num;
    struct {
      int64_t next_pkt_num;
      int64_t exponent;
    } skip_pkt;
    ngtcp2_frame_chain * frq;
    ngtcp2_tstamp non_ack_pkt_start_ts;
    struct {
      size_t ect0;
      int64_t start_pkt_num;
      size_t validation_pkt_sent;
      size_t validation_pkt_lost;
    } ecn;
  } tx;
  struct {
    ngtcp2_gaptr pngap;
    int64_t max_ack_eliciting_pkt_num;
    ngtcp2_pkt_chain * buffed_pkts;
  } rx;
  struct {
    struct {
      uint64_t offset;
      ngtcp2_crypto_km * ckm;
      ngtcp2_crypto_cipher_ctx hp_ctx;
      ngtcp2_buf_chain * data;
    } tx;
    struct {
      ngtcp2_crypto_km * ckm;
      ngtcp2_crypto_cipher_ctx hp_ctx;
    } rx;
    ngtcp2_strm strm;
    ngtcp2_crypto_ctx ctx;
  } crypto;
  ngtcp2_acktr acktr;
  ngtcp2_rtb rtb;
  ngtcp2_pktns_id id;
};

c_enum ngtcp2_ecn_state { NGTCP2_ECN_STATE_TESTING, NGTCP2_ECN_STATE_UNKNOWN, NGTCP2_ECN_STATE_FAILED, NGTCP2_ECN_STATE_CAPABLE };

c_typedef enum ngtcp2_ecn_state ngtcp2_ecn_state;

c_struct ngtcp2_early_transport_params {
  uint64_t initial_max_streams_bidi;
  uint64_t initial_max_streams_uni;
  uint64_t initial_max_stream_data_bidi_local;
  uint64_t initial_max_stream_data_bidi_remote;
  uint64_t initial_max_stream_data_uni;
  uint64_t initial_max_data;
  uint64_t active_connection_id_limit;
  uint64_t max_datagram_frame_size;
};

c_typedef struct ngtcp2_early_transport_params ngtcp2_early_transport_params;

c_struct ngtcp2_frame_counts {
  size_t crypto;
  size_t stream;
};

c_typedef struct ngtcp2_frame_counts ngtcp2_frame_counts;

c_struct ngtcp2_static_ringbuf_path_challenge {
  ngtcp2_ringbuf rb;
  uint8_t buf[416];
};

c_typedef struct ngtcp2_static_ringbuf_path_challenge ngtcp2_static_ringbuf_path_challenge;

c_fn static inline void ngtcp2_static_ringbuf_path_challenge_init(ngtcp2_static_ringbuf_path_challenge * srb) {
  ngtcp2_ringbuf_buf_init(&srb->rb, (4), ((sizeof(ngtcp2_path_challenge_entry))), srb->buf, ((void *)0));
}

c_struct ngtcp2_static_ringbuf_path_history {
  ngtcp2_ringbuf rb;
  uint8_t buf[448];
};

c_typedef struct ngtcp2_static_ringbuf_path_history ngtcp2_static_ringbuf_path_history;

c_fn static inline void ngtcp2_static_ringbuf_path_history_init(ngtcp2_static_ringbuf_path_history * srb) {
  ngtcp2_ringbuf_buf_init(&srb->rb, (4), ((sizeof(ngtcp2_path_history_entry))), srb->buf, ((void *)0));
}

c_fn static inline void ngtcp2_objalloc_strm_init(ngtcp2_objalloc * objalloc, size_t nmemb, const ngtcp2_mem * mem) {
  ngtcp2_objalloc_init(objalloc, (((sizeof(ngtcp2_strm)) + 15U) & ~(size_t)15U) * nmemb, mem);
}

c_fn static inline void ngtcp2_objalloc_strm_release(ngtcp2_objalloc * objalloc, ngtcp2_strm * obj) {
  ngtcp2_opl_push(&objalloc->opl, &obj->oplent);
}

c_struct ngtcp2_conn {
  ngtcp2_objalloc frc_objalloc;
  ngtcp2_objalloc rtb_entry_objalloc;
  ngtcp2_objalloc strm_objalloc;
  ngtcp2_conn_state state;
  ngtcp2_callbacks callbacks;
  ngtcp2_cid rcid;
  ngtcp2_cid oscid;
  ngtcp2_cid retry_scid;
  ngtcp2_sockaddr_union hs_local_addr;
  ngtcp2_sockaddr_union hs_remote_addr;
  ngtcp2_pktns * in_pktns;
  ngtcp2_pktns * hs_pktns;
  ngtcp2_pktns pktns;
  struct {
    ngtcp2_dcid current;
    ngtcp2_dcidtr dtr;
    ngtcp2_gaptr seqgap;
    uint64_t retire_prior_to;
  } dcid;
  struct {
    ngtcp2_ksl set;
    ngtcp2_pq used;
    uint64_t last_seq;
    size_t num_retired;
    size_t num_in_flight;
  } scid;
  struct {
    ngtcp2_pq strmq;
    uint64_t offset;
    uint64_t max_offset;
    uint64_t last_blocked_offset;
    ngtcp2_tstamp last_max_data_ts;
    struct {
      uint64_t max_streams;
      int64_t next_stream_id;
    } bidi;
    struct {
      uint64_t max_streams;
      int64_t next_stream_id;
    } uni;
    struct {
      ngtcp2_tstamp validation_start_ts;
      size_t dgram_sent;
      ngtcp2_ecn_state state;
    } ecn;
    struct {
      size_t pktlen;
      ngtcp2_tstamp next_ts;
      ngtcp2_duration compensation;
    } pacing;
    struct {
      uint64_t next_seq;
    } token;
  } tx;
  struct {
    uint64_t unsent_max_offset;
    uint64_t offset;
    uint64_t max_offset;
    uint64_t window;
    ngtcp2_static_ringbuf_path_challenge path_challenge;
    ngtcp2_ccerr ccerr;
    struct {
      uint64_t unsent_max_streams;
      uint64_t max_streams;
    } bidi;
    struct {
      uint64_t unsent_max_streams;
      uint64_t max_streams;
    } uni;
  } rx;
  struct {
    ngtcp2_crypto_km * ckm;
    ngtcp2_crypto_cipher_ctx hp_ctx;
    ngtcp2_crypto_ctx ctx;
    ngtcp2_tstamp discard_started_ts;
    ngtcp2_early_transport_params transport_params;
  } early;
  struct {
    ngtcp2_settings settings;
    ngtcp2_transport_params transport_params;
  } local;
  struct {
    ngtcp2_transport_params * transport_params;
    ngtcp2_transport_params * pending_transport_params;
  } remote;
  struct {
    ngtcp2_idtr idtr;
  } bidi;
  struct {
    ngtcp2_idtr idtr;
  } uni;
  struct {
    struct {
      ngtcp2_crypto_km * new_tx_ckm;
      ngtcp2_crypto_km * new_rx_ckm;
      ngtcp2_crypto_km * old_rx_ckm;
      ngtcp2_tstamp confirmed_ts;
    } key_update;
    void * tls_native_handle;
    ngtcp2_vec decrypt_hp_buf;
    ngtcp2_vec decrypt_buf;
    ngtcp2_crypto_aead retry_aead;
    ngtcp2_crypto_aead_ctx retry_aead_ctx;
    uint64_t decryption_failure_count;
    int tls_error;
    uint8_t tls_alert;
  } crypto;
  struct {
    ngtcp2_crypto_cc cc;
    ngtcp2_pkt_hd hd;
    ngtcp2_ppe ppe;
    ngtcp2_frame_chain * * pfrc;
    ngtcp2_ssize hs_spktlen;
    int pkt_empty;
    int hd_logged;
    int require_padding;
    uint16_t rtb_entry_flags;
  } pkt;
  struct {
    ngtcp2_tstamp last_ts;
    ngtcp2_duration timeout;
  } keep_alive;
  struct {
    struct {
      ngtcp2_crypto_km * ckm;
      ngtcp2_crypto_cipher_ctx hp_ctx;
    } rx;
    struct {
      ngtcp2_crypto_km * ckm;
      ngtcp2_crypto_cipher_ctx hp_ctx;
    } tx;
    uint32_t version;
    uint32_t * preferred_versions;
    size_t preferred_versionslen;
    uint8_t * available_versions;
    size_t available_versionslen;
  } vneg;
  ngtcp2_map strms;
  ngtcp2_conn_stat cstat;
  ngtcp2_pv * pv;
  ngtcp2_pmtud * pmtud;
  ngtcp2_log log;
  ngtcp2_qlog qlog;
  ngtcp2_rst rst;
  union {
    ngtcp2_cc cc;
    ngtcp2_cc_reno reno;
    ngtcp2_cc_cubic cubic;
    ngtcp2_cc_bbr bbr;
  } ;
  ngtcp2_static_ringbuf_path_history path_history;
  ngtcp2_ratelim glitch_rlim;
  const ngtcp2_mem * mem;
  ngtcp2_tstamp idle_ts;
  ngtcp2_tstamp handshake_confirmed_ts;
  ngtcp2_pcg32 pcg;
  ngtcp2_frame_counts frame_counts;
  void * user_data;
  uint32_t client_chosen_version;
  uint32_t negotiated_version;
  uint32_t flags;
  ngtcp2_cc_algo cc_algo;
  int server;
};

c_proto ngtcp2_strm * ngtcp2_conn_find_stream(const ngtcp2_conn * conn, int64_t stream_id);

c_proto int ngtcp2_conn_close_stream_if_shut_rdwr(ngtcp2_conn * conn, ngtcp2_strm * strm);

c_proto void ngtcp2_conn_update_rtt(ngtcp2_conn * conn, ngtcp2_duration rtt, ngtcp2_duration ack_delay, ngtcp2_tstamp ts);

c_proto int ngtcp2_conn_tx_strmq_push_if_not(ngtcp2_conn * conn, ngtcp2_strm * strm);

c_proto ngtcp2_duration ngtcp2_conn_compute_pto(const ngtcp2_conn * conn, const ngtcp2_pktns * pktns);

c_proto void ngtcp2_conn_stop_pmtud(ngtcp2_conn * conn);

c_proto uint64_t ngtcp2_vec_len(const ngtcp2_vec * vec, size_t n);

c_proto void ngtcp2_vec_copy(ngtcp2_vec * dst, const ngtcp2_vec * src, size_t cnt);

c_fn static inline uint8_t * ngtcp2_vec_end(const ngtcp2_vec * v) {
  return v->base + v->len;
}

c_fn static inline void ngtcp2_vec_drop(ngtcp2_vec * v, size_t n) {
  v->base += n;
  v->len -= n;
}

c_fn static inline int ngtcp2_tstamp_elapsed(ngtcp2_tstamp base, ngtcp2_duration d, ngtcp2_tstamp ts) {
  return base != (18446744073709551615UL) && base < (18446744073709551615UL) - d && base + d <= ts;
}

c_fn static inline int ngtcp2_tstamp_not_elapsed(ngtcp2_tstamp base, ngtcp2_duration d, ngtcp2_tstamp ts) {
  return base != (18446744073709551615UL) && (base >= (18446744073709551615UL) - d || base + d > ts);
}

c_struct ngtcp2_frame_chain_binder {
  size_t refcount;
  uint32_t flags;
};

c_typedef struct ngtcp2_frame_chain_binder ngtcp2_frame_chain_binder;

c_struct ngtcp2_frame_chain {
  union {
    struct {
      ngtcp2_frame_chain * next;
      ngtcp2_frame_chain_binder * binder;
      uint32_t flags;
      ngtcp2_frame fr;
      uint8_t buf[64];
    } ;
    ngtcp2_opl_entry oplent;
  } ;
};

c_fn static inline void ngtcp2_objalloc_frame_chain_init(ngtcp2_objalloc * objalloc, size_t nmemb, const ngtcp2_mem * mem) {
  ngtcp2_objalloc_init(objalloc, (((sizeof(ngtcp2_frame_chain)) + 15U) & ~(size_t)15U) * nmemb, mem);
}

c_fn static inline void ngtcp2_objalloc_frame_chain_release(ngtcp2_objalloc * objalloc, ngtcp2_frame_chain * obj) {
  ngtcp2_opl_push(&objalloc->opl, &obj->oplent);
}

c_proto int ngtcp2_bind_frame_chains(ngtcp2_frame_chain * a, ngtcp2_frame_chain * b, const ngtcp2_mem * mem);

c_proto int ngtcp2_frame_chain_objalloc_new(ngtcp2_frame_chain * * pfrc, ngtcp2_objalloc * objalloc);

c_proto int ngtcp2_frame_chain_stream_datacnt_objalloc_new(ngtcp2_frame_chain * * pfrc, size_t datacnt, ngtcp2_objalloc * objalloc, const ngtcp2_mem * mem);

c_proto int ngtcp2_frame_chain_new_token_objalloc_new(ngtcp2_frame_chain * * pfrc, const uint8_t * token, size_t tokenlen, ngtcp2_objalloc * objalloc, const ngtcp2_mem * mem);

c_proto void ngtcp2_frame_chain_objalloc_del(ngtcp2_frame_chain * frc, ngtcp2_objalloc * objalloc, const ngtcp2_mem * mem);

c_proto void ngtcp2_frame_chain_list_objalloc_del(ngtcp2_frame_chain * frc, ngtcp2_objalloc * objalloc, const ngtcp2_mem * mem);

c_fn ngtcp2_rtb_entry * ngtcp2_objalloc_rtb_entry_get(ngtcp2_objalloc * objalloc) {
  ngtcp2_opl_entry * oplent = ngtcp2_opl_pop(&objalloc->opl);
  ngtcp2_rtb_entry * obj;
  int rv;
  if (!oplent) {
    rv = ngtcp2_balloc_get(&objalloc->balloc, (void * *)&obj, (sizeof(ngtcp2_rtb_entry)));
    if (rv != 0) {
      return ((void *)0);
    }
    return obj;
  }
  return ((ngtcp2_rtb_entry *)(void *)((char *)(oplent) - __builtin_offsetof(ngtcp2_rtb_entry, oplent)));
}

c_fn ngtcp2_rtb_entry * ngtcp2_objalloc_rtb_entry_len_get(ngtcp2_objalloc * objalloc, size_t len) {
  ngtcp2_opl_entry * oplent = ngtcp2_opl_pop(&objalloc->opl);
  ngtcp2_rtb_entry * obj;
  int rv;
  if (!oplent) {
    rv = ngtcp2_balloc_get(&objalloc->balloc, (void * *)&obj, len);
    if (rv != 0) {
      return ((void *)0);
    }
    return obj;
  }
  return ((ngtcp2_rtb_entry *)(void *)((char *)(oplent) - __builtin_offsetof(ngtcp2_rtb_entry, oplent)));
}

c_fn static void rtb_entry_init(ngtcp2_rtb_entry * ent, const ngtcp2_pkt_hd * hd, ngtcp2_frame_chain * frc, ngtcp2_tstamp ts, size_t pktlen, uint16_t flags) {
  *ent = (ngtcp2_rtb_entry){ { {
      0, { hd->pkt_num, hd->type, hd->flags }, frc, ts, (18446744073709551615UL), 0, pktlen, { 0 },
      flags
    } } };
}

c_fn int ngtcp2_rtb_entry_objalloc_new(ngtcp2_rtb_entry * * pent, const ngtcp2_pkt_hd * hd, ngtcp2_frame_chain * frc, ngtcp2_tstamp ts, size_t pktlen, uint16_t flags, ngtcp2_objalloc * objalloc) {
  *pent = ngtcp2_objalloc_rtb_entry_get(objalloc);
  if (*pent == ((void *)0)) {
    return -501;
  }
  rtb_entry_init(*pent, hd, frc, ts, pktlen, flags);
  return 0;
}

c_fn void ngtcp2_rtb_entry_objalloc_del(ngtcp2_rtb_entry * ent, ngtcp2_objalloc * objalloc, ngtcp2_objalloc * frc_objalloc, const ngtcp2_mem * mem) {
  ngtcp2_frame_chain_list_objalloc_del(ent->frc, frc_objalloc, mem);
  ent->frc = ((void *)0);
  ngtcp2_objalloc_rtb_entry_release(objalloc, ent);
}

c_fn void ngtcp2_rtb_init(ngtcp2_rtb * rtb, ngtcp2_rst * rst, ngtcp2_cc * cc, int64_t cc_pkt_num, ngtcp2_log * log, ngtcp2_qlog * qlog, ngtcp2_objalloc * rtb_entry_objalloc, ngtcp2_objalloc * frc_objalloc, const ngtcp2_mem * mem) {
  rtb->rtb_entry_objalloc = rtb_entry_objalloc;
  rtb->frc_objalloc = frc_objalloc;
  ngtcp2_ksl_init(&rtb->ents, ngtcp2_ksl_int64_greater, ngtcp2_ksl_int64_greater_search, (sizeof(int64_t)), mem);
  rtb->rst = rst;
  rtb->cc = cc;
  rtb->log = log;
  rtb->qlog = qlog;
  rtb->mem = mem;
  rtb->largest_acked_tx_pkt_num = -1;
  rtb->num_ack_eliciting = 0;
  rtb->num_retransmittable = 0;
  rtb->num_pto_eliciting = 0;
  rtb->probe_pkt_left = 0;
  rtb->cc_pkt_num = cc_pkt_num;
  rtb->cc_bytes_in_flight = 0;
  rtb->num_lost_pkts = 0;
  rtb->num_lost_ignore_pkts = 0;
  rtb->pto_reclaim_pkt_num = -1;
}

c_fn static int rtb_tracks_loss(const ngtcp2_rtb * rtb, const ngtcp2_rtb_entry * ent) {
  return rtb->rst->loss_recovery_undo && ent->loss_recovery_id == rtb->rst->loss_recovery_id;
}

c_fn static void rtb_discard_loss(ngtcp2_rtb * rtb, const ngtcp2_rtb_entry * ent) {
  if (rtb_tracks_loss(rtb, ent)) {
    rtb->rst->loss_recovery_undo = 0;
  }
}

c_fn void ngtcp2_rtb_free(ngtcp2_rtb * rtb) {
  ngtcp2_ksl_it it;
  ngtcp2_rtb_entry * ent;
  if (rtb == ((void *)0)) {
    return;
  }
  it = ngtcp2_ksl_begin(&rtb->ents);
  for (; !ngtcp2_ksl_it_end(&it); ngtcp2_ksl_it_next(&it)) {
    ent = ngtcp2_ksl_it_get(&it);
    rtb_discard_loss(rtb, ent);
    ngtcp2_rtb_entry_objalloc_del(ent, rtb->rtb_entry_objalloc, rtb->frc_objalloc, rtb->mem);
  }
  ngtcp2_ksl_free(&rtb->ents);
}

c_fn static void rtb_on_add(ngtcp2_rtb * rtb, ngtcp2_rtb_entry * ent, ngtcp2_conn_stat * cstat, int has_retained_lost_pkts) {
  ((void)(sizeof(((rtb->cc_pkt_num <= ent->hd.pkt_num) ? 1 : 0))), __c_stmt_expr({ if (rtb->cc_pkt_num <= ent->hd.pkt_num) { } else __assert_fail("rtb->cc_pkt_num <= ent->hd.pkt_num", __FILE__, 145, __PRETTY_FUNCTION__); }));
  cstat->bytes_in_flight += ent->pktlen;
  rtb->cc_bytes_in_flight += ent->pktlen;
  ngtcp2_rst_on_pkt_sent(rtb->rst, ent, cstat, has_retained_lost_pkts);
  if (ent->flags & 4U) {
    ++rtb->num_ack_eliciting;
  }
  if (ent->flags & 2U) {
    ++rtb->num_retransmittable;
  }
  if (ent->flags & 256U) {
    ++rtb->num_pto_eliciting;
  }
}

c_fn static size_t rtb_on_remove(ngtcp2_rtb * rtb, ngtcp2_rtb_entry * ent, ngtcp2_conn_stat * cstat) {
  if (ent->flags & 16U) {
    ((void)(sizeof(((rtb->num_lost_pkts) ? 1 : 0))), __c_stmt_expr({ if (rtb->num_lost_pkts) { } else __assert_fail("rtb->num_lost_pkts", __FILE__, 168, __PRETTY_FUNCTION__); }));
    .-rtb->num_lost_pkts;
    if (ent->flags & (128U | 512U)) {
      ((void)(sizeof(((rtb->num_lost_ignore_pkts) ? 1 : 0))), __c_stmt_expr({ if (rtb->num_lost_ignore_pkts) { } else __assert_fail("rtb->num_lost_ignore_pkts", __FILE__, 173, __PRETTY_FUNCTION__); }));
      .-rtb->num_lost_ignore_pkts;
    }
    return 0;
  }
  if (ent->flags & 4U) {
    ((void)(sizeof(((rtb->num_ack_eliciting) ? 1 : 0))), __c_stmt_expr({ if (rtb->num_ack_eliciting) { } else __assert_fail("rtb->num_ack_eliciting", __FILE__, 181, __PRETTY_FUNCTION__); }));
    .-rtb->num_ack_eliciting;
  }
  if ((ent->flags & 2U) && !(ent->flags & 8U)) {
    ((void)(sizeof(((rtb->num_retransmittable) ? 1 : 0))), __c_stmt_expr({ if (rtb->num_retransmittable) { } else __assert_fail("rtb->num_retransmittable", __FILE__, 187, __PRETTY_FUNCTION__); }));
    .-rtb->num_retransmittable;
  }
  if (ent->flags & 256U) {
    ((void)(sizeof(((rtb->num_pto_eliciting) ? 1 : 0))), __c_stmt_expr({ if (rtb->num_pto_eliciting) { } else __assert_fail("rtb->num_pto_eliciting", __FILE__, 192, __PRETTY_FUNCTION__); }));
    .-rtb->num_pto_eliciting;
  }
  if (rtb->cc_pkt_num <= ent->hd.pkt_num) {
    ((void)(sizeof(((cstat->bytes_in_flight >= ent->pktlen) ? 1 : 0))), __c_stmt_expr({ if (cstat->bytes_in_flight >= ent->pktlen) { } else __assert_fail("cstat->bytes_in_flight >= ent->pktlen", __FILE__, 197, __PRETTY_FUNCTION__); }));
    cstat->bytes_in_flight -= ent->pktlen;
    ((void)(sizeof(((rtb->cc_bytes_in_flight >= ent->pktlen) ? 1 : 0))), __c_stmt_expr({ if (rtb->cc_bytes_in_flight >= ent->pktlen) { } else __assert_fail("rtb->cc_bytes_in_flight >= ent->pktlen", __FILE__, 200, __PRETTY_FUNCTION__); }));
    rtb->cc_bytes_in_flight -= ent->pktlen;
    if (ent->flags & 128U) {
      return 0;
    }
    return ent->pktlen;
  }
  return 0;
}

c_fn static ngtcp2_ssize rtb_reclaim_frame(ngtcp2_rtb * rtb, uint8_t flags, ngtcp2_conn * conn, ngtcp2_pktns * pktns, ngtcp2_rtb_entry * ent) {
  ngtcp2_frame_chain * frc;
  ngtcp2_frame_chain * nfrc;
  ngtcp2_frame_chain * * pfrc = &pktns->tx.frq;
  ngtcp2_frame * fr;
  ngtcp2_strm * strm;
  ngtcp2_range gap;
  ngtcp2_range range;
  size_t num_reclaimed = 0;
  int rv;
  ((void)(sizeof(((ent->flags & 2U) ? 1 : 0))), __c_stmt_expr({ if (ent->flags & 2U) { } else __assert_fail("ent->flags & NGTCP2_RTB_ENTRY_FLAG_RETRANSMITTABLE", __FILE__, 237, __PRETTY_FUNCTION__); }));
  for (frc = ent->frc; frc; frc = frc->next) {
    fr = &frc->fr;
    if (frc->binder && (frc->binder->flags & 1U)) {
      continue;
    }
    switch (frc->fr.hd.type) {
    case 8U:
      strm = ngtcp2_conn_find_stream(conn, fr->stream.stream_id);
    if (strm == ((void *)0) || (strm->flags & 4U)) {
      continue;
    }
    gap = ngtcp2_strm_get_unacked_range_after(strm, fr->stream.offset);
    range.begin = fr->stream.offset;
    range.end = fr->stream.offset + ngtcp2_vec_len(fr->stream.data, fr->stream.datacnt);
    range = ngtcp2_range_intersect(&range, &gap);
    if (ngtcp2_range_len(&range) == 0 && (!fr->stream.fin || (strm->flags & 64U)) && (fr->stream.offset != 0 || fr->stream.datacnt != 0 || strm->tx.offset || (strm->flags & (2U | 128U)))) {
      continue;
    }
    if ((flags & 1U) && ent->hd.pkt_num != strm->tx.last_lost_pkt_num) {
      strm->tx.last_lost_pkt_num = ent->hd.pkt_num;
      ++strm->tx.loss_count;
    }
    rv = ngtcp2_frame_chain_stream_datacnt_objalloc_new(&nfrc, fr->stream.datacnt, rtb->frc_objalloc, rtb->mem);
    if (rv != 0) {
      return rv;
    }
    nfrc->flags |= frc->flags & 2U;
    nfrc->fr.stream.type = fr->stream.type;
    nfrc->fr.stream.flags = fr->stream.flags;
    nfrc->fr.stream.fin = fr->stream.fin;
    nfrc->fr.stream.stream_id = fr->stream.stream_id;
    nfrc->fr.stream.offset = fr->stream.offset;
    nfrc->fr.stream.datacnt = fr->stream.datacnt;
    ngtcp2_vec_copy(nfrc->fr.stream.data, fr->stream.data, fr->stream.datacnt);
    rv = ngtcp2_strm_streamfrq_push(strm, nfrc);
    if (rv != 0) {
      ngtcp2_frame_chain_objalloc_del(nfrc, rtb->frc_objalloc, rtb->mem);
      return rv;
    }
    rv = ngtcp2_conn_tx_strmq_push_if_not(conn, strm);
    if (rv != 0) {
      return rv;
    }
    ++num_reclaimed;
    continue;
    case 6U:
      gap = ngtcp2_strm_get_unacked_range_after(&pktns->crypto.strm, fr->stream.offset);
    range.begin = fr->stream.offset;
    range.end = fr->stream.offset + ngtcp2_vec_len(fr->stream.data, fr->stream.datacnt);
    range = ngtcp2_range_intersect(&range, &gap);
    if (ngtcp2_range_len(&range) == 0) {
      continue;
    }
    rv = ngtcp2_frame_chain_stream_datacnt_objalloc_new(&nfrc, fr->stream.datacnt, rtb->frc_objalloc, rtb->mem);
    if (rv != 0) {
      return rv;
    }
    nfrc->flags |= frc->flags & 2U;
    nfrc->fr.stream.type = fr->stream.type;
    nfrc->fr.stream.flags = 0;
    nfrc->fr.stream.fin = 0;
    nfrc->fr.stream.stream_id = 0;
    nfrc->fr.stream.offset = fr->stream.offset;
    nfrc->fr.stream.datacnt = fr->stream.datacnt;
    ngtcp2_vec_copy(nfrc->fr.stream.data, fr->stream.data, fr->stream.datacnt);
    rv = ngtcp2_strm_streamfrq_push(&pktns->crypto.strm, nfrc);
    if (rv != 0) {
      ngtcp2_frame_chain_objalloc_del(nfrc, rtb->frc_objalloc, rtb->mem);
      return rv;
    }
    ++num_reclaimed;
    continue;
    case 7U:
      if (fr->new_token.seq + 16 < conn->tx.token.next_seq) {
        continue;
      }
    rv = ngtcp2_frame_chain_new_token_objalloc_new(&nfrc, fr->new_token.token, fr->new_token.tokenlen, rtb->frc_objalloc, rtb->mem);
    if (rv != 0) {
      return rv;
    }
    nfrc->fr.new_token.seq = fr->new_token.seq;
    rv = ngtcp2_bind_frame_chains(frc, nfrc, rtb->mem);
    if (rv != 0) {
      ngtcp2_frame_chain_objalloc_del(nfrc, rtb->frc_objalloc, rtb->mem);
      return rv;
    }
    ++num_reclaimed;
    nfrc->next = *pfrc;
    *pfrc = nfrc;
    pfrc = &nfrc->next;
    continue;
    case 48U:
    case 49U:
      continue;
    case 4U:
      strm = ngtcp2_conn_find_stream(conn, fr->reset_stream.stream_id);
    if (strm == ((void *)0) || !ngtcp2_strm_require_retransmit_reset_stream(strm)) {
      continue;
    }
    break;
    case 5U:
      strm = ngtcp2_conn_find_stream(conn, fr->stop_sending.stream_id);
    if (strm == ((void *)0) || !ngtcp2_strm_require_retransmit_stop_sending(strm)) {
      continue;
    }
    break;
    case 18U:
      if (fr->max_streams.max_streams < conn->rx.bidi.max_streams) {
        continue;
      }
    break;
    case 19U:
      if (fr->max_streams.max_streams < conn->rx.uni.max_streams) {
        continue;
      }
    break;
    case 17U:
      strm = ngtcp2_conn_find_stream(conn, fr->max_stream_data.stream_id);
    if (strm == ((void *)0) || !ngtcp2_strm_require_retransmit_max_stream_data(strm, &fr->max_stream_data)) {
      continue;
    }
    break;
    case 16U:
      if (fr->max_data.max_data < conn->rx.max_offset) {
        continue;
      }
    break;
    case 21U:
      strm = ngtcp2_conn_find_stream(conn, fr->stream_data_blocked.stream_id);
    if (strm == ((void *)0) || !ngtcp2_strm_require_retransmit_stream_data_blocked(strm, &fr->stream_data_blocked)) {
      continue;
    }
    break;
    case 20U:
      if (fr->data_blocked.max_data != conn->tx.max_offset) {
        continue;
      }
    break;
    }
    rv = ngtcp2_frame_chain_objalloc_new(&nfrc, rtb->frc_objalloc);
    if (rv != 0) {
      return rv;
    }
    nfrc->fr = *fr;
    rv = ngtcp2_bind_frame_chains(frc, nfrc, rtb->mem);
    if (rv != 0) {
      ngtcp2_frame_chain_objalloc_del(nfrc, rtb->frc_objalloc, rtb->mem);
      return rv;
    }
    ++num_reclaimed;
    nfrc->next = *pfrc;
    *pfrc = nfrc;
    pfrc = &nfrc->next;
  }
  return (ngtcp2_ssize)num_reclaimed;
}

c_fn static int conn_process_lost_datagram(ngtcp2_conn * conn, ngtcp2_rtb_entry * ent) {
  ngtcp2_frame_chain * frc;
  int rv;
  for (frc = ent->frc; frc; frc = frc->next) {
    switch (frc->fr.hd.type) {
    case 48U:
    case 49U:
      ((void)(sizeof(((conn->callbacks.lost_datagram) ? 1 : 0))), __c_stmt_expr({ if (conn->callbacks.lost_datagram) { } else __assert_fail("conn->callbacks.lost_datagram", __FILE__, 475, __PRETTY_FUNCTION__); }));
    rv = conn->callbacks.lost_datagram(conn, frc->fr.datagram.dgram_id, conn->user_data);
    if (rv != 0) {
      return -502;
    }
    break;
    }
  }
  return 0;
}

c_fn static int rtb_on_pkt_lost(ngtcp2_rtb * rtb, ngtcp2_rtb_entry * ent, ngtcp2_conn_stat * cstat, ngtcp2_conn * conn, ngtcp2_pktns * pktns, ngtcp2_tstamp ts) {
  int rv;
  ngtcp2_ssize reclaimed;
  ngtcp2_cc * cc = rtb->cc;
  ngtcp2_cc_pkt pkt;
  if (!(ent->flags & 512U)) {
    ngtcp2_log_pkt_lost(rtb->log, ent->hd.pkt_num, ent->hd.type, ent->hd.flags, ent->ts);
    if (rtb->qlog) {
      ngtcp2_qlog_pkt_lost(rtb->qlog, ent);
    }
  }
  if (ent->flags & (128U | 512U)) {
    ++rtb->num_lost_ignore_pkts;
  } else {
    ++cstat->pkt_lost;
    cstat->bytes_lost += ent->pktlen;
    if (ent->hd.pkt_num >= rtb->cc_pkt_num) {
      rtb->rst->lost += ent->pktlen;
      if (rtb->cc->on_pkt_lost) {
        cc->on_pkt_lost(cc, cstat, ngtcp2_cc_pkt_init(&pkt, ent->hd.pkt_num, ent->pktlen, pktns->id, ent->ts, ent->rst.lost, ent->rst.tx_in_flight, ent->rst.is_app_limited), ts);
      }
    }
  }
  if (conn->callbacks.lost_datagram && (ent->flags & 64U)) {
    rv = conn_process_lost_datagram(conn, ent);
    if (rv != 0) {
      return rv;
    }
  }
  if (ent->flags & 8U) {
    do {
      if ((!(rtb->log)->log_write && !(rtb->log)->log_printf) || !((rtb->log)->events & (NGTCP2_LOG_EVENT_LDC))) {
        break;
      }
      do {
        size_t log_nwrite;
        do {
          char * fmt_destp = (char *)(((rtb->log))->buf);
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
          (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((rtb->log))), 8))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((rtb->log)))->scid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_LDC))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("pkn=")));
          (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), ((ent->hd.pkt_num)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" has already been reclaimed on PTO")));
          *fmt_destp = '\x00';
          *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((rtb->log))->buf));
        } while (0);
        if (((rtb->log))->log_write) {
          ((rtb->log))->log_write(((rtb->log))->user_data, ((rtb->log))->buf, log_nwrite);
        } else {
          ((rtb->log))->log_printf(((rtb->log))->user_data, "%s", ((rtb->log))->buf);
        }
      } while (0);
    } while (0);
    ((void)(sizeof(((!(ent->flags & 16U)) ? 1 : 0))), __c_stmt_expr({ if (!(ent->flags & 16U)) { } else __assert_fail("!(ent->flags & NGTCP2_RTB_ENTRY_FLAG_LOST_RETRANSMITTED)", __FILE__, 542, __PRETTY_FUNCTION__); }));
    ((void)(sizeof((((18446744073709551615UL) == ent->lost_ts) ? 1 : 0))), __c_stmt_expr({ if ((18446744073709551615UL) == ent->lost_ts) { } else __assert_fail("UINT64_MAX == ent->lost_ts", __FILE__, 543, __PRETTY_FUNCTION__); }));
  } else
    if (ent->flags & 2U) {
      ((void)(sizeof(((ent->frc) ? 1 : 0))), __c_stmt_expr({ if (ent->frc) { } else __assert_fail("ent->frc", __FILE__, 545, __PRETTY_FUNCTION__); }));
      ((void)(sizeof(((!(ent->flags & 16U)) ? 1 : 0))), __c_stmt_expr({ if (!(ent->flags & 16U)) { } else __assert_fail("!(ent->flags & NGTCP2_RTB_ENTRY_FLAG_LOST_RETRANSMITTED)", __FILE__, 546, __PRETTY_FUNCTION__); }));
      ((void)(sizeof((((18446744073709551615UL) == ent->lost_ts) ? 1 : 0))), __c_stmt_expr({ if ((18446744073709551615UL) == ent->lost_ts) { } else __assert_fail("UINT64_MAX == ent->lost_ts", __FILE__, 547, __PRETTY_FUNCTION__); }));
      reclaimed = rtb_reclaim_frame(rtb, 1U, conn, pktns, ent);
      if (reclaimed < 0) {
        return (int)reclaimed;
      }
    }
  ent->flags |= 16U;
  ent->lost_ts = ts;
  ++rtb->num_lost_pkts;
  return 0;
}

c_fn int ngtcp2_rtb_add(ngtcp2_rtb * rtb, ngtcp2_rtb_entry * ent, ngtcp2_conn_stat * cstat, int has_retained_lost_pkts) {
  int rv;
  rv = ngtcp2_ksl_insert(&rtb->ents, ((void *)0), &ent->hd.pkt_num, ent);
  if (rv != 0) {
    return rv;
  }
  rtb_on_add(rtb, ent, cstat, has_retained_lost_pkts);
  return 0;
}

c_fn ngtcp2_ksl_it ngtcp2_rtb_head(const ngtcp2_rtb * rtb) {
  return ngtcp2_ksl_begin(&rtb->ents);
}

c_fn static void rtb_remove(ngtcp2_rtb * rtb, ngtcp2_ksl_it * it, ngtcp2_rtb_entry * * pent, ngtcp2_rtb_entry * ent, ngtcp2_conn_stat * cstat) {
  int rv;
  (void)rv;
  if (rtb_tracks_loss(rtb, ent)) {
    ((void)(sizeof(((rtb->rst->loss_recovery_pending) ? 1 : 0))), __c_stmt_expr({ if (rtb->rst->loss_recovery_pending) { } else __assert_fail("rtb->rst->loss_recovery_pending", __FILE__, 589, __PRETTY_FUNCTION__); }));
    .-rtb->rst->loss_recovery_pending;
  }
  rtb_on_remove(rtb, ent, cstat);
  rv = ngtcp2_ksl_remove_hint(&rtb->ents, it, it, &ent->hd.pkt_num);
  ((void)(sizeof(((0 == rv) ? 1 : 0))), __c_stmt_expr({ if (0 == rv) { } else __assert_fail("0 == rv", __FILE__, 596, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((ent->next == ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (ent->next == ((void *)0)) { } else __assert_fail("ent->next == NULL", __FILE__, 598, __PRETTY_FUNCTION__); }));
  do {
    (ent)->next = *(pent);
    *(pent) = (ent);
  } while (0);
}

c_fn static void conn_ack_crypto_data(ngtcp2_conn * conn, ngtcp2_pktns * pktns, uint64_t datalen) {
  ngtcp2_buf_chain * * pbufchain;
  ngtcp2_buf_chain * bufchain;
  size_t left;
  for (pbufchain = &pktns->crypto.tx.data; *pbufchain; ) {
    left = (size_t)((&(*pbufchain)->buf)->last - (&(*pbufchain)->buf)->pos);
    if (left > datalen) {
      (*pbufchain)->buf.pos += datalen;
      return;
    }
    bufchain = *pbufchain;
    *pbufchain = bufchain->next;
    ngtcp2_mem_free(conn->mem, bufchain);
    datalen -= left;
    if (datalen == 0) {
      return;
    }
  }
  ((void)(sizeof(((datalen == 0) ? 1 : 0))), __c_stmt_expr({ if (datalen == 0) { } else __assert_fail("datalen == 0", __FILE__, 627, __PRETTY_FUNCTION__); }));
  return;
}

c_fn static int process_acked_pkt(ngtcp2_rtb_entry * ent, ngtcp2_conn * conn, ngtcp2_pktns * pktns) {
  ngtcp2_frame_chain * frc;
  uint64_t prev_stream_offset;
  uint64_t stream_offset;
  ngtcp2_strm * strm;
  int rv;
  uint64_t datalen;
  ngtcp2_strm * crypto = &pktns->crypto.strm;
  if ((ent->flags & 128U) && conn->pmtud && conn->pmtud->tx_pkt_num <= ent->hd.pkt_num) {
    ngtcp2_pmtud_probe_success(conn->pmtud, ent->pktlen);
    if (conn->dcid.current.max_udp_payload_size < ent->pktlen) {
      conn->dcid.current.max_udp_payload_size = ent->pktlen;
      conn->cstat.max_tx_udp_payload_size = ngtcp2_conn_get_path_max_tx_udp_payload_size2(conn);
    }
    if (ngtcp2_pmtud_finished(conn->pmtud)) {
      ngtcp2_conn_stop_pmtud(conn);
    }
  }
  for (frc = ent->frc; frc; frc = frc->next) {
    if (frc->binder) {
      if (frc->binder->flags & 1U) {
        continue;
      }
      frc->binder->flags |= 1U;
    }
    switch (frc->fr.hd.type) {
    case 8U:
      strm = ngtcp2_conn_find_stream(conn, frc->fr.stream.stream_id);
    if (strm == ((void *)0)) {
      break;
    }
    strm->flags |= 128U;
    if (frc->fr.stream.fin) {
      strm->flags |= 64U;
    }
    prev_stream_offset = ngtcp2_strm_get_acked_offset(strm);
    rv = ngtcp2_strm_ack_data(strm, frc->fr.stream.offset, ngtcp2_vec_len(frc->fr.stream.data, frc->fr.stream.datacnt));
    if (rv != 0) {
      return rv;
    }
    if (conn->callbacks.acked_stream_data_offset) {
      stream_offset = ngtcp2_strm_get_acked_offset(strm);
      datalen = stream_offset - prev_stream_offset;
      if (datalen == 0 && !frc->fr.stream.fin) {
        break;
      }
      rv = conn->callbacks.acked_stream_data_offset(conn, strm->stream_id, prev_stream_offset, datalen, conn->user_data, strm->stream_user_data);
      if (rv != 0) {
        return -502;
      }
    }
    rv = ngtcp2_conn_close_stream_if_shut_rdwr(conn, strm);
    if (rv != 0) {
      return rv;
    }
    break;
    case 6U:
      prev_stream_offset = ngtcp2_strm_get_acked_offset(crypto);
    rv = ngtcp2_strm_ack_data(crypto, frc->fr.stream.offset, ngtcp2_vec_len(frc->fr.stream.data, frc->fr.stream.datacnt));
    if (rv != 0) {
      return rv;
    }
    stream_offset = ngtcp2_strm_get_acked_offset(crypto);
    datalen = stream_offset - prev_stream_offset;
    if (datalen == 0) {
      break;
    }
    conn_ack_crypto_data(conn, pktns, datalen);
    break;
    case 4U:
      strm = ngtcp2_conn_find_stream(conn, frc->fr.reset_stream.stream_id);
    if (strm == ((void *)0)) {
      break;
    }
    strm->flags |= 32U;
    rv = ngtcp2_conn_close_stream_if_shut_rdwr(conn, strm);
    if (rv != 0) {
      return rv;
    }
    break;
    case 25U:
      ngtcp2_dcidtr_untrack_retired_seq(&conn->dcid.dtr, frc->fr.retire_connection_id.seq);
    break;
    case 24U:
      ((void)(sizeof(((conn->scid.num_in_flight) ? 1 : 0))), __c_stmt_expr({ if (conn->scid.num_in_flight) { } else __assert_fail("conn->scid.num_in_flight", __FILE__, 748, __PRETTY_FUNCTION__); }));
    .-conn->scid.num_in_flight;
    break;
    case 48U:
    case 49U:
      if (!conn->callbacks.ack_datagram) {
        break;
      }
    rv = conn->callbacks.ack_datagram(conn, frc->fr.datagram.dgram_id, conn->user_data);
    if (rv != 0) {
      return -502;
    }
    break;
    }
  }
  return 0;
}

c_fn static void rtb_on_pkt_acked(ngtcp2_rtb * rtb, ngtcp2_rtb_entry * ent, ngtcp2_conn_stat * cstat, const ngtcp2_pktns * pktns, ngtcp2_tstamp ts) {
  ngtcp2_cc * cc = rtb->cc;
  ngtcp2_cc_pkt pkt;
  ((void)(sizeof(((ent->hd.pkt_num >= rtb->cc_pkt_num) ? 1 : 0))), __c_stmt_expr({ if (ent->hd.pkt_num >= rtb->cc_pkt_num) { } else __assert_fail("ent->hd.pkt_num >= rtb->cc_pkt_num", __FILE__, 778, __PRETTY_FUNCTION__); }));
  ngtcp2_rst_update_rate_sample(rtb->rst, ent, ts);
  if (cc->on_pkt_acked) {
    cc->on_pkt_acked(cc, cstat, ngtcp2_cc_pkt_init(&pkt, ent->hd.pkt_num, ent->pktlen, pktns->id, ent->ts, ent->rst.lost, ent->rst.tx_in_flight, ent->rst.is_app_limited), ts);
  }
  if (!(ent->flags & 1U) && (ent->flags & 4U)) {
    cstat->pto_count = 0;
  }
}

c_fn static void conn_verify_ecn(ngtcp2_conn * conn, ngtcp2_pktns * pktns, ngtcp2_cc * cc, ngtcp2_conn_stat * cstat, const ngtcp2_ack * fr, size_t ecn_acked, ngtcp2_cc_ack * cc_ack, ngtcp2_tstamp ts) {
  ngtcp2_tstamp sent_ts;
  if (conn->tx.ecn.state == NGTCP2_ECN_STATE_FAILED) {
    return;
  }
  if ((ecn_acked && fr->type == 2U) || (fr->type == 3U && (pktns->acktr.ecn.ack.ect0 > fr->ecn.ect0 || pktns->acktr.ecn.ack.ect1 > fr->ecn.ect1 || pktns->acktr.ecn.ack.ce > fr->ecn.ce || (fr->ecn.ect0 - pktns->acktr.ecn.ack.ect0) + (fr->ecn.ce - pktns->acktr.ecn.ack.ce) < ecn_acked || fr->ecn.ect0 > pktns->tx.ecn.ect0 || fr->ecn.ect1))) {
    do {
      if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_CON)))) {
        break;
      }
      do {
        size_t log_nwrite;
        do {
          char * fmt_destp = (char *)((((&conn->log)))->buf);
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
          (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((((&conn->log)))), 8))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((((&conn->log))))->scid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_CON)))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("path is not ECN capable"))));
          *fmt_destp = '\x00';
          *(&log_nwrite) = (size_t)(fmt_destp - (char *)((((&conn->log)))->buf));
        } while (0);
        if ((((&conn->log)))->log_write) {
          (((&conn->log)))->log_write((((&conn->log)))->user_data, (((&conn->log)))->buf, log_nwrite);
        } else {
          (((&conn->log)))->log_printf((((&conn->log)))->user_data, "%s", (((&conn->log)))->buf);
        }
      } while (0);
    } while (0);
    conn->tx.ecn.state = NGTCP2_ECN_STATE_FAILED;
    return;
  }
  if (conn->tx.ecn.state != NGTCP2_ECN_STATE_CAPABLE && ecn_acked) {
    do {
      if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_CON)))) {
        break;
      }
      do {
        size_t log_nwrite;
        do {
          char * fmt_destp = (char *)((((&conn->log)))->buf);
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
          (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((((&conn->log)))), 8))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((((&conn->log))))->scid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_CON)))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("path is ECN capable"))));
          *fmt_destp = '\x00';
          *(&log_nwrite) = (size_t)(fmt_destp - (char *)((((&conn->log)))->buf));
        } while (0);
        if ((((&conn->log)))->log_write) {
          (((&conn->log)))->log_write((((&conn->log)))->user_data, (((&conn->log)))->buf, log_nwrite);
        } else {
          (((&conn->log)))->log_printf((((&conn->log)))->user_data, "%s", (((&conn->log)))->buf);
        }
      } while (0);
    } while (0);
    conn->tx.ecn.state = NGTCP2_ECN_STATE_CAPABLE;
  }
  if (fr->type == 3U) {
    if (fr->ecn.ce > pktns->acktr.ecn.ack.ce) {
      cc_ack->ecn_ce = 1;
      if (cc_ack->largest_pkt_sent_ts != (18446744073709551615UL)) {
        sent_ts = cc_ack->largest_pkt_sent_ts;
      } else
        if (cc_ack->latest_acked_pkt_sent_ts != (18446744073709551615UL)) {
          sent_ts = cc_ack->latest_acked_pkt_sent_ts;
        } else {
          sent_ts = (18446744073709551615UL);
        }
      if (cc->congestion_event && sent_ts != (18446744073709551615UL)) {
        cc->congestion_event(cc, cstat, sent_ts, cc_ack, ts);
      }
      cc_ack->ecn_ce = fr->largest_ack >= pktns->rtb.cc_pkt_num;
      if (cc_ack->ecn_ce) {
        pktns->rtb.rst->loss_recovery_undo = 0;
      }
    }
    pktns->acktr.ecn.ack.ect0 = fr->ecn.ect0;
    pktns->acktr.ecn.ack.ect1 = fr->ecn.ect1;
    pktns->acktr.ecn.ack.ce = fr->ecn.ce;
  }
}

c_proto static int rtb_detect_lost_pkt(ngtcp2_rtb * rtb, ngtcp2_cc_ack * cc_ack, ngtcp2_conn * conn, ngtcp2_pktns * pktns, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts);

c_fn ngtcp2_ssize ngtcp2_rtb_recv_ack(ngtcp2_rtb * rtb, const ngtcp2_ack * fr, ngtcp2_conn_stat * cstat, ngtcp2_conn * conn, ngtcp2_pktns * pktns, ngtcp2_tstamp pkt_ts, ngtcp2_tstamp ts) {
  ngtcp2_rtb_entry * ent;
  int64_t largest_ack = fr->largest_ack;
  int64_t min_ack;
  size_t i;
  int rv;
  ngtcp2_ksl_it it;
  size_t num_acked = 0;
  size_t num_cc_acked = 0;
  int64_t pkt_num;
  ngtcp2_cc * cc = rtb->cc;
  ngtcp2_rtb_entry * acked_ent = ((void *)0);
  int ack_eliciting_pkt_acked = 0;
  size_t ecn_acked = 0;
  int verify_ecn = 0;
  ngtcp2_cc_ack cc_ack = { 0, 0, 0, (18446744073709551615UL), (18446744073709551615UL), (18446744073709551615UL), (18446744073709551615UL), 0 };
  size_t num_lost_pkts = rtb->num_lost_pkts - rtb->num_lost_ignore_pkts;
  ngtcp2_tstamp latest_ack_eliciting_pkt_sent_ts = (18446744073709551615UL);
  if (conn && (conn->flags & 2048U) && (conn->flags & 65536U) && largest_ack >= conn->pktns.crypto.tx.ckm->pkt_num) {
    conn->flags &= (uint32_t)~(2048U | 65536U);
    conn->crypto.key_update.confirmed_ts = ts;
    do {
      if ((!((rtb->log))->log_write && !((rtb->log))->log_printf) || !(((rtb->log))->events & ((NGTCP2_LOG_EVENT_CRY)))) {
        break;
      }
      do {
        size_t log_nwrite;
        do {
          char * fmt_destp = (char *)((((rtb->log)))->buf);
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
          (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp((((rtb->log)))), 8))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((((((rtb->log))))->scid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_CRY)))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("key update confirmed"))));
          *fmt_destp = '\x00';
          *(&log_nwrite) = (size_t)(fmt_destp - (char *)((((rtb->log)))->buf));
        } while (0);
        if ((((rtb->log)))->log_write) {
          (((rtb->log)))->log_write((((rtb->log)))->user_data, (((rtb->log)))->buf, log_nwrite);
        } else {
          (((rtb->log)))->log_printf((((rtb->log)))->user_data, "%s", (((rtb->log)))->buf);
        }
      } while (0);
    } while (0);
  }
  if (rtb->largest_acked_tx_pkt_num < largest_ack) {
    rtb->largest_acked_tx_pkt_num = largest_ack;
    verify_ecn = 1;
  }
  ngtcp2_rst_reset_rate_sample(rtb->rst, cstat);
  it = ngtcp2_ksl_lower_bound(&rtb->ents, &largest_ack);
  if (ngtcp2_ksl_it_end(&it)) {
    if (conn && verify_ecn) {
      conn_verify_ecn(conn, pktns, rtb->cc, cstat, fr, ecn_acked, &cc_ack, ts);
    }
    if (cc->on_ack_recv) {
      cc->on_ack_recv(cc, cstat, &cc_ack, ts);
    }
    return 0;
  }
  min_ack = largest_ack - (int64_t)fr->first_ack_range;
  for (; !ngtcp2_ksl_it_end(&it); ) {
    pkt_num = *(int64_t *)ngtcp2_ksl_it_key(&it);
    ((void)(sizeof(((pkt_num <= largest_ack) ? 1 : 0))), __c_stmt_expr({ if (pkt_num <= largest_ack) { } else __assert_fail("pkt_num <= largest_ack", __FILE__, 923, __PRETTY_FUNCTION__); }));
    if (pkt_num < min_ack) {
      break;
    }
    ent = ngtcp2_ksl_it_get(&it);
    if ((ent->flags & 512U) || pkt_ts < ent->ts) {
      rv = -203;
      goto fail;
    }
    if (rtb->largest_acked_tx_pkt_num == pkt_num && pkt_num >= rtb->cc_pkt_num) {
      cc_ack.largest_pkt_sent_ts = ent->ts;
    }
    if (ent->flags & 4U) {
      ack_eliciting_pkt_acked = 1;
    }
    rtb_remove(rtb, &it, &acked_ent, ent, cstat);
  }
  for (i = 0; i < fr->rangecnt; ++i) {
    largest_ack = min_ack - (int64_t)fr->ranges[i].gap - 2;
    min_ack = largest_ack - (int64_t)fr->ranges[i].len;
    it = ngtcp2_ksl_lower_bound(&rtb->ents, &largest_ack);
    if (ngtcp2_ksl_it_end(&it)) {
      break;
    }
    for (; !ngtcp2_ksl_it_end(&it); ) {
      pkt_num = *(int64_t *)ngtcp2_ksl_it_key(&it);
      if (pkt_num < min_ack) {
        break;
      }
      ent = ngtcp2_ksl_it_get(&it);
      if ((ent->flags & 512U) || pkt_ts < ent->ts) {
        rv = -203;
        goto fail;
      }
      if (ent->flags & 4U) {
        ack_eliciting_pkt_acked = 1;
      }
      rtb_remove(rtb, &it, &acked_ent, ent, cstat);
    }
  }
  if (cc_ack.largest_pkt_sent_ts != (18446744073709551615UL) && ack_eliciting_pkt_acked) {
    cc_ack.rtt = ngtcp2_max_unsigned_long_int((pkt_ts - cc_ack.largest_pkt_sent_ts), (((ngtcp2_duration)1ULL)));
    ngtcp2_conn_update_rtt(conn, cc_ack.rtt, fr->ack_delay_unscaled, ts);
  }
  if (conn) {
    for (ent = acked_ent; ent; ent = acked_ent) {
      if (ent->hd.pkt_num >= pktns->tx.ecn.start_pkt_num && (ent->flags & 32U)) {
        ++ecn_acked;
      }
      rv = process_acked_pkt(ent, conn, pktns);
      if (rv != 0) {
        goto fail;
      }
      if (ent->hd.pkt_num >= rtb->cc_pkt_num) {
        ((void)(sizeof(((cc_ack.pkt_delivered <= ent->rst.delivered) ? 1 : 0))), __c_stmt_expr({ if (cc_ack.pkt_delivered <= ent->rst.delivered) { } else __assert_fail("cc_ack.pkt_delivered <= ent->rst.delivered", __FILE__, 1001, __PRETTY_FUNCTION__); }));
        if (cc_ack.latest_acked_pkt_sent_ts == (18446744073709551615UL) || cc_ack.latest_acked_pkt_sent_ts < ent->ts) {
          cc_ack.latest_acked_pkt_sent_ts = ent->ts;
        }
        if ((ent->flags & 4U) && (latest_ack_eliciting_pkt_sent_ts == (18446744073709551615UL) || latest_ack_eliciting_pkt_sent_ts < ent->ts)) {
          latest_ack_eliciting_pkt_sent_ts = ent->ts;
        }
        cc_ack.bytes_delivered += ent->pktlen;
        cc_ack.pkt_delivered = ent->rst.delivered;
        rtb_on_pkt_acked(rtb, ent, cstat, pktns, ts);
        ++num_cc_acked;
      }
      ++num_acked;
      acked_ent = ent->next;
      ngtcp2_rtb_entry_objalloc_del(ent, rtb->rtb_entry_objalloc, rtb->frc_objalloc, rtb->mem);
    }
  } else {
    for (ent = acked_ent; ent; ent = acked_ent) {
      rtb_on_pkt_acked(rtb, ent, cstat, pktns, ts);
      acked_ent = ent->next;
      ++num_cc_acked;
      ++num_acked;
      ngtcp2_rtb_entry_objalloc_del(ent, rtb->rtb_entry_objalloc, rtb->frc_objalloc, rtb->mem);
    }
  }
  if (latest_ack_eliciting_pkt_sent_ts != (18446744073709551615UL)) {
    cc_ack.latest_rtt = ngtcp2_max_unsigned_long_int((pkt_ts - latest_ack_eliciting_pkt_sent_ts), (((ngtcp2_duration)1ULL)));
  }
  if (!cc->on_loss_recovery_start && cc->on_spurious_congestion && num_lost_pkts && rtb->num_lost_pkts == rtb->num_lost_ignore_pkts) {
    cc->on_spurious_congestion(cc, cstat, ts);
  }
  if (num_cc_acked) {
    ngtcp2_rst_on_ack_recv(rtb->rst, cstat);
  }
  if (num_acked) {
    if (conn) {
      rv = rtb_detect_lost_pkt(rtb, &cc_ack, conn, pktns, cstat, ts);
      if (rv != 0) {
        return rv;
      }
    }
  }
  if (num_cc_acked) {
    rtb->rst->rs.lost = rtb->rst->lost - rtb->rst->rs.prior_lost;
  }
  if (conn && verify_ecn) {
    conn_verify_ecn(conn, pktns, rtb->cc, cstat, fr, ecn_acked, &cc_ack, ts);
  }
  if (rtb->rst->loss_recovery_undo && !rtb->rst->loss_recovery_pending) {
    rtb->rst->loss_recovery_undo = 0;
    if (cc->on_spurious_congestion) {
      cc->on_spurious_congestion(cc, cstat, ts);
    }
  }
  if (cc->on_ack_recv) {
    cc->on_ack_recv(cc, cstat, &cc_ack, ts);
  }
  return (ngtcp2_ssize)num_acked;
  fail:
  for (ent = acked_ent; ent; ent = acked_ent) {
    acked_ent = ent->next;
    rtb_discard_loss(rtb, ent);
    ngtcp2_rtb_entry_objalloc_del(ent, rtb->rtb_entry_objalloc, rtb->frc_objalloc, rtb->mem);
  }
  return rv;
}

c_fn static int rtb_pkt_lost(ngtcp2_rtb * rtb, ngtcp2_conn_stat * cstat, const ngtcp2_rtb_entry * ent, ngtcp2_duration loss_delay, size_t pkt_thres, const ngtcp2_pktns * pktns, ngtcp2_tstamp ts) {
  ngtcp2_tstamp loss_time;
  if (ngtcp2_tstamp_elapsed(ent->ts, loss_delay, ts) || rtb->largest_acked_tx_pkt_num >= ent->hd.pkt_num + (int64_t)pkt_thres) {
    return 1;
  }
  loss_time = cstat->loss_time[pktns->id];
  if (loss_time == (18446744073709551615UL)) {
    loss_time = ent->ts + loss_delay;
  } else {
    loss_time = ngtcp2_min_unsigned_long_int((loss_time), (ent->ts + loss_delay));
  }
  cstat->loss_time[pktns->id] = loss_time;
  return 0;
}

c_fn static ngtcp2_duration compute_pkt_loss_delay(const ngtcp2_conn_stat * cstat) {
  ngtcp2_duration loss_delay = ngtcp2_max_unsigned_long_int((cstat->latest_rtt), (cstat->smoothed_rtt)) * 9 / 8;
  return ngtcp2_max_unsigned_long_int((loss_delay), (((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL)))))));
}

c_fn static int conn_all_ecn_pkt_lost(ngtcp2_conn * conn) {
  ngtcp2_pktns * in_pktns = conn->in_pktns;
  ngtcp2_pktns * hs_pktns = conn->hs_pktns;
  ngtcp2_pktns * pktns = &conn->pktns;
  return (!in_pktns || in_pktns->tx.ecn.validation_pkt_sent == in_pktns->tx.ecn.validation_pkt_lost) && (!hs_pktns || hs_pktns->tx.ecn.validation_pkt_sent == hs_pktns->tx.ecn.validation_pkt_lost) && pktns->tx.ecn.validation_pkt_sent == pktns->tx.ecn.validation_pkt_lost;
}

c_fn static int rtb_detect_lost_pkt(ngtcp2_rtb * rtb, ngtcp2_cc_ack * cc_ack, ngtcp2_conn * conn, ngtcp2_pktns * pktns, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts) {
  ngtcp2_rtb_entry * ent;
  ngtcp2_duration loss_delay;
  ngtcp2_ksl_it it;
  ngtcp2_tstamp latest_ts;
  ngtcp2_tstamp oldest_ts;
  ngtcp2_tstamp latest_cc_pkt_sent_ts = (18446744073709551615UL);
  int64_t last_lost_pkt_num;
  ngtcp2_duration loss_window;
  ngtcp2_duration congestion_period;
  ngtcp2_cc * cc = rtb->cc;
  int rv;
  uint64_t pkt_thres = rtb->cc_bytes_in_flight / cstat->max_tx_udp_payload_size / 2;
  size_t ecn_pkt_lost = 0;
  ngtcp2_tstamp start_ts;
  ngtcp2_duration pto = ngtcp2_conn_compute_pto(conn, pktns);
  uint64_t bytes_lost = 0;
  uint64_t pkt_bytes_lost;
  ngtcp2_duration max_ack_delay;
  pkt_thres = ngtcp2_max_unsigned_long_int((pkt_thres), (3));
  pkt_thres = ngtcp2_min_unsigned_long_int((pkt_thres), (256));
  cstat->loss_time[pktns->id] = (18446744073709551615UL);
  loss_delay = compute_pkt_loss_delay(cstat);
  it = ngtcp2_ksl_lower_bound(&rtb->ents, &rtb->largest_acked_tx_pkt_num);
  for (; !ngtcp2_ksl_it_end(&it); ngtcp2_ksl_it_next(&it)) {
    ent = ngtcp2_ksl_it_get(&it);
    if (ent->flags & 16U) {
      break;
    }
    if (rtb_pkt_lost(rtb, cstat, ent, loss_delay, (size_t)pkt_thres, pktns, ts)) {
      latest_ts = oldest_ts = (18446744073709551615UL);
      last_lost_pkt_num = -1;
      max_ack_delay = conn->remote.transport_params ? conn->remote.transport_params->max_ack_delay : 0;
      congestion_period = (cstat->smoothed_rtt + ngtcp2_max_unsigned_long_int((4 * cstat->rttvar), (((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))))) + max_ack_delay) * 3;
      start_ts = ngtcp2_max_unsigned_long_int((conn->handshake_confirmed_ts), (cstat->first_rtt_sample_ts));
      for (; !ngtcp2_ksl_it_end(&it); ngtcp2_ksl_it_next(&it)) {
        ent = ngtcp2_ksl_it_get(&it);
        if (latest_ts == (18446744073709551615UL)) {
          if (ent->ts >= start_ts && !(ent->flags & (128U | 512U))) {
            latest_ts = oldest_ts = ent->ts;
            last_lost_pkt_num = ent->hd.pkt_num;
          }
        } else
          if (last_lost_pkt_num == ent->hd.pkt_num + 1 && ent->ts >= start_ts) {
            last_lost_pkt_num = ent->hd.pkt_num;
            if (!(ent->flags & (128U | 512U))) {
              oldest_ts = ent->ts;
            }
          } else {
            last_lost_pkt_num = -1;
          }
        if ((ent->flags & 16U)) {
          if (pktns->id != NGTCP2_PKTNS_ID_APPLICATION || last_lost_pkt_num == -1 || latest_ts - oldest_ts >= congestion_period) {
            break;
          }
          continue;
        }
        if (ent->hd.pkt_num >= pktns->tx.ecn.start_pkt_num && (ent->flags & 32U)) {
          ++ecn_pkt_lost;
        }
        pkt_bytes_lost = rtb_on_remove(rtb, ent, cstat);
        if (pkt_bytes_lost && bytes_lost == 0) {
          latest_cc_pkt_sent_ts = ent->ts;
          if (cc->on_loss_recovery_start && cc->on_loss_recovery_start(cc, cstat, latest_cc_pkt_sent_ts)) {
            ++rtb->rst->loss_recovery_id;
            rtb->rst->loss_recovery_pending = 0;
            rtb->rst->loss_recovery_undo = 1;
          }
        }
        bytes_lost += pkt_bytes_lost;
        rv = rtb_on_pkt_lost(rtb, ent, cstat, conn, pktns, ts);
        if (rv != 0) {
          return rv;
        }
        if (pkt_bytes_lost && rtb->rst->loss_recovery_undo) {
          ent->loss_recovery_id = rtb->rst->loss_recovery_id;
          ++rtb->rst->loss_recovery_pending;
        }
      }
      if (bytes_lost == 0) {
        break;
      }
      switch (conn->tx.ecn.state) {
      case NGTCP2_ECN_STATE_TESTING:
        if (conn->tx.ecn.validation_start_ts == (18446744073709551615UL)) {
          break;
        }
      if (ts - conn->tx.ecn.validation_start_ts < 3 * pto) {
        pktns->tx.ecn.validation_pkt_lost += ecn_pkt_lost;
        ((void)(sizeof(((pktns->tx.ecn.validation_pkt_sent >= pktns->tx.ecn.validation_pkt_lost) ? 1 : 0))), __c_stmt_expr({ if (pktns->tx.ecn.validation_pkt_sent >= pktns->tx.ecn.validation_pkt_lost) { } else __assert_fail("pktns->tx.ecn.validation_pkt_sent >= pktns->tx.ecn.validation_pkt_lost", __FILE__, 1279, __PRETTY_FUNCTION__); }));
        break;
      }
      conn->tx.ecn.state = NGTCP2_ECN_STATE_UNKNOWN;
      case NGTCP2_ECN_STATE_UNKNOWN:
        pktns->tx.ecn.validation_pkt_lost += ecn_pkt_lost;
      ((void)(sizeof(((pktns->tx.ecn.validation_pkt_sent >= pktns->tx.ecn.validation_pkt_lost) ? 1 : 0))), __c_stmt_expr({ if (pktns->tx.ecn.validation_pkt_sent >= pktns->tx.ecn.validation_pkt_lost) { } else __assert_fail("pktns->tx.ecn.validation_pkt_sent >= pktns->tx.ecn.validation_pkt_lost", __FILE__, 1289, __PRETTY_FUNCTION__); }));
      if (conn_all_ecn_pkt_lost(conn)) {
        conn->tx.ecn.state = NGTCP2_ECN_STATE_FAILED;
      }
      break;
      default:
        break;
      }
      cc_ack->bytes_lost = bytes_lost;
      if (cc->congestion_event) {
        cc->congestion_event(cc, cstat, latest_cc_pkt_sent_ts, cc_ack, ts);
      }
      loss_window = latest_ts - oldest_ts;
      if (pktns->id == NGTCP2_PKTNS_ID_APPLICATION && loss_window && loss_window >= congestion_period) {
        do {
          if ((!(rtb->log)->log_write && !(rtb->log)->log_printf) || !((rtb->log)->events & (NGTCP2_LOG_EVENT_LDC))) {
            break;
          }
          do {
            size_t log_nwrite;
            do {
              char * fmt_destp = (char *)(((rtb->log))->buf);
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
              (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((rtb->log))), 8))));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((rtb->log)))->scid)));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_LDC))))));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("persistent congestion loss_window=")));
              (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((loss_window)));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" congestion_period=")));
              (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((congestion_period)));
              *fmt_destp = '\x00';
              *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((rtb->log))->buf));
            } while (0);
            if (((rtb->log))->log_write) {
              ((rtb->log))->log_write(((rtb->log))->user_data, ((rtb->log))->buf, log_nwrite);
            } else {
              ((rtb->log))->log_printf(((rtb->log))->user_data, "%s", ((rtb->log))->buf);
            }
          } while (0);
        } while (0);
        cstat->min_rtt = (18446744073709551615UL);
        cstat->smoothed_rtt = conn->local.settings.initial_rtt;
        cstat->rttvar = conn->local.settings.initial_rtt / 2;
        cstat->first_rtt_sample_ts = (18446744073709551615UL);
        if (cc->on_persistent_congestion) {
          cc->on_persistent_congestion(cc, cstat, ts);
        }
      }
      break;
    }
  }
  ngtcp2_rtb_remove_excessive_lost_pkt(rtb, (size_t)pkt_thres, cstat, ts);
  return 0;
}

c_fn int ngtcp2_rtb_detect_lost_pkt(ngtcp2_rtb * rtb, ngtcp2_conn * conn, ngtcp2_pktns * pktns, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts) {
  return rtb_detect_lost_pkt(rtb, &(ngtcp2_cc_ack){ 0, 0, 0, (18446744073709551615UL), (18446744073709551615UL), (18446744073709551615UL), (18446744073709551615UL), 0 }, conn, pktns, cstat, ts);
}

c_fn static void rtb_on_lost_pkt_removed(ngtcp2_rtb * rtb, ngtcp2_rtb_entry * ent, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts) {
  ngtcp2_cc * cc = rtb->cc;
  ((void)(sizeof(((ent->flags & 16U) ? 1 : 0))), __c_stmt_expr({ if (ent->flags & 16U) { } else __assert_fail("ent->flags & NGTCP2_RTB_ENTRY_FLAG_LOST_RETRANSMITTED", __FILE__, 1361, __PRETTY_FUNCTION__); }));
  rtb_discard_loss(rtb, ent);
  .-rtb->num_lost_pkts;
  if (ent->flags & (128U | 512U)) {
    .-rtb->num_lost_ignore_pkts;
    return;
  }
  if (cc->on_pkt_lost_confirmed) {
    cc->on_pkt_lost_confirmed(cc, cstat, ts);
  }
}

c_fn void ngtcp2_rtb_remove_excessive_lost_pkt(ngtcp2_rtb * rtb, size_t n, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts) {
  ngtcp2_ksl_it it = ngtcp2_ksl_end(&rtb->ents);
  ngtcp2_rtb_entry * ent;
  int rv;
  (void)rv;
  for (; rtb->num_lost_pkts > n; ) {
    ((void)(sizeof(((ngtcp2_ksl_it_end(&it)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_ksl_it_end(&it)) { } else __assert_fail("ngtcp2_ksl_it_end(&it)", __FILE__, 1387, __PRETTY_FUNCTION__); }));
    ngtcp2_ksl_it_prev(&it);
    ent = ngtcp2_ksl_it_get(&it);
    ((void)(sizeof(((ent->flags & 16U) ? 1 : 0))), __c_stmt_expr({ if (ent->flags & 16U) { } else __assert_fail("ent->flags & NGTCP2_RTB_ENTRY_FLAG_LOST_RETRANSMITTED", __FILE__, 1391, __PRETTY_FUNCTION__); }));
    do {
      if ((!(rtb->log)->log_write && !(rtb->log)->log_printf) || !((rtb->log)->events & (NGTCP2_LOG_EVENT_LDC))) {
        break;
      }
      do {
        size_t log_nwrite;
        do {
          char * fmt_destp = (char *)(((rtb->log))->buf);
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
          (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((rtb->log))), 8))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((rtb->log)))->scid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_LDC))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("removing stale lost pkn=")));
          (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), ((ent->hd.pkt_num)));
          *fmt_destp = '\x00';
          *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((rtb->log))->buf));
        } while (0);
        if (((rtb->log))->log_write) {
          ((rtb->log))->log_write(((rtb->log))->user_data, ((rtb->log))->buf, log_nwrite);
        } else {
          ((rtb->log))->log_printf(((rtb->log))->user_data, "%s", ((rtb->log))->buf);
        }
      } while (0);
    } while (0);
    rtb_on_lost_pkt_removed(rtb, ent, cstat, ts);
    rv = ngtcp2_ksl_remove_hint(&rtb->ents, &it, &it, &ent->hd.pkt_num);
    ((void)(sizeof(((0 == rv) ? 1 : 0))), __c_stmt_expr({ if (0 == rv) { } else __assert_fail("0 == rv", __FILE__, 1399, __PRETTY_FUNCTION__); }));
    ngtcp2_rtb_entry_objalloc_del(ent, rtb->rtb_entry_objalloc, rtb->frc_objalloc, rtb->mem);
  }
}

c_fn void ngtcp2_rtb_remove_expired_lost_pkt(ngtcp2_rtb * rtb, ngtcp2_duration timeout, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts) {
  ngtcp2_ksl_it it;
  ngtcp2_rtb_entry * ent;
  int rv;
  (void)rv;
  if (rtb->num_lost_pkts == 0) {
    return;
  }
  it = ngtcp2_ksl_end(&rtb->ents);
  for (; rtb->num_lost_pkts; ) {
    ((void)(sizeof(((ngtcp2_ksl_it_end(&it)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_ksl_it_end(&it)) { } else __assert_fail("ngtcp2_ksl_it_end(&it)", __FILE__, 1421, __PRETTY_FUNCTION__); }));
    ngtcp2_ksl_it_prev(&it);
    ent = ngtcp2_ksl_it_get(&it);
    ((void)(sizeof(((ent->flags & 16U) ? 1 : 0))), __c_stmt_expr({ if (ent->flags & 16U) { } else __assert_fail("ent->flags & NGTCP2_RTB_ENTRY_FLAG_LOST_RETRANSMITTED", __FILE__, 1426, __PRETTY_FUNCTION__); }));
    if (ts - ent->lost_ts < timeout) {
      return;
    }
    do {
      if ((!(rtb->log)->log_write && !(rtb->log)->log_printf) || !((rtb->log)->events & (NGTCP2_LOG_EVENT_LDC))) {
        break;
      }
      do {
        size_t log_nwrite;
        do {
          char * fmt_destp = (char *)(((rtb->log))->buf);
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
          (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((rtb->log))), 8))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((rtb->log)))->scid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_LDC))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("removing stale lost pkn=")));
          (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), ((ent->hd.pkt_num)));
          *fmt_destp = '\x00';
          *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((rtb->log))->buf));
        } while (0);
        if (((rtb->log))->log_write) {
          ((rtb->log))->log_write(((rtb->log))->user_data, ((rtb->log))->buf, log_nwrite);
        } else {
          ((rtb->log))->log_printf(((rtb->log))->user_data, "%s", ((rtb->log))->buf);
        }
      } while (0);
    } while (0);
    rtb_on_lost_pkt_removed(rtb, ent, cstat, ts);
    rv = ngtcp2_ksl_remove_hint(&rtb->ents, &it, &it, &ent->hd.pkt_num);
    ((void)(sizeof(((0 == rv) ? 1 : 0))), __c_stmt_expr({ if (0 == rv) { } else __assert_fail("0 == rv", __FILE__, 1438, __PRETTY_FUNCTION__); }));
    ngtcp2_rtb_entry_objalloc_del(ent, rtb->rtb_entry_objalloc, rtb->frc_objalloc, rtb->mem);
  }
}

c_fn ngtcp2_tstamp ngtcp2_rtb_lost_pkt_ts(const ngtcp2_rtb * rtb) {
  ngtcp2_ksl_it it;
  ngtcp2_rtb_entry * ent;
  if (ngtcp2_ksl_len(&rtb->ents) == 0) {
    return (18446744073709551615UL);
  }
  it = ngtcp2_ksl_end(&rtb->ents);
  ngtcp2_ksl_it_prev(&it);
  ent = ngtcp2_ksl_it_get(&it);
  if (!(ent->flags & 16U)) {
    return (18446744073709551615UL);
  }
  return ent->lost_ts;
}

c_fn static int rtb_reclaim_frame_on_retry(ngtcp2_rtb * rtb, ngtcp2_conn * conn, ngtcp2_pktns * pktns, ngtcp2_rtb_entry * ent) {
  ngtcp2_frame_chain * * pfrc = &ent->frc;
  ngtcp2_frame_chain * frc;
  ngtcp2_stream * sfr;
  ngtcp2_strm * strm;
  int rv;
  for (; *pfrc; ) {
    switch ((*pfrc)->fr.hd.type) {
    case 8U:
      frc = *pfrc;
    *pfrc = frc->next;
    frc->next = ((void *)0);
    sfr = &frc->fr.stream;
    strm = ngtcp2_conn_find_stream(conn, sfr->stream_id);
    if (!strm || (strm->flags & 4U)) {
      ngtcp2_frame_chain_objalloc_del(frc, rtb->frc_objalloc, rtb->mem);
      break;
    }
    if (sfr->offset == 0 && sfr->datacnt == 0 && !sfr->fin && (strm->tx.offset || (strm->flags & 2U))) {
      ngtcp2_frame_chain_objalloc_del(frc, rtb->frc_objalloc, rtb->mem);
      break;
    }
    rv = ngtcp2_strm_streamfrq_push(strm, frc);
    if (rv != 0) {
      ngtcp2_frame_chain_objalloc_del(frc, rtb->frc_objalloc, rtb->mem);
      return rv;
    }
    rv = ngtcp2_conn_tx_strmq_push_if_not(conn, strm);
    if (rv != 0) {
      return rv;
    }
    break;
    case 6U:
      frc = *pfrc;
    *pfrc = frc->next;
    frc->next = ((void *)0);
    rv = ngtcp2_strm_streamfrq_push(&pktns->crypto.strm, frc);
    if (rv != 0) {
      ngtcp2_frame_chain_objalloc_del(frc, rtb->frc_objalloc, rtb->mem);
      return rv;
    }
    break;
    case 48U:
    case 49U:
      frc = *pfrc;
    if (conn->callbacks.lost_datagram) {
      rv = conn->callbacks.lost_datagram(conn, frc->fr.datagram.dgram_id, conn->user_data);
      if (rv != 0) {
        return -502;
      }
    }
    *pfrc = (*pfrc)->next;
    ngtcp2_frame_chain_objalloc_del(frc, rtb->frc_objalloc, rtb->mem);
    break;
    default:
      pfrc = &(*pfrc)->next;
    }
  }
  *pfrc = pktns->tx.frq;
  pktns->tx.frq = ent->frc;
  ent->frc = ((void *)0);
  return 0;
}

c_fn int ngtcp2_rtb_reclaim_on_retry(ngtcp2_rtb * rtb, ngtcp2_conn * conn, ngtcp2_pktns * pktns, ngtcp2_conn_stat * cstat) {
  ngtcp2_rtb_entry * ent;
  ngtcp2_ksl_it it = ngtcp2_ksl_begin(&rtb->ents);
  int rv;
  for (; !ngtcp2_ksl_it_end(&it); ) {
    ent = ngtcp2_ksl_it_get(&it);
    rtb_on_remove(rtb, ent, cstat);
    rv = ngtcp2_ksl_remove_hint(&rtb->ents, &it, &it, &ent->hd.pkt_num);
    ((void)(sizeof(((0 == rv) ? 1 : 0))), __c_stmt_expr({ if (0 == rv) { } else __assert_fail("0 == rv", __FILE__, 1562, __PRETTY_FUNCTION__); }));
    if (!(ent->flags & 512U)) {
      ngtcp2_log_pkt_lost(rtb->log, ent->hd.pkt_num, ent->hd.type, ent->hd.flags, ent->ts);
      if (rtb->qlog) {
        ngtcp2_qlog_pkt_lost(rtb->qlog, ent);
      }
    }
    ((void)(sizeof(((!(ent->flags & 16U)) ? 1 : 0))), __c_stmt_expr({ if (!(ent->flags & 16U)) { } else __assert_fail("!(ent->flags & NGTCP2_RTB_ENTRY_FLAG_LOST_RETRANSMITTED)", __FILE__, 1574, __PRETTY_FUNCTION__); }));
    ((void)(sizeof(((0 == rtb->num_lost_pkts) ? 1 : 0))), __c_stmt_expr({ if (0 == rtb->num_lost_pkts) { } else __assert_fail("0 == rtb->num_lost_pkts", __FILE__, 1575, __PRETTY_FUNCTION__); }));
    ((void)(sizeof(((0 == rtb->num_lost_ignore_pkts) ? 1 : 0))), __c_stmt_expr({ if (0 == rtb->num_lost_ignore_pkts) { } else __assert_fail("0 == rtb->num_lost_ignore_pkts", __FILE__, 1576, __PRETTY_FUNCTION__); }));
    ((void)(sizeof(((!(ent->flags & 128U)) ? 1 : 0))), __c_stmt_expr({ if (!(ent->flags & 128U)) { } else __assert_fail("!(ent->flags & NGTCP2_RTB_ENTRY_FLAG_PMTUD_PROBE)", __FILE__, 1579, __PRETTY_FUNCTION__); }));
    if (ent->flags & 8U) {
      do {
        if ((!(rtb->log)->log_write && !(rtb->log)->log_printf) || !((rtb->log)->events & (NGTCP2_LOG_EVENT_LDC))) {
          break;
        }
        do {
          size_t log_nwrite;
          do {
            char * fmt_destp = (char *)(((rtb->log))->buf);
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
            (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((rtb->log))), 8))));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((rtb->log)))->scid)));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_LDC))))));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("pkn=")));
            (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), ((ent->hd.pkt_num)));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" has already been reclaimed on PTO")));
            *fmt_destp = '\x00';
            *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((rtb->log))->buf));
          } while (0);
          if (((rtb->log))->log_write) {
            ((rtb->log))->log_write(((rtb->log))->user_data, ((rtb->log))->buf, log_nwrite);
          } else {
            ((rtb->log))->log_printf(((rtb->log))->user_data, "%s", ((rtb->log))->buf);
          }
        } while (0);
      } while (0);
      ngtcp2_rtb_entry_objalloc_del(ent, rtb->rtb_entry_objalloc, rtb->frc_objalloc, rtb->mem);
      continue;
    }
    if (!(ent->flags & 2U) && (!(ent->flags & 64U) || !conn->callbacks.lost_datagram)) {
      ngtcp2_rtb_entry_objalloc_del(ent, rtb->rtb_entry_objalloc, rtb->frc_objalloc, rtb->mem);
      continue;
    }
    rv = rtb_reclaim_frame_on_retry(rtb, conn, pktns, ent);
    ngtcp2_rtb_entry_objalloc_del(ent, rtb->rtb_entry_objalloc, rtb->frc_objalloc, rtb->mem);
    if (rv != 0) {
      return rv;
    }
  }
  return 0;
}

c_fn void ngtcp2_rtb_remove_early_data(ngtcp2_rtb * rtb, ngtcp2_conn_stat * cstat) {
  ngtcp2_rtb_entry * ent;
  ngtcp2_ksl_it it;
  int rv;
  (void)rv;
  it = ngtcp2_ksl_begin(&rtb->ents);
  for (; !ngtcp2_ksl_it_end(&it); ) {
    ent = ngtcp2_ksl_it_get(&it);
    if (ent->hd.type != NGTCP2_PKT_0RTT) {
      ngtcp2_ksl_it_next(&it);
      continue;
    }
    rtb_discard_loss(rtb, ent);
    rtb_on_remove(rtb, ent, cstat);
    rv = ngtcp2_ksl_remove_hint(&rtb->ents, &it, &it, &ent->hd.pkt_num);
    ((void)(sizeof(((0 == rv) ? 1 : 0))), __c_stmt_expr({ if (0 == rv) { } else __assert_fail("0 == rv", __FILE__, 1632, __PRETTY_FUNCTION__); }));
    ngtcp2_rtb_entry_objalloc_del(ent, rtb->rtb_entry_objalloc, rtb->frc_objalloc, rtb->mem);
  }
}

c_fn int ngtcp2_rtb_empty(const ngtcp2_rtb * rtb) {
  return ngtcp2_ksl_len(&rtb->ents) == 0;
}

c_fn void ngtcp2_rtb_reset_cc_state(ngtcp2_rtb * rtb, int64_t cc_pkt_num) {
  rtb->cc_pkt_num = cc_pkt_num;
  rtb->cc_bytes_in_flight = 0;
}

c_fn ngtcp2_ssize ngtcp2_rtb_reclaim_on_pto(ngtcp2_rtb * rtb, ngtcp2_conn * conn, ngtcp2_pktns * pktns, size_t num_pkts) {
  ngtcp2_ksl_it it;
  ngtcp2_rtb_entry * ent;
  ngtcp2_ssize reclaimed;
  size_t atmost = num_pkts;
  it = ngtcp2_ksl_lower_bound(&rtb->ents, &rtb->pto_reclaim_pkt_num);
  for (; !ngtcp2_ksl_it_begin(&it) && num_pkts; ) {
    ngtcp2_ksl_it_prev(&it);
    ent = ngtcp2_ksl_it_get(&it);
    rtb->pto_reclaim_pkt_num = ent->hd.pkt_num;
    if ((ent->flags & (16U | 8U)) || !(ent->flags & 2U)) {
      continue;
    }
    ((void)(sizeof(((ent->frc) ? 1 : 0))), __c_stmt_expr({ if (ent->frc) { } else __assert_fail("ent->frc", __FILE__, 1668, __PRETTY_FUNCTION__); }));
    reclaimed = rtb_reclaim_frame(rtb, 0U, conn, pktns, ent);
    if (reclaimed < 0) {
      return reclaimed;
    }
    ent->flags |= 8U;
    ((void)(sizeof(((rtb->num_retransmittable) ? 1 : 0))), __c_stmt_expr({ if (rtb->num_retransmittable) { } else __assert_fail("rtb->num_retransmittable", __FILE__, 1680, __PRETTY_FUNCTION__); }));
    .-rtb->num_retransmittable;
    if (reclaimed == 0) {
      continue;
    }
    if (ent->flags & 256U) {
      ent->flags &= (uint16_t)~256U;
      ((void)(sizeof(((rtb->num_pto_eliciting) ? 1 : 0))), __c_stmt_expr({ if (rtb->num_pto_eliciting) { } else __assert_fail("rtb->num_pto_eliciting", __FILE__, 1694, __PRETTY_FUNCTION__); }));
      .-rtb->num_pto_eliciting;
    }
    .-num_pkts;
  }
  return (ngtcp2_ssize)(atmost - num_pkts);
}

c_tu_end sourceTU

end Ngtcp2.Rtb
