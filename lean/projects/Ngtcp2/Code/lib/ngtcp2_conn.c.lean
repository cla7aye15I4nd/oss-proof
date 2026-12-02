import C99.DSL
import Ngtcp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Conn

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred struct_valid [tags, m] := Ngtcp2.Spec.StructValid
c_spec_pred struct_valid_out [tags, m'] := Ngtcp2.Spec.StructValid
c_spec_pred struct_writable [tags, owned, m] := Ngtcp2.Spec.StructWritable
c_spec_pred struct_mut_valid [tags, owned, m] := Ngtcp2.Spec.StructMutValid
c_spec_pred tls_native_handle_post [tags, m] := Ngtcp2.Spec.TlsNativeHandlePost

c_tu_begin sourceTU "lib/ngtcp2_conn.c"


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

c_typedef unsigned long uintptr_t;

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

c_proto int ngtcp2_cid_eq(const ngtcp2_cid * a, const ngtcp2_cid * b);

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

c_proto ngtcp2_ssize ngtcp2_transport_params_encode_versioned(uint8_t * dest, size_t destlen, int transport_params_version, const ngtcp2_transport_params * params);

c_proto int ngtcp2_transport_params_decode_versioned(int transport_params_version, ngtcp2_transport_params * params, const uint8_t * data, size_t datalen);

c_proto void ngtcp2_transport_params_del(ngtcp2_transport_params * params, const ngtcp2_mem * mem);

c_proto ngtcp2_ssize ngtcp2_pkt_decode_hd_long(ngtcp2_pkt_hd * dest, const uint8_t * pkt, size_t pktlen);

c_proto ngtcp2_ssize ngtcp2_pkt_decode_hd_short(ngtcp2_pkt_hd * dest, const uint8_t * pkt, size_t pktlen, size_t dcidlen);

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

c_proto ngtcp2_ssize ngtcp2_pkt_write_connection_close(uint8_t * dest, size_t destlen, uint32_t version, const ngtcp2_cid * dcid, const ngtcp2_cid * scid, uint64_t error_code, const uint8_t * reason, size_t reasonlen, ngtcp2_encrypt encrypt, const ngtcp2_crypto_aead * aead, const ngtcp2_crypto_aead_ctx * aead_ctx, const uint8_t * iv, ngtcp2_hp_mask hp_mask, const ngtcp2_crypto_cipher * hp, const ngtcp2_crypto_cipher_ctx * hp_ctx);

c_proto int ngtcp2_accept(ngtcp2_pkt_hd * dest, const uint8_t * pkt, size_t pktlen);

c_proto int ngtcp2_conn_client_new_versioned(ngtcp2_conn * * pconn, const ngtcp2_cid * dcid, const ngtcp2_cid * scid, const ngtcp2_path * path, uint32_t client_chosen_version, int callbacks_version, const ngtcp2_callbacks * callbacks, int settings_version, const ngtcp2_settings * settings, int transport_params_version, const ngtcp2_transport_params * params, const ngtcp2_mem * mem, void * user_data);

c_proto int ngtcp2_conn_server_new_versioned(ngtcp2_conn * * pconn, const ngtcp2_cid * dcid, const ngtcp2_cid * scid, const ngtcp2_path * path, uint32_t client_chosen_version, int callbacks_version, const ngtcp2_callbacks * callbacks, int settings_version, const ngtcp2_settings * settings, int transport_params_version, const ngtcp2_transport_params * params, const ngtcp2_mem * mem, void * user_data);

c_proto void ngtcp2_conn_del(ngtcp2_conn * conn);

c_proto int ngtcp2_conn_read_pkt_versioned(ngtcp2_conn * conn, const ngtcp2_path * path, int pkt_info_version, const ngtcp2_pkt_info * pi, const uint8_t * pkt, size_t pktlen, ngtcp2_tstamp ts);

c_proto ngtcp2_ssize ngtcp2_conn_write_pkt_versioned(ngtcp2_conn * conn, ngtcp2_path * path, int pkt_info_version, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, ngtcp2_tstamp ts);

c_proto int ngtcp2_conn_continue_handshake(ngtcp2_conn * conn, ngtcp2_tstamp ts);

c_proto void ngtcp2_conn_tls_handshake_completed(ngtcp2_conn * conn);

c_proto int ngtcp2_conn_get_handshake_completed(ngtcp2_conn * conn);

c_proto int ngtcp2_conn_get_handshake_completed2(const ngtcp2_conn * conn);

c_proto int ngtcp2_conn_install_initial_key(ngtcp2_conn * conn, const ngtcp2_crypto_aead_ctx * rx_aead_ctx, const uint8_t * rx_iv, const ngtcp2_crypto_cipher_ctx * rx_hp_ctx, const ngtcp2_crypto_aead_ctx * tx_aead_ctx, const uint8_t * tx_iv, const ngtcp2_crypto_cipher_ctx * tx_hp_ctx, size_t ivlen);

c_proto int ngtcp2_conn_install_vneg_initial_key(ngtcp2_conn * conn, uint32_t version, const ngtcp2_crypto_aead_ctx * rx_aead_ctx, const uint8_t * rx_iv, const ngtcp2_crypto_cipher_ctx * rx_hp_ctx, const ngtcp2_crypto_aead_ctx * tx_aead_ctx, const uint8_t * tx_iv, const ngtcp2_crypto_cipher_ctx * tx_hp_ctx, size_t ivlen);

c_proto int ngtcp2_conn_install_rx_handshake_key(ngtcp2_conn * conn, const ngtcp2_crypto_aead_ctx * aead_ctx, const uint8_t * iv, size_t ivlen, const ngtcp2_crypto_cipher_ctx * hp_ctx);

c_proto int ngtcp2_conn_install_tx_handshake_key(ngtcp2_conn * conn, const ngtcp2_crypto_aead_ctx * aead_ctx, const uint8_t * iv, size_t ivlen, const ngtcp2_crypto_cipher_ctx * hp_ctx);

c_proto int ngtcp2_conn_install_0rtt_key(ngtcp2_conn * conn, const ngtcp2_crypto_aead_ctx * aead_ctx, const uint8_t * iv, size_t ivlen, const ngtcp2_crypto_cipher_ctx * hp_ctx);

c_proto int ngtcp2_conn_install_rx_key(ngtcp2_conn * conn, const uint8_t * secret, size_t secretlen, const ngtcp2_crypto_aead_ctx * aead_ctx, const uint8_t * iv, size_t ivlen, const ngtcp2_crypto_cipher_ctx * hp_ctx);

c_proto int ngtcp2_conn_install_tx_key(ngtcp2_conn * conn, const uint8_t * secret, size_t secretlen, const ngtcp2_crypto_aead_ctx * aead_ctx, const uint8_t * iv, size_t ivlen, const ngtcp2_crypto_cipher_ctx * hp_ctx);

c_proto int ngtcp2_conn_initiate_key_update(ngtcp2_conn * conn, ngtcp2_tstamp ts);

c_proto void ngtcp2_conn_set_tls_error(ngtcp2_conn * conn, int liberr);

c_proto int ngtcp2_conn_get_tls_error(ngtcp2_conn * conn);

c_proto int ngtcp2_conn_get_tls_error2(const ngtcp2_conn * conn);

c_proto void ngtcp2_conn_set_tls_alert(ngtcp2_conn * conn, uint8_t alert);

c_proto uint8_t ngtcp2_conn_get_tls_alert(ngtcp2_conn * conn);

c_proto uint8_t ngtcp2_conn_get_tls_alert2(const ngtcp2_conn * conn);

c_proto void ngtcp2_conn_set_keep_alive_timeout(ngtcp2_conn * conn, ngtcp2_duration timeout);

c_proto ngtcp2_tstamp ngtcp2_conn_get_expiry(ngtcp2_conn * conn);

c_proto ngtcp2_tstamp ngtcp2_conn_get_expiry2(const ngtcp2_conn * conn);

c_proto int ngtcp2_conn_handle_expiry(ngtcp2_conn * conn, ngtcp2_tstamp ts);

c_proto ngtcp2_duration ngtcp2_conn_get_pto(ngtcp2_conn * conn);

c_proto ngtcp2_duration ngtcp2_conn_get_pto2(const ngtcp2_conn * conn);

c_proto int ngtcp2_conn_decode_and_set_remote_transport_params(ngtcp2_conn * conn, const uint8_t * data, size_t datalen);

c_proto const ngtcp2_transport_params * ngtcp2_conn_get_remote_transport_params(ngtcp2_conn * conn);

c_proto const ngtcp2_transport_params * ngtcp2_conn_get_remote_transport_params2(const ngtcp2_conn * conn);

c_proto ngtcp2_ssize ngtcp2_conn_encode_0rtt_transport_params(ngtcp2_conn * conn, uint8_t * dest, size_t destlen);

c_proto ngtcp2_ssize ngtcp2_conn_encode_0rtt_transport_params2(const ngtcp2_conn * conn, uint8_t * dest, size_t destlen);

c_proto int ngtcp2_conn_decode_and_set_0rtt_transport_params(ngtcp2_conn * conn, const uint8_t * data, size_t datalen);

c_proto int ngtcp2_conn_set_local_transport_params_versioned(ngtcp2_conn * conn, int transport_params_version, const ngtcp2_transport_params * params);

c_proto const ngtcp2_transport_params * ngtcp2_conn_get_local_transport_params(ngtcp2_conn * conn);

c_proto const ngtcp2_transport_params * ngtcp2_conn_get_local_transport_params2(const ngtcp2_conn * conn);

c_proto ngtcp2_ssize ngtcp2_conn_encode_local_transport_params(ngtcp2_conn * conn, uint8_t * dest, size_t destlen);

c_proto ngtcp2_ssize ngtcp2_conn_encode_local_transport_params2(const ngtcp2_conn * conn, uint8_t * dest, size_t destlen);

c_proto int ngtcp2_conn_open_bidi_stream(ngtcp2_conn * conn, int64_t * pstream_id, void * stream_user_data);

c_proto int ngtcp2_conn_open_uni_stream(ngtcp2_conn * conn, int64_t * pstream_id, void * stream_user_data);

c_proto int ngtcp2_conn_shutdown_stream(ngtcp2_conn * conn, uint32_t flags, int64_t stream_id, uint64_t app_error_code);

c_proto int ngtcp2_conn_shutdown_stream_write(ngtcp2_conn * conn, uint32_t flags, int64_t stream_id, uint64_t app_error_code);

c_proto int ngtcp2_conn_shutdown_stream_read(ngtcp2_conn * conn, uint32_t flags, int64_t stream_id, uint64_t app_error_code);

c_proto ngtcp2_ssize ngtcp2_conn_write_stream_versioned(ngtcp2_conn * conn, ngtcp2_path * path, int pkt_info_version, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, ngtcp2_ssize * pdatalen, uint32_t flags, int64_t stream_id, const uint8_t * data, size_t datalen, ngtcp2_tstamp ts);

c_proto ngtcp2_ssize ngtcp2_conn_writev_stream_versioned(ngtcp2_conn * conn, ngtcp2_path * path, int pkt_info_version, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, ngtcp2_ssize * pdatalen, uint32_t flags, int64_t stream_id, const ngtcp2_vec * datav, size_t datavcnt, ngtcp2_tstamp ts);

c_proto ngtcp2_ssize ngtcp2_conn_write_datagram_versioned(ngtcp2_conn * conn, ngtcp2_path * path, int pkt_info_version, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, int * paccepted, uint32_t flags, uint64_t dgram_id, const uint8_t * data, size_t datalen, ngtcp2_tstamp ts);

c_proto ngtcp2_ssize ngtcp2_conn_writev_datagram_versioned(ngtcp2_conn * conn, ngtcp2_path * path, int pkt_info_version, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, int * paccepted, uint32_t flags, uint64_t dgram_id, const ngtcp2_vec * datav, size_t datavcnt, ngtcp2_tstamp ts);

c_proto int ngtcp2_conn_in_closing_period(ngtcp2_conn * conn);

c_proto int ngtcp2_conn_in_closing_period2(const ngtcp2_conn * conn);

c_proto int ngtcp2_conn_in_draining_period(ngtcp2_conn * conn);

c_proto int ngtcp2_conn_in_draining_period2(const ngtcp2_conn * conn);

c_proto int ngtcp2_conn_extend_max_stream_offset(ngtcp2_conn * conn, int64_t stream_id, uint64_t datalen);

c_proto void ngtcp2_conn_extend_max_offset(ngtcp2_conn * conn, uint64_t datalen);

c_proto void ngtcp2_conn_extend_max_streams_bidi(ngtcp2_conn * conn, size_t n);

c_proto void ngtcp2_conn_extend_max_streams_uni(ngtcp2_conn * conn, size_t n);

c_proto const ngtcp2_cid * ngtcp2_conn_get_dcid(ngtcp2_conn * conn);

c_proto const ngtcp2_cid * ngtcp2_conn_get_dcid2(const ngtcp2_conn * conn);

c_proto const ngtcp2_cid * ngtcp2_conn_get_client_initial_dcid(ngtcp2_conn * conn);

c_proto const ngtcp2_cid * ngtcp2_conn_get_client_initial_dcid2(const ngtcp2_conn * conn);

c_proto size_t ngtcp2_conn_get_scid(ngtcp2_conn * conn, ngtcp2_cid * dest);

c_proto size_t ngtcp2_conn_get_scid2(const ngtcp2_conn * conn, ngtcp2_cid * dest);

c_struct ngtcp2_cid_token {
  uint64_t seq;
  ngtcp2_cid cid;
  ngtcp2_path_storage ps;
  uint8_t token[16];
  uint8_t token_present;
};

c_typedef struct ngtcp2_cid_token ngtcp2_cid_token;

c_proto size_t ngtcp2_conn_get_active_dcid(ngtcp2_conn * conn, ngtcp2_cid_token * dest);

c_struct ngtcp2_cid_token2 {
  uint64_t seq;
  ngtcp2_cid cid;
  ngtcp2_path_storage ps;
  ngtcp2_stateless_reset_token token;
  uint8_t token_present;
};

c_typedef struct ngtcp2_cid_token2 ngtcp2_cid_token2;

c_proto size_t ngtcp2_conn_get_active_dcid2(ngtcp2_conn * conn, ngtcp2_cid_token2 * dest);

c_proto size_t ngtcp2_conn_get_active_dcid3(const ngtcp2_conn * conn, ngtcp2_cid_token2 * dest);

c_struct ngtcp2_cid_token3 {
  uint64_t seq;
  ngtcp2_cid cid;
  ngtcp2_stateless_reset_token token;
  uint8_t token_present;
};

c_typedef struct ngtcp2_cid_token3 ngtcp2_cid_token3;

c_proto size_t ngtcp2_conn_get_active_dcid4(const ngtcp2_conn * conn, ngtcp2_cid_token3 * dest);

c_proto uint32_t ngtcp2_conn_get_client_chosen_version(ngtcp2_conn * conn);

c_proto uint32_t ngtcp2_conn_get_client_chosen_version2(const ngtcp2_conn * conn);

c_proto uint32_t ngtcp2_conn_get_negotiated_version(ngtcp2_conn * conn);

c_proto uint32_t ngtcp2_conn_get_negotiated_version2(const ngtcp2_conn * conn);

c_proto int ngtcp2_conn_tls_early_data_rejected(ngtcp2_conn * conn);

c_proto int ngtcp2_conn_get_tls_early_data_rejected(ngtcp2_conn * conn);

c_proto int ngtcp2_conn_get_tls_early_data_rejected2(const ngtcp2_conn * conn);

c_proto void ngtcp2_conn_get_conn_info_versioned(ngtcp2_conn * conn, int conn_info_version, ngtcp2_conn_info * cinfo);

c_proto void ngtcp2_conn_get_conn_info2_versioned(const ngtcp2_conn * conn, int conn_info_version, ngtcp2_conn_info * cinfo);

c_proto int ngtcp2_conn_submit_crypto_data(ngtcp2_conn * conn, ngtcp2_encryption_level encryption_level, const uint8_t * data, const size_t datalen);

c_proto int ngtcp2_conn_submit_new_token(ngtcp2_conn * conn, const uint8_t * token, size_t tokenlen);

c_proto void ngtcp2_conn_set_local_addr(ngtcp2_conn * conn, const ngtcp2_addr * addr);

c_proto void ngtcp2_conn_set_path_user_data(ngtcp2_conn * conn, void * path_user_data);

c_proto const ngtcp2_path * ngtcp2_conn_get_path(ngtcp2_conn * conn);

c_proto const ngtcp2_path * ngtcp2_conn_get_path2(const ngtcp2_conn * conn);

c_proto size_t ngtcp2_conn_get_max_tx_udp_payload_size(ngtcp2_conn * conn);

c_proto size_t ngtcp2_conn_get_max_tx_udp_payload_size2(const ngtcp2_conn * conn);

c_proto size_t ngtcp2_conn_get_path_max_tx_udp_payload_size(ngtcp2_conn * conn);

c_proto size_t ngtcp2_conn_get_path_max_tx_udp_payload_size2(const ngtcp2_conn * conn);

c_proto int ngtcp2_conn_initiate_immediate_migration(ngtcp2_conn * conn, const ngtcp2_path * path, ngtcp2_tstamp ts);

c_proto int ngtcp2_conn_initiate_migration(ngtcp2_conn * conn, const ngtcp2_path * path, ngtcp2_tstamp ts);

c_proto uint64_t ngtcp2_conn_get_max_data_left(ngtcp2_conn * conn);

c_proto uint64_t ngtcp2_conn_get_max_data_left2(const ngtcp2_conn * conn);

c_proto uint64_t ngtcp2_conn_get_max_data_left_write_thresh(const ngtcp2_conn * conn);

c_proto uint64_t ngtcp2_conn_get_max_stream_data_left(ngtcp2_conn * conn, int64_t stream_id);

c_proto uint64_t ngtcp2_conn_get_max_stream_data_left2(const ngtcp2_conn * conn, int64_t stream_id);

c_proto uint64_t ngtcp2_conn_get_streams_bidi_left(ngtcp2_conn * conn);

c_proto uint64_t ngtcp2_conn_get_streams_bidi_left2(const ngtcp2_conn * conn);

c_proto uint64_t ngtcp2_conn_get_streams_uni_left(ngtcp2_conn * conn);

c_proto uint64_t ngtcp2_conn_get_streams_uni_left2(const ngtcp2_conn * conn);

c_proto uint64_t ngtcp2_conn_get_cwnd_left(ngtcp2_conn * conn);

c_proto uint64_t ngtcp2_conn_get_cwnd_left2(const ngtcp2_conn * conn);

c_proto void ngtcp2_conn_set_initial_crypto_ctx(ngtcp2_conn * conn, const ngtcp2_crypto_ctx * ctx);

c_proto const ngtcp2_crypto_ctx * ngtcp2_conn_get_initial_crypto_ctx(ngtcp2_conn * conn);

c_proto const ngtcp2_crypto_ctx * ngtcp2_conn_get_initial_crypto_ctx2(const ngtcp2_conn * conn);

c_proto void ngtcp2_conn_set_crypto_ctx(ngtcp2_conn * conn, const ngtcp2_crypto_ctx * ctx);

c_proto const ngtcp2_crypto_ctx * ngtcp2_conn_get_crypto_ctx(ngtcp2_conn * conn);

c_proto const ngtcp2_crypto_ctx * ngtcp2_conn_get_crypto_ctx2(const ngtcp2_conn * conn);

c_proto void ngtcp2_conn_set_0rtt_crypto_ctx(ngtcp2_conn * conn, const ngtcp2_crypto_ctx * ctx);

c_proto const ngtcp2_crypto_ctx * ngtcp2_conn_get_0rtt_crypto_ctx(ngtcp2_conn * conn);

c_proto const ngtcp2_crypto_ctx * ngtcp2_conn_get_0rtt_crypto_ctx2(const ngtcp2_conn * conn);

c_proto void * ngtcp2_conn_get_tls_native_handle(ngtcp2_conn * conn);

c_proto void * ngtcp2_conn_get_tls_native_handle2(const ngtcp2_conn * conn);

c_proto void ngtcp2_conn_set_tls_native_handle(ngtcp2_conn * conn, void * tls_native_handle);

c_proto void ngtcp2_conn_set_retry_aead(ngtcp2_conn * conn, const ngtcp2_crypto_aead * aead, const ngtcp2_crypto_aead_ctx * aead_ctx);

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

c_proto void ngtcp2_ccerr_default(ngtcp2_ccerr * ccerr);

c_proto void ngtcp2_ccerr_set_transport_error(ngtcp2_ccerr * ccerr, uint64_t error_code, const uint8_t * reason, size_t reasonlen);

c_proto void ngtcp2_ccerr_set_liberr(ngtcp2_ccerr * ccerr, int liberr, const uint8_t * reason, size_t reasonlen);

c_proto void ngtcp2_ccerr_set_tls_alert(ngtcp2_ccerr * ccerr, uint8_t tls_alert, const uint8_t * reason, size_t reasonlen);

c_proto void ngtcp2_ccerr_set_application_error(ngtcp2_ccerr * ccerr, uint64_t error_code, const uint8_t * reason, size_t reasonlen);

c_proto ngtcp2_ssize ngtcp2_conn_write_connection_close_versioned(ngtcp2_conn * conn, ngtcp2_path * path, int pkt_info_version, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, const ngtcp2_ccerr * ccerr, ngtcp2_tstamp ts);

c_proto const ngtcp2_ccerr * ngtcp2_conn_get_ccerr(ngtcp2_conn * conn);

c_proto const ngtcp2_ccerr * ngtcp2_conn_get_ccerr2(const ngtcp2_conn * conn);

c_proto int ngtcp2_conn_is_local_stream(ngtcp2_conn * conn, int64_t stream_id);

c_proto int ngtcp2_conn_is_local_stream2(const ngtcp2_conn * conn, int64_t stream_id);

c_proto int ngtcp2_conn_is_server(ngtcp2_conn * conn);

c_proto int ngtcp2_conn_is_server2(const ngtcp2_conn * conn);

c_proto int ngtcp2_conn_after_retry(ngtcp2_conn * conn);

c_proto int ngtcp2_conn_after_retry2(const ngtcp2_conn * conn);

c_proto int ngtcp2_conn_set_stream_user_data(ngtcp2_conn * conn, int64_t stream_id, void * stream_user_data);

c_proto void * ngtcp2_conn_get_stream_user_data(ngtcp2_conn * conn, int64_t stream_id);

c_proto void * ngtcp2_conn_get_stream_user_data2(const ngtcp2_conn * conn, int64_t stream_id);

c_proto void ngtcp2_conn_update_pkt_tx_time(ngtcp2_conn * conn, ngtcp2_tstamp ts);

c_proto size_t ngtcp2_conn_get_send_quantum(ngtcp2_conn * conn);

c_proto size_t ngtcp2_conn_get_send_quantum2(const ngtcp2_conn * conn);

c_proto size_t ngtcp2_conn_get_stream_loss_count(ngtcp2_conn * conn, int64_t stream_id);

c_proto size_t ngtcp2_conn_get_stream_loss_count2(const ngtcp2_conn * conn, int64_t stream_id);

c_typedef ngtcp2_ssize (*ngtcp2_write_pkt)(ngtcp2_conn *, ngtcp2_path *, ngtcp2_pkt_info *, uint8_t *, size_t, ngtcp2_tstamp, void *);

c_proto ngtcp2_ssize ngtcp2_conn_write_aggregate_pkt_versioned(ngtcp2_conn * conn, ngtcp2_path * path, int pkt_info_version, ngtcp2_pkt_info * pi, uint8_t * buf, size_t buflen, size_t * pgsolen, ngtcp2_write_pkt write_pkt, ngtcp2_tstamp ts);

c_proto ngtcp2_ssize ngtcp2_conn_write_aggregate_pkt2_versioned(ngtcp2_conn * conn, ngtcp2_path * path, int pkt_info_version, ngtcp2_pkt_info * pi, uint8_t * buf, size_t buflen, size_t * pgsolen, ngtcp2_write_pkt write_pkt, size_t num_pkts, ngtcp2_tstamp ts);

c_proto ngtcp2_tstamp ngtcp2_conn_get_timestamp(const ngtcp2_conn * conn);

c_proto int ngtcp2_err_is_fatal(int liberr);

c_proto uint64_t ngtcp2_err_infer_quic_transport_error_code(int liberr);

c_proto void ngtcp2_path_storage_zero(ngtcp2_path_storage * ps);

c_proto void ngtcp2_transport_params_default_versioned(int transport_params_version, ngtcp2_transport_params * params);

c_proto const ngtcp2_mem * ngtcp2_mem_default(void);

c_proto int ngtcp2_is_bidi_stream(int64_t stream_id);

c_proto void ngtcp2_path_copy(ngtcp2_path * dest, const ngtcp2_path * src);

c_proto int ngtcp2_path_eq(const ngtcp2_path * a, const ngtcp2_path * b);

c_proto int ngtcp2_is_supported_version(uint32_t version);

c_proto int ngtcp2_is_reserved_version(uint32_t version);

c_proto uint32_t ngtcp2_select_version(const uint32_t * preferred_versions, size_t preferred_versionslen, const uint32_t * offered_versions, size_t offered_versionslen);

c_proto void * ngtcp2_mem_malloc(const ngtcp2_mem * mem, size_t size);

c_proto void ngtcp2_mem_free(const ngtcp2_mem * mem, void * ptr);

c_proto void * ngtcp2_mem_calloc(const ngtcp2_mem * mem, size_t nmemb, size_t size);

c_proto void * ngtcp2_mem_realloc(const ngtcp2_mem * mem, void * ptr, size_t size);

c_struct ngtcp2_crypto_km {
  ngtcp2_vec secret;
  ngtcp2_crypto_aead_ctx aead_ctx;
  ngtcp2_vec iv;
  int64_t pkt_num;
  uint64_t use_count;
  uint8_t flags;
};

c_typedef struct ngtcp2_crypto_km ngtcp2_crypto_km;

c_proto int ngtcp2_crypto_km_new(ngtcp2_crypto_km * * pckm, const uint8_t * secret, size_t secretlen, const ngtcp2_crypto_aead_ctx * aead_ctx, const uint8_t * iv, size_t ivlen, const ngtcp2_mem * mem);

c_proto int ngtcp2_crypto_km_nocopy_new(ngtcp2_crypto_km * * pckm, size_t secretlen, size_t ivlen, const ngtcp2_mem * mem);

c_proto void ngtcp2_crypto_km_del(ngtcp2_crypto_km * ckm, const ngtcp2_mem * mem);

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

c_proto void ngtcp2_crypto_create_nonce(uint8_t * dest, const uint8_t * iv, size_t ivlen, int64_t pkt_num);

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

c_proto void * ngtcp2_ringbuf_push_front(ngtcp2_ringbuf * rb);

c_proto void ngtcp2_ringbuf_pop_front(ngtcp2_ringbuf * rb);

c_proto void * ngtcp2_ringbuf_get(const ngtcp2_ringbuf * rb, size_t offset);

c_fn static inline size_t ngtcp2_ringbuf_len(const ngtcp2_ringbuf * rb) {
  return rb->len;
}

c_struct ngtcp2_buf {
  uint8_t * begin;
  uint8_t * end;
  uint8_t * pos;
  uint8_t * last;
};

c_typedef struct ngtcp2_buf ngtcp2_buf;

c_proto void ngtcp2_buf_init(ngtcp2_buf * buf, uint8_t * begin, size_t len);

c_fn static inline size_t ngtcp2_buf_left(const ngtcp2_buf * buf) {
  return (size_t)(buf->end - buf->last);
}

c_fwd struct ngtcp2_buf_chain;

c_typedef struct ngtcp2_buf_chain ngtcp2_buf_chain;

c_struct ngtcp2_buf_chain {
  ngtcp2_buf_chain * next;
  ngtcp2_buf buf;
};

c_proto int ngtcp2_buf_chain_new(ngtcp2_buf_chain * * pbufchain, size_t len, const ngtcp2_mem * mem);

c_proto void ngtcp2_buf_chain_del(ngtcp2_buf_chain * bufchain, const ngtcp2_mem * mem);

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

c_struct ngtcp2_objalloc {
  ngtcp2_balloc balloc;
  ngtcp2_opl opl;
};

c_typedef struct ngtcp2_objalloc ngtcp2_objalloc;

c_proto void ngtcp2_objalloc_init(ngtcp2_objalloc * objalloc, size_t blklen, const ngtcp2_mem * mem);

c_proto void ngtcp2_objalloc_free(ngtcp2_objalloc * objalloc);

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

c_proto int ngtcp2_ksl_remove(ngtcp2_ksl * ksl, ngtcp2_ksl_it * it, const ngtcp2_ksl_key * key);

c_proto ngtcp2_ksl_it ngtcp2_ksl_lower_bound(const ngtcp2_ksl * ksl, const ngtcp2_ksl_key * key);

c_proto ngtcp2_ksl_it ngtcp2_ksl_begin(const ngtcp2_ksl * ksl);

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

c_fwd struct ngtcp2_pcg32;

c_typedef struct ngtcp2_pcg32 ngtcp2_pcg32;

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

c_proto int ngtcp2_pkt_chain_new(ngtcp2_pkt_chain * * ppc, const ngtcp2_path * path, const ngtcp2_pkt_info * pi, const uint8_t * pkt, size_t pktlen, size_t dgramlen, ngtcp2_tstamp ts, const ngtcp2_mem * mem);

c_proto void ngtcp2_pkt_chain_del(ngtcp2_pkt_chain * pc, const ngtcp2_mem * mem);

c_proto void ngtcp2_pkt_hd_init(ngtcp2_pkt_hd * hd, uint8_t flags, uint8_t type, const ngtcp2_cid * dcid, const ngtcp2_cid * scid, int64_t pkt_num, size_t pkt_numlen, uint32_t version);

c_struct ngtcp2_frame_decoder {
  union {
    ngtcp2_vec data;
    ngtcp2_ack_range ack_ranges[32];
  } buf;
};

c_typedef struct ngtcp2_frame_decoder ngtcp2_frame_decoder;

c_proto ngtcp2_ssize ngtcp2_frame_decoder_decode(ngtcp2_frame_decoder * frd, ngtcp2_frame * dest, const uint8_t * payload, size_t payloadlen);

c_proto size_t ngtcp2_pkt_decode_version_negotiation(uint32_t * dest, const uint8_t * payload, size_t payloadlen);

c_proto int ngtcp2_pkt_decode_stateless_reset(ngtcp2_pkt_stateless_reset2 * sr, const uint8_t * payload, size_t payloadlen);

c_proto int ngtcp2_pkt_decode_retry(ngtcp2_pkt_retry * dest, const uint8_t * payload, size_t payloadlen);

c_proto int64_t ngtcp2_pkt_adjust_pkt_num(int64_t max_pkt_num, int64_t pkt_num, size_t pkt_numlen);

c_proto int ngtcp2_pkt_validate_ack(const ngtcp2_ack * fr, int64_t min_pkt_num);

c_proto size_t ngtcp2_pkt_stream_max_datalen(int64_t stream_id, uint64_t offset, uint64_t len, size_t left);

c_proto size_t ngtcp2_pkt_crypto_max_datalen(uint64_t offset, size_t len, size_t left);

c_proto size_t ngtcp2_pkt_datagram_framelen(size_t len);

c_proto int ngtcp2_pkt_verify_reserved_bits(uint8_t c);

c_proto int ngtcp2_pkt_verify_retry_tag(uint32_t version, const ngtcp2_pkt_retry * retry, const uint8_t * pkt, size_t pktlen, ngtcp2_encrypt encrypt, const ngtcp2_crypto_aead * aead, const ngtcp2_crypto_aead_ctx * aead_ctx);

c_proto uint8_t ngtcp2_pkt_get_type_long(uint32_t version, uint8_t c);

c_proto size_t ngtcp2_pkt_split_vec_rand(ngtcp2_vec * data, size_t datacnt, uint64_t * offsets, ngtcp2_pcg32 * pcg, size_t max_add);

c_proto size_t ngtcp2_pkt_split_vec_at(ngtcp2_vec * data, size_t datacnt, uint64_t * offsets, size_t at);

c_proto int ngtcp2_pkt_find_server_name(ngtcp2_vec * server_name, const ngtcp2_vec * v);

c_proto size_t ngtcp2_pkt_append_ping_and_padding(ngtcp2_vec * data, size_t datacnt, ngtcp2_pcg32 * pcg, size_t n);

c_proto void ngtcp2_pkt_permutate_vec(ngtcp2_vec * data, size_t datacnt, uint64_t * offsets, ngtcp2_pcg32 * pcg);

c_proto size_t ngtcp2_pkt_remove_vec_partial(ngtcp2_vec * removed_data, ngtcp2_vec * data, size_t datacnt, uint64_t * offsets, ngtcp2_pcg32 * pcg, const ngtcp2_vec * part);

c_fwd struct ngtcp2_log;

c_typedef struct ngtcp2_log ngtcp2_log;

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

c_proto void ngtcp2_acktr_init(ngtcp2_acktr * acktr, ngtcp2_log * log, const ngtcp2_mem * mem);

c_proto void ngtcp2_acktr_free(ngtcp2_acktr * acktr);

c_proto int ngtcp2_acktr_add(ngtcp2_acktr * acktr, int64_t pkt_num, int active_ack, ngtcp2_tstamp ts);

c_proto int ngtcp2_acktr_empty(const ngtcp2_acktr * acktr);

c_proto ngtcp2_acktr_ack_entry * ngtcp2_acktr_add_ack(ngtcp2_acktr * acktr, int64_t pkt_num, int64_t largest_ack);

c_proto void ngtcp2_acktr_recv_ack(ngtcp2_acktr * acktr, const ngtcp2_ack * fr);

c_proto void ngtcp2_acktr_commit_ack(ngtcp2_acktr * acktr);

c_proto int ngtcp2_acktr_require_active_ack(const ngtcp2_acktr * acktr, ngtcp2_duration max_ack_delay, ngtcp2_tstamp ts);

c_proto void ngtcp2_acktr_immediate_ack(ngtcp2_acktr * acktr);

c_proto int ngtcp2_acktr_create_ack_frame(ngtcp2_acktr * acktr, ngtcp2_ack * ack, uint8_t type, ngtcp2_tstamp ts, ngtcp2_duration ack_delay, uint64_t ack_delay_exponent);

c_proto void ngtcp2_acktr_increase_ecn_counts(ngtcp2_acktr * acktr, const ngtcp2_pkt_info * pi);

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

c_proto void ngtcp2_pq_init(ngtcp2_pq * pq, ngtcp2_pq_less less, const ngtcp2_mem * mem);

c_proto void ngtcp2_pq_free(ngtcp2_pq * pq);

c_proto int ngtcp2_pq_push(ngtcp2_pq * pq, ngtcp2_pq_entry * item);

c_proto ngtcp2_pq_entry * ngtcp2_pq_top(const ngtcp2_pq * pq);

c_proto void ngtcp2_pq_pop(ngtcp2_pq * pq);

c_proto int ngtcp2_pq_empty(const ngtcp2_pq * pq);

c_proto void ngtcp2_pq_remove(ngtcp2_pq * pq, ngtcp2_pq_entry * item);

c_enum ngtcp2_pktns_id { NGTCP2_PKTNS_ID_INITIAL, NGTCP2_PKTNS_ID_HANDSHAKE, NGTCP2_PKTNS_ID_APPLICATION, NGTCP2_PKTNS_ID_MAX };

c_typedef enum ngtcp2_pktns_id ngtcp2_pktns_id;

c_fwd struct ngtcp2_pktns;

c_typedef struct ngtcp2_pktns ngtcp2_pktns;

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

c_proto void ngtcp2_rtb_reset_cc_state(ngtcp2_rtb * rtb, int64_t cc_pkt_num);

c_proto ngtcp2_ssize ngtcp2_rtb_reclaim_on_pto(ngtcp2_rtb * rtb, ngtcp2_conn * conn, ngtcp2_pktns * pktns, size_t num_pkts);

c_struct ngtcp2_rob {
  ngtcp2_ksl gapksl;
  ngtcp2_ksl dataksl;
  const ngtcp2_mem * mem;
  size_t chunk;
};

c_typedef struct ngtcp2_rob ngtcp2_rob;

c_proto size_t ngtcp2_rob_data_at(const ngtcp2_rob * rob, const uint8_t * * pdest, uint64_t offset);

c_proto void ngtcp2_rob_pop(ngtcp2_rob * rob, uint64_t offset, size_t len);

c_proto int ngtcp2_rob_data_buffered(const ngtcp2_rob * rob);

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

c_proto void ngtcp2_map_init(ngtcp2_map * map, uint64_t seed, const ngtcp2_mem * mem);

c_proto void ngtcp2_map_free(ngtcp2_map * map);

c_proto int ngtcp2_map_insert(ngtcp2_map * map, ngtcp2_map_key_type key, void * data);

c_proto void * ngtcp2_map_find(const ngtcp2_map * map, ngtcp2_map_key_type key);

c_proto int ngtcp2_map_remove(ngtcp2_map * map, ngtcp2_map_key_type key);

c_proto void ngtcp2_map_clear(ngtcp2_map * map);

c_proto int ngtcp2_map_each(const ngtcp2_map * map, int (*func)(void *, void *), void * ptr);

c_struct ngtcp2_gaptr {
  ngtcp2_ksl gap;
  const ngtcp2_mem * mem;
};

c_typedef struct ngtcp2_gaptr ngtcp2_gaptr;

c_proto void ngtcp2_gaptr_init(ngtcp2_gaptr * gaptr, const ngtcp2_mem * mem);

c_proto void ngtcp2_gaptr_free(ngtcp2_gaptr * gaptr);

c_proto int ngtcp2_gaptr_push(ngtcp2_gaptr * gaptr, uint64_t offset, uint64_t datalen);

c_proto ngtcp2_range ngtcp2_gaptr_get_first_gap_after(const ngtcp2_gaptr * gaptr, uint64_t offset);

c_proto int ngtcp2_gaptr_is_pushed(const ngtcp2_gaptr * gaptr, uint64_t offset, uint64_t datalen);

c_proto void ngtcp2_gaptr_drop_first_gap(ngtcp2_gaptr * gaptr);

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

c_proto void ngtcp2_strm_init(ngtcp2_strm * strm, int64_t stream_id, uint32_t flags, uint64_t max_rx_offset, uint64_t max_tx_offset, void * stream_user_data, ngtcp2_objalloc * frc_objalloc, const ngtcp2_mem * mem);

c_proto void ngtcp2_strm_free(ngtcp2_strm * strm);

c_proto uint64_t ngtcp2_strm_rx_offset(const ngtcp2_strm * strm);

c_proto ngtcp2_ssize ngtcp2_strm_recv_reordering(ngtcp2_strm * strm, const uint8_t * data, size_t datalen, uint64_t offset);

c_proto int ngtcp2_strm_update_rx_offset(ngtcp2_strm * strm, uint64_t offset);

c_proto void ngtcp2_strm_shutdown(ngtcp2_strm * strm, uint32_t flags);

c_proto int ngtcp2_strm_streamfrq_push(ngtcp2_strm * strm, ngtcp2_frame_chain * frc);

c_proto int ngtcp2_strm_streamfrq_pop(ngtcp2_strm * strm, ngtcp2_frame_chain * * pfrc, size_t left);

c_proto uint64_t ngtcp2_strm_streamfrq_unacked_offset(const ngtcp2_strm * strm);

c_proto ngtcp2_frame_chain * ngtcp2_strm_streamfrq_top(const ngtcp2_strm * strm);

c_proto int ngtcp2_strm_streamfrq_empty(const ngtcp2_strm * strm);

c_proto void ngtcp2_strm_streamfrq_clear(ngtcp2_strm * strm);

c_proto int ngtcp2_strm_is_tx_queued(const ngtcp2_strm * strm);

c_proto int ngtcp2_strm_is_all_tx_data_fin_acked(const ngtcp2_strm * strm);

c_proto void ngtcp2_strm_set_app_error_code(ngtcp2_strm * strm, uint64_t app_error_code);

c_proto int ngtcp2_strm_require_retransmit_reset_stream(const ngtcp2_strm * strm);

c_proto int ngtcp2_strm_require_retransmit_stop_sending(const ngtcp2_strm * strm);

c_proto int ngtcp2_strm_require_retransmit_max_stream_data(const ngtcp2_strm * strm, const ngtcp2_max_stream_data * fr);

c_proto int ngtcp2_strm_require_retransmit_stream_data_blocked(const ngtcp2_strm * strm, const ngtcp2_stream_data_blocked * fr);

c_proto size_t ngtcp2_strm_discard_ordered_data(ngtcp2_strm * strm, uint64_t rx_offset);

c_proto void ngtcp2_strm_discard_rx_data(ngtcp2_strm * strm);

c_struct ngtcp2_idtr {
  ngtcp2_gaptr gap;
};

c_typedef struct ngtcp2_idtr ngtcp2_idtr;

c_proto void ngtcp2_idtr_init(ngtcp2_idtr * idtr, const ngtcp2_mem * mem);

c_proto void ngtcp2_idtr_free(ngtcp2_idtr * idtr);

c_proto int ngtcp2_idtr_open(ngtcp2_idtr * idtr, int64_t stream_id);

c_proto void * ngtcp2_cpymem(void * dest, const void * src, size_t n);

c_proto int ngtcp2_cmemeq(const uint8_t * a, const uint8_t * b, size_t n);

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

c_proto void ngtcp2_log_init(ngtcp2_log * log, const ngtcp2_cid * scid, ngtcp2_log_write log_write, ngtcp2_printf log_printf, char * buf, ngtcp2_tstamp ts, void * user_data);

c_proto void ngtcp2_log_rx_fr(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const ngtcp2_frame * fr);

c_proto void ngtcp2_log_tx_fr(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const ngtcp2_frame * fr);

c_proto void ngtcp2_log_rx_vn(ngtcp2_log * log, const ngtcp2_pkt_hd * hd, const uint32_t * sv, size_t nsv);

c_proto void ngtcp2_log_rx_sr(ngtcp2_log * log, const ngtcp2_pkt_stateless_reset2 * sr);

c_proto void ngtcp2_log_remote_tp(ngtcp2_log * log, const ngtcp2_transport_params * params);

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

c_proto uint64_t ngtcp2_cc_compute_initcwnd(size_t max_packet_size);

c_proto ngtcp2_cc_pkt * ngtcp2_cc_pkt_init(ngtcp2_cc_pkt * pkt, int64_t pkt_num, size_t pktlen, ngtcp2_pktns_id pktns_id, ngtcp2_tstamp sent_ts, uint64_t lost, uint64_t tx_in_flight, int is_app_limited);

c_struct ngtcp2_cc_reno {
  ngtcp2_cc cc;
  uint64_t pending_add;
};

c_typedef struct ngtcp2_cc_reno ngtcp2_cc_reno;

c_proto void ngtcp2_cc_reno_init(ngtcp2_cc_reno * reno, ngtcp2_log * log, ngtcp2_conn_stat * cstat);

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

c_proto void ngtcp2_cc_bbr_init(ngtcp2_cc_bbr * bbr, ngtcp2_log * log, ngtcp2_conn_stat * cstat, ngtcp2_rst * rst, ngtcp2_tstamp initial_ts, ngtcp2_pcg32 * pcg);

c_proto void ngtcp2_path_storage_init2(ngtcp2_path_storage * ps, const ngtcp2_path * path);

c_struct ngtcp2_scid {
  ngtcp2_pq_entry pe;
  uint64_t seq;
  ngtcp2_cid cid;
  ngtcp2_tstamp retired_ts;
  uint8_t flags;
};

c_typedef struct ngtcp2_scid ngtcp2_scid;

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

c_proto int ngtcp2_cid_less(const ngtcp2_cid * lhs, const ngtcp2_cid * rhs);

c_proto void ngtcp2_scid_init(ngtcp2_scid * scid, uint64_t seq, const ngtcp2_cid * cid);

c_proto void ngtcp2_dcid_init(ngtcp2_dcid * dcid, uint64_t seq, const ngtcp2_cid * cid, const ngtcp2_stateless_reset_token * token);

c_proto void ngtcp2_dcid_set_token(ngtcp2_dcid * dcid, const ngtcp2_stateless_reset_token * token);

c_proto void ngtcp2_dcid_set_path(ngtcp2_dcid * dcid, const ngtcp2_path * path);

c_proto void ngtcp2_dcid_copy(ngtcp2_dcid * dest, const ngtcp2_dcid * src);

c_proto void ngtcp2_dcid_copy_cid_token(ngtcp2_dcid * dest, const ngtcp2_dcid * src);

c_proto int ngtcp2_dcid_verify_stateless_reset_token(const ngtcp2_dcid * dcid, const ngtcp2_path * path, const ngtcp2_stateless_reset_token * token);

c_struct ngtcp2_path_history_entry {
  ngtcp2_path_storage ps;
  size_t max_udp_payload_size;
  ngtcp2_tstamp ts;
};

c_typedef struct ngtcp2_path_history_entry ngtcp2_path_history_entry;

c_proto void ngtcp2_dcid_apply_validated_path(ngtcp2_dcid * dcid, const ngtcp2_path_history_entry * ent);

c_proto void ngtcp2_cid_token2_from_dcid(ngtcp2_cid_token2 * dest, const ngtcp2_dcid * src);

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

c_proto int ngtcp2_pv_new(ngtcp2_pv * * ppv, const ngtcp2_dcid * dcid, ngtcp2_duration timeout, uint8_t flags, ngtcp2_log * log, const ngtcp2_mem * mem);

c_proto void ngtcp2_pv_del(ngtcp2_pv * pv);

c_proto void ngtcp2_pv_add_entry(ngtcp2_pv * pv, const ngtcp2_path_challenge_data * data, ngtcp2_tstamp expiry, uint8_t flags, ngtcp2_tstamp ts);

c_proto int ngtcp2_pv_validate(ngtcp2_pv * pv, uint8_t * pflags, const ngtcp2_path_challenge_data * data);

c_proto void ngtcp2_pv_handle_entry_expiry(ngtcp2_pv * pv, ngtcp2_tstamp ts);

c_proto int ngtcp2_pv_should_send_probe(ngtcp2_pv * pv);

c_proto int ngtcp2_pv_validation_timed_out(ngtcp2_pv * pv, ngtcp2_tstamp ts);

c_proto ngtcp2_tstamp ngtcp2_pv_next_expiry(ngtcp2_pv * pv);

c_proto void ngtcp2_pv_cancel_expired_timer(ngtcp2_pv * pv, ngtcp2_tstamp ts);

c_proto void ngtcp2_pv_set_fallback(ngtcp2_pv * pv, const ngtcp2_dcid * dcid, ngtcp2_duration pto);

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

c_proto int ngtcp2_pmtud_new(ngtcp2_pmtud * * ppmtud, size_t max_udp_payload_size, size_t hard_max_udp_payload_size, int64_t tx_pkt_num, const uint16_t * pmtud_probes, size_t pmtud_probeslen, const ngtcp2_mem * mem);

c_proto void ngtcp2_pmtud_del(ngtcp2_pmtud * pmtud);

c_proto size_t ngtcp2_pmtud_probelen(ngtcp2_pmtud * pmtud);

c_proto void ngtcp2_pmtud_probe_sent(ngtcp2_pmtud * pmtud, ngtcp2_duration pto, ngtcp2_tstamp ts);

c_proto int ngtcp2_pmtud_require_probe(ngtcp2_pmtud * pmtud);

c_proto void ngtcp2_pmtud_handle_expiry(ngtcp2_pmtud * pmtud, ngtcp2_tstamp ts);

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

c_proto void ngtcp2_ppe_init(ngtcp2_ppe * ppe, uint8_t * out, size_t outlen, size_t dgram_offset, ngtcp2_crypto_cc * cc);

c_proto int ngtcp2_ppe_encode_hd(ngtcp2_ppe * ppe, const ngtcp2_pkt_hd * hd);

c_proto int ngtcp2_ppe_encode_frame(ngtcp2_ppe * ppe, ngtcp2_frame * fr);

c_proto ngtcp2_ssize ngtcp2_ppe_final(ngtcp2_ppe * ppe, const uint8_t * * ppkt);

c_proto size_t ngtcp2_ppe_left(const ngtcp2_ppe * ppe);

c_proto size_t ngtcp2_ppe_dgram_padding(ngtcp2_ppe * ppe);

c_proto size_t ngtcp2_ppe_dgram_padding_size(ngtcp2_ppe * ppe, size_t n);

c_proto size_t ngtcp2_ppe_padding_size(ngtcp2_ppe * ppe, size_t n);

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

c_proto void ngtcp2_qlog_retry_pkt_received(ngtcp2_qlog * qlog, const ngtcp2_pkt_hd * hd, const ngtcp2_pkt_retry * retry);

c_proto void ngtcp2_qlog_stateless_reset_pkt_received(ngtcp2_qlog * qlog, const ngtcp2_pkt_stateless_reset2 * sr);

c_proto void ngtcp2_qlog_version_negotiation_pkt_received(ngtcp2_qlog * qlog, const ngtcp2_pkt_hd * hd, const uint32_t * sv, size_t nsv);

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

c_proto void ngtcp2_rst_init(ngtcp2_rst * rst);

c_proto void ngtcp2_rst_reset(ngtcp2_rst * rst);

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

c_typedef int (*ngtcp2_dcidtr_cb)(ngtcp2_dcid *, void *);

c_proto void ngtcp2_dcidtr_init(ngtcp2_dcidtr * dtr);

c_proto int ngtcp2_dcidtr_track_retired_seq(ngtcp2_dcidtr * dtr, uint64_t seq);

c_proto int ngtcp2_dcidtr_check_retired_seq_tracked(const ngtcp2_dcidtr * dtr, uint64_t seq);

c_proto ngtcp2_dcid * ngtcp2_dcidtr_find_bound_dcid(const ngtcp2_dcidtr * dtr, const ngtcp2_path * path);

c_proto ngtcp2_dcid * ngtcp2_dcidtr_bind_zerolen_dcid(ngtcp2_dcidtr * dtr, const ngtcp2_path * path);

c_proto int ngtcp2_dcidtr_bind_dcid(ngtcp2_dcidtr * dtr, ngtcp2_dcid * * pdest, const ngtcp2_path * path, ngtcp2_tstamp ts, ngtcp2_dcidtr_cb on_retire, void * user_data);

c_proto int ngtcp2_dcidtr_verify_stateless_reset(const ngtcp2_dcidtr * dtr, const ngtcp2_path * path, const ngtcp2_stateless_reset_token * token);

c_proto int ngtcp2_dcidtr_verify_cid_uniqueness(const ngtcp2_dcidtr * dtr, const ngtcp2_cid * cid);

c_proto int ngtcp2_dcidtr_retire_unused_or_bound_dcid_prior_to(ngtcp2_dcidtr * dtr, uint64_t seq, ngtcp2_dcidtr_cb on_retire, void * user_data);

c_proto int ngtcp2_dcidtr_retire_active_dcid(ngtcp2_dcidtr * dtr, const ngtcp2_dcid * dcid, ngtcp2_tstamp ts, ngtcp2_dcidtr_cb on_deactivate, void * user_data);

c_proto int ngtcp2_dcidtr_retire_stale_bound_dcid(ngtcp2_dcidtr * dtr, ngtcp2_duration timeout, ngtcp2_tstamp ts, ngtcp2_dcidtr_cb on_retire, void * user_data);

c_proto int ngtcp2_dcidtr_remove_stale_retired_dcid(ngtcp2_dcidtr * dtr, ngtcp2_duration timeout, ngtcp2_tstamp ts, ngtcp2_dcidtr_cb on_deactivate, void * user_data);

c_proto void ngtcp2_dcidtr_clear_retired_dcid(ngtcp2_dcidtr * dtr);

c_proto int ngtcp2_dcidtr_pop_bound_dcid(ngtcp2_dcidtr * dtr, ngtcp2_dcid * dest, const ngtcp2_path * path);

c_proto int ngtcp2_dcidtr_push_bound_dcid(ngtcp2_dcidtr * dtr, const ngtcp2_dcid * dcid, ngtcp2_tstamp ts, ngtcp2_dcidtr_cb on_retire, void * user_data);

c_proto ngtcp2_tstamp ngtcp2_dcidtr_earliest_bound_ts(const ngtcp2_dcidtr * dtr);

c_proto ngtcp2_tstamp ngtcp2_dcidtr_earliest_retired_ts(const ngtcp2_dcidtr * dtr);

c_proto void ngtcp2_dcidtr_push_unused(ngtcp2_dcidtr * dtr, uint64_t seq, const ngtcp2_cid * cid, const ngtcp2_stateless_reset_token * token);

c_proto void ngtcp2_dcidtr_pop_unused_cid_token(ngtcp2_dcidtr * dtr, ngtcp2_dcid * dcid);

c_proto void ngtcp2_dcidtr_pop_unused(ngtcp2_dcidtr * dtr, ngtcp2_dcid * dcid);

c_proto int ngtcp2_dcidtr_check_path_retired(const ngtcp2_dcidtr * dtr, const ngtcp2_path * path);

c_proto size_t ngtcp2_dcidtr_activated_bound_len(const ngtcp2_dcidtr * dtr);

c_proto size_t ngtcp2_dcidtr_get_activated_bound_dcid(const ngtcp2_dcidtr * dtr, ngtcp2_cid_token2 * dest);

c_proto size_t ngtcp2_dcidtr_retired_len(const ngtcp2_dcidtr * dtr);

c_proto size_t ngtcp2_dcidtr_unused_or_bound_len(const ngtcp2_dcidtr * dtr);

c_proto int ngtcp2_dcidtr_unused_full(const ngtcp2_dcidtr * dtr);

c_proto int ngtcp2_dcidtr_unused_empty(const ngtcp2_dcidtr * dtr);

c_proto void ngtcp2_dcidtr_track_active_cid_token(ngtcp2_dcidtr * dtr, const ngtcp2_dcid * dcid);

c_proto void ngtcp2_dcidtr_untrack_active_cid_token(ngtcp2_dcidtr * dtr, uint64_t seq);

c_proto size_t ngtcp2_dcidtr_tracked_active_cid_token_len(const ngtcp2_dcidtr * dtr);

c_proto size_t ngtcp2_dcidtr_get_tracked_active_cid_token(const ngtcp2_dcidtr * dtr, ngtcp2_cid_token3 * dest);

c_struct ngtcp2_pcg32 {
  uint64_t state;
};

c_proto void ngtcp2_pcg32_init(ngtcp2_pcg32 * pcg, uint64_t seed);

c_struct ngtcp2_ratelim {
  uint64_t burst;
  uint64_t rate;
  uint64_t tokens;
  uint64_t carry;
  ngtcp2_tstamp ts;
};

c_typedef struct ngtcp2_ratelim ngtcp2_ratelim;

c_proto void ngtcp2_ratelim_init(ngtcp2_ratelim * rlim, uint64_t burst, uint64_t rate, ngtcp2_tstamp ts);

c_proto int ngtcp2_ratelim_drain(ngtcp2_ratelim * rlim, uint64_t n, ngtcp2_tstamp ts);

c_typedef enum { NGTCP2_CS_CLIENT_INITIAL, NGTCP2_CS_CLIENT_WAIT_HANDSHAKE, NGTCP2_CS_SERVER_INITIAL, NGTCP2_CS_SERVER_WAIT_HANDSHAKE, NGTCP2_CS_POST_HANDSHAKE, NGTCP2_CS_CLOSING, NGTCP2_CS_DRAINING } ngtcp2_conn_state;

c_struct ngtcp2_path_challenge_entry {
  ngtcp2_path_storage ps;
  ngtcp2_path_challenge_data data;
};

c_typedef struct ngtcp2_path_challenge_entry ngtcp2_path_challenge_entry;

c_proto void ngtcp2_path_challenge_entry_init(ngtcp2_path_challenge_entry * pcent, const ngtcp2_path * path, const ngtcp2_path_challenge_data * data);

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

c_proto ngtcp2_strm * ngtcp2_objalloc_strm_get(ngtcp2_objalloc * objalloc);

c_proto ngtcp2_strm * ngtcp2_objalloc_strm_len_get(ngtcp2_objalloc * objalloc, size_t len);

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

c_enum ngtcp2_vmsg_type { NGTCP2_VMSG_TYPE_STREAM, NGTCP2_VMSG_TYPE_DATAGRAM };

c_typedef enum ngtcp2_vmsg_type ngtcp2_vmsg_type;

c_struct ngtcp2_vmsg_stream {
  ngtcp2_strm * strm;
  const ngtcp2_vec * data;
  size_t datacnt;
  ngtcp2_ssize * pdatalen;
  uint32_t flags;
};

c_typedef struct ngtcp2_vmsg_stream ngtcp2_vmsg_stream;

c_struct ngtcp2_vmsg_datagram {
  const ngtcp2_vec * data;
  size_t datacnt;
  uint64_t dgram_id;
  int * paccepted;
  uint32_t flags;
};

c_typedef struct ngtcp2_vmsg_datagram ngtcp2_vmsg_datagram;

c_struct ngtcp2_vmsg {
  ngtcp2_vmsg_type type;
  union {
    ngtcp2_vmsg_stream stream;
    ngtcp2_vmsg_datagram datagram;
  } ;
};

c_typedef struct ngtcp2_vmsg ngtcp2_vmsg;

c_proto ngtcp2_strm * ngtcp2_conn_find_stream(const ngtcp2_conn * conn, int64_t stream_id);

c_proto int ngtcp2_conn_init_stream(ngtcp2_conn * conn, ngtcp2_strm * strm, int64_t stream_id, void * stream_user_data);

c_proto int ngtcp2_conn_close_stream(ngtcp2_conn * conn, ngtcp2_strm * strm);

c_proto int ngtcp2_conn_close_stream_if_shut_rdwr(ngtcp2_conn * conn, ngtcp2_strm * strm);

c_proto void ngtcp2_conn_update_rtt(ngtcp2_conn * conn, ngtcp2_duration rtt, ngtcp2_duration ack_delay, ngtcp2_tstamp ts);

c_proto void ngtcp2_conn_set_loss_detection_timer(ngtcp2_conn * conn, ngtcp2_tstamp ts);

c_proto void ngtcp2_conn_cancel_loss_detection_timer(ngtcp2_conn * conn);

c_proto int ngtcp2_conn_on_loss_detection_timer(ngtcp2_conn * conn, ngtcp2_tstamp ts);

c_proto int ngtcp2_conn_detect_lost_pkt(ngtcp2_conn * conn, ngtcp2_pktns * pktns, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts);

c_proto ngtcp2_strm * ngtcp2_conn_tx_strmq_top(ngtcp2_conn * conn);

c_proto void ngtcp2_conn_tx_strmq_pop(ngtcp2_conn * conn);

c_proto int ngtcp2_conn_tx_strmq_push(ngtcp2_conn * conn, ngtcp2_strm * strm);

c_proto int ngtcp2_conn_tx_strmq_push_if_not(ngtcp2_conn * conn, ngtcp2_strm * strm);

c_proto ngtcp2_tstamp ngtcp2_conn_internal_expiry(const ngtcp2_conn * conn);

c_proto ngtcp2_ssize ngtcp2_conn_write_vmsg(ngtcp2_conn * conn, ngtcp2_path * path, int pkt_info_version, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, uint8_t wflags, ngtcp2_vmsg * vmsg, ngtcp2_tstamp ts);

c_proto ngtcp2_ssize ngtcp2_conn_write_single_frame_pkt(ngtcp2_conn * conn, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, uint8_t type, uint8_t flags, const ngtcp2_cid * dcid, ngtcp2_frame * fr, uint16_t rtb_entry_flags, const ngtcp2_path * path, ngtcp2_tstamp ts);

c_proto int ngtcp2_conn_commit_local_transport_params(ngtcp2_conn * conn);

c_proto ngtcp2_tstamp ngtcp2_conn_lost_pkt_expiry(const ngtcp2_conn * conn);

c_proto void ngtcp2_conn_remove_lost_pkt(ngtcp2_conn * conn, ngtcp2_tstamp ts);

c_proto uint64_t ngtcp2_conn_tx_strmq_first_cycle(const ngtcp2_conn * conn);

c_proto ngtcp2_tstamp ngtcp2_conn_ack_delay_expiry(const ngtcp2_conn * conn);

c_proto void ngtcp2_conn_cancel_expired_ack_delay_timer(ngtcp2_conn * conn, ngtcp2_tstamp ts);

c_proto ngtcp2_tstamp ngtcp2_conn_loss_detection_expiry(const ngtcp2_conn * conn);

c_proto ngtcp2_tstamp ngtcp2_conn_get_idle_expiry(const ngtcp2_conn * conn);

c_proto ngtcp2_duration ngtcp2_conn_compute_pto(const ngtcp2_conn * conn, const ngtcp2_pktns * pktns);

c_proto uint32_t ngtcp2_conn_server_negotiate_version(ngtcp2_conn * conn, const ngtcp2_version_info * version_info);

c_proto ngtcp2_ssize ngtcp2_conn_write_connection_close_pkt(ngtcp2_conn * conn, ngtcp2_path * path, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, uint64_t error_code, const uint8_t * reason, size_t reasonlen, ngtcp2_tstamp ts);

c_proto ngtcp2_ssize ngtcp2_conn_write_application_close_pkt(ngtcp2_conn * conn, ngtcp2_path * path, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, uint64_t app_error_code, const uint8_t * reason, size_t reasonlen, ngtcp2_tstamp ts);

c_proto int ngtcp2_conn_start_pmtud(ngtcp2_conn * conn);

c_proto void ngtcp2_conn_stop_pmtud(ngtcp2_conn * conn);

c_proto int ngtcp2_conn_set_remote_transport_params(ngtcp2_conn * conn, const ngtcp2_transport_params * params);

c_proto int ngtcp2_conn_set_0rtt_remote_transport_params(ngtcp2_conn * conn, const ngtcp2_transport_params * params);

c_proto void ngtcp2_conn_discard_initial_state(ngtcp2_conn * conn, ngtcp2_tstamp ts);

c_proto void ngtcp2_conn_discard_handshake_state(ngtcp2_conn * conn, ngtcp2_tstamp ts);

c_proto void ngtcp2_conn_add_path_history(ngtcp2_conn * conn, const ngtcp2_dcid * dcid, ngtcp2_tstamp ts);

c_proto const ngtcp2_path_history_entry * ngtcp2_conn_find_path_history(const ngtcp2_conn * conn, const ngtcp2_path * path, ngtcp2_tstamp ts);

c_proto int ngtcp2_conn_start_dcid_status(ngtcp2_conn * conn);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto const uint8_t * ngtcp2_get_uint32be(uint32_t * dest, const uint8_t * p);

c_proto const uint8_t * ngtcp2_get_uvarint(uint64_t * dest, const uint8_t * p);

c_fn static inline const uint8_t * ngtcp2_get_varint(int64_t * dest, const uint8_t * p) {
  uint64_t n;
  p = ngtcp2_get_uvarint(&n, p);
  *dest = (int64_t)n;
  return p;
}

c_proto int64_t ngtcp2_get_pkt_num(const uint8_t * p, size_t pkt_numlen);

c_proto uint8_t * ngtcp2_put_uint32be(uint8_t * p, uint32_t n);

c_proto size_t ngtcp2_put_uvarintlen(uint64_t n);

c_proto uint64_t ngtcp2_ord_stream_id(int64_t stream_id);

c_proto ngtcp2_vec * ngtcp2_vec_init(ngtcp2_vec * vec, const uint8_t * base, size_t len);

c_proto uint64_t ngtcp2_vec_len(const ngtcp2_vec * vec, size_t n);

c_proto int64_t ngtcp2_vec_len_varint(const ngtcp2_vec * vec, size_t n);

c_proto ngtcp2_ssize ngtcp2_vec_split(ngtcp2_vec * dst, size_t * pdstcnt, ngtcp2_vec * src, size_t * psrccnt, int * psrc_tail_split, size_t left, size_t maxcnt);

c_proto size_t ngtcp2_vec_copy_at_most(ngtcp2_vec * dst, size_t dstcnt, int * pdst_tail_split, const ngtcp2_vec * src, size_t srccnt, size_t left);

c_proto void ngtcp2_vec_copy(ngtcp2_vec * dst, const ngtcp2_vec * src, size_t cnt);

c_fn static inline uint8_t * ngtcp2_vec_end(const ngtcp2_vec * v) {
  return v->base + v->len;
}

c_fn static inline void ngtcp2_vec_drop(ngtcp2_vec * v, size_t n) {
  v->base += n;
  v->len -= n;
}

c_proto void ngtcp2_addr_copy(ngtcp2_addr * dest, const ngtcp2_addr * src);

c_proto int ngtcp2_addr_eq(const ngtcp2_addr * a, const ngtcp2_addr * b);

c_proto uint32_t ngtcp2_addr_cmp(const ngtcp2_addr * a, const ngtcp2_addr * b);

c_proto int ngtcp2_addr_empty(const ngtcp2_addr * addr);

c_proto int ngtcp2_sockaddr_eq(const ngtcp2_sockaddr * a, const ngtcp2_sockaddr * b);

c_pp "void ngtcp2_unreachable_fail(const char *, int, const char *) __attribute__((noreturn));"
c_proto void ngtcp2_unreachable_fail(const char * file, int line, const char * func);

c_proto int ngtcp2_transport_params_copy_new(ngtcp2_transport_params * * pdest, const ngtcp2_transport_params * src, const ngtcp2_mem * mem);

c_proto const ngtcp2_transport_params * ngtcp2_transport_params_convert_to_latest(ngtcp2_transport_params * dest, int transport_params_version, const ngtcp2_transport_params * src);

c_proto const ngtcp2_settings * ngtcp2_settings_convert_to_latest(ngtcp2_settings * dest, int settings_version, const ngtcp2_settings * src);

c_proto const ngtcp2_callbacks * ngtcp2_callbacks_convert_to_latest(ngtcp2_callbacks * dest, int callbacks_version, const ngtcp2_callbacks * src);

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

c_proto int ngtcp2_frame_chain_objalloc_new(ngtcp2_frame_chain * * pfrc, ngtcp2_objalloc * objalloc);

c_proto int ngtcp2_frame_chain_stream_datacnt_objalloc_new(ngtcp2_frame_chain * * pfrc, size_t datacnt, ngtcp2_objalloc * objalloc, const ngtcp2_mem * mem);

c_proto int ngtcp2_frame_chain_new_token_objalloc_new(ngtcp2_frame_chain * * pfrc, const uint8_t * token, size_t tokenlen, ngtcp2_objalloc * objalloc, const ngtcp2_mem * mem);

c_proto void ngtcp2_frame_chain_objalloc_del(ngtcp2_frame_chain * frc, ngtcp2_objalloc * objalloc, const ngtcp2_mem * mem);

c_proto void ngtcp2_frame_chain_list_objalloc_del(ngtcp2_frame_chain * frc, ngtcp2_objalloc * objalloc, const ngtcp2_mem * mem);

c_proto void ngtcp2_conn_info_init_versioned(int conn_info_version, ngtcp2_conn_info * cinfo, const ngtcp2_conn_stat * cstat);

c_fn ngtcp2_strm * ngtcp2_objalloc_strm_get(ngtcp2_objalloc * objalloc) {
  ngtcp2_opl_entry * oplent = ngtcp2_opl_pop(&objalloc->opl);
  ngtcp2_strm * obj;
  int rv;
  if (!oplent) {
    rv = ngtcp2_balloc_get(&objalloc->balloc, (void * *)&obj, (sizeof(ngtcp2_strm)));
    if (rv != 0) {
      return ((void *)0);
    }
    return obj;
  }
  return ((ngtcp2_strm *)(void *)((char *)(oplent) - __builtin_offsetof(ngtcp2_strm, oplent)));
}

c_fn ngtcp2_strm * ngtcp2_objalloc_strm_len_get(ngtcp2_objalloc * objalloc, size_t len) {
  ngtcp2_opl_entry * oplent = ngtcp2_opl_pop(&objalloc->opl);
  ngtcp2_strm * obj;
  int rv;
  if (!oplent) {
    rv = ngtcp2_balloc_get(&objalloc->balloc, (void * *)&obj, len);
    if (rv != 0) {
      return ((void *)0);
    }
    return obj;
  }
  return ((ngtcp2_strm *)(void *)((char *)(oplent) - __builtin_offsetof(ngtcp2_strm, oplent)));
}

c_fn static int conn_local_stream(const ngtcp2_conn * conn, int64_t stream_id) {
  return (uint8_t)(stream_id & 1) == conn->server;
}

c_fn static int bidi_stream(int64_t stream_id) {
  return (stream_id & 2) == 0;
}

c_fn static void conn_update_timestamp(ngtcp2_conn * conn, ngtcp2_tstamp ts) {
  ((void)(sizeof(((conn->log.last_ts <= ts) ? 1 : 0))), __c_stmt_expr({ if (conn->log.last_ts <= ts) { } else __assert_fail("conn->log.last_ts <= ts", __FILE__, 88, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((conn->qlog.last_ts <= ts) ? 1 : 0))), __c_stmt_expr({ if (conn->qlog.last_ts <= ts) { } else __assert_fail("conn->qlog.last_ts <= ts", __FILE__, 89, __PRETTY_FUNCTION__); }));
  conn->log.last_ts = ts;
  conn->qlog.last_ts = ts;
}

c_fn static int conn_is_tls_handshake_completed(const ngtcp2_conn * conn) {
  return (conn->flags & 1U) && conn->pktns.crypto.rx.ckm && conn->pktns.crypto.tx.ckm;
}

c_fn static int conn_call_recv_client_initial(ngtcp2_conn * conn, const ngtcp2_cid * dcid) {
  int rv;
  ((void)(sizeof(((conn->callbacks.recv_client_initial) ? 1 : 0))), __c_stmt_expr({ if (conn->callbacks.recv_client_initial) { } else __assert_fail("conn->callbacks.recv_client_initial", __FILE__, 108, __PRETTY_FUNCTION__); }));
  rv = conn->callbacks.recv_client_initial(conn, dcid, conn->user_data);
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static int conn_call_handshake_completed(ngtcp2_conn * conn) {
  int rv;
  if (!conn->callbacks.handshake_completed) {
    return 0;
  }
  rv = conn->callbacks.handshake_completed(conn, conn->user_data);
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static int conn_call_recv_stream_data(ngtcp2_conn * conn, ngtcp2_strm * strm, uint32_t flags, uint64_t offset, const uint8_t * data, size_t datalen) {
  int rv;
  if (!conn->callbacks.recv_stream_data) {
    return 0;
  }
  rv = conn->callbacks.recv_stream_data(conn, flags, strm->stream_id, offset, data, datalen, conn->user_data, strm->stream_user_data);
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static int conn_call_recv_crypto_data(ngtcp2_conn * conn, ngtcp2_encryption_level encryption_level, uint64_t offset, const uint8_t * data, size_t datalen) {
  int rv;
  ((void)(sizeof(((conn->callbacks.recv_crypto_data) ? 1 : 0))), __c_stmt_expr({ if (conn->callbacks.recv_crypto_data) { } else __assert_fail("conn->callbacks.recv_crypto_data", __FILE__, 158, __PRETTY_FUNCTION__); }));
  rv = conn->callbacks.recv_crypto_data(conn, encryption_level, offset, data, datalen, conn->user_data);
  switch (rv) {
  case 0:
  case -213:
  case -215:
  case -216:
  case -225:
  case -203:
  case -237:
  case -501:
  case -502:
    return rv;
  default:
    return -502;
  }
}

c_fn static int conn_call_stream_open(ngtcp2_conn * conn, ngtcp2_strm * strm) {
  int rv;
  if (!conn->callbacks.stream_open) {
    return 0;
  }
  rv = conn->callbacks.stream_open(conn, strm->stream_id, conn->user_data);
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static int conn_call_stream_close(ngtcp2_conn * conn, ngtcp2_strm * strm) {
  int rv;
  uint32_t flags;
  uint64_t rx_app_error_code;
  if (conn->callbacks.stream_close2) {
    flags = 0U;
    if (strm->flags & 65536U) {
      flags |= 1U;
      rx_app_error_code = strm->tx.stop_sending_app_error_code;
    } else
      if (strm->flags & 16384U) {
        flags |= 1U;
        rx_app_error_code = strm->rx.app_error_code;
      } else {
        rx_app_error_code = 0;
      }
    if (strm->flags & 32768U) {
      flags |= 2U;
    }
    rv = conn->callbacks.stream_close2(conn, flags, strm->stream_id, rx_app_error_code, strm->tx.reset_stream_app_error_code, conn->user_data, strm->stream_user_data);
    if (rv != 0) {
      return -502;
    }
    return 0;
  }
  if (!conn->callbacks.stream_close) {
    return 0;
  }
  flags = 0U;
  if (strm->flags & 256U) {
    flags |= 1U;
  }
  rv = conn->callbacks.stream_close(conn, flags, strm->stream_id, strm->app_error_code, conn->user_data, strm->stream_user_data);
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static int conn_call_stream_reset(ngtcp2_conn * conn, int64_t stream_id, uint64_t final_size, uint64_t app_error_code, void * stream_user_data) {
  int rv;
  if (!conn->callbacks.stream_reset) {
    return 0;
  }
  rv = conn->callbacks.stream_reset(conn, stream_id, final_size, app_error_code, conn->user_data, stream_user_data);
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static int conn_call_recv_stop_sending(ngtcp2_conn * conn, int64_t stream_id, uint64_t app_error_code, void * stream_user_data) {
  int rv;
  if (!conn->callbacks.recv_stop_sending) {
    return 0;
  }
  rv = conn->callbacks.recv_stop_sending(conn, stream_id, app_error_code, conn->user_data, stream_user_data);
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static int conn_call_extend_max_local_streams_bidi(ngtcp2_conn * conn, uint64_t max_streams) {
  int rv;
  if (!conn->callbacks.extend_max_local_streams_bidi) {
    return 0;
  }
  rv = conn->callbacks.extend_max_local_streams_bidi(conn, max_streams, conn->user_data);
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static int conn_call_extend_max_local_streams_uni(ngtcp2_conn * conn, uint64_t max_streams) {
  int rv;
  if (!conn->callbacks.extend_max_local_streams_uni) {
    return 0;
  }
  rv = conn->callbacks.extend_max_local_streams_uni(conn, max_streams, conn->user_data);
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static int conn_call_get_new_connection_id(ngtcp2_conn * conn, ngtcp2_cid * cid, ngtcp2_stateless_reset_token * token, size_t cidlen) {
  int rv;
  if (conn->callbacks.get_new_connection_id2) {
    rv = conn->callbacks.get_new_connection_id2(conn, cid, token, cidlen, conn->user_data);
  } else {
    ((void)(sizeof(((conn->callbacks.get_new_connection_id) ? 1 : 0))), __c_stmt_expr({ if (conn->callbacks.get_new_connection_id) { } else __assert_fail("conn->callbacks.get_new_connection_id", __FILE__, 325, __PRETTY_FUNCTION__); }));
    rv = conn->callbacks.get_new_connection_id(conn, cid, token->data, cidlen, conn->user_data);
  }
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static int conn_call_remove_connection_id(ngtcp2_conn * conn, const ngtcp2_cid * cid) {
  int rv;
  if (!conn->callbacks.remove_connection_id) {
    return 0;
  }
  rv = conn->callbacks.remove_connection_id(conn, cid, conn->user_data);
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static int conn_call_begin_path_validation(ngtcp2_conn * conn, const ngtcp2_pv * pv) {
  int rv;
  uint32_t flags = 0U;
  const ngtcp2_path * fallback_path = ((void *)0);
  if (!pv || !conn->callbacks.begin_path_validation) {
    return 0;
  }
  if (pv->flags & 16U) {
    flags |= 1U;
  }
  if (pv->flags & 4U) {
    fallback_path = &pv->fallback_dcid.ps.path;
  }
  rv = conn->callbacks.begin_path_validation(conn, flags, &pv->dcid.ps.path, fallback_path, conn->user_data);
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static int conn_call_path_validation(ngtcp2_conn * conn, const ngtcp2_pv * pv, ngtcp2_path_validation_result res) {
  int rv;
  uint32_t flags = 0U;
  const ngtcp2_path * fallback_path = ((void *)0);
  if (!conn->callbacks.path_validation) {
    return 0;
  }
  if (pv->flags & 16U) {
    flags |= 1U;
  }
  if (pv->flags & 4U) {
    fallback_path = &pv->fallback_dcid.ps.path;
  }
  if (conn->server && fallback_path && (ngtcp2_addr_cmp(&pv->dcid.ps.path.remote, &fallback_path->remote) & (1U | 4U))) {
    flags |= 2U;
  }
  rv = conn->callbacks.path_validation(conn, flags, &pv->dcid.ps.path, fallback_path, res, conn->user_data);
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static int conn_call_select_preferred_addr(ngtcp2_conn * conn, ngtcp2_path * dest) {
  int rv;
  if (!conn->callbacks.select_preferred_addr) {
    return 0;
  }
  ((void)(sizeof(((conn->remote.transport_params) ? 1 : 0))), __c_stmt_expr({ if (conn->remote.transport_params) { } else __assert_fail("conn->remote.transport_params", __FILE__, 422, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((conn->remote.transport_params->preferred_addr_present) ? 1 : 0))), __c_stmt_expr({ if (conn->remote.transport_params->preferred_addr_present) { } else __assert_fail("conn->remote.transport_params->preferred_addr_present", __FILE__, 423, __PRETTY_FUNCTION__); }));
  rv = conn->callbacks.select_preferred_addr(conn, dest, &conn->remote.transport_params->preferred_addr, conn->user_data);
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static int conn_call_extend_max_remote_streams_bidi(ngtcp2_conn * conn, uint64_t max_streams) {
  int rv;
  if (!conn->callbacks.extend_max_remote_streams_bidi) {
    return 0;
  }
  rv = conn->callbacks.extend_max_remote_streams_bidi(conn, max_streams, conn->user_data);
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static int conn_call_extend_max_remote_streams_uni(ngtcp2_conn * conn, uint64_t max_streams) {
  int rv;
  if (!conn->callbacks.extend_max_remote_streams_uni) {
    return 0;
  }
  rv = conn->callbacks.extend_max_remote_streams_uni(conn, max_streams, conn->user_data);
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static int conn_call_extend_max_stream_data(ngtcp2_conn * conn, ngtcp2_strm * strm, int64_t stream_id, uint64_t datalen) {
  int rv;
  if (!conn->callbacks.extend_max_stream_data) {
    return 0;
  }
  rv = conn->callbacks.extend_max_stream_data(conn, stream_id, datalen, conn->user_data, strm->stream_user_data);
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static int conn_call_extend_max_data(ngtcp2_conn * conn, uint64_t datalen) {
  int rv;
  if (!conn->callbacks.extend_max_data) {
    return 0;
  }
  rv = conn->callbacks.extend_max_data(conn, datalen, conn->user_data);
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static int conn_call_dcid_status(ngtcp2_conn * conn, ngtcp2_connection_id_status_type type, ngtcp2_dcid * dcid) {
  int rv;
  if (!(conn->flags & 1048576U)) {
    return 0;
  }
  if (type == NGTCP2_CONNECTION_ID_STATUS_TYPE_ACTIVATE) {
    dcid->flags |= 4U;
    ngtcp2_dcidtr_track_active_cid_token(&conn->dcid.dtr, dcid);
  } else
    if (type == NGTCP2_CONNECTION_ID_STATUS_TYPE_DEACTIVATE) {
      ngtcp2_dcidtr_untrack_active_cid_token(&conn->dcid.dtr, dcid->seq);
    }
  if (conn->callbacks.dcid_status2) {
    rv = conn->callbacks.dcid_status2(conn, type, dcid->seq, &dcid->cid, (dcid->flags & 2U) ? &dcid->token : ((void *)0), conn->user_data);
  } else
    if (conn->callbacks.dcid_status) {
      rv = conn->callbacks.dcid_status(conn, type, dcid->seq, &dcid->cid, (dcid->flags & 2U) ? dcid->token.data : ((void *)0), conn->user_data);
    } else {
      return 0;
    }
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static int conn_call_activate_dcid(ngtcp2_conn * conn, ngtcp2_dcid * dcid) {
  return conn_call_dcid_status(conn, NGTCP2_CONNECTION_ID_STATUS_TYPE_ACTIVATE, dcid);
}

c_fn static int conn_call_deactivate_dcid(ngtcp2_conn * conn, ngtcp2_dcid * dcid) {
  return conn_call_dcid_status(conn, NGTCP2_CONNECTION_ID_STATUS_TYPE_DEACTIVATE, dcid);
}

c_fn int ngtcp2_conn_start_dcid_status(ngtcp2_conn * conn) {
  ngtcp2_dcidtr_clear_retired_dcid(&conn->dcid.dtr);
  conn->flags |= 1048576U;
  return conn_call_activate_dcid(conn, &conn->dcid.current);
}

c_fn static int conn_call_stream_stop_sending(ngtcp2_conn * conn, int64_t stream_id, uint64_t app_error_code, void * stream_user_data) {
  int rv;
  if (!conn->callbacks.stream_stop_sending) {
    return 0;
  }
  rv = conn->callbacks.stream_stop_sending(conn, stream_id, app_error_code, conn->user_data, stream_user_data);
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static void conn_call_delete_crypto_aead_ctx(ngtcp2_conn * conn, ngtcp2_crypto_aead_ctx * aead_ctx) {
  if (!aead_ctx->native_handle) {
    return;
  }
  ((void)(sizeof(((conn->callbacks.delete_crypto_aead_ctx) ? 1 : 0))), __c_stmt_expr({ if (conn->callbacks.delete_crypto_aead_ctx) { } else __assert_fail("conn->callbacks.delete_crypto_aead_ctx", __FILE__, 589, __PRETTY_FUNCTION__); }));
  conn->callbacks.delete_crypto_aead_ctx(conn, aead_ctx, conn->user_data);
}

c_fn static void conn_call_delete_crypto_cipher_ctx(ngtcp2_conn * conn, ngtcp2_crypto_cipher_ctx * cipher_ctx) {
  if (!cipher_ctx->native_handle) {
    return;
  }
  ((void)(sizeof(((conn->callbacks.delete_crypto_cipher_ctx) ? 1 : 0))), __c_stmt_expr({ if (conn->callbacks.delete_crypto_cipher_ctx) { } else __assert_fail("conn->callbacks.delete_crypto_cipher_ctx", __FILE__, 601, __PRETTY_FUNCTION__); }));
  conn->callbacks.delete_crypto_cipher_ctx(conn, cipher_ctx, conn->user_data);
}

c_fn static int conn_call_client_initial(ngtcp2_conn * conn) {
  int rv;
  ((void)(sizeof(((conn->callbacks.client_initial) ? 1 : 0))), __c_stmt_expr({ if (conn->callbacks.client_initial) { } else __assert_fail("conn->callbacks.client_initial", __FILE__, 609, __PRETTY_FUNCTION__); }));
  rv = conn->callbacks.client_initial(conn, conn->user_data);
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static int conn_call_get_path_challenge_data(ngtcp2_conn * conn, ngtcp2_path_challenge_data * data) {
  int rv;
  if (conn->callbacks.get_path_challenge_data2) {
    rv = conn->callbacks.get_path_challenge_data2(conn, data, conn->user_data);
  } else {
    ((void)(sizeof(((conn->callbacks.get_path_challenge_data) ? 1 : 0))), __c_stmt_expr({ if (conn->callbacks.get_path_challenge_data) { } else __assert_fail("conn->callbacks.get_path_challenge_data", __FILE__, 626, __PRETTY_FUNCTION__); }));
    rv = conn->callbacks.get_path_challenge_data(conn, data->data, conn->user_data);
  }
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static int conn_call_recv_version_negotiation(ngtcp2_conn * conn, const ngtcp2_pkt_hd * hd, const uint32_t * sv, size_t nsv) {
  int rv;
  if (!conn->callbacks.recv_version_negotiation) {
    return 0;
  }
  rv = conn->callbacks.recv_version_negotiation(conn, hd, sv, nsv, conn->user_data);
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static int conn_call_recv_retry(ngtcp2_conn * conn, const ngtcp2_pkt_hd * hd) {
  int rv;
  ((void)(sizeof(((conn->callbacks.recv_retry) ? 1 : 0))), __c_stmt_expr({ if (conn->callbacks.recv_retry) { } else __assert_fail("conn->callbacks.recv_retry", __FILE__, 660, __PRETTY_FUNCTION__); }));
  rv = conn->callbacks.recv_retry(conn, hd, conn->user_data);
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static int conn_call_recv_stateless_reset(ngtcp2_conn * conn, const ngtcp2_pkt_stateless_reset2 * sr) {
  int rv;
  ngtcp2_pkt_stateless_reset legacy_sr;
  if (conn->callbacks.recv_stateless_reset2) {
    rv = conn->callbacks.recv_stateless_reset2(conn, sr, conn->user_data);
  } else
    if (conn->callbacks.recv_stateless_reset) {
      memcpy(legacy_sr.stateless_reset_token, sr->token.data, (sizeof((legacy_sr.stateless_reset_token))));
      legacy_sr.rand = sr->rand;
      legacy_sr.randlen = sr->randlen;
      rv = conn->callbacks.recv_stateless_reset(conn, &legacy_sr, conn->user_data);
    } else {
      return 0;
    }
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static int conn_call_recv_new_token(ngtcp2_conn * conn, const uint8_t * token, size_t tokenlen) {
  int rv;
  if (!conn->callbacks.recv_new_token) {
    return 0;
  }
  rv = conn->callbacks.recv_new_token(conn, token, tokenlen, conn->user_data);
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static int conn_call_handshake_confirmed(ngtcp2_conn * conn) {
  int rv;
  if (!conn->callbacks.handshake_confirmed) {
    return 0;
  }
  rv = conn->callbacks.handshake_confirmed(conn, conn->user_data);
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static int conn_call_recv_datagram(ngtcp2_conn * conn, const ngtcp2_datagram * fr) {
  const uint8_t * data;
  size_t datalen;
  int rv;
  uint32_t flags = 0U;
  if (!conn->callbacks.recv_datagram) {
    return 0;
  }
  if (fr->datacnt) {
    ((void)(sizeof(((fr->datacnt == 1) ? 1 : 0))), __c_stmt_expr({ if (fr->datacnt == 1) { } else __assert_fail("fr->datacnt == 1", __FILE__, 740, __PRETTY_FUNCTION__); }));
    data = fr->data->base;
    datalen = fr->data->len;
  } else {
    data = ((void *)0);
    datalen = 0;
  }
  if (!conn_is_tls_handshake_completed(conn)) {
    flags |= 1U;
  }
  rv = conn->callbacks.recv_datagram(conn, flags, data, datalen, conn->user_data);
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static int conn_call_update_key(ngtcp2_conn * conn, uint8_t * rx_secret, uint8_t * tx_secret, ngtcp2_crypto_aead_ctx * rx_aead_ctx, uint8_t * rx_iv, ngtcp2_crypto_aead_ctx * tx_aead_ctx, uint8_t * tx_iv, const uint8_t * current_rx_secret, const uint8_t * current_tx_secret, size_t secretlen) {
  int rv;
  ((void)(sizeof(((conn->callbacks.update_key) ? 1 : 0))), __c_stmt_expr({ if (conn->callbacks.update_key) { } else __assert_fail("conn->callbacks.update_key", __FILE__, 770, __PRETTY_FUNCTION__); }));
  rv = conn->callbacks.update_key(conn, rx_secret, tx_secret, rx_aead_ctx, rx_iv, tx_aead_ctx, tx_iv, current_rx_secret, current_tx_secret, secretlen, conn->user_data);
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static int conn_call_version_negotiation(ngtcp2_conn * conn, uint32_t version, const ngtcp2_cid * dcid) {
  int rv;
  ((void)(sizeof(((conn->callbacks.version_negotiation) ? 1 : 0))), __c_stmt_expr({ if (conn->callbacks.version_negotiation) { } else __assert_fail("conn->callbacks.version_negotiation", __FILE__, 786, __PRETTY_FUNCTION__); }));
  rv = conn->callbacks.version_negotiation(conn, version, dcid, conn->user_data);
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static int conn_call_recv_rx_key(ngtcp2_conn * conn, ngtcp2_encryption_level level) {
  int rv;
  if (!conn->callbacks.recv_rx_key) {
    return 0;
  }
  rv = conn->callbacks.recv_rx_key(conn, level, conn->user_data);
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static int conn_call_recv_tx_key(ngtcp2_conn * conn, ngtcp2_encryption_level level) {
  int rv;
  if (!conn->callbacks.recv_tx_key) {
    return 0;
  }
  rv = conn->callbacks.recv_tx_key(conn, level, conn->user_data);
  if (rv != 0) {
    return -502;
  }
  return 0;
}

c_fn static void pktns_init(ngtcp2_pktns * pktns, ngtcp2_pktns_id pktns_id, ngtcp2_rst * rst, ngtcp2_cc * cc, int64_t initial_pkt_num, ngtcp2_log * log, ngtcp2_qlog * qlog, ngtcp2_objalloc * rtb_entry_objalloc, ngtcp2_objalloc * frc_objalloc, const ngtcp2_mem * mem) {
  ngtcp2_gaptr_init(&pktns->rx.pngap, mem);
  pktns->tx.last_pkt_num = initial_pkt_num - 1;
  pktns->tx.non_ack_pkt_start_ts = (18446744073709551615UL);
  pktns->rx.max_ack_eliciting_pkt_num = -1;
  pktns->id = pktns_id;
  ngtcp2_acktr_init(&pktns->acktr, log, mem);
  ngtcp2_strm_init(&pktns->crypto.strm, 0, 0U, 0, 0, ((void *)0), frc_objalloc, mem);
  ngtcp2_rtb_init(&pktns->rtb, rst, cc, initial_pkt_num, log, qlog, rtb_entry_objalloc, frc_objalloc, mem);
}

c_fn static int pktns_new(ngtcp2_pktns * * ppktns, ngtcp2_pktns_id pktns_id, ngtcp2_rst * rst, ngtcp2_cc * cc, int64_t initial_pkt_num, ngtcp2_log * log, ngtcp2_qlog * qlog, ngtcp2_objalloc * rtb_entry_objalloc, ngtcp2_objalloc * frc_objalloc, const ngtcp2_mem * mem) {
  *ppktns = ngtcp2_mem_calloc(mem, 1, (sizeof(ngtcp2_pktns)));
  if (*ppktns == ((void *)0)) {
    return -501;
  }
  pktns_init(*ppktns, pktns_id, rst, cc, initial_pkt_num, log, qlog, rtb_entry_objalloc, frc_objalloc, mem);
  return 0;
}

c_fn static int cycle_less(const ngtcp2_pq_entry * lhs, const ngtcp2_pq_entry * rhs) {
  ngtcp2_strm * ls = ((ngtcp2_strm *)(void *)((char *)(lhs) - __builtin_offsetof(ngtcp2_strm, pe)));
  ngtcp2_strm * rs = ((ngtcp2_strm *)(void *)((char *)(rhs) - __builtin_offsetof(ngtcp2_strm, pe)));
  if (ls->cycle == rs->cycle) {
    return ls->stream_id < rs->stream_id;
  }
  return rs->cycle - ls->cycle <= 1;
}

c_fn static void delete_buffed_pkts(ngtcp2_pkt_chain * pc, const ngtcp2_mem * mem) {
  ngtcp2_pkt_chain * next;
  for (; pc; ) {
    next = pc->next;
    ngtcp2_pkt_chain_del(pc, mem);
    pc = next;
  }
}

c_fn static void delete_buf_chain(ngtcp2_buf_chain * bufchain, const ngtcp2_mem * mem) {
  ngtcp2_buf_chain * next;
  for (; bufchain; ) {
    next = bufchain->next;
    ngtcp2_buf_chain_del(bufchain, mem);
    bufchain = next;
  }
}

c_fn static void pktns_free(ngtcp2_pktns * pktns, const ngtcp2_mem * mem) {
  delete_buf_chain(pktns->crypto.tx.data, mem);
  delete_buffed_pkts(pktns->rx.buffed_pkts, mem);
  ngtcp2_frame_chain_list_objalloc_del(pktns->tx.frq, pktns->rtb.frc_objalloc, mem);
  ngtcp2_crypto_km_del(pktns->crypto.rx.ckm, mem);
  ngtcp2_crypto_km_del(pktns->crypto.tx.ckm, mem);
  ngtcp2_rtb_free(&pktns->rtb);
  ngtcp2_strm_free(&pktns->crypto.strm);
  ngtcp2_acktr_free(&pktns->acktr);
  ngtcp2_gaptr_free(&pktns->rx.pngap);
}

c_fn static void pktns_del(ngtcp2_pktns * pktns, const ngtcp2_mem * mem) {
  if (pktns == ((void *)0)) {
    return;
  }
  pktns_free(pktns, mem);
  ngtcp2_mem_free(mem, pktns);
}

c_fn static int cid_less(const ngtcp2_ksl_key * lhs, const ngtcp2_ksl_key * rhs) {
  return ngtcp2_cid_less(lhs, rhs);
}

c_fn static size_t ksl_cid_less_search(const ngtcp2_ksl * ksl, ngtcp2_ksl_blk * blk, const ngtcp2_ksl_key * key) {
  size_t i;
  uint8_t * node_key;
  for (i = 0, node_key = blk->keys; i < blk->n && cid_less(node_key, key); ++i, node_key += ksl->aligned_keylen)
    ;
  return i;
}

c_fn static int retired_ts_less(const ngtcp2_pq_entry * lhs, const ngtcp2_pq_entry * rhs) {
  const ngtcp2_scid * a = ((ngtcp2_scid *)(void *)((char *)(lhs) - __builtin_offsetof(ngtcp2_scid, pe)));
  const ngtcp2_scid * b = ((ngtcp2_scid *)(void *)((char *)(rhs) - __builtin_offsetof(ngtcp2_scid, pe)));
  return a->retired_ts < b->retired_ts;
}

c_fn static void conn_reset_conn_stat_cc(ngtcp2_conn * conn, ngtcp2_conn_stat * cstat) {
  cstat->latest_rtt = 0;
  cstat->min_rtt = (18446744073709551615UL);
  cstat->smoothed_rtt = conn->local.settings.initial_rtt;
  cstat->rttvar = conn->local.settings.initial_rtt / 2;
  cstat->first_rtt_sample_ts = (18446744073709551615UL);
  cstat->pto_count = 0;
  cstat->loss_detection_timer = (18446744073709551615UL);
  cstat->max_tx_udp_payload_size = ngtcp2_conn_get_path_max_tx_udp_payload_size2(conn);
  cstat->cwnd = ngtcp2_cc_compute_initcwnd(cstat->max_tx_udp_payload_size);
  cstat->ssthresh = (18446744073709551615UL);
  cstat->congestion_recovery_start_ts = (18446744073709551615UL);
  cstat->bytes_in_flight = 0;
  cstat->delivery_rate_sec = 0;
  cstat->pacing_interval_m = 0;
  cstat->send_quantum = 64 * 1024;
}

c_fn static void reset_conn_stat_recovery(ngtcp2_conn_stat * cstat) {
  memset(cstat->loss_time, 255, (sizeof((cstat->loss_time))));
  memset(cstat->last_tx_pkt_ts, 255, (sizeof((cstat->last_tx_pkt_ts))));
}

c_fn static void conn_reset_conn_stat(ngtcp2_conn * conn, ngtcp2_conn_stat * cstat) {
  conn_reset_conn_stat_cc(conn, cstat);
  reset_conn_stat_recovery(cstat);
}

c_fn static void delete_scid(ngtcp2_ksl * scids, const ngtcp2_mem * mem) {
  ngtcp2_ksl_it it;
  for (it = ngtcp2_ksl_begin(scids); !ngtcp2_ksl_it_end(&it); ngtcp2_ksl_it_next(&it)) {
    ngtcp2_mem_free(mem, ngtcp2_ksl_it_get(&it));
  }
}

c_fn static ngtcp2_duration compute_pto(ngtcp2_duration smoothed_rtt, ngtcp2_duration rttvar, ngtcp2_duration max_ack_delay) {
  ngtcp2_duration var = ngtcp2_max_unsigned_long_int((4 * rttvar), (((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL)))))));
  return smoothed_rtt + var + max_ack_delay;
}

c_fn static ngtcp2_duration conn_compute_initial_pto(const ngtcp2_conn * conn, const ngtcp2_pktns * pktns) {
  ngtcp2_duration initial_rtt = conn->local.settings.initial_rtt;
  ngtcp2_duration max_ack_delay;
  if (pktns->id == NGTCP2_PKTNS_ID_APPLICATION && conn->remote.transport_params) {
    max_ack_delay = conn->remote.transport_params->max_ack_delay;
  } else {
    max_ack_delay = 0;
  }
  return compute_pto(initial_rtt, initial_rtt / 2, max_ack_delay);
}

c_fn ngtcp2_duration ngtcp2_conn_compute_pto(const ngtcp2_conn * conn, const ngtcp2_pktns * pktns) {
  const ngtcp2_conn_stat * cstat = &conn->cstat;
  ngtcp2_duration max_ack_delay;
  if (pktns->id == NGTCP2_PKTNS_ID_APPLICATION && conn->remote.transport_params) {
    max_ack_delay = conn->remote.transport_params->max_ack_delay;
  } else {
    max_ack_delay = 0;
  }
  return compute_pto(cstat->smoothed_rtt, cstat->rttvar, max_ack_delay);
}

c_fn static ngtcp2_duration conn_compute_pv_timeout_pto(const ngtcp2_conn * conn, ngtcp2_duration pto) {
  ngtcp2_duration initial_pto = conn_compute_initial_pto(conn, &conn->pktns);
  return 3 * ngtcp2_max_unsigned_long_int((pto), (initial_pto));
}

c_fn static ngtcp2_duration conn_compute_pv_timeout(const ngtcp2_conn * conn) {
  return conn_compute_pv_timeout_pto(conn, ngtcp2_conn_compute_pto(conn, &conn->pktns));
}

c_fn static void conn_handle_tx_ecn(ngtcp2_conn * conn, ngtcp2_pkt_info * pi, uint16_t * prtb_entry_flags, ngtcp2_pktns * pktns, const ngtcp2_pkt_hd * hd, ngtcp2_tstamp ts) {
  ((void)(sizeof(((pi) ? 1 : 0))), __c_stmt_expr({ if (pi) { } else __assert_fail("pi", __FILE__, 1057, __PRETTY_FUNCTION__); }));
  if (pi->ecn != 0) {
    if (pktns->tx.ecn.start_pkt_num == (9223372036854775807L)) {
      pktns->tx.ecn.start_pkt_num = hd->pkt_num;
    }
    ++pktns->tx.ecn.validation_pkt_sent;
    if (prtb_entry_flags) {
      *prtb_entry_flags |= 32U;
    }
    ++pktns->tx.ecn.ect0;
    return;
  }
  switch (conn->tx.ecn.state) {
  case NGTCP2_ECN_STATE_TESTING:
    if (conn->tx.ecn.validation_start_ts == (18446744073709551615UL)) {
      ((void)(sizeof(((0 == pktns->tx.ecn.validation_pkt_sent) ? 1 : 0))), __c_stmt_expr({ if (0 == pktns->tx.ecn.validation_pkt_sent) { } else __assert_fail("0 == pktns->tx.ecn.validation_pkt_sent", __FILE__, 1081, __PRETTY_FUNCTION__); }));
      ((void)(sizeof(((0 == pktns->tx.ecn.validation_pkt_lost) ? 1 : 0))), __c_stmt_expr({ if (0 == pktns->tx.ecn.validation_pkt_lost) { } else __assert_fail("0 == pktns->tx.ecn.validation_pkt_lost", __FILE__, 1082, __PRETTY_FUNCTION__); }));
      conn->tx.ecn.validation_start_ts = ts;
    } else
      if (ts - conn->tx.ecn.validation_start_ts >= 3 * ngtcp2_conn_compute_pto(conn, pktns)) {
        conn->tx.ecn.state = NGTCP2_ECN_STATE_UNKNOWN;
        break;
      }
  if (pktns->tx.ecn.start_pkt_num == (9223372036854775807L)) {
    pktns->tx.ecn.start_pkt_num = hd->pkt_num;
  }
  ++pktns->tx.ecn.validation_pkt_sent;
  if (++conn->tx.ecn.dgram_sent == 10) {
    conn->tx.ecn.state = NGTCP2_ECN_STATE_UNKNOWN;
  }
  case NGTCP2_ECN_STATE_CAPABLE:
    ((void)(sizeof(((0 == pi->ecn) ? 1 : 0))), __c_stmt_expr({ if (0 == pi->ecn) { } else __assert_fail("NGTCP2_ECN_NOT_ECT == pi->ecn", __FILE__, 1103, __PRETTY_FUNCTION__); }));
  pi->ecn = 2;
  if (prtb_entry_flags) {
    *prtb_entry_flags |= 32U;
  }
  ++pktns->tx.ecn.ect0;
  break;
  case NGTCP2_ECN_STATE_UNKNOWN:
  case NGTCP2_ECN_STATE_FAILED:
    break;
  default:
    ngtcp2_unreachable_fail("ngtcp2_conn.c", 1117, __func__);
  }
}

c_fn static void conn_reset_ecn_validation_state(ngtcp2_conn * conn) {
  ngtcp2_pktns * in_pktns = conn->in_pktns;
  ngtcp2_pktns * hs_pktns = conn->hs_pktns;
  ngtcp2_pktns * pktns = &conn->pktns;
  conn->tx.ecn.state = NGTCP2_ECN_STATE_TESTING;
  conn->tx.ecn.validation_start_ts = (18446744073709551615UL);
  conn->tx.ecn.dgram_sent = 0;
  if (in_pktns) {
    in_pktns->tx.ecn.start_pkt_num = (9223372036854775807L);
    in_pktns->tx.ecn.validation_pkt_sent = 0;
    in_pktns->tx.ecn.validation_pkt_lost = 0;
  }
  if (hs_pktns) {
    hs_pktns->tx.ecn.start_pkt_num = (9223372036854775807L);
    hs_pktns->tx.ecn.validation_pkt_sent = 0;
    hs_pktns->tx.ecn.validation_pkt_lost = 0;
  }
  pktns->tx.ecn.start_pkt_num = (9223372036854775807L);
  pktns->tx.ecn.validation_pkt_sent = 0;
  pktns->tx.ecn.validation_pkt_lost = 0;
}

c_global static uint8_t server_default_available_versions[4] = { 0, 0, 0, 1 };

c_fn static void * available_versions_init(void * buf, const uint32_t * versions, size_t versionslen) {
  size_t i;
  for (i = 0; i < versionslen; ++i) {
    buf = ngtcp2_put_uint32be(buf, versions[i]);
  }
  return 0;
}

c_fn static void conn_set_local_transport_params(ngtcp2_conn * conn, const ngtcp2_transport_params * params) {
  ngtcp2_transport_params * p = &conn->local.transport_params;
  uint32_t chosen_version = p->version_info.chosen_version;
  *p = *params;
  if (conn->server) {
    p->version_info.chosen_version = chosen_version;
  } else {
    p->version_info.chosen_version = conn->client_chosen_version;
  }
  p->version_info.available_versions = conn->vneg.available_versions;
  p->version_info.available_versionslen = conn->vneg.available_versionslen;
  p->version_info_present = 1;
}

c_fn static int conn_has_retained_lost_pkts(ngtcp2_conn * conn) {
  return conn->pktns.rtb.num_lost_pkts || (conn->hs_pktns && conn->hs_pktns->rtb.num_lost_pkts) || (conn->in_pktns && conn->in_pktns->rtb.num_lost_pkts);
}

c_fn static int pktns_has_pending_transmission(const ngtcp2_pktns * pktns) {
  return pktns && (pktns->tx.frq || pktns->rtb.probe_pkt_left || !ngtcp2_strm_streamfrq_empty(&pktns->crypto.strm));
}

c_fn static void conn_update_skip_pkt(ngtcp2_conn * conn, ngtcp2_pktns * pktns) {
  const int64_t min_gap = 3;
  uint8_t r;
  int64_t gap;
  ((void)(sizeof((((9223372036854775807L) != pktns->tx.skip_pkt.next_pkt_num) ? 1 : 0))), __c_stmt_expr({ if ((9223372036854775807L) != pktns->tx.skip_pkt.next_pkt_num) { } else __assert_fail("INT64_MAX != pktns->tx.skip_pkt.next_pkt_num", __FILE__, 1203, __PRETTY_FUNCTION__); }));
  conn->callbacks.rand(&r, 1, &conn->local.settings.rand_ctx);
  if (1LL << pktns->tx.skip_pkt.exponent > (((int64_t)((1LL << 62) - 1)) - min_gap) / ((int64_t)r + 1)) {
    pktns->tx.skip_pkt.next_pkt_num = (9223372036854775807L);
    return;
  }
  gap = ((int64_t)r + 1) * (1LL << pktns->tx.skip_pkt.exponent++) + min_gap;
  if (pktns->tx.last_pkt_num > ((int64_t)((1LL << 62) - 1)) - gap) {
    pktns->tx.skip_pkt.next_pkt_num = (9223372036854775807L);
    return;
  }
  pktns->tx.skip_pkt.next_pkt_num = pktns->tx.last_pkt_num + gap;
  do {
    if ((!(&conn->log)->log_write && !(&conn->log)->log_printf) || !((&conn->log)->events & (NGTCP2_LOG_EVENT_CON))) {
      break;
    }
    do {
      size_t log_nwrite;
      do {
        char * fmt_destp = (char *)(((&conn->log))->buf);
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
        (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((&conn->log))), 8))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((&conn->log)))->scid)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_CON))))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("next skip pkn=")));
        (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), ((pktns->tx.skip_pkt.next_pkt_num)));
        *fmt_destp = '\x00';
        *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((&conn->log))->buf));
      } while (0);
      if (((&conn->log))->log_write) {
        ((&conn->log))->log_write(((&conn->log))->user_data, ((&conn->log))->buf, log_nwrite);
      } else {
        ((&conn->log))->log_printf(((&conn->log))->user_data, "%s", ((&conn->log))->buf);
      }
    } while (0);
  } while (0);
}

c_fn static int conn_handle_skip_pkt(ngtcp2_conn * conn, ngtcp2_pktns * pktns, ngtcp2_tstamp ts) {
  ngtcp2_rtb_entry * rtbent;
  ngtcp2_pkt_hd hd;
  int rv;
  ((void)(sizeof(((NGTCP2_PKTNS_ID_APPLICATION == pktns->id) ? 1 : 0))), __c_stmt_expr({ if (NGTCP2_PKTNS_ID_APPLICATION == pktns->id) { } else __assert_fail("NGTCP2_PKTNS_ID_APPLICATION == pktns->id", __FILE__, 1232, __PRETTY_FUNCTION__); }));
  if (pktns->tx.last_pkt_num + 1 != pktns->tx.skip_pkt.next_pkt_num) {
    return 0;
  }
  ngtcp2_pkt_hd_init(&hd, 0, NGTCP2_PKT_1RTT, ((void *)0), ((void *)0), pktns->tx.skip_pkt.next_pkt_num, 0, 0);
  rv = ngtcp2_rtb_entry_objalloc_new(&rtbent, &hd, ((void *)0), ts, 0, 512U, &conn->rtb_entry_objalloc);
  if (rv != 0) {
    ((void)(sizeof(((ngtcp2_err_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal(rv)) { } else __assert_fail("ngtcp2_err_is_fatal(rv)", __FILE__, 1245, __PRETTY_FUNCTION__); }));
    return rv;
  }
  rv = ngtcp2_rtb_add(&pktns->rtb, rtbent, &conn->cstat, conn_has_retained_lost_pkts(conn));
  if (rv != 0) {
    ngtcp2_rtb_entry_objalloc_del(rtbent, &conn->rtb_entry_objalloc, &conn->frc_objalloc, conn->mem);
    return rv;
  }
  ++pktns->tx.last_pkt_num;
  conn_update_skip_pkt(conn, pktns);
  return 0;
}

c_fn static size_t buflen_align(size_t buflen) {
  return (buflen + 7U) & ~(size_t)7U;
}

c_fn static void * buf_align(void * buf) {
  return (void *)((uintptr_t)((uint8_t *)buf + 7U) & ~(uintptr_t)7U);
}

c_fn static void * buf_advance(void * buf, size_t n) {
  return (uint8_t *)buf + n;
}

c_fn static int conn_new(ngtcp2_conn * * pconn, const ngtcp2_cid * dcid, const ngtcp2_cid * scid, const ngtcp2_path * path, uint32_t client_chosen_version, int callbacks_version, const ngtcp2_callbacks * callbacks, int settings_version, const ngtcp2_settings * settings, int transport_params_version, const ngtcp2_transport_params * params, const ngtcp2_mem * mem, void * user_data, int server) {
  int rv;
  ngtcp2_scid * scident;
  void * buf;
  void * tokenbuf;
  void * logbuf;
  size_t buflen;
  uint8_t fixed_bit_byte;
  size_t i;
  uint32_t * preferred_versions;
  ngtcp2_settings settingsbuf;
  ngtcp2_transport_params paramsbuf;
  ngtcp2_callbacks callbacksbuf;
  uint64_t seed;
  (void)settings_version;
  settings = ngtcp2_settings_convert_to_latest(&settingsbuf, settings_version, settings);
  params = ngtcp2_transport_params_convert_to_latest(&paramsbuf, transport_params_version, params);
  callbacks = ngtcp2_callbacks_convert_to_latest(&callbacksbuf, callbacks_version, callbacks);
  ((void)(sizeof(((settings->max_window <= ((1ULL << 62) - 1)) ? 1 : 0))), __c_stmt_expr({ if (settings->max_window <= ((1ULL << 62) - 1)) { } else __assert_fail("settings->max_window <= NGTCP2_MAX_VARINT", __FILE__, 1302, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((settings->max_stream_window <= ((1ULL << 62) - 1)) ? 1 : 0))), __c_stmt_expr({ if (settings->max_stream_window <= ((1ULL << 62) - 1)) { } else __assert_fail("settings->max_stream_window <= NGTCP2_MAX_VARINT", __FILE__, 1303, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((settings->max_tx_udp_payload_size >= 1200) ? 1 : 0))), __c_stmt_expr({ if (settings->max_tx_udp_payload_size >= 1200) { } else __assert_fail("settings->max_tx_udp_payload_size >= NGTCP2_MAX_UDP_PAYLOAD_SIZE", __FILE__, 1304, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((settings->max_tx_udp_payload_size <= 65527) ? 1 : 0))), __c_stmt_expr({ if (settings->max_tx_udp_payload_size <= 65527) { } else __assert_fail("settings->max_tx_udp_payload_size <= NGTCP2_MAX_TX_UDP_PAYLOAD_SIZE", __FILE__, 1305, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((settings->initial_pkt_num <= (2147483647)) ? 1 : 0))), __c_stmt_expr({ if (settings->initial_pkt_num <= (2147483647)) { } else __assert_fail("settings->initial_pkt_num <= INT32_MAX", __FILE__, 1306, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((settings->initial_rtt) ? 1 : 0))), __c_stmt_expr({ if (settings->initial_rtt) { } else __assert_fail("settings->initial_rtt", __FILE__, 1307, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((params->active_connection_id_limit >= 2) ? 1 : 0))), __c_stmt_expr({ if (params->active_connection_id_limit >= 2) { } else __assert_fail("params->active_connection_id_limit >= NGTCP2_DEFAULT_ACTIVE_CONNECTION_ID_LIMIT", __FILE__, 1309, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((params->active_connection_id_limit <= 8) ? 1 : 0))), __c_stmt_expr({ if (params->active_connection_id_limit <= 8) { } else __assert_fail("params->active_connection_id_limit <= NGTCP2_DCIDTR_MAX_UNUSED_DCID_SIZE", __FILE__, 1311, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((params->initial_max_data <= ((1ULL << 62) - 1)) ? 1 : 0))), __c_stmt_expr({ if (params->initial_max_data <= ((1ULL << 62) - 1)) { } else __assert_fail("params->initial_max_data <= NGTCP2_MAX_VARINT", __FILE__, 1312, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((params->initial_max_stream_data_bidi_local <= ((1ULL << 62) - 1)) ? 1 : 0))), __c_stmt_expr({ if (params->initial_max_stream_data_bidi_local <= ((1ULL << 62) - 1)) { } else __assert_fail("params->initial_max_stream_data_bidi_local <= NGTCP2_MAX_VARINT", __FILE__, 1313, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((params->initial_max_stream_data_bidi_remote <= ((1ULL << 62) - 1)) ? 1 : 0))), __c_stmt_expr({ if (params->initial_max_stream_data_bidi_remote <= ((1ULL << 62) - 1)) { } else __assert_fail("params->initial_max_stream_data_bidi_remote <= NGTCP2_MAX_VARINT", __FILE__, 1314, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((params->initial_max_stream_data_uni <= ((1ULL << 62) - 1)) ? 1 : 0))), __c_stmt_expr({ if (params->initial_max_stream_data_uni <= ((1ULL << 62) - 1)) { } else __assert_fail("params->initial_max_stream_data_uni <= NGTCP2_MAX_VARINT", __FILE__, 1315, __PRETTY_FUNCTION__); }));
  ((void)(sizeof((((server && params->original_dcid_present) || (!server && !params->original_dcid_present)) ? 1 : 0))), __c_stmt_expr({ if ((server && params->original_dcid_present) || (!server && !params->original_dcid_present)) { } else __assert_fail("(server && params->original_dcid_present) || (!server && !params->original_dcid_present)", __FILE__, 1317, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((!params->initial_scid_present) ? 1 : 0))), __c_stmt_expr({ if (!params->initial_scid_present) { } else __assert_fail("!params->initial_scid_present", __FILE__, 1318, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((server || !params->stateless_reset_token_present) ? 1 : 0))), __c_stmt_expr({ if (server || !params->stateless_reset_token_present) { } else __assert_fail("server || !params->stateless_reset_token_present", __FILE__, 1319, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((server || !params->preferred_addr_present) ? 1 : 0))), __c_stmt_expr({ if (server || !params->preferred_addr_present) { } else __assert_fail("server || !params->preferred_addr_present", __FILE__, 1320, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((server || !params->retry_scid_present) ? 1 : 0))), __c_stmt_expr({ if (server || !params->retry_scid_present) { } else __assert_fail("server || !params->retry_scid_present", __FILE__, 1321, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((params->max_idle_timeout != (18446744073709551615UL)) ? 1 : 0))), __c_stmt_expr({ if (params->max_idle_timeout != (18446744073709551615UL)) { } else __assert_fail("params->max_idle_timeout != UINT64_MAX", __FILE__, 1322, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((params->max_ack_delay < (1 << 14) * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL)))))) ? 1 : 0))), __c_stmt_expr({ if (params->max_ack_delay < (1 << 14) * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL)))))) { } else __assert_fail("params->max_ack_delay < (1 << 14) * NGTCP2_MILLISECONDS", __FILE__, 1323, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((server || callbacks->client_initial) ? 1 : 0))), __c_stmt_expr({ if (server || callbacks->client_initial) { } else __assert_fail("server || callbacks->client_initial", __FILE__, 1324, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((!server || callbacks->recv_client_initial) ? 1 : 0))), __c_stmt_expr({ if (!server || callbacks->recv_client_initial) { } else __assert_fail("!server || callbacks->recv_client_initial", __FILE__, 1325, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((callbacks->recv_crypto_data) ? 1 : 0))), __c_stmt_expr({ if (callbacks->recv_crypto_data) { } else __assert_fail("callbacks->recv_crypto_data", __FILE__, 1326, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((callbacks->encrypt) ? 1 : 0))), __c_stmt_expr({ if (callbacks->encrypt) { } else __assert_fail("callbacks->encrypt", __FILE__, 1327, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((callbacks->decrypt) ? 1 : 0))), __c_stmt_expr({ if (callbacks->decrypt) { } else __assert_fail("callbacks->decrypt", __FILE__, 1328, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((callbacks->hp_mask) ? 1 : 0))), __c_stmt_expr({ if (callbacks->hp_mask) { } else __assert_fail("callbacks->hp_mask", __FILE__, 1329, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((server || callbacks->recv_retry) ? 1 : 0))), __c_stmt_expr({ if (server || callbacks->recv_retry) { } else __assert_fail("server || callbacks->recv_retry", __FILE__, 1330, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((callbacks->rand) ? 1 : 0))), __c_stmt_expr({ if (callbacks->rand) { } else __assert_fail("callbacks->rand", __FILE__, 1331, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((callbacks->get_new_connection_id2 || callbacks->get_new_connection_id) ? 1 : 0))), __c_stmt_expr({ if (callbacks->get_new_connection_id2 || callbacks->get_new_connection_id) { } else __assert_fail("callbacks->get_new_connection_id2 || callbacks->get_new_connection_id", __FILE__, 1332, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((callbacks->update_key) ? 1 : 0))), __c_stmt_expr({ if (callbacks->update_key) { } else __assert_fail("callbacks->update_key", __FILE__, 1333, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((callbacks->delete_crypto_aead_ctx) ? 1 : 0))), __c_stmt_expr({ if (callbacks->delete_crypto_aead_ctx) { } else __assert_fail("callbacks->delete_crypto_aead_ctx", __FILE__, 1334, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((callbacks->delete_crypto_cipher_ctx) ? 1 : 0))), __c_stmt_expr({ if (callbacks->delete_crypto_cipher_ctx) { } else __assert_fail("callbacks->delete_crypto_cipher_ctx", __FILE__, 1335, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((callbacks->get_path_challenge_data2 || callbacks->get_path_challenge_data) ? 1 : 0))), __c_stmt_expr({ if (callbacks->get_path_challenge_data2 || callbacks->get_path_challenge_data) { } else __assert_fail("callbacks->get_path_challenge_data2 || callbacks->get_path_challenge_data", __FILE__, 1337, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((!server || !ngtcp2_is_reserved_version(client_chosen_version)) ? 1 : 0))), __c_stmt_expr({ if (!server || !ngtcp2_is_reserved_version(client_chosen_version)) { } else __assert_fail("!server || !ngtcp2_is_reserved_version(client_chosen_version)", __FILE__, 1338, __PRETTY_FUNCTION__); }));
  for (i = 0; i < settings->pmtud_probeslen; ++i) {
    ((void)(sizeof(((settings->pmtud_probes[i] > 1200) ? 1 : 0))), __c_stmt_expr({ if (settings->pmtud_probes[i] > 1200) { } else __assert_fail("settings->pmtud_probes[i] > NGTCP2_MAX_UDP_PAYLOAD_SIZE", __FILE__, 1341, __PRETTY_FUNCTION__); }));
    ((void)(sizeof(((settings->pmtud_probes[i] <= 65527) ? 1 : 0))), __c_stmt_expr({ if (settings->pmtud_probes[i] <= 65527) { } else __assert_fail("settings->pmtud_probes[i] <= NGTCP2_MAX_TX_UDP_PAYLOAD_SIZE", __FILE__, 1342, __PRETTY_FUNCTION__); }));
  }
  if (mem == ((void *)0)) {
    mem = ngtcp2_mem_default();
  }
  buflen = (sizeof(ngtcp2_conn));
  if (settings->qlog_write) {
    buflen = buflen_align(buflen);
    buflen += 4096;
  }
  if (settings->pmtud_probeslen) {
    buflen = buflen_align(buflen);
    buflen += (sizeof((settings->pmtud_probes[0]))) * settings->pmtud_probeslen;
  }
  if (settings->preferred_versionslen) {
    buflen = buflen_align(buflen);
    buflen += (sizeof((settings->preferred_versions[0]))) * settings->preferred_versionslen;
  }
  if (settings->available_versionslen) {
    buflen = buflen_align(buflen);
    buflen += (sizeof((settings->available_versions[0]))) * settings->available_versionslen;
  } else
    if (server) {
      if (settings->preferred_versionslen) {
        buflen = buflen_align(buflen);
        buflen += (sizeof((settings->preferred_versions[0]))) * settings->preferred_versionslen;
      }
    } else
      if (!ngtcp2_is_reserved_version(client_chosen_version)) {
        buflen = buflen_align(buflen);
        buflen += (sizeof((client_chosen_version)));
      }
  if (settings->log_write || settings->log_printf) {
    buflen = buflen_align(buflen);
    buflen += 1024;
  }
  buflen += 7U;
  buf = ngtcp2_mem_calloc(mem, 1, buflen);
  if (buf == ((void *)0)) {
    return -501;
  }
  *pconn = buf;
  buf = buf_advance(buf, (sizeof(ngtcp2_conn)));
  (*pconn)->server = server;
  ngtcp2_objalloc_frame_chain_init(&(*pconn)->frc_objalloc, 16, mem);
  ngtcp2_objalloc_rtb_entry_init(&(*pconn)->rtb_entry_objalloc, 16, mem);
  ngtcp2_objalloc_strm_init(&(*pconn)->strm_objalloc, 16, mem);
  ngtcp2_dcidtr_init(&(*pconn)->dcid.dtr);
  ngtcp2_gaptr_init(&(*pconn)->dcid.seqgap, mem);
  ngtcp2_ksl_init(&(*pconn)->scid.set, cid_less, ksl_cid_less_search, (sizeof(ngtcp2_cid)), mem);
  ngtcp2_pq_init(&(*pconn)->scid.used, retired_ts_less, mem);
  callbacks->rand((uint8_t *)&seed, (sizeof((seed))), &settings->rand_ctx);
  ngtcp2_map_init(&(*pconn)->strms, seed, mem);
  callbacks->rand((uint8_t *)&seed, (sizeof((seed))), &settings->rand_ctx);
  ngtcp2_pcg32_init(&(*pconn)->pcg, seed);
  ngtcp2_pq_init(&(*pconn)->tx.strmq, cycle_less, mem);
  ngtcp2_idtr_init(&(*pconn)->bidi.idtr, mem);
  ngtcp2_idtr_init(&(*pconn)->uni.idtr, mem);
  ngtcp2_static_ringbuf_path_challenge_init(&(*pconn)->rx.path_challenge);
  if (settings->log_write || settings->log_printf) {
    buf = buf_align(buf);
    logbuf = (char *)buf;
    buf = buf_advance(buf, 1024);
  } else {
    logbuf = ((void *)0);
  }
  ngtcp2_log_init(&(*pconn)->log, scid, settings->log_write, settings->log_printf, logbuf, settings->initial_ts, user_data);
  ngtcp2_qlog_init(&(*pconn)->qlog, settings->qlog_write, settings->initial_ts, user_data);
  if ((*pconn)->qlog.write) {
    buf = buf_align(buf);
    ngtcp2_buf_init(&(*pconn)->qlog.buf, buf, 4096);
    buf = buf_advance(buf, 4096);
  }
  (*pconn)->local.settings = *settings;
  if (settings->tokenlen) {
    if (settings->tokenlen > 512) {
      (*pconn)->local.settings.token = ((void *)0);
      (*pconn)->local.settings.tokenlen = 0;
    } else {
      tokenbuf = ngtcp2_mem_malloc(mem, settings->tokenlen);
      if (tokenbuf == ((void *)0)) {
        rv = -501;
        goto fail_token;
      }
      memcpy(tokenbuf, settings->token, settings->tokenlen);
      (*pconn)->local.settings.token = tokenbuf;
    }
  } else {
    (*pconn)->local.settings.token = ((void *)0);
  }
  if (settings->pmtud_probeslen) {
    (*pconn)->local.settings.pmtud_probes = buf_align(buf);
    buf = ngtcp2_cpymem((uint16_t *)(*pconn)->local.settings.pmtud_probes, settings->pmtud_probes, (sizeof((settings->pmtud_probes[0]))) * settings->pmtud_probeslen);
  }
  if (!(*pconn)->local.settings.original_version) {
    (*pconn)->local.settings.original_version = client_chosen_version;
  }
  ngtcp2_dcid_init(&(*pconn)->dcid.current, 0, dcid, ((void *)0));
  ngtcp2_dcid_set_path(&(*pconn)->dcid.current, path);
  ((void)(sizeof((((size_t)path->local.addrlen <= (sizeof(((*pconn)->hs_local_addr)))) ? 1 : 0))), __c_stmt_expr({ if ((size_t)path->local.addrlen <= (sizeof(((*pconn)->hs_local_addr)))) { } else __assert_fail("(size_t)path->local.addrlen <= sizeof((*pconn)->hs_local_addr)", __FILE__, 1481, __PRETTY_FUNCTION__); }));
  memcpy(&(*pconn)->hs_local_addr, path->local.addr, (size_t)path->local.addrlen);
  ((void)(sizeof((((size_t)path->remote.addrlen <= (sizeof(((*pconn)->hs_remote_addr)))) ? 1 : 0))), __c_stmt_expr({ if ((size_t)path->remote.addrlen <= (sizeof(((*pconn)->hs_remote_addr)))) { } else __assert_fail("(size_t)path->remote.addrlen <= sizeof((*pconn)->hs_remote_addr)", __FILE__, 1486, __PRETTY_FUNCTION__); }));
  memcpy(&(*pconn)->hs_remote_addr, path->remote.addr, (size_t)path->remote.addrlen);
  rv = ngtcp2_gaptr_push(&(*pconn)->dcid.seqgap, 0, 1);
  if (rv != 0) {
    goto fail_seqgap_push;
  }
  conn_reset_conn_stat(*pconn, &(*pconn)->cstat);
  (*pconn)->cstat.initial_rtt = settings->initial_rtt;
  ngtcp2_rst_init(&(*pconn)->rst);
  (*pconn)->cc_algo = settings->cc_algo;
  switch (settings->cc_algo) {
  case NGTCP2_CC_ALGO_RENO:
    ngtcp2_cc_reno_init(&(*pconn)->reno, &(*pconn)->log, &(*pconn)->cstat);
  break;
  case NGTCP2_CC_ALGO_CUBIC:
    ngtcp2_cc_cubic_init(&(*pconn)->cubic, &(*pconn)->log, &(*pconn)->cstat, &(*pconn)->rst);
  break;
  case NGTCP2_CC_ALGO_BBR:
    ngtcp2_cc_bbr_init(&(*pconn)->bbr, &(*pconn)->log, &(*pconn)->cstat, &(*pconn)->rst, settings->initial_ts, &(*pconn)->pcg);
  break;
  default:
    ngtcp2_unreachable_fail("ngtcp2_conn.c", 1519, __func__);
  }
  ngtcp2_static_ringbuf_path_history_init(&(*pconn)->path_history);
  ngtcp2_ratelim_init(&(*pconn)->glitch_rlim, settings->glitch_ratelim_burst, settings->glitch_ratelim_rate, settings->initial_ts);
  (*pconn)->callbacks = *callbacks;
  rv = pktns_new(&(*pconn)->in_pktns, NGTCP2_PKTNS_ID_INITIAL, &(*pconn)->rst, &(*pconn)->cc, settings->initial_pkt_num, &(*pconn)->log, &(*pconn)->qlog, &(*pconn)->rtb_entry_objalloc, &(*pconn)->frc_objalloc, mem);
  if (rv != 0) {
    goto fail_in_pktns_init;
  }
  rv = pktns_new(&(*pconn)->hs_pktns, NGTCP2_PKTNS_ID_HANDSHAKE, &(*pconn)->rst, &(*pconn)->cc, settings->initial_pkt_num, &(*pconn)->log, &(*pconn)->qlog, &(*pconn)->rtb_entry_objalloc, &(*pconn)->frc_objalloc, mem);
  if (rv != 0) {
    goto fail_hs_pktns_init;
  }
  pktns_init(&(*pconn)->pktns, NGTCP2_PKTNS_ID_APPLICATION, &(*pconn)->rst, &(*pconn)->cc, settings->initial_pkt_num, &(*pconn)->log, &(*pconn)->qlog, &(*pconn)->rtb_entry_objalloc, &(*pconn)->frc_objalloc, mem);
  conn_update_skip_pkt(*pconn, &(*pconn)->pktns);
  scident = ngtcp2_mem_malloc(mem, (sizeof((*scident))));
  if (scident == ((void *)0)) {
    rv = -501;
    goto fail_scident;
  }
  ngtcp2_scid_init(scident, 0, scid);
  rv = ngtcp2_ksl_insert(&(*pconn)->scid.set, ((void *)0), &scident->cid, scident);
  if (rv != 0) {
    goto fail_scid_set_insert;
  }
  scident = ((void *)0);
  if (settings->preferred_versionslen) {
    if (!server && !ngtcp2_is_reserved_version(client_chosen_version)) {
      for (i = 0; i < settings->preferred_versionslen; ++i) {
        if (settings->preferred_versions[i] == client_chosen_version) {
          break;
        }
      }
      ((void)(sizeof(((i < settings->preferred_versionslen) ? 1 : 0))), __c_stmt_expr({ if (i < settings->preferred_versionslen) { } else __assert_fail("i < settings->preferred_versionslen", __FILE__, 1577, __PRETTY_FUNCTION__); }));
    }
    preferred_versions = buf_align(buf);
    buf = buf_advance(preferred_versions, (sizeof((preferred_versions[0]))) * settings->preferred_versionslen);
    for (i = 0; i < settings->preferred_versionslen; ++i) {
      ((void)(sizeof(((ngtcp2_is_supported_version(settings->preferred_versions[i])) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_is_supported_version(settings->preferred_versions[i])) { } else __assert_fail("ngtcp2_is_supported_version(settings->preferred_versions[i])", __FILE__, 1585, __PRETTY_FUNCTION__); }));
      preferred_versions[i] = settings->preferred_versions[i];
    }
    (*pconn)->vneg.preferred_versions = preferred_versions;
    (*pconn)->vneg.preferred_versionslen = settings->preferred_versionslen;
  }
  (*pconn)->local.settings.preferred_versions = ((void *)0);
  (*pconn)->local.settings.preferred_versionslen = 0;
  if (settings->available_versionslen) {
    if (!server && !ngtcp2_is_reserved_version(client_chosen_version)) {
      for (i = 0; i < settings->available_versionslen; ++i) {
        if (settings->available_versions[i] == client_chosen_version) {
          break;
        }
      }
      ((void)(sizeof(((i < settings->available_versionslen) ? 1 : 0))), __c_stmt_expr({ if (i < settings->available_versionslen) { } else __assert_fail("i < settings->available_versionslen", __FILE__, 1605, __PRETTY_FUNCTION__); }));
    }
    for (i = 0; i < settings->available_versionslen; ++i) {
      ((void)(sizeof(((ngtcp2_is_reserved_version(settings->available_versions[i]) || ngtcp2_is_supported_version(settings->available_versions[i])) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_is_reserved_version(settings->available_versions[i]) || ngtcp2_is_supported_version(settings->available_versions[i])) { } else __assert_fail("ngtcp2_is_reserved_version(settings->available_versions[i]) || ngtcp2_is_supported_version(settings->available_versions[i])", __FILE__, 1610, __PRETTY_FUNCTION__); }));
    }
    (*pconn)->vneg.available_versions = buf_align(buf);
    (*pconn)->vneg.available_versionslen = (sizeof(uint32_t)) * settings->available_versionslen;
    buf = available_versions_init((*pconn)->vneg.available_versions, settings->available_versions, settings->available_versionslen);
  } else
    if (server) {
      if (settings->preferred_versionslen) {
        (*pconn)->vneg.available_versions = buf_align(buf);
        (*pconn)->vneg.available_versionslen = (sizeof(uint32_t)) * settings->preferred_versionslen;
        buf = available_versions_init((*pconn)->vneg.available_versions, settings->preferred_versions, settings->preferred_versionslen);
      } else {
        (*pconn)->vneg.available_versions = server_default_available_versions;
        (*pconn)->vneg.available_versionslen = (sizeof((server_default_available_versions)));
      }
    } else
      if (!ngtcp2_is_reserved_version(client_chosen_version)) {
        (*pconn)->vneg.available_versions = buf_align(buf);
        (*pconn)->vneg.available_versionslen = (sizeof(uint32_t));
        buf = available_versions_init((*pconn)->vneg.available_versions, &client_chosen_version, 1);
      }
  (*pconn)->local.settings.available_versions = ((void *)0);
  (*pconn)->local.settings.available_versionslen = 0;
  (*pconn)->client_chosen_version = client_chosen_version;
  conn_set_local_transport_params(*pconn, params);
  callbacks->rand(&fixed_bit_byte, 1, &settings->rand_ctx);
  if (fixed_bit_byte & 1) {
    (*pconn)->flags |= 1024U;
  }
  (*pconn)->keep_alive.last_ts = (18446744073709551615UL);
  (*pconn)->keep_alive.timeout = (18446744073709551615UL);
  (*pconn)->oscid = *scid;
  (*pconn)->mem = mem;
  (*pconn)->user_data = user_data;
  (*pconn)->idle_ts = settings->initial_ts;
  (*pconn)->handshake_confirmed_ts = (18446744073709551615UL);
  (*pconn)->crypto.key_update.confirmed_ts = (18446744073709551615UL);
  (*pconn)->tx.last_max_data_ts = (18446744073709551615UL);
  (*pconn)->tx.pacing.next_ts = (18446744073709551615UL);
  (*pconn)->tx.last_blocked_offset = (18446744073709551615UL);
  (*pconn)->early.discard_started_ts = (18446744073709551615UL);
  conn_reset_ecn_validation_state(*pconn);
  ngtcp2_qlog_start(&(*pconn)->qlog, server ? ((*pconn)->local.transport_params.retry_scid_present ? &(*pconn)->local.transport_params.retry_scid : &(*pconn)->local.transport_params.original_dcid) : dcid, server);
  return 0;
  fail_scid_set_insert:
  ngtcp2_mem_free(mem, scident);
  fail_scident:
  pktns_del((*pconn)->hs_pktns, mem);
  fail_hs_pktns_init:
  pktns_del((*pconn)->in_pktns, mem);
  fail_in_pktns_init:
  ngtcp2_gaptr_free(&(*pconn)->dcid.seqgap);
  fail_seqgap_push:
  ngtcp2_mem_free(mem, (uint8_t *)(*pconn)->local.settings.token);
  fail_token:
  ngtcp2_mem_free(mem, *pconn);
  *pconn = ((void *)0);
  return rv;
}

c_fn int ngtcp2_conn_client_new_versioned(ngtcp2_conn * * pconn, const ngtcp2_cid * dcid, const ngtcp2_cid * scid, const ngtcp2_path * path, uint32_t client_chosen_version, int callbacks_version, const ngtcp2_callbacks * callbacks, int settings_version, const ngtcp2_settings * settings, int transport_params_version, const ngtcp2_transport_params * params, const ngtcp2_mem * mem, void * user_data) {
  int rv;
  rv = conn_new(pconn, dcid, scid, path, client_chosen_version, callbacks_version, callbacks, settings_version, settings, transport_params_version, params, mem, user_data, 0);
  if (rv != 0) {
    return rv;
  }
  (*pconn)->rcid = *dcid;
  (*pconn)->state = NGTCP2_CS_CLIENT_INITIAL;
  (*pconn)->tx.bidi.next_stream_id = 0;
  (*pconn)->tx.uni.next_stream_id = 2;
  (*pconn)->flags |= 262144U;
  rv = ngtcp2_conn_commit_local_transport_params(*pconn);
  if (rv != 0) {
    ngtcp2_conn_del(*pconn);
    *pconn = ((void *)0);
    return rv;
  }
  return 0;
}

c_fn int ngtcp2_conn_server_new_versioned(ngtcp2_conn * * pconn, const ngtcp2_cid * dcid, const ngtcp2_cid * scid, const ngtcp2_path * path, uint32_t client_chosen_version, int callbacks_version, const ngtcp2_callbacks * callbacks, int settings_version, const ngtcp2_settings * settings, int transport_params_version, const ngtcp2_transport_params * params, const ngtcp2_mem * mem, void * user_data) {
  int rv;
  rv = conn_new(pconn, dcid, scid, path, client_chosen_version, callbacks_version, callbacks, settings_version, settings, transport_params_version, params, mem, user_data, 1);
  if (rv != 0) {
    return rv;
  }
  (*pconn)->state = NGTCP2_CS_SERVER_INITIAL;
  (*pconn)->tx.bidi.next_stream_id = 1;
  (*pconn)->tx.uni.next_stream_id = 3;
  if ((*pconn)->local.settings.tokenlen) {
    (*pconn)->dcid.current.flags |= 1U;
  }
  return 0;
}

c_fn static uint64_t conn_fc_credits(const ngtcp2_conn * conn, const ngtcp2_strm * strm) {
  return ngtcp2_min_unsigned_long_int((strm->tx.max_offset - strm->tx.offset), (conn->tx.max_offset - conn->tx.offset));
}

c_fn static uint64_t conn_enforce_flow_control(const ngtcp2_conn * conn, const ngtcp2_strm * strm, uint64_t len) {
  uint64_t fc_credits = conn_fc_credits(conn, strm);
  return ngtcp2_min_unsigned_long_int((len), (fc_credits));
}

c_fn static int delete_strms_each(void * data, void * ptr) {
  ngtcp2_conn * conn = ptr;
  ngtcp2_strm * s = data;
  ngtcp2_strm_free(s);
  ngtcp2_objalloc_strm_release(&conn->strm_objalloc, s);
  return 0;
}

c_fn static void conn_vneg_crypto_free(ngtcp2_conn * conn) {
  if (conn->vneg.rx.ckm) {
    conn_call_delete_crypto_aead_ctx(conn, &conn->vneg.rx.ckm->aead_ctx);
  }
  conn_call_delete_crypto_cipher_ctx(conn, &conn->vneg.rx.hp_ctx);
  if (conn->vneg.tx.ckm) {
    conn_call_delete_crypto_aead_ctx(conn, &conn->vneg.tx.ckm->aead_ctx);
  }
  conn_call_delete_crypto_cipher_ctx(conn, &conn->vneg.tx.hp_ctx);
  ngtcp2_crypto_km_del(conn->vneg.rx.ckm, conn->mem);
  ngtcp2_crypto_km_del(conn->vneg.tx.ckm, conn->mem);
}

c_fn void ngtcp2_conn_del(ngtcp2_conn * conn) {
  if (conn == ((void *)0)) {
    return;
  }
  ngtcp2_qlog_end(&conn->qlog);
  if (conn->early.ckm) {
    conn_call_delete_crypto_aead_ctx(conn, &conn->early.ckm->aead_ctx);
  }
  conn_call_delete_crypto_cipher_ctx(conn, &conn->early.hp_ctx);
  if (conn->crypto.key_update.old_rx_ckm) {
    conn_call_delete_crypto_aead_ctx(conn, &conn->crypto.key_update.old_rx_ckm->aead_ctx);
  }
  if (conn->crypto.key_update.new_rx_ckm) {
    conn_call_delete_crypto_aead_ctx(conn, &conn->crypto.key_update.new_rx_ckm->aead_ctx);
  }
  if (conn->crypto.key_update.new_tx_ckm) {
    conn_call_delete_crypto_aead_ctx(conn, &conn->crypto.key_update.new_tx_ckm->aead_ctx);
  }
  if (conn->pktns.crypto.rx.ckm) {
    conn_call_delete_crypto_aead_ctx(conn, &conn->pktns.crypto.rx.ckm->aead_ctx);
  }
  conn_call_delete_crypto_cipher_ctx(conn, &conn->pktns.crypto.rx.hp_ctx);
  if (conn->pktns.crypto.tx.ckm) {
    conn_call_delete_crypto_aead_ctx(conn, &conn->pktns.crypto.tx.ckm->aead_ctx);
  }
  conn_call_delete_crypto_cipher_ctx(conn, &conn->pktns.crypto.tx.hp_ctx);
  if (conn->hs_pktns) {
    if (conn->hs_pktns->crypto.rx.ckm) {
      conn_call_delete_crypto_aead_ctx(conn, &conn->hs_pktns->crypto.rx.ckm->aead_ctx);
    }
    conn_call_delete_crypto_cipher_ctx(conn, &conn->hs_pktns->crypto.rx.hp_ctx);
    if (conn->hs_pktns->crypto.tx.ckm) {
      conn_call_delete_crypto_aead_ctx(conn, &conn->hs_pktns->crypto.tx.ckm->aead_ctx);
    }
    conn_call_delete_crypto_cipher_ctx(conn, &conn->hs_pktns->crypto.tx.hp_ctx);
  }
  if (conn->in_pktns) {
    if (conn->in_pktns->crypto.rx.ckm) {
      conn_call_delete_crypto_aead_ctx(conn, &conn->in_pktns->crypto.rx.ckm->aead_ctx);
    }
    conn_call_delete_crypto_cipher_ctx(conn, &conn->in_pktns->crypto.rx.hp_ctx);
    if (conn->in_pktns->crypto.tx.ckm) {
      conn_call_delete_crypto_aead_ctx(conn, &conn->in_pktns->crypto.tx.ckm->aead_ctx);
    }
    conn_call_delete_crypto_cipher_ctx(conn, &conn->in_pktns->crypto.tx.hp_ctx);
  }
  conn_call_delete_crypto_aead_ctx(conn, &conn->crypto.retry_aead_ctx);
  ngtcp2_transport_params_del(conn->remote.transport_params, conn->mem);
  ngtcp2_transport_params_del(conn->remote.pending_transport_params, conn->mem);
  conn_vneg_crypto_free(conn);
  ngtcp2_mem_free(conn->mem, conn->crypto.decrypt_buf.base);
  ngtcp2_mem_free(conn->mem, conn->crypto.decrypt_hp_buf.base);
  ngtcp2_mem_free(conn->mem, (uint8_t *)conn->local.settings.token);
  ngtcp2_crypto_km_del(conn->crypto.key_update.old_rx_ckm, conn->mem);
  ngtcp2_crypto_km_del(conn->crypto.key_update.new_rx_ckm, conn->mem);
  ngtcp2_crypto_km_del(conn->crypto.key_update.new_tx_ckm, conn->mem);
  ngtcp2_crypto_km_del(conn->early.ckm, conn->mem);
  pktns_free(&conn->pktns, conn->mem);
  pktns_del(conn->hs_pktns, conn->mem);
  pktns_del(conn->in_pktns, conn->mem);
  ngtcp2_pmtud_del(conn->pmtud);
  ngtcp2_pv_del(conn->pv);
  ngtcp2_mem_free(conn->mem, (uint8_t *)conn->rx.ccerr.reason);
  ngtcp2_idtr_free(&conn->uni.idtr);
  ngtcp2_idtr_free(&conn->bidi.idtr);
  ngtcp2_pq_free(&conn->tx.strmq);
  ngtcp2_map_each(&conn->strms, delete_strms_each, (void *)conn);
  ngtcp2_map_free(&conn->strms);
  ngtcp2_pq_free(&conn->scid.used);
  delete_scid(&conn->scid.set, conn->mem);
  ngtcp2_ksl_free(&conn->scid.set);
  ngtcp2_gaptr_free(&conn->dcid.seqgap);
  ngtcp2_objalloc_free(&conn->strm_objalloc);
  ngtcp2_objalloc_free(&conn->rtb_entry_objalloc);
  ngtcp2_objalloc_free(&conn->frc_objalloc);
  ngtcp2_mem_free(conn->mem, conn);
}

c_fn static ngtcp2_duration conn_compute_ack_delay(const ngtcp2_conn * conn) {
  return ngtcp2_min_unsigned_long_int((conn->local.transport_params.max_ack_delay), (ngtcp2_max_unsigned_long_int((conn->cstat.smoothed_rtt / 8), (((ngtcp2_duration)1ULL)))));
}

c_fn static int conn_ppe_write_frame_hd_log(ngtcp2_conn * conn, ngtcp2_ppe * ppe, int * hd_logged, const ngtcp2_pkt_hd * hd, ngtcp2_frame * fr) {
  int rv;
  rv = ngtcp2_ppe_encode_frame(ppe, fr);
  if (rv != 0) {
    ((void)(sizeof(((-202 == rv) ? 1 : 0))), __c_stmt_expr({ if (-202 == rv) { } else __assert_fail("NGTCP2_ERR_NOBUF == rv", __FILE__, 1941, __PRETTY_FUNCTION__); }));
    return rv;
  }
  if (hd_logged && !*hd_logged) {
    *hd_logged = 1;
    ngtcp2_log_tx_pkt_hd(&conn->log, hd);
    ngtcp2_qlog_pkt_sent_start(&conn->qlog);
  }
  ngtcp2_log_tx_fr(&conn->log, hd, fr);
  ngtcp2_qlog_write_frame(&conn->qlog, fr);
  return 0;
}

c_fn static int conn_ppe_write_frame(ngtcp2_conn * conn, ngtcp2_ppe * ppe, const ngtcp2_pkt_hd * hd, ngtcp2_frame * fr) {
  return conn_ppe_write_frame_hd_log(conn, ppe, ((void *)0), hd, fr);
}

c_fn static int conn_on_pkt_sent(ngtcp2_conn * conn, ngtcp2_pktns * pktns, ngtcp2_rtb_entry * ent) {
  ngtcp2_rtb * rtb = &pktns->rtb;
  ngtcp2_cc_pkt cc_pkt;
  int rv;
  if ((ent->flags & 4U) && conn->cc.on_pkt_sent) {
    conn->cc.on_pkt_sent(&conn->cc, &conn->cstat, ngtcp2_cc_pkt_init(&cc_pkt, ent->hd.pkt_num, ent->pktlen, pktns->id, ent->ts, 0, 0, 0));
  }
  rv = ngtcp2_rtb_add(rtb, ent, &conn->cstat, conn_has_retained_lost_pkts(conn));
  if (rv != 0) {
    return rv;
  }
  if (ent->flags & 4U) {
    conn->cstat.last_tx_pkt_ts[pktns->id] = ent->ts;
  }
  ngtcp2_conn_set_loss_detection_timer(conn, ent->ts);
  return 0;
}

c_fn static size_t pktns_select_pkt_numlen(const ngtcp2_pktns * pktns) {
  int64_t pkt_num = pktns->tx.last_pkt_num + 1;
  const ngtcp2_rtb * rtb = &pktns->rtb;
  int64_t n = pkt_num - rtb->largest_acked_tx_pkt_num;
  if (((int64_t)((1LL << 62) - 1)) / 2 < n) {
    return 4;
  }
  n = n * 2 - 1;
  if (n > 16777215) {
    return 4;
  }
  if (n > 65535) {
    return 3;
  }
  if (n > 255) {
    return 2;
  }
  return 1;
}

c_fn static int conn_cwnd_is_zero(const ngtcp2_conn * conn) {
  uint64_t bytes_in_flight = conn->cstat.bytes_in_flight;
  uint64_t cwnd = conn->cstat.cwnd;
  if (bytes_in_flight >= cwnd) {
    do {
      if ((!(&conn->log)->log_write && !(&conn->log)->log_printf) || !((&conn->log)->events & (NGTCP2_LOG_EVENT_LDC))) {
        break;
      }
      do {
        size_t log_nwrite;
        do {
          char * fmt_destp = (char *)(((&conn->log))->buf);
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
          (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((&conn->log))), 8))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((&conn->log)))->scid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_LDC))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("cwnd limited bytes_in_flight=")));
          (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((bytes_in_flight)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" cwnd=")));
          (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((cwnd)));
          *fmt_destp = '\x00';
          *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((&conn->log))->buf));
        } while (0);
        if (((&conn->log))->log_write) {
          ((&conn->log))->log_write(((&conn->log))->user_data, ((&conn->log))->buf, log_nwrite);
        } else {
          ((&conn->log))->log_printf(((&conn->log))->user_data, "%s", ((&conn->log))->buf);
        }
      } while (0);
    } while (0);
  }
  return bytes_in_flight >= cwnd;
}

c_fn static uint64_t conn_retry_early_payloadlen(ngtcp2_conn * conn) {
  ngtcp2_frame_chain * frc;
  ngtcp2_strm * strm;
  uint64_t len;
  if (conn->flags & 32U) {
    return 0;
  }
  if (ngtcp2_pq_empty(&conn->tx.strmq)) {
    return 0;
  }
  strm = ngtcp2_conn_tx_strmq_top(conn);
  if (ngtcp2_strm_streamfrq_empty(strm)) {
    return (1 + 8 + 8 + 8);
  }
  frc = ngtcp2_strm_streamfrq_top(strm);
  len = ngtcp2_vec_len(frc->fr.stream.data, frc->fr.stream.datacnt) + (1 + 8 + 8 + 8);
  return ngtcp2_min_unsigned_long_int((len), (128));
}

c_fn static int conn_verify_dcid(ngtcp2_conn * conn, uint64_t * pseq, const ngtcp2_pkt_hd * hd) {
  ngtcp2_ksl_it it;
  ngtcp2_scid * scid;
  int rv;
  it = ngtcp2_ksl_lower_bound(&conn->scid.set, &hd->dcid);
  if (ngtcp2_ksl_it_end(&it)) {
    return -201;
  }
  scid = ngtcp2_ksl_it_get(&it);
  if (!ngtcp2_cid_eq(&scid->cid, &hd->dcid)) {
    return -201;
  }
  if (!(scid->flags & 1U)) {
    scid->flags |= 1U;
    if (scid->pe.index == (18446744073709551615UL)) {
      rv = ngtcp2_pq_push(&conn->scid.used, &scid->pe);
      if (rv != 0) {
        return rv;
      }
    }
  }
  if (pseq) {
    *pseq = scid->seq;
  }
  return 0;
}

c_fn static int conn_can_send_next_pkt(const ngtcp2_conn * conn, size_t left, uint64_t min_payloadlen) {
  return left >= (1 + 4 + 1 + 1 + 1 + 1) + conn->dcid.current.cid.datalen + conn->oscid.datalen + 4 - 1 + min_payloadlen + 16;
}

c_fn static int conn_should_pad_pkt(const ngtcp2_conn * conn, uint8_t type, size_t left, uint64_t write_datalen, int ack_eliciting, int require_padding) {
  uint64_t min_payloadlen;
  if (type == NGTCP2_PKT_INITIAL) {
    if (conn->server) {
      if (!ack_eliciting) {
        return 0;
      }
      if ((conn->hs_pktns->crypto.tx.ckm && (conn->hs_pktns->rtb.probe_pkt_left || !ngtcp2_strm_streamfrq_empty(&conn->hs_pktns->crypto.strm) || !ngtcp2_acktr_empty(&conn->hs_pktns->acktr))) || conn->pktns.crypto.tx.ckm) {
        min_payloadlen = 128;
      } else {
        return 1;
      }
    } else {
      if (conn->hs_pktns->crypto.tx.ckm && (conn->hs_pktns->rtb.probe_pkt_left || !ngtcp2_strm_streamfrq_empty(&conn->hs_pktns->crypto.strm) || !ngtcp2_acktr_empty(&conn->hs_pktns->acktr))) {
        min_payloadlen = 128;
      } else
        if (conn->early.ckm && write_datalen > 0) {
          min_payloadlen = ngtcp2_max_unsigned_long_int((write_datalen), (128));
        } else {
          return 1;
        }
    }
    return !conn_can_send_next_pkt(conn, left, min_payloadlen);
  }
  ((void)(sizeof(((type == NGTCP2_PKT_HANDSHAKE) ? 1 : 0))), __c_stmt_expr({ if (type == NGTCP2_PKT_HANDSHAKE) { } else __assert_fail("type == NGTCP2_PKT_HANDSHAKE", __FILE__, 2207, __PRETTY_FUNCTION__); }));
  if (!require_padding) {
    return conn->pktns.crypto.tx.ckm && !conn_can_send_next_pkt(conn, left, 128);
  }
  if (!conn->pktns.crypto.tx.ckm) {
    return 1;
  }
  if (conn_cwnd_is_zero(conn) && conn->pktns.rtb.probe_pkt_left == 0) {
    return 1;
  }
  return !conn_can_send_next_pkt(conn, left, 128);
}

c_fn static void conn_restart_timer_on_write(ngtcp2_conn * conn, ngtcp2_tstamp ts) {
  conn->idle_ts = ts;
  conn->flags &= (uint32_t)~8192U;
}

c_fn static void conn_restart_timer_on_read(ngtcp2_conn * conn, ngtcp2_tstamp ts) {
  conn->idle_ts = ts;
  conn->flags |= 8192U;
}

c_fn static int conn_keep_alive_enabled(const ngtcp2_conn * conn) {
  return conn->keep_alive.last_ts != (18446744073709551615UL) && conn->keep_alive.timeout != (18446744073709551615UL);
}

c_fn static int conn_keep_alive_expired(const ngtcp2_conn * conn, ngtcp2_tstamp ts) {
  return ngtcp2_tstamp_elapsed(conn->keep_alive.last_ts, conn->keep_alive.timeout, ts);
}

c_fn static ngtcp2_tstamp conn_keep_alive_expiry(const ngtcp2_conn * conn) {
  if ((conn->flags & 64U) || !(conn->flags & 256U) || !conn_keep_alive_enabled(conn) || conn->keep_alive.last_ts >= (18446744073709551615UL) - conn->keep_alive.timeout) {
    return (18446744073709551615UL);
  }
  return conn->keep_alive.last_ts + conn->keep_alive.timeout;
}

c_fn static void conn_cancel_expired_keep_alive_timer(ngtcp2_conn * conn, ngtcp2_tstamp ts) {
  if (!(conn->flags & 64U) && conn_keep_alive_expired(conn, ts)) {
    conn->flags |= 64U;
  }
}

c_fn static void conn_update_keep_alive_last_ts(ngtcp2_conn * conn, ngtcp2_tstamp ts) {
  conn->keep_alive.last_ts = ts;
  conn->flags &= (uint32_t)~64U;
}

c_fn void ngtcp2_conn_set_keep_alive_timeout(ngtcp2_conn * conn, ngtcp2_duration timeout)
  requires struct_writable(conn, lean("ngtcp2_conn"));
  modifies conn;
  ensures true;
{
  if (timeout == 0) {
    timeout = (18446744073709551615UL);
  }
  conn->keep_alive.timeout = timeout;
}

c_fn static void conn_cancel_expired_pkt_tx_timer(ngtcp2_conn * conn, ngtcp2_tstamp ts) {
  if (conn->tx.pacing.next_ts == (18446744073709551615UL)) {
    return;
  }
  if (conn->tx.pacing.next_ts > ts) {
    return;
  }
  if (ts > conn->tx.pacing.next_ts) {
    conn->tx.pacing.compensation += ts - conn->tx.pacing.next_ts;
  }
  conn->tx.pacing.next_ts = (18446744073709551615UL);
}

c_fn static int conn_pacing_pkt_tx_allowed(ngtcp2_conn * conn, ngtcp2_tstamp ts) {
  if (conn->tx.pacing.next_ts == (18446744073709551615UL)) {
    return 1;
  }
  if (conn->tx.pacing.next_ts > ts) {
    return 0;
  }
  conn->tx.pacing.compensation += ts - conn->tx.pacing.next_ts;
  conn->tx.pacing.next_ts = (18446744073709551615UL);
  return 1;
}

c_fn static uint8_t conn_pkt_flags(const ngtcp2_conn * conn) {
  if (conn->remote.transport_params && conn->remote.transport_params->grease_quic_bit && (conn->flags & 1024U)) {
    return 2U;
  }
  return 0U;
}

c_fn static uint8_t conn_pkt_flags_long(const ngtcp2_conn * conn) {
  return 1U | conn_pkt_flags(conn);
}

c_fn static uint8_t conn_pkt_flags_short(const ngtcp2_conn * conn) {
  return (uint8_t)(conn_pkt_flags(conn) | ((conn->pktns.crypto.tx.ckm->flags & 1U) ? 4U : 0U));
}

c_fn static int conn_cut_crypto_frame(ngtcp2_conn * conn, ngtcp2_frame_chain * frc, ngtcp2_strm * crypto_strm, const ngtcp2_vec * removed_data) {
  ngtcp2_vec * data = frc->fr.stream.data;
  size_t datacnt = frc->fr.stream.datacnt;
  size_t ndatacnt;
  ngtcp2_frame_chain * right_frc = ((void *)0);
  ngtcp2_frame_chain * removed_frc;
  size_t offset;
  int rv;
  ((void)(sizeof(((datacnt) ? 1 : 0))), __c_stmt_expr({ if (datacnt) { } else __assert_fail("datacnt", __FILE__, 2382, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((data[0].base < removed_data->base) ? 1 : 0))), __c_stmt_expr({ if (data[0].base < removed_data->base) { } else __assert_fail("data[0].base < removed_data->base", __FILE__, 2383, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((ngtcp2_vec_end(removed_data) <= ngtcp2_vec_end(&data[0])) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_vec_end(removed_data) <= ngtcp2_vec_end(&data[0])) { } else __assert_fail("ngtcp2_vec_end(removed_data) <= ngtcp2_vec_end(&data[0])", __FILE__, 2384, __PRETTY_FUNCTION__); }));
  offset = (size_t)(removed_data->base - data->base);
  rv = ngtcp2_frame_chain_stream_datacnt_objalloc_new(&removed_frc, 1, &conn->frc_objalloc, conn->mem);
  if (rv != 0) {
    return rv;
  }
  if (ngtcp2_vec_end(removed_data) == ngtcp2_vec_end(&data[0])) {
    if (datacnt == 1) {
      removed_frc->flags |= frc->flags & 2U;
    }
  } else {
    removed_frc->flags |= 2U;
  }
  removed_frc->fr.stream.type = 6U;
  removed_frc->fr.stream.flags = 0;
  removed_frc->fr.stream.fin = 0;
  removed_frc->fr.stream.stream_id = 0;
  removed_frc->fr.stream.offset = frc->fr.stream.offset + offset;
  removed_frc->fr.stream.datacnt = 1;
  removed_frc->fr.stream.data[0] = (ngtcp2_vec){ data->base + offset, removed_data->len };
  rv = ngtcp2_strm_streamfrq_push(crypto_strm, removed_frc);
  if (rv != 0) {
    ngtcp2_frame_chain_objalloc_del(removed_frc, &conn->frc_objalloc, conn->mem);
    return rv;
  }
  if (data[0].len == offset + removed_data->len) {
    ndatacnt = datacnt - 1;
  } else {
    ndatacnt = datacnt;
  }
  if (ndatacnt) {
    rv = ngtcp2_frame_chain_stream_datacnt_objalloc_new(&right_frc, ndatacnt, &conn->frc_objalloc, conn->mem);
    if (rv != 0) {
      return rv;
    }
    right_frc->flags |= frc->flags & 2U;
    right_frc->fr.stream.type = 6U;
    right_frc->fr.stream.flags = 0;
    right_frc->fr.stream.fin = 0;
    right_frc->fr.stream.stream_id = 0;
    right_frc->fr.stream.offset = removed_frc->fr.stream.offset + removed_frc->fr.stream.data->len;
    right_frc->fr.stream.datacnt = 0;
    ngtcp2_vec_split(right_frc->fr.stream.data, &right_frc->fr.stream.datacnt, data, &datacnt, ((void *)0), offset + removed_data->len, ndatacnt);
    ((void)(sizeof(((ndatacnt == right_frc->fr.stream.datacnt) ? 1 : 0))), __c_stmt_expr({ if (ndatacnt == right_frc->fr.stream.datacnt) { } else __assert_fail("ndatacnt == right_frc->fr.stream.datacnt", __FILE__, 2447, __PRETTY_FUNCTION__); }));
    ((void)(sizeof(((1 == datacnt) ? 1 : 0))), __c_stmt_expr({ if (1 == datacnt) { } else __assert_fail("1 == datacnt", __FILE__, 2448, __PRETTY_FUNCTION__); }));
  }
  frc->flags |= 2U;
  frc->fr.stream.datacnt = 1;
  frc->fr.stream.data[0].len = offset;
  frc->next = right_frc;
  return 0;
}

c_fn static ngtcp2_ssize conn_crumble_initial_crypto(ngtcp2_conn * conn, ngtcp2_frame_chain * * pfrc, ngtcp2_vec * data, uint64_t * offsets, ngtcp2_strm * crypto_strm, size_t left, uint64_t crypto_offset) {
  ngtcp2_vec server_name;
  ngtcp2_vec removed_data;
  size_t max_add_frames = 10;
  size_t single_crypto_overhead = 1 + ngtcp2_put_uvarintlen(crypto_offset + left - 1) + ngtcp2_put_uvarintlen(left);
  size_t total_crypto_overhead = single_crypto_overhead * max_add_frames;
  size_t datacnt;
  size_t i;
  int rv;
  if (left <= total_crypto_overhead) {
    return 0;
  }
  left -= total_crypto_overhead;
  left = ngtcp2_pkt_crypto_max_datalen(crypto_offset, left, left);
  if (left == (size_t)-1) {
    return 0;
  }
  rv = ngtcp2_strm_streamfrq_pop(crypto_strm, pfrc, left);
  if (rv != 0) {
    ((void)(sizeof(((ngtcp2_err_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal(rv)) { } else __assert_fail("ngtcp2_err_is_fatal(rv)", __FILE__, 2512, __PRETTY_FUNCTION__); }));
    return rv;
  }
  if (*pfrc == ((void *)0)) {
    return 0;
  }
  if ((*pfrc)->fr.stream.datacnt > max_add_frames) {
    conn->flags &= ~262144U;
    return 0;
  }
  ((void)(sizeof(((crypto_offset == (*pfrc)->fr.stream.offset) ? 1 : 0))), __c_stmt_expr({ if (crypto_offset == (*pfrc)->fr.stream.offset) { } else __assert_fail("crypto_offset == (*pfrc)->fr.stream.offset", __FILE__, 2526, __PRETTY_FUNCTION__); }));
  ngtcp2_vec_copy(data, (*pfrc)->fr.stream.data, (*pfrc)->fr.stream.datacnt);
  datacnt = (*pfrc)->fr.stream.datacnt;
  offsets[0] = (*pfrc)->fr.stream.offset;
  for (i = 1; i < datacnt; ++i) {
    offsets[i] = offsets[i - 1] + data[i - 1].len;
  }
  if (datacnt < 256 && ngtcp2_pkt_find_server_name(&server_name, data) && server_name.len > 1) {
    if (ngtcp2_strm_streamfrq_empty(crypto_strm) || ngtcp2_strm_streamfrq_unacked_offset(crypto_strm) == (uint64_t)-1) {
      datacnt = ngtcp2_pkt_split_vec_at(data, datacnt, offsets, (size_t)(server_name.base - data[0].base) + server_name.len / 2);
    } else {
      datacnt = ngtcp2_pkt_remove_vec_partial(&removed_data, data, datacnt, offsets, &conn->pcg, &server_name);
      rv = conn_cut_crypto_frame(conn, *pfrc, crypto_strm, &removed_data);
      if (rv != 0) {
        ngtcp2_frame_chain_objalloc_del(*pfrc, &conn->frc_objalloc, conn->mem);
        return rv;
      }
      total_crypto_overhead += removed_data.len;
    }
  }
  if (datacnt < max_add_frames + 1) {
    max_add_frames -= datacnt - 1;
    datacnt = ngtcp2_pkt_split_vec_rand(data, datacnt, offsets, &conn->pcg, max_add_frames);
  }
  for (i = 1; i < datacnt; ++i) {
    total_crypto_overhead -= 1 + ngtcp2_put_uvarintlen(offsets[i]) + ngtcp2_put_uvarintlen(data[i].len);
  }
  datacnt = ngtcp2_pkt_append_ping_and_padding(data, datacnt, &conn->pcg, total_crypto_overhead);
  ngtcp2_pkt_permutate_vec(data, datacnt, offsets, &conn->pcg);
  return (ngtcp2_ssize)datacnt;
}

c_fn static size_t conn_dgram_padding(const ngtcp2_conn * conn, ngtcp2_ppe * ppe) {
  if (conn->local.settings.no_tx_udp_payload_size_shaping) {
    return ngtcp2_ppe_dgram_padding_size(ppe, conn->local.settings.max_tx_udp_payload_size);
  }
  return ngtcp2_ppe_dgram_padding(ppe);
}

c_proto static size_t conn_min_pktlen(const ngtcp2_conn * conn);

c_fn static ngtcp2_ssize conn_write_handshake_pkt(ngtcp2_conn * conn, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, size_t dgram_offset, uint8_t type, uint8_t flags, uint64_t write_datalen, ngtcp2_tstamp ts) {
  int rv;
  ngtcp2_ppe ppe;
  ngtcp2_pkt_hd hd;
  ngtcp2_frame_chain * frq = ((void *)0);
  ngtcp2_frame_chain * * pfrc = &frq;
  ngtcp2_frame_chain * nfrc;
  ngtcp2_ack_range ack_ranges[32];
  ngtcp2_frame lfr;
  ngtcp2_ssize spktlen;
  ngtcp2_crypto_cc cc;
  ngtcp2_rtb_entry * rtbent;
  ngtcp2_pktns * pktns;
  size_t left;
  uint16_t rtb_entry_flags = 0U;
  int require_padding = (flags & 1U) != 0;
  int pkt_empty = 1;
  int min_padded = 0;
  int padded = 0;
  int hd_logged = 0;
  uint64_t crypto_offset;
  ngtcp2_ssize num_reclaimed;
  uint32_t version;
  switch (type) {
  case NGTCP2_PKT_INITIAL:
    if (!conn->in_pktns) {
      return 0;
    }
  ((void)(sizeof(((conn->in_pktns->crypto.tx.ckm) ? 1 : 0))), __c_stmt_expr({ if (conn->in_pktns->crypto.tx.ckm) { } else __assert_fail("conn->in_pktns->crypto.tx.ckm", __FILE__, 2643, __PRETTY_FUNCTION__); }));
  pktns = conn->in_pktns;
  version = conn->negotiated_version ? conn->negotiated_version : conn->client_chosen_version;
  if (version == conn->client_chosen_version) {
    cc.ckm = pktns->crypto.tx.ckm;
    cc.hp_ctx = pktns->crypto.tx.hp_ctx;
  } else {
    ((void)(sizeof(((conn->vneg.version == version) ? 1 : 0))), __c_stmt_expr({ if (conn->vneg.version == version) { } else __assert_fail("conn->vneg.version == version", __FILE__, 2651, __PRETTY_FUNCTION__); }));
    cc.ckm = conn->vneg.tx.ckm;
    cc.hp_ctx = conn->vneg.tx.hp_ctx;
  }
  break;
  case NGTCP2_PKT_HANDSHAKE:
    if (!conn->hs_pktns || !conn->hs_pktns->crypto.tx.ckm) {
      return 0;
    }
  pktns = conn->hs_pktns;
  version = conn->negotiated_version;
  cc.ckm = pktns->crypto.tx.ckm;
  cc.hp_ctx = pktns->crypto.tx.hp_ctx;
  break;
  default:
    ngtcp2_unreachable_fail("ngtcp2_conn.c", 2667, __func__);
  }
  cc.aead = pktns->crypto.ctx.aead;
  cc.hp = pktns->crypto.ctx.hp;
  cc.encrypt = conn->callbacks.encrypt;
  cc.hp_mask = conn->callbacks.hp_mask;
  ngtcp2_pkt_hd_init(&hd, conn_pkt_flags_long(conn), type, &conn->dcid.current.cid, &conn->oscid, pktns->tx.last_pkt_num + 1, pktns_select_pkt_numlen(pktns), version);
  if (!conn->server && type == NGTCP2_PKT_INITIAL && conn->local.settings.tokenlen) {
    hd.token = conn->local.settings.token;
    hd.tokenlen = conn->local.settings.tokenlen;
  }
  ngtcp2_ppe_init(&ppe, dest, destlen, dgram_offset, &cc);
  rv = ngtcp2_ppe_encode_hd(&ppe, &hd);
  if (rv != 0) {
    ((void)(sizeof(((-202 == rv) ? 1 : 0))), __c_stmt_expr({ if (-202 == rv) { } else __assert_fail("NGTCP2_ERR_NOBUF == rv", __FILE__, 2689, __PRETTY_FUNCTION__); }));
    return 0;
  }
  lfr.ack.ranges = ack_ranges;
  if (ngtcp2_acktr_create_ack_frame(&pktns->acktr, &lfr.ack, type, ts, 0, 3) == 0) {
    rv = conn_ppe_write_frame_hd_log(conn, &ppe, &hd_logged, &hd, &lfr);
    if (rv != 0) {
      ((void)(sizeof(((-202 == rv) ? 1 : 0))), __c_stmt_expr({ if (-202 == rv) { } else __assert_fail("NGTCP2_ERR_NOBUF == rv", __FILE__, 2699, __PRETTY_FUNCTION__); }));
    } else {
      ngtcp2_acktr_commit_ack(&pktns->acktr);
      ngtcp2_acktr_add_ack(&pktns->acktr, hd.pkt_num, lfr.ack.largest_ack);
      pkt_empty = 0;
    }
  }
  if (!conn->server || type != NGTCP2_PKT_INITIAL || destlen >= 1200) {
    build_pkt:
    for (; !ngtcp2_strm_streamfrq_empty(&pktns->crypto.strm); ) {
      crypto_offset = ngtcp2_strm_streamfrq_unacked_offset(&pktns->crypto.strm);
      if (crypto_offset == (uint64_t)-1) {
        ngtcp2_strm_streamfrq_clear(&pktns->crypto.strm);
        break;
      }
      left = ngtcp2_ppe_left(&ppe);
      if (left == 0) {
        break;
      }
      if (type == NGTCP2_PKT_INITIAL && (conn->flags & 262144U)) {
        ngtcp2_vec data[256];
        uint64_t offsets[256];
        ngtcp2_ssize datacnt;
        size_t i;
        datacnt = conn_crumble_initial_crypto(conn, &nfrc, data, offsets, &pktns->crypto.strm, left, crypto_offset);
        if (datacnt < 0) {
          ngtcp2_frame_chain_list_objalloc_del(frq, &conn->frc_objalloc, conn->mem);
          return datacnt;
        }
        if (datacnt == 0) {
          if (conn->flags & 262144U) {
            break;
          }
          rv = conn_ppe_write_frame_hd_log(conn, &ppe, &hd_logged, &hd, &nfrc->fr);
          if (rv != 0) {
            ngtcp2_unreachable_fail("ngtcp2_conn.c", 2748, __func__);
          }
          ++conn->frame_counts.crypto;
        } else {
          for (i = 0; i < (size_t)datacnt; ++i) {
            if (data[i].base == ((void *)0)) {
              if (data[i].len == 0) {
                lfr.ping.type = 1U;
              } else {
                lfr.padding = (ngtcp2_padding){ 0U, data[i].len };
              }
            } else {
              lfr.stream = (ngtcp2_stream){ 6U, 0, 0, 0, offsets[i], 1, &data[i] };
            }
            rv = conn_ppe_write_frame_hd_log(conn, &ppe, &hd_logged, &hd, &lfr);
            if (rv != 0) {
              ngtcp2_unreachable_fail("ngtcp2_conn.c", 2774, __func__);
            }
          }
          conn->frame_counts.crypto += (size_t)datacnt;
        }
      } else {
        left = ngtcp2_pkt_crypto_max_datalen(crypto_offset, left, left);
        if (left == (size_t)-1) {
          break;
        }
        rv = ngtcp2_strm_streamfrq_pop(&pktns->crypto.strm, &nfrc, left);
        if (rv != 0) {
          ((void)(sizeof(((ngtcp2_err_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal(rv)) { } else __assert_fail("ngtcp2_err_is_fatal(rv)", __FILE__, 2788, __PRETTY_FUNCTION__); }));
          ngtcp2_frame_chain_list_objalloc_del(frq, &conn->frc_objalloc, conn->mem);
          return rv;
        }
        if (nfrc == ((void *)0)) {
          break;
        }
        rv = conn_ppe_write_frame_hd_log(conn, &ppe, &hd_logged, &hd, &nfrc->fr);
        if (rv != 0) {
          ngtcp2_unreachable_fail("ngtcp2_conn.c", 2801, __func__);
        }
        ++conn->frame_counts.crypto;
      }
      *pfrc = nfrc;
      for (; nfrc->next; ) {
        nfrc = nfrc->next;
      }
      pfrc = &nfrc->next;
      pkt_empty = 0;
      rtb_entry_flags |= 4U | 256U | 2U;
    }
    if (!(rtb_entry_flags & 4U) && pktns->rtb.num_retransmittable && pktns->rtb.probe_pkt_left) {
      num_reclaimed = ngtcp2_rtb_reclaim_on_pto(&pktns->rtb, conn, pktns, !conn->server && type == NGTCP2_PKT_INITIAL ? 2 : 1);
      if (num_reclaimed < 0) {
        ngtcp2_frame_chain_list_objalloc_del(frq, &conn->frc_objalloc, conn->mem);
        return num_reclaimed;
      }
      if (num_reclaimed) {
        goto build_pkt;
      }
    }
    if (!(rtb_entry_flags & 4U) && pktns->rtb.probe_pkt_left) {
      lfr.ping.type = 1U;
      rv = conn_ppe_write_frame_hd_log(conn, &ppe, &hd_logged, &hd, &lfr);
      if (rv != 0) {
        ((void)(sizeof(((rv == -202) ? 1 : 0))), __c_stmt_expr({ if (rv == -202) { } else __assert_fail("rv == NGTCP2_ERR_NOBUF", __FILE__, 2847, __PRETTY_FUNCTION__); }));
      } else {
        rtb_entry_flags |= 4U | 1U;
        pkt_empty = 0;
      }
    }
    if (!pkt_empty) {
      if (!(rtb_entry_flags & 4U)) {
        if (ngtcp2_tstamp_elapsed(pktns->tx.non_ack_pkt_start_ts, conn->cstat.smoothed_rtt, ts)) {
          lfr.ping.type = 1U;
          rv = conn_ppe_write_frame_hd_log(conn, &ppe, &hd_logged, &hd, &lfr);
          if (rv != 0) {
            ((void)(sizeof(((rv == -202) ? 1 : 0))), __c_stmt_expr({ if (rv == -202) { } else __assert_fail("rv == NGTCP2_ERR_NOBUF", __FILE__, 2863, __PRETTY_FUNCTION__); }));
          } else {
            rtb_entry_flags |= 4U;
            pktns->tx.non_ack_pkt_start_ts = (18446744073709551615UL);
            pkt_empty = 0;
          }
        } else
          if (pktns->tx.non_ack_pkt_start_ts == (18446744073709551615UL)) {
            pktns->tx.non_ack_pkt_start_ts = ts;
          }
      } else {
        pktns->tx.non_ack_pkt_start_ts = (18446744073709551615UL);
      }
    }
  }
  if (pkt_empty && !require_padding) {
    return 0;
  }
  if (conn_should_pad_pkt(conn, type, ngtcp2_ppe_left(&ppe), write_datalen, (rtb_entry_flags & 4U) != 0, require_padding)) {
    lfr.padding.type = 0U;
    lfr.padding.len = conn_dgram_padding(conn, &ppe);
  } else
    if (pkt_empty) {
      return 0;
    } else {
      lfr.padding.type = 0U;
      lfr.padding.len = ngtcp2_ppe_padding_size(&ppe, conn_min_pktlen(conn));
      min_padded = 1;
    }
  if (lfr.padding.len) {
    if (!min_padded || (rtb_entry_flags & 4U)) {
      padded = 1;
    }
    if (!hd_logged) {
      hd_logged = 1;
      ngtcp2_log_tx_pkt_hd(&conn->log, &hd);
      ngtcp2_qlog_pkt_sent_start(&conn->qlog);
    }
    ngtcp2_log_tx_fr(&conn->log, &hd, &lfr);
    ngtcp2_qlog_write_frame(&conn->qlog, &lfr);
  }
  spktlen = ngtcp2_ppe_final(&ppe, ((void *)0));
  if (spktlen < 0) {
    ((void)(sizeof(((ngtcp2_err_is_fatal((int)spktlen)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal((int)spktlen)) { } else __assert_fail("ngtcp2_err_is_fatal((int)spktlen)", __FILE__, 2916, __PRETTY_FUNCTION__); }));
    ngtcp2_frame_chain_list_objalloc_del(frq, &conn->frc_objalloc, conn->mem);
    return spktlen;
  }
  ngtcp2_qlog_pkt_sent_end(&conn->qlog, &hd, (size_t)spktlen);
  if ((rtb_entry_flags & 4U) || padded) {
    if (pi) {
      conn_handle_tx_ecn(conn, pi, &rtb_entry_flags, pktns, &hd, ts);
    }
    rv = ngtcp2_rtb_entry_objalloc_new(&rtbent, &hd, frq, ts, (size_t)spktlen, rtb_entry_flags, &conn->rtb_entry_objalloc);
    if (rv != 0) {
      ((void)(sizeof(((ngtcp2_err_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal(rv)) { } else __assert_fail("ngtcp2_err_is_fatal(rv)", __FILE__, 2932, __PRETTY_FUNCTION__); }));
      ngtcp2_frame_chain_list_objalloc_del(frq, &conn->frc_objalloc, conn->mem);
      return rv;
    }
    rv = conn_on_pkt_sent(conn, pktns, rtbent);
    if (rv != 0) {
      ngtcp2_rtb_entry_objalloc_del(rtbent, &conn->rtb_entry_objalloc, &conn->frc_objalloc, conn->mem);
      return rv;
    }
    if ((rtb_entry_flags & 4U) && (conn->flags & 8192U)) {
      conn_restart_timer_on_write(conn, ts);
    }
  } else
    if (pi && conn->tx.ecn.state == NGTCP2_ECN_STATE_CAPABLE) {
      conn_handle_tx_ecn(conn, pi, ((void *)0), pktns, &hd, ts);
    }
  if (pktns->rtb.probe_pkt_left && (rtb_entry_flags & 4U)) {
    .-pktns->rtb.probe_pkt_left;
  }
  conn_update_keep_alive_last_ts(conn, ts);
  conn->dcid.current.bytes_sent += (uint64_t)spktlen;
  conn->tx.pacing.pktlen += (size_t)spktlen;
  ++conn->cstat.pkt_sent;
  conn->cstat.bytes_sent += (uint64_t)spktlen;
  ngtcp2_qlog_metrics_updated(&conn->qlog, &conn->cstat);
  ++pktns->tx.last_pkt_num;
  return spktlen;
}

c_fn static ngtcp2_ssize conn_write_ack_pkt(ngtcp2_conn * conn, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, uint8_t type, ngtcp2_tstamp ts) {
  ngtcp2_pktns * pktns;
  ngtcp2_duration ack_delay;
  uint64_t ack_delay_exponent;
  ngtcp2_ssize spktlen;
  ngtcp2_ack_range ack_ranges[32];
  ngtcp2_frame fr;
  ((void)(sizeof(((!(conn->flags & 4096U)) ? 1 : 0))), __c_stmt_expr({ if (!(conn->flags & 4096U)) { } else __assert_fail("!(conn->flags & NGTCP2_CONN_FLAG_PPE_PENDING)", __FILE__, 2996, __PRETTY_FUNCTION__); }));
  switch (type) {
  case NGTCP2_PKT_INITIAL:
    ((void)(sizeof(((conn->server) ? 1 : 0))), __c_stmt_expr({ if (conn->server) { } else __assert_fail("conn->server", __FILE__, 3000, __PRETTY_FUNCTION__); }));
  pktns = conn->in_pktns;
  ack_delay = 0;
  ack_delay_exponent = 3;
  break;
  case NGTCP2_PKT_HANDSHAKE:
    pktns = conn->hs_pktns;
  ack_delay = 0;
  ack_delay_exponent = 3;
  break;
  case NGTCP2_PKT_1RTT:
    pktns = &conn->pktns;
  ack_delay = conn_compute_ack_delay(conn);
  ack_delay_exponent = conn->local.transport_params.ack_delay_exponent;
  break;
  default:
    ngtcp2_unreachable_fail("ngtcp2_conn.c", 3016, __func__);
  }
  if (!pktns->crypto.tx.ckm) {
    return 0;
  }
  fr.ack.ranges = ack_ranges;
  if (ngtcp2_acktr_create_ack_frame(&pktns->acktr, &fr.ack, type, ts, ack_delay, ack_delay_exponent) != 0) {
    return 0;
  }
  spktlen = ngtcp2_conn_write_single_frame_pkt(conn, pi, dest, destlen, type, 0U, &conn->dcid.current.cid, &fr, 0U, ((void *)0), ts);
  if (spktlen <= 0) {
    return spktlen;
  }
  conn->dcid.current.bytes_sent += (uint64_t)spktlen;
  return spktlen;
}

c_fn static void conn_discard_pktns(ngtcp2_conn * conn, ngtcp2_pktns * * ppktns, ngtcp2_tstamp ts) {
  ngtcp2_pktns * pktns = *ppktns;
  uint64_t bytes_in_flight;
  bytes_in_flight = pktns->rtb.cc_bytes_in_flight;
  ((void)(sizeof(((conn->cstat.bytes_in_flight >= bytes_in_flight) ? 1 : 0))), __c_stmt_expr({ if (conn->cstat.bytes_in_flight >= bytes_in_flight) { } else __assert_fail("conn->cstat.bytes_in_flight >= bytes_in_flight", __FILE__, 3049, __PRETTY_FUNCTION__); }));
  conn->cstat.bytes_in_flight -= bytes_in_flight;
  conn->cstat.pto_count = 0;
  conn->cstat.last_tx_pkt_ts[pktns->id] = (18446744073709551615UL);
  conn->cstat.loss_time[pktns->id] = (18446744073709551615UL);
  conn_call_delete_crypto_aead_ctx(conn, &pktns->crypto.rx.ckm->aead_ctx);
  conn_call_delete_crypto_cipher_ctx(conn, &pktns->crypto.rx.hp_ctx);
  conn_call_delete_crypto_aead_ctx(conn, &pktns->crypto.tx.ckm->aead_ctx);
  conn_call_delete_crypto_cipher_ctx(conn, &pktns->crypto.tx.hp_ctx);
  pktns_del(pktns, conn->mem);
  *ppktns = ((void *)0);
  ngtcp2_conn_set_loss_detection_timer(conn, ts);
}

c_fn void ngtcp2_conn_discard_initial_state(ngtcp2_conn * conn, ngtcp2_tstamp ts) {
  if (!conn->in_pktns) {
    return;
  }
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
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("discarding Initial packet number space"))));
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
  conn_discard_pktns(conn, &conn->in_pktns, ts);
  conn_vneg_crypto_free(conn);
  memset(&conn->vneg.rx, 0, (sizeof((conn->vneg.rx))));
  memset(&conn->vneg.tx, 0, (sizeof((conn->vneg.tx))));
}

c_fn void ngtcp2_conn_discard_handshake_state(ngtcp2_conn * conn, ngtcp2_tstamp ts) {
  if (!conn->hs_pktns) {
    return;
  }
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
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("discarding Handshake packet number space"))));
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
  conn_discard_pktns(conn, &conn->hs_pktns, ts);
}

c_fn static void conn_discard_early_key(ngtcp2_conn * conn) {
  ((void)(sizeof(((conn->early.ckm) ? 1 : 0))), __c_stmt_expr({ if (conn->early.ckm) { } else __assert_fail("conn->early.ckm", __FILE__, 3098, __PRETTY_FUNCTION__); }));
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
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("discarding early key"))));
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
  conn_call_delete_crypto_aead_ctx(conn, &conn->early.ckm->aead_ctx);
  conn_call_delete_crypto_cipher_ctx(conn, &conn->early.hp_ctx);
  conn->early.hp_ctx = (ngtcp2_crypto_cipher_ctx){ 0 };
  ngtcp2_crypto_km_del(conn->early.ckm, conn->mem);
  conn->early.ckm = ((void *)0);
}

c_fn static ngtcp2_ssize conn_write_handshake_ack_pkts(ngtcp2_conn * conn, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, ngtcp2_tstamp ts) {
  ngtcp2_ssize res = 0;
  ngtcp2_ssize nwrite = 0;
  if (conn->server && conn->in_pktns) {
    nwrite = conn_write_ack_pkt(conn, pi, dest, destlen, NGTCP2_PKT_INITIAL, ts);
    if (nwrite < 0) {
      ((void)(sizeof(((nwrite != -202) ? 1 : 0))), __c_stmt_expr({ if (nwrite != -202) { } else __assert_fail("nwrite != NGTCP2_ERR_NOBUF", __FILE__, 3131, __PRETTY_FUNCTION__); }));
      return nwrite;
    }
    res += nwrite;
    dest += nwrite;
    destlen -= (size_t)nwrite;
  }
  if (conn->hs_pktns->crypto.tx.ckm) {
    nwrite = conn_write_ack_pkt(conn, pi, dest, destlen, NGTCP2_PKT_HANDSHAKE, ts);
    if (nwrite < 0) {
      ((void)(sizeof(((nwrite != -202) ? 1 : 0))), __c_stmt_expr({ if (nwrite != -202) { } else __assert_fail("nwrite != NGTCP2_ERR_NOBUF", __FILE__, 3144, __PRETTY_FUNCTION__); }));
      return nwrite;
    }
    res += nwrite;
    if (!conn->server && nwrite) {
      ngtcp2_conn_discard_initial_state(conn, ts);
    }
  }
  return res;
}

c_fn static ngtcp2_ssize conn_write_client_initial(ngtcp2_conn * conn, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, uint64_t early_datalen, ngtcp2_tstamp ts) {
  int rv;
  if (!(conn->flags & 524288U)) {
    rv = conn_call_client_initial(conn);
    if (rv != 0) {
      return rv;
    }
    conn->flags |= 524288U;
  }
  return conn_write_handshake_pkt(conn, pi, dest, destlen, 0, NGTCP2_PKT_INITIAL, 0U, early_datalen, ts);
}

c_fn static uint64_t dcid_tx_left(const ngtcp2_dcid * dcid) {
  if (dcid->flags & 1U) {
    return (18446744073709551615UL);
  }
  ((void)(sizeof(((dcid->bytes_recv * 3 >= dcid->bytes_sent) ? 1 : 0))), __c_stmt_expr({ if (dcid->bytes_recv * 3 >= dcid->bytes_sent) { } else __assert_fail("dcid->bytes_recv * 3 >= dcid->bytes_sent", __FILE__, 3203, __PRETTY_FUNCTION__); }));
  return dcid->bytes_recv * 3 - dcid->bytes_sent;
}

c_fn static uint64_t conn_server_tx_left(const ngtcp2_conn * conn, const ngtcp2_dcid * dcid) {
  ((void)(sizeof(((conn->server) ? 1 : 0))), __c_stmt_expr({ if (conn->server) { } else __assert_fail("conn->server", __FILE__, 3214, __PRETTY_FUNCTION__); }));
  if (ngtcp2_path_eq(&dcid->ps.path, &conn->dcid.current.ps.path)) {
    return dcid_tx_left(&conn->dcid.current);
  }
  return dcid_tx_left(dcid);
}

c_fn static ngtcp2_ssize conn_write_handshake_pkts(ngtcp2_conn * conn, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, uint64_t write_datalen, ngtcp2_tstamp ts) {
  ngtcp2_ssize nwrite;
  ngtcp2_ssize res = 0;
  ngtcp2_rtb_entry * rtbent;
  uint8_t wflags = 0U;
  ngtcp2_conn_stat * cstat = &conn->cstat;
  ngtcp2_ksl_it it;
  if (!conn->server && conn->hs_pktns->crypto.tx.ckm && conn->in_pktns && !ngtcp2_acktr_require_active_ack(&conn->in_pktns->acktr, 0, ts) && (ngtcp2_acktr_require_active_ack(&conn->hs_pktns->acktr, 0, ts) || conn->hs_pktns->rtb.probe_pkt_left)) {
    ngtcp2_conn_discard_initial_state(conn, ts);
  } else
    if (conn->in_pktns) {
      nwrite = conn_write_handshake_pkt(conn, pi, dest, destlen, 0, NGTCP2_PKT_INITIAL, 0U, write_datalen, ts);
      if (nwrite < 0) {
        ((void)(sizeof(((nwrite != -202) ? 1 : 0))), __c_stmt_expr({ if (nwrite != -202) { } else __assert_fail("nwrite != NGTCP2_ERR_NOBUF", __FILE__, 3276, __PRETTY_FUNCTION__); }));
        return nwrite;
      }
      if (nwrite == 0) {
        if (conn->server && (conn->in_pktns->rtb.probe_pkt_left || !ngtcp2_strm_streamfrq_empty(&conn->in_pktns->crypto.strm))) {
          if (cstat->loss_detection_timer != (18446744073709551615UL) && conn_server_tx_left(conn, &conn->dcid.current) < 1200) {
            do {
              if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_LDC)))) {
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
                  (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_LDC)))))));
                  (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
                  (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("loss detection timer canceled due to amplification limit"))));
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
            ngtcp2_conn_cancel_loss_detection_timer(conn);
          }
          return 0;
        }
      } else {
        res += nwrite;
        dest += nwrite;
        destlen -= (size_t)nwrite;
        if (conn->server) {
          it = ngtcp2_rtb_head(&conn->in_pktns->rtb);
          if (!ngtcp2_ksl_it_end(&it)) {
            rtbent = ngtcp2_ksl_it_get(&it);
            if (rtbent->flags & 4U) {
              wflags |= 1U;
            }
          }
        } else {
          wflags |= 1U;
        }
      }
    }
  nwrite = conn_write_handshake_pkt(conn, pi, dest, destlen, (size_t)res, NGTCP2_PKT_HANDSHAKE, wflags, write_datalen, ts);
  if (nwrite < 0) {
    ((void)(sizeof(((nwrite != -202) ? 1 : 0))), __c_stmt_expr({ if (nwrite != -202) { } else __assert_fail("nwrite != NGTCP2_ERR_NOBUF", __FILE__, 3318, __PRETTY_FUNCTION__); }));
    return nwrite;
  }
  res += nwrite;
  if (!conn->server && conn->hs_pktns->crypto.tx.ckm && nwrite) {
    ngtcp2_conn_discard_initial_state(conn, ts);
  }
  return res;
}

c_fn static uint64_t conn_initial_stream_rx_offset(ngtcp2_conn * conn, int64_t stream_id) {
  int local_stream = conn_local_stream(conn, stream_id);
  if (bidi_stream(stream_id)) {
    if (local_stream) {
      return conn->local.transport_params.initial_max_stream_data_bidi_local;
    }
    return conn->local.transport_params.initial_max_stream_data_bidi_remote;
  }
  if (local_stream) {
    return 0;
  }
  return conn->local.transport_params.initial_max_stream_data_uni;
}

c_fn static int conn_should_send_max_stream_data(const ngtcp2_conn * conn, const ngtcp2_strm * strm) {
  uint64_t inc = strm->rx.unsent_max_offset - strm->rx.max_offset;
  (void)conn;
  return strm->rx.window < 4 * inc;
}

c_fn static int conn_should_send_max_data(const ngtcp2_conn * conn) {
  uint64_t inc = conn->rx.unsent_max_offset - conn->rx.max_offset;
  return conn->rx.window < 4 * inc;
}

c_fn static size_t conn_required_num_new_connection_id(const ngtcp2_conn * conn) {
  size_t n;
  size_t len = ngtcp2_ksl_len(&conn->scid.set);
  size_t lim;
  if (len >= 8) {
    return 0;
  }
  ((void)(sizeof(((8 >= conn->scid.num_in_flight) ? 1 : 0))), __c_stmt_expr({ if (8 >= conn->scid.num_in_flight) { } else __assert_fail("NGTCP2_MAX_SCID_POOL_SIZE >= conn->scid.num_in_flight", __FILE__, 3391, __PRETTY_FUNCTION__); }));
  lim = 8 - conn->scid.num_in_flight;
  if (lim == 0) {
    return 0;
  }
  ((void)(sizeof(((conn->remote.transport_params) ? 1 : 0))), __c_stmt_expr({ if (conn->remote.transport_params) { } else __assert_fail("conn->remote.transport_params", __FILE__, 3398, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((conn->remote.transport_params->active_connection_id_limit) ? 1 : 0))), __c_stmt_expr({ if (conn->remote.transport_params->active_connection_id_limit) { } else __assert_fail("conn->remote.transport_params->active_connection_id_limit", __FILE__, 3399, __PRETTY_FUNCTION__); }));
  n = (size_t)ngtcp2_min_unsigned_long_int((8), (conn->remote.transport_params->active_connection_id_limit + conn->scid.num_retired)) - len;
  return ngtcp2_min_unsigned_long_int((lim), (n));
}

c_fn static int conn_enqueue_new_connection_id(ngtcp2_conn * conn) {
  size_t i;
  size_t need = conn_required_num_new_connection_id(conn);
  size_t cidlen = conn->oscid.datalen;
  int rv;
  ngtcp2_frame_chain * nfrc;
  ngtcp2_pktns * pktns = &conn->pktns;
  ngtcp2_scid * scid;
  ngtcp2_ksl_it it;
  for (i = 0; i < need; ++i) {
    rv = ngtcp2_frame_chain_objalloc_new(&nfrc, &conn->frc_objalloc);
    if (rv != 0) {
      return rv;
    }
    scid = ngtcp2_mem_malloc(conn->mem, (sizeof((*scid))));
    if (scid == ((void *)0)) {
      rv = -501;
      goto fail;
    }
    nfrc->fr.new_connection_id.type = 24U;
    nfrc->fr.new_connection_id.seq = ++conn->scid.last_seq;
    nfrc->fr.new_connection_id.retire_prior_to = 0;
    rv = conn_call_get_new_connection_id(conn, &nfrc->fr.new_connection_id.cid, &nfrc->fr.new_connection_id.token, cidlen);
    if (rv != 0) {
      goto fail;
    }
    if (nfrc->fr.new_connection_id.cid.datalen != cidlen) {
      rv = -502;
      goto fail;
    }
    it = ngtcp2_ksl_lower_bound(&conn->scid.set, &nfrc->fr.new_connection_id.cid);
    if (!ngtcp2_ksl_it_end(&it) && ngtcp2_cid_eq(ngtcp2_ksl_it_key(&it), &nfrc->fr.new_connection_id.cid)) {
      rv = -502;
      goto fail;
    }
    ngtcp2_scid_init(scid, nfrc->fr.new_connection_id.seq, &nfrc->fr.new_connection_id.cid);
    rv = ngtcp2_ksl_insert(&conn->scid.set, ((void *)0), &scid->cid, scid);
    if (rv != 0) {
      conn_call_remove_connection_id(conn, &scid->cid);
      goto fail;
    }
    nfrc->next = pktns->tx.frq;
    pktns->tx.frq = nfrc;
    ((void)(sizeof(((8 > conn->scid.num_in_flight) ? 1 : 0))), __c_stmt_expr({ if (8 > conn->scid.num_in_flight) { } else __assert_fail("NGTCP2_MAX_SCID_POOL_SIZE > conn->scid.num_in_flight", __FILE__, 3490, __PRETTY_FUNCTION__); }));
    ++conn->scid.num_in_flight;
  }
  return 0;
  fail:
  ngtcp2_mem_free(conn->mem, scid);
  ngtcp2_frame_chain_objalloc_del(nfrc, &conn->frc_objalloc, conn->mem);
  return rv;
}

c_fn static int dcidtr_on_deactivate(ngtcp2_dcid * dcid, void * user_data) {
  return conn_call_deactivate_dcid(user_data, dcid);
}

c_fn static int conn_remove_retired_connection_id(ngtcp2_conn * conn, ngtcp2_duration pto, ngtcp2_tstamp ts) {
  ngtcp2_duration timeout = pto;
  ngtcp2_scid * scid;
  int rv;
  for (; !ngtcp2_pq_empty(&conn->scid.used); ) {
    scid = ((ngtcp2_scid *)(void *)((char *)(ngtcp2_pq_top(&conn->scid.used)) - __builtin_offsetof(ngtcp2_scid, pe)));
    if (!ngtcp2_tstamp_elapsed(scid->retired_ts, timeout, ts)) {
      break;
    }
    ((void)(sizeof(((scid->flags & 2U) ? 1 : 0))), __c_stmt_expr({ if (scid->flags & 2U) { } else __assert_fail("scid->flags & NGTCP2_SCID_FLAG_RETIRED", __FILE__, 3536, __PRETTY_FUNCTION__); }));
    rv = conn_call_remove_connection_id(conn, &scid->cid);
    if (rv != 0) {
      return rv;
    }
    ngtcp2_ksl_remove(&conn->scid.set, ((void *)0), &scid->cid);
    ngtcp2_pq_pop(&conn->scid.used);
    ngtcp2_mem_free(conn->mem, scid);
    ((void)(sizeof(((conn->scid.num_retired) ? 1 : 0))), __c_stmt_expr({ if (conn->scid.num_retired) { } else __assert_fail("conn->scid.num_retired", __FILE__, 3547, __PRETTY_FUNCTION__); }));
    .-conn->scid.num_retired;
  }
  rv = ngtcp2_dcidtr_remove_stale_retired_dcid(&conn->dcid.dtr, timeout, ts, dcidtr_on_deactivate, conn);
  if (rv != 0) {
    return rv;
  }
  return 0;
}

c_fn static size_t conn_min_pktlen(const ngtcp2_conn * conn) {
  return conn->oscid.datalen + 22;
}

c_fn static void conn_handle_unconfirmed_key_update_from_remote(ngtcp2_conn * conn, int64_t largest_ack, ngtcp2_tstamp ts) {
  if (!(conn->flags & 2048U) || (conn->flags & 65536U) || largest_ack < conn->pktns.crypto.rx.ckm->pkt_num) {
    return;
  }
  conn->flags &= (uint32_t)~2048U;
  conn->crypto.key_update.confirmed_ts = ts;
  do {
    if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_CRY)))) {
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
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_CRY)))))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("key update confirmed"))));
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
}

c_fn static int strm_should_send_stream_data_blocked(const ngtcp2_strm * strm) {
  return strm->tx.offset == strm->tx.max_offset && strm->tx.last_blocked_offset != strm->tx.max_offset;
}

c_fn static int conn_should_send_data_blocked(const ngtcp2_conn * conn) {
  return conn->tx.offset == conn->tx.max_offset && conn->tx.last_blocked_offset != conn->tx.max_offset;
}

c_fn static void conn_reset_ppe_pending(ngtcp2_conn * conn) {
  conn->flags &= (uint32_t)~4096U;
  memset(&conn->pkt, 0, (sizeof((conn->pkt))));
}

c_fn static ngtcp2_ssize conn_write_pkt(ngtcp2_conn * conn, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, size_t dgram_offset, ngtcp2_vmsg * vmsg, uint8_t type, uint8_t flags, ngtcp2_tstamp ts) {
  int rv = 0;
  ngtcp2_crypto_cc * cc = &conn->pkt.cc;
  ngtcp2_ppe * ppe = &conn->pkt.ppe;
  ngtcp2_pkt_hd * hd = &conn->pkt.hd;
  ngtcp2_ack_range ack_ranges[32];
  ngtcp2_frame lfr;
  ngtcp2_ssize nwrite;
  ngtcp2_frame_chain * * pfrc;
  ngtcp2_frame_chain * nfrc;
  ngtcp2_frame_chain * frc;
  ngtcp2_rtb_entry * ent;
  ngtcp2_strm * strm;
  int pkt_empty = 1;
  uint64_t ndatalen = 0;
  uint64_t wdatalen;
  int send_stream = 0;
  int stream_blocked = 0;
  int send_datagram = 0;
  ngtcp2_pktns * pktns = &conn->pktns;
  size_t left;
  uint64_t datalen = 0;
  ngtcp2_vec data[256];
  size_t datacnt;
  uint16_t rtb_entry_flags = 0U;
  int hd_logged = 0;
  ngtcp2_path_challenge_entry * pcent;
  uint8_t hd_flags = 0U;
  int require_padding = (flags & 1U) != 0;
  int write_more = (flags & 2U) != 0;
  int ppe_pending = (conn->flags & 4096U) != 0;
  size_t min_pktlen = conn_min_pktlen(conn);
  int min_padded = 0;
  int padded = 0;
  uint64_t crypto_offset;
  uint64_t stream_offset;
  ngtcp2_ssize num_reclaimed;
  uint64_t target_max_data;
  ngtcp2_conn_stat * cstat = &conn->cstat;
  uint64_t delta;
  const ngtcp2_cid * scid = ((void *)0);
  int keep_alive_expired = 0;
  uint32_t version = 0;
  int tail_split;
  if (destlen < min_pktlen) {
    return 0;
  }
  if (vmsg) {
    switch (vmsg->type) {
    case NGTCP2_VMSG_TYPE_STREAM:
      datalen = ngtcp2_vec_len(vmsg->stream.data, vmsg->stream.datacnt);
    ndatalen = conn_enforce_flow_control(conn, vmsg->stream.strm, datalen);
    if (datalen == 0 || (ndatalen && (datalen <= conn->local.settings.write_stream_data_thresh || ndatalen > conn->local.settings.write_stream_data_thresh))) {
      send_stream = 1;
    } else {
      stream_blocked = 1;
    }
    break;
    case NGTCP2_VMSG_TYPE_DATAGRAM:
      datalen = ngtcp2_vec_len(vmsg->datagram.data, vmsg->datagram.datacnt);
    send_datagram = 1;
    break;
    default:
      break;
    }
  }
  if (!ppe_pending) {
    switch (type) {
    case NGTCP2_PKT_1RTT:
      hd_flags = conn_pkt_flags_short(conn);
    scid = ((void *)0);
    cc->aead = pktns->crypto.ctx.aead;
    cc->hp = pktns->crypto.ctx.hp;
    cc->ckm = pktns->crypto.tx.ckm;
    cc->hp_ctx = pktns->crypto.tx.hp_ctx;
    ((void)(sizeof(((conn->negotiated_version) ? 1 : 0))), __c_stmt_expr({ if (conn->negotiated_version) { } else __assert_fail("conn->negotiated_version", __FILE__, 3737, __PRETTY_FUNCTION__); }));
    version = conn->negotiated_version;
    if (conn->oscid.datalen && (conn->server || conn_is_tls_handshake_completed(conn))) {
      rv = conn_enqueue_new_connection_id(conn);
      if (rv != 0) {
        return rv;
      }
    }
    break;
    case NGTCP2_PKT_0RTT:
      ((void)(sizeof(((!conn->server) ? 1 : 0))), __c_stmt_expr({ if (!conn->server) { } else __assert_fail("!conn->server", __FILE__, 3757, __PRETTY_FUNCTION__); }));
    if (!conn->early.ckm) {
      return 0;
    }
    hd_flags = conn_pkt_flags_long(conn);
    scid = &conn->oscid;
    cc->aead = conn->early.ctx.aead;
    cc->hp = conn->early.ctx.hp;
    cc->ckm = conn->early.ckm;
    cc->hp_ctx = conn->early.hp_ctx;
    version = conn->client_chosen_version;
    break;
    default:
      ngtcp2_unreachable_fail("ngtcp2_conn.c", 3771, __func__);
    }
    cc->encrypt = conn->callbacks.encrypt;
    cc->hp_mask = conn->callbacks.hp_mask;
    if (conn_should_send_max_data(conn)) {
      rv = ngtcp2_frame_chain_objalloc_new(&nfrc, &conn->frc_objalloc);
      if (rv != 0) {
        return rv;
      }
      if (conn->local.settings.max_window && conn->tx.last_max_data_ts != (18446744073709551615UL) && ts - conn->tx.last_max_data_ts < 2 * cstat->smoothed_rtt && conn->local.settings.max_window > conn->rx.window) {
        target_max_data = 2 * conn->rx.window;
        if (target_max_data > conn->local.settings.max_window) {
          target_max_data = conn->local.settings.max_window;
        }
        delta = target_max_data - conn->rx.window;
        if (conn->rx.unsent_max_offset + delta > ((1ULL << 62) - 1)) {
          delta = ((1ULL << 62) - 1) - conn->rx.unsent_max_offset;
        }
        conn->rx.window = target_max_data;
      } else {
        delta = 0;
      }
      conn->tx.last_max_data_ts = ts;
      nfrc->fr.max_data = (ngtcp2_max_data){ 16U, conn->rx.unsent_max_offset + delta };
      nfrc->next = pktns->tx.frq;
      pktns->tx.frq = nfrc;
      conn->rx.max_offset = conn->rx.unsent_max_offset = nfrc->fr.max_data.max_data;
    }
    rv = conn_handle_skip_pkt(conn, pktns, ts);
    if (rv != 0) {
      return rv;
    }
    ngtcp2_pkt_hd_init(hd, hd_flags, type, &conn->dcid.current.cid, scid, pktns->tx.last_pkt_num + 1, pktns_select_pkt_numlen(pktns), version);
    ngtcp2_ppe_init(ppe, dest, destlen, dgram_offset, cc);
    rv = ngtcp2_ppe_encode_hd(ppe, hd);
    if (rv != 0) {
      ((void)(sizeof(((-202 == rv) ? 1 : 0))), __c_stmt_expr({ if (-202 == rv) { } else __assert_fail("NGTCP2_ERR_NOBUF == rv", __FILE__, 3829, __PRETTY_FUNCTION__); }));
      return 0;
    }
    if (ngtcp2_ringbuf_len(&conn->rx.path_challenge.rb)) {
      pcent = ngtcp2_ringbuf_get(&conn->rx.path_challenge.rb, 0);
      if (ngtcp2_path_eq(&conn->dcid.current.ps.path, &pcent->ps.path)) {
        lfr.path_response = (ngtcp2_path_response){ 27U, pcent->data };
        rv = conn_ppe_write_frame_hd_log(conn, ppe, &hd_logged, hd, &lfr);
        if (rv != 0) {
          ((void)(sizeof(((-202 == rv) ? 1 : 0))), __c_stmt_expr({ if (-202 == rv) { } else __assert_fail("NGTCP2_ERR_NOBUF == rv", __FILE__, 3846, __PRETTY_FUNCTION__); }));
        } else {
          ngtcp2_ringbuf_pop_front(&conn->rx.path_challenge.rb);
          pkt_empty = 0;
          rtb_entry_flags |= 4U | 256U;
          require_padding = require_padding || !conn->server || destlen >= 1200;
          lfr.ping.type = 1U;
          rv = conn_ppe_write_frame_hd_log(conn, ppe, &hd_logged, hd, &lfr);
          if (rv != 0) {
            ((void)(sizeof(((-202 == rv) ? 1 : 0))), __c_stmt_expr({ if (-202 == rv) { } else __assert_fail("NGTCP2_ERR_NOBUF == rv", __FILE__, 3865, __PRETTY_FUNCTION__); }));
          }
        }
      }
    }
    lfr.ack.ranges = ack_ranges;
    if (ngtcp2_acktr_create_ack_frame(&pktns->acktr, &lfr.ack, type, ts, conn_compute_ack_delay(conn), conn->local.transport_params.ack_delay_exponent) == 0) {
      rv = conn_ppe_write_frame_hd_log(conn, ppe, &hd_logged, hd, &lfr);
      if (rv != 0) {
        ((void)(sizeof(((-202 == rv) ? 1 : 0))), __c_stmt_expr({ if (-202 == rv) { } else __assert_fail("NGTCP2_ERR_NOBUF == rv", __FILE__, 3877, __PRETTY_FUNCTION__); }));
      } else {
        ngtcp2_acktr_commit_ack(&pktns->acktr);
        ngtcp2_acktr_add_ack(&pktns->acktr, hd->pkt_num, lfr.ack.largest_ack);
        ((void)(sizeof(((NGTCP2_PKT_1RTT == type) ? 1 : 0))), __c_stmt_expr({ if (NGTCP2_PKT_1RTT == type) { } else __assert_fail("NGTCP2_PKT_1RTT == type", __FILE__, 3881, __PRETTY_FUNCTION__); }));
        conn_handle_unconfirmed_key_update_from_remote(conn, lfr.ack.largest_ack, ts);
        pkt_empty = 0;
      }
    }
    build_pkt:
    for (pfrc = &pktns->tx.frq; *pfrc; ) {
      if ((*pfrc)->binder && ((*pfrc)->binder->flags & 1U)) {
        frc = *pfrc;
        *pfrc = (*pfrc)->next;
        ngtcp2_frame_chain_objalloc_del(frc, &conn->frc_objalloc, conn->mem);
        continue;
      }
      switch ((*pfrc)->fr.hd.type) {
      case 4U:
        strm = ngtcp2_conn_find_stream(conn, (*pfrc)->fr.reset_stream.stream_id);
      if (strm == ((void *)0) || !ngtcp2_strm_require_retransmit_reset_stream(strm)) {
        frc = *pfrc;
        *pfrc = (*pfrc)->next;
        ngtcp2_frame_chain_objalloc_del(frc, &conn->frc_objalloc, conn->mem);
        continue;
      }
      break;
      case 5U:
        strm = ngtcp2_conn_find_stream(conn, (*pfrc)->fr.stop_sending.stream_id);
      if (strm == ((void *)0) || !ngtcp2_strm_require_retransmit_stop_sending(strm)) {
        frc = *pfrc;
        *pfrc = (*pfrc)->next;
        ngtcp2_frame_chain_objalloc_del(frc, &conn->frc_objalloc, conn->mem);
        continue;
      }
      break;
      case 8U:
        ngtcp2_unreachable_fail("ngtcp2_conn.c", 3922, __func__);
      case 18U:
        if ((*pfrc)->fr.max_streams.max_streams < conn->rx.bidi.max_streams) {
          frc = *pfrc;
          *pfrc = (*pfrc)->next;
          ngtcp2_frame_chain_objalloc_del(frc, &conn->frc_objalloc, conn->mem);
          continue;
        }
      break;
      case 19U:
        if ((*pfrc)->fr.max_streams.max_streams < conn->rx.uni.max_streams) {
          frc = *pfrc;
          *pfrc = (*pfrc)->next;
          ngtcp2_frame_chain_objalloc_del(frc, &conn->frc_objalloc, conn->mem);
          continue;
        }
      break;
      case 17U:
        strm = ngtcp2_conn_find_stream(conn, (*pfrc)->fr.max_stream_data.stream_id);
      if (strm == ((void *)0) || !ngtcp2_strm_require_retransmit_max_stream_data(strm, &(*pfrc)->fr.max_stream_data)) {
        frc = *pfrc;
        *pfrc = (*pfrc)->next;
        ngtcp2_frame_chain_objalloc_del(frc, &conn->frc_objalloc, conn->mem);
        continue;
      }
      break;
      case 16U:
        if ((*pfrc)->fr.max_data.max_data < conn->rx.max_offset) {
          frc = *pfrc;
          *pfrc = (*pfrc)->next;
          ngtcp2_frame_chain_objalloc_del(frc, &conn->frc_objalloc, conn->mem);
          continue;
        }
      break;
      case 21U:
        strm = ngtcp2_conn_find_stream(conn, (*pfrc)->fr.stream_data_blocked.stream_id);
      if (strm == ((void *)0) || !ngtcp2_strm_require_retransmit_stream_data_blocked(strm, &(*pfrc)->fr.stream_data_blocked)) {
        frc = *pfrc;
        *pfrc = (*pfrc)->next;
        ngtcp2_frame_chain_objalloc_del(frc, &conn->frc_objalloc, conn->mem);
        continue;
      }
      break;
      case 20U:
        if ((*pfrc)->fr.data_blocked.max_data != conn->tx.max_offset) {
          frc = *pfrc;
          *pfrc = (*pfrc)->next;
          ngtcp2_frame_chain_objalloc_del(frc, &conn->frc_objalloc, conn->mem);
          continue;
        }
      break;
      case 6U:
        ngtcp2_unreachable_fail("ngtcp2_conn.c", 3978, __func__);
      case 7U:
        if ((*pfrc)->fr.new_token.seq + 16 < conn->tx.token.next_seq) {
          frc = *pfrc;
          *pfrc = (*pfrc)->next;
          ngtcp2_frame_chain_objalloc_del(frc, &conn->frc_objalloc, conn->mem);
          continue;
        }
      break;
      }
      rv = conn_ppe_write_frame_hd_log(conn, ppe, &hd_logged, hd, &(*pfrc)->fr);
      if (rv != 0) {
        ((void)(sizeof(((-202 == rv) ? 1 : 0))), __c_stmt_expr({ if (-202 == rv) { } else __assert_fail("NGTCP2_ERR_NOBUF == rv", __FILE__, 3992, __PRETTY_FUNCTION__); }));
        break;
      }
      pkt_empty = 0;
      rtb_entry_flags |= 4U | 256U | 2U;
      pfrc = &(*pfrc)->next;
    }
    if (*pfrc == ((void *)0)) {
      for (; !ngtcp2_strm_streamfrq_empty(&pktns->crypto.strm); ) {
        left = ngtcp2_ppe_left(ppe);
        crypto_offset = ngtcp2_strm_streamfrq_unacked_offset(&pktns->crypto.strm);
        if (crypto_offset == (uint64_t)-1) {
          ngtcp2_strm_streamfrq_clear(&pktns->crypto.strm);
          break;
        }
        left = ngtcp2_pkt_crypto_max_datalen(crypto_offset, left, left);
        if (left == (size_t)-1) {
          break;
        }
        rv = ngtcp2_strm_streamfrq_pop(&pktns->crypto.strm, &nfrc, left);
        if (rv != 0) {
          ((void)(sizeof(((ngtcp2_err_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal(rv)) { } else __assert_fail("ngtcp2_err_is_fatal(rv)", __FILE__, 4022, __PRETTY_FUNCTION__); }));
          return rv;
        }
        if (nfrc == ((void *)0)) {
          break;
        }
        rv = conn_ppe_write_frame_hd_log(conn, ppe, &hd_logged, hd, &nfrc->fr);
        if (rv != 0) {
          ngtcp2_unreachable_fail("ngtcp2_conn.c", 4032, __func__);
        }
        *pfrc = nfrc;
        pfrc = &(*pfrc)->next;
        pkt_empty = 0;
        rtb_entry_flags |= 4U | 256U | 2U;
        ++conn->frame_counts.crypto;
      }
    }
    if (*pfrc == ((void *)0)) {
      for (; !ngtcp2_pq_empty(&conn->tx.strmq); ) {
        strm = ngtcp2_conn_tx_strmq_top(conn);
        if (strm->flags & 1024U) {
          rv = ngtcp2_frame_chain_objalloc_new(&nfrc, &conn->frc_objalloc);
          if (rv != 0) {
            return rv;
          }
          nfrc->fr.reset_stream = (ngtcp2_reset_stream){ 4U, strm->stream_id, strm->tx.reset_stream_app_error_code, strm->tx.offset };
          *pfrc = nfrc;
          strm->flags &= ~1024U;
          rv = conn_ppe_write_frame_hd_log(conn, ppe, &hd_logged, hd, &nfrc->fr);
          if (rv != 0) {
            ((void)(sizeof(((-202 == rv) ? 1 : 0))), __c_stmt_expr({ if (-202 == rv) { } else __assert_fail("NGTCP2_ERR_NOBUF == rv", __FILE__, 4070, __PRETTY_FUNCTION__); }));
            break;
          }
          pkt_empty = 0;
          rtb_entry_flags |= 4U | 256U | 2U;
          pfrc = &(*pfrc)->next;
        }
        if (strm->flags & 512U) {
          if ((strm->flags & 1U) && ngtcp2_strm_rx_offset(strm) == strm->rx.last_offset) {
            strm->flags &= ~512U;
          } else {
            rv = conn_call_stream_stop_sending(conn, strm->stream_id, strm->tx.stop_sending_app_error_code, strm->stream_user_data);
            if (rv != 0) {
              ((void)(sizeof(((ngtcp2_err_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal(rv)) { } else __assert_fail("ngtcp2_err_is_fatal(rv)", __FILE__, 4091, __PRETTY_FUNCTION__); }));
              return rv;
            }
            rv = ngtcp2_frame_chain_objalloc_new(&nfrc, &conn->frc_objalloc);
            if (rv != 0) {
              return rv;
            }
            nfrc->fr.stop_sending = (ngtcp2_stop_sending){ 5U, strm->stream_id, strm->tx.stop_sending_app_error_code };
            *pfrc = nfrc;
            strm->flags &= ~512U;
            rv = conn_ppe_write_frame_hd_log(conn, ppe, &hd_logged, hd, &nfrc->fr);
            if (rv != 0) {
              ((void)(sizeof(((-202 == rv) ? 1 : 0))), __c_stmt_expr({ if (-202 == rv) { } else __assert_fail("NGTCP2_ERR_NOBUF == rv", __FILE__, 4113, __PRETTY_FUNCTION__); }));
              break;
            }
            pkt_empty = 0;
            rtb_entry_flags |= 4U | 256U | 2U;
            pfrc = &(*pfrc)->next;
            if (ngtcp2_conn_tx_strmq_top(conn) != strm || (strm->flags & 1024U)) {
              continue;
            }
          }
        }
        if (strm->flags & 131072U) {
          if (!(strm->flags & 2U)) {
            if (conn_should_send_data_blocked(conn)) {
              rv = ngtcp2_frame_chain_objalloc_new(&nfrc, &conn->frc_objalloc);
              if (rv != 0) {
                return rv;
              }
              nfrc->fr.data_blocked = (ngtcp2_data_blocked){ 20U, conn->tx.max_offset };
              *pfrc = nfrc;
              conn->tx.last_blocked_offset = conn->tx.max_offset;
              rv = conn_ppe_write_frame_hd_log(conn, ppe, &hd_logged, hd, &nfrc->fr);
              if (rv != 0) {
                ((void)(sizeof(((-202 == rv) ? 1 : 0))), __c_stmt_expr({ if (-202 == rv) { } else __assert_fail("NGTCP2_ERR_NOBUF == rv", __FILE__, 4155, __PRETTY_FUNCTION__); }));
                break;
              }
              pkt_empty = 0;
              rtb_entry_flags |= 4U | 256U | 2U;
              pfrc = &(*pfrc)->next;
            }
            if (strm_should_send_stream_data_blocked(strm)) {
              rv = ngtcp2_frame_chain_objalloc_new(&nfrc, &conn->frc_objalloc);
              if (rv != 0) {
                return rv;
              }
              nfrc->fr.stream_data_blocked = (ngtcp2_stream_data_blocked){ 21U, strm->stream_id, strm->tx.max_offset };
              *pfrc = nfrc;
              strm->tx.last_blocked_offset = strm->tx.max_offset;
              rv = conn_ppe_write_frame_hd_log(conn, ppe, &hd_logged, hd, &nfrc->fr);
              if (rv != 0) {
                ((void)(sizeof(((-202 == rv) ? 1 : 0))), __c_stmt_expr({ if (-202 == rv) { } else __assert_fail("NGTCP2_ERR_NOBUF == rv", __FILE__, 4185, __PRETTY_FUNCTION__); }));
                break;
              }
              pkt_empty = 0;
              rtb_entry_flags |= 4U | 256U | 2U;
              pfrc = &(*pfrc)->next;
            }
          }
          strm->flags &= ~131072U;
        }
        if (!(strm->flags & (1U | 16U)) && conn_should_send_max_stream_data(conn, strm)) {
          rv = ngtcp2_frame_chain_objalloc_new(&nfrc, &conn->frc_objalloc);
          if (rv != 0) {
            ((void)(sizeof(((ngtcp2_err_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal(rv)) { } else __assert_fail("ngtcp2_err_is_fatal(rv)", __FILE__, 4206, __PRETTY_FUNCTION__); }));
            return rv;
          }
          if (conn->local.settings.max_stream_window && strm->tx.last_max_stream_data_ts != (18446744073709551615UL) && ts - strm->tx.last_max_stream_data_ts < 2 * cstat->smoothed_rtt && conn->local.settings.max_stream_window > strm->rx.window) {
            target_max_data = 2 * strm->rx.window;
            if (target_max_data > conn->local.settings.max_stream_window) {
              target_max_data = conn->local.settings.max_stream_window;
            }
            delta = target_max_data - strm->rx.window;
            if (strm->rx.unsent_max_offset + delta > ((1ULL << 62) - 1)) {
              delta = ((1ULL << 62) - 1) - strm->rx.unsent_max_offset;
            }
            strm->rx.window = target_max_data;
          } else {
            delta = 0;
          }
          strm->tx.last_max_stream_data_ts = ts;
          nfrc->fr.max_stream_data = (ngtcp2_max_stream_data){ 17U, strm->stream_id, strm->rx.unsent_max_offset + delta };
          *pfrc = nfrc;
          strm->rx.max_offset = strm->rx.unsent_max_offset = nfrc->fr.max_stream_data.max_stream_data;
          rv = conn_ppe_write_frame_hd_log(conn, ppe, &hd_logged, hd, &nfrc->fr);
          if (rv != 0) {
            ((void)(sizeof(((-202 == rv) ? 1 : 0))), __c_stmt_expr({ if (-202 == rv) { } else __assert_fail("NGTCP2_ERR_NOBUF == rv", __FILE__, 4246, __PRETTY_FUNCTION__); }));
            break;
          }
          pkt_empty = 0;
          rtb_entry_flags |= 4U | 256U | 2U;
          pfrc = &(*pfrc)->next;
        }
        if (ngtcp2_strm_streamfrq_empty(strm)) {
          ngtcp2_conn_tx_strmq_pop(conn);
          continue;
        }
        stream_offset = ngtcp2_strm_streamfrq_unacked_offset(strm);
        if (stream_offset == (uint64_t)-1) {
          ngtcp2_strm_streamfrq_clear(strm);
          ngtcp2_conn_tx_strmq_pop(conn);
          continue;
        }
        left = ngtcp2_ppe_left(ppe);
        left = ngtcp2_pkt_stream_max_datalen(strm->stream_id, stream_offset, left, left);
        if (left == (size_t)-1) {
          break;
        }
        rv = ngtcp2_strm_streamfrq_pop(strm, &nfrc, left);
        if (rv != 0) {
          ((void)(sizeof(((ngtcp2_err_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal(rv)) { } else __assert_fail("ngtcp2_err_is_fatal(rv)", __FILE__, 4280, __PRETTY_FUNCTION__); }));
          return rv;
        }
        if (nfrc == ((void *)0)) {
          if (ngtcp2_strm_streamfrq_empty(strm)) {
            ngtcp2_conn_tx_strmq_pop(conn);
            continue;
          }
          break;
        }
        rv = conn_ppe_write_frame_hd_log(conn, ppe, &hd_logged, hd, &nfrc->fr);
        if (rv != 0) {
          ngtcp2_unreachable_fail("ngtcp2_conn.c", 4300, __func__);
        }
        *pfrc = nfrc;
        pfrc = &(*pfrc)->next;
        pkt_empty = 0;
        rtb_entry_flags |= 4U | 256U | 2U;
        ++conn->frame_counts.stream;
        if (ngtcp2_strm_streamfrq_empty(strm)) {
          ngtcp2_conn_tx_strmq_pop(conn);
          continue;
        }
        ngtcp2_conn_tx_strmq_pop(conn);
        ++strm->cycle;
        rv = ngtcp2_conn_tx_strmq_push(conn, strm);
        if (rv != 0) {
          ((void)(sizeof(((ngtcp2_err_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal(rv)) { } else __assert_fail("ngtcp2_err_is_fatal(rv)", __FILE__, 4322, __PRETTY_FUNCTION__); }));
          return rv;
        }
      }
    }
    if (*pfrc == ((void *)0) && conn->rx.bidi.unsent_max_streams > conn->rx.bidi.max_streams) {
      rv = conn_call_extend_max_remote_streams_bidi(conn, conn->rx.bidi.unsent_max_streams);
      if (rv != 0) {
        ((void)(sizeof(((ngtcp2_err_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal(rv)) { } else __assert_fail("ngtcp2_err_is_fatal(rv)", __FILE__, 4335, __PRETTY_FUNCTION__); }));
        return rv;
      }
      rv = ngtcp2_frame_chain_objalloc_new(&nfrc, &conn->frc_objalloc);
      if (rv != 0) {
        ((void)(sizeof(((ngtcp2_err_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal(rv)) { } else __assert_fail("ngtcp2_err_is_fatal(rv)", __FILE__, 4341, __PRETTY_FUNCTION__); }));
        return rv;
      }
      nfrc->fr.max_streams = (ngtcp2_max_streams){ 18U, conn->rx.bidi.unsent_max_streams };
      *pfrc = nfrc;
      conn->rx.bidi.max_streams = conn->rx.bidi.unsent_max_streams;
      rv = conn_ppe_write_frame_hd_log(conn, ppe, &hd_logged, hd, &(*pfrc)->fr);
      if (rv != 0) {
        ((void)(sizeof(((-202 == rv) ? 1 : 0))), __c_stmt_expr({ if (-202 == rv) { } else __assert_fail("NGTCP2_ERR_NOBUF == rv", __FILE__, 4354, __PRETTY_FUNCTION__); }));
      } else {
        pkt_empty = 0;
        rtb_entry_flags |= 4U | 256U | 2U;
        pfrc = &(*pfrc)->next;
      }
    }
    if (*pfrc == ((void *)0) && conn->rx.uni.unsent_max_streams > conn->rx.uni.max_streams) {
      rv = conn_call_extend_max_remote_streams_uni(conn, conn->rx.uni.unsent_max_streams);
      if (rv != 0) {
        ((void)(sizeof(((ngtcp2_err_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal(rv)) { } else __assert_fail("ngtcp2_err_is_fatal(rv)", __FILE__, 4369, __PRETTY_FUNCTION__); }));
        return rv;
      }
      rv = ngtcp2_frame_chain_objalloc_new(&nfrc, &conn->frc_objalloc);
      if (rv != 0) {
        ((void)(sizeof(((ngtcp2_err_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal(rv)) { } else __assert_fail("ngtcp2_err_is_fatal(rv)", __FILE__, 4375, __PRETTY_FUNCTION__); }));
        return rv;
      }
      nfrc->fr.max_streams = (ngtcp2_max_streams){ 19U, conn->rx.uni.unsent_max_streams };
      *pfrc = nfrc;
      conn->rx.uni.max_streams = conn->rx.uni.unsent_max_streams;
      rv = conn_ppe_write_frame_hd_log(conn, ppe, &hd_logged, hd, &(*pfrc)->fr);
      if (rv != 0) {
        ((void)(sizeof(((-202 == rv) ? 1 : 0))), __c_stmt_expr({ if (-202 == rv) { } else __assert_fail("NGTCP2_ERR_NOBUF == rv", __FILE__, 4388, __PRETTY_FUNCTION__); }));
      } else {
        pkt_empty = 0;
        rtb_entry_flags |= 4U | 256U | 2U;
        pfrc = &(*pfrc)->next;
      }
    }
    if (pktns->tx.frq == ((void *)0) && !send_stream && !send_datagram && !(rtb_entry_flags & 4U) && pktns->rtb.num_retransmittable && pktns->rtb.probe_pkt_left) {
      num_reclaimed = ngtcp2_rtb_reclaim_on_pto(&pktns->rtb, conn, pktns, 1);
      if (num_reclaimed < 0) {
        return num_reclaimed;
      }
      if (num_reclaimed) {
        goto build_pkt;
      }
    }
  } else {
    pfrc = conn->pkt.pfrc;
    rtb_entry_flags |= conn->pkt.rtb_entry_flags;
    pkt_empty = conn->pkt.pkt_empty;
    hd_logged = conn->pkt.hd_logged;
    require_padding = conn->pkt.require_padding;
  }
  left = ngtcp2_ppe_left(ppe);
  if (*pfrc == ((void *)0) && send_stream && ngtcp2_pq_empty(&conn->tx.strmq) && !(vmsg->stream.strm->flags & 2U) && (wdatalen = ngtcp2_pkt_stream_max_datalen(vmsg->stream.strm->stream_id, vmsg->stream.strm->tx.offset, ndatalen, left)) != (size_t)-1 && (wdatalen == ndatalen || wdatalen >= 256) && (wdatalen || datalen == 0)) {
    datacnt = ngtcp2_vec_copy_at_most(data, 256, &tail_split, vmsg->stream.data, vmsg->stream.datacnt, (size_t)wdatalen);
    wdatalen = ngtcp2_vec_len(data, datacnt);
    ((void)(sizeof((((datacnt == 0 && datalen == 0) || (datacnt && datalen)) ? 1 : 0))), __c_stmt_expr({ if ((datacnt == 0 && datalen == 0) || (datacnt && datalen)) { } else __assert_fail("(datacnt == 0 && datalen == 0) || (datacnt && datalen)", __FILE__, 4438, __PRETTY_FUNCTION__); }));
    rv = ngtcp2_frame_chain_stream_datacnt_objalloc_new(&nfrc, datacnt, &conn->frc_objalloc, conn->mem);
    if (rv != 0) {
      ((void)(sizeof(((ngtcp2_err_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal(rv)) { } else __assert_fail("ngtcp2_err_is_fatal(rv)", __FILE__, 4443, __PRETTY_FUNCTION__); }));
      return rv;
    }
    if (tail_split && (vmsg->stream.flags & 8U)) {
      nfrc->flags |= 2U;
    }
    nfrc->fr.stream.type = 8U;
    nfrc->fr.stream.flags = 0;
    nfrc->fr.stream.fin = (vmsg->stream.flags & 2U) && wdatalen == datalen;
    nfrc->fr.stream.stream_id = vmsg->stream.strm->stream_id;
    nfrc->fr.stream.offset = vmsg->stream.strm->tx.offset;
    nfrc->fr.stream.datacnt = datacnt;
    ngtcp2_vec_copy(nfrc->fr.stream.data, data, datacnt);
    rv = conn_ppe_write_frame_hd_log(conn, ppe, &hd_logged, hd, &nfrc->fr);
    if (rv != 0) {
      ngtcp2_unreachable_fail("ngtcp2_conn.c", 4463, __func__);
    }
    *pfrc = nfrc;
    pfrc = &(*pfrc)->next;
    pkt_empty = 0;
    rtb_entry_flags |= 4U | 256U | 2U;
    ++conn->frame_counts.stream;
    vmsg->stream.strm->tx.offset += wdatalen;
    conn->tx.offset += wdatalen;
    vmsg->stream.strm->flags |= 4096U;
    if (nfrc->fr.stream.fin) {
      ngtcp2_strm_shutdown(vmsg->stream.strm, 2U);
    }
    if (vmsg->stream.pdatalen) {
      *vmsg->stream.pdatalen = (ngtcp2_ssize)wdatalen;
    }
  } else {
    send_stream = 0;
  }
  if (vmsg && vmsg->type == NGTCP2_VMSG_TYPE_STREAM && ((stream_blocked && *pfrc == ((void *)0)) || (send_stream && !(vmsg->stream.strm->flags & 2U) && ndatalen < datalen && ndatalen == wdatalen))) {
    strm = vmsg->stream.strm;
    if (conn_should_send_data_blocked(conn)) {
      rv = ngtcp2_frame_chain_objalloc_new(&nfrc, &conn->frc_objalloc);
      if (rv != 0) {
        ((void)(sizeof(((ngtcp2_err_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal(rv)) { } else __assert_fail("ngtcp2_err_is_fatal(rv)", __FILE__, 4500, __PRETTY_FUNCTION__); }));
        return rv;
      }
      nfrc->fr.data_blocked = (ngtcp2_data_blocked){ 20U, conn->tx.offset };
      rv = conn_ppe_write_frame_hd_log(conn, ppe, &hd_logged, hd, &nfrc->fr);
      if (rv != 0) {
        ((void)(sizeof(((-202 == rv) ? 1 : 0))), __c_stmt_expr({ if (-202 == rv) { } else __assert_fail("NGTCP2_ERR_NOBUF == rv", __FILE__, 4512, __PRETTY_FUNCTION__); }));
        ngtcp2_frame_chain_objalloc_del(nfrc, &conn->frc_objalloc, conn->mem);
        strm->flags |= 131072U;
        rv = ngtcp2_conn_tx_strmq_push_if_not(conn, strm);
        if (rv != 0) {
          return rv;
        }
      } else {
        *pfrc = nfrc;
        pfrc = &(*pfrc)->next;
        pkt_empty = 0;
        rtb_entry_flags |= 4U | 256U | 2U;
        conn->tx.last_blocked_offset = conn->tx.max_offset;
      }
    }
    if (strm_should_send_stream_data_blocked(strm)) {
      rv = ngtcp2_frame_chain_objalloc_new(&nfrc, &conn->frc_objalloc);
      if (rv != 0) {
        ((void)(sizeof(((ngtcp2_err_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal(rv)) { } else __assert_fail("ngtcp2_err_is_fatal(rv)", __FILE__, 4539, __PRETTY_FUNCTION__); }));
        return rv;
      }
      nfrc->fr.stream_data_blocked = (ngtcp2_stream_data_blocked){ 21U, strm->stream_id, strm->tx.max_offset };
      rv = conn_ppe_write_frame_hd_log(conn, ppe, &hd_logged, hd, &nfrc->fr);
      if (rv != 0) {
        ((void)(sizeof(((-202 == rv) ? 1 : 0))), __c_stmt_expr({ if (-202 == rv) { } else __assert_fail("NGTCP2_ERR_NOBUF == rv", __FILE__, 4552, __PRETTY_FUNCTION__); }));
        ngtcp2_frame_chain_objalloc_del(nfrc, &conn->frc_objalloc, conn->mem);
        strm->flags |= 131072U;
        rv = ngtcp2_conn_tx_strmq_push_if_not(conn, strm);
        if (rv != 0) {
          return rv;
        }
      } else {
        *pfrc = nfrc;
        pfrc = &(*pfrc)->next;
        pkt_empty = 0;
        rtb_entry_flags |= 4U | 256U | 2U;
        strm->tx.last_blocked_offset = strm->tx.max_offset;
      }
    }
  }
  if (*pfrc == ((void *)0) && send_datagram && left >= ngtcp2_pkt_datagram_framelen((size_t)datalen)) {
    if (conn->callbacks.ack_datagram || conn->callbacks.lost_datagram) {
      rv = ngtcp2_frame_chain_objalloc_new(&nfrc, &conn->frc_objalloc);
      if (rv != 0) {
        ((void)(sizeof(((ngtcp2_err_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal(rv)) { } else __assert_fail("ngtcp2_err_is_fatal(rv)", __FILE__, 4582, __PRETTY_FUNCTION__); }));
        return rv;
      }
      nfrc->fr.datagram.type = 49U;
      nfrc->fr.datagram.dgram_id = vmsg->datagram.dgram_id;
      nfrc->fr.datagram.datacnt = vmsg->datagram.datacnt;
      nfrc->fr.datagram.data = (ngtcp2_vec *)vmsg->datagram.data;
      rv = conn_ppe_write_frame_hd_log(conn, ppe, &hd_logged, hd, &nfrc->fr);
      ((void)(sizeof(((rv == 0) ? 1 : 0))), __c_stmt_expr({ if (rv == 0) { } else __assert_fail("rv == 0", __FILE__, 4592, __PRETTY_FUNCTION__); }));
      nfrc->fr.datagram.datacnt = 0;
      nfrc->fr.datagram.data = ((void *)0);
      *pfrc = nfrc;
      pfrc = &(*pfrc)->next;
    } else {
      lfr.datagram.type = 49U;
      lfr.datagram.datacnt = vmsg->datagram.datacnt;
      lfr.datagram.data = (ngtcp2_vec *)vmsg->datagram.data;
      rv = conn_ppe_write_frame_hd_log(conn, ppe, &hd_logged, hd, &lfr);
      ((void)(sizeof(((rv == 0) ? 1 : 0))), __c_stmt_expr({ if (rv == 0) { } else __assert_fail("rv == 0", __FILE__, 4609, __PRETTY_FUNCTION__); }));
    }
    pkt_empty = 0;
    rtb_entry_flags |= 4U | 256U | 64U;
    if (vmsg->datagram.paccepted) {
      *vmsg->datagram.paccepted = 1;
    }
  } else {
    send_datagram = 0;
  }
  if (pkt_empty) {
    if (*pfrc == ((void *)0) && rv == 0 && stream_blocked && (write_more || !require_padding) && ngtcp2_conn_get_max_data_left2(conn)) {
      if (write_more) {
        conn->pkt.pfrc = pfrc;
        conn->pkt.pkt_empty = pkt_empty;
        conn->pkt.rtb_entry_flags = rtb_entry_flags;
        conn->pkt.hd_logged = hd_logged;
        conn->pkt.require_padding = require_padding;
        conn->flags |= 4096U;
      } else {
        conn_reset_ppe_pending(conn);
      }
      return -208;
    }
    keep_alive_expired = type == NGTCP2_PKT_1RTT && conn_keep_alive_expired(conn, ts);
    if (conn->pktns.rtb.probe_pkt_left == 0 && !keep_alive_expired && !require_padding) {
      conn_reset_ppe_pending(conn);
      return 0;
    }
  } else
    if (write_more) {
      conn->pkt.pfrc = pfrc;
      conn->pkt.pkt_empty = pkt_empty;
      conn->pkt.rtb_entry_flags = rtb_entry_flags;
      conn->pkt.hd_logged = hd_logged;
      conn->pkt.require_padding = require_padding;
      conn->flags |= 4096U;
      ((void)(sizeof(((vmsg) ? 1 : 0))), __c_stmt_expr({ if (vmsg) { } else __assert_fail("vmsg", __FILE__, 4664, __PRETTY_FUNCTION__); }));
      switch (vmsg->type) {
      case NGTCP2_VMSG_TYPE_STREAM:
        if (send_stream) {
          if (ngtcp2_ppe_left(ppe)) {
            return -230;
          }
          break;
        }
      if (*pfrc == ((void *)0) && ngtcp2_conn_get_max_data_left2(conn) && stream_blocked) {
        return -208;
      }
      if (vmsg->stream.strm->flags & 2U) {
        return -219;
      }
      break;
      case NGTCP2_VMSG_TYPE_DATAGRAM:
        if (send_datagram && ngtcp2_ppe_left(ppe)) {
          return -230;
        }
      break;
      default:
        ngtcp2_unreachable_fail("ngtcp2_conn.c", 4696, __func__);
      }
    }
  if (!(rtb_entry_flags & 4U)) {
    if (ngtcp2_tstamp_elapsed(pktns->tx.non_ack_pkt_start_ts, cstat->smoothed_rtt, ts) || keep_alive_expired || conn->pktns.rtb.probe_pkt_left) {
      lfr.ping.type = 1U;
      rv = conn_ppe_write_frame_hd_log(conn, ppe, &hd_logged, hd, &lfr);
      if (rv != 0) {
        ((void)(sizeof(((rv == -202) ? 1 : 0))), __c_stmt_expr({ if (rv == -202) { } else __assert_fail("rv == NGTCP2_ERR_NOBUF", __FILE__, 4708, __PRETTY_FUNCTION__); }));
        ((void)(sizeof(((!pkt_empty) ? 1 : 0))), __c_stmt_expr({ if (!pkt_empty) { } else __assert_fail("!pkt_empty", __FILE__, 4712, __PRETTY_FUNCTION__); }));
      } else {
        rtb_entry_flags |= 4U | 256U;
        if (conn->pktns.rtb.probe_pkt_left) {
          rtb_entry_flags |= 1U;
        }
        pktns->tx.non_ack_pkt_start_ts = (18446744073709551615UL);
      }
    } else
      if (pktns->tx.non_ack_pkt_start_ts == (18446744073709551615UL)) {
        pktns->tx.non_ack_pkt_start_ts = ts;
      }
  } else {
    pktns->tx.non_ack_pkt_start_ts = (18446744073709551615UL);
  }
  if ((flags & (8U)) && (rtb_entry_flags & 4U)) {
    lfr.padding.len = ngtcp2_ppe_padding_size(ppe, destlen);
  } else
    if (require_padding) {
      lfr.padding.len = conn_dgram_padding(conn, ppe);
    } else {
      lfr.padding.len = ngtcp2_ppe_padding_size(ppe, min_pktlen);
      min_padded = 1;
    }
  if (lfr.padding.len) {
    if (!min_padded || (rtb_entry_flags & 4U)) {
      padded = 1;
    }
    lfr.padding.type = 0U;
    if (!hd_logged) {
      hd_logged = 1;
      ngtcp2_log_tx_pkt_hd(&conn->log, hd);
      ngtcp2_qlog_pkt_sent_start(&conn->qlog);
    }
    ngtcp2_log_tx_fr(&conn->log, hd, &lfr);
    ngtcp2_qlog_write_frame(&conn->qlog, &lfr);
  }
  nwrite = ngtcp2_ppe_final(ppe, ((void *)0));
  if (nwrite < 0) {
    ((void)(sizeof(((ngtcp2_err_is_fatal((int)nwrite)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal((int)nwrite)) { } else __assert_fail("ngtcp2_err_is_fatal((int)nwrite)", __FILE__, 4759, __PRETTY_FUNCTION__); }));
    return nwrite;
  }
  ++cc->ckm->use_count;
  ngtcp2_qlog_pkt_sent_end(&conn->qlog, hd, (size_t)nwrite);
  if ((rtb_entry_flags & 4U) || padded) {
    if (pi) {
      conn_handle_tx_ecn(conn, pi, &rtb_entry_flags, pktns, hd, ts);
    }
    rv = ngtcp2_rtb_entry_objalloc_new(&ent, hd, ((void *)0), ts, (size_t)nwrite, rtb_entry_flags, &conn->rtb_entry_objalloc);
    if (rv != 0) {
      ((void)(sizeof(((ngtcp2_err_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal(rv)) { } else __assert_fail("ngtcp2_err_is_fatal(rv)", __FILE__, 4778, __PRETTY_FUNCTION__); }));
      return rv;
    }
    if (*pfrc != pktns->tx.frq) {
      ent->frc = pktns->tx.frq;
      pktns->tx.frq = *pfrc;
      *pfrc = ((void *)0);
    }
    rv = conn_on_pkt_sent(conn, pktns, ent);
    if (rv != 0) {
      ((void)(sizeof(((ngtcp2_err_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal(rv)) { } else __assert_fail("ngtcp2_err_is_fatal(rv)", __FILE__, 4790, __PRETTY_FUNCTION__); }));
      ngtcp2_rtb_entry_objalloc_del(ent, &conn->rtb_entry_objalloc, &conn->frc_objalloc, conn->mem);
      return rv;
    }
    if ((rtb_entry_flags & 4U) && (conn->flags & 8192U)) {
      conn_restart_timer_on_write(conn, ts);
    }
  } else
    if (pi && conn->tx.ecn.state == NGTCP2_ECN_STATE_CAPABLE) {
      conn_handle_tx_ecn(conn, pi, ((void *)0), pktns, hd, ts);
    }
  conn_reset_ppe_pending(conn);
  if (pktns->rtb.probe_pkt_left && (rtb_entry_flags & 4U)) {
    .-pktns->rtb.probe_pkt_left;
    do {
      if ((!(&conn->log)->log_write && !(&conn->log)->log_printf) || !((&conn->log)->events & (NGTCP2_LOG_EVENT_CON))) {
        break;
      }
      do {
        size_t log_nwrite;
        do {
          char * fmt_destp = (char *)(((&conn->log))->buf);
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
          (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((&conn->log))), 8))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((&conn->log)))->scid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_CON))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("probe pkt size=")));
          (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), ((nwrite)));
          *fmt_destp = '\x00';
          *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((&conn->log))->buf));
        } while (0);
        if (((&conn->log))->log_write) {
          ((&conn->log))->log_write(((&conn->log))->user_data, ((&conn->log))->buf, log_nwrite);
        } else {
          ((&conn->log))->log_printf(((&conn->log))->user_data, "%s", ((&conn->log))->buf);
        }
      } while (0);
    } while (0);
  }
  conn_update_keep_alive_last_ts(conn, ts);
  conn->dcid.current.bytes_sent += (uint64_t)nwrite;
  conn->tx.pacing.pktlen += (size_t)nwrite;
  ++conn->cstat.pkt_sent;
  conn->cstat.bytes_sent += (uint64_t)nwrite;
  ngtcp2_qlog_metrics_updated(&conn->qlog, &conn->cstat);
  ++pktns->tx.last_pkt_num;
  return nwrite;
}

c_fn ngtcp2_ssize ngtcp2_conn_write_single_frame_pkt(ngtcp2_conn * conn, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, uint8_t type, uint8_t flags, const ngtcp2_cid * dcid, ngtcp2_frame * fr, uint16_t rtb_entry_flags, const ngtcp2_path * path, ngtcp2_tstamp ts) {
  int rv;
  ngtcp2_ppe ppe;
  ngtcp2_pkt_hd hd;
  ngtcp2_frame lfr;
  ngtcp2_ssize nwrite;
  ngtcp2_crypto_cc cc;
  ngtcp2_pktns * pktns;
  uint8_t hd_flags;
  ngtcp2_rtb_entry * rtbent;
  int padded = 0;
  const ngtcp2_cid * scid;
  uint32_t version;
  switch (type) {
  case NGTCP2_PKT_INITIAL:
    pktns = conn->in_pktns;
  hd_flags = conn_pkt_flags_long(conn);
  scid = &conn->oscid;
  version = conn->negotiated_version ? conn->negotiated_version : conn->client_chosen_version;
  if (version == conn->client_chosen_version) {
    cc.ckm = pktns->crypto.tx.ckm;
    cc.hp_ctx = pktns->crypto.tx.hp_ctx;
  } else {
    ((void)(sizeof(((version == conn->vneg.version) ? 1 : 0))), __c_stmt_expr({ if (version == conn->vneg.version) { } else __assert_fail("version == conn->vneg.version", __FILE__, 4858, __PRETTY_FUNCTION__); }));
    cc.ckm = conn->vneg.tx.ckm;
    cc.hp_ctx = conn->vneg.tx.hp_ctx;
  }
  break;
  case NGTCP2_PKT_HANDSHAKE:
    pktns = conn->hs_pktns;
  hd_flags = conn_pkt_flags_long(conn);
  scid = &conn->oscid;
  version = conn->negotiated_version;
  cc.ckm = pktns->crypto.tx.ckm;
  cc.hp_ctx = pktns->crypto.tx.hp_ctx;
  break;
  case NGTCP2_PKT_1RTT:
    pktns = &conn->pktns;
  hd_flags = conn_pkt_flags_short(conn);
  scid = ((void *)0);
  version = conn->negotiated_version;
  cc.ckm = pktns->crypto.tx.ckm;
  cc.hp_ctx = pktns->crypto.tx.hp_ctx;
  rv = conn_handle_skip_pkt(conn, pktns, ts);
  if (rv != 0) {
    return rv;
  }
  break;
  default:
    ngtcp2_unreachable_fail("ngtcp2_conn.c", 4888, __func__);
  }
  cc.aead = pktns->crypto.ctx.aead;
  cc.hp = pktns->crypto.ctx.hp;
  cc.encrypt = conn->callbacks.encrypt;
  cc.hp_mask = conn->callbacks.hp_mask;
  ngtcp2_pkt_hd_init(&hd, hd_flags, type, dcid, scid, pktns->tx.last_pkt_num + 1, pktns_select_pkt_numlen(pktns), version);
  ngtcp2_ppe_init(&ppe, dest, destlen, 0, &cc);
  rv = ngtcp2_ppe_encode_hd(&ppe, &hd);
  if (rv != 0) {
    ((void)(sizeof(((-202 == rv) ? 1 : 0))), __c_stmt_expr({ if (-202 == rv) { } else __assert_fail("NGTCP2_ERR_NOBUF == rv", __FILE__, 4904, __PRETTY_FUNCTION__); }));
    return 0;
  }
  ngtcp2_log_tx_pkt_hd(&conn->log, &hd);
  ngtcp2_qlog_pkt_sent_start(&conn->qlog);
  rv = conn_ppe_write_frame(conn, &ppe, &hd, fr);
  if (rv != 0) {
    ((void)(sizeof(((-202 == rv) ? 1 : 0))), __c_stmt_expr({ if (-202 == rv) { } else __assert_fail("NGTCP2_ERR_NOBUF == rv", __FILE__, 4913, __PRETTY_FUNCTION__); }));
    return 0;
  }
  lfr.padding.type = 0U;
  if (flags & 4U) {
    lfr.padding.len = ngtcp2_ppe_dgram_padding_size(&ppe, destlen);
  } else
    if (flags & 1U) {
      lfr.padding.len = conn_dgram_padding(conn, &ppe);
    } else {
      switch (fr->hd.type) {
      case 26U:
      case 27U:
        if (!conn->server || destlen >= 1200) {
          lfr.padding.len = conn_dgram_padding(conn, &ppe);
        } else {
          lfr.padding.len = 0;
        }
      break;
      default:
        lfr.padding.len = ngtcp2_ppe_padding_size(&ppe, conn_min_pktlen(conn));
      }
    }
  if (lfr.padding.len) {
    padded = 1;
    ngtcp2_log_tx_fr(&conn->log, &hd, &lfr);
    ngtcp2_qlog_write_frame(&conn->qlog, &lfr);
  }
  nwrite = ngtcp2_ppe_final(&ppe, ((void *)0));
  if (nwrite < 0) {
    return nwrite;
  }
  if (type == NGTCP2_PKT_1RTT) {
    ++cc.ckm->use_count;
  }
  ngtcp2_qlog_pkt_sent_end(&conn->qlog, &hd, (size_t)nwrite);
  switch (fr->hd.type) {
  case 2U:
  case 3U:
    ngtcp2_acktr_commit_ack(&pktns->acktr);
  ngtcp2_acktr_add_ack(&pktns->acktr, hd.pkt_num, fr->ack.largest_ack);
  if (type == NGTCP2_PKT_1RTT) {
    conn_handle_unconfirmed_key_update_from_remote(conn, fr->ack.largest_ack, ts);
  }
  if (!(flags & (4U | 1U))) {
    padded = 0;
  }
  break;
  case 28U:
  case 29U:
    padded = 0;
  break;
  }
  if (((rtb_entry_flags & 4U) || padded) && (!path || ngtcp2_path_eq(&conn->dcid.current.ps.path, path))) {
    if (pi && (conn->tx.ecn.state == NGTCP2_ECN_STATE_CAPABLE || !(rtb_entry_flags & 128U))) {
      conn_handle_tx_ecn(conn, pi, &rtb_entry_flags, pktns, &hd, ts);
    }
    rv = ngtcp2_rtb_entry_objalloc_new(&rtbent, &hd, ((void *)0), ts, (size_t)nwrite, rtb_entry_flags, &conn->rtb_entry_objalloc);
    if (rv != 0) {
      return rv;
    }
    rv = conn_on_pkt_sent(conn, pktns, rtbent);
    if (rv != 0) {
      ngtcp2_rtb_entry_objalloc_del(rtbent, &conn->rtb_entry_objalloc, &conn->frc_objalloc, conn->mem);
      return rv;
    }
    if (rtb_entry_flags & 4U) {
      if (conn->flags & 8192U) {
        conn_restart_timer_on_write(conn, ts);
      }
      if (pktns->rtb.probe_pkt_left && path && ngtcp2_path_eq(&conn->dcid.current.ps.path, path)) {
        .-pktns->rtb.probe_pkt_left;
        do {
          if ((!(&conn->log)->log_write && !(&conn->log)->log_printf) || !((&conn->log)->events & (NGTCP2_LOG_EVENT_CON))) {
            break;
          }
          do {
            size_t log_nwrite;
            do {
              char * fmt_destp = (char *)(((&conn->log))->buf);
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
              (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((&conn->log))), 8))));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((&conn->log)))->scid)));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_CON))))));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("probe pkt size=")));
              (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), ((nwrite)));
              *fmt_destp = '\x00';
              *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((&conn->log))->buf));
            } while (0);
            if (((&conn->log))->log_write) {
              ((&conn->log))->log_write(((&conn->log))->user_data, ((&conn->log))->buf, log_nwrite);
            } else {
              ((&conn->log))->log_printf(((&conn->log))->user_data, "%s", ((&conn->log))->buf);
            }
          } while (0);
        } while (0);
      }
    }
  } else
    if (pi && conn->tx.ecn.state == NGTCP2_ECN_STATE_CAPABLE) {
      conn_handle_tx_ecn(conn, pi, ((void *)0), pktns, &hd, ts);
    }
  if (path && ngtcp2_path_eq(&conn->dcid.current.ps.path, path)) {
    conn_update_keep_alive_last_ts(conn, ts);
  }
  if (!padded) {
    switch (fr->hd.type) {
    case 2U:
    case 3U:
      break;
    default:
      conn->tx.pacing.pktlen += (size_t)nwrite;
    }
  } else {
    conn->tx.pacing.pktlen += (size_t)nwrite;
  }
  ++conn->cstat.pkt_sent;
  conn->cstat.bytes_sent += (uint64_t)nwrite;
  ngtcp2_qlog_metrics_updated(&conn->qlog, &conn->cstat);
  ++pktns->tx.last_pkt_num;
  return nwrite;
}

c_fn static void conn_process_early_rtb(ngtcp2_conn * conn) {
  ngtcp2_rtb_entry * ent;
  ngtcp2_rtb * rtb = &conn->pktns.rtb;
  ngtcp2_ksl_it it;
  for (it = ngtcp2_rtb_head(rtb); !ngtcp2_ksl_it_end(&it); ngtcp2_ksl_it_next(&it)) {
    ent = ngtcp2_ksl_it_get(&it);
    if ((ent->hd.flags & 1U) == 0 || ent->hd.type != NGTCP2_PKT_0RTT) {
      continue;
    }
    ent->hd.flags &= (uint8_t)~1U;
    ent->hd.type = NGTCP2_PKT_1RTT;
  }
}

c_fn static int conn_handshake_remnants_left(const ngtcp2_conn * conn) {
  const ngtcp2_pktns * in_pktns = conn->in_pktns;
  const ngtcp2_pktns * hs_pktns = conn->hs_pktns;
  return !conn_is_tls_handshake_completed(conn) || (in_pktns && (in_pktns->rtb.num_pto_eliciting || !ngtcp2_strm_streamfrq_empty(&in_pktns->crypto.strm))) || (hs_pktns && (hs_pktns->rtb.num_pto_eliciting || !ngtcp2_strm_streamfrq_empty(&hs_pktns->crypto.strm)));
}

c_fn static int conn_enqueue_retire_connection_id(ngtcp2_conn * conn, uint64_t seq) {
  ngtcp2_pktns * pktns = &conn->pktns;
  ngtcp2_frame_chain * nfrc;
  int rv;
  rv = ngtcp2_frame_chain_objalloc_new(&nfrc, &conn->frc_objalloc);
  if (rv != 0) {
    return rv;
  }
  nfrc->fr.retire_connection_id = (ngtcp2_retire_connection_id){ 25U, seq };
  nfrc->next = pktns->tx.frq;
  pktns->tx.frq = nfrc;
  return 0;
}

c_fn static int dcidtr_on_retire(ngtcp2_dcid * dcid, void * user_data) {
  int rv;
  if (dcid->flags & 4U) {
    rv = conn_call_deactivate_dcid(user_data, dcid);
    if (rv != 0) {
      return rv;
    }
  }
  return conn_enqueue_retire_connection_id(user_data, dcid->seq);
}

c_fn static int conn_retire_active_dcid(ngtcp2_conn * conn, const ngtcp2_dcid * dcid, ngtcp2_tstamp ts) {
  int rv;
  ((void)(sizeof(((dcid->cid.datalen) ? 1 : 0))), __c_stmt_expr({ if (dcid->cid.datalen) { } else __assert_fail("dcid->cid.datalen", __FILE__, 5140, __PRETTY_FUNCTION__); }));
  rv = ngtcp2_dcidtr_retire_active_dcid(&conn->dcid.dtr, dcid, ts, dcidtr_on_deactivate, conn);
  if (rv != 0) {
    return rv;
  }
  return conn_enqueue_retire_connection_id(conn, dcid->seq);
}

c_fn static int conn_bind_dcid(ngtcp2_conn * conn, ngtcp2_dcid * * pdcid, const ngtcp2_path * path, ngtcp2_tstamp ts) {
  ((void)(sizeof(((!ngtcp2_path_eq(&conn->dcid.current.ps.path, path)) ? 1 : 0))), __c_stmt_expr({ if (!ngtcp2_path_eq(&conn->dcid.current.ps.path, path)) { } else __assert_fail("!ngtcp2_path_eq(&conn->dcid.current.ps.path, path)", __FILE__, 5169, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((!conn->pv || !ngtcp2_path_eq(&conn->pv->dcid.ps.path, path)) ? 1 : 0))), __c_stmt_expr({ if (!conn->pv || !ngtcp2_path_eq(&conn->pv->dcid.ps.path, path)) { } else __assert_fail("!conn->pv || !ngtcp2_path_eq(&conn->pv->dcid.ps.path, path)", __FILE__, 5170, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((!conn->pv || !(conn->pv->flags & 4U) || !ngtcp2_path_eq(&conn->pv->fallback_dcid.ps.path, path)) ? 1 : 0))), __c_stmt_expr({ if (!conn->pv || !(conn->pv->flags & 4U) || !ngtcp2_path_eq(&conn->pv->fallback_dcid.ps.path, path)) { } else __assert_fail("!conn->pv || !(conn->pv->flags & NGTCP2_PV_FLAG_FALLBACK_PRESENT) || !ngtcp2_path_eq(&conn->pv->fallback_dcid.ps.path, path)", __FILE__, 5172, __PRETTY_FUNCTION__); }));
  *pdcid = ngtcp2_dcidtr_find_bound_dcid(&conn->dcid.dtr, path);
  if (*pdcid) {
    return 0;
  }
  if (conn->dcid.current.cid.datalen == 0) {
    *pdcid = ngtcp2_dcidtr_bind_zerolen_dcid(&conn->dcid.dtr, path);
    return 0;
  }
  if (ngtcp2_dcidtr_unused_empty(&conn->dcid.dtr)) {
    return -227;
  }
  return ngtcp2_dcidtr_bind_dcid(&conn->dcid.dtr, pdcid, path, ts, dcidtr_on_retire, conn);
}

c_fn static int conn_start_pmtud(ngtcp2_conn * conn) {
  int rv;
  size_t hard_max_udp_payload_size;
  ((void)(sizeof(((!conn->local.settings.no_pmtud) ? 1 : 0))), __c_stmt_expr({ if (!conn->local.settings.no_pmtud) { } else __assert_fail("!conn->local.settings.no_pmtud", __FILE__, 5197, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((!conn->pmtud) ? 1 : 0))), __c_stmt_expr({ if (!conn->pmtud) { } else __assert_fail("!conn->pmtud", __FILE__, 5198, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((conn_is_tls_handshake_completed(conn)) ? 1 : 0))), __c_stmt_expr({ if (conn_is_tls_handshake_completed(conn)) { } else __assert_fail("conn_is_tls_handshake_completed(conn)", __FILE__, 5199, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((conn->remote.transport_params) ? 1 : 0))), __c_stmt_expr({ if (conn->remote.transport_params) { } else __assert_fail("conn->remote.transport_params", __FILE__, 5200, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((conn->remote.transport_params->max_udp_payload_size >= 1200) ? 1 : 0))), __c_stmt_expr({ if (conn->remote.transport_params->max_udp_payload_size >= 1200) { } else __assert_fail("conn->remote.transport_params->max_udp_payload_size >= NGTCP2_MAX_UDP_PAYLOAD_SIZE", __FILE__, 5202, __PRETTY_FUNCTION__); }));
  hard_max_udp_payload_size = (size_t)ngtcp2_min_unsigned_long_int((conn->remote.transport_params->max_udp_payload_size), ((uint64_t)conn->local.settings.max_tx_udp_payload_size));
  rv = ngtcp2_pmtud_new(&conn->pmtud, conn->dcid.current.max_udp_payload_size, hard_max_udp_payload_size, conn->pktns.tx.last_pkt_num + 1, conn->local.settings.pmtud_probes, conn->local.settings.pmtud_probeslen, conn->mem);
  if (rv != 0) {
    return rv;
  }
  if (ngtcp2_pmtud_finished(conn->pmtud)) {
    ngtcp2_conn_stop_pmtud(conn);
  }
  return 0;
}

c_fn int ngtcp2_conn_start_pmtud(ngtcp2_conn * conn) {
  return conn_start_pmtud(conn);
}

c_fn void ngtcp2_conn_stop_pmtud(ngtcp2_conn * conn) {
  if (!conn->pmtud) {
    return;
  }
  ngtcp2_pmtud_del(conn->pmtud);
  conn->pmtud = ((void *)0);
}

c_fn static ngtcp2_ssize conn_write_pmtud_probe(ngtcp2_conn * conn, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, ngtcp2_tstamp ts) {
  size_t probelen;
  ngtcp2_ssize nwrite;
  ngtcp2_frame lfr;
  ((void)(sizeof(((conn->pmtud) ? 1 : 0))), __c_stmt_expr({ if (conn->pmtud) { } else __assert_fail("conn->pmtud", __FILE__, 5245, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((!ngtcp2_pmtud_finished(conn->pmtud)) ? 1 : 0))), __c_stmt_expr({ if (!ngtcp2_pmtud_finished(conn->pmtud)) { } else __assert_fail("!ngtcp2_pmtud_finished(conn->pmtud)", __FILE__, 5246, __PRETTY_FUNCTION__); }));
  if (!ngtcp2_pmtud_require_probe(conn->pmtud)) {
    return 0;
  }
  probelen = ngtcp2_pmtud_probelen(conn->pmtud);
  if (probelen > destlen) {
    return 0;
  }
  do {
    if ((!(&conn->log)->log_write && !(&conn->log)->log_printf) || !((&conn->log)->events & (NGTCP2_LOG_EVENT_CON))) {
      break;
    }
    do {
      size_t log_nwrite;
      do {
        char * fmt_destp = (char *)(((&conn->log))->buf);
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
        (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((&conn->log))), 8))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((&conn->log)))->scid)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_CON))))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("sending PMTUD probe packet len=")));
        (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((probelen)));
        *fmt_destp = '\x00';
        *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((&conn->log))->buf));
      } while (0);
      if (((&conn->log))->log_write) {
        ((&conn->log))->log_write(((&conn->log))->user_data, ((&conn->log))->buf, log_nwrite);
      } else {
        ((&conn->log))->log_printf(((&conn->log))->user_data, "%s", ((&conn->log))->buf);
      }
    } while (0);
  } while (0);
  lfr.ping.type = 1U;
  nwrite = ngtcp2_conn_write_single_frame_pkt(conn, pi, dest, probelen, NGTCP2_PKT_1RTT, 4U, &conn->dcid.current.cid, &lfr, 4U | 256U | 128U, ((void *)0), ts);
  if (nwrite < 0) {
    return nwrite;
  }
  ((void)(sizeof(((nwrite) ? 1 : 0))), __c_stmt_expr({ if (nwrite) { } else __assert_fail("nwrite", __FILE__, 5272, __PRETTY_FUNCTION__); }));
  ngtcp2_pmtud_probe_sent(conn->pmtud, ngtcp2_conn_compute_pto(conn, &conn->pktns), ts);
  return nwrite;
}

c_fn static int conn_stop_pv(ngtcp2_conn * conn, ngtcp2_tstamp ts) {
  int rv = 0;
  ngtcp2_pv * pv = conn->pv;
  if (pv == ((void *)0)) {
    return 0;
  }
  if (pv->dcid.cid.datalen && pv->dcid.seq != conn->dcid.current.seq && !(pv->flags & 64U) && (!(pv->flags & 4U) || !(pv->flags & 32U) || pv->dcid.seq != pv->fallback_dcid.seq)) {
    if (conn->dcid.retire_prior_to > pv->dcid.seq) {
      rv = conn_retire_active_dcid(conn, &pv->dcid, ts);
    } else {
      rv = ngtcp2_dcidtr_push_bound_dcid(&conn->dcid.dtr, &pv->dcid, ts, dcidtr_on_retire, conn);
    }
    if (rv != 0) {
      goto fin;
    }
  }
  if ((pv->flags & 4U) && !(pv->flags & 32U) && pv->fallback_dcid.cid.datalen && pv->fallback_dcid.seq != conn->dcid.current.seq && pv->fallback_dcid.seq != pv->dcid.seq) {
    if (conn->dcid.retire_prior_to > pv->fallback_dcid.seq) {
      rv = conn_retire_active_dcid(conn, &pv->fallback_dcid, ts);
    } else {
      rv = ngtcp2_dcidtr_push_bound_dcid(&conn->dcid.dtr, &pv->fallback_dcid, ts, dcidtr_on_retire, conn);
    }
    if (rv != 0) {
      goto fin;
    }
  }
  fin:
  ngtcp2_pv_del(pv);
  conn->pv = ((void *)0);
  return rv;
}

c_fn static int conn_abort_pv(ngtcp2_conn * conn, ngtcp2_tstamp ts) {
  ngtcp2_pv * pv = conn->pv;
  int rv;
  ((void)(sizeof(((pv) ? 1 : 0))), __c_stmt_expr({ if (pv) { } else __assert_fail("pv", __FILE__, 5359, __PRETTY_FUNCTION__); }));
  if (!(pv->flags & 1U)) {
    rv = conn_call_path_validation(conn, pv, NGTCP2_PATH_VALIDATION_RESULT_ABORTED);
    if (rv != 0) {
      return rv;
    }
  }
  return conn_stop_pv(conn, ts);
}

c_fn static size_t conn_shape_udp_payload(const ngtcp2_conn * conn, const ngtcp2_dcid * dcid, size_t payloadlen) {
  if (conn->remote.transport_params && conn->remote.transport_params->max_udp_payload_size) {
    ((void)(sizeof(((conn->remote.transport_params->max_udp_payload_size >= 1200) ? 1 : 0))), __c_stmt_expr({ if (conn->remote.transport_params->max_udp_payload_size >= 1200) { } else __assert_fail("conn->remote.transport_params->max_udp_payload_size >= NGTCP2_MAX_UDP_PAYLOAD_SIZE", __FILE__, 5378, __PRETTY_FUNCTION__); }));
    payloadlen = (size_t)ngtcp2_min_unsigned_long_int(((uint64_t)payloadlen), (conn->remote.transport_params->max_udp_payload_size));
  }
  payloadlen = ngtcp2_min_unsigned_long_int((payloadlen), (conn->local.settings.max_tx_udp_payload_size));
  if (conn->local.settings.no_tx_udp_payload_size_shaping) {
    return payloadlen;
  }
  return ngtcp2_min_unsigned_long_int((payloadlen), (dcid->max_udp_payload_size));
}

c_proto static void conn_reset_congestion_state(ngtcp2_conn * conn, ngtcp2_tstamp ts);

c_fn static int conn_on_path_validation_failed(ngtcp2_conn * conn, ngtcp2_pv * pv, ngtcp2_tstamp ts) {
  ngtcp2_pv * npv = ((void *)0);
  int rv;
  if (!(pv->flags & 1U)) {
    rv = conn_call_path_validation(conn, pv, NGTCP2_PATH_VALIDATION_RESULT_FAILURE);
    if (rv != 0) {
      return rv;
    }
  }
  if (ngtcp2_path_eq(&pv->dcid.ps.path, &conn->dcid.current.ps.path)) {
    pv->dcid.bytes_recv = conn->dcid.current.bytes_recv;
    pv->dcid.bytes_sent = conn->dcid.current.bytes_sent;
  }
  if (pv->flags & 4U) {
    if (ngtcp2_path_eq(&pv->fallback_dcid.ps.path, &conn->dcid.current.ps.path)) {
      pv->fallback_dcid.bytes_recv = conn->dcid.current.bytes_recv;
      pv->fallback_dcid.bytes_sent = conn->dcid.current.bytes_sent;
    }
    ngtcp2_dcid_copy(&conn->dcid.current, &pv->fallback_dcid);
    conn_reset_congestion_state(conn, ts);
    conn_reset_ecn_validation_state(conn);
    ngtcp2_conn_stop_pmtud(conn);
    if (conn->dcid.current.flags & 1U) {
      if (!conn->local.settings.no_pmtud) {
        rv = ngtcp2_conn_start_pmtud(conn);
        if (rv != 0) {
          return rv;
        }
      }
    } else
      if (conn->server) {
        rv = ngtcp2_pv_new(&npv, &conn->dcid.current, conn_compute_pv_timeout(conn), 0U, &conn->log, conn->mem);
        if (rv != 0) {
          return rv;
        }
      }
  }
  rv = conn_stop_pv(conn, ts);
  if (rv != 0) {
    ngtcp2_pv_del(npv);
    return rv;
  }
  conn->pv = npv;
  return conn_call_begin_path_validation(conn, conn->pv);
}

c_fn static ngtcp2_ssize conn_write_path_challenge(ngtcp2_conn * conn, ngtcp2_path * path, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, ngtcp2_tstamp ts) {
  ngtcp2_ssize nwrite;
  ngtcp2_tstamp expiry;
  ngtcp2_pv * pv = conn->pv;
  ngtcp2_frame lfr;
  ngtcp2_duration timeout;
  ngtcp2_duration initial_pto;
  uint8_t flags;
  uint64_t tx_left;
  int rv;
  if (ngtcp2_pv_validation_timed_out(pv, ts)) {
    do {
      if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PTV)))) {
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
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PTV)))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("path validation was timed out"))));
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
    rv = conn_on_path_validation_failed(conn, pv, ts);
    if (rv != 0) {
      return rv;
    }
    if (path) {
      ngtcp2_path_copy(path, &conn->dcid.current.ps.path);
    }
    return 0;
  }
  ngtcp2_pv_handle_entry_expiry(pv, ts);
  if (!ngtcp2_pv_should_send_probe(pv)) {
    return 0;
  }
  destlen = ngtcp2_min_unsigned_long_int((destlen), (1200));
  if (conn->server) {
    if (!(pv->dcid.flags & 1U)) {
      tx_left = conn_server_tx_left(conn, &pv->dcid);
      destlen = (size_t)ngtcp2_min_unsigned_long_int(((uint64_t)destlen), (tx_left));
      if (destlen == 0) {
        return 0;
      }
    }
    if (destlen < 1200) {
      flags = 1U;
    } else {
      flags = 0U;
    }
  } else {
    flags = 0U;
  }
  rv = conn_handle_skip_pkt(conn, &conn->pktns, ts);
  if (rv != 0) {
    return rv;
  }
  if (destlen < 1 + pv->dcid.cid.datalen + pktns_select_pkt_numlen(&conn->pktns) + 1 + 8 + conn->pktns.crypto.ctx.aead.max_overhead) {
    return 0;
  }
  rv = conn_call_get_path_challenge_data(conn, &lfr.path_challenge.data);
  if (rv != 0) {
    return rv;
  }
  lfr.path_challenge.type = 26U;
  initial_pto = conn_compute_initial_pto(conn, &conn->pktns);
  timeout = ngtcp2_conn_compute_pto(conn, &conn->pktns);
  timeout = ngtcp2_max_unsigned_long_int((timeout), (initial_pto));
  expiry = ts + timeout * (1ULL << pv->round);
  nwrite = ngtcp2_conn_write_single_frame_pkt(conn, pi, dest, destlen, NGTCP2_PKT_1RTT, 0U, &pv->dcid.cid, &lfr, 4U | 256U, &pv->dcid.ps.path, ts);
  if (nwrite <= 0) {
    return nwrite;
  }
  ngtcp2_pv_add_entry(pv, &lfr.path_challenge.data, expiry, flags, ts);
  if (path) {
    ngtcp2_path_copy(path, &pv->dcid.ps.path);
  }
  if (ngtcp2_path_eq(&pv->dcid.ps.path, &conn->dcid.current.ps.path)) {
    conn->dcid.current.bytes_sent += (uint64_t)nwrite;
  } else
    if (conn->server) {
      pv->dcid.bytes_sent += (uint64_t)nwrite;
    }
  return nwrite;
}

c_fn static ngtcp2_ssize conn_write_path_response(ngtcp2_conn * conn, ngtcp2_path * path, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, ngtcp2_tstamp ts) {
  ngtcp2_pv * pv = conn->pv;
  ngtcp2_path_challenge_entry * pcent = ((void *)0);
  ngtcp2_dcid * dcid = ((void *)0);
  ngtcp2_frame lfr;
  ngtcp2_ssize nwrite;
  uint64_t tx_left;
  for (; ngtcp2_ringbuf_len(&conn->rx.path_challenge.rb); ) {
    pcent = ngtcp2_ringbuf_get(&conn->rx.path_challenge.rb, 0);
    if (ngtcp2_path_eq(&conn->dcid.current.ps.path, &pcent->ps.path)) {
      return 0;
    }
    if (pv) {
      if (ngtcp2_path_eq(&pv->dcid.ps.path, &pcent->ps.path)) {
        dcid = &pv->dcid;
        break;
      }
      if ((pv->flags & 4U) && ngtcp2_path_eq(&pv->fallback_dcid.ps.path, &pcent->ps.path)) {
        dcid = &pv->fallback_dcid;
        break;
      }
    }
    if (conn->server) {
      dcid = ngtcp2_dcidtr_find_bound_dcid(&conn->dcid.dtr, &pcent->ps.path);
      if (dcid && dcid_tx_left(dcid)) {
        break;
      }
    }
    ngtcp2_ringbuf_pop_front(&conn->rx.path_challenge.rb);
    pcent = ((void *)0);
  }
  if (pcent == ((void *)0)) {
    return 0;
  }
  destlen = ngtcp2_min_unsigned_long_int((destlen), (1200));
  if (!(dcid->flags & 1U)) {
    tx_left = dcid_tx_left(dcid);
    destlen = (size_t)ngtcp2_min_unsigned_long_int(((uint64_t)destlen), (tx_left));
    if (destlen == 0) {
      return 0;
    }
  }
  lfr.path_response = (ngtcp2_path_response){ 27U, pcent->data };
  nwrite = ngtcp2_conn_write_single_frame_pkt(conn, pi, dest, destlen, NGTCP2_PKT_1RTT, 0U, &dcid->cid, &lfr, 4U, &pcent->ps.path, ts);
  if (nwrite <= 0) {
    return nwrite;
  }
  if (path) {
    ngtcp2_path_copy(path, &pcent->ps.path);
  }
  ngtcp2_ringbuf_pop_front(&conn->rx.path_challenge.rb);
  dcid->bytes_sent += (uint64_t)nwrite;
  return nwrite;
}

c_fn ngtcp2_ssize ngtcp2_conn_write_pkt_versioned(ngtcp2_conn * conn, ngtcp2_path * path, int pkt_info_version, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, ngtcp2_tstamp ts) {
  return ngtcp2_conn_writev_stream_versioned(conn, path, pkt_info_version, pi, dest, destlen, ((void *)0), 0U, -1, ((void *)0), 0, ts);
}

c_fn static int conn_on_version_negotiation(ngtcp2_conn * conn, const ngtcp2_pkt_hd * hd, const uint8_t * payload, size_t payloadlen) {
  uint32_t sv[16];
  uint32_t * p;
  int rv = 0;
  size_t nsv;
  size_t i;
  if (payloadlen % (sizeof(uint32_t))) {
    return -201;
  }
  if (conn->local.settings.original_version != conn->client_chosen_version) {
    return -201;
  }
  if (payloadlen > (sizeof((sv)))) {
    p = ngtcp2_mem_malloc(conn->mem, payloadlen);
    if (p == ((void *)0)) {
      return -501;
    }
  } else {
    p = sv;
  }
  nsv = ngtcp2_pkt_decode_version_negotiation(p, payload, payloadlen);
  ngtcp2_log_rx_vn(&conn->log, hd, p, nsv);
  ngtcp2_qlog_version_negotiation_pkt_received(&conn->qlog, hd, p, nsv);
  if (!ngtcp2_is_reserved_version(conn->local.settings.original_version)) {
    for (i = 0; i < nsv; ++i) {
      if (p[i] == conn->local.settings.original_version) {
        do {
          if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("ignore Version Negotiation because it contains the original version"))));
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
        rv = -201;
        goto fin;
      }
    }
  }
  rv = conn_call_recv_version_negotiation(conn, hd, p, nsv);
  if (rv != 0) {
    goto fin;
  }
  fin:
  if (p != sv) {
    ngtcp2_mem_free(conn->mem, p);
  }
  return rv;
}

c_fn uint64_t ngtcp2_conn_tx_strmq_first_cycle(const ngtcp2_conn * conn) {
  ngtcp2_strm * strm;
  if (ngtcp2_pq_empty(&conn->tx.strmq)) {
    return 0;
  }
  strm = ((ngtcp2_strm *)(void *)((char *)(ngtcp2_pq_top(&conn->tx.strmq)) - __builtin_offsetof(ngtcp2_strm, pe)));
  return strm->cycle;
}

c_fn static int conn_on_retry(ngtcp2_conn * conn, const ngtcp2_pkt_hd * hd, size_t hdpktlen, const uint8_t * pkt, size_t pktlen, ngtcp2_tstamp ts) {
  int rv;
  ngtcp2_pkt_retry retry;
  ngtcp2_pktns * in_pktns = conn->in_pktns;
  ngtcp2_rtb * rtb = &conn->pktns.rtb;
  ngtcp2_rtb * in_rtb;
  uint8_t * token;
  if (!in_pktns || (conn->flags & 16U)) {
    return -226;
  }
  in_rtb = &in_pktns->rtb;
  rv = ngtcp2_pkt_decode_retry(&retry, pkt + hdpktlen, pktlen - hdpktlen);
  if (rv != 0) {
    return rv;
  }
  retry.odcid = conn->dcid.current.cid;
  rv = ngtcp2_pkt_verify_retry_tag(conn->client_chosen_version, &retry, pkt, pktlen, conn->callbacks.encrypt, &conn->crypto.retry_aead, &conn->crypto.retry_aead_ctx);
  if (rv != 0) {
    do {
      if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("unable to verify Retry packet integrity"))));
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
    return rv;
  }
  do {
    if ((!(&conn->log)->log_write && !(&conn->log)->log_printf) || !((&conn->log)->events & (NGTCP2_LOG_EVENT_PKT))) {
      break;
    }
    do {
      size_t log_nwrite;
      do {
        char * fmt_destp = (char *)(((&conn->log))->buf);
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
        (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((&conn->log))), 8))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((&conn->log)))->scid)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_PKT))))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("odcid=0x")));
        (fmt_destp) = ngtcp2_fmt_write_cid(((fmt_destp)), ((&retry.odcid)));
        *fmt_destp = '\x00';
        *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((&conn->log))->buf));
      } while (0);
      if (((&conn->log))->log_write) {
        ((&conn->log))->log_write(((&conn->log))->user_data, ((&conn->log))->buf, log_nwrite);
      } else {
        ((&conn->log))->log_printf(((&conn->log))->user_data, "%s", ((&conn->log))->buf);
      }
    } while (0);
  } while (0);
  if (retry.tokenlen == 0) {
    return -203;
  }
  if (ngtcp2_cid_eq(&conn->dcid.current.cid, &hd->scid)) {
    return 0;
  }
  ngtcp2_qlog_retry_pkt_received(&conn->qlog, hd, &retry);
  conn->dcid.current.cid = hd->scid;
  conn->retry_scid = hd->scid;
  conn->flags |= 16U;
  rv = conn_call_recv_retry(conn, hd);
  if (rv != 0) {
    return rv;
  }
  conn->state = NGTCP2_CS_CLIENT_INITIAL;
  rv = ngtcp2_rtb_reclaim_on_retry(rtb, conn, &conn->pktns, &conn->cstat);
  if (rv != 0) {
    return rv;
  }
  rv = ngtcp2_rtb_reclaim_on_retry(in_rtb, conn, in_pktns, &conn->cstat);
  if (rv != 0) {
    return rv;
  }
  ngtcp2_mem_free(conn->mem, (uint8_t *)conn->local.settings.token);
  conn->local.settings.token = ((void *)0);
  conn->local.settings.tokenlen = 0;
  token = ngtcp2_mem_malloc(conn->mem, retry.tokenlen);
  if (token == ((void *)0)) {
    return -501;
  }
  ngtcp2_cpymem(token, retry.token, retry.tokenlen);
  conn->local.settings.token = token;
  conn->local.settings.tokenlen = retry.tokenlen;
  reset_conn_stat_recovery(&conn->cstat);
  conn_reset_congestion_state(conn, ts);
  conn_reset_ecn_validation_state(conn);
  return 0;
}

c_fn int ngtcp2_conn_detect_lost_pkt(ngtcp2_conn * conn, ngtcp2_pktns * pktns, ngtcp2_conn_stat * cstat, ngtcp2_tstamp ts) {
  return ngtcp2_rtb_detect_lost_pkt(&pktns->rtb, conn, pktns, cstat, ts);
}

c_fn static int conn_recv_ack(ngtcp2_conn * conn, ngtcp2_pktns * pktns, ngtcp2_ack * fr, ngtcp2_tstamp pkt_ts, ngtcp2_tstamp ts) {
  ngtcp2_ssize num_acked;
  ngtcp2_conn_stat * cstat = &conn->cstat;
  if (pktns->tx.last_pkt_num < fr->largest_ack) {
    return -203;
  }
  ngtcp2_acktr_recv_ack(&pktns->acktr, fr);
  num_acked = ngtcp2_rtb_recv_ack(&pktns->rtb, fr, &conn->cstat, conn, pktns, pkt_ts, ts);
  if (num_acked <= 0) {
    return (int)num_acked;
  }
  pktns->rtb.probe_pkt_left = 0;
  if (cstat->pto_count && (conn->server || (conn->flags & 16384U))) {
    cstat->pto_count = ngtcp2_min_unsigned_long_int((cstat->pto_count), (2));
  }
  ngtcp2_conn_set_loss_detection_timer(conn, ts);
  return 0;
}

c_fn static void assign_recved_ack_delay_unscaled(ngtcp2_ack * fr, uint64_t ack_delay_exponent) {
  const ngtcp2_tstamp max_ack_delay = ((1 << 14) - 1) * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL)))));
  uint64_t exp = (1ULL << ack_delay_exponent) * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL)));
  if (fr->ack_delay > max_ack_delay / exp) {
    fr->ack_delay_unscaled = max_ack_delay;
    return;
  }
  fr->ack_delay_unscaled = fr->ack_delay * exp;
}

c_fn static int conn_recv_max_stream_data(ngtcp2_conn * conn, const ngtcp2_max_stream_data * fr, ngtcp2_tstamp ts) {
  ngtcp2_strm * strm;
  ngtcp2_idtr * idtr;
  int local_stream = conn_local_stream(conn, fr->stream_id);
  int bidi = bidi_stream(fr->stream_id);
  int rv;
  if (bidi) {
    if (local_stream) {
      if (conn->tx.bidi.next_stream_id <= fr->stream_id) {
        return -221;
      }
    } else
      if (conn->rx.bidi.max_streams < ngtcp2_ord_stream_id(fr->stream_id)) {
        return -211;
      }
    idtr = &conn->bidi.idtr;
  } else {
    if (!local_stream || conn->tx.uni.next_stream_id <= fr->stream_id) {
      return -221;
    }
    idtr = &conn->uni.idtr;
  }
  strm = ngtcp2_conn_find_stream(conn, fr->stream_id);
  if (strm == ((void *)0)) {
    if (local_stream) {
      if (ngtcp2_ratelim_drain(&conn->glitch_rlim, 1, ts) != 0) {
        return -503;
      }
      return 0;
    }
    rv = ngtcp2_idtr_open(idtr, fr->stream_id);
    if (rv != 0) {
      if (ngtcp2_err_is_fatal(rv)) {
        return rv;
      }
      ((void)(sizeof(((rv == -207) ? 1 : 0))), __c_stmt_expr({ if (rv == -207) { } else __assert_fail("rv == NGTCP2_ERR_STREAM_IN_USE", __FILE__, 6042, __PRETTY_FUNCTION__); }));
      if (ngtcp2_ratelim_drain(&conn->glitch_rlim, 1, ts) != 0) {
        return -503;
      }
      return 0;
    }
    strm = ngtcp2_objalloc_strm_get(&conn->strm_objalloc);
    if (strm == ((void *)0)) {
      return -501;
    }
    rv = ngtcp2_conn_init_stream(conn, strm, fr->stream_id, ((void *)0));
    if (rv != 0) {
      ngtcp2_objalloc_strm_release(&conn->strm_objalloc, strm);
      return rv;
    }
    rv = conn_call_stream_open(conn, strm);
    if (rv != 0) {
      return rv;
    }
  }
  if (strm->tx.max_offset >= fr->max_stream_data) {
    return 0;
  }
  strm->tx.max_offset = fr->max_stream_data;
  if (strm->flags & 2U) {
    return 0;
  }
  if (strm->tx.max_offset <= strm->tx.offset + conn->local.settings.write_stream_data_thresh) {
    return 0;
  }
  return conn_call_extend_max_stream_data(conn, strm, fr->stream_id, fr->max_stream_data);
}

c_fn static int conn_recv_max_data(ngtcp2_conn * conn, const ngtcp2_max_data * fr) {
  if (fr->max_data <= conn->tx.max_offset) {
    return 0;
  }
  conn->tx.max_offset = fr->max_data;
  if (conn->tx.max_offset <= conn->tx.offset + conn->local.settings.write_stream_data_thresh) {
    return 0;
  }
  return conn_call_extend_max_data(conn, fr->max_data);
}

c_fn static int should_buffer_1rtt_pkt(const uint8_t * pkt, size_t pktlen) {
  return pktlen >= 21 && (pkt[0] != 0 || memcmp(pkt, pkt + 1, 21 - 1) != 0);
}

c_fn static int conn_buffer_pkt(ngtcp2_conn * conn, ngtcp2_pktns * pktns, const ngtcp2_path * path, const ngtcp2_pkt_info * pi, const uint8_t * pkt, size_t pktlen, size_t dgramlen, ngtcp2_tstamp ts) {
  int rv;
  ngtcp2_pkt_chain * * ppc = &pktns->rx.buffed_pkts;
  ngtcp2_pkt_chain * pc;
  size_t i;
  for (i = 0; *ppc && i < 4; ppc = &(*ppc)->next, ++i)
    ;
  if (i == 4) {
    return 0;
  }
  rv = ngtcp2_pkt_chain_new(&pc, path, pi, pkt, pktlen, dgramlen, ts, conn->mem);
  if (rv != 0) {
    return rv;
  }
  *ppc = pc;
  return 0;
}

c_fn static int ensure_decrypt_buffer(ngtcp2_vec * vec, size_t n, size_t initial, const ngtcp2_mem * mem) {
  uint8_t * nbuf;
  size_t len;
  if (vec->len >= n) {
    return 0;
  }
  len = vec->len == 0 ? initial : vec->len * 2;
  for (; len < n; len *= 2)
    ;
  nbuf = ngtcp2_mem_realloc(mem, vec->base, len);
  if (nbuf == ((void *)0)) {
    return -501;
  }
  vec->base = nbuf;
  vec->len = len;
  return 0;
}

c_fn static int conn_ensure_decrypt_hp_buffer(ngtcp2_conn * conn, size_t n) {
  return ensure_decrypt_buffer(&conn->crypto.decrypt_hp_buf, n, 256, conn->mem);
}

c_fn static int conn_ensure_decrypt_buffer(ngtcp2_conn * conn, size_t n) {
  return ensure_decrypt_buffer(&conn->crypto.decrypt_buf, n, 2048, conn->mem);
}

c_fn static ngtcp2_ssize decrypt_pkt(uint8_t * dest, const ngtcp2_crypto_aead * aead, const uint8_t * payload, size_t payloadlen, const uint8_t * aad, size_t aadlen, int64_t pkt_num, ngtcp2_crypto_km * ckm, ngtcp2_decrypt decrypt) {
  uint8_t nonce[64];
  int rv;
  ((void)(sizeof((((sizeof((nonce))) >= ckm->iv.len) ? 1 : 0))), __c_stmt_expr({ if ((sizeof((nonce))) >= ckm->iv.len) { } else __assert_fail("sizeof(nonce) >= ckm->iv.len", __FILE__, 6227, __PRETTY_FUNCTION__); }));
  ngtcp2_crypto_create_nonce(nonce, ckm->iv.base, ckm->iv.len, pkt_num);
  rv = decrypt(dest, aead, &ckm->aead_ctx, payload, payloadlen, nonce, ckm->iv.len, aad, aadlen);
  if (rv != 0) {
    if (rv == -218) {
      return rv;
    }
    return -502;
  }
  ((void)(sizeof(((payloadlen >= aead->max_overhead) ? 1 : 0))), __c_stmt_expr({ if (payloadlen >= aead->max_overhead) { } else __assert_fail("payloadlen >= aead->max_overhead", __FILE__, 6241, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)(payloadlen - aead->max_overhead);
}

c_fn static ngtcp2_ssize decrypt_hp(ngtcp2_pkt_hd * hd, uint8_t * dest, const ngtcp2_crypto_cipher * hp, const uint8_t * pkt, size_t pktlen, size_t pkt_num_offset, const ngtcp2_crypto_cipher_ctx * hp_ctx, ngtcp2_hp_mask hp_mask) {
  size_t sample_offset;
  uint8_t * p = dest;
  uint8_t mask[16];
  size_t i;
  int rv;
  ((void)(sizeof(((hp_mask) ? 1 : 0))), __c_stmt_expr({ if (hp_mask) { } else __assert_fail("hp_mask", __FILE__, 6271, __PRETTY_FUNCTION__); }));
  if (pkt_num_offset + 4 + 16 > pktlen) {
    return -203;
  }
  p = ngtcp2_cpymem(p, pkt, pkt_num_offset);
  sample_offset = pkt_num_offset + 4;
  rv = hp_mask(mask, hp, hp_ctx, pkt + sample_offset);
  if (rv != 0) {
    return -502;
  }
  if (hd->flags & 1U) {
    dest[0] = (uint8_t)(dest[0] ^ (mask[0] & 15U));
  } else {
    dest[0] = (uint8_t)(dest[0] ^ (mask[0] & 31U));
    if (dest[0] & 4U) {
      hd->flags |= 4U;
    }
  }
  hd->pkt_numlen = (size_t)((dest[0] & 3U) + 1);
  for (i = 0; i < 4; ++i) {
    *p++ = *(pkt + pkt_num_offset + i) ^ mask[i + 1];
  }
  p -= 4;
  hd->pkt_num = ngtcp2_get_pkt_num(p, hd->pkt_numlen);
  p += hd->pkt_numlen;
  return p - dest;
}

c_fn static int conn_emit_pending_crypto_data(ngtcp2_conn * conn, ngtcp2_encryption_level encryption_level, ngtcp2_strm * strm, uint64_t rx_offset) {
  size_t datalen;
  const uint8_t * data;
  int rv;
  uint64_t offset;
  if (!strm->rx.rob) {
    return 0;
  }
  for (; ; ) {
    datalen = ngtcp2_rob_data_at(strm->rx.rob, &data, rx_offset);
    if (datalen == 0) {
      ((void)(sizeof(((rx_offset == ngtcp2_strm_rx_offset(strm)) ? 1 : 0))), __c_stmt_expr({ if (rx_offset == ngtcp2_strm_rx_offset(strm)) { } else __assert_fail("rx_offset == ngtcp2_strm_rx_offset(strm)", __FILE__, 6336, __PRETTY_FUNCTION__); }));
      return 0;
    }
    offset = rx_offset;
    rx_offset += datalen;
    rv = conn_call_recv_crypto_data(conn, encryption_level, offset, data, datalen);
    if (rv != 0) {
      return rv;
    }
    ngtcp2_rob_pop(strm->rx.rob, rx_offset - datalen, datalen);
  }
}

c_fn static int conn_recv_connection_close(ngtcp2_conn * conn, ngtcp2_connection_close * fr) {
  ngtcp2_ccerr * ccerr = &conn->rx.ccerr;
  conn->state = NGTCP2_CS_DRAINING;
  if (fr->type == 28U) {
    ccerr->type = NGTCP2_CCERR_TYPE_TRANSPORT;
  } else {
    ccerr->type = NGTCP2_CCERR_TYPE_APPLICATION;
  }
  ccerr->error_code = fr->error_code;
  ccerr->frame_type = fr->frame_type;
  if (!fr->reasonlen) {
    ccerr->reasonlen = 0;
    return 0;
  }
  if (ccerr->reason == ((void *)0)) {
    ccerr->reason = ngtcp2_mem_malloc(conn->mem, 1024);
    if (ccerr->reason == ((void *)0)) {
      return -501;
    }
  }
  ccerr->reasonlen = ngtcp2_min_unsigned_long_int((fr->reasonlen), (1024));
  ngtcp2_cpymem((uint8_t *)ccerr->reason, fr->reason, ccerr->reasonlen);
  return 0;
}

c_fn static void conn_recv_path_challenge(ngtcp2_conn * conn, const ngtcp2_path * path, ngtcp2_path_challenge * fr) {
  ngtcp2_path_challenge_entry * ent;
  if (!conn->server && !ngtcp2_path_eq(&conn->dcid.current.ps.path, path) && (!conn->pv || !ngtcp2_path_eq(&conn->pv->dcid.ps.path, path))) {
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
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("discard PATH_CHALLENGE from the path which is not current or endpoint is migrating to"))));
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
    return;
  }
  ent = ngtcp2_ringbuf_push_front(&conn->rx.path_challenge.rb);
  ngtcp2_path_challenge_entry_init(ent, path, &fr->data);
}

c_fn static void conn_reset_congestion_state(ngtcp2_conn * conn, ngtcp2_tstamp ts) {
  if (conn->rst.delivered == 0 && conn->cstat.bytes_in_flight) {
    conn->cstat.max_tx_udp_payload_size = ngtcp2_conn_get_path_max_tx_udp_payload_size2(conn);
    ngtcp2_conn_set_loss_detection_timer(conn, ts);
    return;
  }
  conn_reset_conn_stat_cc(conn, &conn->cstat);
  if (conn->cc.reset) {
    conn->cc.reset(&conn->cc, &conn->cstat, ts);
  }
  if (conn->hs_pktns) {
    ngtcp2_rtb_reset_cc_state(&conn->hs_pktns->rtb, conn->hs_pktns->tx.last_pkt_num + 1);
  }
  ngtcp2_rtb_reset_cc_state(&conn->pktns.rtb, conn->pktns.tx.last_pkt_num + 1);
  ngtcp2_rst_reset(&conn->rst);
  conn->tx.pacing.next_ts = (18446744073709551615UL);
  conn->tx.pacing.compensation = 0;
  ngtcp2_conn_set_loss_detection_timer(conn, ts);
}

c_fn static int conn_server_preferred_addr_migration(const ngtcp2_conn * conn, const ngtcp2_addr * local_addr) {
  const ngtcp2_preferred_addr * paddr;
  ((void)(sizeof(((conn->server) ? 1 : 0))), __c_stmt_expr({ if (conn->server) { } else __assert_fail("conn->server", __FILE__, 6463, __PRETTY_FUNCTION__); }));
  if (!conn->local.transport_params.preferred_addr_present) {
    return 0;
  }
  paddr = &conn->local.transport_params.preferred_addr;
  switch (local_addr->addr->sa_family) {
  case 2:
    if (!paddr->ipv4_present) {
      return 0;
    }
  return ngtcp2_sockaddr_eq((const ngtcp2_sockaddr *)&paddr->ipv4, local_addr->addr);
  case 10:
    if (!paddr->ipv6_present) {
      return 0;
    }
  return ngtcp2_sockaddr_eq((const ngtcp2_sockaddr *)&paddr->ipv6, local_addr->addr);
  }
  return 0;
}

c_fn static int conn_recv_path_response(ngtcp2_conn * conn, ngtcp2_path_response * fr, ngtcp2_tstamp ts) {
  int rv;
  ngtcp2_pv * pv = conn->pv;
  ngtcp2_pv * npv = ((void *)0);
  uint8_t ent_flags;
  if (!pv) {
    return 0;
  }
  rv = ngtcp2_pv_validate(pv, &ent_flags, &fr->data);
  if (rv != 0) {
    ((void)(sizeof(((!ngtcp2_err_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (!ngtcp2_err_is_fatal(rv)) { } else __assert_fail("!ngtcp2_err_is_fatal(rv)", __FILE__, 6503, __PRETTY_FUNCTION__); }));
    return 0;
  }
  if (!(pv->flags & 1U)) {
    if (pv->dcid.seq != conn->dcid.current.seq || !ngtcp2_path_eq(&pv->dcid.ps.path, &conn->dcid.current.ps.path)) {
      if (conn->dcid.current.cid.datalen && pv->dcid.seq != conn->dcid.current.seq) {
        rv = conn_retire_active_dcid(conn, &conn->dcid.current, ts);
        if (rv != 0) {
          return rv;
        }
      }
      if (conn->dcid.current.flags & 1U) {
        ngtcp2_conn_add_path_history(conn, &conn->dcid.current, ts);
      }
      ngtcp2_dcid_copy(&conn->dcid.current, &pv->dcid);
      conn_reset_congestion_state(conn, ts);
      conn_reset_ecn_validation_state(conn);
    }
    ((void)(sizeof(((ngtcp2_path_eq(&pv->dcid.ps.path, &conn->dcid.current.ps.path)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_path_eq(&pv->dcid.ps.path, &conn->dcid.current.ps.path)) { } else __assert_fail("ngtcp2_path_eq(&pv->dcid.ps.path, &conn->dcid.current.ps.path)", __FILE__, 6529, __PRETTY_FUNCTION__); }));
    conn->dcid.current.flags |= 1U;
    if (!conn->local.settings.no_pmtud) {
      ngtcp2_conn_stop_pmtud(conn);
      if (!(ent_flags & 1U)) {
        rv = conn_start_pmtud(conn);
        if (rv != 0) {
          return rv;
        }
      }
    }
    if (!(ent_flags & 1U)) {
      rv = conn_call_path_validation(conn, pv, NGTCP2_PATH_VALIDATION_RESULT_SUCCESS);
      if (rv != 0) {
        return rv;
      }
    }
  }
  if ((ent_flags & 1U) && !(pv->flags & 1U)) {
    ((void)(sizeof(((conn->server) ? 1 : 0))), __c_stmt_expr({ if (conn->server) { } else __assert_fail("conn->server", __FILE__, 6555, __PRETTY_FUNCTION__); }));
    rv = ngtcp2_pv_new(&npv, &pv->dcid, conn_compute_pv_timeout(conn), 0U, &conn->log, conn->mem);
    if (rv != 0) {
      return rv;
    }
    npv->dcid.flags |= 1U;
    if (pv->flags & 4U) {
      ngtcp2_pv_set_fallback(npv, &pv->fallback_dcid, pv->fallback_pto);
    }
  } else
    if (pv->flags & 4U) {
      rv = ngtcp2_pv_new(&npv, &pv->fallback_dcid, conn_compute_pv_timeout_pto(conn, pv->fallback_pto), 1U, &conn->log, conn->mem);
      if (rv != 0) {
        return rv;
      }
    }
  if (pv->flags & 4U) {
    pv->flags |= 32U;
  }
  rv = conn_stop_pv(conn, ts);
  if (rv != 0) {
    ngtcp2_pv_del(npv);
    return rv;
  }
  conn->pv = npv;
  return conn_call_begin_path_validation(conn, conn->pv);
}

c_fn static int pktns_pkt_num_is_duplicate(const ngtcp2_pktns * pktns, int64_t pkt_num) {
  return ngtcp2_gaptr_is_pushed(&pktns->rx.pngap, (uint64_t)pkt_num, 1);
}

c_fn static int pktns_commit_recv_pkt_num(ngtcp2_pktns * pktns, int64_t pkt_num, const ngtcp2_pkt_info * pi, int require_ack, ngtcp2_tstamp ts) {
  ngtcp2_acktr * acktr = &pktns->acktr;
  ngtcp2_range r;
  int rv;
  rv = ngtcp2_gaptr_push(&pktns->rx.pngap, (uint64_t)pkt_num, 1);
  if (rv != 0) {
    return rv;
  }
  if (ngtcp2_ksl_len(&pktns->rx.pngap.gap) > 256) {
    ngtcp2_gaptr_drop_first_gap(&pktns->rx.pngap);
  }
  if (require_ack) {
    if (pktns->rx.max_ack_eliciting_pkt_num != -1) {
      if (pkt_num < pktns->rx.max_ack_eliciting_pkt_num) {
        ngtcp2_acktr_immediate_ack(&pktns->acktr);
      } else
        if (pkt_num != pktns->rx.max_ack_eliciting_pkt_num + 1) {
          r = ngtcp2_gaptr_get_first_gap_after(&pktns->rx.pngap, (uint64_t)pktns->rx.max_ack_eliciting_pkt_num);
          if (r.begin < (uint64_t)pkt_num) {
            ngtcp2_acktr_immediate_ack(&pktns->acktr);
          }
        }
    }
    if (pktns->rx.max_ack_eliciting_pkt_num < pkt_num) {
      pktns->rx.max_ack_eliciting_pkt_num = pkt_num;
    }
  }
  ngtcp2_acktr_increase_ecn_counts(acktr, pi);
  rv = ngtcp2_acktr_add(acktr, pkt_num, require_ack, ts);
  if (rv != 0) {
    ((void)(sizeof(((rv != -201) ? 1 : 0))), __c_stmt_expr({ if (rv != -201) { } else __assert_fail("rv != NGTCP2_ERR_INVALID_ARGUMENT", __FILE__, 6657, __PRETTY_FUNCTION__); }));
    return rv;
  }
  return 0;
}

c_fn static int verify_token(const uint8_t * token, size_t tokenlen, const ngtcp2_pkt_hd * hd) {
  if (tokenlen == hd->tokenlen && ngtcp2_cmemeq(token, hd->token, tokenlen)) {
    return 0;
  }
  return -203;
}

c_fn static int vneg_available_versions_includes(const uint8_t * available_versions, size_t available_versionslen, uint32_t version) {
  size_t i;
  uint32_t v;
  ((void)(sizeof(((!(available_versionslen & 3)) ? 1 : 0))), __c_stmt_expr({ if (!(available_versionslen & 3)) { } else __assert_fail("!(available_versionslen & 0x3)", __FILE__, 6689, __PRETTY_FUNCTION__); }));
  if (available_versionslen == 0) {
    return 0;
  }
  for (i = 0; i < available_versionslen; i += (sizeof(uint32_t))) {
    available_versions = ngtcp2_get_uint32be(&v, available_versions);
    if (version == v) {
      return 1;
    }
  }
  return 0;
}

c_fn static int conn_verify_fixed_bit(const ngtcp2_conn * conn, const ngtcp2_pkt_hd * hd) {
  if (!(hd->flags & 2U)) {
    return 0;
  }
  if (conn->server) {
    switch (hd->type) {
    case NGTCP2_PKT_INITIAL:
    case NGTCP2_PKT_0RTT:
    case NGTCP2_PKT_HANDSHAKE:
      if (!(conn->flags & 2U) && (conn->local.settings.token_type != NGTCP2_TOKEN_TYPE_NEW_TOKEN || !conn->local.settings.tokenlen)) {
        return -201;
      }
    break;
    }
  }
  if (!conn->local.transport_params.grease_quic_bit) {
    return -201;
  }
  return 0;
}

c_proto static int conn_recv_crypto(ngtcp2_conn * conn, ngtcp2_encryption_level encryption_level, ngtcp2_strm * strm, const ngtcp2_stream * fr, ngtcp2_tstamp ts);

c_proto static ngtcp2_ssize conn_recv_pkt(ngtcp2_conn * conn, const ngtcp2_path * path, const ngtcp2_pkt_info * pi, const uint8_t * pkt, size_t pktlen, size_t dgramlen, ngtcp2_tstamp pkt_ts, ngtcp2_tstamp ts);

c_proto static int conn_process_buffered_protected_pkt(ngtcp2_conn * conn, ngtcp2_pktns * pktns, ngtcp2_tstamp ts);

c_fn static ngtcp2_ssize conn_recv_handshake_pkt(ngtcp2_conn * conn, const ngtcp2_path * path, const ngtcp2_pkt_info * pi, const uint8_t * pkt, size_t pktlen, size_t dgramlen, ngtcp2_tstamp pkt_ts, ngtcp2_tstamp ts) {
  ngtcp2_ssize nread;
  ngtcp2_pkt_hd hd;
  ngtcp2_frame_decoder frd;
  ngtcp2_frame fr;
  int rv;
  int require_ack = 0;
  size_t hdpktlen;
  const uint8_t * payload;
  size_t payloadlen;
  ngtcp2_ssize nwrite;
  ngtcp2_crypto_aead * aead;
  ngtcp2_crypto_cipher * hp;
  ngtcp2_crypto_km * ckm;
  ngtcp2_crypto_cipher_ctx * hp_ctx;
  ngtcp2_hp_mask hp_mask;
  ngtcp2_decrypt decrypt;
  ngtcp2_pktns * pktns;
  ngtcp2_strm * crypto;
  ngtcp2_encryption_level encryption_level;
  int invalid_reserved_bits = 0;
  size_t num_ack_processed = 0;
  if (!(pkt[0] & 128U)) {
    if (conn->state == NGTCP2_CS_SERVER_INITIAL || !should_buffer_1rtt_pkt(pkt, pktlen)) {
      return (ngtcp2_ssize)pktlen;
    }
    if (conn->pktns.crypto.rx.ckm) {
      return 0;
    }
    do {
      if ((!(&conn->log)->log_write && !(&conn->log)->log_printf) || !((&conn->log)->events & (NGTCP2_LOG_EVENT_CON))) {
        break;
      }
      do {
        size_t log_nwrite;
        do {
          char * fmt_destp = (char *)(((&conn->log))->buf);
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
          (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((&conn->log))), 8))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((&conn->log)))->scid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_CON))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("buffering 1RTT packet len=")));
          (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((pktlen)));
          *fmt_destp = '\x00';
          *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((&conn->log))->buf));
        } while (0);
        if (((&conn->log))->log_write) {
          ((&conn->log))->log_write(((&conn->log))->user_data, ((&conn->log))->buf, log_nwrite);
        } else {
          ((&conn->log))->log_printf(((&conn->log))->user_data, "%s", ((&conn->log))->buf);
        }
      } while (0);
    } while (0);
    rv = conn_buffer_pkt(conn, &conn->pktns, path, pi, pkt, pktlen, dgramlen, ts);
    if (rv != 0) {
      ((void)(sizeof(((ngtcp2_err_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal(rv)) { } else __assert_fail("ngtcp2_err_is_fatal(rv)", __FILE__, 6843, __PRETTY_FUNCTION__); }));
      return rv;
    }
    return (ngtcp2_ssize)pktlen;
  }
  nread = ngtcp2_pkt_decode_hd_long(&hd, pkt, pktlen);
  if (nread < 0) {
    return -226;
  }
  switch (hd.type) {
  case NGTCP2_PKT_VERSION_NEGOTIATION:
    hdpktlen = (size_t)nread;
  ngtcp2_log_rx_pkt_hd(&conn->log, &hd);
  if (conn->server) {
    return -226;
  }
  if (conn->flags & 2U) {
    return -226;
  }
  if (!ngtcp2_cid_eq(&conn->oscid, &hd.dcid)) {
    do {
      if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("packet was ignored because of mismatched DCID"))));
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
    return -226;
  }
  if (!ngtcp2_cid_eq(&conn->dcid.current.cid, &hd.scid)) {
    do {
      if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("packet was ignored because of mismatched SCID"))));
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
    return -226;
  }
  rv = conn_on_version_negotiation(conn, &hd, pkt + hdpktlen, pktlen - hdpktlen);
  if (rv != 0) {
    if (ngtcp2_err_is_fatal(rv)) {
      return rv;
    }
    return -226;
  }
  return -222;
  case NGTCP2_PKT_RETRY:
    hdpktlen = (size_t)nread;
  ngtcp2_log_rx_pkt_hd(&conn->log, &hd);
  if (conn->server) {
    return -226;
  }
  if (conn_verify_fixed_bit(conn, &hd) != 0) {
    return -226;
  }
  if (conn->flags & 2U) {
    return -226;
  }
  if (conn->client_chosen_version != hd.version) {
    return -226;
  }
  rv = conn_on_retry(conn, &hd, hdpktlen, pkt, pktlen, ts);
  if (rv != 0) {
    if (ngtcp2_err_is_fatal(rv)) {
      return rv;
    }
    return -226;
  }
  return (ngtcp2_ssize)pktlen;
  }
  if (pktlen < (size_t)nread + hd.len) {
    return -226;
  }
  pktlen = (size_t)nread + hd.len;
  if (!ngtcp2_is_supported_version(hd.version)) {
    return -226;
  }
  if (conn->server) {
    if (hd.version != conn->client_chosen_version && (!conn->negotiated_version || hd.version != conn->negotiated_version)) {
      return -226;
    }
  } else
    if (hd.version != conn->client_chosen_version && conn->negotiated_version && hd.version != conn->negotiated_version) {
      return -226;
    }
  if (conn_verify_fixed_bit(conn, &hd) != 0) {
    return -226;
  }
  if ((conn->flags & 2U) && !ngtcp2_cid_eq(&conn->dcid.current.cid, &hd.scid)) {
    ngtcp2_log_rx_pkt_hd(&conn->log, &hd);
    do {
      if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("packet was ignored because of mismatched SCID"))));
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
    return -226;
  }
  switch (hd.type) {
  case NGTCP2_PKT_0RTT:
    if (!conn->server) {
      return -226;
    }
  if (hd.version != conn->client_chosen_version) {
    return -226;
  }
  if (conn->flags & 2U) {
    if (conn->early.ckm) {
      ngtcp2_ssize nread2;
      nread2 = conn_recv_pkt(conn, path, pi, pkt, pktlen, dgramlen, pkt_ts, ts);
      if (nread2 < 0) {
        return nread2;
      }
    }
    return (ngtcp2_ssize)pktlen;
  }
  do {
    if ((!(&conn->log)->log_write && !(&conn->log)->log_printf) || !((&conn->log)->events & (NGTCP2_LOG_EVENT_CON))) {
      break;
    }
    do {
      size_t log_nwrite;
      do {
        char * fmt_destp = (char *)(((&conn->log))->buf);
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
        (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((&conn->log))), 8))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((&conn->log)))->scid)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_CON))))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("buffering 0-RTT packet len=")));
        (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((pktlen)));
        *fmt_destp = '\x00';
        *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((&conn->log))->buf));
      } while (0);
      if (((&conn->log))->log_write) {
        ((&conn->log))->log_write(((&conn->log))->user_data, ((&conn->log))->buf, log_nwrite);
      } else {
        ((&conn->log))->log_printf(((&conn->log))->user_data, "%s", ((&conn->log))->buf);
      }
    } while (0);
  } while (0);
  rv = conn_buffer_pkt(conn, conn->in_pktns, path, pi, pkt, pktlen, dgramlen, ts);
  if (rv != 0) {
    ((void)(sizeof(((ngtcp2_err_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal(rv)) { } else __assert_fail("ngtcp2_err_is_fatal(rv)", __FILE__, 6991, __PRETTY_FUNCTION__); }));
    return rv;
  }
  return (ngtcp2_ssize)pktlen;
  case NGTCP2_PKT_INITIAL:
    if (!conn->in_pktns) {
      do {
        if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("Initial packet is discarded because keys have been discarded"))));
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
      return (ngtcp2_ssize)pktlen;
    }
  ((void)(sizeof(((conn->in_pktns) ? 1 : 0))), __c_stmt_expr({ if (conn->in_pktns) { } else __assert_fail("conn->in_pktns", __FILE__, 7004, __PRETTY_FUNCTION__); }));
  if (conn->server) {
    if (dgramlen < 1200) {
      do {
        if ((!(&conn->log)->log_write && !(&conn->log)->log_printf) || !((&conn->log)->events & (NGTCP2_LOG_EVENT_PKT))) {
          break;
        }
        do {
          size_t log_nwrite;
          do {
            char * fmt_destp = (char *)(((&conn->log))->buf);
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
            (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((&conn->log))), 8))));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((&conn->log)))->scid)));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_PKT))))));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("Initial packet was ignored because it is included in UDP datagram less than 1200 bytes: ")));
            (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((dgramlen)));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" bytes")));
            *fmt_destp = '\x00';
            *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((&conn->log))->buf));
          } while (0);
          if (((&conn->log))->log_write) {
            ((&conn->log))->log_write(((&conn->log))->user_data, ((&conn->log))->buf, log_nwrite);
          } else {
            ((&conn->log))->log_printf(((&conn->log))->user_data, "%s", ((&conn->log))->buf);
          }
        } while (0);
      } while (0);
      return -226;
    }
    if (conn->local.settings.tokenlen) {
      rv = verify_token(conn->local.settings.token, conn->local.settings.tokenlen, &hd);
      if (rv != 0) {
        do {
          if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("packet was ignored because token is invalid"))));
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
        return -226;
      }
    }
    if ((conn->flags & 2U) == 0) {
      conn->rcid = hd.dcid;
      rv = conn_call_recv_client_initial(conn, &hd.dcid);
      if (rv != 0) {
        return rv;
      }
    }
  } else {
    if (hd.tokenlen != 0) {
      do {
        if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("packet was ignored because token is not empty"))));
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
      return -226;
    }
    if (hd.version != conn->client_chosen_version && !conn->negotiated_version) {
      if (!vneg_available_versions_includes(conn->vneg.available_versions, conn->vneg.available_versionslen, hd.version)) {
        return -226;
      }
      rv = conn_call_version_negotiation(conn, hd.version, (conn->flags & 16U) ? &conn->retry_scid : &conn->rcid);
      if (rv != 0) {
        return rv;
      }
      ((void)(sizeof(((conn->vneg.version == hd.version) ? 1 : 0))), __c_stmt_expr({ if (conn->vneg.version == hd.version) { } else __assert_fail("conn->vneg.version == hd.version", __FILE__, 7060, __PRETTY_FUNCTION__); }));
    }
  }
  pktns = conn->in_pktns;
  crypto = &pktns->crypto.strm;
  encryption_level = NGTCP2_ENCRYPTION_LEVEL_INITIAL;
  if (hd.version == conn->client_chosen_version) {
    ckm = pktns->crypto.rx.ckm;
    hp_ctx = &pktns->crypto.rx.hp_ctx;
  } else {
    ((void)(sizeof(((conn->vneg.version == hd.version) ? 1 : 0))), __c_stmt_expr({ if (conn->vneg.version == hd.version) { } else __assert_fail("conn->vneg.version == hd.version", __FILE__, 7072, __PRETTY_FUNCTION__); }));
    ckm = conn->vneg.rx.ckm;
    hp_ctx = &conn->vneg.rx.hp_ctx;
  }
  break;
  case NGTCP2_PKT_HANDSHAKE:
    if (hd.version != conn->negotiated_version) {
      return -226;
    }
  if (!conn->hs_pktns->crypto.rx.ckm) {
    if (conn->server) {
      do {
        if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("Handshake packet at this point is unexpected and discarded"))));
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
      return (ngtcp2_ssize)pktlen;
    }
    do {
      if ((!(&conn->log)->log_write && !(&conn->log)->log_printf) || !((&conn->log)->events & (NGTCP2_LOG_EVENT_CON))) {
        break;
      }
      do {
        size_t log_nwrite;
        do {
          char * fmt_destp = (char *)(((&conn->log))->buf);
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
          (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((&conn->log))), 8))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((&conn->log)))->scid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_CON))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("buffering Handshake packet len=")));
          (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((pktlen)));
          *fmt_destp = '\x00';
          *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((&conn->log))->buf));
        } while (0);
        if (((&conn->log))->log_write) {
          ((&conn->log))->log_write(((&conn->log))->user_data, ((&conn->log))->buf, log_nwrite);
        } else {
          ((&conn->log))->log_printf(((&conn->log))->user_data, "%s", ((&conn->log))->buf);
        }
      } while (0);
    } while (0);
    rv = conn_buffer_pkt(conn, conn->hs_pktns, path, pi, pkt, pktlen, dgramlen, ts);
    if (rv != 0) {
      ((void)(sizeof(((ngtcp2_err_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal(rv)) { } else __assert_fail("ngtcp2_err_is_fatal(rv)", __FILE__, 7097, __PRETTY_FUNCTION__); }));
      return rv;
    }
    return (ngtcp2_ssize)pktlen;
  }
  pktns = conn->hs_pktns;
  crypto = &pktns->crypto.strm;
  encryption_level = NGTCP2_ENCRYPTION_LEVEL_HANDSHAKE;
  ckm = pktns->crypto.rx.ckm;
  hp_ctx = &pktns->crypto.rx.hp_ctx;
  break;
  default:
    ngtcp2_unreachable_fail("ngtcp2_conn.c", 7111, __func__);
  }
  hp_mask = conn->callbacks.hp_mask;
  decrypt = conn->callbacks.decrypt;
  aead = &pktns->crypto.ctx.aead;
  hp = &pktns->crypto.ctx.hp;
  ((void)(sizeof(((ckm) ? 1 : 0))), __c_stmt_expr({ if (ckm) { } else __assert_fail("ckm", __FILE__, 7119, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((hp_mask) ? 1 : 0))), __c_stmt_expr({ if (hp_mask) { } else __assert_fail("hp_mask", __FILE__, 7120, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((decrypt) ? 1 : 0))), __c_stmt_expr({ if (decrypt) { } else __assert_fail("decrypt", __FILE__, 7121, __PRETTY_FUNCTION__); }));
  rv = conn_ensure_decrypt_hp_buffer(conn, (size_t)nread + 4);
  if (rv != 0) {
    return rv;
  }
  nwrite = decrypt_hp(&hd, conn->crypto.decrypt_hp_buf.base, hp, pkt, pktlen, (size_t)nread, hp_ctx, hp_mask);
  if (nwrite < 0) {
    if (ngtcp2_err_is_fatal((int)nwrite)) {
      return nwrite;
    }
    do {
      if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("could not decrypt packet number"))));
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
    return -226;
  }
  hdpktlen = (size_t)nwrite;
  payload = pkt + hdpktlen;
  payloadlen = hd.len - hd.pkt_numlen;
  hd.pkt_num = ngtcp2_pkt_adjust_pkt_num(pktns->acktr.max_pkt_num, hd.pkt_num, hd.pkt_numlen);
  if (hd.pkt_num > ((int64_t)((1LL << 62) - 1))) {
    do {
      if ((!(&conn->log)->log_write && !(&conn->log)->log_printf) || !((&conn->log)->events & (NGTCP2_LOG_EVENT_PKT))) {
        break;
      }
      do {
        size_t log_nwrite;
        do {
          char * fmt_destp = (char *)(((&conn->log))->buf);
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
          (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((&conn->log))), 8))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((&conn->log)))->scid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_PKT))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("pkn=")));
          (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), ((hd.pkt_num)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" is greater than maximum pkn")));
          *fmt_destp = '\x00';
          *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((&conn->log))->buf));
        } while (0);
        if (((&conn->log))->log_write) {
          ((&conn->log))->log_write(((&conn->log))->user_data, ((&conn->log))->buf, log_nwrite);
        } else {
          ((&conn->log))->log_printf(((&conn->log))->user_data, "%s", ((&conn->log))->buf);
        }
      } while (0);
    } while (0);
    return -226;
  }
  ngtcp2_log_rx_pkt_hd(&conn->log, &hd);
  rv = ngtcp2_pkt_verify_reserved_bits(conn->crypto.decrypt_hp_buf.base[0]);
  if (rv != 0) {
    invalid_reserved_bits = 1;
    do {
      if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("packet has incorrect reserved bits"))));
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
  }
  if (pktns_pkt_num_is_duplicate(pktns, hd.pkt_num)) {
    do {
      if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("packet was discarded because of duplicated packet number"))));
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
    return -226;
  }
  rv = conn_ensure_decrypt_buffer(conn, payloadlen);
  if (rv != 0) {
    return rv;
  }
  nwrite = decrypt_pkt(conn->crypto.decrypt_buf.base, aead, payload, payloadlen, conn->crypto.decrypt_hp_buf.base, hdpktlen, hd.pkt_num, ckm, decrypt);
  if (nwrite < 0) {
    if (ngtcp2_err_is_fatal((int)nwrite)) {
      return nwrite;
    }
    if (hd.type == NGTCP2_PKT_HANDSHAKE && ++conn->crypto.decryption_failure_count >= pktns->crypto.ctx.max_decryption_failure) {
      return -233;
    }
    do {
      if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("could not decrypt packet payload"))));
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
    return -226;
  }
  if (invalid_reserved_bits) {
    return -203;
  }
  payload = conn->crypto.decrypt_buf.base;
  payloadlen = (size_t)nwrite;
  switch (hd.type) {
  case NGTCP2_PKT_INITIAL:
    if (!conn->server || ((conn->flags & 2U) && !ngtcp2_cid_eq(&conn->rcid, &hd.dcid))) {
      rv = conn_verify_dcid(conn, ((void *)0), &hd);
      if (rv != 0) {
        if (ngtcp2_err_is_fatal(rv)) {
          return rv;
        }
        do {
          if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("packet was ignored because of mismatched DCID"))));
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
        return -226;
      }
    }
  break;
  case NGTCP2_PKT_HANDSHAKE:
    rv = conn_verify_dcid(conn, ((void *)0), &hd);
  if (rv != 0) {
    if (ngtcp2_err_is_fatal(rv)) {
      return rv;
    }
    do {
      if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("packet was ignored because of mismatched DCID"))));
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
    return -226;
  }
  break;
  default:
    ngtcp2_unreachable_fail("ngtcp2_conn.c", 7229, __func__);
  }
  if (payloadlen == 0) {
    if (hd.type == NGTCP2_PKT_INITIAL) {
      return -226;
    }
    return -203;
  }
  if (!conn->server && hd.version != conn->client_chosen_version && !conn->negotiated_version) {
    conn->negotiated_version = hd.version;
    do {
      if ((!(&conn->log)->log_write && !(&conn->log)->log_printf) || !((&conn->log)->events & (NGTCP2_LOG_EVENT_CON))) {
        break;
      }
      do {
        size_t log_nwrite;
        do {
          char * fmt_destp = (char *)(((&conn->log))->buf);
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
          (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((&conn->log))), 8))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((&conn->log)))->scid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_CON))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("the negotiated version is 0x")));
          (fmt_destp) = ngtcp2_fmt_write_hexw(((fmt_destp)), ((ngtcp2_fmt_hexw_init((conn->negotiated_version), (8)))));
          *fmt_destp = '\x00';
          *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((&conn->log))->buf));
        } while (0);
        if (((&conn->log))->log_write) {
          ((&conn->log))->log_write(((&conn->log))->user_data, ((&conn->log))->buf, log_nwrite);
        } else {
          ((&conn->log))->log_printf(((&conn->log))->user_data, "%s", ((&conn->log))->buf);
        }
      } while (0);
    } while (0);
  }
  if (hd.type == NGTCP2_PKT_INITIAL && !(conn->flags & 2U)) {
    conn->flags |= 2U;
    if (!conn->server) {
      conn->dcid.current.cid = hd.scid;
    }
  }
  ngtcp2_qlog_pkt_received_start(&conn->qlog);
  for (; payloadlen; ) {
    nread = ngtcp2_frame_decoder_decode(&frd, &fr, payload, payloadlen);
    if (nread < 0) {
      return nread;
    }
    payload += nread;
    payloadlen -= (size_t)nread;
    switch (fr.hd.type) {
    case 2U:
    case 3U:
      fr.ack.ack_delay = 0;
    fr.ack.ack_delay_unscaled = 0;
    rv = ngtcp2_pkt_validate_ack(&fr.ack, conn->local.settings.initial_pkt_num);
    if (rv != 0) {
      return rv;
    }
    break;
    }
    ngtcp2_log_rx_fr(&conn->log, &hd, &fr);
    switch (fr.hd.type) {
    case 2U:
    case 3U:
      if (num_ack_processed >= 1) {
        break;
      }
    if (!conn->server && hd.type == NGTCP2_PKT_HANDSHAKE) {
      conn->flags |= 16384U;
    }
    rv = conn_recv_ack(conn, pktns, &fr.ack, pkt_ts, ts);
    if (rv != 0) {
      return rv;
    }
    ++num_ack_processed;
    break;
    case 0U:
      break;
    case 6U:
      if (!conn->server && !conn->negotiated_version && ngtcp2_vec_len(fr.stream.data, fr.stream.datacnt)) {
        conn->negotiated_version = hd.version;
        do {
          if ((!(&conn->log)->log_write && !(&conn->log)->log_printf) || !((&conn->log)->events & (NGTCP2_LOG_EVENT_CON))) {
            break;
          }
          do {
            size_t log_nwrite;
            do {
              char * fmt_destp = (char *)(((&conn->log))->buf);
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
              (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((&conn->log))), 8))));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((&conn->log)))->scid)));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_CON))))));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("the negotiated version is 0x")));
              (fmt_destp) = ngtcp2_fmt_write_hexw(((fmt_destp)), ((ngtcp2_fmt_hexw_init((conn->negotiated_version), (8)))));
              *fmt_destp = '\x00';
              *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((&conn->log))->buf));
            } while (0);
            if (((&conn->log))->log_write) {
              ((&conn->log))->log_write(((&conn->log))->user_data, ((&conn->log))->buf, log_nwrite);
            } else {
              ((&conn->log))->log_printf(((&conn->log))->user_data, "%s", ((&conn->log))->buf);
            }
          } while (0);
        } while (0);
      }
    rv = conn_recv_crypto(conn, encryption_level, crypto, &fr.stream, ts);
    if (rv != 0) {
      return rv;
    }
    require_ack = 1;
    break;
    case 28U:
      rv = conn_recv_connection_close(conn, &fr.connection_close);
    if (rv != 0) {
      return rv;
    }
    ngtcp2_qlog_write_frame(&conn->qlog, &fr);
    ngtcp2_qlog_pkt_received_end(&conn->qlog, &hd, pktlen);
    return -224;
    case 1U:
      ++conn->cstat.ping_recv;
    require_ack = 1;
    break;
    default:
      return -203;
    }
    ngtcp2_qlog_write_frame(&conn->qlog, &fr);
  }
  if (hd.type == NGTCP2_PKT_HANDSHAKE) {
    conn->dcid.current.flags |= 1U;
  }
  ngtcp2_qlog_pkt_received_end(&conn->qlog, &hd, pktlen);
  rv = pktns_commit_recv_pkt_num(pktns, hd.pkt_num, pi, require_ack, pkt_ts);
  if (rv != 0) {
    return rv;
  }
  conn_restart_timer_on_read(conn, ts);
  ngtcp2_qlog_metrics_updated(&conn->qlog, &conn->cstat);
  return (ngtcp2_ssize)pktlen;
}

c_fn static int is_unrecoverable_error(int liberr) {
  switch (liberr) {
  case -213:
  case -215:
  case -216:
  case -225:
  case -237:
  case -228:
    return 1;
  }
  return 0;
}

c_fn static ngtcp2_ssize conn_recv_handshake_cpkt(ngtcp2_conn * conn, const ngtcp2_path * path, const ngtcp2_pkt_info * pi, const uint8_t * pkt, size_t pktlen, ngtcp2_tstamp ts) {
  ngtcp2_ssize nread;
  size_t dgramlen = pktlen;
  const uint8_t * origpkt = pkt;
  uint32_t version;
  if (pktlen == 0) {
    return 0;
  }
  if (ngtcp2_path_eq(&conn->dcid.current.ps.path, path)) {
    conn->dcid.current.bytes_recv += dgramlen;
  }
  while (pktlen) {
    nread = conn_recv_handshake_pkt(conn, path, pi, pkt, pktlen, dgramlen, ts, ts);
    if (nread < 0) {
      if (ngtcp2_err_is_fatal((int)nread)) {
        return nread;
      }
      if (nread == -224) {
        return -224;
      }
      if ((pkt[0] & 128U) && pktlen > 4) {
        ngtcp2_get_uint32be(&version, &pkt[1]);
        if (ngtcp2_pkt_get_type_long(version, pkt[0]) == NGTCP2_PKT_INITIAL) {
          if (conn->server) {
            if (is_unrecoverable_error((int)nread)) {
              return nread;
            }
            ++conn->cstat.pkt_discarded;
            if (conn->in_pktns && conn->in_pktns->acktr.max_pkt_num == -1) {
              return -232;
            }
            return (ngtcp2_ssize)dgramlen;
          }
          if (is_unrecoverable_error((int)nread)) {
            return nread;
          }
          ++conn->cstat.pkt_discarded;
          return (ngtcp2_ssize)dgramlen;
        }
      }
      if (nread == -226) {
        ++conn->cstat.pkt_discarded;
        return (ngtcp2_ssize)dgramlen;
      }
      return nread;
    }
    if (nread == 0) {
      ((void)(sizeof(((!(pkt[0] & 128U)) ? 1 : 0))), __c_stmt_expr({ if (!(pkt[0] & 128U)) { } else __assert_fail("!(pkt[0] & NGTCP2_HEADER_FORM_BIT)", __FILE__, 7461, __PRETTY_FUNCTION__); }));
      return pkt - origpkt;
    }
    ((void)(sizeof(((pktlen >= (size_t)nread) ? 1 : 0))), __c_stmt_expr({ if (pktlen >= (size_t)nread) { } else __assert_fail("pktlen >= (size_t)nread", __FILE__, 7465, __PRETTY_FUNCTION__); }));
    pkt += nread;
    pktlen -= (size_t)nread;
    ++conn->cstat.pkt_recv;
    conn->cstat.bytes_recv += (uint64_t)nread;
    do {
      if ((!(&conn->log)->log_write && !(&conn->log)->log_printf) || !((&conn->log)->events & (NGTCP2_LOG_EVENT_PKT))) {
        break;
      }
      do {
        size_t log_nwrite;
        do {
          char * fmt_destp = (char *)(((&conn->log))->buf);
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
          (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((&conn->log))), 8))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((&conn->log)))->scid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_PKT))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("read packet ")));
          (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), ((nread)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" left ")));
          (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((pktlen)));
          *fmt_destp = '\x00';
          *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((&conn->log))->buf));
        } while (0);
        if (((&conn->log))->log_write) {
          ((&conn->log))->log_write(((&conn->log))->user_data, ((&conn->log))->buf, log_nwrite);
        } else {
          ((&conn->log))->log_printf(((&conn->log))->user_data, "%s", ((&conn->log))->buf);
        }
      } while (0);
    } while (0);
  }
  return (ngtcp2_ssize)dgramlen;
}

c_fn int ngtcp2_conn_init_stream(ngtcp2_conn * conn, ngtcp2_strm * strm, int64_t stream_id, void * stream_user_data) {
  int rv;
  uint64_t max_rx_offset;
  uint64_t max_tx_offset;
  int local_stream = conn_local_stream(conn, stream_id);
  int bidi = bidi_stream(stream_id);
  ((void)(sizeof(((conn->remote.transport_params) ? 1 : 0))), __c_stmt_expr({ if (conn->remote.transport_params) { } else __assert_fail("conn->remote.transport_params", __FILE__, 7487, __PRETTY_FUNCTION__); }));
  if (bidi_stream(stream_id)) {
    if (local_stream) {
      max_rx_offset = conn->local.transport_params.initial_max_stream_data_bidi_local;
      max_tx_offset = conn->remote.transport_params->initial_max_stream_data_bidi_remote;
    } else {
      max_rx_offset = conn->local.transport_params.initial_max_stream_data_bidi_remote;
      max_tx_offset = conn->remote.transport_params->initial_max_stream_data_bidi_local;
    }
  } else
    if (local_stream) {
      max_rx_offset = 0;
      max_tx_offset = conn->remote.transport_params->initial_max_stream_data_uni;
    } else {
      max_rx_offset = conn->local.transport_params.initial_max_stream_data_uni;
      max_tx_offset = 0;
    }
  ngtcp2_strm_init(strm, stream_id, 0U, max_rx_offset, max_tx_offset, stream_user_data, &conn->frc_objalloc, conn->mem);
  if (!bidi) {
    if (local_stream) {
      ngtcp2_strm_shutdown(strm, 1U);
    } else {
      ngtcp2_strm_shutdown(strm, 2U);
      strm->flags |= 64U;
    }
  }
  rv = ngtcp2_map_insert(&conn->strms, (ngtcp2_map_key_type)strm->stream_id, strm);
  if (rv != 0) {
    ((void)(sizeof(((rv != -201) ? 1 : 0))), __c_stmt_expr({ if (rv != -201) { } else __assert_fail("rv != NGTCP2_ERR_INVALID_ARGUMENT", __FILE__, 7525, __PRETTY_FUNCTION__); }));
    goto fail;
  }
  return 0;
  fail:
  ngtcp2_strm_free(strm);
  return rv;
}

c_fn static int conn_emit_pending_stream_data(ngtcp2_conn * conn, ngtcp2_strm * strm, uint64_t rx_offset) {
  size_t datalen;
  const uint8_t * data;
  int rv;
  uint64_t offset;
  uint32_t sdflags;
  int handshake_completed = conn_is_tls_handshake_completed(conn);
  if (!strm->rx.rob) {
    return 0;
  }
  for (; ; ) {
    if (strm->flags & 16U) {
      datalen = ngtcp2_strm_discard_ordered_data(strm, rx_offset);
      if (datalen) {
        ngtcp2_conn_extend_max_offset(conn, datalen);
      }
      return 0;
    }
    datalen = ngtcp2_rob_data_at(strm->rx.rob, &data, rx_offset);
    if (datalen == 0) {
      ((void)(sizeof(((rx_offset == ngtcp2_strm_rx_offset(strm)) ? 1 : 0))), __c_stmt_expr({ if (rx_offset == ngtcp2_strm_rx_offset(strm)) { } else __assert_fail("rx_offset == ngtcp2_strm_rx_offset(strm)", __FILE__, 7579, __PRETTY_FUNCTION__); }));
      return 0;
    }
    offset = rx_offset;
    rx_offset += datalen;
    sdflags = 0U;
    if ((strm->flags & 1U) && rx_offset == strm->rx.last_offset) {
      sdflags |= 1U;
      strm->flags |= 262144U;
    }
    if (!handshake_completed) {
      sdflags |= 2U;
    }
    rv = conn_call_recv_stream_data(conn, strm, sdflags, offset, data, datalen);
    if (rv != 0) {
      return rv;
    }
    ngtcp2_rob_pop(strm->rx.rob, rx_offset - datalen, datalen);
  }
}

c_fn static int conn_recv_crypto(ngtcp2_conn * conn, ngtcp2_encryption_level encryption_level, ngtcp2_strm * crypto, const ngtcp2_stream * fr, ngtcp2_tstamp ts) {
  uint64_t fr_end_offset;
  uint64_t rx_offset;
  int rv;
  ngtcp2_ssize nwrite;
  size_t max_offset;
  if (fr->datacnt == 0) {
    if (encryption_level != NGTCP2_ENCRYPTION_LEVEL_INITIAL && ngtcp2_ratelim_drain(&conn->glitch_rlim, 1, ts) != 0) {
      return -503;
    }
    return 0;
  }
  fr_end_offset = fr->offset + fr->data[0].len;
  if (((1ULL << 62) - 1) < fr_end_offset) {
    return -217;
  }
  switch (encryption_level) {
  case NGTCP2_ENCRYPTION_LEVEL_INITIAL:
    max_offset = (64 * 1024);
  break;
  case NGTCP2_ENCRYPTION_LEVEL_HANDSHAKE:
    max_offset = (64 * 1024);
  break;
  case NGTCP2_ENCRYPTION_LEVEL_1RTT:
    max_offset = (256 * 1024);
  break;
  default:
    ngtcp2_unreachable_fail("ngtcp2_conn.c", 7669, __func__);
  }
  if (fr_end_offset > max_offset) {
    return -229;
  }
  rx_offset = ngtcp2_strm_rx_offset(crypto);
  if (fr_end_offset <= rx_offset) {
    if (encryption_level != NGTCP2_ENCRYPTION_LEVEL_INITIAL && ngtcp2_ratelim_drain(&conn->glitch_rlim, 1, ts) != 0) {
      return -503;
    }
    if (conn->server && !(conn->flags & 512U) && encryption_level == NGTCP2_ENCRYPTION_LEVEL_INITIAL) {
      conn->flags |= 512U;
      conn->in_pktns->rtb.probe_pkt_left = 1;
      conn->hs_pktns->rtb.probe_pkt_left = 1;
    }
    return 0;
  }
  crypto->rx.last_offset = ngtcp2_max_unsigned_long_int((crypto->rx.last_offset), (fr_end_offset));
  if (fr->offset <= rx_offset) {
    size_t ncut = (size_t)(rx_offset - fr->offset);
    const uint8_t * data = fr->data[0].base + ncut;
    size_t datalen = fr->data[0].len - ncut;
    uint64_t offset = rx_offset;
    rx_offset += datalen;
    rv = ngtcp2_strm_update_rx_offset(crypto, rx_offset);
    if (rv != 0) {
      return rv;
    }
    rv = conn_call_recv_crypto_data(conn, encryption_level, offset, data, datalen);
    if (rv != 0) {
      return rv;
    }
    rv = conn_emit_pending_crypto_data(conn, encryption_level, crypto, rx_offset);
    if (rv != 0) {
      return rv;
    }
    return 0;
  }
  if (fr_end_offset - rx_offset > 65536) {
    return -229;
  }
  nwrite = ngtcp2_strm_recv_reordering(crypto, fr->data[0].base, fr->data[0].len, fr->offset);
  if (nwrite < 0) {
    return (int)nwrite;
  }
  if (encryption_level != NGTCP2_ENCRYPTION_LEVEL_INITIAL && nwrite == 0 && ngtcp2_ratelim_drain(&conn->glitch_rlim, 1, ts) != 0) {
    return -503;
  }
  return 0;
}

c_fn static int conn_max_data_violated(const ngtcp2_conn * conn, uint64_t datalen) {
  return conn->rx.max_offset - conn->rx.offset < datalen;
}

c_fn static int conn_recv_stream(ngtcp2_conn * conn, const ngtcp2_stream * fr, ngtcp2_tstamp ts) {
  int rv;
  ngtcp2_strm * strm;
  ngtcp2_idtr * idtr;
  uint64_t rx_offset;
  uint64_t fr_end_offset;
  int local_stream;
  int bidi;
  uint64_t datalen = ngtcp2_vec_len(fr->data, fr->datacnt);
  uint32_t sdflags = 0U;
  ngtcp2_ssize nwrite;
  local_stream = conn_local_stream(conn, fr->stream_id);
  bidi = bidi_stream(fr->stream_id);
  if (bidi) {
    if (local_stream) {
      if (conn->tx.bidi.next_stream_id <= fr->stream_id) {
        return -221;
      }
    } else
      if (conn->rx.bidi.max_streams < ngtcp2_ord_stream_id(fr->stream_id)) {
        return -211;
      }
    idtr = &conn->bidi.idtr;
  } else {
    if (local_stream) {
      return -221;
    }
    if (conn->rx.uni.max_streams < ngtcp2_ord_stream_id(fr->stream_id)) {
      return -211;
    }
    idtr = &conn->uni.idtr;
  }
  if (((1ULL << 62) - 1) - datalen < fr->offset) {
    return -209;
  }
  strm = ngtcp2_conn_find_stream(conn, fr->stream_id);
  if (strm == ((void *)0)) {
    if (local_stream) {
      if (ngtcp2_ratelim_drain(&conn->glitch_rlim, 1, ts) != 0) {
        return -503;
      }
      return 0;
    }
    rv = ngtcp2_idtr_open(idtr, fr->stream_id);
    if (rv != 0) {
      if (ngtcp2_err_is_fatal(rv)) {
        return rv;
      }
      ((void)(sizeof(((rv == -207) ? 1 : 0))), __c_stmt_expr({ if (rv == -207) { } else __assert_fail("rv == NGTCP2_ERR_STREAM_IN_USE", __FILE__, 7849, __PRETTY_FUNCTION__); }));
      if (ngtcp2_ratelim_drain(&conn->glitch_rlim, 1, ts) != 0) {
        return -503;
      }
      return 0;
    }
    strm = ngtcp2_objalloc_strm_get(&conn->strm_objalloc);
    if (strm == ((void *)0)) {
      return -501;
    }
    rv = ngtcp2_conn_init_stream(conn, strm, fr->stream_id, ((void *)0));
    if (rv != 0) {
      ngtcp2_objalloc_strm_release(&conn->strm_objalloc, strm);
      return rv;
    }
    rv = conn_call_stream_open(conn, strm);
    if (rv != 0) {
      return rv;
    }
  }
  fr_end_offset = fr->offset + datalen;
  if (strm->rx.max_offset < fr_end_offset) {
    return -209;
  }
  if (fr->fin) {
    if (strm->flags & 1U) {
      if (strm->rx.last_offset != fr_end_offset) {
        return -212;
      }
    } else
      if (strm->rx.last_offset > fr_end_offset) {
        return -212;
      }
  } else
    if ((strm->flags & 1U) && strm->rx.last_offset < fr_end_offset) {
      return -212;
    }
  if (strm->rx.last_offset < fr_end_offset) {
    uint64_t len = fr_end_offset - strm->rx.last_offset;
    if (conn_max_data_violated(conn, len)) {
      return -209;
    }
    conn->rx.offset += len;
  }
  rx_offset = ngtcp2_strm_rx_offset(strm);
  if (fr->fin) {
    if (strm->flags & 1U) {
      if (strm->flags & 8U) {
        return 0;
      }
      if (rx_offset == fr_end_offset) {
        return 0;
      }
    } else {
      strm->rx.last_offset = fr_end_offset;
      ngtcp2_strm_shutdown(strm, 1U);
    }
  } else {
    strm->rx.last_offset = ngtcp2_max_unsigned_long_int((strm->rx.last_offset), (fr_end_offset));
    if (fr_end_offset <= rx_offset || (strm->flags & 8U)) {
      return 0;
    }
  }
  if (fr->offset <= rx_offset) {
    size_t ncut = (size_t)(rx_offset - fr->offset);
    uint64_t offset = rx_offset;
    const uint8_t * data;
    int fin;
    if (fr->datacnt) {
      data = fr->data[0].base + ncut;
      datalen -= ncut;
      rx_offset += datalen;
      rv = ngtcp2_strm_update_rx_offset(strm, rx_offset);
      if (rv != 0) {
        return rv;
      }
    } else {
      data = ((void *)0);
      datalen = 0;
    }
    if (strm->flags & 16U) {
      datalen += ngtcp2_strm_discard_ordered_data(strm, rx_offset);
      ngtcp2_conn_extend_max_offset(conn, datalen);
    } else {
      fin = (strm->flags & 1U) && rx_offset == strm->rx.last_offset;
      ((void)(sizeof(((fin || datalen) ? 1 : 0))), __c_stmt_expr({ if (fin || datalen) { } else __assert_fail("fin || datalen", __FILE__, 7957, __PRETTY_FUNCTION__); }));
      if (fin) {
        sdflags |= 1U;
        strm->flags |= 262144U;
      }
      if (!conn_is_tls_handshake_completed(conn)) {
        sdflags |= 2U;
      }
      rv = conn_call_recv_stream_data(conn, strm, sdflags, offset, data, (size_t)datalen);
      if (rv != 0) {
        return rv;
      }
      rv = conn_emit_pending_stream_data(conn, strm, rx_offset);
      if (rv != 0) {
        return rv;
      }
    }
  } else
    if (fr->datacnt) {
      nwrite = ngtcp2_strm_recv_reordering(strm, fr->data[0].base, fr->data[0].len, fr->offset);
      if (nwrite < 0) {
        return (int)nwrite;
      }
    }
  return ngtcp2_conn_close_stream_if_shut_rdwr(conn, strm);
}

c_fn static int conn_reset_stream(ngtcp2_conn * conn, ngtcp2_strm * strm, uint64_t app_error_code) {
  strm->flags |= 1024U | 32768U;
  strm->tx.reset_stream_app_error_code = app_error_code;
  return ngtcp2_conn_tx_strmq_push_if_not(conn, strm);
}

c_fn static int conn_stop_sending(ngtcp2_conn * conn, ngtcp2_strm * strm, uint64_t app_error_code) {
  strm->flags |= 512U | 65536U;
  strm->tx.stop_sending_app_error_code = app_error_code;
  return ngtcp2_conn_tx_strmq_push_if_not(conn, strm);
}

c_fn static void handle_max_remote_streams_extension(uint64_t * punsent_max_remote_streams, size_t n) {
  if ((1LL << 60) < n || *punsent_max_remote_streams > (uint64_t)((1LL << 60) - n)) {
    *punsent_max_remote_streams = (1LL << 60);
  } else {
    *punsent_max_remote_streams += n;
  }
}

c_fn static int conn_recv_reset_stream(ngtcp2_conn * conn, const ngtcp2_reset_stream * fr, ngtcp2_tstamp ts) {
  ngtcp2_strm * strm;
  int local_stream = conn_local_stream(conn, fr->stream_id);
  int bidi = bidi_stream(fr->stream_id);
  uint64_t datalen;
  ngtcp2_idtr * idtr;
  int rv;
  if (bidi) {
    if (local_stream) {
      if (conn->tx.bidi.next_stream_id <= fr->stream_id) {
        return -221;
      }
    } else
      if (conn->rx.bidi.max_streams < ngtcp2_ord_stream_id(fr->stream_id)) {
        return -211;
      }
    idtr = &conn->bidi.idtr;
  } else {
    if (local_stream) {
      return -221;
    }
    if (conn->rx.uni.max_streams < ngtcp2_ord_stream_id(fr->stream_id)) {
      return -211;
    }
    idtr = &conn->uni.idtr;
  }
  if (((1ULL << 62) - 1) < fr->final_size) {
    return -209;
  }
  strm = ngtcp2_conn_find_stream(conn, fr->stream_id);
  if (strm == ((void *)0)) {
    if (local_stream) {
      if (ngtcp2_ratelim_drain(&conn->glitch_rlim, 1, ts) != 0) {
        return -503;
      }
      return 0;
    }
    rv = ngtcp2_idtr_open(idtr, fr->stream_id);
    if (rv != 0) {
      if (ngtcp2_err_is_fatal(rv)) {
        return rv;
      }
      ((void)(sizeof(((rv == -207) ? 1 : 0))), __c_stmt_expr({ if (rv == -207) { } else __assert_fail("rv == NGTCP2_ERR_STREAM_IN_USE", __FILE__, 8121, __PRETTY_FUNCTION__); }));
      if (ngtcp2_ratelim_drain(&conn->glitch_rlim, 1, ts) != 0) {
        return -503;
      }
      return 0;
    }
    if (conn_initial_stream_rx_offset(conn, fr->stream_id) < fr->final_size || conn_max_data_violated(conn, fr->final_size)) {
      return -209;
    }
    strm = ngtcp2_objalloc_strm_get(&conn->strm_objalloc);
    if (strm == ((void *)0)) {
      return -501;
    }
    rv = ngtcp2_conn_init_stream(conn, strm, fr->stream_id, ((void *)0));
    if (rv != 0) {
      ngtcp2_objalloc_strm_release(&conn->strm_objalloc, strm);
      return rv;
    }
    rv = conn_call_stream_open(conn, strm);
    if (rv != 0) {
      return rv;
    }
  }
  if (strm->flags & 1U) {
    if (strm->rx.last_offset != fr->final_size) {
      return -212;
    }
  } else
    if (strm->rx.last_offset > fr->final_size) {
      return -212;
    }
  if (strm->flags & 8U) {
    return 0;
  }
  if (strm->rx.max_offset < fr->final_size) {
    return -209;
  }
  datalen = fr->final_size - strm->rx.last_offset;
  if (conn_max_data_violated(conn, datalen)) {
    return -209;
  }
  rv = conn_call_stream_reset(conn, fr->stream_id, fr->final_size, fr->app_error_code, strm->stream_user_data);
  if (rv != 0) {
    return rv;
  }
  conn->rx.offset += datalen;
  strm->rx.last_offset = fr->final_size;
  strm->flags |= 1U | 8U | 16384U;
  strm->rx.app_error_code = fr->app_error_code;
  ngtcp2_strm_set_app_error_code(strm, fr->app_error_code);
  ngtcp2_conn_extend_max_offset(conn, fr->final_size - ngtcp2_strm_rx_offset(strm));
  ngtcp2_strm_discard_rx_data(strm);
  return ngtcp2_conn_close_stream_if_shut_rdwr(conn, strm);
}

c_fn static int conn_recv_stop_sending(ngtcp2_conn * conn, const ngtcp2_stop_sending * fr, ngtcp2_tstamp ts) {
  int rv;
  ngtcp2_strm * strm;
  ngtcp2_idtr * idtr;
  int local_stream = conn_local_stream(conn, fr->stream_id);
  int bidi = bidi_stream(fr->stream_id);
  if (bidi) {
    if (local_stream) {
      if (conn->tx.bidi.next_stream_id <= fr->stream_id) {
        return -221;
      }
    } else
      if (conn->rx.bidi.max_streams < ngtcp2_ord_stream_id(fr->stream_id)) {
        return -211;
      }
    idtr = &conn->bidi.idtr;
  } else {
    if (!local_stream || conn->tx.uni.next_stream_id <= fr->stream_id) {
      return -221;
    }
    idtr = &conn->uni.idtr;
  }
  strm = ngtcp2_conn_find_stream(conn, fr->stream_id);
  if (strm == ((void *)0)) {
    if (local_stream) {
      if (ngtcp2_ratelim_drain(&conn->glitch_rlim, 1, ts) != 0) {
        return -503;
      }
      return 0;
    }
    rv = ngtcp2_idtr_open(idtr, fr->stream_id);
    if (rv != 0) {
      if (ngtcp2_err_is_fatal(rv)) {
        return rv;
      }
      ((void)(sizeof(((rv == -207) ? 1 : 0))), __c_stmt_expr({ if (rv == -207) { } else __assert_fail("rv == NGTCP2_ERR_STREAM_IN_USE", __FILE__, 8261, __PRETTY_FUNCTION__); }));
      if (ngtcp2_ratelim_drain(&conn->glitch_rlim, 1, ts) != 0) {
        return -503;
      }
      return 0;
    }
    strm = ngtcp2_objalloc_strm_get(&conn->strm_objalloc);
    if (strm == ((void *)0)) {
      return -501;
    }
    rv = ngtcp2_conn_init_stream(conn, strm, fr->stream_id, ((void *)0));
    if (rv != 0) {
      ngtcp2_objalloc_strm_release(&conn->strm_objalloc, strm);
      return rv;
    }
    rv = conn_call_stream_open(conn, strm);
    if (rv != 0) {
      return rv;
    }
  }
  if (strm->flags & 2048U) {
    return 0;
  }
  ngtcp2_strm_set_app_error_code(strm, fr->app_error_code);
  rv = conn_call_recv_stop_sending(conn, fr->stream_id, fr->app_error_code, strm->stream_user_data);
  if (rv != 0) {
    return rv;
  }
  if (!ngtcp2_strm_is_all_tx_data_fin_acked(strm) && !(strm->flags & 4U)) {
    strm->flags |= 4U;
    rv = conn_reset_stream(conn, strm, fr->app_error_code);
    if (rv != 0) {
      return rv;
    }
  }
  strm->flags |= 2U | 2048U;
  ngtcp2_strm_streamfrq_clear(strm);
  return 0;
}

c_fn static int check_stateless_reset(const ngtcp2_dcid * dcid, const ngtcp2_path * path, const ngtcp2_pkt_stateless_reset2 * sr) {
  return ngtcp2_dcid_verify_stateless_reset_token(dcid, path, &sr->token) == 0;
}

c_fn static int conn_on_stateless_reset(ngtcp2_conn * conn, const ngtcp2_path * path, const uint8_t * payload, size_t payloadlen) {
  int rv;
  ngtcp2_pv * pv = conn->pv;
  ngtcp2_pkt_stateless_reset2 sr;
  rv = ngtcp2_pkt_decode_stateless_reset(&sr, payload, payloadlen);
  if (rv != 0) {
    return rv;
  }
  if (!check_stateless_reset(&conn->dcid.current, path, &sr) && (!pv || (!check_stateless_reset(&pv->dcid, path, &sr) && (!(pv->flags & 4U) || !check_stateless_reset(&pv->fallback_dcid, path, &sr))))) {
    rv = ngtcp2_dcidtr_verify_stateless_reset(&conn->dcid.dtr, path, &sr.token);
    if (rv != 0) {
      return rv;
    }
  }
  conn->state = NGTCP2_CS_DRAINING;
  ngtcp2_log_rx_sr(&conn->log, &sr);
  ngtcp2_qlog_stateless_reset_pkt_received(&conn->qlog, &sr);
  return conn_call_recv_stateless_reset(conn, &sr);
}

c_fn static int conn_recv_max_streams(ngtcp2_conn * conn, const ngtcp2_max_streams * fr) {
  if (fr->max_streams > (1LL << 60)) {
    return -217;
  }
  if (fr->type == 18U) {
    if (conn->tx.bidi.max_streams < fr->max_streams) {
      conn->tx.bidi.max_streams = fr->max_streams;
      return conn_call_extend_max_local_streams_bidi(conn, fr->max_streams);
    }
    return 0;
  }
  if (conn->tx.uni.max_streams < fr->max_streams) {
    conn->tx.uni.max_streams = fr->max_streams;
    return conn_call_extend_max_local_streams_uni(conn, fr->max_streams);
  }
  return 0;
}

c_fn static int conn_recv_new_connection_id(ngtcp2_conn * conn, const ngtcp2_new_connection_id * fr) {
  size_t len;
  ngtcp2_pv * pv = conn->pv;
  int rv;
  size_t extra_dcid = 0;
  if (conn->dcid.current.cid.datalen == 0) {
    return -203;
  }
  if (ngtcp2_gaptr_is_pushed(&conn->dcid.seqgap, fr->seq, 1)) {
    return 0;
  }
  rv = ngtcp2_gaptr_push(&conn->dcid.seqgap, fr->seq, 1);
  if (rv != 0) {
    return rv;
  }
  if (ngtcp2_ksl_len(&conn->dcid.seqgap.gap) > 32) {
    ngtcp2_gaptr_drop_first_gap(&conn->dcid.seqgap);
  }
  if (fr->retire_prior_to > fr->seq) {
    return -217;
  }
  if (ngtcp2_cid_eq(&conn->dcid.current.cid, &fr->cid)) {
    return -203;
  }
  if (pv && (ngtcp2_cid_eq(&pv->dcid.cid, &fr->cid) || ((pv->flags & 4U) && ngtcp2_cid_eq(&pv->fallback_dcid.cid, &fr->cid)))) {
    return -203;
  }
  rv = ngtcp2_dcidtr_verify_cid_uniqueness(&conn->dcid.dtr, &fr->cid);
  if (rv != 0) {
    return rv;
  }
  if (conn->dcid.retire_prior_to < fr->retire_prior_to) {
    conn->dcid.retire_prior_to = fr->retire_prior_to;
    rv = ngtcp2_dcidtr_retire_unused_or_bound_dcid_prior_to(&conn->dcid.dtr, fr->retire_prior_to, dcidtr_on_retire, conn);
    if (rv != 0) {
      return rv;
    }
  } else
    if (fr->seq < conn->dcid.retire_prior_to) {
      if (ngtcp2_dcidtr_check_retired_seq_tracked(&conn->dcid.dtr, fr->seq)) {
        return 0;
      }
      rv = ngtcp2_dcidtr_track_retired_seq(&conn->dcid.dtr, fr->seq);
      if (rv != 0) {
        return rv;
      }
      return conn_enqueue_retire_connection_id(conn, fr->seq);
    }
  len = ngtcp2_dcidtr_unused_or_bound_len(&conn->dcid.dtr);
  if (conn->dcid.current.seq >= conn->dcid.retire_prior_to) {
    ++extra_dcid;
  }
  if (pv) {
    if (pv->dcid.seq != conn->dcid.current.seq && pv->dcid.seq >= conn->dcid.retire_prior_to) {
      ++extra_dcid;
    }
    if ((pv->flags & 4U) && pv->fallback_dcid.seq != conn->dcid.current.seq && pv->fallback_dcid.seq >= conn->dcid.retire_prior_to) {
      ++extra_dcid;
    }
  }
  if (conn->local.transport_params.active_connection_id_limit <= len + extra_dcid) {
    return -210;
  }
  if (len >= 8) {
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
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("too many connection ID"))));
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
    return 0;
  }
  ngtcp2_dcidtr_push_unused(&conn->dcid.dtr, fr->seq, &fr->cid, &fr->token);
  return 0;
}

c_fn static int conn_post_process_recv_new_connection_id(ngtcp2_conn * conn, ngtcp2_tstamp ts) {
  ngtcp2_pv * pv = conn->pv;
  ngtcp2_dcid dcid;
  int rv;
  if (conn->dcid.current.seq < conn->dcid.retire_prior_to) {
    if (ngtcp2_dcidtr_unused_empty(&conn->dcid.dtr)) {
      return 0;
    }
    rv = conn_retire_active_dcid(conn, &conn->dcid.current, ts);
    if (rv != 0) {
      return rv;
    }
    ngtcp2_dcidtr_pop_unused_cid_token(&conn->dcid.dtr, &dcid);
    if (pv) {
      if (conn->dcid.current.seq == pv->dcid.seq) {
        ngtcp2_dcid_copy_cid_token(&pv->dcid, &dcid);
      }
      if ((pv->flags & 4U) && conn->dcid.current.seq == pv->fallback_dcid.seq) {
        ngtcp2_dcid_copy_cid_token(&pv->fallback_dcid, &dcid);
      }
    }
    ngtcp2_dcid_copy_cid_token(&conn->dcid.current, &dcid);
    rv = conn_call_activate_dcid(conn, &conn->dcid.current);
    if (rv != 0) {
      return rv;
    }
  }
  if (pv) {
    if (pv->dcid.seq < conn->dcid.retire_prior_to) {
      if (ngtcp2_dcidtr_unused_empty(&conn->dcid.dtr)) {
        do {
          if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PTV)))) {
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
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PTV)))))));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("path migration is aborted because connection ID isretired and no unused connection ID is available"))));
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
        return conn_abort_pv(conn, ts);
      }
      rv = conn_retire_active_dcid(conn, &pv->dcid, ts);
      if (rv != 0) {
        return rv;
      }
      ngtcp2_dcidtr_pop_unused_cid_token(&conn->dcid.dtr, &dcid);
      if ((pv->flags & 4U) && pv->dcid.seq == pv->fallback_dcid.seq) {
        ngtcp2_dcid_copy_cid_token(&pv->fallback_dcid, &dcid);
      }
      ngtcp2_dcid_copy_cid_token(&pv->dcid, &dcid);
      rv = conn_call_activate_dcid(conn, &pv->dcid);
      if (rv != 0) {
        return rv;
      }
    }
    if ((pv->flags & 4U) && pv->fallback_dcid.seq < conn->dcid.retire_prior_to) {
      if (ngtcp2_dcidtr_unused_empty(&conn->dcid.dtr)) {
        return conn_abort_pv(conn, ts);
      }
      rv = conn_retire_active_dcid(conn, &pv->fallback_dcid, ts);
      if (rv != 0) {
        return rv;
      }
      ngtcp2_dcidtr_pop_unused_cid_token(&conn->dcid.dtr, &dcid);
      ngtcp2_dcid_copy_cid_token(&pv->fallback_dcid, &dcid);
      rv = conn_call_activate_dcid(conn, &pv->fallback_dcid);
      if (rv != 0) {
        return rv;
      }
    }
  }
  return 0;
}

c_fn static int conn_recv_retire_connection_id(ngtcp2_conn * conn, const ngtcp2_pkt_hd * hd, const ngtcp2_retire_connection_id * fr, ngtcp2_tstamp ts) {
  ngtcp2_ksl_it it;
  ngtcp2_scid * scid;
  if (conn->oscid.datalen == 0 || conn->scid.last_seq < fr->seq) {
    return -203;
  }
  for (it = ngtcp2_ksl_begin(&conn->scid.set); !ngtcp2_ksl_it_end(&it); ngtcp2_ksl_it_next(&it)) {
    scid = ngtcp2_ksl_it_get(&it);
    if (scid->seq == fr->seq) {
      if (ngtcp2_cid_eq(&scid->cid, &hd->dcid)) {
        return -203;
      }
      if (!(scid->flags & 2U)) {
        scid->flags |= 2U;
        ++conn->scid.num_retired;
      }
      if (scid->pe.index != (18446744073709551615UL)) {
        ngtcp2_pq_remove(&conn->scid.used, &scid->pe);
        scid->pe.index = (18446744073709551615UL);
      }
      scid->retired_ts = ts;
      return ngtcp2_pq_push(&conn->scid.used, &scid->pe);
    }
  }
  return 0;
}

c_fn static int conn_recv_new_token(ngtcp2_conn * conn, const ngtcp2_new_token * fr) {
  if (conn->server) {
    return -203;
  }
  if (fr->tokenlen == 0) {
    return -217;
  }
  return conn_call_recv_new_token(conn, fr->token, fr->tokenlen);
}

c_fn static int conn_recv_streams_blocked_bidi(ngtcp2_conn * conn, ngtcp2_streams_blocked * fr) {
  if (fr->max_streams > conn->rx.bidi.max_streams) {
    return -211;
  }
  return 0;
}

c_fn static int conn_recv_streams_blocked_uni(ngtcp2_conn * conn, ngtcp2_streams_blocked * fr) {
  if (fr->max_streams > conn->rx.uni.max_streams) {
    return -211;
  }
  return 0;
}

c_fn static int conn_recv_stream_data_blocked(ngtcp2_conn * conn, ngtcp2_stream_data_blocked * fr) {
  int rv;
  ngtcp2_strm * strm;
  ngtcp2_idtr * idtr;
  int local_stream = conn_local_stream(conn, fr->stream_id);
  int bidi = bidi_stream(fr->stream_id);
  uint64_t datalen;
  if (bidi) {
    if (local_stream) {
      if (conn->tx.bidi.next_stream_id <= fr->stream_id) {
        return -221;
      }
    } else
      if (conn->rx.bidi.max_streams < ngtcp2_ord_stream_id(fr->stream_id)) {
        return -211;
      }
    idtr = &conn->bidi.idtr;
  } else {
    if (local_stream) {
      return -221;
    }
    if (conn->rx.uni.max_streams < ngtcp2_ord_stream_id(fr->stream_id)) {
      return -211;
    }
    idtr = &conn->uni.idtr;
  }
  strm = ngtcp2_conn_find_stream(conn, fr->stream_id);
  if (strm == ((void *)0)) {
    if (local_stream) {
      return 0;
    }
    rv = ngtcp2_idtr_open(idtr, fr->stream_id);
    if (rv != 0) {
      if (ngtcp2_err_is_fatal(rv)) {
        return rv;
      }
      ((void)(sizeof(((rv == -207) ? 1 : 0))), __c_stmt_expr({ if (rv == -207) { } else __assert_fail("rv == NGTCP2_ERR_STREAM_IN_USE", __FILE__, 8807, __PRETTY_FUNCTION__); }));
      return 0;
    }
    strm = ngtcp2_objalloc_strm_get(&conn->strm_objalloc);
    if (strm == ((void *)0)) {
      return -501;
    }
    rv = ngtcp2_conn_init_stream(conn, strm, fr->stream_id, ((void *)0));
    if (rv != 0) {
      ngtcp2_objalloc_strm_release(&conn->strm_objalloc, strm);
      return rv;
    }
    rv = conn_call_stream_open(conn, strm);
    if (rv != 0) {
      return rv;
    }
  }
  if (strm->rx.max_offset < fr->max_stream_data) {
    return -209;
  }
  if (fr->max_stream_data <= strm->rx.last_offset) {
    return 0;
  }
  if (strm->flags & 1U) {
    return -212;
  }
  datalen = fr->max_stream_data - strm->rx.last_offset;
  if (datalen) {
    if (conn_max_data_violated(conn, datalen)) {
      return -209;
    }
    conn->rx.offset += datalen;
  }
  strm->rx.last_offset = fr->max_stream_data;
  return 0;
}

c_fn static int conn_recv_data_blocked(ngtcp2_conn * conn, ngtcp2_data_blocked * fr) {
  if (conn->rx.max_offset < fr->max_data) {
    return -209;
  }
  return 0;
}

c_fn static int conn_select_preferred_addr(ngtcp2_conn * conn) {
  ngtcp2_path_storage ps;
  int rv;
  ngtcp2_pv * pv;
  ngtcp2_dcid dcid;
  if (ngtcp2_dcidtr_unused_empty(&conn->dcid.dtr)) {
    return 0;
  }
  ngtcp2_path_storage_zero(&ps);
  ngtcp2_addr_copy(&ps.path.local, &conn->dcid.current.ps.path.local);
  rv = conn_call_select_preferred_addr(conn, &ps.path);
  if (rv != 0) {
    return rv;
  }
  if (ngtcp2_addr_empty(&ps.path.remote) || ngtcp2_addr_eq(&conn->dcid.current.ps.path.remote, &ps.path.remote)) {
    return 0;
  }
  ((void)(sizeof(((conn->pv == ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (conn->pv == ((void *)0)) { } else __assert_fail("conn->pv == NULL", __FILE__, 8908, __PRETTY_FUNCTION__); }));
  ngtcp2_dcidtr_pop_unused(&conn->dcid.dtr, &dcid);
  ngtcp2_dcid_set_path(&dcid, &ps.path);
  rv = ngtcp2_pv_new(&pv, &dcid, conn_compute_pv_timeout(conn), 16U, &conn->log, conn->mem);
  if (rv != 0) {
    return rv;
  }
  conn->pv = pv;
  rv = conn_call_activate_dcid(conn, &pv->dcid);
  if (rv != 0) {
    return rv;
  }
  return conn_call_begin_path_validation(conn, conn->pv);
}

c_fn static int conn_recv_handshake_done(ngtcp2_conn * conn, ngtcp2_tstamp ts) {
  int rv;
  if (conn->server) {
    return -203;
  }
  if (conn->flags & 128U) {
    return 0;
  }
  if (conn->state != NGTCP2_CS_POST_HANDSHAKE || conn->in_pktns) {
    return -203;
  }
  conn->flags |= 128U | 16384U;
  conn->handshake_confirmed_ts = ts;
  ngtcp2_conn_discard_handshake_state(conn, ts);
  ((void)(sizeof(((conn->remote.transport_params) ? 1 : 0))), __c_stmt_expr({ if (conn->remote.transport_params) { } else __assert_fail("conn->remote.transport_params", __FILE__, 8973, __PRETTY_FUNCTION__); }));
  if (conn->remote.transport_params->preferred_addr_present) {
    rv = conn_select_preferred_addr(conn);
    if (rv != 0) {
      return rv;
    }
  }
  rv = conn_call_handshake_confirmed(conn);
  if (rv != 0) {
    return rv;
  }
  ngtcp2_conn_set_loss_detection_timer(conn, ts);
  return 0;
}

c_fn static int conn_recv_datagram(ngtcp2_conn * conn, ngtcp2_datagram * fr) {
  ((void)(sizeof(((conn->local.transport_params.max_datagram_frame_size) ? 1 : 0))), __c_stmt_expr({ if (conn->local.transport_params.max_datagram_frame_size) { } else __assert_fail("conn->local.transport_params.max_datagram_frame_size", __FILE__, 9004, __PRETTY_FUNCTION__); }));
  return conn_call_recv_datagram(conn, fr);
}

c_fn static int conn_key_phase_changed(const ngtcp2_conn * conn, const ngtcp2_pkt_hd * hd) {
  const ngtcp2_pktns * pktns = &conn->pktns;
  return !(pktns->crypto.rx.ckm->flags & 1U) ^ !(hd->flags & 4U);
}

c_proto static int conn_initiate_key_update(ngtcp2_conn * conn, ngtcp2_tstamp ts);

c_fn static int conn_prepare_key_update(ngtcp2_conn * conn, ngtcp2_tstamp ts) {
  int rv;
  ngtcp2_tstamp confirmed_ts = conn->crypto.key_update.confirmed_ts;
  ngtcp2_duration pto = ngtcp2_conn_compute_pto(conn, &conn->pktns);
  ngtcp2_pktns * pktns = &conn->pktns;
  ngtcp2_crypto_km * rx_ckm = pktns->crypto.rx.ckm;
  ngtcp2_crypto_km * tx_ckm = pktns->crypto.tx.ckm;
  ngtcp2_crypto_km * new_rx_ckm;
  ngtcp2_crypto_km * new_tx_ckm;
  ngtcp2_crypto_aead_ctx rx_aead_ctx = { 0 };
  ngtcp2_crypto_aead_ctx tx_aead_ctx = { 0 };
  size_t secretlen;
  size_t ivlen;
  if (!tx_ckm) {
    return 0;
  }
  if (tx_ckm->use_count >= pktns->crypto.ctx.max_encryption && conn_initiate_key_update(conn, ts) != 0) {
    return -233;
  }
  if ((conn->flags & 2048U) || ngtcp2_tstamp_not_elapsed(confirmed_ts, pto, ts) || !rx_ckm) {
    return 0;
  }
  if (conn->crypto.key_update.new_rx_ckm || conn->crypto.key_update.new_tx_ckm) {
    ((void)(sizeof(((conn->crypto.key_update.new_rx_ckm) ? 1 : 0))), __c_stmt_expr({ if (conn->crypto.key_update.new_rx_ckm) { } else __assert_fail("conn->crypto.key_update.new_rx_ckm", __FILE__, 9053, __PRETTY_FUNCTION__); }));
    ((void)(sizeof(((conn->crypto.key_update.new_tx_ckm) ? 1 : 0))), __c_stmt_expr({ if (conn->crypto.key_update.new_tx_ckm) { } else __assert_fail("conn->crypto.key_update.new_tx_ckm", __FILE__, 9054, __PRETTY_FUNCTION__); }));
    return 0;
  }
  secretlen = rx_ckm->secret.len;
  ivlen = rx_ckm->iv.len;
  rv = ngtcp2_crypto_km_nocopy_new(&conn->crypto.key_update.new_rx_ckm, secretlen, ivlen, conn->mem);
  if (rv != 0) {
    return rv;
  }
  rv = ngtcp2_crypto_km_nocopy_new(&conn->crypto.key_update.new_tx_ckm, secretlen, ivlen, conn->mem);
  if (rv != 0) {
    return rv;
  }
  new_rx_ckm = conn->crypto.key_update.new_rx_ckm;
  new_tx_ckm = conn->crypto.key_update.new_tx_ckm;
  rv = conn_call_update_key(conn, new_rx_ckm->secret.base, new_tx_ckm->secret.base, &rx_aead_ctx, new_rx_ckm->iv.base, &tx_aead_ctx, new_tx_ckm->iv.base, rx_ckm->secret.base, tx_ckm->secret.base, secretlen);
  if (rv != 0) {
    return rv;
  }
  new_rx_ckm->aead_ctx = rx_aead_ctx;
  new_tx_ckm->aead_ctx = tx_aead_ctx;
  if (!(rx_ckm->flags & 1U)) {
    new_rx_ckm->flags |= 1U;
    new_tx_ckm->flags |= 1U;
  }
  if (conn->crypto.key_update.old_rx_ckm) {
    conn_call_delete_crypto_aead_ctx(conn, &conn->crypto.key_update.old_rx_ckm->aead_ctx);
    ngtcp2_crypto_km_del(conn->crypto.key_update.old_rx_ckm, conn->mem);
    conn->crypto.key_update.old_rx_ckm = ((void *)0);
  }
  return 0;
}

c_fn static void conn_rotate_keys(ngtcp2_conn * conn, int64_t pkt_num, int initiator) {
  ngtcp2_pktns * pktns = &conn->pktns;
  ((void)(sizeof(((conn->crypto.key_update.new_rx_ckm) ? 1 : 0))), __c_stmt_expr({ if (conn->crypto.key_update.new_rx_ckm) { } else __assert_fail("conn->crypto.key_update.new_rx_ckm", __FILE__, 9111, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((conn->crypto.key_update.new_tx_ckm) ? 1 : 0))), __c_stmt_expr({ if (conn->crypto.key_update.new_tx_ckm) { } else __assert_fail("conn->crypto.key_update.new_tx_ckm", __FILE__, 9112, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((!conn->crypto.key_update.old_rx_ckm) ? 1 : 0))), __c_stmt_expr({ if (!conn->crypto.key_update.old_rx_ckm) { } else __assert_fail("!conn->crypto.key_update.old_rx_ckm", __FILE__, 9113, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((!(conn->flags & 4096U)) ? 1 : 0))), __c_stmt_expr({ if (!(conn->flags & 4096U)) { } else __assert_fail("!(conn->flags & NGTCP2_CONN_FLAG_PPE_PENDING)", __FILE__, 9114, __PRETTY_FUNCTION__); }));
  conn->crypto.key_update.old_rx_ckm = pktns->crypto.rx.ckm;
  pktns->crypto.rx.ckm = conn->crypto.key_update.new_rx_ckm;
  conn->crypto.key_update.new_rx_ckm = ((void *)0);
  pktns->crypto.rx.ckm->pkt_num = pkt_num;
  ((void)(sizeof(((pktns->crypto.tx.ckm) ? 1 : 0))), __c_stmt_expr({ if (pktns->crypto.tx.ckm) { } else __assert_fail("pktns->crypto.tx.ckm", __FILE__, 9122, __PRETTY_FUNCTION__); }));
  conn_call_delete_crypto_aead_ctx(conn, &pktns->crypto.tx.ckm->aead_ctx);
  ngtcp2_crypto_km_del(pktns->crypto.tx.ckm, conn->mem);
  pktns->crypto.tx.ckm = conn->crypto.key_update.new_tx_ckm;
  conn->crypto.key_update.new_tx_ckm = ((void *)0);
  pktns->crypto.tx.ckm->pkt_num = pktns->tx.last_pkt_num + 1;
  conn->flags |= 2048U;
  if (initiator) {
    conn->flags |= 65536U;
  }
}

c_fn static void conn_handle_unconfirmed_key_update_from_local(ngtcp2_conn * conn, const ngtcp2_crypto_km * ckm, ngtcp2_tstamp ts) {
  if (!(conn->flags & 2048U) || !(conn->flags & 65536U) || ckm != conn->pktns.crypto.rx.ckm) {
    return;
  }
  conn->flags &= (uint32_t)~(2048U | 65536U);
  conn->crypto.key_update.confirmed_ts = ts;
  do {
    if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_CRY)))) {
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
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_CRY)))))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("key update confirmed"))));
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
}

c_fn static int conn_path_validation_in_progress(const ngtcp2_conn * conn, const ngtcp2_path * path) {
  const ngtcp2_pv * pv = conn->pv;
  return pv && ngtcp2_path_eq(&pv->dcid.ps.path, path) && !(pv->flags & 1U);
}

c_fn static int conn_recv_non_probing_pkt_on_new_path(ngtcp2_conn * conn, const ngtcp2_path * path, size_t dgramlen, uint64_t scid_seq, ngtcp2_tstamp ts) {
  ngtcp2_dcid dcid;
  ngtcp2_dcid fallback_dcid;
  ngtcp2_pv * pv = ((void *)0);
  int rv;
  ngtcp2_duration pto;
  int local_addr_eq;
  int pref_addr_migration;
  int activate_dcid = 0;
  uint32_t remote_addr_cmp;
  const ngtcp2_path_history_entry * validated_path;
  int pv_fallback_dcid_used = 0;
  int pv_dcid_used = 0;
  ((void)(sizeof(((conn->server) ? 1 : 0))), __c_stmt_expr({ if (conn->server) { } else __assert_fail("conn->server", __FILE__, 9212, __PRETTY_FUNCTION__); }));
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
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("non-probing packet was received from new remote address"))));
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
  remote_addr_cmp = ngtcp2_addr_cmp(&conn->dcid.current.ps.path.remote, &path->remote);
  local_addr_eq = ngtcp2_addr_eq(&conn->dcid.current.ps.path.local, &path->local);
  pref_addr_migration = !local_addr_eq && conn_server_preferred_addr_migration(conn, &path->local);
  if (conn->pv && (conn->pv->flags & 4U) && ngtcp2_path_eq(&conn->pv->fallback_dcid.ps.path, path)) {
    ngtcp2_dcid_copy(&dcid, &conn->pv->fallback_dcid);
    pv_fallback_dcid_used = 1;
  } else
    if (conn->pv && (conn->pv->flags & 1U) && ngtcp2_path_eq(&conn->pv->dcid.ps.path, path)) {
      ngtcp2_dcid_copy(&dcid, &conn->pv->dcid);
      pv_dcid_used = 1;
    } else
      if (ngtcp2_dcidtr_pop_bound_dcid(&conn->dcid.dtr, &dcid, path) == 0) {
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
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("Found DCID which has already been bound to the new path"))));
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
        activate_dcid = dcid.cid.datalen != 0 && !(dcid.flags & 4U);
      } else {
        if (conn->dcid.current.cid.datalen && ((scid_seq != conn->dcid.current.scid_seq && remote_addr_cmp) || !local_addr_eq)) {
          if (ngtcp2_dcidtr_unused_empty(&conn->dcid.dtr)) {
            return -227;
          }
          ngtcp2_dcidtr_pop_unused(&conn->dcid.dtr, &dcid);
          activate_dcid = 1;
        } else {
          ngtcp2_dcid_copy(&dcid, &conn->dcid.current);
          dcid.bytes_sent = 0;
          dcid.bytes_recv = 0;
          dcid.flags &= (uint8_t)~1U;
          if (!local_addr_eq || (remote_addr_cmp & (1U | 4U))) {
            dcid.max_udp_payload_size = 1200;
          }
        }
        ngtcp2_dcid_set_path(&dcid, path);
      }
  dcid.bytes_recv += dgramlen;
  dcid.scid_seq = scid_seq;
  if (conn->dcid.current.flags & 1U) {
    ngtcp2_dcid_copy(&fallback_dcid, &conn->dcid.current);
  } else
    if (conn->pv) {
      if ((conn->pv->dcid.flags & 1U) && !pv_dcid_used) {
        ngtcp2_dcid_copy(&fallback_dcid, &conn->pv->dcid);
      } else
        if ((conn->pv->flags & 4U) && (conn->pv->fallback_dcid.flags & 1U) && !pv_fallback_dcid_used) {
          ngtcp2_dcid_copy(&fallback_dcid, &conn->pv->fallback_dcid);
        } else {
          ngtcp2_dcid_copy(&fallback_dcid, &conn->dcid.current);
        }
    } else {
      ngtcp2_dcid_copy(&fallback_dcid, &conn->dcid.current);
    }
  if (conn->pv) {
    if (fallback_dcid.seq == conn->pv->dcid.seq || dcid.seq == conn->pv->dcid.seq) {
      conn->pv->flags |= 64U;
    }
    if ((conn->pv->flags & 4U) && (fallback_dcid.seq == conn->pv->fallback_dcid.seq || dcid.seq == conn->pv->fallback_dcid.seq)) {
      conn->pv->flags |= 32U;
    }
  }
  if (conn->pv) {
    do {
      if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PTV)))) {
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
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PTV)))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("path migration is aborted because new migration has started"))));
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
    rv = conn_abort_pv(conn, ts);
    if (rv != 0) {
      return rv;
    }
  }
  pto = ngtcp2_conn_compute_pto(conn, &conn->pktns);
  rv = ngtcp2_pv_new(&pv, &dcid, conn_compute_pv_timeout_pto(conn, pto), 0U, &conn->log, conn->mem);
  if (rv != 0) {
    return rv;
  }
  if (!pref_addr_migration) {
    ngtcp2_pv_set_fallback(pv, &fallback_dcid, pto);
  }
  conn->pv = pv;
  if (pref_addr_migration) {
    if (!(conn->dcid.current.flags & 1U) && (fallback_dcid.flags & 1U)) {
      if (conn->dcid.current.cid.datalen && conn->dcid.current.seq != fallback_dcid.seq && conn->dcid.current.seq != dcid.seq) {
        rv = ngtcp2_dcidtr_push_bound_dcid(&conn->dcid.dtr, &conn->dcid.current, ts, dcidtr_on_retire, conn);
        if (rv != 0) {
          return rv;
        }
      }
      ngtcp2_dcid_copy(&conn->dcid.current, &fallback_dcid);
      conn_reset_congestion_state(conn, ts);
      conn_reset_ecn_validation_state(conn);
    } else
      if (fallback_dcid.cid.datalen && fallback_dcid.seq != conn->dcid.current.seq && fallback_dcid.seq != dcid.seq) {
        rv = ngtcp2_dcidtr_push_bound_dcid(&conn->dcid.dtr, &fallback_dcid, ts, dcidtr_on_retire, conn);
        if (rv != 0) {
          return rv;
        }
      }
  }
  validated_path = ngtcp2_conn_find_path_history(conn, path, ts);
  if (!pref_addr_migration || validated_path) {
    if (validated_path) {
      ngtcp2_dcid_apply_validated_path(&dcid, validated_path);
    }
    if (conn->dcid.current.flags & 1U) {
      ngtcp2_conn_add_path_history(conn, &conn->dcid.current, ts);
    }
    if (conn->dcid.current.cid.datalen && dcid.seq != conn->dcid.current.seq && (!pv || !(pv->flags & 4U) || pv->fallback_dcid.seq != conn->dcid.current.seq)) {
      rv = ngtcp2_dcidtr_push_bound_dcid(&conn->dcid.dtr, &conn->dcid.current, ts, dcidtr_on_retire, conn);
      if (rv != 0) {
        return rv;
      }
    }
    ngtcp2_dcid_copy(&conn->dcid.current, &dcid);
    if (!local_addr_eq || (remote_addr_cmp & (1U | 4U))) {
      conn_reset_congestion_state(conn, ts);
    } else {
      conn->cstat.max_tx_udp_payload_size = ngtcp2_conn_get_path_max_tx_udp_payload_size2(conn);
    }
    conn_reset_ecn_validation_state(conn);
  }
  ngtcp2_conn_stop_pmtud(conn);
  if (!conn->local.settings.no_pmtud && (conn->dcid.current.flags & 1U)) {
    rv = ngtcp2_conn_start_pmtud(conn);
    if (rv != 0) {
      return rv;
    }
  }
  if (activate_dcid) {
    rv = conn_call_activate_dcid(conn, &dcid);
    if (rv != 0) {
      return rv;
    }
    if (conn->dcid.current.seq == dcid.seq) {
      conn->dcid.current.flags |= 4U;
    }
    if (conn->pv->dcid.seq == dcid.seq) {
      conn->pv->dcid.flags |= 4U;
    }
  }
  if (conn->pv) {
    return conn_call_begin_path_validation(conn, conn->pv);
  }
  return 0;
}

c_fn static int conn_recv_pkt_from_new_path(ngtcp2_conn * conn, const ngtcp2_path * path, size_t dgramlen, int path_challenge_recved, ngtcp2_tstamp ts) {
  ngtcp2_pv * pv = conn->pv;
  ngtcp2_dcid * bound_dcid;
  int rv;
  if (pv) {
    if (ngtcp2_path_eq(&pv->dcid.ps.path, path)) {
      pv->dcid.bytes_recv += dgramlen;
      return 0;
    }
    if ((pv->flags & 4U) && ngtcp2_path_eq(&pv->fallback_dcid.ps.path, path)) {
      pv->fallback_dcid.bytes_recv += dgramlen;
      return 0;
    }
  }
  if (!path_challenge_recved) {
    return 0;
  }
  rv = conn_bind_dcid(conn, &bound_dcid, path, ts);
  if (rv != 0) {
    return rv;
  }
  bound_dcid->bytes_recv += dgramlen;
  return 0;
}

c_fn static int conn_recv_delayed_handshake_pkt(ngtcp2_conn * conn, const ngtcp2_pkt_info * pi, const ngtcp2_pkt_hd * hd, size_t pktlen, const uint8_t * payload, size_t payloadlen, ngtcp2_tstamp pkt_ts, ngtcp2_tstamp ts) {
  ngtcp2_ssize nread;
  ngtcp2_frame_decoder frd;
  ngtcp2_frame fr;
  int rv;
  int require_ack = 0;
  ngtcp2_pktns * pktns;
  size_t num_ack_processed = 0;
  ((void)(sizeof(((hd->type == NGTCP2_PKT_HANDSHAKE) ? 1 : 0))), __c_stmt_expr({ if (hd->type == NGTCP2_PKT_HANDSHAKE) { } else __assert_fail("hd->type == NGTCP2_PKT_HANDSHAKE", __FILE__, 9534, __PRETTY_FUNCTION__); }));
  pktns = conn->hs_pktns;
  if (payloadlen == 0) {
    return -203;
  }
  ngtcp2_qlog_pkt_received_start(&conn->qlog);
  for (; payloadlen; ) {
    nread = ngtcp2_frame_decoder_decode(&frd, &fr, payload, payloadlen);
    if (nread < 0) {
      return (int)nread;
    }
    payload += nread;
    payloadlen -= (size_t)nread;
    switch (fr.hd.type) {
    case 2U:
    case 3U:
      fr.ack.ack_delay = 0;
    fr.ack.ack_delay_unscaled = 0;
    rv = ngtcp2_pkt_validate_ack(&fr.ack, conn->local.settings.initial_pkt_num);
    if (rv != 0) {
      return rv;
    }
    break;
    }
    ngtcp2_log_rx_fr(&conn->log, hd, &fr);
    switch (fr.hd.type) {
    case 2U:
    case 3U:
      if (num_ack_processed >= 1) {
        break;
      }
    if (!conn->server) {
      conn->flags |= 16384U;
    }
    rv = conn_recv_ack(conn, pktns, &fr.ack, pkt_ts, ts);
    if (rv != 0) {
      return rv;
    }
    ++num_ack_processed;
    break;
    case 0U:
      break;
    case 28U:
      rv = conn_recv_connection_close(conn, &fr.connection_close);
    if (rv != 0) {
      return rv;
    }
    ngtcp2_qlog_write_frame(&conn->qlog, &fr);
    ngtcp2_qlog_pkt_received_end(&conn->qlog, hd, pktlen);
    return -224;
    case 1U:
      ++conn->cstat.ping_recv;
    case 6U:
      require_ack = 1;
    break;
    default:
      return -203;
    }
    ngtcp2_qlog_write_frame(&conn->qlog, &fr);
  }
  ngtcp2_qlog_pkt_received_end(&conn->qlog, hd, pktlen);
  rv = pktns_commit_recv_pkt_num(pktns, hd->pkt_num, pi, require_ack, pkt_ts);
  if (rv != 0) {
    return rv;
  }
  conn_restart_timer_on_read(conn, ts);
  ngtcp2_qlog_metrics_updated(&conn->qlog, &conn->cstat);
  return 0;
}

c_fn static ngtcp2_ssize conn_recv_pkt(ngtcp2_conn * conn, const ngtcp2_path * path, const ngtcp2_pkt_info * pi, const uint8_t * pkt, size_t pktlen, size_t dgramlen, ngtcp2_tstamp pkt_ts, ngtcp2_tstamp ts) {
  ngtcp2_pkt_hd hd;
  int rv = 0;
  size_t hdpktlen;
  const uint8_t * payload;
  size_t payloadlen;
  ngtcp2_ssize nread;
  ngtcp2_ssize nwrite;
  ngtcp2_frame_decoder frd;
  ngtcp2_frame fr;
  int require_ack = 0;
  ngtcp2_crypto_aead * aead;
  ngtcp2_crypto_cipher * hp;
  ngtcp2_crypto_km * ckm;
  ngtcp2_crypto_cipher_ctx * hp_ctx;
  ngtcp2_hp_mask hp_mask;
  ngtcp2_decrypt decrypt;
  ngtcp2_pktns * pktns;
  int non_probing_pkt = 0;
  int key_phase_bit_changed = 0;
  int force_decrypt_failure = 0;
  int recv_ncid = 0;
  uint64_t scid_seq = 0;
  int path_challenge_recved = 0;
  size_t num_ack_processed = 0;
  if (pkt[0] & 128U) {
    nread = ngtcp2_pkt_decode_hd_long(&hd, pkt, pktlen);
    if (nread < 0) {
      do {
        if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("could not decode long header"))));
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
      return -226;
    }
    if (pktlen < (size_t)nread + hd.len) {
      return -226;
    }
    if (!conn->negotiated_version) {
      return -226;
    }
    if (hd.version != conn->client_chosen_version && hd.version != conn->negotiated_version) {
      return -226;
    }
    if (conn_verify_fixed_bit(conn, &hd) != 0) {
      return -226;
    }
    pktlen = (size_t)nread + hd.len;
    if (!ngtcp2_cid_eq(&conn->dcid.current.cid, &hd.scid)) {
      ngtcp2_log_rx_pkt_hd(&conn->log, &hd);
      do {
        if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("packet was ignored because of mismatched SCID"))));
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
      return -226;
    }
    switch (hd.type) {
    case NGTCP2_PKT_INITIAL:
      do {
        if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("delayed Initial packet was discarded"))));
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
    return (ngtcp2_ssize)pktlen;
    case NGTCP2_PKT_HANDSHAKE:
      if (hd.version != conn->negotiated_version) {
        return -226;
      }
    if (!conn->hs_pktns) {
      do {
        if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("delayed Handshake packet was discarded"))));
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
      return (ngtcp2_ssize)pktlen;
    }
    pktns = conn->hs_pktns;
    aead = &pktns->crypto.ctx.aead;
    hp = &pktns->crypto.ctx.hp;
    ckm = pktns->crypto.rx.ckm;
    hp_ctx = &pktns->crypto.rx.hp_ctx;
    hp_mask = conn->callbacks.hp_mask;
    decrypt = conn->callbacks.decrypt;
    break;
    case NGTCP2_PKT_0RTT:
      if (!conn->server || hd.version != conn->client_chosen_version) {
        return -226;
      }
    if (!conn->early.ckm || !conn->pktns.crypto.tx.ckm) {
      return (ngtcp2_ssize)pktlen;
    }
    pktns = &conn->pktns;
    aead = &conn->early.ctx.aead;
    hp = &conn->early.ctx.hp;
    ckm = conn->early.ckm;
    hp_ctx = &conn->early.hp_ctx;
    hp_mask = conn->callbacks.hp_mask;
    decrypt = conn->callbacks.decrypt;
    break;
    default:
      ngtcp2_log_rx_pkt_hd(&conn->log, &hd);
    do {
      if ((!(&conn->log)->log_write && !(&conn->log)->log_printf) || !((&conn->log)->events & (NGTCP2_LOG_EVENT_PKT))) {
        break;
      }
      do {
        size_t log_nwrite;
        do {
          char * fmt_destp = (char *)(((&conn->log))->buf);
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
          (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((&conn->log))), 8))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((&conn->log)))->scid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_PKT))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("packet type 0x")));
          (fmt_destp) = ngtcp2_fmt_write_hex(((fmt_destp)), ((ngtcp2_fmt_hex_init((hd.type)))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" was ignored")));
          *fmt_destp = '\x00';
          *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((&conn->log))->buf));
        } while (0);
        if (((&conn->log))->log_write) {
          ((&conn->log))->log_write(((&conn->log))->user_data, ((&conn->log))->buf, log_nwrite);
        } else {
          ((&conn->log))->log_printf(((&conn->log))->user_data, "%s", ((&conn->log))->buf);
        }
      } while (0);
    } while (0);
    return (ngtcp2_ssize)pktlen;
    }
  } else {
    nread = ngtcp2_pkt_decode_hd_short(&hd, pkt, pktlen, conn->oscid.datalen);
    if (nread < 0) {
      do {
        if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("could not decode short header"))));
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
      return -226;
    }
    if (conn_verify_fixed_bit(conn, &hd) != 0) {
      return -226;
    }
    pktns = &conn->pktns;
    aead = &pktns->crypto.ctx.aead;
    hp = &pktns->crypto.ctx.hp;
    ckm = pktns->crypto.rx.ckm;
    hp_ctx = &pktns->crypto.rx.hp_ctx;
    hp_mask = conn->callbacks.hp_mask;
    decrypt = conn->callbacks.decrypt;
  }
  rv = conn_ensure_decrypt_hp_buffer(conn, (size_t)nread + 4);
  if (rv != 0) {
    return rv;
  }
  nwrite = decrypt_hp(&hd, conn->crypto.decrypt_hp_buf.base, hp, pkt, pktlen, (size_t)nread, hp_ctx, hp_mask);
  if (nwrite < 0) {
    if (ngtcp2_err_is_fatal((int)nwrite)) {
      return nwrite;
    }
    do {
      if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("could not decrypt packet number"))));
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
    return -226;
  }
  hdpktlen = (size_t)nwrite;
  payload = pkt + hdpktlen;
  payloadlen = pktlen - hdpktlen;
  hd.pkt_num = ngtcp2_pkt_adjust_pkt_num(pktns->acktr.max_pkt_num, hd.pkt_num, hd.pkt_numlen);
  if (hd.pkt_num > ((int64_t)((1LL << 62) - 1))) {
    do {
      if ((!(&conn->log)->log_write && !(&conn->log)->log_printf) || !((&conn->log)->events & (NGTCP2_LOG_EVENT_PKT))) {
        break;
      }
      do {
        size_t log_nwrite;
        do {
          char * fmt_destp = (char *)(((&conn->log))->buf);
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
          (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((&conn->log))), 8))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((&conn->log)))->scid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_PKT))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("pkn=")));
          (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), ((hd.pkt_num)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" is greater than maximum pkn")));
          *fmt_destp = '\x00';
          *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((&conn->log))->buf));
        } while (0);
        if (((&conn->log))->log_write) {
          ((&conn->log))->log_write(((&conn->log))->user_data, ((&conn->log))->buf, log_nwrite);
        } else {
          ((&conn->log))->log_printf(((&conn->log))->user_data, "%s", ((&conn->log))->buf);
        }
      } while (0);
    } while (0);
    return -226;
  }
  ngtcp2_log_rx_pkt_hd(&conn->log, &hd);
  if (hd.type == NGTCP2_PKT_1RTT) {
    key_phase_bit_changed = conn_key_phase_changed(conn, &hd);
  }
  rv = conn_ensure_decrypt_buffer(conn, payloadlen);
  if (rv != 0) {
    return rv;
  }
  if (key_phase_bit_changed) {
    ((void)(sizeof(((hd.type == NGTCP2_PKT_1RTT) ? 1 : 0))), __c_stmt_expr({ if (hd.type == NGTCP2_PKT_1RTT) { } else __assert_fail("hd.type == NGTCP2_PKT_1RTT", __FILE__, 9847, __PRETTY_FUNCTION__); }));
    do {
      if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("unexpected KEY_PHASE"))));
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
    if (ckm->pkt_num > hd.pkt_num) {
      if (conn->crypto.key_update.old_rx_ckm) {
        do {
          if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("decrypting with old key"))));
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
        ckm = conn->crypto.key_update.old_rx_ckm;
      } else {
        force_decrypt_failure = 1;
      }
    } else
      if (pktns->acktr.max_pkt_num < hd.pkt_num) {
        ((void)(sizeof(((ckm->pkt_num < hd.pkt_num) ? 1 : 0))), __c_stmt_expr({ if (ckm->pkt_num < hd.pkt_num) { } else __assert_fail("ckm->pkt_num < hd.pkt_num", __FILE__, 9860, __PRETTY_FUNCTION__); }));
        if (!conn->crypto.key_update.new_rx_ckm) {
          do {
            if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
                (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
                (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
                (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("new key is not available"))));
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
          force_decrypt_failure = 1;
        } else {
          do {
            if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
                (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
                (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
                (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("decrypting with new key"))));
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
          ckm = conn->crypto.key_update.new_rx_ckm;
        }
      } else {
        force_decrypt_failure = 1;
      }
  }
  nwrite = decrypt_pkt(conn->crypto.decrypt_buf.base, aead, payload, payloadlen, conn->crypto.decrypt_hp_buf.base, hdpktlen, hd.pkt_num, ckm, decrypt);
  if (force_decrypt_failure) {
    nwrite = -218;
  }
  if (nwrite < 0) {
    if (ngtcp2_err_is_fatal((int)nwrite)) {
      return nwrite;
    }
    ((void)(sizeof(((-218 == nwrite) ? 1 : 0))), __c_stmt_expr({ if (-218 == nwrite) { } else __assert_fail("NGTCP2_ERR_DECRYPT == nwrite", __FILE__, 9888, __PRETTY_FUNCTION__); }));
    if (++conn->crypto.decryption_failure_count >= (hd.type == NGTCP2_PKT_0RTT ? conn->early.ctx.max_decryption_failure : pktns->crypto.ctx.max_decryption_failure)) {
      return -233;
    }
    if (hd.flags & 1U) {
      do {
        if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("could not decrypt packet payload"))));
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
      return -226;
    }
    do {
      if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("could not decrypt packet payload"))));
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
    return -226;
  }
  rv = ngtcp2_pkt_verify_reserved_bits(conn->crypto.decrypt_hp_buf.base[0]);
  if (rv != 0) {
    do {
      if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("packet has incorrect reserved bits"))));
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
    return -203;
  }
  if (pktns_pkt_num_is_duplicate(pktns, hd.pkt_num)) {
    do {
      if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("packet was discarded because of duplicated packet number"))));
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
    return -226;
  }
  payload = conn->crypto.decrypt_buf.base;
  payloadlen = (size_t)nwrite;
  if (payloadlen == 0) {
    return -203;
  }
  if (hd.flags & 1U) {
    switch (hd.type) {
    case NGTCP2_PKT_HANDSHAKE:
      rv = conn_verify_dcid(conn, ((void *)0), &hd);
    if (rv != 0) {
      if (ngtcp2_err_is_fatal(rv)) {
        return rv;
      }
      do {
        if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("packet was ignored because of mismatched DCID"))));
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
      return -226;
    }
    rv = conn_recv_delayed_handshake_pkt(conn, pi, &hd, pktlen, payload, payloadlen, pkt_ts, ts);
    if (rv < 0) {
      return (ngtcp2_ssize)rv;
    }
    return (ngtcp2_ssize)pktlen;
    case NGTCP2_PKT_0RTT:
      if (!ngtcp2_cid_eq(&conn->rcid, &hd.dcid)) {
        rv = conn_verify_dcid(conn, ((void *)0), &hd);
        if (rv != 0) {
          if (ngtcp2_err_is_fatal(rv)) {
            return rv;
          }
          do {
            if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
                (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
                (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
                (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("packet was ignored because of mismatched DCID"))));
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
          return -226;
        }
      }
    break;
    default:
      ngtcp2_unreachable_fail("ngtcp2_conn.c", 9967, __func__);
    }
  } else {
    rv = conn_verify_dcid(conn, &scid_seq, &hd);
    if (rv != 0) {
      if (ngtcp2_err_is_fatal(rv)) {
        return rv;
      }
      do {
        if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("packet was ignored because of mismatched DCID"))));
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
      return -226;
    }
  }
  ngtcp2_qlog_pkt_received_start(&conn->qlog);
  for (; payloadlen; ) {
    nread = ngtcp2_frame_decoder_decode(&frd, &fr, payload, payloadlen);
    if (nread < 0) {
      return nread;
    }
    payload += nread;
    payloadlen -= (size_t)nread;
    switch (fr.hd.type) {
    case 2U:
    case 3U:
      if ((hd.flags & 1U) && hd.type == NGTCP2_PKT_0RTT) {
        return -203;
      }
    ((void)(sizeof(((conn->remote.transport_params) ? 1 : 0))), __c_stmt_expr({ if (conn->remote.transport_params) { } else __assert_fail("conn->remote.transport_params", __FILE__, 9999, __PRETTY_FUNCTION__); }));
    assign_recved_ack_delay_unscaled(&fr.ack, conn->remote.transport_params->ack_delay_exponent);
    rv = ngtcp2_pkt_validate_ack(&fr.ack, conn->local.settings.initial_pkt_num);
    if (rv != 0) {
      return rv;
    }
    break;
    }
    ngtcp2_log_rx_fr(&conn->log, &hd, &fr);
    if (hd.type == NGTCP2_PKT_0RTT) {
      switch (fr.hd.type) {
      case 0U:
      case 1U:
      case 4U:
      case 5U:
      case 8U:
      case 16U:
      case 17U:
      case 18U:
      case 19U:
      case 20U:
      case 21U:
      case 22U:
      case 23U:
      case 24U:
      case 26U:
      case 28U:
      case 29U:
      case 48U:
      case 49U:
        break;
      default:
        return -203;
      }
    }
    switch (fr.hd.type) {
    case 2U:
    case 3U:
    case 0U:
    case 28U:
    case 29U:
      break;
    default:
      require_ack = 1;
    }
    switch (fr.hd.type) {
    case 2U:
    case 3U:
      if (num_ack_processed >= 1) {
        break;
      }
    if (!conn->server) {
      conn->flags |= 16384U;
    }
    rv = conn_recv_ack(conn, pktns, &fr.ack, pkt_ts, ts);
    if (rv != 0) {
      return rv;
    }
    non_probing_pkt = 1;
    ++num_ack_processed;
    break;
    case 8U:
      rv = conn_recv_stream(conn, &fr.stream, ts);
    if (rv != 0) {
      return rv;
    }
    non_probing_pkt = 1;
    break;
    case 6U:
      rv = conn_recv_crypto(conn, NGTCP2_ENCRYPTION_LEVEL_1RTT, &pktns->crypto.strm, &fr.stream, ts);
    if (rv != 0) {
      return rv;
    }
    non_probing_pkt = 1;
    break;
    case 4U:
      rv = conn_recv_reset_stream(conn, &fr.reset_stream, ts);
    if (rv != 0) {
      return rv;
    }
    non_probing_pkt = 1;
    break;
    case 5U:
      rv = conn_recv_stop_sending(conn, &fr.stop_sending, ts);
    if (rv != 0) {
      return rv;
    }
    non_probing_pkt = 1;
    break;
    case 17U:
      rv = conn_recv_max_stream_data(conn, &fr.max_stream_data, ts);
    if (rv != 0) {
      return rv;
    }
    non_probing_pkt = 1;
    break;
    case 16U:
      conn_recv_max_data(conn, &fr.max_data);
    non_probing_pkt = 1;
    break;
    case 18U:
    case 19U:
      rv = conn_recv_max_streams(conn, &fr.max_streams);
    if (rv != 0) {
      return rv;
    }
    non_probing_pkt = 1;
    break;
    case 28U:
    case 29U:
      rv = conn_recv_connection_close(conn, &fr.connection_close);
    if (rv != 0) {
      return rv;
    }
    ngtcp2_qlog_write_frame(&conn->qlog, &fr);
    ngtcp2_qlog_pkt_received_end(&conn->qlog, &hd, pktlen);
    return -224;
    case 1U:
      ++conn->cstat.ping_recv;
    non_probing_pkt = 1;
    break;
    case 26U:
      conn_recv_path_challenge(conn, path, &fr.path_challenge);
    path_challenge_recved = 1;
    break;
    case 27U:
      rv = conn_recv_path_response(conn, &fr.path_response, ts);
    if (rv != 0) {
      return rv;
    }
    break;
    case 24U:
      rv = conn_recv_new_connection_id(conn, &fr.new_connection_id);
    if (rv != 0) {
      return rv;
    }
    recv_ncid = 1;
    break;
    case 25U:
      rv = conn_recv_retire_connection_id(conn, &hd, &fr.retire_connection_id, ts);
    if (rv != 0) {
      return rv;
    }
    non_probing_pkt = 1;
    break;
    case 7U:
      rv = conn_recv_new_token(conn, &fr.new_token);
    if (rv != 0) {
      return rv;
    }
    non_probing_pkt = 1;
    break;
    case 30U:
      rv = conn_recv_handshake_done(conn, ts);
    if (rv != 0) {
      return rv;
    }
    non_probing_pkt = 1;
    break;
    case 22U:
      rv = conn_recv_streams_blocked_bidi(conn, &fr.streams_blocked);
    if (rv != 0) {
      return rv;
    }
    non_probing_pkt = 1;
    break;
    case 23U:
      rv = conn_recv_streams_blocked_uni(conn, &fr.streams_blocked);
    if (rv != 0) {
      return rv;
    }
    non_probing_pkt = 1;
    break;
    case 21U:
      rv = conn_recv_stream_data_blocked(conn, &fr.stream_data_blocked);
    if (rv != 0) {
      return rv;
    }
    non_probing_pkt = 1;
    break;
    case 20U:
      rv = conn_recv_data_blocked(conn, &fr.data_blocked);
    if (rv != 0) {
      return rv;
    }
    non_probing_pkt = 1;
    break;
    case 48U:
    case 49U:
      if ((uint64_t)nread > conn->local.transport_params.max_datagram_frame_size) {
        return -203;
      }
    rv = conn_recv_datagram(conn, &fr.datagram);
    if (rv != 0) {
      return rv;
    }
    non_probing_pkt = 1;
    break;
    }
    ngtcp2_qlog_write_frame(&conn->qlog, &fr);
  }
  ngtcp2_qlog_pkt_received_end(&conn->qlog, &hd, pktlen);
  if (recv_ncid) {
    rv = conn_post_process_recv_new_connection_id(conn, ts);
    if (rv != 0) {
      return rv;
    }
  }
  if (conn->server && hd.type == NGTCP2_PKT_1RTT && !ngtcp2_path_eq(&conn->dcid.current.ps.path, path)) {
    if (non_probing_pkt && pktns->acktr.max_pkt_num < hd.pkt_num && !conn_path_validation_in_progress(conn, path)) {
      rv = conn_recv_non_probing_pkt_on_new_path(conn, path, dgramlen, scid_seq, ts);
      if (rv != 0 && rv != -227) {
        return rv;
      }
    } else {
      rv = conn_recv_pkt_from_new_path(conn, path, dgramlen, path_challenge_recved, ts);
      if (rv != 0 && rv != -227) {
        return rv;
      }
    }
  } else
    if (!conn->server && hd.type == NGTCP2_PKT_1RTT && conn->pv && !ngtcp2_path_eq(&conn->dcid.current.ps.path, path) && ngtcp2_path_eq(&conn->pv->dcid.ps.path, path)) {
      conn->pv->dcid.bytes_recv += dgramlen;
    }
  if (hd.type == NGTCP2_PKT_1RTT) {
    if (ckm == conn->crypto.key_update.new_rx_ckm) {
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
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("rotate keys"))));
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
      conn_rotate_keys(conn, hd.pkt_num, 0);
    } else
      if (ckm->pkt_num > hd.pkt_num) {
        ckm->pkt_num = hd.pkt_num;
      }
    conn_handle_unconfirmed_key_update_from_local(conn, ckm, ts);
    if (conn->server && conn->early.ckm && conn->early.discard_started_ts == (18446744073709551615UL)) {
      conn->early.discard_started_ts = ts;
    }
    if (ngtcp2_path_eq(&conn->dcid.current.ps.path, path)) {
      if (pktns->acktr.max_pkt_num < hd.pkt_num) {
        conn->dcid.current.scid_seq = scid_seq;
      }
      conn_update_keep_alive_last_ts(conn, ts);
    }
  }
  rv = pktns_commit_recv_pkt_num(pktns, hd.pkt_num, pi, require_ack, pkt_ts);
  if (rv != 0) {
    return rv;
  }
  if (require_ack && (++pktns->acktr.rx_npkt >= conn->local.settings.ack_thresh || (pi->ecn & 3) == 3)) {
    ngtcp2_acktr_immediate_ack(&pktns->acktr);
  }
  conn_restart_timer_on_read(conn, ts);
  ngtcp2_qlog_metrics_updated(&conn->qlog, &conn->cstat);
  return (ngtcp2_ssize)pktlen;
}

c_fn static int conn_process_buffered_protected_pkt(ngtcp2_conn * conn, ngtcp2_pktns * pktns, ngtcp2_tstamp ts) {
  ngtcp2_ssize nread;
  ngtcp2_pkt_chain * * ppc;
  ngtcp2_pkt_chain * next;
  int rv;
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
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("processing buffered protected packet"))));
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
  for (ppc = &pktns->rx.buffed_pkts; *ppc; ) {
    next = (*ppc)->next;
    nread = conn_recv_pkt(conn, &(*ppc)->path.path, &(*ppc)->pi, (*ppc)->pkt, (*ppc)->pktlen, (*ppc)->dgramlen, (*ppc)->ts, ts);
    if (nread < 0 && !ngtcp2_err_is_fatal((int)nread) && nread != -224) {
      rv = conn_on_stateless_reset(conn, &(*ppc)->path.path, (*ppc)->pkt, (*ppc)->pktlen);
      if (rv == 0) {
        ngtcp2_pkt_chain_del(*ppc, conn->mem);
        *ppc = next;
        return -224;
      }
    }
    ngtcp2_pkt_chain_del(*ppc, conn->mem);
    *ppc = next;
    if (nread < 0) {
      if (nread == -226) {
        ++conn->cstat.pkt_discarded;
        continue;
      }
      return (int)nread;
    }
  }
  return 0;
}

c_fn static int conn_process_buffered_handshake_pkt(ngtcp2_conn * conn, ngtcp2_tstamp ts) {
  ngtcp2_pktns * pktns = conn->hs_pktns;
  ngtcp2_ssize nread;
  ngtcp2_pkt_chain * * ppc;
  ngtcp2_pkt_chain * next;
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
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("processing buffered handshake packet"))));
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
  for (ppc = &pktns->rx.buffed_pkts; *ppc; ) {
    next = (*ppc)->next;
    nread = conn_recv_handshake_pkt(conn, &(*ppc)->path.path, &(*ppc)->pi, (*ppc)->pkt, (*ppc)->pktlen, (*ppc)->dgramlen, (*ppc)->ts, ts);
    ngtcp2_pkt_chain_del(*ppc, conn->mem);
    *ppc = next;
    if (nread < 0) {
      if (nread == -226) {
        ++conn->cstat.pkt_discarded;
        continue;
      }
      return (int)nread;
    }
  }
  return 0;
}

c_fn static void conn_sync_stream_id_limit(ngtcp2_conn * conn) {
  ngtcp2_transport_params * params = conn->remote.transport_params;
  ((void)(sizeof(((params) ? 1 : 0))), __c_stmt_expr({ if (params) { } else __assert_fail("params", __FILE__, 10379, __PRETTY_FUNCTION__); }));
  conn->tx.bidi.max_streams = params->initial_max_streams_bidi;
  conn->tx.uni.max_streams = params->initial_max_streams_uni;
}

c_fn static int strm_set_max_offset(void * data, void * ptr) {
  ngtcp2_conn * conn = ptr;
  ngtcp2_transport_params * params = conn->remote.transport_params;
  ngtcp2_strm * strm = data;
  uint64_t max_offset;
  int rv;
  ((void)(sizeof(((params) ? 1 : 0))), __c_stmt_expr({ if (params) { } else __assert_fail("params", __FILE__, 10392, __PRETTY_FUNCTION__); }));
  if (!conn_local_stream(conn, strm->stream_id)) {
    return 0;
  }
  if (bidi_stream(strm->stream_id)) {
    max_offset = params->initial_max_stream_data_bidi_remote;
  } else {
    max_offset = params->initial_max_stream_data_uni;
  }
  if (strm->tx.max_offset < max_offset) {
    strm->tx.max_offset = max_offset;
    if (strm->flags & 2U) {
      return 0;
    }
    rv = conn_call_extend_max_stream_data(conn, strm, strm->stream_id, strm->tx.max_offset);
    if (rv != 0) {
      return rv;
    }
  }
  return 0;
}

c_fn static int conn_sync_stream_data_limit(ngtcp2_conn * conn) {
  return ngtcp2_map_each(&conn->strms, strm_set_max_offset, conn);
}

c_fn static int conn_handshake_completed(ngtcp2_conn * conn) {
  int rv;
  conn->flags |= 256U;
  rv = conn_call_handshake_completed(conn);
  if (rv != 0) {
    return rv;
  }
  if (conn->tx.bidi.max_streams > 0) {
    rv = conn_call_extend_max_local_streams_bidi(conn, conn->tx.bidi.max_streams);
    if (rv != 0) {
      return rv;
    }
  }
  if (conn->tx.uni.max_streams > 0) {
    rv = conn_call_extend_max_local_streams_uni(conn, conn->tx.uni.max_streams);
    if (rv != 0) {
      return rv;
    }
  }
  if (conn->tx.max_offset > 0) {
    rv = conn_call_extend_max_data(conn, conn->tx.max_offset);
    if (rv != 0) {
      return rv;
    }
  }
  return 0;
}

c_fn static int conn_recv_cpkt(ngtcp2_conn * conn, const ngtcp2_path * path, const ngtcp2_pkt_info * pi, const uint8_t * pkt, size_t pktlen, ngtcp2_tstamp ts) {
  ngtcp2_ssize nread;
  int rv;
  const uint8_t * origpkt = pkt;
  size_t dgramlen = pktlen;
  if (ngtcp2_path_eq(&conn->dcid.current.ps.path, path)) {
    conn->dcid.current.bytes_recv += dgramlen;
  }
  if (conn->server && conn->local.transport_params.disable_active_migration && !ngtcp2_addr_eq(&conn->dcid.current.ps.path.local, &path->local) && !conn_server_preferred_addr_migration(conn, &path->local)) {
    do {
      if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PKT)))) {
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
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PKT)))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("packet is discarded because active migration is disabled"))));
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
    return 0;
  }
  while (pktlen) {
    nread = conn_recv_pkt(conn, path, pi, pkt, pktlen, dgramlen, ts, ts);
    if (nread < 0) {
      if (ngtcp2_err_is_fatal((int)nread)) {
        return (int)nread;
      }
      if (nread == -224) {
        return -224;
      }
      if (origpkt == pkt) {
        rv = conn_on_stateless_reset(conn, path, origpkt, dgramlen);
        if (rv == 0) {
          return -224;
        }
      }
      if (nread == -226) {
        ++conn->cstat.pkt_discarded;
        return 0;
      }
      return (int)nread;
    }
    ((void)(sizeof(((pktlen >= (size_t)nread) ? 1 : 0))), __c_stmt_expr({ if (pktlen >= (size_t)nread) { } else __assert_fail("pktlen >= (size_t)nread", __FILE__, 10524, __PRETTY_FUNCTION__); }));
    pkt += nread;
    pktlen -= (size_t)nread;
    ++conn->cstat.pkt_recv;
    conn->cstat.bytes_recv += (uint64_t)nread;
    do {
      if ((!(&conn->log)->log_write && !(&conn->log)->log_printf) || !((&conn->log)->events & (NGTCP2_LOG_EVENT_PKT))) {
        break;
      }
      do {
        size_t log_nwrite;
        do {
          char * fmt_destp = (char *)(((&conn->log))->buf);
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
          (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((&conn->log))), 8))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((&conn->log)))->scid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_PKT))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("read packet ")));
          (fmt_destp) = ngtcp2_fmt_write_int64(((fmt_destp)), ((nread)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" left ")));
          (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((pktlen)));
          *fmt_destp = '\x00';
          *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((&conn->log))->buf));
        } while (0);
        if (((&conn->log))->log_write) {
          ((&conn->log))->log_write(((&conn->log))->user_data, ((&conn->log))->buf, log_nwrite);
        } else {
          ((&conn->log))->log_printf(((&conn->log))->user_data, "%s", ((&conn->log))->buf);
        }
      } while (0);
    } while (0);
  }
  return 0;
}

c_fn static int conn_enqueue_handshake_done(ngtcp2_conn * conn) {
  ngtcp2_pktns * pktns = &conn->pktns;
  ngtcp2_frame_chain * nfrc;
  int rv;
  ((void)(sizeof(((conn->server) ? 1 : 0))), __c_stmt_expr({ if (conn->server) { } else __assert_fail("conn->server", __FILE__, 10547, __PRETTY_FUNCTION__); }));
  rv = ngtcp2_frame_chain_objalloc_new(&nfrc, &conn->frc_objalloc);
  if (rv != 0) {
    return rv;
  }
  nfrc->fr.handshake_done.type = 30U;
  nfrc->next = pktns->tx.frq;
  pktns->tx.frq = nfrc;
  return 0;
}

c_fn static ngtcp2_ssize conn_read_handshake(ngtcp2_conn * conn, const ngtcp2_path * path, const ngtcp2_pkt_info * pi, const uint8_t * pkt, size_t pktlen, ngtcp2_tstamp ts) {
  int rv;
  ngtcp2_ssize nread;
  switch (conn->state) {
  case NGTCP2_CS_CLIENT_INITIAL:
    return (ngtcp2_ssize)pktlen;
  case NGTCP2_CS_CLIENT_WAIT_HANDSHAKE:
    nread = conn_recv_handshake_cpkt(conn, path, pi, pkt, pktlen, ts);
  if (nread < 0) {
    return nread;
  }
  if (conn->state == NGTCP2_CS_CLIENT_INITIAL) {
    return (ngtcp2_ssize)pktlen;
  }
  ((void)(sizeof(((conn->hs_pktns) ? 1 : 0))), __c_stmt_expr({ if (conn->hs_pktns) { } else __assert_fail("conn->hs_pktns", __FILE__, 10600, __PRETTY_FUNCTION__); }));
  if (conn->hs_pktns->crypto.rx.ckm && conn->in_pktns) {
    rv = conn_process_buffered_handshake_pkt(conn, ts);
    if (rv != 0) {
      return rv;
    }
  }
  if (conn_is_tls_handshake_completed(conn) && !(conn->flags & 256U)) {
    rv = conn_handshake_completed(conn);
    if (rv != 0) {
      return rv;
    }
    rv = conn_process_buffered_protected_pkt(conn, &conn->pktns, ts);
    if (rv != 0) {
      return rv;
    }
  }
  return nread;
  case NGTCP2_CS_SERVER_INITIAL:
    nread = conn_recv_handshake_cpkt(conn, path, pi, pkt, pktlen, ts);
  if (nread < 0) {
    return nread;
  }
  if (ngtcp2_strm_rx_offset(&conn->in_pktns->crypto.strm) == 0) {
    if (conn->in_pktns->crypto.strm.rx.rob && ngtcp2_rob_data_buffered(conn->in_pktns->crypto.strm.rx.rob)) {
      if (conn->local.settings.tokenlen) {
        return nread;
      }
      return -231;
    }
    return -232;
  }
  if (conn->early.ckm) {
    ((void)(sizeof(((conn->in_pktns) ? 1 : 0))), __c_stmt_expr({ if (conn->in_pktns) { } else __assert_fail("conn->in_pktns", __FILE__, 10652, __PRETTY_FUNCTION__); }));
    rv = conn_process_buffered_protected_pkt(conn, conn->in_pktns, ts);
    if (rv != 0) {
      return rv;
    }
  }
  return nread;
  case NGTCP2_CS_SERVER_WAIT_HANDSHAKE:
    nread = conn_recv_handshake_cpkt(conn, path, pi, pkt, pktlen, ts);
  if (nread < 0) {
    return nread;
  }
  if (conn->hs_pktns->crypto.rx.ckm) {
    rv = conn_process_buffered_handshake_pkt(conn, ts);
    if (rv != 0) {
      return rv;
    }
  }
  if (conn->hs_pktns->acktr.max_pkt_num != -1) {
    ngtcp2_conn_discard_initial_state(conn, ts);
  }
  if (!conn_is_tls_handshake_completed(conn)) {
    if (conn->cstat.loss_detection_timer == (18446744073709551615UL)) {
      ngtcp2_conn_set_loss_detection_timer(conn, ts);
      if (ngtcp2_conn_loss_detection_expiry(conn) <= ts) {
        rv = ngtcp2_conn_on_loss_detection_timer(conn, ts);
        if (rv != 0) {
          return rv;
        }
      }
    }
    if ((size_t)nread < pktlen) {
      do {
        if ((!(&conn->log)->log_write && !(&conn->log)->log_printf) || !((&conn->log)->events & (NGTCP2_LOG_EVENT_CON))) {
          break;
        }
        do {
          size_t log_nwrite;
          do {
            char * fmt_destp = (char *)(((&conn->log))->buf);
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
            (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((&conn->log))), 8))));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((&conn->log)))->scid)));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_CON))))));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("buffering 1RTT packet len=")));
            (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((pktlen - (size_t)nread)));
            *fmt_destp = '\x00';
            *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((&conn->log))->buf));
          } while (0);
          if (((&conn->log))->log_write) {
            ((&conn->log))->log_write(((&conn->log))->user_data, ((&conn->log))->buf, log_nwrite);
          } else {
            ((&conn->log))->log_printf(((&conn->log))->user_data, "%s", ((&conn->log))->buf);
          }
        } while (0);
      } while (0);
      rv = conn_buffer_pkt(conn, &conn->pktns, path, pi, pkt + nread, pktlen - (size_t)nread, pktlen, ts);
      if (rv != 0) {
        ((void)(sizeof(((ngtcp2_err_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal(rv)) { } else __assert_fail("ngtcp2_err_is_fatal(rv)", __FILE__, 10710, __PRETTY_FUNCTION__); }));
        return rv;
      }
      return (ngtcp2_ssize)pktlen;
    }
    return nread;
  }
  if (!(conn->flags & 4U)) {
    return -215;
  }
  rv = conn_handshake_completed(conn);
  if (rv != 0) {
    return rv;
  }
  conn->state = NGTCP2_CS_POST_HANDSHAKE;
  rv = ngtcp2_conn_start_dcid_status(conn);
  if (rv != 0) {
    return rv;
  }
  rv = conn_process_buffered_protected_pkt(conn, &conn->pktns, ts);
  if (rv != 0) {
    return rv;
  }
  ngtcp2_conn_discard_handshake_state(conn, ts);
  rv = conn_enqueue_handshake_done(conn);
  if (rv != 0) {
    return rv;
  }
  if (!conn->local.settings.no_pmtud) {
    rv = conn_start_pmtud(conn);
    if (rv != 0) {
      return rv;
    }
  }
  conn->handshake_confirmed_ts = ts;
  ngtcp2_conn_set_loss_detection_timer(conn, ts);
  return nread;
  case NGTCP2_CS_CLOSING:
    return -223;
  case NGTCP2_CS_DRAINING:
    return -224;
  default:
    return (ngtcp2_ssize)pktlen;
  }
}

c_fn int ngtcp2_conn_read_pkt_versioned(ngtcp2_conn * conn, const ngtcp2_path * path, int pkt_info_version, const ngtcp2_pkt_info * pi, const uint8_t * pkt, size_t pktlen, ngtcp2_tstamp ts) {
  int rv = 0;
  ngtcp2_ssize nread = 0;
  const ngtcp2_pkt_info zero_pi = { 0 };
  (void)pkt_info_version;
  conn_update_timestamp(conn, ts);
  do {
    if ((!(&conn->log)->log_write && !(&conn->log)->log_printf) || !((&conn->log)->events & (NGTCP2_LOG_EVENT_CON))) {
      break;
    }
    do {
      size_t log_nwrite;
      do {
        char * fmt_destp = (char *)(((&conn->log))->buf);
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
        (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((&conn->log))), 8))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((&conn->log)))->scid)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_CON))))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("recv packet len=")));
        (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((pktlen)));
        *fmt_destp = '\x00';
        *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((&conn->log))->buf));
      } while (0);
      if (((&conn->log))->log_write) {
        ((&conn->log))->log_write(((&conn->log))->user_data, ((&conn->log))->buf, log_nwrite);
      } else {
        ((&conn->log))->log_printf(((&conn->log))->user_data, "%s", ((&conn->log))->buf);
      }
    } while (0);
  } while (0);
  if (pktlen == 0) {
    return 0;
  }
  if (!conn->server && !ngtcp2_addr_eq(&conn->dcid.current.ps.path.remote, &path->remote) && (!conn->pv || !ngtcp2_addr_eq(&conn->pv->dcid.ps.path.remote, &path->remote)) && !ngtcp2_dcidtr_check_path_retired(&conn->dcid.dtr, path) && !ngtcp2_sockaddr_eq((const ngtcp2_sockaddr *)&conn->hs_remote_addr, path->remote.addr)) {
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
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("ignore packet from unknown path"))));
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
    ++conn->cstat.pkt_discarded;
    return 0;
  }
  if (!pi) {
    pi = &zero_pi;
  }
  switch (conn->state) {
  case NGTCP2_CS_CLIENT_INITIAL:
  case NGTCP2_CS_CLIENT_WAIT_HANDSHAKE:
    nread = conn_read_handshake(conn, path, pi, pkt, pktlen, ts);
  if (nread < 0) {
    return (int)nread;
  }
  if ((size_t)nread == pktlen) {
    return 0;
  }
  ((void)(sizeof(((conn->pktns.crypto.rx.ckm) ? 1 : 0))), __c_stmt_expr({ if (conn->pktns.crypto.rx.ckm) { } else __assert_fail("conn->pktns.crypto.rx.ckm", __FILE__, 10829, __PRETTY_FUNCTION__); }));
  pkt += nread;
  pktlen -= (size_t)nread;
  break;
  case NGTCP2_CS_SERVER_INITIAL:
  case NGTCP2_CS_SERVER_WAIT_HANDSHAKE:
    if (!ngtcp2_path_eq(&conn->dcid.current.ps.path, path)) {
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
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("ignore packet from unknown path during handshake"))));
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
      if (conn->state == NGTCP2_CS_SERVER_INITIAL && ngtcp2_strm_rx_offset(&conn->in_pktns->crypto.strm) == 0 && (!conn->in_pktns->crypto.strm.rx.rob || !ngtcp2_rob_data_buffered(conn->in_pktns->crypto.strm.rx.rob))) {
        return -232;
      }
      return 0;
    }
  nread = conn_read_handshake(conn, path, pi, pkt, pktlen, ts);
  if (nread < 0) {
    return (int)nread;
  }
  if ((size_t)nread == pktlen) {
    return 0;
  }
  ((void)(sizeof(((conn->pktns.crypto.rx.ckm) ? 1 : 0))), __c_stmt_expr({ if (conn->pktns.crypto.rx.ckm) { } else __assert_fail("conn->pktns.crypto.rx.ckm", __FILE__, 10860, __PRETTY_FUNCTION__); }));
  pkt += nread;
  pktlen -= (size_t)nread;
  break;
  case NGTCP2_CS_CLOSING:
    return -223;
  case NGTCP2_CS_DRAINING:
    return -224;
  case NGTCP2_CS_POST_HANDSHAKE:
    rv = conn_prepare_key_update(conn, ts);
  if (rv != 0) {
    return rv;
  }
  break;
  default:
    ngtcp2_unreachable_fail("ngtcp2_conn.c", 10877, __func__);
  }
  rv = conn_recv_cpkt(conn, path, pi, pkt, pktlen, ts);
  if (rv != 0) {
    return rv;
  }
  if (conn->server && conn->cstat.loss_detection_timer == (18446744073709551615UL) && conn_server_tx_left(conn, &conn->dcid.current)) {
    ngtcp2_conn_set_loss_detection_timer(conn, ts);
  }
  return 0;
}

c_fn int ngtcp2_conn_continue_handshake(ngtcp2_conn * conn, ngtcp2_tstamp ts) {
  int rv;
  ngtcp2_encryption_level encryption_level;
  uint64_t offset;
  conn_update_timestamp(conn, ts);
  switch (conn->state) {
  case NGTCP2_CS_CLIENT_INITIAL:
  case NGTCP2_CS_CLIENT_WAIT_HANDSHAKE:
  case NGTCP2_CS_SERVER_INITIAL:
  case NGTCP2_CS_SERVER_WAIT_HANDSHAKE:
    if (conn->in_pktns) {
      encryption_level = NGTCP2_ENCRYPTION_LEVEL_INITIAL;
      offset = ngtcp2_strm_rx_offset(&conn->in_pktns->crypto.strm);
    } else
      if (conn->hs_pktns) {
        encryption_level = NGTCP2_ENCRYPTION_LEVEL_HANDSHAKE;
        offset = ngtcp2_strm_rx_offset(&conn->hs_pktns->crypto.strm);
      } else {
        return 0;
      }
  rv = conn_call_recv_crypto_data(conn, encryption_level, offset, ((void *)0), 0);
  if (rv != 0) {
    return rv;
  }
  return (int)conn_read_handshake(conn, ((void *)0), ((void *)0), ((void *)0), 0, ts);
  case NGTCP2_CS_CLOSING:
    return -223;
  case NGTCP2_CS_DRAINING:
    return -224;
  default:
    return 0;
  }
}

c_fn static int conn_check_pkt_num_exhausted(const ngtcp2_conn * conn) {
  const ngtcp2_pktns * in_pktns = conn->in_pktns;
  const ngtcp2_pktns * hs_pktns = conn->hs_pktns;
  return (in_pktns && in_pktns->tx.last_pkt_num == ((int64_t)((1LL << 62) - 1))) || (hs_pktns && hs_pktns->tx.last_pkt_num == ((int64_t)((1LL << 62) - 1))) || conn->pktns.tx.last_pkt_num == ((int64_t)((1LL << 62) - 1));
}

c_fn static ngtcp2_ssize conn_retransmit_retry_early(ngtcp2_conn * conn, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, size_t dgram_offset, uint8_t flags, ngtcp2_tstamp ts) {
  return conn_write_pkt(conn, pi, dest, destlen, dgram_offset, ((void *)0), NGTCP2_PKT_0RTT, flags, ts);
}

c_fn static int conn_handshake_probe_left(const ngtcp2_conn * conn) {
  return (conn->in_pktns && conn->in_pktns->rtb.probe_pkt_left) || conn->hs_pktns->rtb.probe_pkt_left;
}

c_fn static int conn_validate_early_transport_params_limits(const ngtcp2_conn * conn) {
  const ngtcp2_transport_params * params = conn->remote.transport_params;
  ((void)(sizeof(((!conn->server) ? 1 : 0))), __c_stmt_expr({ if (!conn->server) { } else __assert_fail("!conn->server", __FILE__, 10988, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((params) ? 1 : 0))), __c_stmt_expr({ if (params) { } else __assert_fail("params", __FILE__, 10989, __PRETTY_FUNCTION__); }));
  if (conn->early.transport_params.active_connection_id_limit > params->active_connection_id_limit || conn->early.transport_params.initial_max_data > params->initial_max_data || conn->early.transport_params.initial_max_stream_data_bidi_local > params->initial_max_stream_data_bidi_local || conn->early.transport_params.initial_max_stream_data_bidi_remote > params->initial_max_stream_data_bidi_remote || conn->early.transport_params.initial_max_stream_data_uni > params->initial_max_stream_data_uni || conn->early.transport_params.initial_max_streams_bidi > params->initial_max_streams_bidi || conn->early.transport_params.initial_max_streams_uni > params->initial_max_streams_uni || conn->early.transport_params.max_datagram_frame_size > params->max_datagram_frame_size) {
    return -203;
  }
  return 0;
}

c_fn static ngtcp2_ssize conn_write_handshake(ngtcp2_conn * conn, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, uint8_t wflags, uint64_t write_datalen, ngtcp2_tstamp ts) {
  int rv;
  ngtcp2_ssize res = 0;
  ngtcp2_ssize nwrite = 0;
  ngtcp2_ssize early_spktlen = 0;
  size_t origlen = destlen;
  uint64_t pending_early_datalen;
  ngtcp2_stateless_reset_token token;
  switch (conn->state) {
  case NGTCP2_CS_CLIENT_INITIAL:
    pending_early_datalen = conn_retry_early_payloadlen(conn);
  if (pending_early_datalen) {
    write_datalen = pending_early_datalen;
  }
  if (!(conn->flags & 16U)) {
    nwrite = conn_write_client_initial(conn, pi, dest, destlen, write_datalen, ts);
    if (nwrite <= 0) {
      return nwrite;
    }
  } else {
    nwrite = conn_write_handshake_pkt(conn, pi, dest, destlen, 0, NGTCP2_PKT_INITIAL, 0U, write_datalen, ts);
    if (nwrite < 0) {
      return nwrite;
    }
  }
  if (pending_early_datalen) {
    early_spktlen = conn_retransmit_retry_early(conn, pi, dest + nwrite, destlen - (size_t)nwrite, (size_t)nwrite, wflags | (nwrite ? 1U : 0U), ts);
    if (early_spktlen < 0) {
      ((void)(sizeof(((ngtcp2_err_is_fatal((int)early_spktlen)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal((int)early_spktlen)) { } else __assert_fail("ngtcp2_err_is_fatal((int)early_spktlen)", __FILE__, 11076, __PRETTY_FUNCTION__); }));
      return early_spktlen;
    }
  }
  conn->state = NGTCP2_CS_CLIENT_WAIT_HANDSHAKE;
  res = nwrite + early_spktlen;
  return res;
  case NGTCP2_CS_CLIENT_WAIT_HANDSHAKE:
    pending_early_datalen = 0;
  if (!conn_handshake_probe_left(conn) && conn_cwnd_is_zero(conn)) {
    destlen = 0;
  } else {
    if (!(conn->flags & 256U)) {
      pending_early_datalen = conn_retry_early_payloadlen(conn);
      if (pending_early_datalen) {
        write_datalen = pending_early_datalen;
      }
    }
    nwrite = conn_write_handshake_pkts(conn, pi, dest, destlen, write_datalen, ts);
    if (nwrite < 0) {
      return nwrite;
    }
    res += nwrite;
    dest += nwrite;
    destlen -= (size_t)nwrite;
  }
  if (!conn_is_tls_handshake_completed(conn)) {
    if (pending_early_datalen && !(conn->flags & 32U)) {
      nwrite = conn_retransmit_retry_early(conn, pi, dest, destlen, (size_t)res, wflags | ((nwrite && ngtcp2_pkt_get_type_long(conn->negotiated_version ? conn->negotiated_version : conn->client_chosen_version, *(dest - nwrite)) == NGTCP2_PKT_INITIAL) ? 1U : 0U), ts);
      if (nwrite < 0) {
        return nwrite;
      }
      res += nwrite;
    }
    if (res == 0) {
      nwrite = conn_write_handshake_ack_pkts(conn, pi, dest, origlen, ts);
      if (nwrite < 0) {
        return nwrite;
      }
      res = nwrite;
    }
    return res;
  }
  if (!(conn->flags & 256U)) {
    return res;
  }
  if (!(conn->flags & 4U)) {
    return -215;
  }
  if ((conn->flags & 32768U) && !(conn->flags & 32U)) {
    rv = conn_validate_early_transport_params_limits(conn);
    if (rv != 0) {
      return rv;
    }
  }
  rv = conn_sync_stream_data_limit(conn);
  if (rv != 0) {
    return rv;
  }
  conn->state = NGTCP2_CS_POST_HANDSHAKE;
  ((void)(sizeof(((conn->remote.transport_params) ? 1 : 0))), __c_stmt_expr({ if (conn->remote.transport_params) { } else __assert_fail("conn->remote.transport_params", __FILE__, 11166, __PRETTY_FUNCTION__); }));
  if (conn->remote.transport_params->stateless_reset_token_present && conn->dcid.current.seq == 0) {
    ((void)(sizeof(((!(conn->dcid.current.flags & 2U)) ? 1 : 0))), __c_stmt_expr({ if (!(conn->dcid.current.flags & 2U)) { } else __assert_fail("!(conn->dcid.current.flags & NGTCP2_DCID_FLAG_TOKEN_PRESENT)", __FILE__, 11170, __PRETTY_FUNCTION__); }));
    memcpy(token.data, conn->remote.transport_params->stateless_reset_token, (sizeof((token.data))));
    ngtcp2_dcid_set_token(&conn->dcid.current, &token);
  }
  rv = ngtcp2_conn_start_dcid_status(conn);
  if (rv != 0) {
    return rv;
  }
  conn_process_early_rtb(conn);
  if (!conn->local.settings.no_pmtud) {
    rv = conn_start_pmtud(conn);
    if (rv != 0) {
      return rv;
    }
  }
  return res;
  case NGTCP2_CS_SERVER_INITIAL:
    nwrite = conn_write_handshake_pkts(conn, pi, dest, destlen, write_datalen, ts);
  if (nwrite < 0) {
    return nwrite;
  }
  if (nwrite) {
    conn->state = NGTCP2_CS_SERVER_WAIT_HANDSHAKE;
  }
  return nwrite;
  case NGTCP2_CS_SERVER_WAIT_HANDSHAKE:
    if (conn_handshake_probe_left(conn) || !conn_cwnd_is_zero(conn)) {
      nwrite = conn_write_handshake_pkts(conn, pi, dest, destlen, write_datalen, ts);
      if (nwrite < 0) {
        return nwrite;
      }
      res += nwrite;
    }
  if (res == 0) {
    nwrite = conn_write_handshake_ack_pkts(conn, pi, dest, origlen, ts);
    if (nwrite < 0) {
      return nwrite;
    }
    res += nwrite;
  }
  return res;
  case NGTCP2_CS_CLOSING:
    return -223;
  case NGTCP2_CS_DRAINING:
    return -224;
  default:
    return 0;
  }
}

c_fn static ngtcp2_ssize conn_client_write_handshake(ngtcp2_conn * conn, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, uint8_t wflags, ngtcp2_vmsg * vmsg, ngtcp2_tstamp ts) {
  int send_stream = 0;
  int send_datagram = 0;
  ngtcp2_ssize spktlen;
  ngtcp2_ssize early_spktlen;
  uint64_t datalen;
  uint64_t write_datalen = 0;
  int ppe_pending = (conn->flags & 4096U) != 0;
  uint32_t version;
  int no_cwnd;
  ((void)(sizeof(((!conn->server) ? 1 : 0))), __c_stmt_expr({ if (!conn->server) { } else __assert_fail("!conn->server", __FILE__, 11270, __PRETTY_FUNCTION__); }));
  if (vmsg) {
    switch (vmsg->type) {
    case NGTCP2_VMSG_TYPE_STREAM:
      datalen = ngtcp2_vec_len(vmsg->stream.data, vmsg->stream.datacnt);
    send_stream = conn_retry_early_payloadlen(conn) == 0;
    if (send_stream) {
      write_datalen = ngtcp2_min_unsigned_long_int((datalen + (1 + 8 + 8 + 8)), (128));
      if (vmsg->stream.flags & 1U) {
        wflags |= 2U;
      }
    } else {
      vmsg = ((void *)0);
    }
    break;
    case NGTCP2_VMSG_TYPE_DATAGRAM:
      datalen = ngtcp2_vec_len(vmsg->datagram.data, vmsg->datagram.datacnt);
    send_datagram = conn_retry_early_payloadlen(conn) == 0;
    if (send_datagram) {
      write_datalen = datalen + (1 + 8);
      if (vmsg->datagram.flags & 1U) {
        wflags |= 2U;
      }
    } else {
      vmsg = ((void *)0);
    }
    break;
    }
  }
  if (!ppe_pending) {
    no_cwnd = conn_cwnd_is_zero(conn);
    spktlen = conn_write_handshake(conn, pi, dest, destlen, wflags, no_cwnd ? 0 : write_datalen, ts);
    if (spktlen < 0) {
      return spktlen;
    }
    if ((conn->flags & 32U) || !conn->early.ckm || (!send_stream && !send_datagram) || no_cwnd) {
      return spktlen;
    }
    version = conn->negotiated_version ? conn->negotiated_version : conn->client_chosen_version;
    if (spktlen > 0 && ngtcp2_pkt_get_type_long(version, dest[0]) == NGTCP2_PKT_INITIAL) {
      wflags |= 1U;
    }
  } else {
    ((void)(sizeof(((!conn->pktns.crypto.rx.ckm) ? 1 : 0))), __c_stmt_expr({ if (!conn->pktns.crypto.rx.ckm) { } else __assert_fail("!conn->pktns.crypto.rx.ckm", __FILE__, 11333, __PRETTY_FUNCTION__); }));
    ((void)(sizeof(((!conn->pktns.crypto.tx.ckm) ? 1 : 0))), __c_stmt_expr({ if (!conn->pktns.crypto.tx.ckm) { } else __assert_fail("!conn->pktns.crypto.tx.ckm", __FILE__, 11334, __PRETTY_FUNCTION__); }));
    ((void)(sizeof(((conn->early.ckm) ? 1 : 0))), __c_stmt_expr({ if (conn->early.ckm) { } else __assert_fail("conn->early.ckm", __FILE__, 11335, __PRETTY_FUNCTION__); }));
    spktlen = conn->pkt.hs_spktlen;
  }
  dest += spktlen;
  destlen -= (size_t)spktlen;
  early_spktlen = conn_write_pkt(conn, pi, dest, destlen, (size_t)spktlen, vmsg, NGTCP2_PKT_0RTT, wflags, ts);
  if (early_spktlen < 0) {
    switch (early_spktlen) {
    case -208:
      if (!(wflags & 2U)) {
        if (spktlen) {
          return spktlen;
        }
        break;
      }
    case -219:
    case -230:
      conn->pkt.hs_spktlen = spktlen;
    break;
    }
    return early_spktlen;
  }
  return spktlen + early_spktlen;
}

c_fn void ngtcp2_conn_tls_handshake_completed(ngtcp2_conn * conn)
  requires struct_mut_valid(conn, lean("ngtcp2_conn"));
  modifies conn;
  ensures true;
{
  conn->flags |= 1U;
  if (conn->server) {
    conn->flags |= 128U;
  }
}

c_fn int ngtcp2_conn_get_handshake_completed(ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  return ngtcp2_conn_get_handshake_completed2(conn);
}

c_fn int ngtcp2_conn_get_handshake_completed2(const ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  return conn_is_tls_handshake_completed(conn) && (conn->flags & 256U);
}

c_fn int ngtcp2_accept(ngtcp2_pkt_hd * dest, const uint8_t * pkt, size_t pktlen) {
  ngtcp2_ssize nread;
  ngtcp2_pkt_hd hd;
  ngtcp2_pkt_hd * p;
  if (dest) {
    p = dest;
  } else {
    p = &hd;
  }
  if (pktlen == 0 || (pkt[0] & 128U) == 0) {
    return -201;
  }
  nread = ngtcp2_pkt_decode_hd_long(p, pkt, pktlen);
  if (nread < 0) {
    return (int)nread;
  }
  switch (p->type) {
  case NGTCP2_PKT_INITIAL:
    break;
  case NGTCP2_PKT_0RTT:
  default:
    return -201;
  }
  if (pktlen < 1200 || (p->tokenlen == 0 && p->dcid.datalen < 8)) {
    return -201;
  }
  return 0;
}

c_fn int ngtcp2_conn_install_initial_key(ngtcp2_conn * conn, const ngtcp2_crypto_aead_ctx * rx_aead_ctx, const uint8_t * rx_iv, const ngtcp2_crypto_cipher_ctx * rx_hp_ctx, const ngtcp2_crypto_aead_ctx * tx_aead_ctx, const uint8_t * tx_iv, const ngtcp2_crypto_cipher_ctx * tx_hp_ctx, size_t ivlen) {
  ngtcp2_pktns * pktns = conn->in_pktns;
  int rv;
  ((void)(sizeof(((ivlen >= 8) ? 1 : 0))), __c_stmt_expr({ if (ivlen >= 8) { } else __assert_fail("ivlen >= 8", __FILE__, 11433, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((pktns) ? 1 : 0))), __c_stmt_expr({ if (pktns) { } else __assert_fail("pktns", __FILE__, 11434, __PRETTY_FUNCTION__); }));
  conn_call_delete_crypto_cipher_ctx(conn, &pktns->crypto.rx.hp_ctx);
  pktns->crypto.rx.hp_ctx.native_handle = ((void *)0);
  if (pktns->crypto.rx.ckm) {
    conn_call_delete_crypto_aead_ctx(conn, &pktns->crypto.rx.ckm->aead_ctx);
    ngtcp2_crypto_km_del(pktns->crypto.rx.ckm, conn->mem);
    pktns->crypto.rx.ckm = ((void *)0);
  }
  conn_call_delete_crypto_cipher_ctx(conn, &pktns->crypto.tx.hp_ctx);
  pktns->crypto.tx.hp_ctx.native_handle = ((void *)0);
  if (pktns->crypto.tx.ckm) {
    conn_call_delete_crypto_aead_ctx(conn, &pktns->crypto.tx.ckm->aead_ctx);
    ngtcp2_crypto_km_del(pktns->crypto.tx.ckm, conn->mem);
    pktns->crypto.tx.ckm = ((void *)0);
  }
  rv = ngtcp2_crypto_km_new(&pktns->crypto.rx.ckm, ((void *)0), 0, ((void *)0), rx_iv, ivlen, conn->mem);
  if (rv != 0) {
    return rv;
  }
  rv = ngtcp2_crypto_km_new(&pktns->crypto.tx.ckm, ((void *)0), 0, ((void *)0), tx_iv, ivlen, conn->mem);
  if (rv != 0) {
    ngtcp2_crypto_km_del(pktns->crypto.rx.ckm, conn->mem);
    pktns->crypto.rx.ckm = ((void *)0);
    return rv;
  }
  pktns->crypto.rx.ckm->aead_ctx = *rx_aead_ctx;
  pktns->crypto.rx.hp_ctx = *rx_hp_ctx;
  pktns->crypto.tx.ckm->aead_ctx = *tx_aead_ctx;
  pktns->crypto.tx.hp_ctx = *tx_hp_ctx;
  return 0;
}

c_fn int ngtcp2_conn_install_vneg_initial_key(ngtcp2_conn * conn, uint32_t version, const ngtcp2_crypto_aead_ctx * rx_aead_ctx, const uint8_t * rx_iv, const ngtcp2_crypto_cipher_ctx * rx_hp_ctx, const ngtcp2_crypto_aead_ctx * tx_aead_ctx, const uint8_t * tx_iv, const ngtcp2_crypto_cipher_ctx * tx_hp_ctx, size_t ivlen) {
  int rv;
  ((void)(sizeof(((ivlen >= 8) ? 1 : 0))), __c_stmt_expr({ if (ivlen >= 8) { } else __assert_fail("ivlen >= 8", __FILE__, 11487, __PRETTY_FUNCTION__); }));
  conn_call_delete_crypto_cipher_ctx(conn, &conn->vneg.rx.hp_ctx);
  conn->vneg.rx.hp_ctx.native_handle = ((void *)0);
  if (conn->vneg.rx.ckm) {
    conn_call_delete_crypto_aead_ctx(conn, &conn->vneg.rx.ckm->aead_ctx);
    ngtcp2_crypto_km_del(conn->vneg.rx.ckm, conn->mem);
    conn->vneg.rx.ckm = ((void *)0);
  }
  conn_call_delete_crypto_cipher_ctx(conn, &conn->vneg.tx.hp_ctx);
  conn->vneg.tx.hp_ctx.native_handle = ((void *)0);
  if (conn->vneg.tx.ckm) {
    conn_call_delete_crypto_aead_ctx(conn, &conn->vneg.tx.ckm->aead_ctx);
    ngtcp2_crypto_km_del(conn->vneg.tx.ckm, conn->mem);
    conn->vneg.tx.ckm = ((void *)0);
  }
  rv = ngtcp2_crypto_km_new(&conn->vneg.rx.ckm, ((void *)0), 0, ((void *)0), rx_iv, ivlen, conn->mem);
  if (rv != 0) {
    return rv;
  }
  rv = ngtcp2_crypto_km_new(&conn->vneg.tx.ckm, ((void *)0), 0, ((void *)0), tx_iv, ivlen, conn->mem);
  if (rv != 0) {
    ngtcp2_crypto_km_del(conn->vneg.rx.ckm, conn->mem);
    conn->vneg.rx.ckm = ((void *)0);
    return rv;
  }
  conn->vneg.rx.ckm->aead_ctx = *rx_aead_ctx;
  conn->vneg.rx.hp_ctx = *rx_hp_ctx;
  conn->vneg.tx.ckm->aead_ctx = *tx_aead_ctx;
  conn->vneg.tx.hp_ctx = *tx_hp_ctx;
  conn->vneg.version = version;
  return 0;
}

c_fn int ngtcp2_conn_install_rx_handshake_key(ngtcp2_conn * conn, const ngtcp2_crypto_aead_ctx * aead_ctx, const uint8_t * iv, size_t ivlen, const ngtcp2_crypto_cipher_ctx * hp_ctx) {
  ngtcp2_pktns * pktns = conn->hs_pktns;
  int rv;
  ((void)(sizeof(((ivlen >= 8) ? 1 : 0))), __c_stmt_expr({ if (ivlen >= 8) { } else __assert_fail("ivlen >= 8", __FILE__, 11539, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((pktns) ? 1 : 0))), __c_stmt_expr({ if (pktns) { } else __assert_fail("pktns", __FILE__, 11540, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((!pktns->crypto.rx.hp_ctx.native_handle) ? 1 : 0))), __c_stmt_expr({ if (!pktns->crypto.rx.hp_ctx.native_handle) { } else __assert_fail("!pktns->crypto.rx.hp_ctx.native_handle", __FILE__, 11541, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((!pktns->crypto.rx.ckm) ? 1 : 0))), __c_stmt_expr({ if (!pktns->crypto.rx.ckm) { } else __assert_fail("!pktns->crypto.rx.ckm", __FILE__, 11542, __PRETTY_FUNCTION__); }));
  rv = ngtcp2_crypto_km_new(&pktns->crypto.rx.ckm, ((void *)0), 0, aead_ctx, iv, ivlen, conn->mem);
  if (rv != 0) {
    return rv;
  }
  pktns->crypto.rx.hp_ctx = *hp_ctx;
  rv = conn_call_recv_rx_key(conn, NGTCP2_ENCRYPTION_LEVEL_HANDSHAKE);
  if (rv != 0) {
    ngtcp2_crypto_km_del(pktns->crypto.rx.ckm, conn->mem);
    pktns->crypto.rx.ckm = ((void *)0);
    pktns->crypto.rx.hp_ctx = (ngtcp2_crypto_cipher_ctx){ 0 };
    return rv;
  }
  return 0;
}

c_fn int ngtcp2_conn_install_tx_handshake_key(ngtcp2_conn * conn, const ngtcp2_crypto_aead_ctx * aead_ctx, const uint8_t * iv, size_t ivlen, const ngtcp2_crypto_cipher_ctx * hp_ctx) {
  ngtcp2_pktns * pktns = conn->hs_pktns;
  int rv;
  ((void)(sizeof(((ivlen >= 8) ? 1 : 0))), __c_stmt_expr({ if (ivlen >= 8) { } else __assert_fail("ivlen >= 8", __FILE__, 11570, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((pktns) ? 1 : 0))), __c_stmt_expr({ if (pktns) { } else __assert_fail("pktns", __FILE__, 11571, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((!pktns->crypto.tx.hp_ctx.native_handle) ? 1 : 0))), __c_stmt_expr({ if (!pktns->crypto.tx.hp_ctx.native_handle) { } else __assert_fail("!pktns->crypto.tx.hp_ctx.native_handle", __FILE__, 11572, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((!pktns->crypto.tx.ckm) ? 1 : 0))), __c_stmt_expr({ if (!pktns->crypto.tx.ckm) { } else __assert_fail("!pktns->crypto.tx.ckm", __FILE__, 11573, __PRETTY_FUNCTION__); }));
  rv = ngtcp2_crypto_km_new(&pktns->crypto.tx.ckm, ((void *)0), 0, aead_ctx, iv, ivlen, conn->mem);
  if (rv != 0) {
    return rv;
  }
  pktns->crypto.tx.hp_ctx = *hp_ctx;
  if (conn->server) {
    rv = ngtcp2_conn_commit_local_transport_params(conn);
    if (rv != 0) {
      goto fail;
    }
  }
  rv = conn_call_recv_tx_key(conn, NGTCP2_ENCRYPTION_LEVEL_HANDSHAKE);
  if (rv != 0) {
    goto fail;
  }
  return 0;
  fail:
  ngtcp2_crypto_km_del(pktns->crypto.tx.ckm, conn->mem);
  pktns->crypto.tx.ckm = ((void *)0);
  pktns->crypto.tx.hp_ctx = (ngtcp2_crypto_cipher_ctx){ 0 };
  return rv;
}

c_fn int ngtcp2_conn_install_0rtt_key(ngtcp2_conn * conn, const ngtcp2_crypto_aead_ctx * aead_ctx, const uint8_t * iv, size_t ivlen, const ngtcp2_crypto_cipher_ctx * hp_ctx) {
  int rv;
  ((void)(sizeof(((ivlen >= 8) ? 1 : 0))), __c_stmt_expr({ if (ivlen >= 8) { } else __assert_fail("ivlen >= 8", __FILE__, 11614, __PRETTY_FUNCTION__); }));
  if (conn->early.ckm) {
    conn_call_delete_crypto_aead_ctx(conn, &conn->early.ckm->aead_ctx);
    ngtcp2_crypto_km_del(conn->early.ckm, conn->mem);
    conn->early.ckm = ((void *)0);
  }
  if (conn->early.hp_ctx.native_handle) {
    conn_call_delete_crypto_cipher_ctx(conn, &conn->early.hp_ctx);
    conn->early.hp_ctx = (ngtcp2_crypto_cipher_ctx){ 0 };
  }
  conn->flags &= ~32768U;
  rv = ngtcp2_crypto_km_new(&conn->early.ckm, ((void *)0), 0, aead_ctx, iv, ivlen, conn->mem);
  if (rv != 0) {
    return rv;
  }
  conn->early.hp_ctx = *hp_ctx;
  conn->flags |= 32768U;
  if (conn->server) {
    rv = conn_call_recv_rx_key(conn, NGTCP2_ENCRYPTION_LEVEL_0RTT);
  } else {
    rv = conn_call_recv_tx_key(conn, NGTCP2_ENCRYPTION_LEVEL_0RTT);
  }
  if (rv != 0) {
    ngtcp2_crypto_km_del(conn->early.ckm, conn->mem);
    conn->early.ckm = ((void *)0);
    conn->early.hp_ctx = (ngtcp2_crypto_cipher_ctx){ 0 };
    return rv;
  }
  return 0;
}

c_fn int ngtcp2_conn_install_rx_key(ngtcp2_conn * conn, const uint8_t * secret, size_t secretlen, const ngtcp2_crypto_aead_ctx * aead_ctx, const uint8_t * iv, size_t ivlen, const ngtcp2_crypto_cipher_ctx * hp_ctx) {
  ngtcp2_pktns * pktns = &conn->pktns;
  int rv;
  ((void)(sizeof(((ivlen >= 8) ? 1 : 0))), __c_stmt_expr({ if (ivlen >= 8) { } else __assert_fail("ivlen >= 8", __FILE__, 11666, __PRETTY_FUNCTION__); }));
  if (pktns->crypto.rx.hp_ctx.native_handle || pktns->crypto.rx.ckm) {
    return -204;
  }
  rv = ngtcp2_crypto_km_new(&pktns->crypto.rx.ckm, secret, secretlen, aead_ctx, iv, ivlen, conn->mem);
  if (rv != 0) {
    return rv;
  }
  pktns->crypto.rx.hp_ctx = *hp_ctx;
  if (!conn->server) {
    if (conn->remote.pending_transport_params) {
      ngtcp2_transport_params_del(conn->remote.transport_params, conn->mem);
      conn->remote.transport_params = conn->remote.pending_transport_params;
      conn->remote.pending_transport_params = ((void *)0);
      conn_sync_stream_id_limit(conn);
      conn->tx.max_offset = conn->remote.transport_params->initial_max_data;
    }
    if (conn->early.ckm) {
      conn_discard_early_key(conn);
    }
  }
  rv = conn_call_recv_rx_key(conn, NGTCP2_ENCRYPTION_LEVEL_1RTT);
  if (rv != 0) {
    ngtcp2_crypto_km_del(pktns->crypto.rx.ckm, conn->mem);
    pktns->crypto.rx.ckm = ((void *)0);
    pktns->crypto.rx.hp_ctx = (ngtcp2_crypto_cipher_ctx){ 0 };
    return rv;
  }
  return 0;
}

c_fn int ngtcp2_conn_install_tx_key(ngtcp2_conn * conn, const uint8_t * secret, size_t secretlen, const ngtcp2_crypto_aead_ctx * aead_ctx, const uint8_t * iv, size_t ivlen, const ngtcp2_crypto_cipher_ctx * hp_ctx) {
  ngtcp2_pktns * pktns = &conn->pktns;
  int rv;
  ((void)(sizeof(((ivlen >= 8) ? 1 : 0))), __c_stmt_expr({ if (ivlen >= 8) { } else __assert_fail("ivlen >= 8", __FILE__, 11717, __PRETTY_FUNCTION__); }));
  if (pktns->crypto.tx.hp_ctx.native_handle || pktns->crypto.tx.ckm) {
    return -204;
  }
  rv = ngtcp2_crypto_km_new(&pktns->crypto.tx.ckm, secret, secretlen, aead_ctx, iv, ivlen, conn->mem);
  if (rv != 0) {
    return rv;
  }
  pktns->crypto.tx.hp_ctx = *hp_ctx;
  if (conn->server) {
    if (conn->remote.pending_transport_params) {
      ngtcp2_transport_params_del(conn->remote.transport_params, conn->mem);
      conn->remote.transport_params = conn->remote.pending_transport_params;
      conn->remote.pending_transport_params = ((void *)0);
      conn_sync_stream_id_limit(conn);
      conn->tx.max_offset = conn->remote.transport_params->initial_max_data;
    }
  } else
    if (conn->early.ckm) {
      conn_discard_early_key(conn);
    }
  rv = conn_call_recv_tx_key(conn, NGTCP2_ENCRYPTION_LEVEL_1RTT);
  if (rv != 0) {
    ngtcp2_crypto_km_del(pktns->crypto.tx.ckm, conn->mem);
    pktns->crypto.tx.ckm = ((void *)0);
    pktns->crypto.tx.hp_ctx = (ngtcp2_crypto_cipher_ctx){ 0 };
    return rv;
  }
  return 0;
}

c_fn static int conn_initiate_key_update(ngtcp2_conn * conn, ngtcp2_tstamp ts) {
  ngtcp2_tstamp confirmed_ts = conn->crypto.key_update.confirmed_ts;
  ngtcp2_duration pto = ngtcp2_conn_compute_pto(conn, &conn->pktns);
  if (conn->state != NGTCP2_CS_POST_HANDSHAKE || !(conn->flags & 128U) || (conn->flags & 2048U) || !conn->crypto.key_update.new_tx_ckm || !conn->crypto.key_update.new_rx_ckm || ngtcp2_tstamp_not_elapsed(confirmed_ts, 3 * pto, ts)) {
    return -204;
  }
  if (confirmed_ts != (18446744073709551615UL) && conn->pktns.rtb.largest_acked_tx_pkt_num < conn->pktns.crypto.tx.ckm->pkt_num) {
    return -204;
  }
  conn_rotate_keys(conn, (9223372036854775807L), 1);
  return 0;
}

c_fn int ngtcp2_conn_initiate_key_update(ngtcp2_conn * conn, ngtcp2_tstamp ts) {
  conn_update_timestamp(conn, ts);
  return conn_initiate_key_update(conn, ts);
}

c_fn ngtcp2_tstamp ngtcp2_conn_loss_detection_expiry(const ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  return conn->cstat.loss_detection_timer;
}

c_fn ngtcp2_tstamp ngtcp2_conn_internal_expiry(const ngtcp2_conn * conn) {
  ngtcp2_tstamp res = (18446744073709551615UL);
  ngtcp2_tstamp ts;
  ngtcp2_duration pto = ngtcp2_conn_compute_pto(conn, &conn->pktns);
  ngtcp2_scid * scid;
  if (conn->pv) {
    res = ngtcp2_pv_next_expiry(conn->pv);
  }
  if (conn->pmtud) {
    res = ngtcp2_min_unsigned_long_int((res), (conn->pmtud->expiry));
  }
  if (!ngtcp2_pq_empty(&conn->scid.used)) {
    scid = ((ngtcp2_scid *)(void *)((char *)(ngtcp2_pq_top(&conn->scid.used)) - __builtin_offsetof(ngtcp2_scid, pe)));
    if (scid->retired_ts != (18446744073709551615UL)) {
      res = ngtcp2_min_unsigned_long_int((res), (scid->retired_ts + pto));
    }
  }
  ts = ngtcp2_dcidtr_earliest_retired_ts(&conn->dcid.dtr);
  if (ts != (18446744073709551615UL)) {
    res = ngtcp2_min_unsigned_long_int((res), (ts + pto));
  }
  if (conn->dcid.current.cid.datalen) {
    ts = ngtcp2_dcidtr_earliest_bound_ts(&conn->dcid.dtr);
    if (ts != (18446744073709551615UL)) {
      res = ngtcp2_min_unsigned_long_int((res), (ts + 3 * pto));
    }
  }
  if (conn->server && conn->early.ckm && conn->early.discard_started_ts != (18446744073709551615UL)) {
    res = ngtcp2_min_unsigned_long_int((res), (conn->early.discard_started_ts + 3 * pto));
  }
  return res;
}

c_fn ngtcp2_tstamp ngtcp2_conn_ack_delay_expiry(const ngtcp2_conn * conn) {
  const ngtcp2_acktr * acktr = &conn->pktns.acktr;
  if (!(acktr->flags & 256U) && acktr->first_unacked_ts != (18446744073709551615UL)) {
    return acktr->first_unacked_ts + conn_compute_ack_delay(conn);
  }
  return (18446744073709551615UL);
}

c_fn static ngtcp2_tstamp conn_handshake_expiry(const ngtcp2_conn * conn) {
  if (conn_is_tls_handshake_completed(conn) || conn->local.settings.handshake_timeout == (18446744073709551615UL) || conn->local.settings.initial_ts >= (18446744073709551615UL) - conn->local.settings.handshake_timeout) {
    return (18446744073709551615UL);
  }
  return conn->local.settings.initial_ts + conn->local.settings.handshake_timeout;
}

c_fn ngtcp2_tstamp ngtcp2_conn_get_expiry(ngtcp2_conn * conn) {
  return ngtcp2_conn_get_expiry2(conn);
}

c_fn ngtcp2_tstamp ngtcp2_conn_get_expiry2(const ngtcp2_conn * conn) {
  ngtcp2_tstamp res = ngtcp2_min_unsigned_long_int((ngtcp2_conn_loss_detection_expiry(conn)), (ngtcp2_conn_ack_delay_expiry(conn)));
  res = ngtcp2_min_unsigned_long_int((res), (ngtcp2_conn_internal_expiry(conn)));
  res = ngtcp2_min_unsigned_long_int((res), (ngtcp2_conn_lost_pkt_expiry(conn)));
  res = ngtcp2_min_unsigned_long_int((res), (conn_keep_alive_expiry(conn)));
  res = ngtcp2_min_unsigned_long_int((res), (conn_handshake_expiry(conn)));
  res = ngtcp2_min_unsigned_long_int((res), (ngtcp2_conn_get_idle_expiry(conn)));
  return ngtcp2_min_unsigned_long_int((res), (conn->tx.pacing.next_ts));
}

c_fn int ngtcp2_conn_handle_expiry(ngtcp2_conn * conn, ngtcp2_tstamp ts) {
  int rv;
  ngtcp2_duration pto;
  conn_update_timestamp(conn, ts);
  pto = ngtcp2_conn_compute_pto(conn, &conn->pktns);
  if (ngtcp2_conn_get_idle_expiry(conn) <= ts) {
    return -238;
  }
  ngtcp2_conn_cancel_expired_ack_delay_timer(conn, ts);
  conn_cancel_expired_keep_alive_timer(conn, ts);
  conn_cancel_expired_pkt_tx_timer(conn, ts);
  ngtcp2_conn_remove_lost_pkt(conn, ts);
  if (conn->pv) {
    if (ngtcp2_pv_validation_timed_out(conn->pv, ts)) {
      do {
        if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_PTV)))) {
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
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_PTV)))))));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("path validation was timed out"))));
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
      rv = conn_on_path_validation_failed(conn, conn->pv, ts);
      if (rv != 0) {
        return rv;
      }
    } else {
      ngtcp2_pv_cancel_expired_timer(conn->pv, ts);
    }
  }
  if (conn->pmtud) {
    ngtcp2_pmtud_handle_expiry(conn->pmtud, ts);
    if (ngtcp2_pmtud_finished(conn->pmtud)) {
      ngtcp2_conn_stop_pmtud(conn);
    }
  }
  if (ngtcp2_conn_loss_detection_expiry(conn) <= ts) {
    rv = ngtcp2_conn_on_loss_detection_timer(conn, ts);
    if (rv != 0) {
      return rv;
    }
  }
  if (conn->dcid.current.cid.datalen) {
    rv = ngtcp2_dcidtr_retire_stale_bound_dcid(&conn->dcid.dtr, 3 * pto, ts, dcidtr_on_retire, conn);
    if (rv != 0) {
      return rv;
    }
  }
  rv = conn_remove_retired_connection_id(conn, pto, ts);
  if (rv != 0) {
    return rv;
  }
  if (conn->server && conn->early.ckm && ngtcp2_tstamp_elapsed(conn->early.discard_started_ts, 3 * pto, ts)) {
    conn_discard_early_key(conn);
  }
  if (!conn_is_tls_handshake_completed(conn) && ngtcp2_tstamp_elapsed(conn->local.settings.initial_ts, conn->local.settings.handshake_timeout, ts)) {
    return -236;
  }
  return 0;
}

c_fn static void acktr_cancel_expired_ack_delay_timer(ngtcp2_acktr * acktr, ngtcp2_duration max_ack_delay, ngtcp2_tstamp ts) {
  if (!(acktr->flags & 256U) && ngtcp2_tstamp_elapsed(acktr->first_unacked_ts, max_ack_delay, ts)) {
    acktr->flags |= 256U;
  }
}

c_fn void ngtcp2_conn_cancel_expired_ack_delay_timer(ngtcp2_conn * conn, ngtcp2_tstamp ts) {
  ngtcp2_duration ack_delay = conn_compute_ack_delay(conn);
  if (conn->in_pktns) {
    acktr_cancel_expired_ack_delay_timer(&conn->in_pktns->acktr, 0, ts);
  }
  if (conn->hs_pktns) {
    acktr_cancel_expired_ack_delay_timer(&conn->hs_pktns->acktr, 0, ts);
  }
  acktr_cancel_expired_ack_delay_timer(&conn->pktns.acktr, ack_delay, ts);
}

c_fn ngtcp2_tstamp ngtcp2_conn_lost_pkt_expiry(const ngtcp2_conn * conn) {
  ngtcp2_tstamp res = (18446744073709551615UL);
  ngtcp2_tstamp ts;
  if (conn->in_pktns) {
    ts = ngtcp2_rtb_lost_pkt_ts(&conn->in_pktns->rtb);
    if (ts != (18446744073709551615UL)) {
      ts += ngtcp2_conn_compute_pto(conn, conn->in_pktns) * 3;
      res = ngtcp2_min_unsigned_long_int((res), (ts));
    }
  }
  if (conn->hs_pktns) {
    ts = ngtcp2_rtb_lost_pkt_ts(&conn->hs_pktns->rtb);
    if (ts != (18446744073709551615UL)) {
      ts += ngtcp2_conn_compute_pto(conn, conn->hs_pktns) * 3;
      res = ngtcp2_min_unsigned_long_int((res), (ts));
    }
  }
  ts = ngtcp2_rtb_lost_pkt_ts(&conn->pktns.rtb);
  if (ts != (18446744073709551615UL)) {
    ts += ngtcp2_conn_compute_pto(conn, &conn->pktns) * 3;
    res = ngtcp2_min_unsigned_long_int((res), (ts));
  }
  return res;
}

c_fn void ngtcp2_conn_remove_lost_pkt(ngtcp2_conn * conn, ngtcp2_tstamp ts) {
  ngtcp2_duration timeout;
  if (conn->in_pktns) {
    timeout = ngtcp2_conn_compute_pto(conn, conn->in_pktns) * 3;
    ngtcp2_rtb_remove_expired_lost_pkt(&conn->in_pktns->rtb, timeout, &conn->cstat, ts);
  }
  if (conn->hs_pktns) {
    timeout = ngtcp2_conn_compute_pto(conn, conn->hs_pktns) * 3;
    ngtcp2_rtb_remove_expired_lost_pkt(&conn->hs_pktns->rtb, timeout, &conn->cstat, ts);
  }
  timeout = ngtcp2_conn_compute_pto(conn, &conn->pktns) * 3;
  ngtcp2_rtb_remove_expired_lost_pkt(&conn->pktns.rtb, timeout, &conn->cstat, ts);
}

c_fn static uint32_t select_preferred_version(const uint32_t * preferred_versions, size_t preferred_versionslen, uint32_t chosen_version, const uint8_t * available_versions, size_t available_versionslen, uint32_t fallback_version) {
  size_t i;
  size_t j;
  const uint8_t * p;
  uint32_t v;
  if (!preferred_versionslen || (!available_versionslen && chosen_version == fallback_version)) {
    return fallback_version;
  }
  for (i = 0; i < preferred_versionslen; ++i) {
    if (preferred_versions[i] == chosen_version) {
      return chosen_version;
    }
    for (j = 0, p = available_versions; j < available_versionslen; j += (sizeof(uint32_t))) {
      p = ngtcp2_get_uint32be(&v, p);
      if (preferred_versions[i] == v) {
        return v;
      }
    }
  }
  return fallback_version;
}

c_fn static int conn_client_validate_transport_params(const ngtcp2_conn * conn, const ngtcp2_transport_params * params) {
  if (!params->original_dcid_present) {
    return -215;
  }
  if (!ngtcp2_cid_eq(&conn->rcid, &params->original_dcid)) {
    return -225;
  }
  if (conn->flags & 16U) {
    if (!params->retry_scid_present) {
      return -225;
    }
    if (!ngtcp2_cid_eq(&conn->retry_scid, &params->retry_scid)) {
      return -225;
    }
  } else
    if (params->retry_scid_present) {
      return -225;
    }
  if (params->preferred_addr_present && (conn->dcid.current.cid.datalen == 0 || ngtcp2_cid_eq(&conn->dcid.current.cid, &params->preferred_addr.cid))) {
    return -225;
  }
  if (params->version_info_present) {
    if (conn->negotiated_version != params->version_info.chosen_version) {
      return -237;
    }
    ((void)(sizeof(((vneg_available_versions_includes(conn->vneg.available_versions, conn->vneg.available_versionslen, conn->negotiated_version)) ? 1 : 0))), __c_stmt_expr({ if (vneg_available_versions_includes(conn->vneg.available_versions, conn->vneg.available_versionslen, conn->negotiated_version)) { } else __assert_fail("vneg_available_versions_includes(conn->vneg.available_versions, conn->vneg.available_versionslen, conn->negotiated_version)", __FILE__, 12105, __PRETTY_FUNCTION__); }));
  } else
    if (conn->client_chosen_version != conn->negotiated_version) {
      return -237;
    }
  if (conn->local.settings.original_version != conn->client_chosen_version) {
    if (!params->version_info_present) {
      ((void)(sizeof(((conn->client_chosen_version == conn->negotiated_version) ? 1 : 0))), __c_stmt_expr({ if (conn->client_chosen_version == conn->negotiated_version) { } else __assert_fail("conn->client_chosen_version == conn->negotiated_version", __FILE__, 12113, __PRETTY_FUNCTION__); }));
      if (conn->client_chosen_version == ((uint32_t)1U)) {
        return 0;
      }
      return -237;
    }
    if (conn->local.settings.original_version == params->version_info.chosen_version) {
      return -237;
    }
    if (params->version_info.available_versionslen == 0) {
      return -237;
    }
    if (conn->client_chosen_version != select_preferred_version(conn->vneg.preferred_versions, conn->vneg.preferred_versionslen, params->version_info.chosen_version, params->version_info.available_versions, params->version_info.available_versionslen, 0)) {
      return -237;
    }
  }
  return 0;
}

c_fn uint32_t ngtcp2_conn_server_negotiate_version(ngtcp2_conn * conn, const ngtcp2_version_info * version_info) {
  ((void)(sizeof(((conn->server) ? 1 : 0))), __c_stmt_expr({ if (conn->server) { } else __assert_fail("conn->server", __FILE__, 12157, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((conn->client_chosen_version == version_info->chosen_version) ? 1 : 0))), __c_stmt_expr({ if (conn->client_chosen_version == version_info->chosen_version) { } else __assert_fail("conn->client_chosen_version == version_info->chosen_version", __FILE__, 12158, __PRETTY_FUNCTION__); }));
  return select_preferred_version(conn->vneg.preferred_versions, conn->vneg.preferred_versionslen, version_info->chosen_version, version_info->available_versions, version_info->available_versionslen, version_info->chosen_version);
}

c_fn int ngtcp2_conn_set_remote_transport_params(ngtcp2_conn * conn, const ngtcp2_transport_params * params) {
  const ngtcp2_preferred_addr * paddr;
  ngtcp2_stateless_reset_token token;
  int rv;
  if (conn->flags & 4U) {
    return 0;
  }
  if (!params->initial_scid_present) {
    return -215;
  }
  if (params->active_connection_id_limit < 2) {
    return -225;
  }
  if (!ngtcp2_cid_eq(&conn->dcid.current.cid, &params->initial_scid)) {
    return -225;
  }
  if (params->max_udp_payload_size < 1200) {
    return -225;
  }
  if (conn->server) {
    if (params->original_dcid_present || params->stateless_reset_token_present || params->preferred_addr_present || params->retry_scid_present) {
      return -225;
    }
    if (params->version_info_present) {
      if (!vneg_available_versions_includes(params->version_info.available_versions, params->version_info.available_versionslen, params->version_info.chosen_version)) {
        return -225;
      }
      if (params->version_info.chosen_version != conn->client_chosen_version) {
        return -237;
      }
      conn->negotiated_version = ngtcp2_conn_server_negotiate_version(conn, &params->version_info);
      if (conn->negotiated_version != conn->client_chosen_version) {
        rv = conn_call_version_negotiation(conn, conn->negotiated_version, &conn->rcid);
        if (rv != 0) {
          return rv;
        }
      }
    } else {
      conn->negotiated_version = conn->client_chosen_version;
    }
    conn->local.transport_params.version_info.chosen_version = conn->negotiated_version;
    do {
      if ((!(&conn->log)->log_write && !(&conn->log)->log_printf) || !((&conn->log)->events & (NGTCP2_LOG_EVENT_CON))) {
        break;
      }
      do {
        size_t log_nwrite;
        do {
          char * fmt_destp = (char *)(((&conn->log))->buf);
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
          (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((&conn->log))), 8))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((&conn->log)))->scid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_CON))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("the negotiated version is 0x")));
          (fmt_destp) = ngtcp2_fmt_write_hexw(((fmt_destp)), ((ngtcp2_fmt_hexw_init((conn->negotiated_version), (8)))));
          *fmt_destp = '\x00';
          *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((&conn->log))->buf));
        } while (0);
        if (((&conn->log))->log_write) {
          ((&conn->log))->log_write(((&conn->log))->user_data, ((&conn->log))->buf, log_nwrite);
        } else {
          ((&conn->log))->log_printf(((&conn->log))->user_data, "%s", ((&conn->log))->buf);
        }
      } while (0);
    } while (0);
  } else {
    rv = conn_client_validate_transport_params(conn, params);
    if (rv != 0) {
      return rv;
    }
    if (params->preferred_addr_present) {
      ((void)(sizeof(((!ngtcp2_dcidtr_unused_full(&conn->dcid.dtr)) ? 1 : 0))), __c_stmt_expr({ if (!ngtcp2_dcidtr_unused_full(&conn->dcid.dtr)) { } else __assert_fail("!ngtcp2_dcidtr_unused_full(&conn->dcid.dtr)", __FILE__, 12251, __PRETTY_FUNCTION__); }));
      rv = ngtcp2_gaptr_push(&conn->dcid.seqgap, 1, 1);
      if (rv != 0) {
        return rv;
      }
      paddr = &params->preferred_addr;
      memcpy(token.data, paddr->stateless_reset_token, (sizeof((token.data))));
      ngtcp2_dcidtr_push_unused(&conn->dcid.dtr, 1, &paddr->cid, &token);
    }
  }
  ngtcp2_log_remote_tp(&conn->log, params);
  ngtcp2_qlog_parameters_set_transport_params(&conn->qlog, params, NGTCP2_QLOG_INITIATOR_REMOTE);
  if ((conn->server && conn->pktns.crypto.tx.ckm) || (!conn->server && conn->pktns.crypto.rx.ckm)) {
    ngtcp2_transport_params_del(conn->remote.transport_params, conn->mem);
    conn->remote.transport_params = ((void *)0);
    rv = ngtcp2_transport_params_copy_new(&conn->remote.transport_params, params, conn->mem);
    if (rv != 0) {
      return rv;
    }
    conn_sync_stream_id_limit(conn);
    conn->tx.max_offset = conn->remote.transport_params->initial_max_data;
  } else {
    ((void)(sizeof(((!conn->remote.pending_transport_params) ? 1 : 0))), __c_stmt_expr({ if (!conn->remote.pending_transport_params) { } else __assert_fail("!conn->remote.pending_transport_params", __FILE__, 12282, __PRETTY_FUNCTION__); }));
    rv = ngtcp2_transport_params_copy_new(&conn->remote.pending_transport_params, params, conn->mem);
    if (rv != 0) {
      return rv;
    }
  }
  conn->flags |= 4U;
  return 0;
}

c_fn int ngtcp2_conn_decode_and_set_remote_transport_params(ngtcp2_conn * conn, const uint8_t * data, size_t datalen) {
  ngtcp2_transport_params params;
  int rv;
  rv = ngtcp2_transport_params_decode_versioned(1, (&params), (data), (datalen));
  if (rv != 0) {
    return rv;
  }
  return ngtcp2_conn_set_remote_transport_params(conn, &params);
}

c_fn const ngtcp2_transport_params * ngtcp2_conn_get_remote_transport_params(ngtcp2_conn * conn) {
  return ngtcp2_conn_get_remote_transport_params2(conn);
}

c_fn const ngtcp2_transport_params * ngtcp2_conn_get_remote_transport_params2(const ngtcp2_conn * conn) {
  if (conn->remote.pending_transport_params) {
    return conn->remote.pending_transport_params;
  }
  return conn->remote.transport_params;
}

c_fn ngtcp2_ssize ngtcp2_conn_encode_0rtt_transport_params(ngtcp2_conn * conn, uint8_t * dest, size_t destlen) {
  return ngtcp2_conn_encode_0rtt_transport_params2(conn, dest, destlen);
}

c_fn ngtcp2_ssize ngtcp2_conn_encode_0rtt_transport_params2(const ngtcp2_conn * conn, uint8_t * dest, size_t destlen) {
  ngtcp2_transport_params params;
  const ngtcp2_transport_params * src;
  if (conn->server) {
    src = &conn->local.transport_params;
  } else {
    ((void)(sizeof(((conn->remote.transport_params) ? 1 : 0))), __c_stmt_expr({ if (conn->remote.transport_params) { } else __assert_fail("conn->remote.transport_params", __FILE__, 12339, __PRETTY_FUNCTION__); }));
    src = conn->remote.transport_params;
  }
  ngtcp2_transport_params_default_versioned(1, (&params));
  params.initial_max_streams_bidi = src->initial_max_streams_bidi;
  params.initial_max_streams_uni = src->initial_max_streams_uni;
  params.initial_max_stream_data_bidi_local = src->initial_max_stream_data_bidi_local;
  params.initial_max_stream_data_bidi_remote = src->initial_max_stream_data_bidi_remote;
  params.initial_max_stream_data_uni = src->initial_max_stream_data_uni;
  params.initial_max_data = src->initial_max_data;
  params.active_connection_id_limit = src->active_connection_id_limit;
  params.max_datagram_frame_size = src->max_datagram_frame_size;
  if (conn->server) {
    params.max_idle_timeout = src->max_idle_timeout;
    params.max_udp_payload_size = src->max_udp_payload_size;
    params.disable_active_migration = src->disable_active_migration;
  }
  return ngtcp2_transport_params_encode_versioned((dest), (destlen), 1, (&params));
}

c_fn int ngtcp2_conn_decode_and_set_0rtt_transport_params(ngtcp2_conn * conn, const uint8_t * data, size_t datalen) {
  ngtcp2_transport_params params;
  int rv;
  rv = ngtcp2_transport_params_decode_versioned(1, (&params), (data), (datalen));
  if (rv != 0) {
    return rv;
  }
  return ngtcp2_conn_set_0rtt_remote_transport_params(conn, &params);
}

c_fn int ngtcp2_conn_set_0rtt_remote_transport_params(ngtcp2_conn * conn, const ngtcp2_transport_params * params) {
  ngtcp2_transport_params * p;
  ((void)(sizeof(((!conn->server) ? 1 : 0))), __c_stmt_expr({ if (!conn->server) { } else __assert_fail("!conn->server", __FILE__, 12384, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((!conn->remote.transport_params) ? 1 : 0))), __c_stmt_expr({ if (!conn->remote.transport_params) { } else __assert_fail("!conn->remote.transport_params", __FILE__, 12385, __PRETTY_FUNCTION__); }));
  p = ngtcp2_mem_calloc(conn->mem, 1, (sizeof((*p))));
  if (p == ((void *)0)) {
    return -501;
  }
  conn->remote.transport_params = p;
  ngtcp2_transport_params_default_versioned(1, (conn->remote.transport_params));
  p->initial_max_streams_bidi = params->initial_max_streams_bidi;
  p->initial_max_streams_uni = params->initial_max_streams_uni;
  p->initial_max_stream_data_bidi_local = params->initial_max_stream_data_bidi_local;
  p->initial_max_stream_data_bidi_remote = params->initial_max_stream_data_bidi_remote;
  p->initial_max_stream_data_uni = params->initial_max_stream_data_uni;
  p->initial_max_data = params->initial_max_data;
  p->active_connection_id_limit = ngtcp2_max_unsigned_long_int((2), (params->active_connection_id_limit));
  p->max_datagram_frame_size = params->max_datagram_frame_size;
  if (params->max_udp_payload_size) {
    p->max_udp_payload_size = ngtcp2_max_unsigned_long_int((1200), (params->max_udp_payload_size));
  }
  conn->early.transport_params = (ngtcp2_early_transport_params){ params->initial_max_streams_bidi, params->initial_max_streams_uni, params->initial_max_stream_data_bidi_local, params->initial_max_stream_data_bidi_remote, params->initial_max_stream_data_uni, params->initial_max_data, params->active_connection_id_limit, params->max_datagram_frame_size };
  conn_sync_stream_id_limit(conn);
  conn->tx.max_offset = p->initial_max_data;
  ngtcp2_qlog_parameters_set_transport_params(&conn->qlog, p, NGTCP2_QLOG_INITIATOR_REMOTE);
  return 0;
}

c_fn int ngtcp2_conn_set_local_transport_params_versioned(ngtcp2_conn * conn, int transport_params_version, const ngtcp2_transport_params * params) {
  ngtcp2_transport_params paramsbuf;
  params = ngtcp2_transport_params_convert_to_latest(&paramsbuf, transport_params_version, params);
  ((void)(sizeof(((conn->server) ? 1 : 0))), __c_stmt_expr({ if (conn->server) { } else __assert_fail("conn->server", __FILE__, 12451, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((params->active_connection_id_limit >= 2) ? 1 : 0))), __c_stmt_expr({ if (params->active_connection_id_limit >= 2) { } else __assert_fail("params->active_connection_id_limit >= NGTCP2_DEFAULT_ACTIVE_CONNECTION_ID_LIMIT", __FILE__, 12453, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((params->active_connection_id_limit <= 8) ? 1 : 0))), __c_stmt_expr({ if (params->active_connection_id_limit <= 8) { } else __assert_fail("params->active_connection_id_limit <= NGTCP2_DCIDTR_MAX_UNUSED_DCID_SIZE", __FILE__, 12455, __PRETTY_FUNCTION__); }));
  if (conn->hs_pktns == ((void *)0) || conn->hs_pktns->crypto.tx.ckm) {
    return -204;
  }
  conn_set_local_transport_params(conn, params);
  return 0;
}

c_fn int ngtcp2_conn_commit_local_transport_params(ngtcp2_conn * conn) {
  const ngtcp2_mem * mem = conn->mem;
  ngtcp2_transport_params * params = &conn->local.transport_params;
  ngtcp2_scid * scident;
  int rv;
  ((void)(sizeof(((1 == ngtcp2_ksl_len(&conn->scid.set)) ? 1 : 0))), __c_stmt_expr({ if (1 == ngtcp2_ksl_len(&conn->scid.set)) { } else __assert_fail("1 == ngtcp2_ksl_len(&conn->scid.set)", __FILE__, 12472, __PRETTY_FUNCTION__); }));
  params->initial_scid = conn->oscid;
  params->initial_scid_present = 1;
  if (conn->oscid.datalen == 0) {
    params->preferred_addr_present = 0;
  }
  if (conn->server && params->preferred_addr_present) {
    scident = ngtcp2_mem_malloc(mem, (sizeof((*scident))));
    if (scident == ((void *)0)) {
      return -501;
    }
    ngtcp2_scid_init(scident, 1, &params->preferred_addr.cid);
    rv = ngtcp2_ksl_insert(&conn->scid.set, ((void *)0), &scident->cid, scident);
    if (rv != 0) {
      ngtcp2_mem_free(mem, scident);
      return rv;
    }
    conn->scid.last_seq = 1;
  }
  conn->rx.window = conn->rx.unsent_max_offset = conn->rx.max_offset = params->initial_max_data;
  conn->rx.bidi.unsent_max_streams = params->initial_max_streams_bidi;
  conn->rx.bidi.max_streams = params->initial_max_streams_bidi;
  conn->rx.uni.unsent_max_streams = params->initial_max_streams_uni;
  conn->rx.uni.max_streams = params->initial_max_streams_uni;
  conn->flags |= 8U;
  ngtcp2_qlog_parameters_set_transport_params(&conn->qlog, params, NGTCP2_QLOG_INITIATOR_LOCAL);
  return 0;
}

c_fn const ngtcp2_transport_params * ngtcp2_conn_get_local_transport_params(ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures struct_valid_out(ret, lean("ngtcp2_transport_params"));
{
  return ngtcp2_conn_get_local_transport_params2(conn);
}

c_fn const ngtcp2_transport_params * ngtcp2_conn_get_local_transport_params2(const ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures struct_valid_out(ret, lean("ngtcp2_transport_params"));
{
  return &conn->local.transport_params;
}

c_fn ngtcp2_ssize ngtcp2_conn_encode_local_transport_params(ngtcp2_conn * conn, uint8_t * dest, size_t destlen) {
  return ngtcp2_conn_encode_local_transport_params2(conn, dest, destlen);
}

c_fn ngtcp2_ssize ngtcp2_conn_encode_local_transport_params2(const ngtcp2_conn * conn, uint8_t * dest, size_t destlen) {
  return ngtcp2_transport_params_encode_versioned((dest), (destlen), 1, (&conn->local.transport_params));
}

c_fn int ngtcp2_conn_open_bidi_stream(ngtcp2_conn * conn, int64_t * pstream_id, void * stream_user_data) {
  int rv;
  ngtcp2_strm * strm;
  if (ngtcp2_conn_get_streams_bidi_left2(conn) == 0) {
    return -206;
  }
  strm = ngtcp2_objalloc_strm_get(&conn->strm_objalloc);
  if (strm == ((void *)0)) {
    return -501;
  }
  rv = ngtcp2_conn_init_stream(conn, strm, conn->tx.bidi.next_stream_id, stream_user_data);
  if (rv != 0) {
    ngtcp2_objalloc_strm_release(&conn->strm_objalloc, strm);
    return rv;
  }
  *pstream_id = conn->tx.bidi.next_stream_id;
  conn->tx.bidi.next_stream_id += 4;
  return 0;
}

c_fn int ngtcp2_conn_open_uni_stream(ngtcp2_conn * conn, int64_t * pstream_id, void * stream_user_data) {
  int rv;
  ngtcp2_strm * strm;
  if (ngtcp2_conn_get_streams_uni_left2(conn) == 0) {
    return -206;
  }
  strm = ngtcp2_objalloc_strm_get(&conn->strm_objalloc);
  if (strm == ((void *)0)) {
    return -501;
  }
  rv = ngtcp2_conn_init_stream(conn, strm, conn->tx.uni.next_stream_id, stream_user_data);
  if (rv != 0) {
    ngtcp2_objalloc_strm_release(&conn->strm_objalloc, strm);
    return rv;
  }
  *pstream_id = conn->tx.uni.next_stream_id;
  conn->tx.uni.next_stream_id += 4;
  return 0;
}

c_fn ngtcp2_strm * ngtcp2_conn_find_stream(const ngtcp2_conn * conn, int64_t stream_id) {
  return ngtcp2_map_find(&conn->strms, (uint64_t)stream_id);
}

c_fn ngtcp2_ssize ngtcp2_conn_write_stream_versioned(ngtcp2_conn * conn, ngtcp2_path * path, int pkt_info_version, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, ngtcp2_ssize * pdatalen, uint32_t flags, int64_t stream_id, const uint8_t * data, size_t datalen, ngtcp2_tstamp ts) {
  return ngtcp2_conn_writev_stream_versioned(conn, path, pkt_info_version, pi, dest, destlen, pdatalen, flags, stream_id, &(ngtcp2_vec){ (uint8_t *)data, datalen }, datalen != 0, ts);
}

c_fn static int conn_no_app_data_written(const ngtcp2_conn * conn) {
  const ngtcp2_frame_counts * counts = &conn->frame_counts;
  return counts->crypto == 0 && counts->stream == 0;
}

c_fn static void conn_check_app_limited(ngtcp2_conn * conn, ngtcp2_tstamp ts) {
  const ngtcp2_conn_stat * cstat = &conn->cstat;
  ngtcp2_rst * rst = &conn->rst;
  if (cstat->bytes_in_flight >= cstat->cwnd || !conn_pacing_pkt_tx_allowed(conn, ts) || !conn_no_app_data_written(conn) || !ngtcp2_pq_empty(&conn->tx.strmq) || pktns_has_pending_transmission(&conn->pktns) || pktns_has_pending_transmission(conn->hs_pktns) || pktns_has_pending_transmission(conn->in_pktns)) {
    return;
  }
  rst->app_limited = ngtcp2_max_unsigned_long_int((rst->delivered + cstat->bytes_in_flight), (1));
}

c_fn static ngtcp2_ssize conn_write_vmsg_wrapper(ngtcp2_conn * conn, ngtcp2_path * path, int pkt_info_version, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, uint8_t wflags, ngtcp2_vmsg * vmsg, ngtcp2_tstamp ts) {
  ngtcp2_conn_stat * cstat = &conn->cstat;
  ngtcp2_ssize nwrite;
  nwrite = ngtcp2_conn_write_vmsg(conn, path, pkt_info_version, pi, dest, destlen, wflags, vmsg, ts);
  if (nwrite < 0) {
    return nwrite;
  }
  ((void)(sizeof((((size_t)nwrite <= destlen) ? 1 : 0))), __c_stmt_expr({ if ((size_t)nwrite <= destlen) { } else __assert_fail("(size_t)nwrite <= destlen", __FILE__, 12644, __PRETTY_FUNCTION__); }));
  if (cstat->bytes_in_flight >= cstat->cwnd) {
    conn->rst.is_cwnd_limited = 1;
  } else
    if (!vmsg && (!path || ngtcp2_path_eq(&conn->dcid.current.ps.path, path))) {
      conn_check_app_limited(conn, ts);
    }
  return nwrite;
}

c_fn ngtcp2_ssize ngtcp2_conn_writev_stream_versioned(ngtcp2_conn * conn, ngtcp2_path * path, int pkt_info_version, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, ngtcp2_ssize * pdatalen, uint32_t flags, int64_t stream_id, const ngtcp2_vec * datav, size_t datavcnt, ngtcp2_tstamp ts) {
  ngtcp2_vmsg vmsg;
  ngtcp2_vmsg * pvmsg;
  ngtcp2_strm * strm;
  int64_t datalen;
  uint8_t wflags;
  if (pdatalen) {
    *pdatalen = -1;
  }
  if (stream_id != -1) {
    strm = ngtcp2_conn_find_stream(conn, stream_id);
    if (strm == ((void *)0)) {
      return -220;
    }
    if (strm->flags & 2U) {
      return -219;
    }
    datalen = ngtcp2_vec_len_varint(datav, datavcnt);
    if (datalen == -1) {
      return -201;
    }
    if (datalen == 0 && !(flags & 2U) && (strm->flags & 4096U)) {
      pvmsg = ((void *)0);
    } else {
      if ((uint64_t)datalen > ((1ULL << 62) - 1) - strm->tx.offset || (uint64_t)datalen > ((1ULL << 62) - 1) - conn->tx.offset) {
        return -201;
      }
      vmsg = (ngtcp2_vmsg){ NGTCP2_VMSG_TYPE_STREAM, { .stream = { strm, datav, datavcnt, pdatalen, flags } } };
      pvmsg = &vmsg;
    }
  } else {
    pvmsg = ((void *)0);
  }
  if (flags & 4U) {
    wflags = 8U;
  } else {
    wflags = 0U;
  }
  return conn_write_vmsg_wrapper(conn, path, pkt_info_version, pi, dest, destlen, wflags, pvmsg, ts);
}

c_fn ngtcp2_ssize ngtcp2_conn_write_datagram_versioned(ngtcp2_conn * conn, ngtcp2_path * path, int pkt_info_version, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, int * paccepted, uint32_t flags, uint64_t dgram_id, const uint8_t * data, size_t datalen, ngtcp2_tstamp ts) {
  ngtcp2_vec datav;
  ngtcp2_vec * v;
  size_t datacnt;
  if (datalen == 0) {
    v = ((void *)0);
    datacnt = 0;
  } else {
    datav.len = datalen;
    datav.base = (uint8_t *)data;
    v = &datav;
    datacnt = 1;
  }
  return ngtcp2_conn_writev_datagram_versioned(conn, path, pkt_info_version, pi, dest, destlen, paccepted, flags, dgram_id, v, datacnt, ts);
}

c_fn ngtcp2_ssize ngtcp2_conn_writev_datagram_versioned(ngtcp2_conn * conn, ngtcp2_path * path, int pkt_info_version, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, int * paccepted, uint32_t flags, uint64_t dgram_id, const ngtcp2_vec * datav, size_t datavcnt, ngtcp2_tstamp ts) {
  ngtcp2_vmsg vmsg;
  int64_t datalen;
  uint8_t wflags;
  if (paccepted) {
    *paccepted = 0;
  }
  if (conn->remote.transport_params == ((void *)0) || conn->remote.transport_params->max_datagram_frame_size == 0) {
    return -204;
  }
  datalen = ngtcp2_vec_len_varint(datav, datavcnt);
  if (datalen == -1) {
    return -201;
  }
  if (conn->remote.transport_params->max_datagram_frame_size < ngtcp2_pkt_datagram_framelen((size_t)datalen)) {
    return -201;
  }
  vmsg = (ngtcp2_vmsg){ NGTCP2_VMSG_TYPE_DATAGRAM, { .datagram = { datav, datavcnt, dgram_id, paccepted, flags } } };
  if (flags & 2U) {
    wflags = 8U;
  } else {
    wflags = 0U;
  }
  return conn_write_vmsg_wrapper(conn, path, pkt_info_version, pi, dest, destlen, wflags, &vmsg, ts);
}

c_fn ngtcp2_ssize ngtcp2_conn_write_vmsg(ngtcp2_conn * conn, ngtcp2_path * path, int pkt_info_version, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, uint8_t wflags, ngtcp2_vmsg * vmsg, ngtcp2_tstamp ts) {
  ngtcp2_ssize nwrite;
  size_t origlen;
  size_t origdestlen = destlen;
  int rv;
  int ppe_pending = (conn->flags & 4096U) != 0;
  ngtcp2_conn_stat * cstat = &conn->cstat;
  ngtcp2_ssize res = 0;
  uint64_t server_tx_left;
  int64_t prev_in_pkt_num = -1;
  ngtcp2_ksl_it it;
  ngtcp2_rtb_entry * rtbent;
  (void)pkt_info_version;
  conn_update_timestamp(conn, ts);
  if (path) {
    ngtcp2_path_copy(path, &conn->dcid.current.ps.path);
  }
  origlen = destlen = conn_shape_udp_payload(conn, &conn->dcid.current, destlen);
  if (!ppe_pending) {
    if (pi) {
      pi->ecn = 0;
    }
    conn->frame_counts = (ngtcp2_frame_counts){ 0, 0 };
  }
  switch (conn->state) {
  case NGTCP2_CS_CLIENT_INITIAL:
  case NGTCP2_CS_CLIENT_WAIT_HANDSHAKE:
    if (!conn_pacing_pkt_tx_allowed(conn, ts)) {
      ((void)(sizeof(((!ppe_pending) ? 1 : 0))), __c_stmt_expr({ if (!ppe_pending) { } else __assert_fail("!ppe_pending", __FILE__, 12838, __PRETTY_FUNCTION__); }));
      return conn_write_handshake_ack_pkts(conn, pi, dest, origlen, ts);
    }
  nwrite = conn_client_write_handshake(conn, pi, dest, destlen, wflags, vmsg, ts);
  if (nwrite < 0) {
    return nwrite;
  }
  if (conn->state != NGTCP2_CS_POST_HANDSHAKE) {
    return nwrite;
  }
  if (nwrite) {
    ((void)(sizeof(((dest[0] & 128U) ? 1 : 0))), __c_stmt_expr({ if (dest[0] & 128U) { } else __assert_fail("dest[0] & NGTCP2_HEADER_FORM_BIT", __FILE__, 12858, __PRETTY_FUNCTION__); }));
    ((void)(sizeof(((conn->negotiated_version) ? 1 : 0))), __c_stmt_expr({ if (conn->negotiated_version) { } else __assert_fail("conn->negotiated_version", __FILE__, 12859, __PRETTY_FUNCTION__); }));
    if (ngtcp2_pkt_get_type_long(conn->negotiated_version, dest[0]) == NGTCP2_PKT_INITIAL) {
      wflags |= 1U;
    }
    res = nwrite;
    dest += nwrite;
    destlen -= (size_t)nwrite;
  }
  break;
  case NGTCP2_CS_SERVER_INITIAL:
  case NGTCP2_CS_SERVER_WAIT_HANDSHAKE:
    if (!conn_pacing_pkt_tx_allowed(conn, ts)) {
      ((void)(sizeof(((!ppe_pending) ? 1 : 0))), __c_stmt_expr({ if (!ppe_pending) { } else __assert_fail("!ppe_pending", __FILE__, 12875, __PRETTY_FUNCTION__); }));
      if (!(conn->dcid.current.flags & 1U)) {
        server_tx_left = conn_server_tx_left(conn, &conn->dcid.current);
        if (server_tx_left == 0) {
          return 0;
        }
        origlen = (size_t)ngtcp2_min_unsigned_long_int(((uint64_t)origlen), (server_tx_left));
      }
      return conn_write_handshake_ack_pkts(conn, pi, dest, origlen, ts);
    }
  if (!ppe_pending) {
    if (!(conn->dcid.current.flags & 1U)) {
      server_tx_left = conn_server_tx_left(conn, &conn->dcid.current);
      if (server_tx_left == 0) {
        if (cstat->loss_detection_timer != (18446744073709551615UL)) {
          do {
            if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_LDC)))) {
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
                (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_LDC)))))));
                (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
                (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("loss detection timer canceled due to amplification limit"))));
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
          ngtcp2_conn_cancel_loss_detection_timer(conn);
        }
        return 0;
      }
      destlen = (size_t)ngtcp2_min_unsigned_long_int(((uint64_t)destlen), (server_tx_left));
    }
    if (conn->in_pktns) {
      it = ngtcp2_rtb_head(&conn->in_pktns->rtb);
      if (!ngtcp2_ksl_it_end(&it)) {
        rtbent = ngtcp2_ksl_it_get(&it);
        prev_in_pkt_num = rtbent->hd.pkt_num;
      }
    }
    nwrite = conn_write_handshake(conn, pi, dest, destlen, wflags, 0, ts);
    if (nwrite < 0) {
      return nwrite;
    }
    res = nwrite;
    dest += nwrite;
    destlen -= (size_t)nwrite;
    if (conn->in_pktns && nwrite > 0) {
      it = ngtcp2_rtb_head(&conn->in_pktns->rtb);
      if (!ngtcp2_ksl_it_end(&it)) {
        rtbent = ngtcp2_ksl_it_get(&it);
        if (rtbent->hd.pkt_num != prev_in_pkt_num && (rtbent->flags & 4U)) {
          wflags |= 1U;
        }
      }
    }
  }
  if (conn->pktns.crypto.tx.ckm == ((void *)0)) {
    return res;
  }
  break;
  case NGTCP2_CS_POST_HANDSHAKE:
    if (!conn_pacing_pkt_tx_allowed(conn, ts)) {
      ((void)(sizeof(((!ppe_pending) ? 1 : 0))), __c_stmt_expr({ if (!ppe_pending) { } else __assert_fail("!ppe_pending", __FILE__, 12941, __PRETTY_FUNCTION__); }));
      if (conn->server && !(conn->dcid.current.flags & 1U)) {
        server_tx_left = conn_server_tx_left(conn, &conn->dcid.current);
        if (server_tx_left == 0) {
          return 0;
        }
        origlen = (size_t)ngtcp2_min_unsigned_long_int(((uint64_t)origlen), (server_tx_left));
      }
      rv = conn_prepare_key_update(conn, ts);
      if (rv != 0) {
        return rv;
      }
      return conn_write_ack_pkt(conn, pi, dest, origlen, NGTCP2_PKT_1RTT, ts);
    }
  break;
  case NGTCP2_CS_CLOSING:
    return -223;
  case NGTCP2_CS_DRAINING:
    return -224;
  default:
    return 0;
  }
  ((void)(sizeof(((conn->pktns.crypto.tx.ckm) ? 1 : 0))), __c_stmt_expr({ if (conn->pktns.crypto.tx.ckm) { } else __assert_fail("conn->pktns.crypto.tx.ckm", __FILE__, 12970, __PRETTY_FUNCTION__); }));
  if (conn_check_pkt_num_exhausted(conn)) {
    return -214;
  }
  if (vmsg) {
    switch (vmsg->type) {
    case NGTCP2_VMSG_TYPE_STREAM:
      if (vmsg->stream.flags & 1U) {
        wflags |= 2U;
      }
    break;
    case NGTCP2_VMSG_TYPE_DATAGRAM:
      if (vmsg->datagram.flags & 1U) {
        wflags |= 2U;
      }
    break;
    default:
      break;
    }
  }
  if (ppe_pending) {
    res = conn->pkt.hs_spktlen;
    nwrite = conn_write_pkt(conn, pi, dest, destlen, (size_t)res, vmsg, NGTCP2_PKT_1RTT, wflags, ts);
    goto fin;
  } else {
    conn->pkt.require_padding = (wflags & 1U);
    rv = conn_prepare_key_update(conn, ts);
    if (rv != 0) {
      return rv;
    }
    if (!conn->pktns.rtb.probe_pkt_left && conn_cwnd_is_zero(conn)) {
      destlen = 0;
    } else {
      if (res == 0 && !(conn->flags & 131072U)) {
        nwrite = conn_write_path_response(conn, path, pi, dest, origdestlen, ts);
        if (nwrite) {
          goto fin;
        }
        if (conn->pv) {
          nwrite = conn_write_path_challenge(conn, path, pi, dest, origdestlen, ts);
          if (nwrite) {
            goto fin;
          }
        }
        if (conn->pmtud && (conn->dcid.current.flags & 1U) && (!conn->hs_pktns || ngtcp2_strm_streamfrq_empty(&conn->hs_pktns->crypto.strm))) {
          nwrite = conn_write_pmtud_probe(conn, pi, dest, origdestlen, ts);
          if (nwrite) {
            goto fin;
          }
        }
      }
    }
    if (conn->server && !(conn->dcid.current.flags & 1U)) {
      server_tx_left = conn_server_tx_left(conn, &conn->dcid.current);
      origlen = (size_t)ngtcp2_min_unsigned_long_int(((uint64_t)origlen), (server_tx_left));
      destlen = (size_t)ngtcp2_min_unsigned_long_int(((uint64_t)destlen), (server_tx_left));
      if (server_tx_left == 0 && conn->cstat.loss_detection_timer != (18446744073709551615UL)) {
        do {
          if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_LDC)))) {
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
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_LDC)))))));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("loss detection timer canceled due to amplification limit"))));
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
        ngtcp2_conn_cancel_loss_detection_timer(conn);
      }
    }
  }
  if (res == 0) {
    if (conn_handshake_remnants_left(conn)) {
      if (conn_handshake_probe_left(conn) || (conn->hs_pktns->rtb.num_pto_eliciting == 0 && !ngtcp2_strm_streamfrq_empty(&conn->hs_pktns->crypto.strm))) {
        destlen = origlen;
      }
      nwrite = conn_write_handshake_pkts(conn, pi, dest, destlen, 0, ts);
      if (nwrite < 0) {
        return nwrite;
      }
      if (nwrite > 0) {
        if (ngtcp2_pkt_get_type_long(conn->negotiated_version, dest[0]) == NGTCP2_PKT_INITIAL) {
          wflags |= 1U;
        }
        res = nwrite;
        dest += nwrite;
        destlen -= (size_t)nwrite;
        if (conn_cwnd_is_zero(conn) && conn->pktns.rtb.probe_pkt_left == 0) {
          return res;
        }
      } else
        if (destlen == 0) {
          res = conn_write_handshake_ack_pkts(conn, pi, dest, origlen, ts);
          if (res) {
            return res;
          }
        }
    }
  }
  if (conn->pktns.rtb.probe_pkt_left) {
    do {
      if ((!(&conn->log)->log_write && !(&conn->log)->log_printf) || !((&conn->log)->events & (NGTCP2_LOG_EVENT_CON))) {
        break;
      }
      do {
        size_t log_nwrite;
        do {
          char * fmt_destp = (char *)(((&conn->log))->buf);
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
          (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((&conn->log))), 8))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((&conn->log)))->scid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_CON))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("transmit probe pkt left=")));
          (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((conn->pktns.rtb.probe_pkt_left)));
          *fmt_destp = '\x00';
          *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((&conn->log))->buf));
        } while (0);
        if (((&conn->log))->log_write) {
          ((&conn->log))->log_write(((&conn->log))->user_data, ((&conn->log))->buf, log_nwrite);
        } else {
          ((&conn->log))->log_printf(((&conn->log))->user_data, "%s", ((&conn->log))->buf);
        }
      } while (0);
    } while (0);
    nwrite = conn_write_pkt(conn, pi, dest, destlen, (size_t)res, vmsg, NGTCP2_PKT_1RTT, wflags, ts);
    goto fin;
  }
  nwrite = conn_write_pkt(conn, pi, dest, destlen, (size_t)res, vmsg, NGTCP2_PKT_1RTT, wflags, ts);
  if (nwrite) {
    ((void)(sizeof(((nwrite != -202) ? 1 : 0))), __c_stmt_expr({ if (nwrite != -202) { } else __assert_fail("nwrite != NGTCP2_ERR_NOBUF", __FILE__, 13113, __PRETTY_FUNCTION__); }));
    goto fin;
  }
  if (res == 0) {
    nwrite = conn_write_ack_pkt(conn, pi, dest, origlen, NGTCP2_PKT_1RTT, ts);
  }
  fin:
  if (nwrite >= 0) {
    res += nwrite;
    return res;
  }
  switch (nwrite) {
  case -208:
    if (!(wflags & 2U)) {
      if (res) {
        return res;
      }
      break;
    }
  case -219:
  case -230:
    conn->pkt.hs_spktlen = res;
  break;
  }
  return nwrite;
}

c_fn static ngtcp2_ssize conn_write_connection_close(ngtcp2_conn * conn, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, uint8_t pkt_type, uint64_t error_code, const uint8_t * reason, size_t reasonlen, ngtcp2_tstamp ts) {
  ngtcp2_pktns * in_pktns = conn->in_pktns;
  ngtcp2_pktns * hs_pktns = conn->hs_pktns;
  ngtcp2_ssize res = 0;
  ngtcp2_ssize nwrite;
  ngtcp2_frame fr;
  uint8_t flags = 0U;
  fr.connection_close = (ngtcp2_connection_close){ 28U, error_code, 0, reasonlen, (uint8_t *)reason };
  if ((conn->server || !(conn->flags & 128U)) && pkt_type != NGTCP2_PKT_INITIAL) {
    if (in_pktns && conn->server) {
      nwrite = ngtcp2_conn_write_single_frame_pkt(conn, pi, dest, destlen, NGTCP2_PKT_INITIAL, 0U, &conn->dcid.current.cid, &fr, 0U, ((void *)0), ts);
      if (nwrite < 0) {
        return nwrite;
      }
      dest += nwrite;
      destlen -= (size_t)nwrite;
      res += nwrite;
    }
    if (pkt_type != NGTCP2_PKT_HANDSHAKE && hs_pktns && hs_pktns->crypto.tx.ckm) {
      nwrite = ngtcp2_conn_write_single_frame_pkt(conn, pi, dest, destlen, NGTCP2_PKT_HANDSHAKE, 0U, &conn->dcid.current.cid, &fr, 0U, ((void *)0), ts);
      if (nwrite < 0) {
        return nwrite;
      }
      dest += nwrite;
      destlen -= (size_t)nwrite;
      res += nwrite;
    }
  }
  if (!conn->server && pkt_type == NGTCP2_PKT_INITIAL) {
    flags = 1U;
  }
  nwrite = ngtcp2_conn_write_single_frame_pkt(conn, pi, dest, destlen, pkt_type, flags, &conn->dcid.current.cid, &fr, 0U, ((void *)0), ts);
  if (nwrite < 0) {
    return nwrite;
  }
  res += nwrite;
  if (res == 0) {
    return -202;
  }
  return res;
}

c_fn ngtcp2_ssize ngtcp2_conn_write_connection_close_pkt(ngtcp2_conn * conn, ngtcp2_path * path, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, uint64_t error_code, const uint8_t * reason, size_t reasonlen, ngtcp2_tstamp ts) {
  ngtcp2_pktns * in_pktns = conn->in_pktns;
  ngtcp2_pktns * hs_pktns = conn->hs_pktns;
  uint8_t pkt_type;
  ngtcp2_ssize nwrite;
  uint64_t server_tx_left;
  if (conn_check_pkt_num_exhausted(conn)) {
    return -214;
  }
  switch (conn->state) {
  case NGTCP2_CS_CLIENT_INITIAL:
    return -204;
  case NGTCP2_CS_CLOSING:
  case NGTCP2_CS_DRAINING:
    return 0;
  default:
    break;
  }
  if (path) {
    ngtcp2_path_copy(path, &conn->dcid.current.ps.path);
  }
  destlen = conn_shape_udp_payload(conn, &conn->dcid.current, destlen);
  if (pi) {
    pi->ecn = 0;
  }
  if (conn->server) {
    server_tx_left = conn_server_tx_left(conn, &conn->dcid.current);
    destlen = (size_t)ngtcp2_min_unsigned_long_int(((uint64_t)destlen), (server_tx_left));
  }
  if (conn->state == NGTCP2_CS_POST_HANDSHAKE || (conn->server && conn->pktns.crypto.tx.ckm)) {
    pkt_type = NGTCP2_PKT_1RTT;
  } else
    if (hs_pktns && hs_pktns->crypto.tx.ckm) {
      pkt_type = NGTCP2_PKT_HANDSHAKE;
    } else
      if (in_pktns && in_pktns->crypto.tx.ckm) {
        pkt_type = NGTCP2_PKT_INITIAL;
      } else {
        return -204;
      }
  nwrite = conn_write_connection_close(conn, pi, dest, destlen, pkt_type, error_code, reason, reasonlen, ts);
  if (nwrite < 0) {
    return nwrite;
  }
  conn->state = NGTCP2_CS_CLOSING;
  return nwrite;
}

c_fn ngtcp2_ssize ngtcp2_conn_write_application_close_pkt(ngtcp2_conn * conn, ngtcp2_path * path, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, uint64_t app_error_code, const uint8_t * reason, size_t reasonlen, ngtcp2_tstamp ts) {
  ngtcp2_ssize nwrite;
  ngtcp2_ssize res = 0;
  ngtcp2_frame fr;
  uint64_t server_tx_left;
  uint8_t pkt_type;
  if (conn_check_pkt_num_exhausted(conn)) {
    return -214;
  }
  switch (conn->state) {
  case NGTCP2_CS_CLIENT_INITIAL:
    return -204;
  case NGTCP2_CS_CLOSING:
  case NGTCP2_CS_DRAINING:
    return 0;
  default:
    break;
  }
  if (path) {
    ngtcp2_path_copy(path, &conn->dcid.current.ps.path);
  }
  destlen = conn_shape_udp_payload(conn, &conn->dcid.current, destlen);
  if (pi) {
    pi->ecn = 0;
  }
  if (conn->server) {
    server_tx_left = conn_server_tx_left(conn, &conn->dcid.current);
    destlen = (size_t)ngtcp2_min_unsigned_long_int(((uint64_t)destlen), (server_tx_left));
  }
  if (conn->server || !(conn->flags & 128U)) {
    if (conn->hs_pktns && conn->hs_pktns->crypto.tx.ckm) {
      pkt_type = NGTCP2_PKT_HANDSHAKE;
    } else
      if (conn->in_pktns && conn->in_pktns->crypto.tx.ckm) {
        pkt_type = NGTCP2_PKT_INITIAL;
      } else {
        pkt_type = NGTCP2_PKT_1RTT;
      }
    if (pkt_type != NGTCP2_PKT_1RTT) {
      nwrite = conn_write_connection_close(conn, pi, dest, destlen, pkt_type, 12U, ((void *)0), 0, ts);
      if (nwrite < 0) {
        return nwrite;
      }
      res = nwrite;
      dest += nwrite;
      destlen -= (size_t)nwrite;
    }
  }
  if (conn->state != NGTCP2_CS_POST_HANDSHAKE && (!conn->server || !conn->pktns.crypto.tx.ckm)) {
    goto fin;
  }
  ((void)(sizeof(((conn->pktns.crypto.tx.ckm) ? 1 : 0))), __c_stmt_expr({ if (conn->pktns.crypto.tx.ckm) { } else __assert_fail("conn->pktns.crypto.tx.ckm", __FILE__, 13345, __PRETTY_FUNCTION__); }));
  fr.connection_close = (ngtcp2_connection_close){ 29U, app_error_code, 0, reasonlen, (uint8_t *)reason };
  nwrite = ngtcp2_conn_write_single_frame_pkt(conn, pi, dest, destlen, NGTCP2_PKT_1RTT, 0U, &conn->dcid.current.cid, &fr, 0U, ((void *)0), ts);
  if (nwrite < 0) {
    return nwrite;
  }
  res += nwrite;
  if (res == 0) {
    return -202;
  }
  fin:
  conn->state = NGTCP2_CS_CLOSING;
  return res;
}

c_fn static void ccerr_init(ngtcp2_ccerr * ccerr, ngtcp2_ccerr_type type, uint64_t error_code, const uint8_t * reason, size_t reasonlen) {
  *ccerr = (ngtcp2_ccerr){ type, error_code, 0, (uint8_t *)reason, reasonlen };
}

c_fn void ngtcp2_ccerr_default(ngtcp2_ccerr * ccerr) {
  ccerr_init(ccerr, NGTCP2_CCERR_TYPE_TRANSPORT, 0U, ((void *)0), 0);
}

c_fn void ngtcp2_ccerr_set_transport_error(ngtcp2_ccerr * ccerr, uint64_t error_code, const uint8_t * reason, size_t reasonlen) {
  ccerr_init(ccerr, NGTCP2_CCERR_TYPE_TRANSPORT, error_code, reason, reasonlen);
}

c_fn void ngtcp2_ccerr_set_liberr(ngtcp2_ccerr * ccerr, int liberr, const uint8_t * reason, size_t reasonlen) {
  switch (liberr) {
  case -222:
    ccerr_init(ccerr, NGTCP2_CCERR_TYPE_VERSION_NEGOTIATION, 0U, reason, reasonlen);
  return;
  case -238:
    ccerr_init(ccerr, NGTCP2_CCERR_TYPE_IDLE_CLOSE, 0U, reason, reasonlen);
  return;
  case -232:
    ccerr_init(ccerr, NGTCP2_CCERR_TYPE_DROP_CONN, 0U, reason, reasonlen);
  return;
  case -231:
    ccerr_init(ccerr, NGTCP2_CCERR_TYPE_RETRY, 0U, reason, reasonlen);
  return;
  }
  ngtcp2_ccerr_set_transport_error(ccerr, ngtcp2_err_infer_quic_transport_error_code(liberr), reason, reasonlen);
}

c_fn void ngtcp2_ccerr_set_tls_alert(ngtcp2_ccerr * ccerr, uint8_t tls_alert, const uint8_t * reason, size_t reasonlen) {
  ngtcp2_ccerr_set_transport_error(ccerr, 256U | tls_alert, reason, reasonlen);
}

c_fn void ngtcp2_ccerr_set_application_error(ngtcp2_ccerr * ccerr, uint64_t error_code, const uint8_t * reason, size_t reasonlen) {
  ccerr_init(ccerr, NGTCP2_CCERR_TYPE_APPLICATION, error_code, reason, reasonlen);
}

c_fn ngtcp2_ssize ngtcp2_conn_write_connection_close_versioned(ngtcp2_conn * conn, ngtcp2_path * path, int pkt_info_version, ngtcp2_pkt_info * pi, uint8_t * dest, size_t destlen, const ngtcp2_ccerr * ccerr, ngtcp2_tstamp ts) {
  (void)pkt_info_version;
  conn_update_timestamp(conn, ts);
  switch (ccerr->type) {
  case NGTCP2_CCERR_TYPE_TRANSPORT:
    return ngtcp2_conn_write_connection_close_pkt(conn, path, pi, dest, destlen, ccerr->error_code, ccerr->reason, ccerr->reasonlen, ts);
  case NGTCP2_CCERR_TYPE_APPLICATION:
    return ngtcp2_conn_write_application_close_pkt(conn, path, pi, dest, destlen, ccerr->error_code, ccerr->reason, ccerr->reasonlen, ts);
  default:
    return 0;
  }
}

c_fn int ngtcp2_conn_in_closing_period(ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  return ngtcp2_conn_in_closing_period2(conn);
}

c_fn int ngtcp2_conn_in_closing_period2(const ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  return conn->state == NGTCP2_CS_CLOSING;
}

c_fn int ngtcp2_conn_in_draining_period(ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  return ngtcp2_conn_in_draining_period2(conn);
}

c_fn int ngtcp2_conn_in_draining_period2(const ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  return conn->state == NGTCP2_CS_DRAINING;
}

c_fn int ngtcp2_conn_close_stream(ngtcp2_conn * conn, ngtcp2_strm * strm) {
  int rv;
  rv = conn_call_stream_close(conn, strm);
  if (rv != 0) {
    return rv;
  }
  rv = ngtcp2_map_remove(&conn->strms, (ngtcp2_map_key_type)strm->stream_id);
  if (rv != 0) {
    ((void)(sizeof(((rv != -201) ? 1 : 0))), __c_stmt_expr({ if (rv != -201) { } else __assert_fail("rv != NGTCP2_ERR_INVALID_ARGUMENT", __FILE__, 13486, __PRETTY_FUNCTION__); }));
    return rv;
  }
  if (ngtcp2_strm_is_tx_queued(strm)) {
    ngtcp2_pq_remove(&conn->tx.strmq, &strm->pe);
  }
  ngtcp2_strm_free(strm);
  ngtcp2_objalloc_strm_release(&conn->strm_objalloc, strm);
  return 0;
}

c_fn int ngtcp2_conn_close_stream_if_shut_rdwr(ngtcp2_conn * conn, ngtcp2_strm * strm) {
  if ((strm->flags & (1U | 2U)) == (1U | 2U) && ((strm->flags & 8U) || ngtcp2_strm_rx_offset(strm) == strm->rx.last_offset) && (((strm->flags & 4U) && (strm->flags & 32U)) || ngtcp2_strm_is_all_tx_data_fin_acked(strm))) {
    return ngtcp2_conn_close_stream(conn, strm);
  }
  return 0;
}

c_fn static int conn_shutdown_stream_write(ngtcp2_conn * conn, ngtcp2_strm * strm, uint64_t app_error_code) {
  ngtcp2_strm_set_app_error_code(strm, app_error_code);
  if ((strm->flags & 4U) || ngtcp2_strm_is_all_tx_data_fin_acked(strm)) {
    return 0;
  }
  strm->flags |= 2U | 4U;
  ngtcp2_strm_streamfrq_clear(strm);
  return conn_reset_stream(conn, strm, app_error_code);
}

c_fn static int conn_shutdown_stream_read(ngtcp2_conn * conn, ngtcp2_strm * strm, uint64_t app_error_code) {
  ngtcp2_strm_set_app_error_code(strm, app_error_code);
  if (strm->flags & (16U | 8U)) {
    return 0;
  }
  if (strm->flags & 262144U) {
    return 0;
  }
  strm->flags |= 16U;
  return conn_stop_sending(conn, strm, app_error_code);
}

c_fn int ngtcp2_conn_shutdown_stream(ngtcp2_conn * conn, uint32_t flags, int64_t stream_id, uint64_t app_error_code) {
  int rv;
  ngtcp2_strm * strm;
  (void)flags;
  strm = ngtcp2_conn_find_stream(conn, stream_id);
  if (strm == ((void *)0)) {
    return 0;
  }
  if (bidi_stream(stream_id) || !conn_local_stream(conn, stream_id)) {
    rv = conn_shutdown_stream_read(conn, strm, app_error_code);
    if (rv != 0) {
      return rv;
    }
  }
  if (bidi_stream(stream_id) || conn_local_stream(conn, stream_id)) {
    rv = conn_shutdown_stream_write(conn, strm, app_error_code);
    if (rv != 0) {
      return rv;
    }
  }
  return 0;
}

c_fn int ngtcp2_conn_shutdown_stream_write(ngtcp2_conn * conn, uint32_t flags, int64_t stream_id, uint64_t app_error_code) {
  ngtcp2_strm * strm;
  (void)flags;
  if (!bidi_stream(stream_id) && !conn_local_stream(conn, stream_id)) {
    return -201;
  }
  strm = ngtcp2_conn_find_stream(conn, stream_id);
  if (strm == ((void *)0)) {
    return 0;
  }
  return conn_shutdown_stream_write(conn, strm, app_error_code);
}

c_fn int ngtcp2_conn_shutdown_stream_read(ngtcp2_conn * conn, uint32_t flags, int64_t stream_id, uint64_t app_error_code) {
  ngtcp2_strm * strm;
  (void)flags;
  if (!bidi_stream(stream_id) && conn_local_stream(conn, stream_id)) {
    return -201;
  }
  strm = ngtcp2_conn_find_stream(conn, stream_id);
  if (strm == ((void *)0)) {
    return 0;
  }
  return conn_shutdown_stream_read(conn, strm, app_error_code);
}

c_fn static int conn_extend_max_stream_offset(ngtcp2_conn * conn, ngtcp2_strm * strm, uint64_t datalen) {
  if (datalen > ((1ULL << 62) - 1) || strm->rx.unsent_max_offset > ((1ULL << 62) - 1) - datalen) {
    strm->rx.unsent_max_offset = ((1ULL << 62) - 1);
  } else {
    strm->rx.unsent_max_offset += datalen;
  }
  if (!(strm->flags & (1U | 16U)) && conn_should_send_max_stream_data(conn, strm)) {
    return ngtcp2_conn_tx_strmq_push_if_not(conn, strm);
  }
  return 0;
}

c_fn int ngtcp2_conn_extend_max_stream_offset(ngtcp2_conn * conn, int64_t stream_id, uint64_t datalen) {
  ngtcp2_strm * strm;
  if (!bidi_stream(stream_id) && conn_local_stream(conn, stream_id)) {
    return -201;
  }
  strm = ngtcp2_conn_find_stream(conn, stream_id);
  if (strm == ((void *)0)) {
    return 0;
  }
  return conn_extend_max_stream_offset(conn, strm, datalen);
}

c_fn void ngtcp2_conn_extend_max_offset(ngtcp2_conn * conn, uint64_t datalen) {
  if (((1ULL << 62) - 1) < datalen || conn->rx.unsent_max_offset > ((1ULL << 62) - 1) - datalen) {
    conn->rx.unsent_max_offset = ((1ULL << 62) - 1);
    return;
  }
  conn->rx.unsent_max_offset += datalen;
}

c_fn void ngtcp2_conn_extend_max_streams_bidi(ngtcp2_conn * conn, size_t n) {
  handle_max_remote_streams_extension(&conn->rx.bidi.unsent_max_streams, n);
}

c_fn void ngtcp2_conn_extend_max_streams_uni(ngtcp2_conn * conn, size_t n) {
  handle_max_remote_streams_extension(&conn->rx.uni.unsent_max_streams, n);
}

c_fn const ngtcp2_cid * ngtcp2_conn_get_dcid(ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures struct_valid_out(ret, lean("ngtcp2_cid"));
{
  return ngtcp2_conn_get_dcid2(conn);
}

c_fn const ngtcp2_cid * ngtcp2_conn_get_dcid2(const ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures struct_valid_out(ret, lean("ngtcp2_cid"));
{
  return &conn->dcid.current.cid;
}

c_fn const ngtcp2_cid * ngtcp2_conn_get_client_initial_dcid(ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures struct_valid_out(ret, lean("ngtcp2_cid"));
{
  return ngtcp2_conn_get_client_initial_dcid2(conn);
}

c_fn const ngtcp2_cid * ngtcp2_conn_get_client_initial_dcid2(const ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures struct_valid_out(ret, lean("ngtcp2_cid"));
{
  return &conn->rcid;
}

c_fn uint32_t ngtcp2_conn_get_client_chosen_version(ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  return ngtcp2_conn_get_client_chosen_version2(conn);
}

c_fn uint32_t ngtcp2_conn_get_client_chosen_version2(const ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  return conn->client_chosen_version;
}

c_fn uint32_t ngtcp2_conn_get_negotiated_version(ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  return ngtcp2_conn_get_negotiated_version2(conn);
}

c_fn uint32_t ngtcp2_conn_get_negotiated_version2(const ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  return conn->negotiated_version;
}

c_fn static int delete_strms_pq_each(void * data, void * ptr) {
  ngtcp2_conn * conn = ptr;
  ngtcp2_strm * s = data;
  if (ngtcp2_strm_is_tx_queued(s)) {
    ngtcp2_pq_remove(&conn->tx.strmq, &s->pe);
  }
  ngtcp2_strm_free(s);
  ngtcp2_objalloc_strm_release(&conn->strm_objalloc, s);
  return 0;
}

c_fn static void conn_discard_early_data_state(ngtcp2_conn * conn) {
  ngtcp2_frame_chain * * pfrc;
  ngtcp2_frame_chain * frc;
  ((void)(sizeof(((!conn->server) ? 1 : 0))), __c_stmt_expr({ if (!conn->server) { } else __assert_fail("!conn->server", __FILE__, 13754, __PRETTY_FUNCTION__); }));
  ngtcp2_rtb_remove_early_data(&conn->pktns.rtb, &conn->cstat);
  ngtcp2_map_each(&conn->strms, delete_strms_pq_each, conn);
  ngtcp2_map_clear(&conn->strms);
  conn->tx.offset = 0;
  conn->tx.last_blocked_offset = (18446744073709551615UL);
  conn->rx.unsent_max_offset = conn->rx.max_offset = conn->local.transport_params.initial_max_data;
  conn->rx.bidi.unsent_max_streams = conn->rx.bidi.max_streams = conn->local.transport_params.initial_max_streams_bidi;
  conn->rx.uni.unsent_max_streams = conn->rx.uni.max_streams = conn->local.transport_params.initial_max_streams_uni;
  conn->tx.bidi.next_stream_id = 0;
  conn->tx.uni.next_stream_id = 2;
  for (pfrc = &conn->pktns.tx.frq; *pfrc; ) {
    frc = *pfrc;
    *pfrc = (*pfrc)->next;
    ngtcp2_frame_chain_objalloc_del(frc, &conn->frc_objalloc, conn->mem);
  }
}

c_fn int ngtcp2_conn_tls_early_data_rejected(ngtcp2_conn * conn) {
  ((void)(sizeof(((!conn->server) ? 1 : 0))), __c_stmt_expr({ if (!conn->server) { } else __assert_fail("!conn->server", __FILE__, 13784, __PRETTY_FUNCTION__); }));
  if (conn->flags & 32U) {
    return 0;
  }
  conn->flags |= 32U;
  conn_discard_early_data_state(conn);
  if (conn->early.ckm) {
    conn_discard_early_key(conn);
  }
  if (conn->callbacks.tls_early_data_rejected) {
    return conn->callbacks.tls_early_data_rejected(conn, conn->user_data);
  }
  return 0;
}

c_fn int ngtcp2_conn_get_tls_early_data_rejected(ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  return ngtcp2_conn_get_tls_early_data_rejected2(conn);
}

c_fn int ngtcp2_conn_get_tls_early_data_rejected2(const ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  return (conn->flags & 32U) != 0;
}

c_fn void ngtcp2_conn_update_rtt(ngtcp2_conn * conn, ngtcp2_duration rtt, ngtcp2_duration ack_delay, ngtcp2_tstamp ts) {
  ngtcp2_conn_stat * cstat = &conn->cstat;
  ((void)(sizeof(((rtt > 0) ? 1 : 0))), __c_stmt_expr({ if (rtt > 0) { } else __assert_fail("rtt > 0", __FILE__, 13817, __PRETTY_FUNCTION__); }));
  if (cstat->min_rtt == (18446744073709551615UL)) {
    cstat->latest_rtt = rtt;
    cstat->min_rtt = rtt;
    cstat->smoothed_rtt = rtt;
    cstat->rttvar = rtt / 2;
    cstat->first_rtt_sample_ts = ts;
  } else {
    if (conn->flags & 128U) {
      ((void)(sizeof(((conn->remote.transport_params) ? 1 : 0))), __c_stmt_expr({ if (conn->remote.transport_params) { } else __assert_fail("conn->remote.transport_params", __FILE__, 13827, __PRETTY_FUNCTION__); }));
      ack_delay = ngtcp2_min_unsigned_long_int((ack_delay), (conn->remote.transport_params->max_ack_delay));
    } else
      if (ack_delay > 0 && rtt >= cstat->min_rtt && rtt < cstat->min_rtt + ack_delay) {
        do {
          if ((!(&conn->log)->log_write && !(&conn->log)->log_printf) || !((&conn->log)->events & (NGTCP2_LOG_EVENT_LDC))) {
            break;
          }
          do {
            size_t log_nwrite;
            do {
              char * fmt_destp = (char *)(((&conn->log))->buf);
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
              (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((&conn->log))), 8))));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((&conn->log)))->scid)));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_LDC))))));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("ignore rtt sample because ack_delay is too large latest_rtt=")));
              (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((rtt / ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))))));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" min_rtt=")));
              (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((cstat->min_rtt / ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))))));
              (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ack_delay=")));
              (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((ack_delay / ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))))));
              *fmt_destp = '\x00';
              *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((&conn->log))->buf));
            } while (0);
            if (((&conn->log))->log_write) {
              ((&conn->log))->log_write(((&conn->log))->user_data, ((&conn->log))->buf, log_nwrite);
            } else {
              ((&conn->log))->log_printf(((&conn->log))->user_data, "%s", ((&conn->log))->buf);
            }
          } while (0);
        } while (0);
        return;
      }
    cstat->latest_rtt = rtt;
    cstat->min_rtt = ngtcp2_min_unsigned_long_int((cstat->min_rtt), (rtt));
    if (rtt >= cstat->min_rtt + ack_delay) {
      rtt -= ack_delay;
    }
    cstat->rttvar = (cstat->rttvar * 3 + (cstat->smoothed_rtt < rtt ? rtt - cstat->smoothed_rtt : cstat->smoothed_rtt - rtt)) / 4;
    cstat->smoothed_rtt = (cstat->smoothed_rtt * 7 + rtt) / 8;
  }
  do {
    if ((!(&conn->log)->log_write && !(&conn->log)->log_printf) || !((&conn->log)->events & (NGTCP2_LOG_EVENT_LDC))) {
      break;
    }
    do {
      size_t log_nwrite;
      do {
        char * fmt_destp = (char *)(((&conn->log))->buf);
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
        (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((&conn->log))), 8))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((&conn->log)))->scid)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_LDC))))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("latest_rtt=")));
        (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((cstat->latest_rtt / ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" min_rtt=")));
        (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((cstat->min_rtt / ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" smoothed_rtt=")));
        (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((cstat->smoothed_rtt / ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" rttvar=")));
        (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((cstat->rttvar / ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ack_delay=")));
        (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((ack_delay / ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))))));
        *fmt_destp = '\x00';
        *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((&conn->log))->buf));
      } while (0);
      if (((&conn->log))->log_write) {
        ((&conn->log))->log_write(((&conn->log))->user_data, ((&conn->log))->buf, log_nwrite);
      } else {
        ((&conn->log))->log_printf(((&conn->log))->user_data, "%s", ((&conn->log))->buf);
      }
    } while (0);
  } while (0);
}

c_fn void ngtcp2_conn_get_conn_info_versioned(ngtcp2_conn * conn, int conn_info_version, ngtcp2_conn_info * cinfo) {
  ngtcp2_conn_get_conn_info2_versioned(conn, conn_info_version, cinfo);
}

c_fn void ngtcp2_conn_get_conn_info2_versioned(const ngtcp2_conn * conn, int conn_info_version, ngtcp2_conn_info * cinfo) {
  ngtcp2_conn_info_init_versioned(conn_info_version, cinfo, &conn->cstat);
}

c_fn static void conn_get_loss_time_and_pktns(ngtcp2_conn * conn, ngtcp2_tstamp * ploss_time, ngtcp2_pktns * * ppktns) {
  ngtcp2_pktns *const ns[2] = { conn->hs_pktns, &conn->pktns };
  ngtcp2_conn_stat * cstat = &conn->cstat;
  ngtcp2_duration * loss_time = cstat->loss_time + 1;
  ngtcp2_tstamp earliest_loss_time = cstat->loss_time[NGTCP2_PKTNS_ID_INITIAL];
  ngtcp2_pktns * pktns = conn->in_pktns;
  size_t i;
  for (i = 0; i < ((sizeof((ns))) / (sizeof((ns[0])))); ++i) {
    if (ns[i] == ((void *)0) || loss_time[i] >= earliest_loss_time) {
      continue;
    }
    earliest_loss_time = loss_time[i];
    pktns = ns[i];
  }
  if (ploss_time) {
    *ploss_time = earliest_loss_time;
  }
  if (ppktns) {
    *ppktns = pktns;
  }
}

c_fn static ngtcp2_tstamp conn_get_earliest_pto_expiry(const ngtcp2_conn * conn, ngtcp2_tstamp ts) {
  const ngtcp2_pktns *const ns[3] = { conn->in_pktns, conn->hs_pktns, &conn->pktns };
  size_t i;
  ngtcp2_tstamp earliest_ts = (18446744073709551615UL);
  ngtcp2_tstamp t;
  const ngtcp2_conn_stat * cstat = &conn->cstat;
  const ngtcp2_tstamp * times = cstat->last_tx_pkt_ts;
  ngtcp2_duration duration = compute_pto(cstat->smoothed_rtt, cstat->rttvar, 0) * (1ULL << cstat->pto_count);
  for (i = NGTCP2_PKTNS_ID_INITIAL; i < NGTCP2_PKTNS_ID_MAX; ++i) {
    if (ns[i] == ((void *)0) || ns[i]->rtb.num_pto_eliciting == 0 || (times[i] == (18446744073709551615UL) || (i == NGTCP2_PKTNS_ID_APPLICATION && !(conn->flags & 128U)))) {
      continue;
    }
    t = times[i] + duration;
    if (i == NGTCP2_PKTNS_ID_APPLICATION) {
      ((void)(sizeof(((conn->remote.transport_params) ? 1 : 0))), __c_stmt_expr({ if (conn->remote.transport_params) { } else __assert_fail("conn->remote.transport_params", __FILE__, 13928, __PRETTY_FUNCTION__); }));
      t += conn->remote.transport_params->max_ack_delay * (1ULL << cstat->pto_count);
    }
    if (t < earliest_ts) {
      earliest_ts = t;
    }
  }
  if (earliest_ts == (18446744073709551615UL)) {
    return ts + duration;
  }
  return earliest_ts;
}

c_fn void ngtcp2_conn_set_loss_detection_timer(ngtcp2_conn * conn, ngtcp2_tstamp ts) {
  ngtcp2_conn_stat * cstat = &conn->cstat;
  ngtcp2_duration timeout;
  ngtcp2_pktns * in_pktns = conn->in_pktns;
  ngtcp2_pktns * hs_pktns = conn->hs_pktns;
  ngtcp2_pktns * pktns = &conn->pktns;
  ngtcp2_tstamp earliest_loss_time;
  conn_get_loss_time_and_pktns(conn, &earliest_loss_time, ((void *)0));
  if (earliest_loss_time != (18446744073709551615UL)) {
    cstat->loss_detection_timer = earliest_loss_time;
    do {
      if ((!(&conn->log)->log_write && !(&conn->log)->log_printf) || !((&conn->log)->events & (NGTCP2_LOG_EVENT_LDC))) {
        break;
      }
      do {
        size_t log_nwrite;
        do {
          char * fmt_destp = (char *)(((&conn->log))->buf);
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
          (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((&conn->log))), 8))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((&conn->log)))->scid)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_LDC))))));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("loss_detection_timer=")));
          (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((cstat->loss_detection_timer)));
          (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" nonzero crypto loss time")));
          *fmt_destp = '\x00';
          *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((&conn->log))->buf));
        } while (0);
        if (((&conn->log))->log_write) {
          ((&conn->log))->log_write(((&conn->log))->user_data, ((&conn->log))->buf, log_nwrite);
        } else {
          ((&conn->log))->log_printf(((&conn->log))->user_data, "%s", ((&conn->log))->buf);
        }
      } while (0);
    } while (0);
    return;
  }
  if ((!in_pktns || in_pktns->rtb.num_pto_eliciting == 0) && (!hs_pktns || hs_pktns->rtb.num_pto_eliciting == 0) && (pktns->rtb.num_pto_eliciting == 0 || !(conn->flags & 128U)) && (conn->server || (conn->flags & (16384U | 128U)))) {
    if (cstat->loss_detection_timer != (18446744073709551615UL)) {
      do {
        if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_LDC)))) {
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
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_LDC)))))));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
            (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("loss detection timer canceled"))));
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
      ngtcp2_conn_cancel_loss_detection_timer(conn);
    }
    cstat->pto_count = 0;
    return;
  }
  cstat->loss_detection_timer = conn_get_earliest_pto_expiry(conn, ts);
  timeout = cstat->loss_detection_timer > ts ? cstat->loss_detection_timer - ts : 0;
  do {
    if ((!(&conn->log)->log_write && !(&conn->log)->log_printf) || !((&conn->log)->events & (NGTCP2_LOG_EVENT_LDC))) {
      break;
    }
    do {
      size_t log_nwrite;
      do {
        char * fmt_destp = (char *)(((&conn->log))->buf);
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
        (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((&conn->log))), 8))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((&conn->log)))->scid)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_LDC))))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("loss_detection_timer=")));
        (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((cstat->loss_detection_timer)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" timeout=")));
        (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((timeout / ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))))));
        *fmt_destp = '\x00';
        *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((&conn->log))->buf));
      } while (0);
      if (((&conn->log))->log_write) {
        ((&conn->log))->log_write(((&conn->log))->user_data, ((&conn->log))->buf, log_nwrite);
      } else {
        ((&conn->log))->log_printf(((&conn->log))->user_data, "%s", ((&conn->log))->buf);
      }
    } while (0);
  } while (0);
}

c_fn void ngtcp2_conn_cancel_loss_detection_timer(ngtcp2_conn * conn)
  requires struct_writable(conn, lean("ngtcp2_conn"));
  modifies conn;
  ensures true;
{
  conn->cstat.loss_detection_timer = (18446744073709551615UL);
}

c_fn int ngtcp2_conn_on_loss_detection_timer(ngtcp2_conn * conn, ngtcp2_tstamp ts) {
  ngtcp2_conn_stat * cstat = &conn->cstat;
  int rv;
  ngtcp2_pktns * in_pktns = conn->in_pktns;
  ngtcp2_pktns * hs_pktns = conn->hs_pktns;
  ngtcp2_tstamp earliest_loss_time;
  ngtcp2_pktns * loss_pktns = ((void *)0);
  switch (conn->state) {
  case NGTCP2_CS_CLOSING:
  case NGTCP2_CS_DRAINING:
    ngtcp2_conn_cancel_loss_detection_timer(conn);
  return 0;
  default:
    break;
  }
  if (cstat->loss_detection_timer == (18446744073709551615UL)) {
    return 0;
  }
  conn_get_loss_time_and_pktns(conn, &earliest_loss_time, &loss_pktns);
  do {
    if ((!((&conn->log))->log_write && !((&conn->log))->log_printf) || !(((&conn->log))->events & ((NGTCP2_LOG_EVENT_LDC)))) {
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
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str((((NGTCP2_LOG_EVENT_LDC)))))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((("loss detection timer fired"))));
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
  if (earliest_loss_time != (18446744073709551615UL)) {
    ((void)(sizeof(((loss_pktns) ? 1 : 0))), __c_stmt_expr({ if (loss_pktns) { } else __assert_fail("loss_pktns", __FILE__, 14027, __PRETTY_FUNCTION__); }));
    rv = ngtcp2_conn_detect_lost_pkt(conn, loss_pktns, cstat, ts);
    if (rv != 0) {
      return rv;
    }
    ngtcp2_conn_set_loss_detection_timer(conn, ts);
    return 0;
  }
  if (!conn->server && !conn_is_tls_handshake_completed(conn)) {
    if (hs_pktns->crypto.tx.ckm) {
      hs_pktns->rtb.probe_pkt_left = 1;
    } else {
      in_pktns->rtb.probe_pkt_left = 1;
    }
  } else {
    if (in_pktns && in_pktns->rtb.num_pto_eliciting) {
      in_pktns->rtb.probe_pkt_left = 1;
      ((void)(sizeof(((hs_pktns) ? 1 : 0))), __c_stmt_expr({ if (hs_pktns) { } else __assert_fail("hs_pktns", __FILE__, 14047, __PRETTY_FUNCTION__); }));
      if (conn->server && hs_pktns->rtb.num_pto_eliciting) {
        hs_pktns->rtb.probe_pkt_left = 1;
      }
    } else
      if (hs_pktns && hs_pktns->rtb.num_pto_eliciting) {
        hs_pktns->rtb.probe_pkt_left = 2;
      } else {
        conn->pktns.rtb.probe_pkt_left = 2;
      }
  }
  ++cstat->pto_count;
  cstat->pto_count = ngtcp2_min_unsigned_long_int((cstat->pto_count), (30));
  do {
    if ((!(&conn->log)->log_write && !(&conn->log)->log_printf) || !((&conn->log)->events & (NGTCP2_LOG_EVENT_LDC))) {
      break;
    }
    do {
      size_t log_nwrite;
      do {
        char * fmt_destp = (char *)(((&conn->log))->buf);
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("I")));
        (fmt_destp) = ngtcp2_fmt_write_uint64w(((fmt_destp)), ((uintw(ngtcp2_log_timestamp(((&conn->log))), 8))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" 0x")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (((((&conn->log)))->scid)));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((ngtcp2_log_event_str(((NGTCP2_LOG_EVENT_LDC))))));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), ((" ")));
        (fmt_destp) = ngtcp2_fmt_write_str(((fmt_destp)), (("pto_count=")));
        (fmt_destp) = ngtcp2_fmt_write_uint64(((fmt_destp)), ((cstat->pto_count)));
        *fmt_destp = '\x00';
        *(&log_nwrite) = (size_t)(fmt_destp - (char *)(((&conn->log))->buf));
      } while (0);
      if (((&conn->log))->log_write) {
        ((&conn->log))->log_write(((&conn->log))->user_data, ((&conn->log))->buf, log_nwrite);
      } else {
        ((&conn->log))->log_printf(((&conn->log))->user_data, "%s", ((&conn->log))->buf);
      }
    } while (0);
  } while (0);
  ngtcp2_conn_set_loss_detection_timer(conn, ts);
  return 0;
}

c_fn static int conn_buffer_crypto_data(ngtcp2_conn * conn, const uint8_t * * pdata, ngtcp2_pktns * pktns, const uint8_t * data, size_t datalen) {
  int rv;
  ngtcp2_buf_chain * * pbufchain = &pktns->crypto.tx.data;
  if (*pbufchain) {
    for (; (*pbufchain)->next; pbufchain = &(*pbufchain)->next)
      ;
    if (ngtcp2_buf_left(&(*pbufchain)->buf) < datalen) {
      pbufchain = &(*pbufchain)->next;
    }
  }
  if (!*pbufchain) {
    rv = ngtcp2_buf_chain_new(pbufchain, ngtcp2_max_unsigned_long_int((1024), (datalen)), conn->mem);
    if (rv != 0) {
      return rv;
    }
  }
  *pdata = (*pbufchain)->buf.last;
  (*pbufchain)->buf.last = ngtcp2_cpymem((*pbufchain)->buf.last, data, datalen);
  return 0;
}

c_fn int ngtcp2_conn_submit_crypto_data(ngtcp2_conn * conn, ngtcp2_encryption_level encryption_level, const uint8_t * data, const size_t datalen) {
  ngtcp2_pktns * pktns;
  ngtcp2_frame_chain * frc;
  int rv;
  if (datalen == 0) {
    return 0;
  }
  switch (encryption_level) {
  case NGTCP2_ENCRYPTION_LEVEL_INITIAL:
    ((void)(sizeof(((conn->in_pktns) ? 1 : 0))), __c_stmt_expr({ if (conn->in_pktns) { } else __assert_fail("conn->in_pktns", __FILE__, 14112, __PRETTY_FUNCTION__); }));
  pktns = conn->in_pktns;
  break;
  case NGTCP2_ENCRYPTION_LEVEL_HANDSHAKE:
    ((void)(sizeof(((conn->hs_pktns) ? 1 : 0))), __c_stmt_expr({ if (conn->hs_pktns) { } else __assert_fail("conn->hs_pktns", __FILE__, 14116, __PRETTY_FUNCTION__); }));
  pktns = conn->hs_pktns;
  break;
  case NGTCP2_ENCRYPTION_LEVEL_1RTT:
    pktns = &conn->pktns;
  break;
  default:
    return -201;
  }
  rv = conn_buffer_crypto_data(conn, &data, pktns, data, datalen);
  if (rv != 0) {
    return rv;
  }
  rv = ngtcp2_frame_chain_stream_datacnt_objalloc_new(&frc, 1, &conn->frc_objalloc, conn->mem);
  if (rv != 0) {
    return rv;
  }
  frc->fr.stream.type = 6U;
  frc->fr.stream.flags = 0;
  frc->fr.stream.fin = 0;
  frc->fr.stream.stream_id = 0;
  frc->fr.stream.offset = pktns->crypto.tx.offset;
  frc->fr.stream.datacnt = 1;
  frc->fr.stream.data[0] = (ngtcp2_vec){ (uint8_t *)data, datalen };
  rv = ngtcp2_strm_streamfrq_push(&pktns->crypto.strm, frc);
  if (rv != 0) {
    ngtcp2_frame_chain_objalloc_del(frc, &conn->frc_objalloc, conn->mem);
    return rv;
  }
  pktns->crypto.strm.tx.offset += datalen;
  pktns->crypto.tx.offset += datalen;
  return 0;
}

c_fn int ngtcp2_conn_submit_new_token(ngtcp2_conn * conn, const uint8_t * token, size_t tokenlen) {
  int rv;
  ngtcp2_frame_chain * nfrc;
  ((void)(sizeof(((conn->server) ? 1 : 0))), __c_stmt_expr({ if (conn->server) { } else __assert_fail("conn->server", __FILE__, 14165, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((token) ? 1 : 0))), __c_stmt_expr({ if (token) { } else __assert_fail("token", __FILE__, 14166, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((tokenlen) ? 1 : 0))), __c_stmt_expr({ if (tokenlen) { } else __assert_fail("tokenlen", __FILE__, 14167, __PRETTY_FUNCTION__); }));
  rv = ngtcp2_frame_chain_new_token_objalloc_new(&nfrc, token, tokenlen, &conn->frc_objalloc, conn->mem);
  if (rv != 0) {
    return rv;
  }
  nfrc->fr.new_token.seq = conn->tx.token.next_seq++;
  nfrc->next = conn->pktns.tx.frq;
  conn->pktns.tx.frq = nfrc;
  return 0;
}

c_fn ngtcp2_strm * ngtcp2_conn_tx_strmq_top(ngtcp2_conn * conn) {
  ((void)(sizeof(((!ngtcp2_pq_empty(&conn->tx.strmq)) ? 1 : 0))), __c_stmt_expr({ if (!ngtcp2_pq_empty(&conn->tx.strmq)) { } else __assert_fail("!ngtcp2_pq_empty(&conn->tx.strmq)", __FILE__, 14183, __PRETTY_FUNCTION__); }));
  return ((ngtcp2_strm *)(void *)((char *)(ngtcp2_pq_top(&conn->tx.strmq)) - __builtin_offsetof(ngtcp2_strm, pe)));
}

c_fn void ngtcp2_conn_tx_strmq_pop(ngtcp2_conn * conn) {
  ngtcp2_strm * strm = ngtcp2_conn_tx_strmq_top(conn);
  ((void)(sizeof(((strm) ? 1 : 0))), __c_stmt_expr({ if (strm) { } else __assert_fail("strm", __FILE__, 14189, __PRETTY_FUNCTION__); }));
  ngtcp2_pq_pop(&conn->tx.strmq);
  strm->pe.index = (18446744073709551615UL);
}

c_fn int ngtcp2_conn_tx_strmq_push(ngtcp2_conn * conn, ngtcp2_strm * strm) {
  return ngtcp2_pq_push(&conn->tx.strmq, &strm->pe);
}

c_fn int ngtcp2_conn_tx_strmq_push_if_not(ngtcp2_conn * conn, ngtcp2_strm * strm) {
  if (ngtcp2_strm_is_tx_queued(strm)) {
    return 0;
  }
  strm->cycle = ngtcp2_conn_tx_strmq_first_cycle(conn);
  return ngtcp2_conn_tx_strmq_push(conn, strm);
}

c_fn static int conn_has_uncommitted_preferred_addr_cid(const ngtcp2_conn * conn) {
  return conn->server && !(conn->flags & 8U) && conn->oscid.datalen && conn->local.transport_params.preferred_addr_present;
}

c_fn size_t ngtcp2_conn_get_scid(ngtcp2_conn * conn, ngtcp2_cid * dest) {
  return ngtcp2_conn_get_scid2(conn, dest);
}

c_fn size_t ngtcp2_conn_get_scid2(const ngtcp2_conn * conn, ngtcp2_cid * dest) {
  ngtcp2_cid * origdest = dest;
  ngtcp2_ksl_it it;
  ngtcp2_scid * scid;
  if (dest == ((void *)0)) {
    return ngtcp2_ksl_len(&conn->scid.set) + (size_t)conn_has_uncommitted_preferred_addr_cid(conn);
  }
  for (it = ngtcp2_ksl_begin(&conn->scid.set); !ngtcp2_ksl_it_end(&it); ngtcp2_ksl_it_next(&it)) {
    scid = ngtcp2_ksl_it_get(&it);
    *dest++ = scid->cid;
  }
  if (conn_has_uncommitted_preferred_addr_cid(conn)) {
    *dest++ = conn->local.transport_params.preferred_addr.cid;
  }
  return (size_t)(dest - origdest);
}

c_fn static size_t conn_get_num_active_dcid(const ngtcp2_conn * conn) {
  size_t n = 1;
  ngtcp2_pv * pv = conn->pv;
  if (conn->dcid.current.cid.datalen == 0) {
    return n;
  }
  if (pv) {
    if (pv->dcid.seq != conn->dcid.current.seq) {
      ++n;
    }
    if ((pv->flags & 4U) && pv->fallback_dcid.seq != conn->dcid.current.seq && pv->fallback_dcid.seq != pv->dcid.seq) {
      ++n;
    }
  }
  n += ngtcp2_dcidtr_retired_len(&conn->dcid.dtr);
  n += ngtcp2_dcidtr_activated_bound_len(&conn->dcid.dtr);
  return n;
}

c_fn size_t ngtcp2_conn_get_active_dcid(ngtcp2_conn * conn, ngtcp2_cid_token * dest) {
  ngtcp2_cid_token2 cid_tokens[9];
  size_t n;
  size_t i;
  if (!dest) {
    return ngtcp2_conn_get_active_dcid3(conn, ((void *)0));
  }
  n = ngtcp2_conn_get_active_dcid3(conn, cid_tokens);
  for (i = 0; i < n; ++i) {
    dest[i].seq = cid_tokens[i].seq;
    dest[i].cid = cid_tokens[i].cid;
    ngtcp2_path_storage_init2(&dest[i].ps, &cid_tokens[i].ps.path);
    dest[i].token_present = cid_tokens[i].token_present;
    if (dest[i].token_present) {
      memcpy(dest[i].token, cid_tokens[i].token.data, (sizeof((dest[i].token))));
    }
  }
  return n;
}

c_fn size_t ngtcp2_conn_get_active_dcid2(ngtcp2_conn * conn, ngtcp2_cid_token2 * dest) {
  return ngtcp2_conn_get_active_dcid3(conn, dest);
}

c_fn size_t ngtcp2_conn_get_active_dcid3(const ngtcp2_conn * conn, ngtcp2_cid_token2 * dest) {
  const ngtcp2_pv * pv = conn->pv;
  ngtcp2_cid_token2 * orig = dest;
  const ngtcp2_dcid * dcid;
  size_t len;
  size_t i;
  if (!(conn->flags & 1048576U)) {
    return 0;
  }
  if (dest == ((void *)0)) {
    return conn_get_num_active_dcid(conn);
  }
  ngtcp2_cid_token2_from_dcid(dest, &conn->dcid.current);
  ++dest;
  if (conn->dcid.current.cid.datalen == 0) {
    return 1;
  }
  if (pv) {
    if (pv->dcid.seq != conn->dcid.current.seq) {
      ngtcp2_cid_token2_from_dcid(dest, &pv->dcid);
      ++dest;
    }
    if ((pv->flags & 4U) && pv->fallback_dcid.seq != conn->dcid.current.seq && pv->fallback_dcid.seq != pv->dcid.seq) {
      ngtcp2_cid_token2_from_dcid(dest, &pv->fallback_dcid);
      ++dest;
    }
  }
  len = ngtcp2_ringbuf_len(&conn->dcid.dtr.retired.rb);
  for (i = 0; i < len; ++i) {
    dcid = ngtcp2_ringbuf_get(&conn->dcid.dtr.retired.rb, i);
    ngtcp2_cid_token2_from_dcid(dest, dcid);
    ++dest;
  }
  dest += ngtcp2_dcidtr_get_activated_bound_dcid(&conn->dcid.dtr, dest);
  return (size_t)(dest - orig);
}

c_fn size_t ngtcp2_conn_get_active_dcid4(const ngtcp2_conn * conn, ngtcp2_cid_token3 * dest) {
  if (!dest) {
    return ngtcp2_dcidtr_tracked_active_cid_token_len(&conn->dcid.dtr);
  }
  return ngtcp2_dcidtr_get_tracked_active_cid_token(&conn->dcid.dtr, dest);
}

c_fn void ngtcp2_conn_set_local_addr(ngtcp2_conn * conn, const ngtcp2_addr * addr) {
  ngtcp2_addr * dest = &conn->dcid.current.ps.path.local;
  ((void)(sizeof(((addr->addrlen <= (ngtcp2_socklen)(sizeof((conn->dcid.current.ps.local_addrbuf)))) ? 1 : 0))), __c_stmt_expr({ if (addr->addrlen <= (ngtcp2_socklen)(sizeof((conn->dcid.current.ps.local_addrbuf)))) { } else __assert_fail("addr->addrlen <= (ngtcp2_socklen)sizeof(conn->dcid.current.ps.local_addrbuf)", __FILE__, 14358, __PRETTY_FUNCTION__); }));
  ngtcp2_addr_copy(dest, addr);
}

c_fn void ngtcp2_conn_set_path_user_data(ngtcp2_conn * conn, void * path_user_data)
  requires struct_writable(conn, lean("ngtcp2_conn"));
  modifies conn;
  ensures true;
{
  conn->dcid.current.ps.path.user_data = path_user_data;
}

c_fn const ngtcp2_path * ngtcp2_conn_get_path(ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures struct_valid_out(ret, lean("ngtcp2_path"));
{
  return ngtcp2_conn_get_path2(conn);
}

c_fn const ngtcp2_path * ngtcp2_conn_get_path2(const ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures struct_valid_out(ret, lean("ngtcp2_path"));
{
  return &conn->dcid.current.ps.path;
}

c_fn size_t ngtcp2_conn_get_max_tx_udp_payload_size(ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  return ngtcp2_conn_get_max_tx_udp_payload_size2(conn);
}

c_fn size_t ngtcp2_conn_get_max_tx_udp_payload_size2(const ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  return conn->local.settings.max_tx_udp_payload_size;
}

c_fn size_t ngtcp2_conn_get_path_max_tx_udp_payload_size(ngtcp2_conn * conn) {
  return ngtcp2_conn_get_path_max_tx_udp_payload_size2(conn);
}

c_fn size_t ngtcp2_conn_get_path_max_tx_udp_payload_size2(const ngtcp2_conn * conn) {
  if (conn->local.settings.no_tx_udp_payload_size_shaping) {
    return ngtcp2_conn_get_max_tx_udp_payload_size2(conn);
  }
  return conn->dcid.current.max_udp_payload_size;
}

c_fn static int conn_initiate_migration_precheck(ngtcp2_conn * conn, const ngtcp2_addr * local_addr) {
  if (!(conn->flags & 128U) || conn->remote.transport_params->disable_active_migration || conn->dcid.current.cid.datalen == 0 || (conn->pv && (conn->pv->flags & 16U))) {
    return -204;
  }
  if (ngtcp2_dcidtr_unused_empty(&conn->dcid.dtr)) {
    return -227;
  }
  if (ngtcp2_addr_eq(&conn->dcid.current.ps.path.local, local_addr)) {
    return -201;
  }
  return 0;
}

c_fn int ngtcp2_conn_initiate_immediate_migration(ngtcp2_conn * conn, const ngtcp2_path * path, ngtcp2_tstamp ts) {
  int rv;
  ngtcp2_dcid dcid;
  ngtcp2_pv * pv;
  const ngtcp2_path_history_entry * validated_path;
  ((void)(sizeof(((!conn->server) ? 1 : 0))), __c_stmt_expr({ if (!conn->server) { } else __assert_fail("!conn->server", __FILE__, 14422, __PRETTY_FUNCTION__); }));
  conn_update_timestamp(conn, ts);
  rv = conn_initiate_migration_precheck(conn, &path->local);
  if (rv != 0) {
    return rv;
  }
  ngtcp2_conn_stop_pmtud(conn);
  if (conn->pv) {
    rv = conn_abort_pv(conn, ts);
    if (rv != 0) {
      return rv;
    }
  }
  rv = conn_retire_active_dcid(conn, &conn->dcid.current, ts);
  if (rv != 0) {
    return rv;
  }
  ngtcp2_dcidtr_pop_unused(&conn->dcid.dtr, &dcid);
  ngtcp2_dcid_set_path(&dcid, path);
  if (conn->dcid.current.flags & 1U) {
    ngtcp2_conn_add_path_history(conn, &conn->dcid.current, ts);
  }
  ngtcp2_dcid_copy(&conn->dcid.current, &dcid);
  validated_path = ngtcp2_conn_find_path_history(conn, path, ts);
  if (validated_path) {
    ngtcp2_dcid_apply_validated_path(&conn->dcid.current, validated_path);
  }
  conn_reset_congestion_state(conn, ts);
  conn_reset_ecn_validation_state(conn);
  if (validated_path) {
    if (!conn->local.settings.no_pmtud) {
      rv = conn_start_pmtud(conn);
      if (rv != 0) {
        return rv;
      }
    }
  } else {
    rv = ngtcp2_pv_new(&pv, &dcid, conn_compute_pv_timeout(conn), 0U, &conn->log, conn->mem);
    if (rv != 0) {
      return rv;
    }
    conn->pv = pv;
  }
  rv = conn_call_activate_dcid(conn, &conn->dcid.current);
  if (rv != 0) {
    return rv;
  }
  return conn_call_begin_path_validation(conn, conn->pv);
}

c_fn int ngtcp2_conn_initiate_migration(ngtcp2_conn * conn, const ngtcp2_path * path, ngtcp2_tstamp ts) {
  int rv;
  ngtcp2_dcid dcid;
  ngtcp2_pv * pv;
  ((void)(sizeof(((!conn->server) ? 1 : 0))), __c_stmt_expr({ if (!conn->server) { } else __assert_fail("!conn->server", __FILE__, 14500, __PRETTY_FUNCTION__); }));
  if (ngtcp2_conn_find_path_history(conn, path, ts)) {
    return ngtcp2_conn_initiate_immediate_migration(conn, path, ts);
  }
  conn_update_timestamp(conn, ts);
  rv = conn_initiate_migration_precheck(conn, &path->local);
  if (rv != 0) {
    return rv;
  }
  if (conn->pv) {
    rv = conn_abort_pv(conn, ts);
    if (rv != 0) {
      return rv;
    }
  }
  ngtcp2_dcidtr_pop_unused(&conn->dcid.dtr, &dcid);
  ngtcp2_dcid_set_path(&dcid, path);
  rv = ngtcp2_pv_new(&pv, &dcid, conn_compute_pv_timeout(conn), 0U, &conn->log, conn->mem);
  if (rv != 0) {
    return rv;
  }
  conn->pv = pv;
  rv = conn_call_activate_dcid(conn, &pv->dcid);
  if (rv != 0) {
    return rv;
  }
  return conn_call_begin_path_validation(conn, conn->pv);
}

c_fn uint64_t ngtcp2_conn_get_max_data_left(ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  return ngtcp2_conn_get_max_data_left2(conn);
}

c_fn uint64_t ngtcp2_conn_get_max_data_left2(const ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  return conn->tx.max_offset - conn->tx.offset;
}

c_fn uint64_t ngtcp2_conn_get_max_data_left_write_thresh(const ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  uint64_t n = conn->tx.max_offset - conn->tx.offset;
  if (n <= conn->local.settings.write_stream_data_thresh) {
    return 0;
  }
  return n;
}

c_fn uint64_t ngtcp2_conn_get_max_stream_data_left(ngtcp2_conn * conn, int64_t stream_id) {
  return ngtcp2_conn_get_max_stream_data_left2(conn, stream_id);
}

c_fn uint64_t ngtcp2_conn_get_max_stream_data_left2(const ngtcp2_conn * conn, int64_t stream_id) {
  const ngtcp2_strm * strm = ngtcp2_conn_find_stream(conn, stream_id);
  if (strm == ((void *)0)) {
    return 0;
  }
  return strm->tx.max_offset - strm->tx.offset;
}

c_fn uint64_t ngtcp2_conn_get_streams_bidi_left(ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  return ngtcp2_conn_get_streams_bidi_left2(conn);
}

c_fn uint64_t ngtcp2_conn_get_streams_bidi_left2(const ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  uint64_t n = ngtcp2_ord_stream_id(conn->tx.bidi.next_stream_id);
  return n > conn->tx.bidi.max_streams ? 0 : conn->tx.bidi.max_streams - n + 1;
}

c_fn uint64_t ngtcp2_conn_get_streams_uni_left(ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  return ngtcp2_conn_get_streams_uni_left2(conn);
}

c_fn uint64_t ngtcp2_conn_get_streams_uni_left2(const ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  uint64_t n = ngtcp2_ord_stream_id(conn->tx.uni.next_stream_id);
  return n > conn->tx.uni.max_streams ? 0 : conn->tx.uni.max_streams - n + 1;
}

c_fn uint64_t ngtcp2_conn_get_cwnd_left(ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  return ngtcp2_conn_get_cwnd_left2(conn);
}

c_fn uint64_t ngtcp2_conn_get_cwnd_left2(const ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  uint64_t bytes_in_flight = conn->cstat.bytes_in_flight;
  uint64_t cwnd = conn->cstat.cwnd;
  if (cwnd > bytes_in_flight) {
    return cwnd - bytes_in_flight;
  }
  return 0;
}

c_fn ngtcp2_tstamp ngtcp2_conn_get_idle_expiry(const ngtcp2_conn * conn) {
  ngtcp2_duration trpto;
  ngtcp2_duration idle_timeout;
  if (!conn_is_tls_handshake_completed(conn) || conn->remote.transport_params->max_idle_timeout == 0 || (conn->local.transport_params.max_idle_timeout && conn->local.transport_params.max_idle_timeout < conn->remote.transport_params->max_idle_timeout)) {
    idle_timeout = conn->local.transport_params.max_idle_timeout;
  } else {
    idle_timeout = conn->remote.transport_params->max_idle_timeout;
  }
  if (idle_timeout == 0) {
    return (18446744073709551615UL);
  }
  trpto = 3 * ngtcp2_conn_compute_pto(conn, conn_is_tls_handshake_completed(conn) ? &conn->pktns : conn->hs_pktns);
  idle_timeout = ngtcp2_max_unsigned_long_int((idle_timeout), (trpto));
  if (conn->idle_ts >= (18446744073709551615UL) - idle_timeout) {
    return (18446744073709551615UL);
  }
  return conn->idle_ts + idle_timeout;
}

c_fn ngtcp2_duration ngtcp2_conn_get_pto(ngtcp2_conn * conn) {
  return ngtcp2_conn_get_pto2(conn);
}

c_fn ngtcp2_duration ngtcp2_conn_get_pto2(const ngtcp2_conn * conn) {
  return ngtcp2_conn_compute_pto(conn, conn_is_tls_handshake_completed(conn) ? &conn->pktns : conn->hs_pktns);
}

c_fn void ngtcp2_conn_set_initial_crypto_ctx(ngtcp2_conn * conn, const ngtcp2_crypto_ctx * ctx) {
  ((void)(sizeof(((conn->in_pktns) ? 1 : 0))), __c_stmt_expr({ if (conn->in_pktns) { } else __assert_fail("conn->in_pktns", __FILE__, 14654, __PRETTY_FUNCTION__); }));
  conn->in_pktns->crypto.ctx = *ctx;
}

c_fn const ngtcp2_crypto_ctx * ngtcp2_conn_get_initial_crypto_ctx(ngtcp2_conn * conn) {
  return ngtcp2_conn_get_initial_crypto_ctx2(conn);
}

c_fn const ngtcp2_crypto_ctx * ngtcp2_conn_get_initial_crypto_ctx2(const ngtcp2_conn * conn) {
  ((void)(sizeof(((conn->in_pktns) ? 1 : 0))), __c_stmt_expr({ if (conn->in_pktns) { } else __assert_fail("conn->in_pktns", __FILE__, 14664, __PRETTY_FUNCTION__); }));
  return &conn->in_pktns->crypto.ctx;
}

c_fn void ngtcp2_conn_set_retry_aead(ngtcp2_conn * conn, const ngtcp2_crypto_aead * aead, const ngtcp2_crypto_aead_ctx * aead_ctx) {
  ((void)(sizeof(((!conn->crypto.retry_aead_ctx.native_handle) ? 1 : 0))), __c_stmt_expr({ if (!conn->crypto.retry_aead_ctx.native_handle) { } else __assert_fail("!conn->crypto.retry_aead_ctx.native_handle", __FILE__, 14671, __PRETTY_FUNCTION__); }));
  conn->crypto.retry_aead = *aead;
  conn->crypto.retry_aead_ctx = *aead_ctx;
}

c_fn void ngtcp2_conn_set_crypto_ctx(ngtcp2_conn * conn, const ngtcp2_crypto_ctx * ctx) {
  ((void)(sizeof(((conn->hs_pktns) ? 1 : 0))), __c_stmt_expr({ if (conn->hs_pktns) { } else __assert_fail("conn->hs_pktns", __FILE__, 14679, __PRETTY_FUNCTION__); }));
  conn->hs_pktns->crypto.ctx = *ctx;
  conn->pktns.crypto.ctx = *ctx;
}

c_fn const ngtcp2_crypto_ctx * ngtcp2_conn_get_crypto_ctx(ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures struct_valid_out(ret, lean("ngtcp2_crypto_ctx"));
{
  return ngtcp2_conn_get_crypto_ctx2(conn);
}

c_fn const ngtcp2_crypto_ctx * ngtcp2_conn_get_crypto_ctx2(const ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures struct_valid_out(ret, lean("ngtcp2_crypto_ctx"));
{
  return &conn->pktns.crypto.ctx;
}

c_fn void ngtcp2_conn_set_0rtt_crypto_ctx(ngtcp2_conn * conn, const ngtcp2_crypto_ctx * ctx) {
  conn->early.ctx = *ctx;
}

c_fn const ngtcp2_crypto_ctx * ngtcp2_conn_get_0rtt_crypto_ctx(ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures struct_valid_out(ret, lean("ngtcp2_crypto_ctx"));
{
  return ngtcp2_conn_get_0rtt_crypto_ctx2(conn);
}

c_fn const ngtcp2_crypto_ctx * ngtcp2_conn_get_0rtt_crypto_ctx2(const ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures struct_valid_out(ret, lean("ngtcp2_crypto_ctx"));
{
  return &conn->early.ctx;
}

c_fn void * ngtcp2_conn_get_tls_native_handle(ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures tls_native_handle_post(conn, ret);
{
  return ngtcp2_conn_get_tls_native_handle2(conn);
}

c_fn void * ngtcp2_conn_get_tls_native_handle2(const ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures tls_native_handle_post(conn, ret);
{
  return conn->crypto.tls_native_handle;
}

c_fn void ngtcp2_conn_set_tls_native_handle(ngtcp2_conn * conn, void * tls_native_handle)
  requires struct_writable(conn, lean("ngtcp2_conn"));
  modifies conn;
  ensures true;
{
  conn->crypto.tls_native_handle = tls_native_handle;
}

c_fn const ngtcp2_ccerr * ngtcp2_conn_get_ccerr(ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures struct_valid_out(ret, lean("ngtcp2_ccerr"));
{
  return ngtcp2_conn_get_ccerr2(conn);
}

c_fn const ngtcp2_ccerr * ngtcp2_conn_get_ccerr2(const ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures struct_valid_out(ret, lean("ngtcp2_ccerr"));
{
  return &conn->rx.ccerr;
}

c_fn void ngtcp2_conn_set_tls_error(ngtcp2_conn * conn, int liberr)
  requires struct_writable(conn, lean("ngtcp2_conn"));
  modifies conn;
  ensures true;
{
  conn->crypto.tls_error = liberr;
}

c_fn int ngtcp2_conn_get_tls_error(ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  return ngtcp2_conn_get_tls_error2(conn);
}

c_fn int ngtcp2_conn_get_tls_error2(const ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  return conn->crypto.tls_error;
}

c_fn void ngtcp2_conn_set_tls_alert(ngtcp2_conn * conn, uint8_t alert)
  requires struct_writable(conn, lean("ngtcp2_conn"));
  modifies conn;
  ensures true;
{
  conn->crypto.tls_alert = alert;
}

c_fn uint8_t ngtcp2_conn_get_tls_alert(ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  return ngtcp2_conn_get_tls_alert2(conn);
}

c_fn uint8_t ngtcp2_conn_get_tls_alert2(const ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  return conn->crypto.tls_alert;
}

c_fn int ngtcp2_conn_is_local_stream(ngtcp2_conn * conn, int64_t stream_id)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  return ngtcp2_conn_is_local_stream2(conn, stream_id);
}

c_fn int ngtcp2_conn_is_local_stream2(const ngtcp2_conn * conn, int64_t stream_id)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  return conn_local_stream(conn, stream_id);
}

c_fn int ngtcp2_conn_is_server(ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  return ngtcp2_conn_is_server2(conn);
}

c_fn int ngtcp2_conn_is_server2(const ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  return conn->server;
}

c_fn int ngtcp2_conn_after_retry(ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  return ngtcp2_conn_after_retry2(conn);
}

c_fn int ngtcp2_conn_after_retry2(const ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  return (conn->flags & 16U) != 0;
}

c_fn int ngtcp2_conn_set_stream_user_data(ngtcp2_conn * conn, int64_t stream_id, void * stream_user_data) {
  ngtcp2_strm * strm = ngtcp2_conn_find_stream(conn, stream_id);
  if (strm == ((void *)0)) {
    return -220;
  }
  strm->stream_user_data = stream_user_data;
  return 0;
}

c_fn void * ngtcp2_conn_get_stream_user_data(ngtcp2_conn * conn, int64_t stream_id) {
  return ngtcp2_conn_get_stream_user_data2(conn, stream_id);
}

c_fn void * ngtcp2_conn_get_stream_user_data2(const ngtcp2_conn * conn, int64_t stream_id) {
  const ngtcp2_strm * strm = ngtcp2_conn_find_stream(conn, stream_id);
  if (strm == ((void *)0)) {
    return ((void *)0);
  }
  return strm->stream_user_data;
}

c_fn void ngtcp2_conn_update_pkt_tx_time(ngtcp2_conn * conn, ngtcp2_tstamp ts) {
  ngtcp2_duration wait;
  ngtcp2_duration d;
  conn_update_timestamp(conn, ts);
  if (conn->tx.pacing.pktlen == 0) {
    return;
  }
  wait = (ngtcp2_duration)((conn->tx.pacing.pktlen * conn->cstat.pacing_interval_m) >> 10);
  d = ngtcp2_min_unsigned_long_int((wait / 2), (conn->tx.pacing.compensation));
  wait -= d;
  conn->tx.pacing.compensation -= d;
  conn->tx.pacing.next_ts = ts + wait;
  conn->tx.pacing.pktlen = 0;
}

c_fn size_t ngtcp2_conn_get_send_quantum(ngtcp2_conn * conn) {
  return ngtcp2_conn_get_send_quantum2(conn);
}

c_fn size_t ngtcp2_conn_get_send_quantum2(const ngtcp2_conn * conn) {
  return ngtcp2_max_unsigned_long_int((conn->cstat.send_quantum), (ngtcp2_conn_get_path_max_tx_udp_payload_size2(conn)));
}

c_fn size_t ngtcp2_conn_get_stream_loss_count(ngtcp2_conn * conn, int64_t stream_id) {
  return ngtcp2_conn_get_stream_loss_count2(conn, stream_id);
}

c_fn size_t ngtcp2_conn_get_stream_loss_count2(const ngtcp2_conn * conn, int64_t stream_id) {
  const ngtcp2_strm * strm = ngtcp2_conn_find_stream(conn, stream_id);
  if (strm == ((void *)0)) {
    return 0;
  }
  return strm->tx.loss_count;
}

c_fn void ngtcp2_conn_add_path_history(ngtcp2_conn * conn, const ngtcp2_dcid * dcid, ngtcp2_tstamp ts) {
  ngtcp2_path_history_entry * ent;
  ent = ngtcp2_ringbuf_push_front(&conn->path_history.rb);
  ngtcp2_path_storage_init2(&ent->ps, &dcid->ps.path);
  ent->max_udp_payload_size = dcid->max_udp_payload_size;
  ent->ts = ts;
}

c_fn ngtcp2_ssize ngtcp2_conn_write_aggregate_pkt_versioned(ngtcp2_conn * conn, ngtcp2_path * path, int pkt_info_version, ngtcp2_pkt_info * pi, uint8_t * buf, size_t buflen, size_t * pgsolen, ngtcp2_write_pkt write_pkt, ngtcp2_tstamp ts) {
  ngtcp2_ssize nwrite;
  buflen = ngtcp2_min_unsigned_long_int((buflen), (ngtcp2_conn_get_send_quantum2(conn)));
  nwrite = ngtcp2_conn_write_aggregate_pkt2_versioned(conn, path, pkt_info_version, pi, buf, buflen, pgsolen, write_pkt, 0, ts);
  if (nwrite < 0) {
    return nwrite;
  }
  ngtcp2_conn_update_pkt_tx_time(conn, ts);
  return nwrite;
}

c_fn ngtcp2_ssize ngtcp2_conn_write_aggregate_pkt2_versioned(ngtcp2_conn * conn, ngtcp2_path * path, int pkt_info_version, ngtcp2_pkt_info * pi, uint8_t * buf, size_t buflen, size_t * pgsolen, ngtcp2_write_pkt write_pkt, size_t num_pkts, ngtcp2_tstamp ts) {
  size_t max_udp_payloadlen = ngtcp2_conn_get_max_tx_udp_payload_size2(conn);
  size_t path_max_udp_payloadlen = ngtcp2_conn_get_path_max_tx_udp_payload_size2(conn);
  ngtcp2_ssize nwrite;
  uint8_t * wbuf = buf;
  size_t wbuflen;
  ngtcp2_ecn_state ecn_state;
  int first_pkt;
  ngtcp2_pkt_info pi_discard;
  ngtcp2_path_storage path_discard;
  ngtcp2_path_storage path_start;
  (void)pkt_info_version;
  ((void)(sizeof(((buflen >= path_max_udp_payloadlen) ? 1 : 0))), __c_stmt_expr({ if (buflen >= path_max_udp_payloadlen) { } else __assert_fail("buflen >= path_max_udp_payloadlen", __FILE__, 14896, __PRETTY_FUNCTION__); }));
  if (num_pkts == 0) {
    num_pkts = (18446744073709551615UL);
  }
  ngtcp2_path_storage_init2(&path_start, &conn->dcid.current.ps.path);
  for (; ; ) {
    ecn_state = conn->tx.ecn.state;
    wbuflen = buflen >= max_udp_payloadlen ? max_udp_payloadlen : path_max_udp_payloadlen;
    nwrite = write_pkt(conn, path, pi, wbuf, wbuflen, ts, conn->user_data);
    if (nwrite < 0) {
      break;
    }
    if (nwrite == 0) {
      nwrite = wbuf - buf;
      break;
    }
    first_pkt = buf == wbuf;
    wbuf += nwrite;
    buflen -= (size_t)nwrite;
    .-num_pkts;
    if (first_pkt) {
      ((void)(sizeof(((!(conn->flags & 131072U)) ? 1 : 0))), __c_stmt_expr({ if (!(conn->flags & 131072U)) { } else __assert_fail("!(conn->flags & NGTCP2_CONN_FLAG_AGGREGATE_PKTS)", __FILE__, 14927, __PRETTY_FUNCTION__); }));
      *pgsolen = (size_t)nwrite;
      if ((size_t)nwrite != path_max_udp_payloadlen || buflen < path_max_udp_payloadlen || ecn_state != conn->tx.ecn.state || num_pkts == 0 || (path && !ngtcp2_path_eq(path, &path_start.path)) || !ngtcp2_path_eq(&conn->dcid.current.ps.path, &path_start.path)) {
        nwrite = wbuf - buf;
        break;
      }
      if (path) {
        ngtcp2_path_storage_zero(&path_discard);
        path = &path_discard.path;
      }
      if (pi) {
        pi = &pi_discard;
      }
      conn->flags |= 131072U;
      continue;
    }
    if (buflen < path_max_udp_payloadlen || (size_t)nwrite < *pgsolen || ecn_state != conn->tx.ecn.state || num_pkts == 0) {
      nwrite = wbuf - buf;
      break;
    }
  }
  conn->flags &= ~131072U;
  return nwrite;
}

c_fn ngtcp2_tstamp ngtcp2_conn_get_timestamp(const ngtcp2_conn * conn)
  requires struct_valid(conn, lean("ngtcp2_conn"));
  ensures true;
{
  return conn->log.last_ts;
}

c_fn const ngtcp2_path_history_entry * ngtcp2_conn_find_path_history(const ngtcp2_conn * conn, const ngtcp2_path * path, ngtcp2_tstamp ts) {
  const ngtcp2_ringbuf * rb = &conn->path_history.rb;
  size_t i;
  size_t len = ngtcp2_ringbuf_len(rb);
  ngtcp2_path_history_entry * ent;
  for (i = 0; i < len; ++i) {
    ent = ngtcp2_ringbuf_get(rb, i);
    if (ngtcp2_tstamp_elapsed(ent->ts, 10 * ((ngtcp2_duration)(60ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))))))), ts)) {
      return ((void *)0);
    }
    if (ngtcp2_path_eq(path, &ent->ps.path)) {
      return ent;
    }
  }
  return ((void *)0);
}

c_fn void ngtcp2_path_challenge_entry_init(ngtcp2_path_challenge_entry * pcent, const ngtcp2_path * path, const ngtcp2_path_challenge_data * data) {
  ngtcp2_path_storage_init2(&pcent->ps, path);
  pcent->data = *data;
}

c_fn ngtcp2_ssize ngtcp2_pkt_write_connection_close(uint8_t * dest, size_t destlen, uint32_t version, const ngtcp2_cid * dcid, const ngtcp2_cid * scid, uint64_t error_code, const uint8_t * reason, size_t reasonlen, ngtcp2_encrypt encrypt, const ngtcp2_crypto_aead * aead, const ngtcp2_crypto_aead_ctx * aead_ctx, const uint8_t * iv, ngtcp2_hp_mask hp_mask, const ngtcp2_crypto_cipher * hp, const ngtcp2_crypto_cipher_ctx * hp_ctx) {
  ngtcp2_pkt_hd hd;
  ngtcp2_crypto_km ckm;
  ngtcp2_crypto_cc cc;
  ngtcp2_ppe ppe;
  ngtcp2_frame fr;
  int rv;
  ngtcp2_pkt_hd_init(&hd, 1U, NGTCP2_PKT_INITIAL, dcid, scid, 0, 1, version);
  ngtcp2_vec_init(&ckm.secret, ((void *)0), 0);
  ngtcp2_vec_init(&ckm.iv, iv, 12);
  ckm.aead_ctx = *aead_ctx;
  ckm.pkt_num = 0;
  ckm.flags = 0U;
  cc.aead = *aead;
  cc.hp = *hp;
  cc.ckm = &ckm;
  cc.hp_ctx = *hp_ctx;
  cc.encrypt = encrypt;
  cc.hp_mask = hp_mask;
  ngtcp2_ppe_init(&ppe, dest, destlen, 0, &cc);
  rv = ngtcp2_ppe_encode_hd(&ppe, &hd);
  if (rv != 0) {
    ((void)(sizeof(((-202 == rv) ? 1 : 0))), __c_stmt_expr({ if (-202 == rv) { } else __assert_fail("NGTCP2_ERR_NOBUF == rv", __FILE__, 15039, __PRETTY_FUNCTION__); }));
    return rv;
  }
  fr.connection_close = (ngtcp2_connection_close){ 28U, error_code, 0, reasonlen, (uint8_t *)reason };
  rv = ngtcp2_ppe_encode_frame(&ppe, &fr);
  if (rv != 0) {
    ((void)(sizeof(((-202 == rv) ? 1 : 0))), __c_stmt_expr({ if (-202 == rv) { } else __assert_fail("NGTCP2_ERR_NOBUF == rv", __FILE__, 15052, __PRETTY_FUNCTION__); }));
    return rv;
  }
  return ngtcp2_ppe_final(&ppe, ((void *)0));
}

c_fn int ngtcp2_is_bidi_stream(int64_t stream_id)
  requires true;
  ensures true;
{
  return bidi_stream(stream_id);
}

c_fn uint32_t ngtcp2_select_version(const uint32_t * preferred_versions, size_t preferred_versionslen, const uint32_t * offered_versions, size_t offered_versionslen) {
  size_t i;
  size_t j;
  if (!preferred_versionslen || !offered_versionslen) {
    return 0;
  }
  for (i = 0; i < preferred_versionslen; ++i) {
    ((void)(sizeof(((ngtcp2_is_supported_version(preferred_versions[i])) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_is_supported_version(preferred_versions[i])) { } else __assert_fail("ngtcp2_is_supported_version(preferred_versions[i])", __FILE__, 15072, __PRETTY_FUNCTION__); }));
    for (j = 0; j < offered_versionslen; ++j) {
      if (preferred_versions[i] == offered_versions[j]) {
        return preferred_versions[i];
      }
    }
  }
  return 0;
}

c_tu_end sourceTU

end Ngtcp2.Conn
