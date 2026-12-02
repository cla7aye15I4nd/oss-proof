import C99.DSL
import Ngtcp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Pkt

open C99 Machine

c_spec_lib C99.Spec

c_tu_begin sourceTU "lib/ngtcp2_pkt.c"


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

c_proto void ngtcp2_cid_init(ngtcp2_cid * cid, const uint8_t * data, size_t datalen);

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

c_typedef struct sockaddr_in6 ngtcp2_sockaddr_in6;

c_typedef socklen_t ngtcp2_socklen;

c_union ngtcp2_sockaddr_union {
  ngtcp2_sockaddr sa;
  ngtcp2_sockaddr_in in;
  ngtcp2_sockaddr_in6 in6;
};

c_typedef union ngtcp2_sockaddr_union ngtcp2_sockaddr_union;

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

c_struct ngtcp2_crypto_aead {
  void * native_handle;
  size_t max_overhead;
};

c_typedef struct ngtcp2_crypto_aead ngtcp2_crypto_aead;

c_struct ngtcp2_crypto_aead_ctx {
  void * native_handle;
};

c_typedef struct ngtcp2_crypto_aead_ctx ngtcp2_crypto_aead_ctx;

c_struct ngtcp2_version_cid {
  uint32_t version;
  const uint8_t * dcid;
  size_t dcidlen;
  const uint8_t * scid;
  size_t scidlen;
};

c_typedef struct ngtcp2_version_cid ngtcp2_version_cid;

c_proto int ngtcp2_pkt_decode_version_cid(ngtcp2_version_cid * dest, const uint8_t * data, size_t datalen, size_t short_dcidlen);

c_proto ngtcp2_ssize ngtcp2_pkt_decode_hd_long(ngtcp2_pkt_hd * dest, const uint8_t * pkt, size_t pktlen);

c_proto ngtcp2_ssize ngtcp2_pkt_decode_hd_short(ngtcp2_pkt_hd * dest, const uint8_t * pkt, size_t pktlen, size_t dcidlen);

c_proto ngtcp2_ssize ngtcp2_pkt_write_stateless_reset(uint8_t * dest, size_t destlen, const uint8_t * stateless_reset_token, const uint8_t * rand, size_t randlen);

c_proto ngtcp2_ssize ngtcp2_pkt_write_stateless_reset2(uint8_t * dest, size_t destlen, const ngtcp2_stateless_reset_token * token, const uint8_t * rand, size_t randlen);

c_proto ngtcp2_ssize ngtcp2_pkt_write_version_negotiation(uint8_t * dest, size_t destlen, uint8_t unused_random, const uint8_t * dcid, size_t dcidlen, const uint8_t * scid, size_t scidlen, const uint32_t * sv, size_t nsv);

c_typedef int (*ngtcp2_encrypt)(uint8_t *, const ngtcp2_crypto_aead *, const ngtcp2_crypto_aead_ctx *, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *, size_t);

c_struct ngtcp2_path_challenge_data {
  uint8_t data[8];
};

c_typedef struct ngtcp2_path_challenge_data ngtcp2_path_challenge_data;

c_proto ngtcp2_ssize ngtcp2_pkt_write_retry(uint8_t * dest, size_t destlen, uint32_t version, const ngtcp2_cid * dcid, const ngtcp2_cid * scid, const ngtcp2_cid * odcid, const uint8_t * token, size_t tokenlen, ngtcp2_encrypt encrypt, const ngtcp2_crypto_aead * aead, const ngtcp2_crypto_aead_ctx * aead_ctx);

c_proto int ngtcp2_is_supported_version(uint32_t version);

c_proto int ngtcp2_is_reserved_version(uint32_t version);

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

c_proto ngtcp2_ssize ngtcp2_pkt_encode_hd_long(uint8_t * out, size_t outlen, const ngtcp2_pkt_hd * hd);

c_proto ngtcp2_ssize ngtcp2_pkt_encode_hd_short(uint8_t * out, size_t outlen, const ngtcp2_pkt_hd * hd);

c_struct ngtcp2_frame_decoder {
  union {
    ngtcp2_vec data;
    ngtcp2_ack_range ack_ranges[32];
  } buf;
};

c_typedef struct ngtcp2_frame_decoder ngtcp2_frame_decoder;

c_proto ngtcp2_ssize ngtcp2_frame_decoder_decode(ngtcp2_frame_decoder * frd, ngtcp2_frame * dest, const uint8_t * payload, size_t payloadlen);

c_proto ngtcp2_ssize ngtcp2_pkt_encode_frame(uint8_t * out, size_t outlen, ngtcp2_frame * fr);

c_proto size_t ngtcp2_pkt_decode_version_negotiation(uint32_t * dest, const uint8_t * payload, size_t payloadlen);

c_proto int ngtcp2_pkt_decode_stateless_reset(ngtcp2_pkt_stateless_reset2 * sr, const uint8_t * payload, size_t payloadlen);

c_proto int ngtcp2_pkt_decode_retry(ngtcp2_pkt_retry * dest, const uint8_t * payload, size_t payloadlen);

c_proto ngtcp2_ssize ngtcp2_pkt_decode_stream_frame(ngtcp2_stream * dest, const uint8_t * payload, size_t payloadlen);

c_proto ngtcp2_ssize ngtcp2_pkt_decode_ack_frame(ngtcp2_ack * dest, const uint8_t * payload, size_t payloadlen);

c_proto ngtcp2_ssize ngtcp2_pkt_decode_padding_frame(ngtcp2_padding * dest, const uint8_t * payload, size_t payloadlen);

c_proto ngtcp2_ssize ngtcp2_pkt_decode_reset_stream_frame(ngtcp2_reset_stream * dest, const uint8_t * payload, size_t payloadlen);

c_proto ngtcp2_ssize ngtcp2_pkt_decode_connection_close_frame(ngtcp2_connection_close * dest, const uint8_t * payload, size_t payloadlen);

c_proto ngtcp2_ssize ngtcp2_pkt_decode_max_data_frame(ngtcp2_max_data * dest, const uint8_t * payload, size_t payloadlen);

c_proto ngtcp2_ssize ngtcp2_pkt_decode_max_stream_data_frame(ngtcp2_max_stream_data * dest, const uint8_t * payload, size_t payloadlen);

c_proto ngtcp2_ssize ngtcp2_pkt_decode_max_streams_frame(ngtcp2_max_streams * dest, const uint8_t * payload, size_t payloadlen);

c_proto ngtcp2_ssize ngtcp2_pkt_decode_ping_frame(ngtcp2_ping * dest, const uint8_t * payload, size_t payloadlen);

c_proto ngtcp2_ssize ngtcp2_pkt_decode_data_blocked_frame(ngtcp2_data_blocked * dest, const uint8_t * payload, size_t payloadlen);

c_proto ngtcp2_ssize ngtcp2_pkt_decode_stream_data_blocked_frame(ngtcp2_stream_data_blocked * dest, const uint8_t * payload, size_t payloadlen);

c_proto ngtcp2_ssize ngtcp2_pkt_decode_streams_blocked_frame(ngtcp2_streams_blocked * dest, const uint8_t * payload, size_t payloadlen);

c_proto ngtcp2_ssize ngtcp2_pkt_decode_new_connection_id_frame(ngtcp2_new_connection_id * dest, const uint8_t * payload, size_t payloadlen);

c_proto ngtcp2_ssize ngtcp2_pkt_decode_stop_sending_frame(ngtcp2_stop_sending * dest, const uint8_t * payload, size_t payloadlen);

c_proto ngtcp2_ssize ngtcp2_pkt_decode_path_challenge_frame(ngtcp2_path_challenge * dest, const uint8_t * payload, size_t payloadlen);

c_proto ngtcp2_ssize ngtcp2_pkt_decode_path_response_frame(ngtcp2_path_response * dest, const uint8_t * payload, size_t payloadlen);

c_proto ngtcp2_ssize ngtcp2_pkt_decode_crypto_frame(ngtcp2_stream * dest, const uint8_t * payload, size_t payloadlen);

c_proto ngtcp2_ssize ngtcp2_pkt_decode_new_token_frame(ngtcp2_new_token * dest, const uint8_t * payload, size_t payloadlen);

c_proto ngtcp2_ssize ngtcp2_pkt_decode_retire_connection_id_frame(ngtcp2_retire_connection_id * dest, const uint8_t * payload, size_t payloadlen);

c_proto ngtcp2_ssize ngtcp2_pkt_decode_handshake_done_frame(ngtcp2_handshake_done * dest, const uint8_t * payload, size_t payloadlen);

c_proto ngtcp2_ssize ngtcp2_pkt_decode_datagram_frame(ngtcp2_datagram * dest, const uint8_t * payload, size_t payloadlen);

c_proto ngtcp2_ssize ngtcp2_pkt_encode_stream_frame(uint8_t * out, size_t outlen, ngtcp2_stream * fr);

c_proto ngtcp2_ssize ngtcp2_pkt_encode_ack_frame(uint8_t * out, size_t outlen, const ngtcp2_ack * fr);

c_proto ngtcp2_ssize ngtcp2_pkt_encode_padding_frame(uint8_t * out, size_t outlen, const ngtcp2_padding * fr);

c_proto ngtcp2_ssize ngtcp2_pkt_encode_reset_stream_frame(uint8_t * out, size_t outlen, const ngtcp2_reset_stream * fr);

c_proto ngtcp2_ssize ngtcp2_pkt_encode_connection_close_frame(uint8_t * out, size_t outlen, const ngtcp2_connection_close * fr);

c_proto ngtcp2_ssize ngtcp2_pkt_encode_max_data_frame(uint8_t * out, size_t outlen, const ngtcp2_max_data * fr);

c_proto ngtcp2_ssize ngtcp2_pkt_encode_max_stream_data_frame(uint8_t * out, size_t outlen, const ngtcp2_max_stream_data * fr);

c_proto ngtcp2_ssize ngtcp2_pkt_encode_max_streams_frame(uint8_t * out, size_t outlen, const ngtcp2_max_streams * fr);

c_proto ngtcp2_ssize ngtcp2_pkt_encode_ping_frame(uint8_t * out, size_t outlen, const ngtcp2_ping * fr);

c_proto ngtcp2_ssize ngtcp2_pkt_encode_data_blocked_frame(uint8_t * out, size_t outlen, const ngtcp2_data_blocked * fr);

c_proto ngtcp2_ssize ngtcp2_pkt_encode_stream_data_blocked_frame(uint8_t * out, size_t outlen, const ngtcp2_stream_data_blocked * fr);

c_proto ngtcp2_ssize ngtcp2_pkt_encode_streams_blocked_frame(uint8_t * out, size_t outlen, const ngtcp2_streams_blocked * fr);

c_proto ngtcp2_ssize ngtcp2_pkt_encode_new_connection_id_frame(uint8_t * out, size_t outlen, const ngtcp2_new_connection_id * fr);

c_proto ngtcp2_ssize ngtcp2_pkt_encode_stop_sending_frame(uint8_t * out, size_t outlen, const ngtcp2_stop_sending * fr);

c_proto ngtcp2_ssize ngtcp2_pkt_encode_path_challenge_frame(uint8_t * out, size_t outlen, const ngtcp2_path_challenge * fr);

c_proto ngtcp2_ssize ngtcp2_pkt_encode_path_response_frame(uint8_t * out, size_t outlen, const ngtcp2_path_response * fr);

c_proto ngtcp2_ssize ngtcp2_pkt_encode_crypto_frame(uint8_t * out, size_t outlen, const ngtcp2_stream * fr);

c_proto ngtcp2_ssize ngtcp2_pkt_encode_new_token_frame(uint8_t * out, size_t outlen, const ngtcp2_new_token * fr);

c_proto ngtcp2_ssize ngtcp2_pkt_encode_retire_connection_id_frame(uint8_t * out, size_t outlen, const ngtcp2_retire_connection_id * fr);

c_proto ngtcp2_ssize ngtcp2_pkt_encode_handshake_done_frame(uint8_t * out, size_t outlen, const ngtcp2_handshake_done * fr);

c_proto ngtcp2_ssize ngtcp2_pkt_encode_datagram_frame(uint8_t * out, size_t outlen, const ngtcp2_datagram * fr);

c_proto int64_t ngtcp2_pkt_adjust_pkt_num(int64_t max_pkt_num, int64_t pkt_num, size_t pkt_numlen);

c_proto int ngtcp2_pkt_validate_ack(const ngtcp2_ack * fr, int64_t min_pkt_num);

c_proto size_t ngtcp2_pkt_stream_max_datalen(int64_t stream_id, uint64_t offset, uint64_t len, size_t left);

c_proto size_t ngtcp2_pkt_crypto_max_datalen(uint64_t offset, size_t len, size_t left);

c_proto size_t ngtcp2_pkt_datagram_framelen(size_t len);

c_proto int ngtcp2_pkt_verify_reserved_bits(uint8_t c);

c_proto ngtcp2_ssize ngtcp2_pkt_encode_pseudo_retry(uint8_t * dest, size_t destlen, const ngtcp2_pkt_hd * hd, uint8_t unused, const ngtcp2_cid * odcid, const uint8_t * token, size_t tokenlen);

c_proto int ngtcp2_pkt_verify_retry_tag(uint32_t version, const ngtcp2_pkt_retry * retry, const uint8_t * pkt, size_t pktlen, ngtcp2_encrypt encrypt, const ngtcp2_crypto_aead * aead, const ngtcp2_crypto_aead_ctx * aead_ctx);

c_proto uint8_t ngtcp2_pkt_versioned_type(uint32_t version, uint32_t pkt_type);

c_proto uint8_t ngtcp2_pkt_get_type_long(uint32_t version, uint8_t c);

c_proto size_t ngtcp2_pkt_split_vec_rand(ngtcp2_vec * data, size_t datacnt, uint64_t * offsets, ngtcp2_pcg32 * pcg, size_t max_add);

c_proto size_t ngtcp2_pkt_split_vec_at(ngtcp2_vec * data, size_t datacnt, uint64_t * offsets, size_t at);

c_proto int ngtcp2_pkt_find_server_name(ngtcp2_vec * server_name, const ngtcp2_vec * v);

c_proto size_t ngtcp2_pkt_append_ping_and_padding(ngtcp2_vec * data, size_t datacnt, ngtcp2_pcg32 * pcg, size_t n);

c_proto void ngtcp2_pkt_permutate_vec(ngtcp2_vec * data, size_t datacnt, uint64_t * offsets, ngtcp2_pcg32 * pcg);

c_proto size_t ngtcp2_pkt_remove_vec_partial(ngtcp2_vec * removed_data, ngtcp2_vec * data, size_t datacnt, uint64_t * offsets, ngtcp2_pcg32 * pcg, const ngtcp2_vec * part);

c_proto int ngtcp2_stateless_reset_token_eq(const ngtcp2_stateless_reset_token * a, const ngtcp2_stateless_reset_token * b);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_proto const uint8_t * ngtcp2_get_uint32be(uint32_t * dest, const uint8_t * p);

c_proto const uint8_t * ngtcp2_get_uint24be(uint32_t * dest, const uint8_t * p);

c_proto const uint8_t * ngtcp2_get_uint16be(uint16_t * dest, const uint8_t * p);

c_proto const uint8_t * ngtcp2_get_uvarint(uint64_t * dest, const uint8_t * p);

c_fn static inline const uint8_t * ngtcp2_get_varint(int64_t * dest, const uint8_t * p) {
  uint64_t n;
  p = ngtcp2_get_uvarint(&n, p);
  *dest = (int64_t)n;
  return p;
}

c_proto uint8_t * ngtcp2_put_uint32be(uint8_t * p, uint32_t n);

c_proto uint8_t * ngtcp2_put_uvarint(uint8_t * p, uint64_t n);

c_proto uint8_t * ngtcp2_put_uvarint30(uint8_t * p, uint32_t n);

c_proto uint8_t * ngtcp2_put_pkt_num(uint8_t * p, int64_t pkt_num, size_t len);

c_proto size_t ngtcp2_get_uvarintlen(const uint8_t * p);

c_proto size_t ngtcp2_put_uvarintlen(uint64_t n);

c_proto void * ngtcp2_cpymem(void * dest, const void * src, size_t n);

c_proto const void * ngtcp2_get_bytes(void * dest, const void * src, size_t n);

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

c_proto void * ngtcp2_mem_malloc(const ngtcp2_mem * mem, size_t size);

c_proto void ngtcp2_mem_free(const ngtcp2_mem * mem, void * ptr);

c_proto void ngtcp2_path_storage_init2(ngtcp2_path_storage * ps, const ngtcp2_path * path);

c_proto void ngtcp2_cid_zero(ngtcp2_cid * cid);

c_proto uint64_t ngtcp2_vec_len(const ngtcp2_vec * vec, size_t n);

c_proto void ngtcp2_vec_split_at(ngtcp2_vec * dst, ngtcp2_vec * src, size_t offset);

c_fn static inline uint8_t * ngtcp2_vec_end(const ngtcp2_vec * v) {
  return v->base + v->len;
}

c_fn static inline void ngtcp2_vec_drop(ngtcp2_vec * v, size_t n) {
  v->base += n;
  v->len -= n;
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

c_proto void ngtcp2_buf_trunc(ngtcp2_buf * buf, size_t len);

c_pp "void ngtcp2_unreachable_fail(const char *, int, const char *) __attribute__((noreturn));"
c_proto void ngtcp2_unreachable_fail(const char * file, int line, const char * func);

c_struct ngtcp2_pcg32 {
  uint64_t state;
};

c_proto uint32_t ngtcp2_pcg32_rand_n(ngtcp2_pcg32 * pcg, uint32_t n);

c_fn int ngtcp2_pkt_chain_new(ngtcp2_pkt_chain * * ppc, const ngtcp2_path * path, const ngtcp2_pkt_info * pi, const uint8_t * pkt, size_t pktlen, size_t dgramlen, ngtcp2_tstamp ts, const ngtcp2_mem * mem) {
  *ppc = ngtcp2_mem_malloc(mem, (sizeof(ngtcp2_pkt_chain)) + pktlen);
  if (*ppc == ((void *)0)) {
    return -501;
  }
  ngtcp2_path_storage_init2(&(*ppc)->path, path);
  (*ppc)->pi = *pi;
  (*ppc)->next = ((void *)0);
  (*ppc)->pkt = (uint8_t *)(*ppc) + (sizeof(ngtcp2_pkt_chain));
  (*ppc)->pktlen = pktlen;
  (*ppc)->dgramlen = dgramlen;
  (*ppc)->ts = ts;
  memcpy((*ppc)->pkt, pkt, pktlen);
  return 0;
}

c_fn void ngtcp2_pkt_chain_del(ngtcp2_pkt_chain * pc, const ngtcp2_mem * mem) {
  ngtcp2_mem_free(mem, pc);
}

c_fn int ngtcp2_pkt_decode_version_cid(ngtcp2_version_cid * dest, const uint8_t * data, size_t datalen, size_t short_dcidlen) {
  size_t len;
  uint32_t version;
  size_t dcidlen;
  size_t scidlen;
  int supported_version;
  if (datalen == 0) {
    return -201;
  }
  if (data[0] & 128U) {
    len = 1 + 4 + 1 + 1;
    if (datalen < len) {
      return -201;
    }
    dcidlen = data[5];
    len += dcidlen;
    if (datalen < len) {
      return -201;
    }
    scidlen = data[5 + 1 + dcidlen];
    len += scidlen;
    if (datalen < len) {
      return -201;
    }
    ngtcp2_get_uint32be(&version, &data[1]);
    supported_version = ngtcp2_is_supported_version(version);
    if (supported_version && (dcidlen > 20 || scidlen > 20)) {
      return -201;
    }
    if (version && !supported_version && datalen < 1200) {
      return -201;
    }
    dest->version = version;
    dest->dcid = &data[6];
    dest->dcidlen = dcidlen;
    dest->scid = &data[6 + dcidlen + 1];
    dest->scidlen = scidlen;
    if (!version) {
      return 0;
    }
    if (!supported_version) {
      return -235;
    }
    return 0;
  }
  ((void)(sizeof(((short_dcidlen <= 20) ? 1 : 0))), __c_stmt_expr({ if (short_dcidlen <= 20) { } else __assert_fail("short_dcidlen <= NGTCP2_MAX_CIDLEN", __FILE__, 134, __PRETTY_FUNCTION__); }));
  len = 1 + short_dcidlen;
  if (datalen < len) {
    return -201;
  }
  dest->version = 0;
  dest->dcid = &data[1];
  dest->dcidlen = short_dcidlen;
  dest->scid = ((void *)0);
  dest->scidlen = 0;
  return 0;
}

c_fn void ngtcp2_pkt_hd_init(ngtcp2_pkt_hd * hd, uint8_t flags, uint8_t type, const ngtcp2_cid * dcid, const ngtcp2_cid * scid, int64_t pkt_num, size_t pkt_numlen, uint32_t version) {
  hd->flags = flags;
  hd->type = type;
  if (dcid) {
    hd->dcid = *dcid;
  } else {
    ngtcp2_cid_zero(&hd->dcid);
  }
  if (scid) {
    hd->scid = *scid;
  } else {
    ngtcp2_cid_zero(&hd->scid);
  }
  hd->pkt_num = pkt_num;
  hd->token = ((void *)0);
  hd->tokenlen = 0;
  hd->pkt_numlen = pkt_numlen;
  hd->version = version;
  hd->len = 0;
}

c_fn ngtcp2_ssize ngtcp2_pkt_decode_hd_long(ngtcp2_pkt_hd * dest, const uint8_t * pkt, size_t pktlen) {
  uint8_t type;
  uint32_t version;
  size_t dcil;
  size_t scil;
  const uint8_t * p;
  size_t len = 0;
  size_t ntokenlen = 0;
  const uint8_t * token = ((void *)0);
  size_t tokenlen = 0;
  size_t nlonglen = 0;
  size_t longlen = 0;
  uint64_t vi;
  uint8_t flags = 1U;
  if (pktlen < 5) {
    return -201;
  }
  if (!(pkt[0] & 128U)) {
    return -201;
  }
  ngtcp2_get_uint32be(&version, &pkt[1]);
  if (version == 0) {
    type = NGTCP2_PKT_VERSION_NEGOTIATION;
    flags = 0U;
    len = 5 + 2;
  } else {
    if (!(pkt[0] & 64U)) {
      flags |= 2U;
    }
    type = ngtcp2_pkt_get_type_long(version, pkt[0]);
    switch (type) {
    case 0:
      return -201;
    case NGTCP2_PKT_INITIAL:
      len = 1 + (1 + 4 + 1 + 1 + 1 + 1) - 1;
    break;
    case NGTCP2_PKT_RETRY:
      len = 5 + 2;
    break;
    case NGTCP2_PKT_HANDSHAKE:
    case NGTCP2_PKT_0RTT:
      len = (1 + 4 + 1 + 1 + 1 + 1) - 1;
    break;
    default:
      ngtcp2_unreachable_fail("ngtcp2_pkt.c", 231, __func__);
    }
  }
  if (pktlen < len) {
    return -201;
  }
  p = &pkt[5];
  dcil = *p;
  if (dcil > 20) {
    return -201;
  }
  len += dcil;
  if (pktlen < len) {
    return -201;
  }
  p += 1 + dcil;
  scil = *p;
  if (scil > 20) {
    return -201;
  }
  len += scil;
  if (pktlen < len) {
    return -201;
  }
  p += 1 + scil;
  if (type == NGTCP2_PKT_INITIAL) {
    ntokenlen = ngtcp2_get_uvarintlen(p);
    len += ntokenlen - 1;
    if (pktlen < len) {
      return -201;
    }
    p = ngtcp2_get_uvarint(&vi, p);
    if (pktlen - len < vi) {
      return -201;
    }
    tokenlen = (size_t)vi;
    len += tokenlen;
    if (tokenlen) {
      token = p;
    }
    p += tokenlen;
  }
  switch (type) {
  case NGTCP2_PKT_RETRY:
    break;
  default:
    if (!(flags & 1U)) {
      ((void)(sizeof(((type == NGTCP2_PKT_VERSION_NEGOTIATION) ? 1 : 0))), __c_stmt_expr({ if (type == NGTCP2_PKT_VERSION_NEGOTIATION) { } else __assert_fail("type == NGTCP2_PKT_VERSION_NEGOTIATION", __FILE__, 297, __PRETTY_FUNCTION__); }));
      break;
    }
  nlonglen = ngtcp2_get_uvarintlen(p);
  len += nlonglen - 1;
  if (pktlen < len) {
    return -201;
  }
  ngtcp2_get_uvarint(&vi, p);
  longlen = (size_t)vi;
  }
  dest->flags = flags;
  dest->type = type;
  dest->version = version;
  dest->pkt_num = 0;
  dest->pkt_numlen = 0;
  p = &pkt[6];
  ngtcp2_cid_init(&dest->dcid, p, dcil);
  p += dcil + 1;
  ngtcp2_cid_init(&dest->scid, p, scil);
  p += scil;
  dest->token = token;
  dest->tokenlen = tokenlen;
  p += ntokenlen + tokenlen;
  dest->len = longlen;
  p += nlonglen;
  ((void)(sizeof((((size_t)(p - pkt) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - pkt) == len) { } else __assert_fail("(size_t)(p - pkt) == len", __FILE__, 342, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_decode_hd_short(ngtcp2_pkt_hd * dest, const uint8_t * pkt, size_t pktlen, size_t dcidlen) {
  size_t len = 1 + dcidlen;
  const uint8_t * p = pkt;
  uint8_t flags = 0U;
  ((void)(sizeof(((dcidlen <= 20) ? 1 : 0))), __c_stmt_expr({ if (dcidlen <= 20) { } else __assert_fail("dcidlen <= NGTCP2_MAX_CIDLEN", __FILE__, 353, __PRETTY_FUNCTION__); }));
  if (pktlen < len) {
    return -201;
  }
  if (pkt[0] & 128U) {
    return -201;
  }
  if (!(pkt[0] & 64U)) {
    flags |= 2U;
  }
  p = &pkt[1];
  dest->type = NGTCP2_PKT_1RTT;
  ngtcp2_cid_init(&dest->dcid, p, dcidlen);
  p += dcidlen;
  ngtcp2_cid_zero(&dest->scid);
  dest->flags = flags;
  dest->version = 0;
  dest->len = 0;
  dest->pkt_num = 0;
  dest->pkt_numlen = 0;
  dest->token = ((void *)0);
  dest->tokenlen = 0;
  ((void)(sizeof((((size_t)(p - pkt) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - pkt) == len) { } else __assert_fail("(size_t)(p - pkt) == len", __FILE__, 386, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_encode_hd_long(uint8_t * out, size_t outlen, const ngtcp2_pkt_hd * hd) {
  uint8_t * p;
  size_t len = (1 + 4 + 1 + 1 + 1 + 1) + hd->dcid.datalen + hd->scid.datalen - 2;
  if (hd->type != NGTCP2_PKT_RETRY) {
    len += 4 + hd->pkt_numlen;
  }
  if (hd->type == NGTCP2_PKT_INITIAL) {
    len += ngtcp2_put_uvarintlen(hd->tokenlen) + hd->tokenlen;
  }
  if (outlen < len) {
    return -202;
  }
  p = out;
  *p = (uint8_t)(128U | (uint32_t)(ngtcp2_pkt_versioned_type(hd->version, hd->type) << 4) | (uint32_t)(hd->pkt_numlen - 1));
  if (!(hd->flags & 2U)) {
    *p |= 64U;
  }
  ++p;
  p = ngtcp2_put_uint32be(p, hd->version);
  *p++ = (uint8_t)hd->dcid.datalen;
  if (hd->dcid.datalen) {
    p = ngtcp2_cpymem(p, hd->dcid.data, hd->dcid.datalen);
  }
  *p++ = (uint8_t)hd->scid.datalen;
  if (hd->scid.datalen) {
    p = ngtcp2_cpymem(p, hd->scid.data, hd->scid.datalen);
  }
  if (hd->type == NGTCP2_PKT_INITIAL) {
    p = ngtcp2_put_uvarint(p, hd->tokenlen);
    if (hd->tokenlen) {
      p = ngtcp2_cpymem(p, hd->token, hd->tokenlen);
    }
  }
  if (hd->type != NGTCP2_PKT_RETRY) {
    p = ngtcp2_put_uvarint30(p, (uint32_t)hd->len);
    p = ngtcp2_put_pkt_num(p, hd->pkt_num, hd->pkt_numlen);
  }
  ((void)(sizeof((((size_t)(p - out) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - out) == len) { } else __assert_fail("(size_t)(p - out) == len", __FILE__, 449, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_encode_hd_short(uint8_t * out, size_t outlen, const ngtcp2_pkt_hd * hd) {
  uint8_t * p;
  size_t len = 1 + hd->dcid.datalen + hd->pkt_numlen;
  if (outlen < len) {
    return -202;
  }
  p = out;
  *p = (uint8_t)(hd->pkt_numlen - 1);
  if (!(hd->flags & 2U)) {
    *p |= 64U;
  }
  if (hd->flags & 4U) {
    *p |= 4U;
  }
  ++p;
  if (hd->dcid.datalen) {
    p = ngtcp2_cpymem(p, hd->dcid.data, hd->dcid.datalen);
  }
  p = ngtcp2_put_pkt_num(p, hd->pkt_num, hd->pkt_numlen);
  ((void)(sizeof((((size_t)(p - out) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - out) == len) { } else __assert_fail("(size_t)(p - out) == len", __FILE__, 483, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_frame_decoder_decode(ngtcp2_frame_decoder * frd, ngtcp2_frame * dest, const uint8_t * payload, size_t payloadlen) {
  uint8_t type;
  if (payloadlen == 0) {
    return -217;
  }
  type = payload[0];
  switch (type) {
  case 0U:
    return ngtcp2_pkt_decode_padding_frame(&dest->padding, payload, payloadlen);
  case 4U:
    return ngtcp2_pkt_decode_reset_stream_frame(&dest->reset_stream, payload, payloadlen);
  case 28U:
  case 29U:
    return ngtcp2_pkt_decode_connection_close_frame(&dest->connection_close, payload, payloadlen);
  case 16U:
    return ngtcp2_pkt_decode_max_data_frame(&dest->max_data, payload, payloadlen);
  case 17U:
    return ngtcp2_pkt_decode_max_stream_data_frame(&dest->max_stream_data, payload, payloadlen);
  case 18U:
  case 19U:
    return ngtcp2_pkt_decode_max_streams_frame(&dest->max_streams, payload, payloadlen);
  case 1U:
    return ngtcp2_pkt_decode_ping_frame(&dest->ping, payload, payloadlen);
  case 20U:
    return ngtcp2_pkt_decode_data_blocked_frame(&dest->data_blocked, payload, payloadlen);
  case 21U:
    return ngtcp2_pkt_decode_stream_data_blocked_frame(&dest->stream_data_blocked, payload, payloadlen);
  case 22U:
  case 23U:
    return ngtcp2_pkt_decode_streams_blocked_frame(&dest->streams_blocked, payload, payloadlen);
  case 24U:
    return ngtcp2_pkt_decode_new_connection_id_frame(&dest->new_connection_id, payload, payloadlen);
  case 5U:
    return ngtcp2_pkt_decode_stop_sending_frame(&dest->stop_sending, payload, payloadlen);
  case 2U:
  case 3U:
    dest->ack.ranges = frd->buf.ack_ranges;
  return ngtcp2_pkt_decode_ack_frame(&dest->ack, payload, payloadlen);
  case 26U:
    return ngtcp2_pkt_decode_path_challenge_frame(&dest->path_challenge, payload, payloadlen);
  case 27U:
    return ngtcp2_pkt_decode_path_response_frame(&dest->path_response, payload, payloadlen);
  case 6U:
    dest->stream.data = &frd->buf.data;
  return ngtcp2_pkt_decode_crypto_frame(&dest->stream, payload, payloadlen);
  case 7U:
    return ngtcp2_pkt_decode_new_token_frame(&dest->new_token, payload, payloadlen);
  case 25U:
    return ngtcp2_pkt_decode_retire_connection_id_frame(&dest->retire_connection_id, payload, payloadlen);
  case 30U:
    return ngtcp2_pkt_decode_handshake_done_frame(&dest->handshake_done, payload, payloadlen);
  case 48U:
  case 49U:
    dest->datagram.data = &frd->buf.data;
  return ngtcp2_pkt_decode_datagram_frame(&dest->datagram, payload, payloadlen);
  default:
    if ((type & ~(8U - 1)) == 8U) {
      dest->stream.data = &frd->buf.data;
      return ngtcp2_pkt_decode_stream_frame(&dest->stream, payload, payloadlen);
    }
  return -217;
  }
}

c_fn ngtcp2_ssize ngtcp2_pkt_decode_stream_frame(ngtcp2_stream * dest, const uint8_t * payload, size_t payloadlen) {
  uint8_t type;
  size_t len = 1 + 1;
  const uint8_t * p;
  size_t datalen = 0;
  size_t ndatalen = 0;
  size_t n;
  uint64_t vi;
  if (payloadlen < len) {
    return -217;
  }
  type = payload[0];
  p = payload + 1;
  n = ngtcp2_get_uvarintlen(p);
  len += n - 1;
  if (payloadlen < len) {
    return -217;
  }
  p += n;
  if (type & 4U) {
    ++len;
    if (payloadlen < len) {
      return -217;
    }
    n = ngtcp2_get_uvarintlen(p);
    len += n - 1;
    if (payloadlen < len) {
      return -217;
    }
    p += n;
  }
  if (type & 2U) {
    ++len;
    if (payloadlen < len) {
      return -217;
    }
    ndatalen = ngtcp2_get_uvarintlen(p);
    len += ndatalen - 1;
    if (payloadlen < len) {
      return -217;
    }
    ngtcp2_get_uvarint(&vi, p);
    if (payloadlen - len < vi) {
      return -217;
    }
    datalen = (size_t)vi;
    len += datalen;
  } else {
    len = payloadlen;
  }
  p = payload + 1;
  dest->type = 8U;
  dest->flags = (uint8_t)(type & ~8U);
  dest->fin = (type & 1U) != 0;
  p = ngtcp2_get_varint(&dest->stream_id, p);
  if (type & 4U) {
    p = ngtcp2_get_uvarint(&dest->offset, p);
  } else {
    dest->offset = 0;
  }
  if (type & 2U) {
    p += ndatalen;
  } else {
    datalen = payloadlen - (size_t)(p - payload);
  }
  if (datalen) {
    dest->data[0].len = datalen;
    dest->data[0].base = (uint8_t *)p;
    dest->datacnt = 1;
    p += datalen;
  } else {
    dest->datacnt = 0;
  }
  ((void)(sizeof((((size_t)(p - payload) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - payload) == len) { } else __assert_fail("(size_t)(p - payload) == len", __FILE__, 676, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_decode_ack_frame(ngtcp2_ack * dest, const uint8_t * payload, size_t payloadlen) {
  size_t rangecnt;
  size_t max_rangecnt;
  size_t nrangecnt;
  size_t len = 1 + 1 + 1 + 1 + 1;
  const uint8_t * p;
  size_t i;
  size_t j;
  ngtcp2_ack_range * range;
  size_t n;
  uint8_t type;
  uint64_t vi;
  if (payloadlen < len) {
    return -217;
  }
  type = payload[0];
  p = payload + 1;
  n = ngtcp2_get_uvarintlen(p);
  len += n - 1;
  if (payloadlen < len) {
    return -217;
  }
  p += n;
  n = ngtcp2_get_uvarintlen(p);
  len += n - 1;
  if (payloadlen < len) {
    return -217;
  }
  p += n;
  nrangecnt = ngtcp2_get_uvarintlen(p);
  len += nrangecnt - 1;
  if (payloadlen < len) {
    return -217;
  }
  p = ngtcp2_get_uvarint(&vi, p);
  if (vi > (18446744073709551615UL) / (1 + 1) || payloadlen - len < vi * (1 + 1)) {
    return -217;
  }
  rangecnt = (size_t)vi;
  len += rangecnt * (1 + 1);
  n = ngtcp2_get_uvarintlen(p);
  len += n - 1;
  if (payloadlen < len) {
    return -217;
  }
  p += n;
  for (i = 0; i < rangecnt; ++i) {
    for (j = 0; j < 2; ++j) {
      n = ngtcp2_get_uvarintlen(p);
      len += n - 1;
      if (payloadlen < len) {
        return -217;
      }
      p += n;
    }
  }
  if (type == 3U) {
    len += 3;
    if (payloadlen < len) {
      return -217;
    }
    for (i = 0; i < 3; ++i) {
      n = ngtcp2_get_uvarintlen(p);
      len += n - 1;
      if (payloadlen < len) {
        return -217;
      }
      p += n;
    }
  }
  max_rangecnt = ngtcp2_min_unsigned_long_int((32), (rangecnt));
  p = payload + 1;
  dest->type = type;
  p = ngtcp2_get_varint(&dest->largest_ack, p);
  p = ngtcp2_get_uvarint(&dest->ack_delay, p);
  dest->ack_delay_unscaled = 0;
  dest->rangecnt = max_rangecnt;
  p += nrangecnt;
  p = ngtcp2_get_uvarint(&dest->first_ack_range, p);
  for (i = 0; i < max_rangecnt; ++i) {
    range = &dest->ranges[i];
    p = ngtcp2_get_uvarint(&range->gap, p);
    p = ngtcp2_get_uvarint(&range->len, p);
  }
  for (; i < rangecnt; ++i) {
    p += ngtcp2_get_uvarintlen(p);
    p += ngtcp2_get_uvarintlen(p);
  }
  if (type == 3U) {
    p = ngtcp2_get_uvarint(&dest->ecn.ect0, p);
    p = ngtcp2_get_uvarint(&dest->ecn.ect1, p);
    p = ngtcp2_get_uvarint(&dest->ecn.ce, p);
  }
  ((void)(sizeof((((size_t)(p - payload) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - payload) == len) { } else __assert_fail("(size_t)(p - payload) == len", __FILE__, 811, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_decode_padding_frame(ngtcp2_padding * dest, const uint8_t * payload, size_t payloadlen) {
  const uint8_t * p;
  const uint8_t * ep;
  ((void)(sizeof(((payloadlen > 0) ? 1 : 0))), __c_stmt_expr({ if (payloadlen > 0) { } else __assert_fail("payloadlen > 0", __FILE__, 821, __PRETTY_FUNCTION__); }));
  p = payload + 1;
  ep = payload + payloadlen;
  for (; p != ep && *p == 0U; ++p)
    ;
  dest->type = 0U;
  dest->len = (size_t)(p - payload);
  return (ngtcp2_ssize)dest->len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_decode_reset_stream_frame(ngtcp2_reset_stream * dest, const uint8_t * payload, size_t payloadlen) {
  size_t len = 1 + 1 + 1 + 1;
  const uint8_t * p;
  size_t n;
  if (payloadlen < len) {
    return -217;
  }
  p = payload + 1;
  n = ngtcp2_get_uvarintlen(p);
  len += n - 1;
  if (payloadlen < len) {
    return -217;
  }
  p += n;
  n = ngtcp2_get_uvarintlen(p);
  len += n - 1;
  if (payloadlen < len) {
    return -217;
  }
  p += n;
  n = ngtcp2_get_uvarintlen(p);
  len += n - 1;
  if (payloadlen < len) {
    return -217;
  }
  p = payload + 1;
  dest->type = 4U;
  p = ngtcp2_get_varint(&dest->stream_id, p);
  p = ngtcp2_get_uvarint(&dest->app_error_code, p);
  p = ngtcp2_get_uvarint(&dest->final_size, p);
  ((void)(sizeof((((size_t)(p - payload) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - payload) == len) { } else __assert_fail("(size_t)(p - payload) == len", __FILE__, 878, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_decode_connection_close_frame(ngtcp2_connection_close * dest, const uint8_t * payload, size_t payloadlen) {
  size_t len = 1 + 1 + 1;
  const uint8_t * p;
  size_t reasonlen;
  size_t nreasonlen;
  size_t n;
  uint8_t type;
  uint64_t vi;
  if (payloadlen < len) {
    return -217;
  }
  type = payload[0];
  p = payload + 1;
  n = ngtcp2_get_uvarintlen(p);
  len += n - 1;
  if (payloadlen < len) {
    return -217;
  }
  p += n;
  if (type == 28U) {
    ++len;
    n = ngtcp2_get_uvarintlen(p);
    len += n - 1;
    if (payloadlen < len) {
      return -217;
    }
    p += n;
  }
  nreasonlen = ngtcp2_get_uvarintlen(p);
  len += nreasonlen - 1;
  if (payloadlen < len) {
    return -217;
  }
  ngtcp2_get_uvarint(&vi, p);
  if (payloadlen - len < vi) {
    return -217;
  }
  reasonlen = (size_t)vi;
  len += reasonlen;
  p = payload + 1;
  dest->type = type;
  p = ngtcp2_get_uvarint(&dest->error_code, p);
  if (type == 28U) {
    p = ngtcp2_get_uvarint(&dest->frame_type, p);
  } else {
    dest->frame_type = 0;
  }
  dest->reasonlen = reasonlen;
  p += nreasonlen;
  if (reasonlen == 0) {
    dest->reason = ((void *)0);
  } else {
    dest->reason = (uint8_t *)p;
    p += reasonlen;
  }
  ((void)(sizeof((((size_t)(p - payload) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - payload) == len) { } else __assert_fail("(size_t)(p - payload) == len", __FILE__, 959, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_decode_max_data_frame(ngtcp2_max_data * dest, const uint8_t * payload, size_t payloadlen) {
  size_t len = 1 + 1;
  const uint8_t * p;
  size_t n;
  if (payloadlen < len) {
    return -217;
  }
  p = payload + 1;
  n = ngtcp2_get_uvarintlen(p);
  len += n - 1;
  if (payloadlen < len) {
    return -217;
  }
  dest->type = 16U;
  p = ngtcp2_get_uvarint(&dest->max_data, p);
  ((void)(sizeof((((size_t)(p - payload) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - payload) == len) { } else __assert_fail("(size_t)(p - payload) == len", __FILE__, 987, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_decode_max_stream_data_frame(ngtcp2_max_stream_data * dest, const uint8_t * payload, size_t payloadlen) {
  size_t len = 1 + 1 + 1;
  const uint8_t * p;
  size_t n;
  if (payloadlen < len) {
    return -217;
  }
  p = payload + 1;
  n = ngtcp2_get_uvarintlen(p);
  len += n - 1;
  if (payloadlen < len) {
    return -217;
  }
  p += n;
  n = ngtcp2_get_uvarintlen(p);
  len += n - 1;
  if (payloadlen < len) {
    return -217;
  }
  p = payload + 1;
  dest->type = 17U;
  p = ngtcp2_get_varint(&dest->stream_id, p);
  p = ngtcp2_get_uvarint(&dest->max_stream_data, p);
  ((void)(sizeof((((size_t)(p - payload) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - payload) == len) { } else __assert_fail("(size_t)(p - payload) == len", __FILE__, 1026, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_decode_max_streams_frame(ngtcp2_max_streams * dest, const uint8_t * payload, size_t payloadlen) {
  size_t len = 1 + 1;
  const uint8_t * p;
  size_t n;
  if (payloadlen < len) {
    return -217;
  }
  p = payload + 1;
  n = ngtcp2_get_uvarintlen(p);
  len += n - 1;
  if (payloadlen < len) {
    return -217;
  }
  dest->type = payload[0];
  p = ngtcp2_get_uvarint(&dest->max_streams, p);
  ((void)(sizeof((((size_t)(p - payload) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - payload) == len) { } else __assert_fail("(size_t)(p - payload) == len", __FILE__, 1054, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_decode_ping_frame(ngtcp2_ping * dest, const uint8_t * payload, size_t payloadlen) {
  (void)payload;
  (void)payloadlen;
  ((void)(sizeof(((payloadlen > 0) ? 1 : 0))), __c_stmt_expr({ if (payloadlen > 0) { } else __assert_fail("payloadlen > 0", __FILE__, 1065, __PRETTY_FUNCTION__); }));
  dest->type = 1U;
  return 1;
}

c_fn ngtcp2_ssize ngtcp2_pkt_decode_data_blocked_frame(ngtcp2_data_blocked * dest, const uint8_t * payload, size_t payloadlen) {
  size_t len = 1 + 1;
  const uint8_t * p;
  size_t n;
  if (payloadlen < len) {
    return -217;
  }
  p = payload + 1;
  n = ngtcp2_get_uvarintlen(p);
  len += n - 1;
  if (payloadlen < len) {
    return -217;
  }
  dest->type = 20U;
  p = ngtcp2_get_uvarint(&dest->max_data, p);
  ((void)(sizeof((((size_t)(p - payload) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - payload) == len) { } else __assert_fail("(size_t)(p - payload) == len", __FILE__, 1094, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_decode_stream_data_blocked_frame(ngtcp2_stream_data_blocked * dest, const uint8_t * payload, size_t payloadlen) {
  size_t len = 1 + 1 + 1;
  const uint8_t * p;
  size_t n;
  if (payloadlen < len) {
    return -217;
  }
  p = payload + 1;
  n = ngtcp2_get_uvarintlen(p);
  len += n - 1;
  if (payloadlen < len) {
    return -217;
  }
  p += n;
  n = ngtcp2_get_uvarintlen(p);
  len += n - 1;
  if (payloadlen < len) {
    return -217;
  }
  p = payload + 1;
  dest->type = 21U;
  p = ngtcp2_get_varint(&dest->stream_id, p);
  p = ngtcp2_get_uvarint(&dest->max_stream_data, p);
  ((void)(sizeof((((size_t)(p - payload) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - payload) == len) { } else __assert_fail("(size_t)(p - payload) == len", __FILE__, 1133, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_decode_streams_blocked_frame(ngtcp2_streams_blocked * dest, const uint8_t * payload, size_t payloadlen) {
  size_t len = 1 + 1;
  const uint8_t * p;
  size_t n;
  if (payloadlen < len) {
    return -217;
  }
  p = payload + 1;
  n = ngtcp2_get_uvarintlen(p);
  len += n - 1;
  if (payloadlen < len) {
    return -217;
  }
  dest->type = payload[0];
  p = ngtcp2_get_uvarint(&dest->max_streams, p);
  ((void)(sizeof((((size_t)(p - payload) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - payload) == len) { } else __assert_fail("(size_t)(p - payload) == len", __FILE__, 1160, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_decode_new_connection_id_frame(ngtcp2_new_connection_id * dest, const uint8_t * payload, size_t payloadlen) {
  size_t len = 1 + 1 + 1 + 1 + 16;
  const uint8_t * p;
  size_t n;
  size_t cil;
  if (payloadlen < len) {
    return -217;
  }
  p = payload + 1;
  n = ngtcp2_get_uvarintlen(p);
  len += n - 1;
  if (payloadlen < len) {
    return -217;
  }
  p += n;
  n = ngtcp2_get_uvarintlen(p);
  len += n - 1;
  if (payloadlen < len) {
    return -217;
  }
  p += n;
  cil = *p;
  if (cil < 1 || cil > 20) {
    return -217;
  }
  len += cil;
  if (payloadlen < len) {
    return -217;
  }
  p = payload + 1;
  dest->type = 24U;
  p = ngtcp2_get_uvarint(&dest->seq, p);
  p = ngtcp2_get_uvarint(&dest->retire_prior_to, p);
  ++p;
  ngtcp2_cid_init(&dest->cid, p, cil);
  p += cil;
  p = ngtcp2_get_bytes(dest->token.data, p, (sizeof((dest->token.data))));
  ((void)(sizeof((((size_t)(p - payload) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - payload) == len) { } else __assert_fail("(size_t)(p - payload) == len", __FILE__, 1216, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_decode_stop_sending_frame(ngtcp2_stop_sending * dest, const uint8_t * payload, size_t payloadlen) {
  size_t len = 1 + 1 + 1;
  const uint8_t * p;
  size_t n;
  if (payloadlen < len) {
    return -217;
  }
  p = payload + 1;
  n = ngtcp2_get_uvarintlen(p);
  len += n - 1;
  if (payloadlen < len) {
    return -217;
  }
  p += n;
  n = ngtcp2_get_uvarintlen(p);
  len += n - 1;
  if (payloadlen < len) {
    return -217;
  }
  p = payload + 1;
  dest->type = 5U;
  p = ngtcp2_get_varint(&dest->stream_id, p);
  p = ngtcp2_get_uvarint(&dest->app_error_code, p);
  ((void)(sizeof((((size_t)(p - payload) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - payload) == len) { } else __assert_fail("(size_t)(p - payload) == len", __FILE__, 1255, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_decode_path_challenge_frame(ngtcp2_path_challenge * dest, const uint8_t * payload, size_t payloadlen) {
  size_t len = 1 + 8;
  const uint8_t * p;
  if (payloadlen < len) {
    return -217;
  }
  p = payload + 1;
  dest->type = 26U;
  ngtcp2_cpymem(dest->data.data, p, (sizeof((dest->data.data))));
  p += (sizeof((dest->data)));
  ((void)(sizeof((((size_t)(p - payload) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - payload) == len) { } else __assert_fail("(size_t)(p - payload) == len", __FILE__, 1276, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_decode_path_response_frame(ngtcp2_path_response * dest, const uint8_t * payload, size_t payloadlen) {
  size_t len = 1 + 8;
  const uint8_t * p;
  if (payloadlen < len) {
    return -217;
  }
  p = payload + 1;
  dest->type = 27U;
  ngtcp2_cpymem(dest->data.data, p, (sizeof((dest->data.data))));
  p += (sizeof((dest->data)));
  ((void)(sizeof((((size_t)(p - payload) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - payload) == len) { } else __assert_fail("(size_t)(p - payload) == len", __FILE__, 1297, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_decode_crypto_frame(ngtcp2_stream * dest, const uint8_t * payload, size_t payloadlen) {
  size_t len = 1 + 1 + 1;
  const uint8_t * p;
  size_t datalen;
  size_t ndatalen;
  size_t n;
  uint64_t vi;
  if (payloadlen < len) {
    return -217;
  }
  p = payload + 1;
  n = ngtcp2_get_uvarintlen(p);
  len += n - 1;
  if (payloadlen < len) {
    return -217;
  }
  p += n;
  ndatalen = ngtcp2_get_uvarintlen(p);
  len += ndatalen - 1;
  if (payloadlen < len) {
    return -217;
  }
  ngtcp2_get_uvarint(&vi, p);
  if (payloadlen - len < vi) {
    return -217;
  }
  datalen = (size_t)vi;
  len += datalen;
  p = payload + 1;
  dest->type = 6U;
  dest->flags = 0;
  dest->fin = 0;
  dest->stream_id = 0;
  p = ngtcp2_get_uvarint(&dest->offset, p);
  dest->data[0].len = datalen;
  p += ndatalen;
  if (dest->data[0].len) {
    dest->data[0].base = (uint8_t *)p;
    p += dest->data[0].len;
    dest->datacnt = 1;
  } else {
    dest->data[0].base = ((void *)0);
    dest->datacnt = 0;
  }
  ((void)(sizeof((((size_t)(p - payload) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - payload) == len) { } else __assert_fail("(size_t)(p - payload) == len", __FILE__, 1361, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_decode_new_token_frame(ngtcp2_new_token * dest, const uint8_t * payload, size_t payloadlen) {
  size_t len = 1 + 1;
  const uint8_t * p;
  size_t n;
  size_t datalen;
  uint64_t vi;
  if (payloadlen < len) {
    return -217;
  }
  p = payload + 1;
  n = ngtcp2_get_uvarintlen(p);
  len += n - 1;
  if (payloadlen < len) {
    return -217;
  }
  p = ngtcp2_get_uvarint(&vi, p);
  if (payloadlen - len < vi) {
    return -217;
  }
  datalen = (size_t)vi;
  len += datalen;
  dest->type = 7U;
  dest->tokenlen = datalen;
  dest->token = (uint8_t *)p;
  p += dest->tokenlen;
  ((void)(sizeof((((size_t)(p - payload) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - payload) == len) { } else __assert_fail("(size_t)(p - payload) == len", __FILE__, 1401, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_decode_retire_connection_id_frame(ngtcp2_retire_connection_id * dest, const uint8_t * payload, size_t payloadlen) {
  size_t len = 1 + 1;
  const uint8_t * p;
  size_t n;
  if (payloadlen < len) {
    return -217;
  }
  p = payload + 1;
  n = ngtcp2_get_uvarintlen(p);
  len += n - 1;
  if (payloadlen < len) {
    return -217;
  }
  dest->type = 25U;
  p = ngtcp2_get_uvarint(&dest->seq, p);
  ((void)(sizeof((((size_t)(p - payload) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - payload) == len) { } else __assert_fail("(size_t)(p - payload) == len", __FILE__, 1430, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_decode_handshake_done_frame(ngtcp2_handshake_done * dest, const uint8_t * payload, size_t payloadlen) {
  (void)payload;
  (void)payloadlen;
  ((void)(sizeof(((payloadlen > 0) ? 1 : 0))), __c_stmt_expr({ if (payloadlen > 0) { } else __assert_fail("payloadlen > 0", __FILE__, 1441, __PRETTY_FUNCTION__); }));
  dest->type = 30U;
  return 1;
}

c_fn ngtcp2_ssize ngtcp2_pkt_decode_datagram_frame(ngtcp2_datagram * dest, const uint8_t * payload, size_t payloadlen) {
  size_t len = 1;
  const uint8_t * p;
  uint8_t type;
  size_t datalen;
  size_t n;
  uint64_t vi;
  ((void)(sizeof(((payloadlen > 0) ? 1 : 0))), __c_stmt_expr({ if (payloadlen > 0) { } else __assert_fail("payloadlen > 0", __FILE__, 1457, __PRETTY_FUNCTION__); }));
  type = payload[0];
  p = payload + 1;
  switch (type) {
  case 48U:
    datalen = payloadlen - 1;
  len = payloadlen;
  break;
  case 49U:
    ++len;
  if (payloadlen < len) {
    return -217;
  }
  n = ngtcp2_get_uvarintlen(p);
  len += n - 1;
  if (payloadlen < len) {
    return -217;
  }
  p = ngtcp2_get_uvarint(&vi, p);
  if (payloadlen - len < vi) {
    return -217;
  }
  datalen = (size_t)vi;
  len += datalen;
  break;
  default:
    ngtcp2_unreachable_fail("ngtcp2_pkt.c", 1491, __func__);
  }
  dest->type = type;
  if (datalen) {
    dest->data[0].len = datalen;
    dest->data[0].base = (uint8_t *)p;
    dest->datacnt = 1;
    p += datalen;
  } else {
    dest->datacnt = 0;
  }
  ((void)(sizeof((((size_t)(p - payload) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - payload) == len) { } else __assert_fail("(size_t)(p - payload) == len", __FILE__, 1505, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_encode_frame(uint8_t * out, size_t outlen, ngtcp2_frame * fr) {
  switch (fr->hd.type) {
  case 8U:
    return ngtcp2_pkt_encode_stream_frame(out, outlen, &fr->stream);
  case 2U:
  case 3U:
    return ngtcp2_pkt_encode_ack_frame(out, outlen, &fr->ack);
  case 0U:
    return ngtcp2_pkt_encode_padding_frame(out, outlen, &fr->padding);
  case 4U:
    return ngtcp2_pkt_encode_reset_stream_frame(out, outlen, &fr->reset_stream);
  case 28U:
  case 29U:
    return ngtcp2_pkt_encode_connection_close_frame(out, outlen, &fr->connection_close);
  case 16U:
    return ngtcp2_pkt_encode_max_data_frame(out, outlen, &fr->max_data);
  case 17U:
    return ngtcp2_pkt_encode_max_stream_data_frame(out, outlen, &fr->max_stream_data);
  case 18U:
  case 19U:
    return ngtcp2_pkt_encode_max_streams_frame(out, outlen, &fr->max_streams);
  case 1U:
    return ngtcp2_pkt_encode_ping_frame(out, outlen, &fr->ping);
  case 20U:
    return ngtcp2_pkt_encode_data_blocked_frame(out, outlen, &fr->data_blocked);
  case 21U:
    return ngtcp2_pkt_encode_stream_data_blocked_frame(out, outlen, &fr->stream_data_blocked);
  case 22U:
  case 23U:
    return ngtcp2_pkt_encode_streams_blocked_frame(out, outlen, &fr->streams_blocked);
  case 24U:
    return ngtcp2_pkt_encode_new_connection_id_frame(out, outlen, &fr->new_connection_id);
  case 5U:
    return ngtcp2_pkt_encode_stop_sending_frame(out, outlen, &fr->stop_sending);
  case 26U:
    return ngtcp2_pkt_encode_path_challenge_frame(out, outlen, &fr->path_challenge);
  case 27U:
    return ngtcp2_pkt_encode_path_response_frame(out, outlen, &fr->path_response);
  case 6U:
    return ngtcp2_pkt_encode_crypto_frame(out, outlen, &fr->stream);
  case 7U:
    return ngtcp2_pkt_encode_new_token_frame(out, outlen, &fr->new_token);
  case 25U:
    return ngtcp2_pkt_encode_retire_connection_id_frame(out, outlen, &fr->retire_connection_id);
  case 30U:
    return ngtcp2_pkt_encode_handshake_done_frame(out, outlen, &fr->handshake_done);
  case 48U:
  case 49U:
    return ngtcp2_pkt_encode_datagram_frame(out, outlen, &fr->datagram);
  default:
    return -201;
  }
}

c_fn ngtcp2_ssize ngtcp2_pkt_encode_stream_frame(uint8_t * out, size_t outlen, ngtcp2_stream * fr) {
  size_t len = 1;
  uint8_t flags = 2U;
  uint8_t * p;
  size_t i;
  size_t datalen = 0;
  if (fr->fin) {
    flags |= 1U;
  }
  if (fr->offset) {
    flags |= 4U;
    len += ngtcp2_put_uvarintlen(fr->offset);
  }
  len += ngtcp2_put_uvarintlen((uint64_t)fr->stream_id);
  for (i = 0; i < fr->datacnt; ++i) {
    datalen += fr->data[i].len;
  }
  len += ngtcp2_put_uvarintlen(datalen);
  len += datalen;
  if (outlen < len) {
    return -202;
  }
  p = out;
  *p++ = flags | 8U;
  fr->flags = flags;
  p = ngtcp2_put_uvarint(p, (uint64_t)fr->stream_id);
  if (fr->offset) {
    p = ngtcp2_put_uvarint(p, fr->offset);
  }
  p = ngtcp2_put_uvarint(p, datalen);
  for (i = 0; i < fr->datacnt; ++i) {
    ((void)(sizeof(((fr->data[i].len) ? 1 : 0))), __c_stmt_expr({ if (fr->data[i].len) { } else __assert_fail("fr->data[i].len", __FILE__, 1619, __PRETTY_FUNCTION__); }));
    ((void)(sizeof(((fr->data[i].base) ? 1 : 0))), __c_stmt_expr({ if (fr->data[i].base) { } else __assert_fail("fr->data[i].base", __FILE__, 1620, __PRETTY_FUNCTION__); }));
    p = ngtcp2_cpymem(p, fr->data[i].base, fr->data[i].len);
  }
  ((void)(sizeof((((size_t)(p - out) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - out) == len) { } else __assert_fail("(size_t)(p - out) == len", __FILE__, 1624, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_encode_ack_frame(uint8_t * out, size_t outlen, const ngtcp2_ack * fr) {
  size_t len = 1 + ngtcp2_put_uvarintlen((uint64_t)fr->largest_ack) + ngtcp2_put_uvarintlen(fr->ack_delay) + ngtcp2_put_uvarintlen(fr->rangecnt) + ngtcp2_put_uvarintlen(fr->first_ack_range);
  uint8_t * p;
  size_t i;
  const ngtcp2_ack_range * range;
  for (i = 0; i < fr->rangecnt; ++i) {
    range = &fr->ranges[i];
    len += ngtcp2_put_uvarintlen(range->gap);
    len += ngtcp2_put_uvarintlen(range->len);
  }
  if (fr->type == 3U) {
    len += ngtcp2_put_uvarintlen(fr->ecn.ect0) + ngtcp2_put_uvarintlen(fr->ecn.ect1) + ngtcp2_put_uvarintlen(fr->ecn.ce);
  }
  if (outlen < len) {
    return -202;
  }
  p = out;
  *p++ = (uint8_t)fr->type;
  p = ngtcp2_put_uvarint(p, (uint64_t)fr->largest_ack);
  p = ngtcp2_put_uvarint(p, fr->ack_delay);
  p = ngtcp2_put_uvarint(p, fr->rangecnt);
  p = ngtcp2_put_uvarint(p, fr->first_ack_range);
  for (i = 0; i < fr->rangecnt; ++i) {
    range = &fr->ranges[i];
    p = ngtcp2_put_uvarint(p, range->gap);
    p = ngtcp2_put_uvarint(p, range->len);
  }
  if (fr->type == 3U) {
    p = ngtcp2_put_uvarint(p, fr->ecn.ect0);
    p = ngtcp2_put_uvarint(p, fr->ecn.ect1);
    p = ngtcp2_put_uvarint(p, fr->ecn.ce);
  }
  ((void)(sizeof((((size_t)(p - out) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - out) == len) { } else __assert_fail("(size_t)(p - out) == len", __FILE__, 1675, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_encode_padding_frame(uint8_t * out, size_t outlen, const ngtcp2_padding * fr) {
  if (outlen < fr->len) {
    return -202;
  }
  memset(out, 0, fr->len);
  return (ngtcp2_ssize)fr->len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_encode_reset_stream_frame(uint8_t * out, size_t outlen, const ngtcp2_reset_stream * fr) {
  size_t len = 1 + ngtcp2_put_uvarintlen((uint64_t)fr->stream_id) + ngtcp2_put_uvarintlen(fr->app_error_code) + ngtcp2_put_uvarintlen(fr->final_size);
  uint8_t * p;
  if (outlen < len) {
    return -202;
  }
  p = out;
  *p++ = 4U;
  p = ngtcp2_put_uvarint(p, (uint64_t)fr->stream_id);
  p = ngtcp2_put_uvarint(p, fr->app_error_code);
  p = ngtcp2_put_uvarint(p, fr->final_size);
  ((void)(sizeof((((size_t)(p - out) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - out) == len) { } else __assert_fail("(size_t)(p - out) == len", __FILE__, 1710, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_encode_connection_close_frame(uint8_t * out, size_t outlen, const ngtcp2_connection_close * fr) {
  size_t len = 1 + ngtcp2_put_uvarintlen(fr->error_code) + (fr->type == 28U ? ngtcp2_put_uvarintlen(fr->frame_type) : 0) + ngtcp2_put_uvarintlen(fr->reasonlen) + fr->reasonlen;
  uint8_t * p;
  if (outlen < len) {
    return -202;
  }
  p = out;
  *p++ = (uint8_t)fr->type;
  p = ngtcp2_put_uvarint(p, fr->error_code);
  if (fr->type == 28U) {
    p = ngtcp2_put_uvarint(p, fr->frame_type);
  }
  p = ngtcp2_put_uvarint(p, fr->reasonlen);
  if (fr->reasonlen) {
    p = ngtcp2_cpymem(p, fr->reason, fr->reasonlen);
  }
  ((void)(sizeof((((size_t)(p - out) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - out) == len) { } else __assert_fail("(size_t)(p - out) == len", __FILE__, 1744, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_encode_max_data_frame(uint8_t * out, size_t outlen, const ngtcp2_max_data * fr) {
  size_t len = 1 + ngtcp2_put_uvarintlen(fr->max_data);
  uint8_t * p;
  if (outlen < len) {
    return -202;
  }
  p = out;
  *p++ = 16U;
  p = ngtcp2_put_uvarint(p, fr->max_data);
  ((void)(sizeof((((size_t)(p - out) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - out) == len) { } else __assert_fail("(size_t)(p - out) == len", __FILE__, 1763, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_encode_max_stream_data_frame(uint8_t * out, size_t outlen, const ngtcp2_max_stream_data * fr) {
  size_t len = 1 + ngtcp2_put_uvarintlen((uint64_t)fr->stream_id) + ngtcp2_put_uvarintlen(fr->max_stream_data);
  uint8_t * p;
  if (outlen < len) {
    return -202;
  }
  p = out;
  *p++ = 17U;
  p = ngtcp2_put_uvarint(p, (uint64_t)fr->stream_id);
  p = ngtcp2_put_uvarint(p, fr->max_stream_data);
  ((void)(sizeof((((size_t)(p - out) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - out) == len) { } else __assert_fail("(size_t)(p - out) == len", __FILE__, 1785, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_encode_max_streams_frame(uint8_t * out, size_t outlen, const ngtcp2_max_streams * fr) {
  size_t len = 1 + ngtcp2_put_uvarintlen(fr->max_streams);
  uint8_t * p;
  if (outlen < len) {
    return -202;
  }
  p = out;
  *p++ = (uint8_t)fr->type;
  p = ngtcp2_put_uvarint(p, fr->max_streams);
  ((void)(sizeof((((size_t)(p - out) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - out) == len) { } else __assert_fail("(size_t)(p - out) == len", __FILE__, 1804, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_encode_ping_frame(uint8_t * out, size_t outlen, const ngtcp2_ping * fr)
  requires opt_writable(out, outlen) && disjoint_owned(out);
  modifies out;
  ensures true;
{
  (void)fr;
  if (outlen < 1) {
    return -202;
  }
  *out++ = 1U;
  return 1;
}

c_fn ngtcp2_ssize ngtcp2_pkt_encode_data_blocked_frame(uint8_t * out, size_t outlen, const ngtcp2_data_blocked * fr) {
  size_t len = 1 + ngtcp2_put_uvarintlen(fr->max_data);
  uint8_t * p;
  if (outlen < len) {
    return -202;
  }
  p = out;
  *p++ = 20U;
  p = ngtcp2_put_uvarint(p, fr->max_data);
  ((void)(sizeof((((size_t)(p - out) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - out) == len) { } else __assert_fail("(size_t)(p - out) == len", __FILE__, 1837, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_encode_stream_data_blocked_frame(uint8_t * out, size_t outlen, const ngtcp2_stream_data_blocked * fr) {
  size_t len = 1 + ngtcp2_put_uvarintlen((uint64_t)fr->stream_id) + ngtcp2_put_uvarintlen(fr->max_stream_data);
  uint8_t * p;
  if (outlen < len) {
    return -202;
  }
  p = out;
  *p++ = 21U;
  p = ngtcp2_put_uvarint(p, (uint64_t)fr->stream_id);
  p = ngtcp2_put_uvarint(p, fr->max_stream_data);
  ((void)(sizeof((((size_t)(p - out) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - out) == len) { } else __assert_fail("(size_t)(p - out) == len", __FILE__, 1858, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_encode_streams_blocked_frame(uint8_t * out, size_t outlen, const ngtcp2_streams_blocked * fr) {
  size_t len = 1 + ngtcp2_put_uvarintlen(fr->max_streams);
  uint8_t * p;
  if (outlen < len) {
    return -202;
  }
  p = out;
  *p++ = (uint8_t)fr->type;
  p = ngtcp2_put_uvarint(p, fr->max_streams);
  ((void)(sizeof((((size_t)(p - out) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - out) == len) { } else __assert_fail("(size_t)(p - out) == len", __FILE__, 1878, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_encode_new_connection_id_frame(uint8_t * out, size_t outlen, const ngtcp2_new_connection_id * fr) {
  size_t len = 1 + ngtcp2_put_uvarintlen(fr->seq) + ngtcp2_put_uvarintlen(fr->retire_prior_to) + 1 + fr->cid.datalen + (sizeof((fr->token.data)));
  uint8_t * p;
  if (outlen < len) {
    return -202;
  }
  p = out;
  *p++ = 24U;
  p = ngtcp2_put_uvarint(p, fr->seq);
  p = ngtcp2_put_uvarint(p, fr->retire_prior_to);
  *p++ = (uint8_t)fr->cid.datalen;
  p = ngtcp2_cpymem(p, fr->cid.data, fr->cid.datalen);
  p = ngtcp2_cpymem(p, fr->token.data, (sizeof((fr->token.data))));
  ((void)(sizeof((((size_t)(p - out) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - out) == len) { } else __assert_fail("(size_t)(p - out) == len", __FILE__, 1904, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_encode_stop_sending_frame(uint8_t * out, size_t outlen, const ngtcp2_stop_sending * fr) {
  size_t len = 1 + ngtcp2_put_uvarintlen((uint64_t)fr->stream_id) + ngtcp2_put_uvarintlen(fr->app_error_code);
  uint8_t * p;
  if (outlen < len) {
    return -202;
  }
  p = out;
  *p++ = 5U;
  p = ngtcp2_put_uvarint(p, (uint64_t)fr->stream_id);
  p = ngtcp2_put_uvarint(p, fr->app_error_code);
  ((void)(sizeof((((size_t)(p - out) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - out) == len) { } else __assert_fail("(size_t)(p - out) == len", __FILE__, 1926, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_encode_path_challenge_frame(uint8_t * out, size_t outlen, const ngtcp2_path_challenge * fr) {
  size_t len = 1 + 8;
  uint8_t * p;
  if (outlen < len) {
    return -202;
  }
  p = out;
  *p++ = 26U;
  p = ngtcp2_cpymem(p, fr->data.data, (sizeof((fr->data.data))));
  ((void)(sizeof((((size_t)(p - out) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - out) == len) { } else __assert_fail("(size_t)(p - out) == len", __FILE__, 1946, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_encode_path_response_frame(uint8_t * out, size_t outlen, const ngtcp2_path_response * fr) {
  size_t len = 1 + 8;
  uint8_t * p;
  if (outlen < len) {
    return -202;
  }
  p = out;
  *p++ = 27U;
  p = ngtcp2_cpymem(p, fr->data.data, (sizeof((fr->data.data))));
  ((void)(sizeof((((size_t)(p - out) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - out) == len) { } else __assert_fail("(size_t)(p - out) == len", __FILE__, 1966, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_encode_crypto_frame(uint8_t * out, size_t outlen, const ngtcp2_stream * fr) {
  size_t len = 1;
  uint8_t * p;
  size_t i;
  size_t datalen = 0;
  len += ngtcp2_put_uvarintlen(fr->offset);
  for (i = 0; i < fr->datacnt; ++i) {
    datalen += fr->data[i].len;
  }
  len += ngtcp2_put_uvarintlen(datalen);
  len += datalen;
  if (outlen < len) {
    return -202;
  }
  p = out;
  *p++ = 6U;
  p = ngtcp2_put_uvarint(p, fr->offset);
  p = ngtcp2_put_uvarint(p, datalen);
  for (i = 0; i < fr->datacnt; ++i) {
    ((void)(sizeof(((fr->data[i].base) ? 1 : 0))), __c_stmt_expr({ if (fr->data[i].base) { } else __assert_fail("fr->data[i].base", __FILE__, 1999, __PRETTY_FUNCTION__); }));
    p = ngtcp2_cpymem(p, fr->data[i].base, fr->data[i].len);
  }
  ((void)(sizeof((((size_t)(p - out) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - out) == len) { } else __assert_fail("(size_t)(p - out) == len", __FILE__, 2003, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_encode_new_token_frame(uint8_t * out, size_t outlen, const ngtcp2_new_token * fr) {
  size_t len = 1 + ngtcp2_put_uvarintlen(fr->tokenlen) + fr->tokenlen;
  uint8_t * p;
  ((void)(sizeof(((fr->tokenlen) ? 1 : 0))), __c_stmt_expr({ if (fr->tokenlen) { } else __assert_fail("fr->tokenlen", __FILE__, 2013, __PRETTY_FUNCTION__); }));
  if (outlen < len) {
    return -202;
  }
  p = out;
  *p++ = 7U;
  p = ngtcp2_put_uvarint(p, fr->tokenlen);
  p = ngtcp2_cpymem(p, fr->token, fr->tokenlen);
  ((void)(sizeof((((size_t)(p - out) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - out) == len) { } else __assert_fail("(size_t)(p - out) == len", __FILE__, 2026, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_encode_retire_connection_id_frame(uint8_t * out, size_t outlen, const ngtcp2_retire_connection_id * fr) {
  size_t len = 1 + ngtcp2_put_uvarintlen(fr->seq);
  uint8_t * p;
  if (outlen < len) {
    return -202;
  }
  p = out;
  *p++ = 25U;
  p = ngtcp2_put_uvarint(p, fr->seq);
  ((void)(sizeof((((size_t)(p - out) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - out) == len) { } else __assert_fail("(size_t)(p - out) == len", __FILE__, 2046, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_encode_handshake_done_frame(uint8_t * out, size_t outlen, const ngtcp2_handshake_done * fr)
  requires opt_writable(out, outlen) && disjoint_owned(out);
  modifies out;
  ensures true;
{
  (void)fr;
  if (outlen < 1) {
    return -202;
  }
  *out++ = 30U;
  return 1;
}

c_fn ngtcp2_ssize ngtcp2_pkt_encode_datagram_frame(uint8_t * out, size_t outlen, const ngtcp2_datagram * fr) {
  uint64_t datalen = ngtcp2_vec_len(fr->data, fr->datacnt);
  uint64_t len = 1 + (fr->type == 48U ? 0 : ngtcp2_put_uvarintlen(datalen)) + datalen;
  uint8_t * p;
  size_t i;
  ((void)(sizeof(((fr->type == 48U || fr->type == 49U) ? 1 : 0))), __c_stmt_expr({ if (fr->type == 48U || fr->type == 49U) { } else __assert_fail("fr->type == NGTCP2_FRAME_DATAGRAM || fr->type == NGTCP2_FRAME_DATAGRAM_LEN", __FILE__, 2076, __PRETTY_FUNCTION__); }));
  if (outlen < len) {
    return -202;
  }
  p = out;
  *p++ = (uint8_t)fr->type;
  if (fr->type == 49U) {
    p = ngtcp2_put_uvarint(p, datalen);
  }
  for (i = 0; i < fr->datacnt; ++i) {
    if (fr->data[i].len == 0) {
      continue;
    }
    p = ngtcp2_cpymem(p, fr->data[i].base, fr->data[i].len);
  }
  ((void)(sizeof((((size_t)(p - out) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - out) == len) { } else __assert_fail("(size_t)(p - out) == len", __FILE__, 2098, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn ngtcp2_ssize ngtcp2_pkt_write_version_negotiation(uint8_t * dest, size_t destlen, uint8_t unused_random, const uint8_t * dcid, size_t dcidlen, const uint8_t * scid, size_t scidlen, const uint32_t * sv, size_t nsv) {
  size_t len = 1 + 4 + 1 + dcidlen + 1 + scidlen + nsv * 4;
  uint8_t * p;
  size_t i;
  ((void)(sizeof(((dcidlen < 256) ? 1 : 0))), __c_stmt_expr({ if (dcidlen < 256) { } else __assert_fail("dcidlen < 256", __FILE__, 2111, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((scidlen < 256) ? 1 : 0))), __c_stmt_expr({ if (scidlen < 256) { } else __assert_fail("scidlen < 256", __FILE__, 2112, __PRETTY_FUNCTION__); }));
  if (destlen < len) {
    return -202;
  }
  p = dest;
  *p++ = 192U | unused_random;
  p = ngtcp2_put_uint32be(p, 0);
  *p++ = (uint8_t)dcidlen;
  if (dcidlen) {
    p = ngtcp2_cpymem(p, dcid, dcidlen);
  }
  *p++ = (uint8_t)scidlen;
  if (scidlen) {
    p = ngtcp2_cpymem(p, scid, scidlen);
  }
  for (i = 0; i < nsv; ++i) {
    p = ngtcp2_put_uint32be(p, sv[i]);
  }
  ((void)(sizeof((((size_t)(p - dest) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - dest) == len) { } else __assert_fail("(size_t)(p - dest) == len", __FILE__, 2138, __PRETTY_FUNCTION__); }));
  return (ngtcp2_ssize)len;
}

c_fn size_t ngtcp2_pkt_decode_version_negotiation(uint32_t * dest, const uint8_t * payload, size_t payloadlen) {
  const uint8_t * end = payload + payloadlen;
  ((void)(sizeof((((payloadlen % (sizeof(uint32_t))) == 0) ? 1 : 0))), __c_stmt_expr({ if ((payloadlen % (sizeof(uint32_t))) == 0) { } else __assert_fail("(payloadlen % sizeof(uint32_t)) == 0", __FILE__, 2148, __PRETTY_FUNCTION__); }));
  for (; payload != end; ) {
    payload = ngtcp2_get_uint32be(dest++, payload);
  }
  return payloadlen / (sizeof(uint32_t));
}

c_fn int ngtcp2_pkt_decode_stateless_reset(ngtcp2_pkt_stateless_reset2 * sr, const uint8_t * payload, size_t payloadlen) {
  const uint8_t * p = payload;
  if (payloadlen < 5 + (sizeof((sr->token.data)))) {
    return -201;
  }
  sr->rand = p;
  sr->randlen = payloadlen - (sizeof((sr->token.data)));
  p += sr->randlen;
  memcpy(sr->token.data, p, (sizeof((sr->token.data))));
  return 0;
}

c_fn int ngtcp2_pkt_decode_retry(ngtcp2_pkt_retry * dest, const uint8_t * payload, size_t payloadlen) {
  size_t len = 1 + 16;
  if (payloadlen < len) {
    return -201;
  }
  dest->token = (uint8_t *)payload;
  dest->tokenlen = (size_t)(payloadlen - 16);
  ngtcp2_cpymem(dest->tag, payload + dest->tokenlen, 16);
  return 0;
}

c_fn int64_t ngtcp2_pkt_adjust_pkt_num(int64_t max_pkt_num, int64_t pkt_num, size_t pkt_numlen) {
  uint64_t expected = (uint64_t)max_pkt_num + 1;
  uint64_t win = 1ULL << (pkt_numlen * 8);
  uint64_t hwin = win / 2;
  uint64_t mask = win - 1;
  uint64_t cand = (expected & ~mask) | (uint64_t)pkt_num;
  if (cand + hwin <= expected && cand <= ((1ULL << 62) - 1) - win) {
    return (int64_t)(cand + win);
  }
  if (cand > expected + hwin && cand >= win) {
    return (int64_t)(cand - win);
  }
  return (int64_t)cand;
}

c_fn int ngtcp2_pkt_validate_ack(const ngtcp2_ack * fr, int64_t min_pkt_num) {
  int64_t largest_ack = fr->largest_ack;
  size_t i;
  if (largest_ack < (int64_t)fr->first_ack_range) {
    return -205;
  }
  largest_ack -= (int64_t)fr->first_ack_range;
  if (largest_ack < min_pkt_num) {
    return -203;
  }
  for (i = 0; i < fr->rangecnt; ++i) {
    if (largest_ack < (int64_t)fr->ranges[i].gap + 2) {
      return -205;
    }
    largest_ack -= (int64_t)fr->ranges[i].gap + 2;
    if (largest_ack < (int64_t)fr->ranges[i].len) {
      return -205;
    }
    largest_ack -= (int64_t)fr->ranges[i].len;
    if (largest_ack < min_pkt_num) {
      return -203;
    }
  }
  return 0;
}

c_fn ngtcp2_ssize ngtcp2_pkt_write_stateless_reset(uint8_t * dest, size_t destlen, const uint8_t * stateless_reset_token, const uint8_t * rand, size_t randlen) {
  ngtcp2_stateless_reset_token token;
  memcpy(token.data, stateless_reset_token, (sizeof((token.data))));
  return ngtcp2_pkt_write_stateless_reset2(dest, destlen, &token, rand, randlen);
}

c_fn ngtcp2_ssize ngtcp2_pkt_write_stateless_reset2(uint8_t * dest, size_t destlen, const ngtcp2_stateless_reset_token * token, const uint8_t * rand, size_t randlen) {
  uint8_t * p;
  if (destlen < 5 + (sizeof((token->data)))) {
    return -202;
  }
  if (randlen < 5) {
    return -201;
  }
  p = dest;
  randlen = ngtcp2_min_unsigned_long_int((destlen - (sizeof((token->data)))), (randlen));
  p = ngtcp2_cpymem(p, rand, randlen);
  p = ngtcp2_cpymem(p, token->data, (sizeof((token->data))));
  *dest = (uint8_t)((*dest & 63U) | 64U);
  return p - dest;
}

c_fn ngtcp2_ssize ngtcp2_pkt_write_retry(uint8_t * dest, size_t destlen, uint32_t version, const ngtcp2_cid * dcid, const ngtcp2_cid * scid, const ngtcp2_cid * odcid, const uint8_t * token, size_t tokenlen, ngtcp2_encrypt encrypt, const ngtcp2_crypto_aead * aead, const ngtcp2_crypto_aead_ctx * aead_ctx) {
  ngtcp2_pkt_hd hd;
  uint8_t pseudo_retry[1500];
  ngtcp2_ssize pseudo_retrylen;
  uint8_t tag[16];
  int rv;
  uint8_t * p;
  size_t offset;
  const uint8_t * nonce;
  size_t noncelen;
  ((void)(sizeof(((tokenlen > 0) ? 1 : 0))), __c_stmt_expr({ if (tokenlen > 0) { } else __assert_fail("tokenlen > 0", __FILE__, 2296, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((!ngtcp2_cid_eq(scid, odcid)) ? 1 : 0))), __c_stmt_expr({ if (!ngtcp2_cid_eq(scid, odcid)) { } else __assert_fail("!ngtcp2_cid_eq(scid, odcid)", __FILE__, 2297, __PRETTY_FUNCTION__); }));
  if (odcid->datalen < 8) {
    return -201;
  }
  ngtcp2_pkt_hd_init(&hd, 1U, NGTCP2_PKT_RETRY, dcid, scid, 0, 1, version);
  pseudo_retrylen = ngtcp2_pkt_encode_pseudo_retry(pseudo_retry, (sizeof((pseudo_retry))), &hd, 0, odcid, token, tokenlen);
  if (pseudo_retrylen < 0) {
    return pseudo_retrylen;
  }
  switch (version) {
  case ((uint32_t)1U):
  default:
    nonce = (const uint8_t *)__c_bytes "461599d35d632bf2239825bb";
  noncelen = ((sizeof((__c_bytes "461599d35d632bf2239825bb"))) - 1);
  break;
  case ((uint32_t)1798521807U):
    nonce = (const uint8_t *)__c_bytes "d86969bc2d7c6d9990efb04a";
  noncelen = ((sizeof((__c_bytes "d86969bc2d7c6d9990efb04a"))) - 1);
  break;
  }
  rv = encrypt(tag, aead, aead_ctx, (const uint8_t *)"", 0, nonce, noncelen, pseudo_retry, (size_t)pseudo_retrylen);
  if (rv != 0) {
    return rv;
  }
  offset = 1 + odcid->datalen;
  if (destlen < (size_t)pseudo_retrylen + (sizeof((tag))) - offset) {
    return -202;
  }
  p = ngtcp2_cpymem(dest, pseudo_retry + offset, (size_t)pseudo_retrylen - offset);
  p = ngtcp2_cpymem(p, tag, (sizeof((tag))));
  return p - dest;
}

c_fn ngtcp2_ssize ngtcp2_pkt_encode_pseudo_retry(uint8_t * dest, size_t destlen, const ngtcp2_pkt_hd * hd, uint8_t unused, const ngtcp2_cid * odcid, const uint8_t * token, size_t tokenlen) {
  uint8_t * p = dest;
  ngtcp2_ssize nwrite;
  if (destlen < 1 + odcid->datalen) {
    return -202;
  }
  *p++ = (uint8_t)odcid->datalen;
  p = ngtcp2_cpymem(p, odcid->data, odcid->datalen);
  destlen -= (size_t)(p - dest);
  nwrite = ngtcp2_pkt_encode_hd_long(p, destlen, hd);
  if (nwrite < 0) {
    return nwrite;
  }
  if (destlen < (size_t)nwrite + tokenlen) {
    return -202;
  }
  *p &= 240U;
  *p |= unused;
  p += nwrite;
  p = ngtcp2_cpymem(p, token, tokenlen);
  return p - dest;
}

c_fn int ngtcp2_pkt_verify_retry_tag(uint32_t version, const ngtcp2_pkt_retry * retry, const uint8_t * pkt, size_t pktlen, ngtcp2_encrypt encrypt, const ngtcp2_crypto_aead * aead, const ngtcp2_crypto_aead_ctx * aead_ctx) {
  uint8_t pseudo_retry[1500];
  size_t pseudo_retrylen;
  uint8_t * p = pseudo_retry;
  int rv;
  uint8_t tag[16];
  const uint8_t * nonce;
  size_t noncelen;
  ((void)(sizeof(((pktlen >= (sizeof((retry->tag)))) ? 1 : 0))), __c_stmt_expr({ if (pktlen >= (sizeof((retry->tag)))) { } else __assert_fail("pktlen >= sizeof(retry->tag)", __FILE__, 2393, __PRETTY_FUNCTION__); }));
  if ((sizeof((pseudo_retry))) < 1 + retry->odcid.datalen + pktlen - (sizeof((retry->tag)))) {
    return -203;
  }
  *p++ = (uint8_t)retry->odcid.datalen;
  p = ngtcp2_cpymem(p, retry->odcid.data, retry->odcid.datalen);
  p = ngtcp2_cpymem(p, pkt, pktlen - (sizeof((retry->tag))));
  pseudo_retrylen = (size_t)(p - pseudo_retry);
  switch (version) {
  case ((uint32_t)1U):
  default:
    nonce = (const uint8_t *)__c_bytes "461599d35d632bf2239825bb";
  noncelen = ((sizeof((__c_bytes "461599d35d632bf2239825bb"))) - 1);
  break;
  case ((uint32_t)1798521807U):
    nonce = (const uint8_t *)__c_bytes "d86969bc2d7c6d9990efb04a";
  noncelen = ((sizeof((__c_bytes "d86969bc2d7c6d9990efb04a"))) - 1);
  break;
  }
  rv = encrypt(tag, aead, aead_ctx, (const uint8_t *)"", 0, nonce, noncelen, pseudo_retry, pseudo_retrylen);
  if (rv != 0) {
    return rv;
  }
  if (0 != memcmp(retry->tag, tag, (sizeof((retry->tag))))) {
    return -203;
  }
  return 0;
}

c_fn size_t ngtcp2_pkt_stream_max_datalen(int64_t stream_id, uint64_t offset, uint64_t len, size_t left) {
  size_t n = 1 + ngtcp2_put_uvarintlen((uint64_t)stream_id) + (offset ? ngtcp2_put_uvarintlen(offset) : 0);
  if (left <= n) {
    return (size_t)-1;
  }
  left -= n;
  if (left > 4 + 16383 && len > 16383) {
    len = ngtcp2_min_unsigned_long_int((len), (1073741823));
    return (size_t)ngtcp2_min_unsigned_long_int((len), ((uint64_t)(left - 4)));
  }
  if (left > 2 + 63 && len > 63) {
    len = ngtcp2_min_unsigned_long_int((len), (16383));
    return (size_t)ngtcp2_min_unsigned_long_int((len), ((uint64_t)(left - 2)));
  }
  len = ngtcp2_min_unsigned_long_int((len), (63));
  return (size_t)ngtcp2_min_unsigned_long_int((len), ((uint64_t)(left - 1)));
}

c_fn size_t ngtcp2_pkt_crypto_max_datalen(uint64_t offset, size_t len, size_t left) {
  size_t n = 1 + ngtcp2_put_uvarintlen(offset);
  if (left <= n + 1) {
    return (size_t)-1;
  }
  left -= n;
  if (left > 4 + 16383 && len > 16383) {
    len = ngtcp2_min_unsigned_long_int((len), (1073741823));
    return ngtcp2_min_unsigned_long_int((len), (left - 4));
  }
  if (left > 2 + 63 && len > 63) {
    len = ngtcp2_min_unsigned_long_int((len), (16383));
    return ngtcp2_min_unsigned_long_int((len), (left - 2));
  }
  len = ngtcp2_min_unsigned_long_int((len), (63));
  return ngtcp2_min_unsigned_long_int((len), (left - 1));
}

c_fn size_t ngtcp2_pkt_datagram_framelen(size_t len) {
  return 1 + ngtcp2_put_uvarintlen(len) + len;
}

c_fn int ngtcp2_is_supported_version(uint32_t version)
  requires true;
  ensures true;
{
  switch (version) {
  case ((uint32_t)1U):
  case ((uint32_t)1798521807U):
    return 1;
  default:
    return 0;
  }
}

c_fn int ngtcp2_is_reserved_version(uint32_t version)
  requires true;
  ensures true;
{
  return (version & 168430090U) == 168430090U;
}

c_fn uint8_t ngtcp2_pkt_get_type_long(uint32_t version, uint8_t c) {
  uint8_t pkt_type = (uint8_t)((c & 48U) >> 4);
  switch (version) {
  case ((uint32_t)1798521807U):
    switch (pkt_type) {
    case 1U:
      return NGTCP2_PKT_INITIAL;
    case 2U:
      return NGTCP2_PKT_0RTT;
    case 3U:
      return NGTCP2_PKT_HANDSHAKE;
    case 0U:
      return NGTCP2_PKT_RETRY;
    default:
      return 0;
    }
  default:
    if (!ngtcp2_is_supported_version(version)) {
      return 0;
    }
  switch (pkt_type) {
  case 0U:
    return NGTCP2_PKT_INITIAL;
  case 1U:
    return NGTCP2_PKT_0RTT;
  case 2U:
    return NGTCP2_PKT_HANDSHAKE;
  case 3U:
    return NGTCP2_PKT_RETRY;
  default:
    return 0;
  }
  }
}

c_fn uint8_t ngtcp2_pkt_versioned_type(uint32_t version, uint32_t pkt_type) {
  switch (version) {
  case ((uint32_t)1798521807U):
    switch (pkt_type) {
    case NGTCP2_PKT_INITIAL:
      return 1U;
    case NGTCP2_PKT_0RTT:
      return 2U;
    case NGTCP2_PKT_HANDSHAKE:
      return 3U;
    case NGTCP2_PKT_RETRY:
      return 0U;
    default:
      ngtcp2_unreachable_fail("ngtcp2_pkt.c", 2551, __func__);
    }
  default:
    switch (pkt_type) {
    case NGTCP2_PKT_INITIAL:
      return 0U;
    case NGTCP2_PKT_0RTT:
      return 1U;
    case NGTCP2_PKT_HANDSHAKE:
      return 2U;
    case NGTCP2_PKT_RETRY:
      return 3U;
    default:
      ngtcp2_unreachable_fail("ngtcp2_pkt.c", 2568, __func__);
    }
  }
}

c_fn int ngtcp2_pkt_verify_reserved_bits(uint8_t c)
  requires true;
  ensures true;
{
  if (c & 128U) {
    return (c & 12U) == 0 ? 0 : -203;
  }
  return (c & 24U) == 0 ? 0 : -203;
}

c_fn size_t ngtcp2_pkt_split_vec_rand(ngtcp2_vec * data, size_t datacnt, uint64_t * offsets, ngtcp2_pcg32 * pcg, size_t max_add) {
  ngtcp2_vec * v;
  size_t idx;
  size_t len;
  for (; max_add; .-max_add) {
    idx = ngtcp2_pcg32_rand_n(pcg, (uint32_t)datacnt);
    ((void)(sizeof(((idx < datacnt) ? 1 : 0))), __c_stmt_expr({ if (idx < datacnt) { } else __assert_fail("idx < datacnt", __FILE__, 2590, __PRETTY_FUNCTION__); }));
    v = &data[idx];
    if (v->len <= 1) {
      continue;
    }
    len = v->len / 2;
    ngtcp2_vec_split_at(&data[datacnt], v, len);
    offsets[datacnt] = offsets[idx] + len;
    ++datacnt;
  }
  return datacnt;
}

c_fn size_t ngtcp2_pkt_split_vec_at(ngtcp2_vec * data, size_t datacnt, uint64_t * offsets, size_t at) {
  ((void)(sizeof(((at < data[0].len) ? 1 : 0))), __c_stmt_expr({ if (at < data[0].len) { } else __assert_fail("at < data[0].len", __FILE__, 2612, __PRETTY_FUNCTION__); }));
  ngtcp2_vec_split_at(&data[datacnt], &data[0], at);
  offsets[datacnt] = offsets[0] + at;
  return datacnt + 1;
}

c_fn static int pkt_tls_skip8(ngtcp2_buf * buf) {
  size_t len;
  if ((size_t)((buf)->last - (buf)->pos) < 1) {
    return -1;
  }
  len = *buf->pos++;
  if ((size_t)((buf)->last - (buf)->pos) < len) {
    return -1;
  }
  buf->pos += len;
  return 0;
}

c_fn static int pkt_tls_skip16(ngtcp2_buf * buf) {
  uint16_t len;
  if ((size_t)((buf)->last - (buf)->pos) < (sizeof((len)))) {
    return -1;
  }
  buf->pos = (uint8_t *)ngtcp2_get_uint16be(&len, buf->pos);
  if ((size_t)((buf)->last - (buf)->pos) < len) {
    return -1;
  }
  buf->pos += len;
  return 0;
}

c_fn int ngtcp2_pkt_find_server_name(ngtcp2_vec * server_name, const ngtcp2_vec * v) {
  ngtcp2_buf buf;
  uint32_t msglen;
  uint16_t len;
  uint16_t legacy_ver;
  uint16_t ext_type;
  ((void)(sizeof(((v->len) ? 1 : 0))), __c_stmt_expr({ if (v->len) { } else __assert_fail("v->len", __FILE__, 2664, __PRETTY_FUNCTION__); }));
  ngtcp2_buf_init(&buf, v->base, v->len);
  buf.last += v->len;
  if ((size_t)((&buf)->last - (&buf)->pos) < 1 + 3) {
    return 0;
  }
  if (*buf.pos++ != 1) {
    return 0;
  }
  buf.pos = (uint8_t *)ngtcp2_get_uint24be(&msglen, buf.pos);
  ngtcp2_buf_trunc(&buf, msglen);
  if ((size_t)((&buf)->last - (&buf)->pos) < (sizeof(uint16_t))) {
    return 0;
  }
  buf.pos = (uint8_t *)ngtcp2_get_uint16be(&legacy_ver, buf.pos);
  if (legacy_ver != 771) {
    return 0;
  }
  if ((size_t)((&buf)->last - (&buf)->pos) < 32) {
    return 0;
  }
  buf.pos += 32;
  if (pkt_tls_skip8(&buf) != 0) {
    return 0;
  }
  if (pkt_tls_skip16(&buf) != 0) {
    return 0;
  }
  if (pkt_tls_skip8(&buf) != 0) {
    return 0;
  }
  if ((size_t)((&buf)->last - (&buf)->pos) < (sizeof(uint16_t))) {
    return 0;
  }
  buf.pos = (uint8_t *)ngtcp2_get_uint16be(&len, buf.pos);
  ngtcp2_buf_trunc(&buf, len);
  for (; ; ) {
    if ((size_t)((&buf)->last - (&buf)->pos) < (sizeof(uint16_t)) * 2) {
      return 0;
    }
    buf.pos = (uint8_t *)ngtcp2_get_uint16be(&ext_type, buf.pos);
    if (ext_type != 0) {
      if (pkt_tls_skip16(&buf) != 0) {
        return 0;
      }
      continue;
    }
    buf.pos = (uint8_t *)ngtcp2_get_uint16be(&len, buf.pos);
    if ((size_t)((&buf)->last - (&buf)->pos) < len || len < 2) {
      return 0;
    }
    ngtcp2_buf_trunc(&buf, len);
    buf.pos = (uint8_t *)ngtcp2_get_uint16be(&len, buf.pos);
    if ((size_t)((&buf)->last - (&buf)->pos) < len || len < 1 + 2) {
      return 0;
    }
    ngtcp2_buf_trunc(&buf, len);
    if (*buf.pos++ != 0) {
      return 0;
    }
    buf.pos = (uint8_t *)ngtcp2_get_uint16be(&len, buf.pos);
    if ((size_t)((&buf)->last - (&buf)->pos) < len) {
      return 0;
    }
    server_name->base = buf.pos;
    server_name->len = len;
    return 1;
  }
}

c_fn size_t ngtcp2_pkt_append_ping_and_padding(ngtcp2_vec * data, size_t datacnt, ngtcp2_pcg32 * pcg, size_t n) {
  uint32_t k;
  for (; n && datacnt < 256; ) {
    k = ngtcp2_pcg32_rand_n(pcg, (uint32_t)n + 1);
    if (k == 0) {
      data[datacnt] = (ngtcp2_vec){ ((void *)0), 0 };
      ++k;
    } else {
      data[datacnt] = (ngtcp2_vec){ ((void *)0), k };
    }
    ++datacnt;
    n -= k;
  }
  return datacnt;
}

c_fn void ngtcp2_pkt_permutate_vec(ngtcp2_vec * data, size_t datacnt, uint64_t * offsets, ngtcp2_pcg32 * pcg) {
  size_t i;
  size_t j;
  ngtcp2_vec v;
  uint64_t o;
  if (datacnt < 2) {
    return;
  }
  for (i = datacnt - 1; i > 0; .-i) {
    j = ngtcp2_pcg32_rand_n(pcg, (uint32_t)i);
    if (i == j) {
      continue;
    }
    v = data[i];
    data[i] = data[j];
    data[j] = v;
    o = offsets[i];
    offsets[i] = offsets[j];
    offsets[j] = o;
  }
}

c_fn size_t ngtcp2_pkt_remove_vec_partial(ngtcp2_vec * removed_data, ngtcp2_vec * data, size_t datacnt, uint64_t * offsets, ngtcp2_pcg32 * pcg, const ngtcp2_vec * part) {
  ngtcp2_vec * v = &data[0];
  size_t len;
  ((void)(sizeof(((datacnt) ? 1 : 0))), __c_stmt_expr({ if (datacnt) { } else __assert_fail("datacnt", __FILE__, 2849, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((v->base < part->base) ? 1 : 0))), __c_stmt_expr({ if (v->base < part->base) { } else __assert_fail("v->base < part->base", __FILE__, 2850, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((ngtcp2_vec_end(part) <= ngtcp2_vec_end(v)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_vec_end(part) <= ngtcp2_vec_end(v)) { } else __assert_fail("ngtcp2_vec_end(part) <= ngtcp2_vec_end(v)", __FILE__, 2851, __PRETTY_FUNCTION__); }));
  len = (size_t)(part->base - v->base) + part->len / 2;
  ngtcp2_vec_split_at(removed_data, v, len);
  if (removed_data->len == 1) {
    return datacnt;
  }
  len = 1 + ngtcp2_pcg32_rand_n(pcg, (uint32_t)ngtcp2_min_unsigned_long_int((30), (removed_data->len - 1)));
  ((void)(sizeof(((len < removed_data->len) ? 1 : 0))), __c_stmt_expr({ if (len < removed_data->len) { } else __assert_fail("len < removed_data->len", __FILE__, 2863, __PRETTY_FUNCTION__); }));
  ngtcp2_vec_split_at(&data[datacnt], removed_data, len);
  offsets[datacnt] = offsets[0] + v->len + removed_data->len;
  return datacnt + 1;
}

c_fn int ngtcp2_stateless_reset_token_eq(const ngtcp2_stateless_reset_token * a, const ngtcp2_stateless_reset_token * b) {
  return memcmp(a->data, b->data, (sizeof((a->data)))) == 0;
}

c_tu_end sourceTU

end Ngtcp2.Pkt
