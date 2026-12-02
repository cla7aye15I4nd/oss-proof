import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Callbacks

open C99

c_tu_begin sourceTU "lib/ngtcp2_callbacks.c"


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

c_enum ngtcp2_path_validation_result { NGTCP2_PATH_VALIDATION_RESULT_SUCCESS, NGTCP2_PATH_VALIDATION_RESULT_FAILURE, NGTCP2_PATH_VALIDATION_RESULT_ABORTED };

c_typedef enum ngtcp2_path_validation_result ngtcp2_path_validation_result;

c_struct ngtcp2_cid {
  size_t datalen;
  uint8_t data[20];
};

c_typedef struct ngtcp2_cid ngtcp2_cid;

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

c_typedef struct sockaddr_in6 ngtcp2_sockaddr_in6;

c_typedef socklen_t ngtcp2_socklen;

c_struct ngtcp2_preferred_addr {
  ngtcp2_cid cid;
  ngtcp2_sockaddr_in ipv4;
  ngtcp2_sockaddr_in6 ipv6;
  uint8_t ipv4_present;
  uint8_t ipv6_present;
  uint8_t stateless_reset_token[16];
};

c_typedef struct ngtcp2_preferred_addr ngtcp2_preferred_addr;

c_struct ngtcp2_rand_ctx {
  void * native_handle;
};

c_typedef struct ngtcp2_rand_ctx ngtcp2_rand_ctx;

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

c_proto const ngtcp2_callbacks * ngtcp2_callbacks_convert_to_latest(ngtcp2_callbacks * dest, int callbacks_version, const ngtcp2_callbacks * src);

c_proto void ngtcp2_callbacks_convert_to_old(int callbacks_version, ngtcp2_callbacks * dest, const ngtcp2_callbacks * src);

c_proto size_t ngtcp2_callbackslen_version(int callbacks_version);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_pp "void ngtcp2_unreachable_fail(const char *, int, const char *) __attribute__((noreturn));"
c_proto void ngtcp2_unreachable_fail(const char * file, int line, const char * func);

c_fn static void callbacks_copy(ngtcp2_callbacks * dest, const ngtcp2_callbacks * src, int callbacks_version) {
  ((void)(sizeof(((callbacks_version != 6) ? 1 : 0))), __c_stmt_expr({ if (callbacks_version != 6) { } else __assert_fail("callbacks_version != NGTCP2_CALLBACKS_VERSION", __FILE__, 34, __PRETTY_FUNCTION__); }));
  memcpy(dest, src, ngtcp2_callbackslen_version(callbacks_version));
}

c_fn const ngtcp2_callbacks * ngtcp2_callbacks_convert_to_latest(ngtcp2_callbacks * dest, int callbacks_version, const ngtcp2_callbacks * src) {
  if (callbacks_version == 6) {
    return src;
  }
  *dest = (ngtcp2_callbacks){
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0
};
  callbacks_copy(dest, src, callbacks_version);
  return dest;
}

c_fn void ngtcp2_callbacks_convert_to_old(int callbacks_version, ngtcp2_callbacks * dest, const ngtcp2_callbacks * src) {
  ((void)(sizeof(((callbacks_version != 6) ? 1 : 0))), __c_stmt_expr({ if (callbacks_version != 6) { } else __assert_fail("callbacks_version != NGTCP2_CALLBACKS_VERSION", __FILE__, 55, __PRETTY_FUNCTION__); }));
  callbacks_copy(dest, src, callbacks_version);
}

c_fn size_t ngtcp2_callbackslen_version(int callbacks_version) {
  ngtcp2_callbacks callbacks;
  switch (callbacks_version) {
  case 6:
    return (sizeof((callbacks)));
  case 5:
    return __builtin_offsetof(ngtcp2_callbacks, stream_close2) + (sizeof((callbacks.stream_close2)));
  case 4:
    return __builtin_offsetof(ngtcp2_callbacks, recv_stop_sending) + (sizeof((callbacks.recv_stop_sending)));
  case 3:
    return __builtin_offsetof(ngtcp2_callbacks, get_path_challenge_data2) + (sizeof((callbacks.get_path_challenge_data2)));
  case 2:
    return __builtin_offsetof(ngtcp2_callbacks, begin_path_validation) + (sizeof((callbacks.begin_path_validation)));
  case 1:
    return __builtin_offsetof(ngtcp2_callbacks, tls_early_data_rejected) + (sizeof((callbacks.tls_early_data_rejected)));
  default:
    ngtcp2_unreachable_fail("ngtcp2_callbacks.c", 82, __func__);
  }
}

c_tu_end sourceTU

end Ngtcp2.Callbacks
