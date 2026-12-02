import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp2.Lib.Option

open C99

c_tu_begin optionTU "lib/nghttp2_option.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_pp "extern void * calloc(size_t, size_t) __attribute__((nothrow, malloc));"
c_proto extern void * calloc(size_t __nmemb, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_enum {
  NGHTTP2_ERR_INVALID_ARGUMENT = -501,
  NGHTTP2_ERR_BUFFER_ERROR = -502,
  NGHTTP2_ERR_UNSUPPORTED_VERSION = -503,
  NGHTTP2_ERR_WOULDBLOCK = -504,
  NGHTTP2_ERR_PROTO = -505,
  NGHTTP2_ERR_INVALID_FRAME = -506,
  NGHTTP2_ERR_EOF = -507,
  NGHTTP2_ERR_DEFERRED = -508,
  NGHTTP2_ERR_STREAM_ID_NOT_AVAILABLE = -509,
  NGHTTP2_ERR_STREAM_CLOSED = -510,
  NGHTTP2_ERR_STREAM_CLOSING = -511,
  NGHTTP2_ERR_STREAM_SHUT_WR = -512,
  NGHTTP2_ERR_INVALID_STREAM_ID = -513,
  NGHTTP2_ERR_INVALID_STREAM_STATE = -514,
  NGHTTP2_ERR_DEFERRED_DATA_EXIST = -515,
  NGHTTP2_ERR_START_STREAM_NOT_ALLOWED = -516,
  NGHTTP2_ERR_GOAWAY_ALREADY_SENT = -517,
  NGHTTP2_ERR_INVALID_HEADER_BLOCK = -518,
  NGHTTP2_ERR_INVALID_STATE = -519,
  NGHTTP2_ERR_TEMPORAL_CALLBACK_FAILURE = -521,
  NGHTTP2_ERR_FRAME_SIZE_ERROR = -522,
  NGHTTP2_ERR_HEADER_COMP = -523,
  NGHTTP2_ERR_FLOW_CONTROL = -524,
  NGHTTP2_ERR_INSUFF_BUFSIZE = -525,
  NGHTTP2_ERR_PAUSE = -526,
  NGHTTP2_ERR_TOO_MANY_INFLIGHT_SETTINGS = -527,
  NGHTTP2_ERR_PUSH_DISABLED = -528,
  NGHTTP2_ERR_DATA_EXIST = -529,
  NGHTTP2_ERR_SESSION_CLOSING = -530,
  NGHTTP2_ERR_HTTP_HEADER = -531,
  NGHTTP2_ERR_HTTP_MESSAGING = -532,
  NGHTTP2_ERR_REFUSED_STREAM = -533,
  NGHTTP2_ERR_INTERNAL = -534,
  NGHTTP2_ERR_CANCEL = -535,
  NGHTTP2_ERR_SETTINGS_EXPECTED = -536,
  NGHTTP2_ERR_TOO_MANY_SETTINGS = -537,
  NGHTTP2_ERR_FATAL = -900,
  NGHTTP2_ERR_NOMEM = -901,
  NGHTTP2_ERR_CALLBACK_FAILURE = -902,
  NGHTTP2_ERR_BAD_CLIENT_MAGIC = -903,
  NGHTTP2_ERR_FLOODED = -904,
  NGHTTP2_ERR_TOO_MANY_CONTINUATIONS = -905
};

c_enum {
  NGHTTP2_DATA = 0,
  NGHTTP2_HEADERS = 1,
  NGHTTP2_PRIORITY = 2,
  NGHTTP2_RST_STREAM = 3,
  NGHTTP2_SETTINGS = 4,
  NGHTTP2_PUSH_PROMISE = 5,
  NGHTTP2_PING = 6,
  NGHTTP2_GOAWAY = 7,
  NGHTTP2_WINDOW_UPDATE = 8,
  NGHTTP2_CONTINUATION = 9,
  NGHTTP2_ALTSVC = 10,
  NGHTTP2_ORIGIN = 12,
  NGHTTP2_PRIORITY_UPDATE = 16
};

c_fwd struct nghttp2_option;

c_typedef struct nghttp2_option nghttp2_option;

c_proto int nghttp2_option_new(nghttp2_option * * option_ptr);

c_proto void nghttp2_option_del(nghttp2_option * option);

c_proto void nghttp2_option_set_no_auto_window_update(nghttp2_option * option, int val);

c_proto void nghttp2_option_set_peer_max_concurrent_streams(nghttp2_option * option, uint32_t val);

c_proto void nghttp2_option_set_no_recv_client_magic(nghttp2_option * option, int val);

c_proto void nghttp2_option_set_no_http_messaging(nghttp2_option * option, int val);

c_proto void nghttp2_option_set_max_reserved_remote_streams(nghttp2_option * option, uint32_t val);

c_proto void nghttp2_option_set_user_recv_extension_type(nghttp2_option * option, uint8_t type);

c_proto void nghttp2_option_set_builtin_recv_extension_type(nghttp2_option * option, uint8_t type);

c_proto void nghttp2_option_set_no_auto_ping_ack(nghttp2_option * option, int val);

c_proto void nghttp2_option_set_max_send_header_block_length(nghttp2_option * option, size_t val);

c_proto void nghttp2_option_set_max_deflate_dynamic_table_size(nghttp2_option * option, size_t val);

c_proto void nghttp2_option_set_no_closed_streams(nghttp2_option * option, int val);

c_proto void nghttp2_option_set_max_outbound_ack(nghttp2_option * option, size_t val);

c_proto void nghttp2_option_set_max_settings(nghttp2_option * option, size_t val);

c_proto void nghttp2_option_set_server_fallback_rfc7540_priorities(nghttp2_option * option, int val);

c_proto void nghttp2_option_set_no_rfc9113_leading_and_trailing_ws_validation(nghttp2_option * option, int val);

c_proto void nghttp2_option_set_stream_reset_rate_limit(nghttp2_option * option, uint64_t burst, uint64_t rate);

c_proto void nghttp2_option_set_max_continuations(nghttp2_option * option, size_t val);

c_proto void nghttp2_option_set_glitch_rate_limit(nghttp2_option * option, uint64_t burst, uint64_t rate);

c_proto void nghttp2_option_set_max_outbound_queue_size(nghttp2_option * option, size_t val);

c_struct nghttp2_option {
  uint64_t stream_reset_burst;
  uint64_t stream_reset_rate;
  uint64_t glitch_burst;
  uint64_t glitch_rate;
  size_t max_send_header_block_length;
  size_t max_deflate_dynamic_table_size;
  size_t max_outbound_ack;
  size_t max_settings;
  size_t max_continuations;
  size_t max_outbound_queue_size;
  uint32_t opt_set_mask;
  uint32_t peer_max_concurrent_streams;
  uint32_t max_reserved_remote_streams;
  uint32_t builtin_recv_ext_types;
  int no_auto_window_update;
  int no_recv_client_magic;
  int no_http_messaging;
  int no_auto_ping_ack;
  int no_closed_streams;
  int server_fallback_rfc7540_priorities;
  int no_rfc9113_leading_and_trailing_ws_validation;
  uint8_t user_recv_ext_types[32];
};

c_fn static inline size_t nghttp2_huff_estimate_decode_length(size_t len) {
  return len * 8 / 5;
}

c_fn int nghttp2_option_new(nghttp2_option * * option_ptr) {
  *option_ptr = calloc(1, (sizeof(nghttp2_option)));
  if (*option_ptr == ((void *)0)) {
    return NGHTTP2_ERR_NOMEM;
  }
  return 0;
}

c_fn void nghttp2_option_del(nghttp2_option * option) {
  free(option);
}

c_fn void nghttp2_option_set_no_auto_window_update(nghttp2_option * option, int val) {
  option->opt_set_mask |= 1U;
  option->no_auto_window_update = val;
}

c_fn void nghttp2_option_set_peer_max_concurrent_streams(nghttp2_option * option, uint32_t val) {
  option->opt_set_mask |= 2U;
  option->peer_max_concurrent_streams = val;
}

c_fn void nghttp2_option_set_no_recv_client_magic(nghttp2_option * option, int val) {
  option->opt_set_mask |= 4U;
  option->no_recv_client_magic = val;
}

c_fn void nghttp2_option_set_no_http_messaging(nghttp2_option * option, int val) {
  option->opt_set_mask |= 8U;
  option->no_http_messaging = val;
}

c_fn void nghttp2_option_set_max_reserved_remote_streams(nghttp2_option * option, uint32_t val) {
  option->opt_set_mask |= 16U;
  option->max_reserved_remote_streams = val;
}

c_fn static void set_ext_type(uint8_t * ext_types, uint8_t type) {
  ext_types[type / 8] = (uint8_t)(ext_types[type / 8] | (1 << (type & 7)));
}

c_fn void nghttp2_option_set_user_recv_extension_type(nghttp2_option * option, uint8_t type) {
  if (type < 10) {
    return;
  }
  option->opt_set_mask |= 32U;
  set_ext_type(option->user_recv_ext_types, type);
}

c_fn void nghttp2_option_set_builtin_recv_extension_type(nghttp2_option * option, uint8_t type) {
  switch (type) {
  case NGHTTP2_ALTSVC:
    option->opt_set_mask |= 128U;
  option->builtin_recv_ext_types |= 1U;
  return;
  case NGHTTP2_ORIGIN:
    option->opt_set_mask |= 128U;
  option->builtin_recv_ext_types |= 2U;
  return;
  case NGHTTP2_PRIORITY_UPDATE:
    option->opt_set_mask |= 128U;
  option->builtin_recv_ext_types |= 4U;
  return;
  default:
    return;
  }
}

c_fn void nghttp2_option_set_no_auto_ping_ack(nghttp2_option * option, int val) {
  option->opt_set_mask |= 64U;
  option->no_auto_ping_ack = val;
}

c_fn void nghttp2_option_set_max_send_header_block_length(nghttp2_option * option, size_t val) {
  option->opt_set_mask |= 256U;
  option->max_send_header_block_length = val;
}

c_fn void nghttp2_option_set_max_deflate_dynamic_table_size(nghttp2_option * option, size_t val) {
  option->opt_set_mask |= 512U;
  option->max_deflate_dynamic_table_size = val;
}

c_fn void nghttp2_option_set_no_closed_streams(nghttp2_option * option, int val) {
  option->opt_set_mask |= 1024U;
  option->no_closed_streams = val;
}

c_fn void nghttp2_option_set_max_outbound_ack(nghttp2_option * option, size_t val) {
  option->opt_set_mask |= 2048U;
  option->max_outbound_ack = val;
}

c_fn void nghttp2_option_set_max_settings(nghttp2_option * option, size_t val) {
  option->opt_set_mask |= 4096U;
  option->max_settings = val;
}

c_fn void nghttp2_option_set_server_fallback_rfc7540_priorities(nghttp2_option * option, int val) {
  option->opt_set_mask |= 8192U;
  option->server_fallback_rfc7540_priorities = val;
}

c_fn void nghttp2_option_set_no_rfc9113_leading_and_trailing_ws_validation(nghttp2_option * option, int val) {
  option->opt_set_mask |= 16384U;
  option->no_rfc9113_leading_and_trailing_ws_validation = val;
}

c_fn void nghttp2_option_set_stream_reset_rate_limit(nghttp2_option * option, uint64_t burst, uint64_t rate) {
  option->opt_set_mask |= 32768U;
  option->stream_reset_burst = burst;
  option->stream_reset_rate = rate;
}

c_fn void nghttp2_option_set_max_continuations(nghttp2_option * option, size_t val) {
  option->opt_set_mask |= 65536U;
  option->max_continuations = val;
}

c_fn void nghttp2_option_set_glitch_rate_limit(nghttp2_option * option, uint64_t burst, uint64_t rate) {
  option->opt_set_mask |= 131072U;
  option->glitch_burst = burst;
  option->glitch_rate = rate;
}

c_fn void nghttp2_option_set_max_outbound_queue_size(nghttp2_option * option, size_t val) {
  option->opt_set_mask |= 262144U;
  option->max_outbound_queue_size = val;
}

c_tu_end optionTU

end Nghttp2.Lib.Option
