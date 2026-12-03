import C99.DSL
import Nghttp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp2.Lib.Session

open C99 C99.Spec

c_spec_lib C99.Spec
c_spec_pred readable [m] := C99.Spec.Readable
c_spec_pred struct_cell [tags, owned, m] := Nghttp2.Spec.StructCell
c_spec_pred field_init [tags, m] := Nghttp2.Spec.FieldInit
c_spec_pred field_init_post [tags, m'] := Nghttp2.Spec.FieldInit
c_spec_pred field_eq [tags, m'] := Nghttp2.Spec.FieldEq

c_tu_begin sessionTU "lib/nghttp2_session.c"

c_include "stdarg.h"


c_typedef unsigned long size_t;

c_typedef signed char __int8_t;

c_typedef unsigned char __uint8_t;

c_typedef short __int16_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef long __ssize_t;

c_typedef __ssize_t ssize_t;

c_typedef __int8_t int8_t;

c_typedef __int16_t int16_t;

c_typedef __int32_t int32_t;

c_typedef __int64_t int64_t;

c_pp "extern void abort(void) __attribute__((nothrow, cold, noreturn));"
c_proto extern void abort(void);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct __va_list_tag;

c_typedef long ptrdiff_t;

c_typedef ptrdiff_t nghttp2_ssize;

c_fwd struct nghttp2_session;

c_typedef struct nghttp2_session nghttp2_session;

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

c_fwd struct nghttp2_rcbuf;

c_typedef struct nghttp2_rcbuf nghttp2_rcbuf;

c_typedef struct {
  uint8_t * name;
  uint8_t * value;
  size_t namelen;
  size_t valuelen;
  uint8_t flags;
} nghttp2_nv;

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

c_enum {
  NGHTTP2_FLAG_NONE = 0,
  NGHTTP2_FLAG_END_STREAM = 1,
  NGHTTP2_FLAG_END_HEADERS = 4,
  NGHTTP2_FLAG_ACK = 1,
  NGHTTP2_FLAG_PADDED = 8,
  NGHTTP2_FLAG_PRIORITY = 32
};

c_typedef enum { NGHTTP2_SETTINGS_HEADER_TABLE_SIZE = 1, NGHTTP2_SETTINGS_ENABLE_PUSH = 2, NGHTTP2_SETTINGS_MAX_CONCURRENT_STREAMS = 3, NGHTTP2_SETTINGS_INITIAL_WINDOW_SIZE = 4, NGHTTP2_SETTINGS_MAX_FRAME_SIZE = 5, NGHTTP2_SETTINGS_MAX_HEADER_LIST_SIZE = 6, NGHTTP2_SETTINGS_ENABLE_CONNECT_PROTOCOL = 8, NGHTTP2_SETTINGS_NO_RFC7540_PRIORITIES = 9 } nghttp2_settings_id;

c_enum {
  NGHTTP2_NO_ERROR = 0,
  NGHTTP2_PROTOCOL_ERROR = 1,
  NGHTTP2_INTERNAL_ERROR = 2,
  NGHTTP2_FLOW_CONTROL_ERROR = 3,
  NGHTTP2_SETTINGS_TIMEOUT = 4,
  NGHTTP2_STREAM_CLOSED = 5,
  NGHTTP2_FRAME_SIZE_ERROR = 6,
  NGHTTP2_REFUSED_STREAM = 7,
  NGHTTP2_CANCEL = 8,
  NGHTTP2_COMPRESSION_ERROR = 9,
  NGHTTP2_CONNECT_ERROR = 10,
  NGHTTP2_ENHANCE_YOUR_CALM = 11,
  NGHTTP2_INADEQUATE_SECURITY = 12,
  NGHTTP2_HTTP_1_1_REQUIRED = 13
};

c_typedef struct {
  size_t length;
  int32_t stream_id;
  uint8_t type;
  uint8_t flags;
  uint8_t reserved;
} nghttp2_frame_hd;

c_typedef union {
  int fd;
  void * ptr;
} nghttp2_data_source;

c_enum { NGHTTP2_DATA_FLAG_NONE = 0, NGHTTP2_DATA_FLAG_EOF = 1, NGHTTP2_DATA_FLAG_NO_END_STREAM = 2, NGHTTP2_DATA_FLAG_NO_COPY = 4 };

c_typedef ssize_t (*nghttp2_data_source_read_callback)(nghttp2_session *, int32_t, uint8_t *, size_t, uint32_t *, nghttp2_data_source *, void *);

c_typedef nghttp2_ssize (*nghttp2_data_source_read_callback2)(nghttp2_session *, int32_t, uint8_t *, size_t, uint32_t *, nghttp2_data_source *, void *);

c_typedef struct {
  nghttp2_data_source source;
  nghttp2_data_source_read_callback read_callback;
} nghttp2_data_provider;

c_typedef struct {
  nghttp2_data_source source;
  nghttp2_data_source_read_callback2 read_callback;
} nghttp2_data_provider2;

c_typedef struct {
  nghttp2_frame_hd hd;
  size_t padlen;
} nghttp2_data;

c_typedef enum { NGHTTP2_HCAT_REQUEST = 0, NGHTTP2_HCAT_RESPONSE = 1, NGHTTP2_HCAT_PUSH_RESPONSE = 2, NGHTTP2_HCAT_HEADERS = 3 } nghttp2_headers_category;

c_typedef struct {
  int32_t stream_id;
  int32_t weight;
  uint8_t exclusive;
} nghttp2_priority_spec;

c_typedef struct {
  nghttp2_frame_hd hd;
  size_t padlen;
  nghttp2_priority_spec pri_spec;
  nghttp2_nv * nva;
  size_t nvlen;
  nghttp2_headers_category cat;
} nghttp2_headers;

c_typedef struct {
  nghttp2_frame_hd hd;
  nghttp2_priority_spec pri_spec;
} nghttp2_priority;

c_typedef struct {
  nghttp2_frame_hd hd;
  uint32_t error_code;
} nghttp2_rst_stream;

c_typedef struct {
  int32_t settings_id;
  uint32_t value;
} nghttp2_settings_entry;

c_typedef struct {
  nghttp2_frame_hd hd;
  size_t niv;
  nghttp2_settings_entry * iv;
} nghttp2_settings;

c_typedef struct {
  nghttp2_frame_hd hd;
  size_t padlen;
  nghttp2_nv * nva;
  size_t nvlen;
  int32_t promised_stream_id;
  uint8_t reserved;
} nghttp2_push_promise;

c_typedef struct {
  nghttp2_frame_hd hd;
  uint8_t opaque_data[8];
} nghttp2_ping;

c_typedef struct {
  nghttp2_frame_hd hd;
  int32_t last_stream_id;
  uint32_t error_code;
  uint8_t * opaque_data;
  size_t opaque_data_len;
  uint8_t reserved;
} nghttp2_goaway;

c_typedef struct {
  nghttp2_frame_hd hd;
  int32_t window_size_increment;
  uint8_t reserved;
} nghttp2_window_update;

c_typedef struct {
  nghttp2_frame_hd hd;
  void * payload;
} nghttp2_extension;

c_typedef union {
  nghttp2_frame_hd hd;
  nghttp2_data data;
  nghttp2_headers headers;
  nghttp2_priority priority;
  nghttp2_rst_stream rst_stream;
  nghttp2_settings settings;
  nghttp2_push_promise push_promise;
  nghttp2_ping ping;
  nghttp2_goaway goaway;
  nghttp2_window_update window_update;
  nghttp2_extension ext;
} nghttp2_frame;

c_typedef ssize_t (*nghttp2_send_callback)(nghttp2_session *, const uint8_t *, size_t, int, void *);

c_typedef nghttp2_ssize (*nghttp2_send_callback2)(nghttp2_session *, const uint8_t *, size_t, int, void *);

c_typedef int (*nghttp2_send_data_callback)(nghttp2_session *, nghttp2_frame *, const uint8_t *, size_t, nghttp2_data_source *, void *);

c_typedef ssize_t (*nghttp2_recv_callback)(nghttp2_session *, uint8_t *, size_t, int, void *);

c_typedef nghttp2_ssize (*nghttp2_recv_callback2)(nghttp2_session *, uint8_t *, size_t, int, void *);

c_typedef int (*nghttp2_on_frame_recv_callback)(nghttp2_session *, const nghttp2_frame *, void *);

c_typedef int (*nghttp2_on_invalid_frame_recv_callback)(nghttp2_session *, const nghttp2_frame *, int, void *);

c_typedef int (*nghttp2_on_data_chunk_recv_callback)(nghttp2_session *, uint8_t, int32_t, const uint8_t *, size_t, void *);

c_typedef int (*nghttp2_before_frame_send_callback)(nghttp2_session *, const nghttp2_frame *, void *);

c_typedef int (*nghttp2_on_frame_send_callback)(nghttp2_session *, const nghttp2_frame *, void *);

c_typedef int (*nghttp2_on_frame_not_send_callback)(nghttp2_session *, const nghttp2_frame *, int, void *);

c_typedef int (*nghttp2_on_stream_close_callback)(nghttp2_session *, int32_t, uint32_t, void *);

c_typedef int (*nghttp2_on_begin_headers_callback)(nghttp2_session *, const nghttp2_frame *, void *);

c_typedef int (*nghttp2_on_header_callback)(nghttp2_session *, const nghttp2_frame *, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t, void *);

c_typedef int (*nghttp2_on_header_callback2)(nghttp2_session *, const nghttp2_frame *, nghttp2_rcbuf *, nghttp2_rcbuf *, uint8_t, void *);

c_typedef int (*nghttp2_on_invalid_header_callback)(nghttp2_session *, const nghttp2_frame *, const uint8_t *, size_t, const uint8_t *, size_t, uint8_t, void *);

c_typedef int (*nghttp2_on_invalid_header_callback2)(nghttp2_session *, const nghttp2_frame *, nghttp2_rcbuf *, nghttp2_rcbuf *, uint8_t, void *);

c_typedef ssize_t (*nghttp2_select_padding_callback)(nghttp2_session *, const nghttp2_frame *, size_t, void *);

c_typedef nghttp2_ssize (*nghttp2_select_padding_callback2)(nghttp2_session *, const nghttp2_frame *, size_t, void *);

c_typedef ssize_t (*nghttp2_data_source_read_length_callback)(nghttp2_session *, uint8_t, int32_t, int32_t, int32_t, uint32_t, void *);

c_typedef nghttp2_ssize (*nghttp2_data_source_read_length_callback2)(nghttp2_session *, uint8_t, int32_t, int32_t, int32_t, uint32_t, void *);

c_typedef int (*nghttp2_on_begin_frame_callback)(nghttp2_session *, const nghttp2_frame_hd *, void *);

c_typedef int (*nghttp2_on_extension_chunk_recv_callback)(nghttp2_session *, const nghttp2_frame_hd *, const uint8_t *, size_t, void *);

c_typedef int (*nghttp2_unpack_extension_callback)(nghttp2_session *, void * *, const nghttp2_frame_hd *, void *);

c_typedef ssize_t (*nghttp2_pack_extension_callback)(nghttp2_session *, uint8_t *, size_t, const nghttp2_frame *, void *);

c_typedef nghttp2_ssize (*nghttp2_pack_extension_callback2)(nghttp2_session *, uint8_t *, size_t, const nghttp2_frame *, void *);

c_typedef int (*nghttp2_error_callback)(nghttp2_session *, const char *, size_t, void *);

c_typedef int (*nghttp2_error_callback2)(nghttp2_session *, int, const char *, size_t, void *);

c_typedef void (*nghttp2_rand_callback)(uint8_t *, size_t);

c_fwd struct nghttp2_session_callbacks;

c_typedef struct nghttp2_session_callbacks nghttp2_session_callbacks;

c_typedef void * (*nghttp2_malloc)(size_t, void *);

c_typedef void (*nghttp2_free)(void *, void *);

c_typedef void * (*nghttp2_calloc)(size_t, size_t, void *);

c_typedef void * (*nghttp2_realloc)(void *, size_t, void *);

c_typedef struct {
  void * mem_user_data;
  nghttp2_malloc malloc;
  nghttp2_free free;
  nghttp2_calloc calloc;
  nghttp2_realloc realloc;
} nghttp2_mem;

c_fwd struct nghttp2_option;

c_typedef struct nghttp2_option nghttp2_option;

c_proto int nghttp2_session_client_new(nghttp2_session * * session_ptr, const nghttp2_session_callbacks * callbacks, void * user_data);

c_proto int nghttp2_session_server_new(nghttp2_session * * session_ptr, const nghttp2_session_callbacks * callbacks, void * user_data);

c_proto int nghttp2_session_client_new2(nghttp2_session * * session_ptr, const nghttp2_session_callbacks * callbacks, void * user_data, const nghttp2_option * option);

c_proto int nghttp2_session_server_new2(nghttp2_session * * session_ptr, const nghttp2_session_callbacks * callbacks, void * user_data, const nghttp2_option * option);

c_proto int nghttp2_session_client_new3(nghttp2_session * * session_ptr, const nghttp2_session_callbacks * callbacks, void * user_data, const nghttp2_option * option, nghttp2_mem * mem);

c_proto int nghttp2_session_server_new3(nghttp2_session * * session_ptr, const nghttp2_session_callbacks * callbacks, void * user_data, const nghttp2_option * option, nghttp2_mem * mem);

c_proto void nghttp2_session_del(nghttp2_session * session);

c_proto int nghttp2_session_send(nghttp2_session * session);

c_proto ssize_t nghttp2_session_mem_send(nghttp2_session * session, const uint8_t * * data_ptr);

c_proto nghttp2_ssize nghttp2_session_mem_send2(nghttp2_session * session, const uint8_t * * data_ptr);

c_proto int nghttp2_session_recv(nghttp2_session * session);

c_proto ssize_t nghttp2_session_mem_recv(nghttp2_session * session, const uint8_t * in, size_t inlen);

c_proto nghttp2_ssize nghttp2_session_mem_recv2(nghttp2_session * session, const uint8_t * in, size_t inlen);

c_proto int nghttp2_session_resume_data(nghttp2_session * session, int32_t stream_id);

c_proto int nghttp2_session_want_read(nghttp2_session * session);

c_proto int nghttp2_session_want_write(nghttp2_session * session);

c_proto void * nghttp2_session_get_stream_user_data(nghttp2_session * session, int32_t stream_id);

c_proto int nghttp2_session_set_stream_user_data(nghttp2_session * session, int32_t stream_id, void * stream_user_data);

c_proto void nghttp2_session_set_user_data(nghttp2_session * session, void * user_data);

c_proto size_t nghttp2_session_get_outbound_queue_size(nghttp2_session * session);

c_proto int32_t nghttp2_session_get_stream_effective_recv_data_length(nghttp2_session * session, int32_t stream_id);

c_proto int32_t nghttp2_session_get_stream_effective_local_window_size(nghttp2_session * session, int32_t stream_id);

c_proto int32_t nghttp2_session_get_stream_local_window_size(nghttp2_session * session, int32_t stream_id);

c_proto int32_t nghttp2_session_get_effective_recv_data_length(nghttp2_session * session);

c_proto int32_t nghttp2_session_get_effective_local_window_size(nghttp2_session * session);

c_proto int32_t nghttp2_session_get_local_window_size(nghttp2_session * session);

c_proto int32_t nghttp2_session_get_stream_remote_window_size(nghttp2_session * session, int32_t stream_id);

c_proto int32_t nghttp2_session_get_remote_window_size(nghttp2_session * session);

c_proto int nghttp2_session_get_stream_local_close(nghttp2_session * session, int32_t stream_id);

c_proto int nghttp2_session_get_stream_remote_close(nghttp2_session * session, int32_t stream_id);

c_proto size_t nghttp2_session_get_hd_inflate_dynamic_table_size(nghttp2_session * session);

c_proto size_t nghttp2_session_get_hd_deflate_dynamic_table_size(nghttp2_session * session);

c_proto int nghttp2_session_terminate_session(nghttp2_session * session, uint32_t error_code);

c_proto int nghttp2_session_terminate_session2(nghttp2_session * session, int32_t last_stream_id, uint32_t error_code);

c_proto uint32_t nghttp2_session_get_remote_settings(nghttp2_session * session, nghttp2_settings_id id);

c_proto uint32_t nghttp2_session_get_local_settings(nghttp2_session * session, nghttp2_settings_id id);

c_proto int nghttp2_session_set_next_stream_id(nghttp2_session * session, int32_t next_stream_id);

c_proto uint32_t nghttp2_session_get_next_stream_id(nghttp2_session * session);

c_proto int nghttp2_session_consume(nghttp2_session * session, int32_t stream_id, size_t size);

c_proto int nghttp2_session_consume_connection(nghttp2_session * session, size_t size);

c_proto int nghttp2_session_consume_stream(nghttp2_session * session, int32_t stream_id, size_t size);

c_proto int nghttp2_session_change_stream_priority(nghttp2_session * session, int32_t stream_id, const nghttp2_priority_spec * pri_spec);

c_proto int nghttp2_session_create_idle_stream(nghttp2_session * session, int32_t stream_id, const nghttp2_priority_spec * pri_spec);

c_proto int nghttp2_session_upgrade(nghttp2_session * session, const uint8_t * settings_payload, size_t settings_payloadlen, void * stream_user_data);

c_proto int nghttp2_session_upgrade2(nghttp2_session * session, const uint8_t * settings_payload, size_t settings_payloadlen, int head_request, void * stream_user_data);

c_struct nghttp2_extpri {
  uint32_t urgency;
  int inc;
};

c_typedef struct nghttp2_extpri nghttp2_extpri;

c_proto int nghttp2_submit_settings(nghttp2_session * session, uint8_t flags, const nghttp2_settings_entry * iv, size_t niv);

c_proto int32_t nghttp2_session_get_last_proc_stream_id(nghttp2_session * session);

c_proto int nghttp2_session_check_request_allowed(nghttp2_session * session);

c_proto int nghttp2_session_check_server_session(nghttp2_session * session);

c_typedef struct {
  uint8_t * origin;
  size_t origin_len;
  uint8_t * field_value;
  size_t field_value_len;
} nghttp2_ext_altsvc;

c_typedef struct {
  uint8_t * origin;
  size_t origin_len;
} nghttp2_origin_entry;

c_typedef struct {
  size_t nov;
  nghttp2_origin_entry * ov;
} nghttp2_ext_origin;

c_typedef struct {
  int32_t stream_id;
  uint8_t * field_value;
  size_t field_value_len;
} nghttp2_ext_priority_update;

c_proto int nghttp2_session_change_extpri_stream_priority(nghttp2_session * session, int32_t stream_id, const nghttp2_extpri * extpri, int ignore_client_signal);

c_proto int nghttp2_session_get_extpri_stream_priority(nghttp2_session * session, nghttp2_extpri * extpri, int32_t stream_id);

c_proto int nghttp2_is_fatal(int lib_error_code);

c_fwd struct nghttp2_hd_deflater;

c_typedef struct nghttp2_hd_deflater nghttp2_hd_deflater;

c_proto int nghttp2_hd_deflate_change_table_size(nghttp2_hd_deflater * deflater, size_t settings_max_dynamic_table_size);

c_proto size_t nghttp2_hd_deflate_bound(nghttp2_hd_deflater * deflater, const nghttp2_nv * nva, size_t nvlen);

c_proto size_t nghttp2_hd_deflate_get_dynamic_table_size(nghttp2_hd_deflater * deflater);

c_fwd struct nghttp2_hd_inflater;

c_typedef struct nghttp2_hd_inflater nghttp2_hd_inflater;

c_proto int nghttp2_hd_inflate_change_table_size(nghttp2_hd_inflater * inflater, size_t settings_max_dynamic_table_size);

c_enum { NGHTTP2_HD_INFLATE_NONE = 0, NGHTTP2_HD_INFLATE_FINAL = 1, NGHTTP2_HD_INFLATE_EMIT = 2 };

c_proto int nghttp2_hd_inflate_end_headers(nghttp2_hd_inflater * inflater);

c_proto size_t nghttp2_hd_inflate_get_dynamic_table_size(nghttp2_hd_inflater * inflater);

c_fwd struct nghttp2_stream;

c_typedef struct nghttp2_stream nghttp2_stream;

c_proto nghttp2_stream * nghttp2_session_find_stream(nghttp2_session * session, int32_t stream_id);

c_proto nghttp2_stream * nghttp2_session_get_root_stream(nghttp2_session * session);

c_proto nghttp2_mem * nghttp2_mem_default(void);

c_proto void * nghttp2_mem_malloc(nghttp2_mem * mem, size_t size);

c_proto void nghttp2_mem_free(nghttp2_mem * mem, void * ptr);

c_proto void * nghttp2_mem_calloc(nghttp2_mem * mem, size_t nmemb, size_t size);

c_typedef uint64_t nghttp2_map_key_type;

c_struct nghttp2_map {
  nghttp2_map_key_type * keys;
  size_t * psl;
  void * * data;
  nghttp2_mem * mem;
  uint64_t seed;
  size_t size;
  size_t hashbits;
};

c_typedef struct nghttp2_map nghttp2_map;

c_proto void nghttp2_map_init(nghttp2_map * map, uint64_t seed, nghttp2_mem * mem);

c_proto void nghttp2_map_free(nghttp2_map * map);

c_proto int nghttp2_map_insert(nghttp2_map * map, nghttp2_map_key_type key, void * data);

c_proto void * nghttp2_map_find(const nghttp2_map * map, nghttp2_map_key_type key);

c_proto int nghttp2_map_remove(nghttp2_map * map, nghttp2_map_key_type key);

c_proto size_t nghttp2_map_size(const nghttp2_map * map);

c_proto int nghttp2_map_each(const nghttp2_map * map, int (*func)(void *, void *), void * ptr);

c_typedef struct {
  uint16_t fstate;
  uint8_t flags;
} nghttp2_hd_huff_decode_context;

c_fn static inline size_t nghttp2_huff_estimate_decode_length(size_t len) {
  return len * 8 / 5;
}

c_typedef int (*nghttp2_less)(const void *, const void *);

c_enum {
  NGHTTP2_ERR_IGN_HEADER_BLOCK = -103,
  NGHTTP2_ERR_IGN_PAYLOAD = -104,
  NGHTTP2_ERR_IGN_HTTP_HEADER = -105,
  NGHTTP2_ERR_REMOVE_HTTP_HEADER = -106,
  NGHTTP2_ERR_PUSH_CANCEL = -107
};

c_typedef struct {
  uint8_t * begin;
  uint8_t * end;
  uint8_t * pos;
  uint8_t * last;
  uint8_t * mark;
} nghttp2_buf;

c_proto void nghttp2_buf_init(nghttp2_buf * buf);

c_proto void nghttp2_buf_free(nghttp2_buf * buf, nghttp2_mem * mem);

c_proto void nghttp2_buf_reset(nghttp2_buf * buf);

c_proto void nghttp2_buf_wrap_init(nghttp2_buf * buf, uint8_t * begin, size_t len);

c_fwd struct nghttp2_buf_chain;

c_typedef struct nghttp2_buf_chain nghttp2_buf_chain;

c_struct nghttp2_buf_chain {
  nghttp2_buf_chain * next;
  nghttp2_buf buf;
};

c_typedef struct {
  nghttp2_buf_chain * head;
  nghttp2_buf_chain * cur;
  nghttp2_mem * mem;
  size_t chunk_length;
  size_t max_chunk;
  size_t chunk_used;
  size_t chunk_keep;
  size_t offset;
} nghttp2_bufs;

c_proto int nghttp2_bufs_init3(nghttp2_bufs * bufs, size_t chunk_length, size_t max_chunk, size_t chunk_keep, size_t offset, nghttp2_mem * mem);

c_proto void nghttp2_bufs_free(nghttp2_bufs * bufs);

c_proto int nghttp2_bufs_realloc(nghttp2_bufs * bufs, size_t chunk_length);

c_proto int nghttp2_bufs_add(nghttp2_bufs * bufs, const void * data, size_t len);

c_proto void nghttp2_bufs_reset(nghttp2_bufs * bufs);

c_proto int nghttp2_bufs_next_present(nghttp2_bufs * bufs);

c_struct nghttp2_rcbuf {
  void * mem_user_data;
  nghttp2_free free;
  uint8_t * base;
  size_t len;
  int32_t ref;
};

c_fwd struct nghttp2_hd_entry;

c_typedef struct nghttp2_hd_entry nghttp2_hd_entry;

c_typedef struct {
  nghttp2_rcbuf * name;
  nghttp2_rcbuf * value;
  int32_t token;
  uint8_t flags;
} nghttp2_hd_nv;

c_struct nghttp2_hd_entry {
  nghttp2_hd_nv nv;
  nghttp2_nv cnv;
  nghttp2_hd_entry * next;
  uint32_t seq;
  uint32_t hash;
};

c_typedef struct {
  nghttp2_hd_entry * * buffer;
  size_t mask;
  size_t first;
  size_t len;
} nghttp2_hd_ringbuf;

c_typedef enum { NGHTTP2_HD_OPCODE_NONE, NGHTTP2_HD_OPCODE_INDEXED, NGHTTP2_HD_OPCODE_NEWNAME, NGHTTP2_HD_OPCODE_INDNAME } nghttp2_hd_opcode;

c_typedef enum { NGHTTP2_HD_STATE_EXPECT_TABLE_SIZE, NGHTTP2_HD_STATE_INFLATE_START, NGHTTP2_HD_STATE_OPCODE, NGHTTP2_HD_STATE_READ_TABLE_SIZE, NGHTTP2_HD_STATE_READ_INDEX, NGHTTP2_HD_STATE_NEWNAME_CHECK_NAMELEN, NGHTTP2_HD_STATE_NEWNAME_READ_NAMELEN, NGHTTP2_HD_STATE_NEWNAME_READ_NAMEHUFF, NGHTTP2_HD_STATE_NEWNAME_READ_NAME, NGHTTP2_HD_STATE_CHECK_VALUELEN, NGHTTP2_HD_STATE_READ_VALUELEN, NGHTTP2_HD_STATE_READ_VALUEHUFF, NGHTTP2_HD_STATE_READ_VALUE } nghttp2_hd_inflate_state;

c_typedef struct {
  nghttp2_hd_ringbuf hd_table;
  nghttp2_mem * mem;
  size_t hd_table_bufsize;
  size_t hd_table_bufsize_max;
  uint32_t next_seq;
  uint8_t bad;
} nghttp2_hd_context;

c_typedef struct {
  nghttp2_hd_entry * table[128];
} nghttp2_hd_map;

c_struct nghttp2_hd_deflater {
  nghttp2_hd_context ctx;
  nghttp2_hd_map map;
  size_t deflate_hd_table_bufsize_max;
  size_t min_hd_table_bufsize_max;
  uint8_t notify_table_size_change;
};

c_struct nghttp2_hd_inflater {
  nghttp2_hd_context ctx;
  nghttp2_hd_huff_decode_context huff_decode_ctx;
  nghttp2_buf namebuf;
  nghttp2_buf valuebuf;
  nghttp2_rcbuf * namercbuf;
  nghttp2_rcbuf * valuercbuf;
  nghttp2_rcbuf * nv_name_keep;
  nghttp2_rcbuf * nv_value_keep;
  size_t left;
  size_t index;
  size_t settings_hd_table_bufsize_max;
  size_t min_hd_table_bufsize_max;
  size_t shift;
  nghttp2_hd_opcode opcode;
  nghttp2_hd_inflate_state state;
  uint8_t huffman_encoded;
  uint8_t index_required;
  uint8_t no_index;
};

c_proto int nghttp2_hd_deflate_init2(nghttp2_hd_deflater * deflater, size_t max_deflate_dynamic_table_size, nghttp2_mem * mem);

c_proto void nghttp2_hd_deflate_free(nghttp2_hd_deflater * deflater);

c_proto int nghttp2_hd_inflate_init(nghttp2_hd_inflater * inflater, nghttp2_mem * mem);

c_proto void nghttp2_hd_inflate_free(nghttp2_hd_inflater * inflater);

c_proto nghttp2_ssize nghttp2_hd_inflate_hd_nv(nghttp2_hd_inflater * inflater, nghttp2_hd_nv * nv_out, int * inflate_flags, const uint8_t * in, size_t inlen, int in_final);

c_typedef union {
  nghttp2_ext_altsvc altsvc;
  nghttp2_ext_origin origin;
  nghttp2_ext_priority_update priority_update;
} nghttp2_ext_frame_payload;

c_proto void nghttp2_frame_pack_frame_hd(uint8_t * buf, const nghttp2_frame_hd * hd);

c_proto void nghttp2_frame_unpack_frame_hd(nghttp2_frame_hd * hd, const uint8_t * buf);

c_proto void nghttp2_frame_hd_init(nghttp2_frame_hd * hd, size_t length, uint8_t type, uint8_t flags, int32_t stream_id);

c_proto size_t nghttp2_frame_priority_len(uint8_t flags);

c_proto int nghttp2_frame_pack_headers(nghttp2_bufs * bufs, nghttp2_headers * frame, nghttp2_hd_deflater * deflater);

c_proto void nghttp2_frame_unpack_headers_payload(nghttp2_headers * frame, const uint8_t * payload);

c_proto void nghttp2_frame_pack_priority(nghttp2_bufs * bufs, nghttp2_priority * frame);

c_proto void nghttp2_frame_pack_rst_stream(nghttp2_bufs * bufs, nghttp2_rst_stream * frame);

c_proto void nghttp2_frame_unpack_rst_stream_payload(nghttp2_rst_stream * frame, const uint8_t * payload);

c_proto int nghttp2_frame_pack_settings(nghttp2_bufs * bufs, nghttp2_settings * frame);

c_proto void nghttp2_frame_unpack_settings_entry(nghttp2_settings_entry * iv, const uint8_t * payload);

c_proto void nghttp2_frame_unpack_settings_payload(nghttp2_settings * frame, nghttp2_settings_entry * iv, size_t niv);

c_proto int nghttp2_frame_unpack_settings_payload2(nghttp2_settings_entry * * iv_ptr, size_t * niv_ptr, const uint8_t * payload, size_t payloadlen, nghttp2_mem * mem);

c_proto int nghttp2_frame_pack_push_promise(nghttp2_bufs * bufs, nghttp2_push_promise * frame, nghttp2_hd_deflater * deflater);

c_proto void nghttp2_frame_unpack_push_promise_payload(nghttp2_push_promise * frame, const uint8_t * payload);

c_proto void nghttp2_frame_pack_ping(nghttp2_bufs * bufs, nghttp2_ping * frame);

c_proto void nghttp2_frame_unpack_ping_payload(nghttp2_ping * frame, const uint8_t * payload);

c_proto int nghttp2_frame_pack_goaway(nghttp2_bufs * bufs, nghttp2_goaway * frame);

c_proto void nghttp2_frame_unpack_goaway_payload(nghttp2_goaway * frame, const uint8_t * payload, uint8_t * var_gift_payload, size_t var_gift_payloadlen);

c_proto void nghttp2_frame_pack_window_update(nghttp2_bufs * bufs, nghttp2_window_update * frame);

c_proto void nghttp2_frame_unpack_window_update_payload(nghttp2_window_update * frame, const uint8_t * payload);

c_proto void nghttp2_frame_pack_altsvc(nghttp2_bufs * bufs, nghttp2_extension * ext);

c_proto void nghttp2_frame_unpack_altsvc_payload(nghttp2_extension * frame, size_t origin_len, uint8_t * payload, size_t payloadlen);

c_proto int nghttp2_frame_pack_origin(nghttp2_bufs * bufs, nghttp2_extension * ext);

c_proto int nghttp2_frame_unpack_origin_payload(nghttp2_extension * frame, const uint8_t * payload, size_t payloadlen, nghttp2_mem * mem);

c_proto void nghttp2_frame_pack_priority_update(nghttp2_bufs * bufs, nghttp2_extension * ext);

c_proto void nghttp2_frame_unpack_priority_update_payload(nghttp2_extension * frame, uint8_t * payload, size_t payloadlen);

c_proto void nghttp2_frame_headers_free(nghttp2_headers * frame, nghttp2_mem * mem);

c_proto void nghttp2_frame_priority_free(nghttp2_priority * frame);

c_proto void nghttp2_frame_rst_stream_init(nghttp2_rst_stream * frame, int32_t stream_id, uint32_t error_code);

c_proto void nghttp2_frame_rst_stream_free(nghttp2_rst_stream * frame);

c_proto void nghttp2_frame_push_promise_free(nghttp2_push_promise * frame, nghttp2_mem * mem);

c_proto void nghttp2_frame_settings_init(nghttp2_settings * frame, uint8_t flags, nghttp2_settings_entry * iv, size_t niv);

c_proto void nghttp2_frame_settings_free(nghttp2_settings * frame, nghttp2_mem * mem);

c_proto void nghttp2_frame_ping_init(nghttp2_ping * frame, uint8_t flags, const uint8_t * opque_data);

c_proto void nghttp2_frame_ping_free(nghttp2_ping * frame);

c_proto void nghttp2_frame_goaway_init(nghttp2_goaway * frame, int32_t last_stream_id, uint32_t error_code, uint8_t * opaque_data, size_t opaque_data_len);

c_proto void nghttp2_frame_goaway_free(nghttp2_goaway * frame, nghttp2_mem * mem);

c_proto void nghttp2_frame_window_update_init(nghttp2_window_update * frame, uint8_t flags, int32_t stream_id, int32_t window_size_increment);

c_proto void nghttp2_frame_window_update_free(nghttp2_window_update * frame);

c_proto void nghttp2_frame_extension_free(nghttp2_extension * frame);

c_proto void nghttp2_frame_altsvc_free(nghttp2_extension * frame, nghttp2_mem * mem);

c_proto void nghttp2_frame_origin_free(nghttp2_extension * frame, nghttp2_mem * mem);

c_proto size_t nghttp2_frame_trail_padlen(nghttp2_frame * frame, size_t padlen);

c_proto nghttp2_settings_entry * nghttp2_frame_iv_copy(const nghttp2_settings_entry * iv, size_t niv, nghttp2_mem * mem);

c_proto int nghttp2_iv_check(const nghttp2_settings_entry * iv, size_t niv);

c_proto void nghttp2_frame_add_pad(nghttp2_bufs * bufs, nghttp2_frame_hd * hd, size_t padlen, int framehd_only);

c_struct nghttp2_data_provider_wrap {
  int version;
  union {
    nghttp2_data_provider v1;
    nghttp2_data_provider2 v2;
  } data_prd;
};

c_typedef struct nghttp2_data_provider_wrap nghttp2_data_provider_wrap;

c_proto int nghttp2_data_provider_wrap_contains_read_callback(const nghttp2_data_provider_wrap * dpw);

c_typedef struct {
  nghttp2_data_provider_wrap dpw;
  void * stream_user_data;
  uint32_t error_code;
  uint8_t canceled;
} nghttp2_headers_aux_data;

c_typedef struct {
  nghttp2_data_provider_wrap dpw;
  uint8_t flags;
  uint8_t eof;
  uint8_t no_copy;
} nghttp2_data_aux_data;

c_enum { NGHTTP2_GOAWAY_AUX_NONE = 0, NGHTTP2_GOAWAY_AUX_TERM_ON_SEND = 1, NGHTTP2_GOAWAY_AUX_SHUTDOWN_NOTICE = 2 };

c_typedef struct {
  uint8_t flags;
} nghttp2_goaway_aux_data;

c_typedef struct {
  uint8_t continue_without_stream;
} nghttp2_rst_stream_aux_data;

c_typedef struct {
  uint8_t builtin;
} nghttp2_ext_aux_data;

c_typedef union {
  nghttp2_data_aux_data data;
  nghttp2_headers_aux_data headers;
  nghttp2_goaway_aux_data goaway;
  nghttp2_rst_stream_aux_data rst_stream;
  nghttp2_ext_aux_data ext;
} nghttp2_aux_data;

c_fwd struct nghttp2_outbound_item;

c_typedef struct nghttp2_outbound_item nghttp2_outbound_item;

c_struct nghttp2_outbound_item {
  nghttp2_frame frame;
  nghttp2_ext_frame_payload ext_frame_payload;
  nghttp2_aux_data aux_data;
  uint64_t cycle;
  nghttp2_outbound_item * qnext;
  uint8_t queued;
};

c_proto void nghttp2_outbound_item_init(nghttp2_outbound_item * item);

c_proto void nghttp2_outbound_item_free(nghttp2_outbound_item * item, nghttp2_mem * mem);

c_typedef struct {
  nghttp2_outbound_item * head;
  nghttp2_outbound_item * tail;
  size_t n;
} nghttp2_outbound_queue;

c_proto void nghttp2_outbound_queue_push(nghttp2_outbound_queue * q, nghttp2_outbound_item * item);

c_proto void nghttp2_outbound_queue_pop(nghttp2_outbound_queue * q);

c_proto void nghttp2_outbound_queue_remove(nghttp2_outbound_queue * q, nghttp2_outbound_item * prev, nghttp2_outbound_item * item);

c_typedef struct {
  size_t index;
} nghttp2_pq_entry;

c_typedef struct {
  nghttp2_pq_entry * * q;
  nghttp2_mem * mem;
  size_t length;
  size_t capacity;
  nghttp2_less less;
} nghttp2_pq;

c_proto void nghttp2_pq_init(nghttp2_pq * pq, nghttp2_less less, nghttp2_mem * mem);

c_proto void nghttp2_pq_free(nghttp2_pq * pq);

c_proto int nghttp2_pq_push(nghttp2_pq * pq, nghttp2_pq_entry * item);

c_proto nghttp2_pq_entry * nghttp2_pq_top(nghttp2_pq * pq);

c_proto int nghttp2_pq_empty(nghttp2_pq * pq);

c_proto size_t nghttp2_pq_size(nghttp2_pq * pq);

c_proto void nghttp2_pq_remove(nghttp2_pq * pq, nghttp2_pq_entry * item);

c_typedef enum { NGHTTP2_STREAM_INITIAL, NGHTTP2_STREAM_OPENING, NGHTTP2_STREAM_OPENED, NGHTTP2_STREAM_CLOSING, NGHTTP2_STREAM_RESERVED, NGHTTP2_STREAM_IDLE } nghttp2_stream_state;

c_struct nghttp2_stream {
  nghttp2_stream_state state;
  nghttp2_pq_entry pq_entry;
  int64_t content_length;
  int64_t recv_content_length;
  uint64_t cycle;
  uint64_t seq;
  nghttp2_stream * closed_next;
  void * stream_user_data;
  nghttp2_outbound_item * item;
  size_t last_writelen;
  int32_t stream_id;
  int32_t remote_window_size;
  int32_t recv_window_size;
  int32_t consumed_size;
  int32_t recv_reduction;
  int32_t local_window_size;
  uint32_t pending_penalty;
  int32_t status_code;
  uint32_t http_flags;
  uint8_t flags;
  uint8_t shut_flags;
  uint8_t queued;
  uint8_t window_update_queued;
  uint8_t extpri;
  uint8_t http_extpri;
};

c_proto void nghttp2_stream_init(nghttp2_stream * stream, int32_t stream_id, uint8_t flags, nghttp2_stream_state initial_state, int32_t remote_initial_window_size, int32_t local_initial_window_size, void * stream_user_data);

c_proto void nghttp2_stream_free(nghttp2_stream * stream);

c_proto void nghttp2_stream_shutdown(nghttp2_stream * stream, uint8_t flag);

c_proto void nghttp2_stream_defer_item(nghttp2_stream * stream, uint8_t flags);

c_proto void nghttp2_stream_resume_deferred_item(nghttp2_stream * stream, uint8_t flags);

c_proto int nghttp2_stream_check_deferred_item(nghttp2_stream * stream);

c_proto int nghttp2_stream_check_deferred_by_flow_control(nghttp2_stream * stream);

c_proto int nghttp2_stream_update_remote_initial_window_size(nghttp2_stream * stream, int32_t new_initial_window_size, int32_t old_initial_window_size);

c_proto int nghttp2_stream_update_local_initial_window_size(nghttp2_stream * stream, int32_t new_initial_window_size, int32_t old_initial_window_size);

c_proto void nghttp2_stream_promise_fulfilled(nghttp2_stream * stream);

c_proto void nghttp2_stream_attach_item(nghttp2_stream * stream, nghttp2_outbound_item * item);

c_proto void nghttp2_stream_detach_item(nghttp2_stream * stream);

c_struct nghttp2_session_callbacks {
  nghttp2_send_callback send_callback;
  nghttp2_send_callback2 send_callback2;
  nghttp2_recv_callback recv_callback;
  nghttp2_recv_callback2 recv_callback2;
  nghttp2_on_frame_recv_callback on_frame_recv_callback;
  nghttp2_on_invalid_frame_recv_callback on_invalid_frame_recv_callback;
  nghttp2_on_data_chunk_recv_callback on_data_chunk_recv_callback;
  nghttp2_before_frame_send_callback before_frame_send_callback;
  nghttp2_on_frame_send_callback on_frame_send_callback;
  nghttp2_on_frame_not_send_callback on_frame_not_send_callback;
  nghttp2_on_stream_close_callback on_stream_close_callback;
  nghttp2_on_begin_headers_callback on_begin_headers_callback;
  nghttp2_on_header_callback on_header_callback;
  nghttp2_on_header_callback2 on_header_callback2;
  nghttp2_on_invalid_header_callback on_invalid_header_callback;
  nghttp2_on_invalid_header_callback2 on_invalid_header_callback2;
  nghttp2_select_padding_callback select_padding_callback;
  nghttp2_select_padding_callback2 select_padding_callback2;
  nghttp2_data_source_read_length_callback read_length_callback;
  nghttp2_data_source_read_length_callback2 read_length_callback2;
  nghttp2_on_begin_frame_callback on_begin_frame_callback;
  nghttp2_send_data_callback send_data_callback;
  nghttp2_pack_extension_callback pack_extension_callback;
  nghttp2_pack_extension_callback2 pack_extension_callback2;
  nghttp2_unpack_extension_callback unpack_extension_callback;
  nghttp2_on_extension_chunk_recv_callback on_extension_chunk_recv_callback;
  nghttp2_error_callback error_callback;
  nghttp2_error_callback2 error_callback2;
  nghttp2_rand_callback rand_callback;
};

c_struct nghttp2_ratelim {
  uint64_t burst;
  uint64_t rate;
  uint64_t val;
  uint64_t tstamp;
};

c_typedef struct nghttp2_ratelim nghttp2_ratelim;

c_proto void nghttp2_ratelim_init(nghttp2_ratelim * rl, uint64_t burst, uint64_t rate);

c_proto void nghttp2_ratelim_update(nghttp2_ratelim * rl, uint64_t tstamp);

c_proto int nghttp2_ratelim_drain(nghttp2_ratelim * rl, uint64_t n);

c_global extern int nghttp2_enable_strict_preface;

c_global extern nghttp2_stream nghttp2_stream_root;

c_typedef enum { NGHTTP2_OB_POP_ITEM, NGHTTP2_OB_SEND_DATA, NGHTTP2_OB_SEND_NO_COPY, NGHTTP2_OB_SEND_CLIENT_MAGIC } nghttp2_outbound_state;

c_typedef struct {
  nghttp2_outbound_item * item;
  nghttp2_bufs framebufs;
  nghttp2_outbound_state state;
} nghttp2_active_outbound_item;

c_typedef enum { NGHTTP2_IB_READ_CLIENT_MAGIC, NGHTTP2_IB_READ_FIRST_SETTINGS, NGHTTP2_IB_READ_HEAD, NGHTTP2_IB_READ_NBYTE, NGHTTP2_IB_READ_HEADER_BLOCK, NGHTTP2_IB_IGN_HEADER_BLOCK, NGHTTP2_IB_IGN_PAYLOAD, NGHTTP2_IB_FRAME_SIZE_ERROR, NGHTTP2_IB_READ_SETTINGS, NGHTTP2_IB_READ_GOAWAY_DEBUG, NGHTTP2_IB_EXPECT_CONTINUATION, NGHTTP2_IB_IGN_CONTINUATION, NGHTTP2_IB_READ_PAD_DATA, NGHTTP2_IB_READ_DATA, NGHTTP2_IB_IGN_DATA, NGHTTP2_IB_IGN_ALL, NGHTTP2_IB_READ_ALTSVC_PAYLOAD, NGHTTP2_IB_READ_ORIGIN_PAYLOAD, NGHTTP2_IB_READ_EXTENSION_PAYLOAD } nghttp2_inbound_state;

c_typedef struct {
  nghttp2_frame frame;
  nghttp2_ext_frame_payload ext_frame_payload;
  nghttp2_settings_entry * iv;
  nghttp2_buf sbuf;
  nghttp2_buf lbuf;
  uint8_t * raw_lbuf;
  size_t niv;
  size_t max_niv;
  size_t payloadleft;
  size_t padlen;
  size_t field_blocklen;
  nghttp2_inbound_state state;
  uint8_t raw_sbuf[32];
} nghttp2_inbound_frame;

c_typedef struct {
  uint32_t header_table_size;
  uint32_t enable_push;
  uint32_t max_concurrent_streams;
  uint32_t initial_window_size;
  uint32_t max_frame_size;
  uint32_t max_header_list_size;
  uint32_t enable_connect_protocol;
  uint32_t no_rfc7540_priorities;
} nghttp2_settings_storage;

c_struct nghttp2_inflight_settings {
  struct nghttp2_inflight_settings * next;
  nghttp2_settings_entry * iv;
  size_t niv;
};

c_typedef struct nghttp2_inflight_settings nghttp2_inflight_settings;

c_struct nghttp2_session {
  nghttp2_map streams;
  nghttp2_outbound_queue ob_urgent;
  nghttp2_outbound_queue ob_reg;
  nghttp2_outbound_queue ob_syn;
  struct {
    nghttp2_pq ob_data;
    uint64_t max_cycle;
  } sched[8];
  nghttp2_active_outbound_item aob;
  nghttp2_inbound_frame iframe;
  nghttp2_hd_deflater hd_deflater;
  nghttp2_hd_inflater hd_inflater;
  nghttp2_session_callbacks callbacks;
  nghttp2_mem mem;
  void * user_data;
  nghttp2_inflight_settings * inflight_settings_head;
  nghttp2_ratelim stream_reset_ratelim;
  nghttp2_ratelim glitch_ratelim;
  uint64_t stream_seq;
  size_t num_outgoing_streams;
  size_t num_incoming_streams;
  size_t num_incoming_closing_streams;
  size_t num_incoming_reserved_streams;
  size_t max_incoming_reserved_streams;
  size_t num_closed_streams;
  size_t num_idle_streams;
  size_t nvbuflen;
  size_t obq_flood_counter_;
  size_t max_outbound_ack;
  size_t max_send_header_block_length;
  size_t max_settings;
  size_t max_continuations;
  size_t num_continuations;
  size_t max_outbound_queue_size;
  uint32_t next_stream_id;
  int32_t last_sent_stream_id;
  int32_t last_recv_stream_id;
  int32_t last_proc_stream_id;
  uint32_t next_unique_id;
  int32_t local_last_stream_id;
  int32_t remote_last_stream_id;
  int32_t remote_window_size;
  int32_t recv_window_size;
  int32_t consumed_size;
  int32_t recv_reduction;
  int32_t local_window_size;
  uint8_t remote_settings_received;
  nghttp2_settings_storage remote_settings;
  nghttp2_settings_storage local_settings;
  uint32_t opt_flags;
  uint32_t pending_local_max_concurrent_stream;
  uint32_t pending_max_header_list_size;
  uint32_t builtin_recv_ext_types;
  uint8_t pending_enable_push;
  uint8_t pending_enable_connect_protocol;
  uint8_t pending_no_rfc7540_priorities;
  uint8_t server;
  uint8_t goaway_flags;
  uint8_t window_update_queued;
  uint8_t user_recv_ext_types[32];
};

c_typedef struct {
  nghttp2_session * session;
  int32_t new_window_size;
  int32_t old_window_size;
} nghttp2_update_window_size_arg;

c_typedef struct {
  nghttp2_session * session;
  nghttp2_stream * head;
  int32_t last_stream_id;
  int incoming;
} nghttp2_close_stream_on_goaway_arg;

c_proto int nghttp2_session_is_my_stream_id(nghttp2_session * session, int32_t stream_id);

c_proto int nghttp2_session_add_item(nghttp2_session * session, nghttp2_outbound_item * item);

c_proto int nghttp2_session_add_rst_stream(nghttp2_session * session, int32_t stream_id, uint32_t error_code);

c_proto int nghttp2_session_add_rst_stream_continue(nghttp2_session * session, int32_t stream_id, uint32_t error_code, int continue_without_stream);

c_proto int nghttp2_session_add_ping(nghttp2_session * session, uint8_t flags, const uint8_t * opaque_data);

c_proto int nghttp2_session_add_goaway(nghttp2_session * session, int32_t last_stream_id, uint32_t error_code, const uint8_t * opaque_data, size_t opaque_data_len, uint8_t aux_flags);

c_proto int nghttp2_session_add_window_update(nghttp2_session * session, uint8_t flags, int32_t stream_id, int32_t window_size_increment);

c_proto int nghttp2_session_add_settings(nghttp2_session * session, uint8_t flags, const nghttp2_settings_entry * iv, size_t niv);

c_proto nghttp2_stream * nghttp2_session_open_stream(nghttp2_session * session, int32_t stream_id, uint8_t flags, nghttp2_stream_state initial_state, void * stream_user_data);

c_proto int nghttp2_session_close_stream(nghttp2_session * session, int32_t stream_id, uint32_t error_code);

c_proto void nghttp2_session_destroy_stream(nghttp2_session * session, nghttp2_stream * stream);

c_proto int nghttp2_session_close_stream_if_shut_rdwr(nghttp2_session * session, nghttp2_stream * stream);

c_proto int nghttp2_session_on_request_headers_received(nghttp2_session * session, nghttp2_frame * frame);

c_proto int nghttp2_session_on_response_headers_received(nghttp2_session * session, nghttp2_frame * frame, nghttp2_stream * stream);

c_proto int nghttp2_session_on_push_response_headers_received(nghttp2_session * session, nghttp2_frame * frame, nghttp2_stream * stream);

c_proto int nghttp2_session_on_headers_received(nghttp2_session * session, nghttp2_frame * frame, nghttp2_stream * stream);

c_proto int nghttp2_session_on_rst_stream_received(nghttp2_session * session, nghttp2_frame * frame);

c_proto int nghttp2_session_on_settings_received(nghttp2_session * session, nghttp2_frame * frame, int noack);

c_proto int nghttp2_session_on_push_promise_received(nghttp2_session * session, nghttp2_frame * frame);

c_proto int nghttp2_session_on_ping_received(nghttp2_session * session, nghttp2_frame * frame);

c_proto int nghttp2_session_on_goaway_received(nghttp2_session * session, nghttp2_frame * frame);

c_proto int nghttp2_session_on_window_update_received(nghttp2_session * session, nghttp2_frame * frame);

c_proto int nghttp2_session_on_altsvc_received(nghttp2_session * session, nghttp2_frame * frame);

c_proto int nghttp2_session_on_origin_received(nghttp2_session * session, nghttp2_frame * frame);

c_proto int nghttp2_session_on_priority_update_received(nghttp2_session * session, nghttp2_frame * frame);

c_proto int nghttp2_session_on_data_received(nghttp2_session * session, nghttp2_frame * frame);

c_proto nghttp2_stream * nghttp2_session_get_stream(nghttp2_session * session, int32_t stream_id);

c_proto nghttp2_stream * nghttp2_session_get_stream_raw(nghttp2_session * session, int32_t stream_id);

c_proto int nghttp2_session_pack_data(nghttp2_session * session, nghttp2_bufs * bufs, size_t datamax, nghttp2_frame * frame, nghttp2_data_aux_data * aux_data, nghttp2_stream * stream);

c_proto nghttp2_outbound_item * nghttp2_session_pop_next_ob_item(nghttp2_session * session);

c_proto nghttp2_outbound_item * nghttp2_session_get_next_ob_item(nghttp2_session * session);

c_proto int nghttp2_session_update_local_settings(nghttp2_session * session, nghttp2_settings_entry * iv, size_t niv);

c_proto int nghttp2_session_terminate_session_with_reason(nghttp2_session * session, uint32_t error_code, const char * reason);

c_proto int nghttp2_session_update_recv_connection_window_size(nghttp2_session * session, size_t delta_size);

c_proto int nghttp2_session_update_recv_stream_window_size(nghttp2_session * session, nghttp2_stream * stream, size_t delta_size, int send_window_update);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_pp "extern int vsnprintf(char *restrict, size_t, const char *restrict, __builtin_va_list ) __attribute__((nothrow));"
c_proto extern int vsnprintf(char * __s, size_t __maxlen, const char * __format, va_list __arg);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_fn static inline int8_t nghttp2_max_int8(int8_t a, int8_t b) {
  return a < b ? b : a;
}

c_fn static inline int16_t nghttp2_max_int16(int16_t a, int16_t b) {
  return a < b ? b : a;
}

c_fn static inline int32_t nghttp2_max_int32(int32_t a, int32_t b) {
  return a < b ? b : a;
}

c_fn static inline int64_t nghttp2_max_int64(int64_t a, int64_t b) {
  return a < b ? b : a;
}

c_fn static inline uint8_t nghttp2_max_uint8(uint8_t a, uint8_t b) {
  return a < b ? b : a;
}

c_fn static inline uint16_t nghttp2_max_uint16(uint16_t a, uint16_t b) {
  return a < b ? b : a;
}

c_fn static inline uint32_t nghttp2_max_uint32(uint32_t a, uint32_t b) {
  return a < b ? b : a;
}

c_fn static inline uint64_t nghttp2_max_uint64(uint64_t a, uint64_t b) {
  return a < b ? b : a;
}

c_fn static inline size_t nghttp2_max_size(size_t a, size_t b) {
  return a < b ? b : a;
}

c_fn static inline int8_t nghttp2_min_int8(int8_t a, int8_t b) {
  return a < b ? a : b;
}

c_fn static inline int16_t nghttp2_min_int16(int16_t a, int16_t b) {
  return a < b ? a : b;
}

c_fn static inline int32_t nghttp2_min_int32(int32_t a, int32_t b) {
  return a < b ? a : b;
}

c_fn static inline int64_t nghttp2_min_int64(int64_t a, int64_t b) {
  return a < b ? a : b;
}

c_fn static inline uint8_t nghttp2_min_uint8(uint8_t a, uint8_t b) {
  return a < b ? a : b;
}

c_fn static inline uint16_t nghttp2_min_uint16(uint16_t a, uint16_t b) {
  return a < b ? a : b;
}

c_fn static inline uint32_t nghttp2_min_uint32(uint32_t a, uint32_t b) {
  return a < b ? a : b;
}

c_fn static inline uint64_t nghttp2_min_uint64(uint64_t a, uint64_t b) {
  return a < b ? a : b;
}

c_fn static inline size_t nghttp2_min_size(size_t a, size_t b) {
  return a < b ? a : b;
}

c_proto uint16_t nghttp2_get_uint16(const uint8_t * data);

c_global extern const uint8_t nghttp2_downcase_tbl[];

c_fn static inline uint8_t nghttp2_downcase_byte(uint8_t c) {
  return nghttp2_downcase_tbl[c];
}

c_proto int nghttp2_should_send_window_update(int32_t local_window_size, int32_t recv_window_size);

c_proto uint8_t * nghttp2_cpymem(uint8_t * dest, const void * src, size_t len);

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

c_proto int nghttp2_http_on_header(nghttp2_session * session, nghttp2_stream * stream, const nghttp2_frame * frame, nghttp2_hd_nv * nv, int trailer);

c_proto int nghttp2_http_on_request_headers(nghttp2_stream * stream, nghttp2_frame * frame);

c_proto int nghttp2_http_on_response_headers(nghttp2_stream * stream);

c_proto int nghttp2_http_on_trailer_headers(nghttp2_stream * stream, nghttp2_frame * frame);

c_proto int nghttp2_http_on_remote_end_stream(nghttp2_stream * stream);

c_proto int nghttp2_http_on_data_chunk(nghttp2_stream * stream, size_t n);

c_proto void nghttp2_http_record_request_method(nghttp2_stream * stream, nghttp2_frame * frame);

c_proto int nghttp2_http_parse_priority(nghttp2_extpri * dest, const uint8_t * value, size_t valuelen);

c_proto uint8_t nghttp2_extpri_to_uint8(const nghttp2_extpri * extpri);

c_proto void nghttp2_extpri_from_uint8(nghttp2_extpri * extpri, uint8_t u8extpri);

c_proto uint64_t nghttp2_time_now_sec(void);

c_proto uint64_t nghttp2_time_now(void);

c_proto int nghttp2_submit_data_shared(nghttp2_session * session, uint8_t flags, int32_t stream_id, const nghttp2_data_provider_wrap * dpw);

c_global nghttp2_stream nghttp2_stream_root;

c_fn static int session_is_outgoing_concurrent_streams_max(nghttp2_session * session) {
  return session->remote_settings.max_concurrent_streams <= session->num_outgoing_streams;
}

c_fn static int session_is_incoming_concurrent_streams_max(nghttp2_session * session) {
  return session->local_settings.max_concurrent_streams <= session->num_incoming_streams - session->num_incoming_closing_streams;
}

c_fn static int session_is_incoming_concurrent_streams_pending_max(nghttp2_session * session) {
  return session->pending_local_max_concurrent_stream <= session->num_incoming_streams;
}

c_fn static int is_non_fatal(int lib_error_code) {
  return lib_error_code < 0 && lib_error_code > NGHTTP2_ERR_FATAL;
}

c_fn int nghttp2_is_fatal(int lib_error_code)
  requires true;
  modifies nothing;
  ensures lean(ret.toInt = if lib_error_code.toInt < -900 then 1 else 0);
{
  return lib_error_code < NGHTTP2_ERR_FATAL;
}

c_fn static int session_enforce_http_messaging(nghttp2_session * session) {
  return (session->opt_flags & 4U) == 0;
}

c_fn static int session_trailer_headers(nghttp2_session * session, nghttp2_stream * stream, nghttp2_frame * frame) {
  if (!stream || frame->hd.type != NGHTTP2_HEADERS) {
    return 0;
  }
  if (session->server) {
    return frame->headers.cat == NGHTTP2_HCAT_HEADERS;
  }
  return frame->headers.cat == NGHTTP2_HCAT_HEADERS && (stream->http_flags & 16384U) == 0;
}

c_fn static int state_reserved_remote(nghttp2_session * session, nghttp2_stream * stream) {
  return stream->state == NGHTTP2_STREAM_RESERVED && !nghttp2_session_is_my_stream_id(session, stream->stream_id);
}

c_fn static int state_reserved_local(nghttp2_session * session, nghttp2_stream * stream) {
  return stream->state == NGHTTP2_STREAM_RESERVED && nghttp2_session_is_my_stream_id(session, stream->stream_id);
}

c_fn static int session_is_new_peer_stream_id(nghttp2_session * session, int32_t stream_id) {
  return stream_id != 0 && !nghttp2_session_is_my_stream_id(session, stream_id) && session->last_recv_stream_id < stream_id;
}

c_fn static int session_detect_idle_stream(nghttp2_session * session, int32_t stream_id) {
  if (nghttp2_session_is_my_stream_id(session, stream_id)) {
    if (session->last_sent_stream_id < stream_id) {
      return 1;
    }
    return 0;
  }
  if (session_is_new_peer_stream_id(session, stream_id)) {
    return 1;
  }
  return 0;
}

c_fn static int check_ext_type_set(const uint8_t * ext_types, uint8_t type) {
  return (ext_types[type / 8] & (1 << (type & 7))) > 0;
}

c_fn static int session_call_error_callback(nghttp2_session * session, int lib_error_code, const char * fmt, ...) {
  size_t bufsize;
  va_list ap;
  char * buf;
  int rv;
  nghttp2_mem * mem;
  if (!session->callbacks.error_callback && !session->callbacks.error_callback2) {
    return 0;
  }
  mem = &session->mem;
  __builtin_va_start(ap, fmt);
  rv = vsnprintf(((void *)0), 0, fmt, ap);
  __builtin_va_end(ap);
  if (rv < 0) {
    return NGHTTP2_ERR_NOMEM;
  }
  bufsize = (size_t)(rv + 1);
  buf = nghttp2_mem_malloc(mem, bufsize);
  if (buf == ((void *)0)) {
    return NGHTTP2_ERR_NOMEM;
  }
  __builtin_va_start(ap, fmt);
  rv = vsnprintf(buf, bufsize, fmt, ap);
  __builtin_va_end(ap);
  if (rv < 0) {
    nghttp2_mem_free(mem, buf);
    do {
    } while (0);
    return 0;
  }
  if (session->callbacks.error_callback2) {
    rv = session->callbacks.error_callback2(session, lib_error_code, buf, (size_t)rv, session->user_data);
  } else {
    rv = session->callbacks.error_callback(session, buf, (size_t)rv, session->user_data);
  }
  nghttp2_mem_free(mem, buf);
  if (rv != 0) {
    return NGHTTP2_ERR_CALLBACK_FAILURE;
  }
  return 0;
}

c_fn static int session_terminate_session(nghttp2_session * session, int32_t last_stream_id, uint32_t error_code, const char * reason) {
  int rv;
  const uint8_t * debug_data;
  size_t debug_datalen;
  if (session->goaway_flags & 1U) {
    return 0;
  }
  session->iframe.state = NGHTTP2_IB_IGN_ALL;
  if (reason == ((void *)0)) {
    debug_data = ((void *)0);
    debug_datalen = 0;
  } else {
    debug_data = (const uint8_t *)reason;
    debug_datalen = strlen(reason);
  }
  rv = nghttp2_session_add_goaway(session, last_stream_id, error_code, debug_data, debug_datalen, NGHTTP2_GOAWAY_AUX_TERM_ON_SEND);
  if (rv != 0) {
    return rv;
  }
  session->goaway_flags |= 1U;
  return 0;
}

c_fn int nghttp2_session_terminate_session(nghttp2_session * session, uint32_t error_code) {
  return session_terminate_session(session, session->last_proc_stream_id, error_code, ((void *)0));
}

c_fn int nghttp2_session_terminate_session2(nghttp2_session * session, int32_t last_stream_id, uint32_t error_code) {
  return session_terminate_session(session, last_stream_id, error_code, ((void *)0));
}

c_fn int nghttp2_session_terminate_session_with_reason(nghttp2_session * session, uint32_t error_code, const char * reason) {
  return session_terminate_session(session, session->last_proc_stream_id, error_code, reason);
}

c_fn int nghttp2_session_is_my_stream_id(nghttp2_session * session, int32_t stream_id)
  requires stream_id == 0 ||
           (readable(session, 0) && field_init(session, lean("nghttp2_session"), lean("server")));
  modifies nothing;
  ensures ret == 0 || ret == 1;
{
  int rem;
  if (stream_id == 0) {
    return 0;
  }
  rem = stream_id & 1;
  if (session->server) {
    return rem == 0;
  }
  return rem == 1;
}

c_fn nghttp2_stream * nghttp2_session_get_stream(nghttp2_session * session, int32_t stream_id) {
  nghttp2_stream * stream;
  stream = (nghttp2_stream *)nghttp2_map_find(&session->streams, (nghttp2_map_key_type)stream_id);
  if (stream == ((void *)0) || (stream->flags & 2U) || stream->state == NGHTTP2_STREAM_IDLE) {
    return ((void *)0);
  }
  return stream;
}

c_fn nghttp2_stream * nghttp2_session_get_stream_raw(nghttp2_session * session, int32_t stream_id) {
  return (nghttp2_stream *)nghttp2_map_find(&session->streams, (nghttp2_map_key_type)stream_id);
}

c_fn static void session_inbound_frame_reset(nghttp2_session * session) {
  nghttp2_inbound_frame * iframe = &session->iframe;
  nghttp2_mem * mem = &session->mem;
  switch (iframe->frame.hd.type) {
  case NGHTTP2_DATA:
    break;
  case NGHTTP2_HEADERS:
    nghttp2_frame_headers_free(&iframe->frame.headers, mem);
  break;
  case NGHTTP2_PRIORITY:
    nghttp2_frame_priority_free(&iframe->frame.priority);
  break;
  case NGHTTP2_RST_STREAM:
    nghttp2_frame_rst_stream_free(&iframe->frame.rst_stream);
  break;
  case NGHTTP2_SETTINGS:
    nghttp2_frame_settings_free(&iframe->frame.settings, mem);
  nghttp2_mem_free(mem, iframe->iv);
  iframe->iv = ((void *)0);
  iframe->niv = 0;
  iframe->max_niv = 0;
  break;
  case NGHTTP2_PUSH_PROMISE:
    nghttp2_frame_push_promise_free(&iframe->frame.push_promise, mem);
  break;
  case NGHTTP2_PING:
    nghttp2_frame_ping_free(&iframe->frame.ping);
  break;
  case NGHTTP2_GOAWAY:
    nghttp2_frame_goaway_free(&iframe->frame.goaway, mem);
  break;
  case NGHTTP2_WINDOW_UPDATE:
    nghttp2_frame_window_update_free(&iframe->frame.window_update);
  break;
  default:
    if (check_ext_type_set(session->user_recv_ext_types, iframe->frame.hd.type)) {
      nghttp2_frame_extension_free(&iframe->frame.ext);
    } else {
      switch (iframe->frame.hd.type) {
      case NGHTTP2_ALTSVC:
        if ((session->builtin_recv_ext_types & 1U) == 0) {
          break;
        }
      nghttp2_frame_altsvc_free(&iframe->frame.ext, mem);
      break;
      case NGHTTP2_ORIGIN:
        if ((session->builtin_recv_ext_types & 2U) == 0) {
          break;
        }
      nghttp2_frame_origin_free(&iframe->frame.ext, mem);
      break;
      case NGHTTP2_PRIORITY_UPDATE:
        if ((session->builtin_recv_ext_types & 4U) == 0) {
          break;
        }
      break;
      }
    }
  break;
  }
  memset(&iframe->frame, 0, (sizeof(nghttp2_frame)));
  memset(&iframe->ext_frame_payload, 0, (sizeof(nghttp2_ext_frame_payload)));
  iframe->state = NGHTTP2_IB_READ_HEAD;
  nghttp2_buf_wrap_init(&iframe->sbuf, iframe->raw_sbuf, (sizeof((iframe->raw_sbuf))));
  iframe->sbuf.mark += 9;
  nghttp2_buf_free(&iframe->lbuf, mem);
  nghttp2_buf_init(&iframe->lbuf);
  iframe->raw_lbuf = ((void *)0);
  iframe->payloadleft = 0;
  iframe->padlen = 0;
  iframe->field_blocklen = 0;
}

c_fn static void init_settings(nghttp2_settings_storage * settings) {
  *settings = (nghttp2_settings_storage){ (1 << 12), 1, 4294967295U, ((1 << 16) - 1), (1 << 14), (4294967295U), 0, (4294967295U) };
}

c_fn static void active_outbound_item_reset(nghttp2_active_outbound_item * aob, nghttp2_mem * mem) {
  do {
  } while (0);
  do {
  } while (0);
  nghttp2_outbound_item_free(aob->item, mem);
  nghttp2_mem_free(mem, aob->item);
  aob->item = ((void *)0);
  nghttp2_bufs_reset(&aob->framebufs);
  aob->state = NGHTTP2_OB_POP_ITEM;
}

c_fn static int stream_less(const void * lhsx, const void * rhsx) {
  const nghttp2_stream * lhs;
  const nghttp2_stream * rhs;
  lhs = ((nghttp2_stream *)(void *)((char *)(lhsx) - __builtin_offsetof(nghttp2_stream, pq_entry)));
  rhs = ((nghttp2_stream *)(void *)((char *)(rhsx) - __builtin_offsetof(nghttp2_stream, pq_entry)));
  if (lhs->cycle == rhs->cycle) {
    return lhs->seq < rhs->seq;
  }
  return rhs->cycle - lhs->cycle <= ((uint64_t)((1 << 24) - 1));
}

c_global int nghttp2_enable_strict_preface = 1;

c_fn static int session_new(nghttp2_session * * session_ptr, const nghttp2_session_callbacks * callbacks, void * user_data, int server, const nghttp2_option * option, nghttp2_mem * mem) {
  int rv;
  size_t nbuffer;
  size_t max_deflate_dynamic_table_size = (1 << 12);
  size_t i;
  uint64_t map_seed;
  if (mem == ((void *)0)) {
    mem = nghttp2_mem_default();
  }
  *session_ptr = nghttp2_mem_calloc(mem, 1, (sizeof(nghttp2_session)));
  if (*session_ptr == ((void *)0)) {
    rv = NGHTTP2_ERR_NOMEM;
    goto fail_session;
  }
  (*session_ptr)->mem = *mem;
  mem = &(*session_ptr)->mem;
  (*session_ptr)->remote_window_size = ((1 << 16) - 1);
  (*session_ptr)->recv_window_size = 0;
  (*session_ptr)->consumed_size = 0;
  (*session_ptr)->recv_reduction = 0;
  (*session_ptr)->local_window_size = ((1 << 16) - 1);
  (*session_ptr)->goaway_flags = 0U;
  (*session_ptr)->local_last_stream_id = (1U << 31) - 1;
  (*session_ptr)->remote_last_stream_id = (1U << 31) - 1;
  (*session_ptr)->pending_local_max_concurrent_stream = 4294967295U;
  (*session_ptr)->pending_enable_push = 1;
  (*session_ptr)->pending_no_rfc7540_priorities = (255);
  (*session_ptr)->pending_max_header_list_size = (4294967295U);
  nghttp2_ratelim_init(&(*session_ptr)->stream_reset_ratelim, 1000, 33);
  nghttp2_ratelim_init(&(*session_ptr)->glitch_ratelim, 10000, 330);
  if (server) {
    (*session_ptr)->server = 1;
  }
  init_settings(&(*session_ptr)->remote_settings);
  init_settings(&(*session_ptr)->local_settings);
  (*session_ptr)->max_incoming_reserved_streams = 200;
  (*session_ptr)->remote_settings.max_concurrent_streams = 100;
  (*session_ptr)->max_send_header_block_length = 65536;
  (*session_ptr)->max_outbound_ack = 1000;
  (*session_ptr)->max_settings = 32;
  (*session_ptr)->max_continuations = 8;
  (*session_ptr)->max_outbound_queue_size = 5000;
  if (option) {
    if ((option->opt_set_mask & 1U) && option->no_auto_window_update) {
      (*session_ptr)->opt_flags |= 1U;
    }
    if (option->opt_set_mask & 2U) {
      (*session_ptr)->remote_settings.max_concurrent_streams = option->peer_max_concurrent_streams;
    }
    if (option->opt_set_mask & 16U) {
      (*session_ptr)->max_incoming_reserved_streams = option->max_reserved_remote_streams;
    }
    if ((option->opt_set_mask & 4U) && option->no_recv_client_magic) {
      (*session_ptr)->opt_flags |= 2U;
    }
    if ((option->opt_set_mask & 8U) && option->no_http_messaging) {
      (*session_ptr)->opt_flags |= 4U;
    }
    if (option->opt_set_mask & 32U) {
      memcpy((*session_ptr)->user_recv_ext_types, option->user_recv_ext_types, (sizeof(((*session_ptr)->user_recv_ext_types))));
    }
    if (option->opt_set_mask & 128U) {
      (*session_ptr)->builtin_recv_ext_types = option->builtin_recv_ext_types;
    }
    if ((option->opt_set_mask & 64U) && option->no_auto_ping_ack) {
      (*session_ptr)->opt_flags |= 8U;
    }
    if (option->opt_set_mask & 256U) {
      (*session_ptr)->max_send_header_block_length = option->max_send_header_block_length;
    }
    if (option->opt_set_mask & 512U) {
      max_deflate_dynamic_table_size = option->max_deflate_dynamic_table_size;
    }
    if (option->opt_set_mask & 2048U) {
      (*session_ptr)->max_outbound_ack = option->max_outbound_ack;
    }
    if ((option->opt_set_mask & 4096U) && option->max_settings) {
      (*session_ptr)->max_settings = option->max_settings;
    }
    if ((option->opt_set_mask & 16384U) && option->no_rfc9113_leading_and_trailing_ws_validation) {
      (*session_ptr)->opt_flags |= 64U;
    }
    if (option->opt_set_mask & 32768U) {
      nghttp2_ratelim_init(&(*session_ptr)->stream_reset_ratelim, option->stream_reset_burst, option->stream_reset_rate);
    }
    if (option->opt_set_mask & 65536U) {
      (*session_ptr)->max_continuations = option->max_continuations;
    }
    if (option->opt_set_mask & 131072U) {
      nghttp2_ratelim_init(&(*session_ptr)->glitch_ratelim, option->glitch_burst, option->glitch_rate);
    }
    if (option->opt_set_mask & 262144U) {
      (*session_ptr)->max_outbound_queue_size = option->max_outbound_queue_size;
    }
  }
  rv = nghttp2_hd_deflate_init2(&(*session_ptr)->hd_deflater, max_deflate_dynamic_table_size, mem);
  if (rv != 0) {
    goto fail_hd_deflater;
  }
  rv = nghttp2_hd_inflate_init(&(*session_ptr)->hd_inflater, mem);
  if (rv != 0) {
    goto fail_hd_inflater;
  }
  nbuffer = ((*session_ptr)->max_send_header_block_length + (9 + 1 + 16384) - 1) / (9 + 1 + 16384);
  if (nbuffer == 0) {
    nbuffer = 1;
  }
  rv = nghttp2_bufs_init3(&(*session_ptr)->aob.framebufs, (9 + 1 + 16384), nbuffer, 1, 9 + 1, mem);
  if (rv != 0) {
    goto fail_aob_framebuf;
  }
  if (callbacks->rand_callback) {
    callbacks->rand_callback((uint8_t *)&map_seed, (sizeof((map_seed))));
  } else {
    map_seed = nghttp2_time_now();
  }
  nghttp2_map_init(&(*session_ptr)->streams, map_seed, mem);
  active_outbound_item_reset(&(*session_ptr)->aob, mem);
  (*session_ptr)->callbacks = *callbacks;
  (*session_ptr)->user_data = user_data;
  session_inbound_frame_reset(*session_ptr);
  if (nghttp2_enable_strict_preface) {
    nghttp2_inbound_frame * iframe = &(*session_ptr)->iframe;
    if (server && ((*session_ptr)->opt_flags & 2U) == 0) {
      iframe->state = NGHTTP2_IB_READ_CLIENT_MAGIC;
      iframe->payloadleft = 24;
    } else {
      iframe->state = NGHTTP2_IB_READ_FIRST_SETTINGS;
    }
    if (!server) {
      (*session_ptr)->aob.state = NGHTTP2_OB_SEND_CLIENT_MAGIC;
      nghttp2_bufs_add(&(*session_ptr)->aob.framebufs, "PRI * HTTP/2.0\x0d\x0a\x0d\x0aSM\x0d\x0a\x0d\x0a", 24);
    }
  }
  for (i = 0; i < (7 + 1); ++i) {
    nghttp2_pq_init(&(*session_ptr)->sched[i].ob_data, stream_less, mem);
  }
  return 0;
  fail_aob_framebuf:
  nghttp2_hd_inflate_free(&(*session_ptr)->hd_inflater);
  fail_hd_inflater:
  nghttp2_hd_deflate_free(&(*session_ptr)->hd_deflater);
  fail_hd_deflater:
  nghttp2_mem_free(mem, *session_ptr);
  fail_session:
  return rv;
}

c_fn int nghttp2_session_client_new(nghttp2_session * * session_ptr, const nghttp2_session_callbacks * callbacks, void * user_data) {
  return nghttp2_session_client_new3(session_ptr, callbacks, user_data, ((void *)0), ((void *)0));
}

c_fn int nghttp2_session_client_new2(nghttp2_session * * session_ptr, const nghttp2_session_callbacks * callbacks, void * user_data, const nghttp2_option * option) {
  return nghttp2_session_client_new3(session_ptr, callbacks, user_data, option, ((void *)0));
}

c_fn int nghttp2_session_client_new3(nghttp2_session * * session_ptr, const nghttp2_session_callbacks * callbacks, void * user_data, const nghttp2_option * option, nghttp2_mem * mem) {
  int rv;
  nghttp2_session * session;
  rv = session_new(&session, callbacks, user_data, 0, option, mem);
  if (rv != 0) {
    return rv;
  }
  session->next_stream_id = 1;
  *session_ptr = session;
  return 0;
}

c_fn int nghttp2_session_server_new(nghttp2_session * * session_ptr, const nghttp2_session_callbacks * callbacks, void * user_data) {
  return nghttp2_session_server_new3(session_ptr, callbacks, user_data, ((void *)0), ((void *)0));
}

c_fn int nghttp2_session_server_new2(nghttp2_session * * session_ptr, const nghttp2_session_callbacks * callbacks, void * user_data, const nghttp2_option * option) {
  return nghttp2_session_server_new3(session_ptr, callbacks, user_data, option, ((void *)0));
}

c_fn int nghttp2_session_server_new3(nghttp2_session * * session_ptr, const nghttp2_session_callbacks * callbacks, void * user_data, const nghttp2_option * option, nghttp2_mem * mem) {
  int rv;
  nghttp2_session * session;
  rv = session_new(&session, callbacks, user_data, 1, option, mem);
  if (rv != 0) {
    return rv;
  }
  session->next_stream_id = 2;
  *session_ptr = session;
  return 0;
}

c_fn static int free_streams(void * entry, void * ptr) {
  nghttp2_session * session;
  nghttp2_stream * stream;
  nghttp2_outbound_item * item;
  nghttp2_mem * mem;
  session = (nghttp2_session *)ptr;
  mem = &session->mem;
  stream = (nghttp2_stream *)entry;
  item = stream->item;
  if (item && !item->queued && item != session->aob.item) {
    nghttp2_outbound_item_free(item, mem);
    nghttp2_mem_free(mem, item);
  }
  nghttp2_stream_free(stream);
  nghttp2_mem_free(mem, stream);
  return 0;
}

c_fn static void ob_q_free(nghttp2_outbound_queue * q, nghttp2_mem * mem) {
  nghttp2_outbound_item * item;
  nghttp2_outbound_item * next;
  for (item = q->head; item; ) {
    next = item->qnext;
    nghttp2_outbound_item_free(item, mem);
    nghttp2_mem_free(mem, item);
    item = next;
  }
}

c_fn static int inflight_settings_new(nghttp2_inflight_settings * * settings_ptr, const nghttp2_settings_entry * iv, size_t niv, nghttp2_mem * mem) {
  *settings_ptr = nghttp2_mem_malloc(mem, (sizeof(nghttp2_inflight_settings)));
  if (!*settings_ptr) {
    return NGHTTP2_ERR_NOMEM;
  }
  if (niv > 0) {
    (*settings_ptr)->iv = nghttp2_frame_iv_copy(iv, niv, mem);
    if (!(*settings_ptr)->iv) {
      nghttp2_mem_free(mem, *settings_ptr);
      return NGHTTP2_ERR_NOMEM;
    }
  } else {
    (*settings_ptr)->iv = ((void *)0);
  }
  (*settings_ptr)->niv = niv;
  (*settings_ptr)->next = ((void *)0);
  return 0;
}

c_fn static void inflight_settings_del(nghttp2_inflight_settings * settings, nghttp2_mem * mem) {
  if (!settings) {
    return;
  }
  nghttp2_mem_free(mem, settings->iv);
  nghttp2_mem_free(mem, settings);
}

c_fn void nghttp2_session_del(nghttp2_session * session) {
  nghttp2_mem * mem;
  nghttp2_inflight_settings * settings;
  size_t i;
  if (session == ((void *)0)) {
    return;
  }
  mem = &session->mem;
  for (settings = session->inflight_settings_head; settings; ) {
    nghttp2_inflight_settings * next = settings->next;
    inflight_settings_del(settings, mem);
    settings = next;
  }
  for (i = 0; i < (7 + 1); ++i) {
    nghttp2_pq_free(&session->sched[i].ob_data);
  }
  nghttp2_map_each(&session->streams, free_streams, session);
  nghttp2_map_free(&session->streams);
  ob_q_free(&session->ob_urgent, mem);
  ob_q_free(&session->ob_reg, mem);
  ob_q_free(&session->ob_syn, mem);
  active_outbound_item_reset(&session->aob, mem);
  session_inbound_frame_reset(session);
  nghttp2_hd_deflate_free(&session->hd_deflater);
  nghttp2_hd_inflate_free(&session->hd_inflater);
  nghttp2_bufs_free(&session->aob.framebufs);
  nghttp2_mem_free(mem, session);
}

c_fn static uint64_t pq_get_first_cycle(nghttp2_pq * pq) {
  nghttp2_stream * stream;
  if (nghttp2_pq_empty(pq)) {
    return 0;
  }
  stream = ((nghttp2_stream *)(void *)((char *)(nghttp2_pq_top(pq)) - __builtin_offsetof(nghttp2_stream, pq_entry)));
  return stream->cycle;
}

c_fn static void session_update_sched_max_cycle(nghttp2_session * session, uint32_t urgency, uint64_t cycle) {
  if (cycle - session->sched[urgency].max_cycle <= ((uint64_t)((1 << 24) - 1))) {
    session->sched[urgency].max_cycle = cycle;
  }
}

c_fn static int session_ob_data_push(nghttp2_session * session, nghttp2_stream * stream) {
  int rv;
  uint32_t urgency;
  int inc;
  nghttp2_pq * pq;
  ((void)(sizeof(((stream->queued == 0) ? 1 : 0))), __c_stmt_expr({ if (stream->queued == 0) { } else __assert_fail("stream->queued == 0", __FILE__, 873, __PRETTY_FUNCTION__); }));
  urgency = ((uint32_t)((stream->extpri) & ~128U));
  inc = (((stream->extpri) & 128U) != 0);
  ((void)(sizeof(((urgency < (7 + 1)) ? 1 : 0))), __c_stmt_expr({ if (urgency < (7 + 1)) { } else __assert_fail("urgency < NGHTTP2_EXTPRI_URGENCY_LEVELS", __FILE__, 878, __PRETTY_FUNCTION__); }));
  pq = &session->sched[urgency].ob_data;
  if (nghttp2_pq_empty(pq)) {
    session->sched[urgency].max_cycle = 0;
  }
  stream->cycle = pq_get_first_cycle(pq);
  if (inc) {
    if (stream->last_writelen) {
      stream->cycle += stream->last_writelen;
    } else {
      stream->cycle = session->sched[urgency].max_cycle;
    }
  }
  session_update_sched_max_cycle(session, urgency, stream->cycle);
  rv = nghttp2_pq_push(pq, &stream->pq_entry);
  if (rv != 0) {
    return rv;
  }
  stream->queued = 1;
  return 0;
}

c_fn static void session_ob_data_remove(nghttp2_session * session, nghttp2_stream * stream) {
  uint32_t urgency;
  ((void)(sizeof(((stream->queued == 1) ? 1 : 0))), __c_stmt_expr({ if (stream->queued == 1) { } else __assert_fail("stream->queued == 1", __FILE__, 911, __PRETTY_FUNCTION__); }));
  urgency = ((uint32_t)((stream->extpri) & ~128U));
  ((void)(sizeof(((urgency < (7 + 1)) ? 1 : 0))), __c_stmt_expr({ if (urgency < (7 + 1)) { } else __assert_fail("urgency < NGHTTP2_EXTPRI_URGENCY_LEVELS", __FILE__, 915, __PRETTY_FUNCTION__); }));
  nghttp2_pq_remove(&session->sched[urgency].ob_data, &stream->pq_entry);
  stream->queued = 0;
}

c_fn static int session_attach_stream_item(nghttp2_session * session, nghttp2_stream * stream, nghttp2_outbound_item * item) {
  int rv;
  nghttp2_stream_attach_item(stream, item);
  rv = session_ob_data_push(session, stream);
  if (rv != 0) {
    nghttp2_stream_detach_item(stream);
    return rv;
  }
  return 0;
}

c_fn static void session_detach_stream_item(nghttp2_session * session, nghttp2_stream * stream) {
  nghttp2_stream_detach_item(stream);
  if (!stream->queued) {
    return;
  }
  session_ob_data_remove(session, stream);
}

c_fn static void session_defer_stream_item(nghttp2_session * session, nghttp2_stream * stream, uint8_t flags) {
  nghttp2_stream_defer_item(stream, flags);
  if (!stream->queued) {
    return;
  }
  session_ob_data_remove(session, stream);
}

c_fn static int session_resume_deferred_stream_item(nghttp2_session * session, nghttp2_stream * stream, uint8_t flags) {
  nghttp2_stream_resume_deferred_item(stream, flags);
  if (stream->flags & (4U | 8U)) {
    return 0;
  }
  return session_ob_data_push(session, stream);
}

c_fn static nghttp2_outbound_item * session_sched_get_next_outbound_item(nghttp2_session * session) {
  size_t i;
  nghttp2_pq_entry * ent;
  nghttp2_stream * stream;
  for (i = 0; i < (7 + 1); ++i) {
    ent = nghttp2_pq_top(&session->sched[i].ob_data);
    if (!ent) {
      continue;
    }
    stream = ((nghttp2_stream *)(void *)((char *)(ent) - __builtin_offsetof(nghttp2_stream, pq_entry)));
    return stream->item;
  }
  return ((void *)0);
}

c_fn static int session_sched_empty(nghttp2_session * session) {
  size_t i;
  for (i = 0; i < (7 + 1); ++i) {
    if (!nghttp2_pq_empty(&session->sched[i].ob_data)) {
      return 0;
    }
  }
  return 1;
}

c_fn static void session_sched_reschedule_stream(nghttp2_session * session, nghttp2_stream * stream) {
  nghttp2_pq * pq;
  uint32_t urgency = ((uint32_t)((stream->extpri) & ~128U));
  int inc = (((stream->extpri) & 128U) != 0);
  uint64_t penalty = (uint64_t)stream->last_writelen;
  int rv;
  (void)rv;
  ((void)(sizeof(((urgency < (7 + 1)) ? 1 : 0))), __c_stmt_expr({ if (urgency < (7 + 1)) { } else __assert_fail("urgency < NGHTTP2_EXTPRI_URGENCY_LEVELS", __FILE__, 1014, __PRETTY_FUNCTION__); }));
  pq = &session->sched[urgency].ob_data;
  if (!inc || nghttp2_pq_size(pq) == 1) {
    return;
  }
  nghttp2_pq_remove(pq, &stream->pq_entry);
  stream->cycle += penalty;
  session_update_sched_max_cycle(session, urgency, stream->cycle);
  rv = nghttp2_pq_push(pq, &stream->pq_entry);
  ((void)(sizeof(((0 == rv) ? 1 : 0))), __c_stmt_expr({ if (0 == rv) { } else __assert_fail("0 == rv", __FILE__, 1030, __PRETTY_FUNCTION__); }));
}

c_fn static int session_update_stream_priority(nghttp2_session * session, nghttp2_stream * stream, uint8_t u8extpri) {
  if (stream->extpri == u8extpri) {
    return 0;
  }
  if (stream->queued) {
    session_ob_data_remove(session, stream);
    stream->extpri = u8extpri;
    return session_ob_data_push(session, stream);
  }
  stream->extpri = u8extpri;
  return 0;
}

c_fn int nghttp2_session_add_item(nghttp2_session * session, nghttp2_outbound_item * item) {
  int rv = 0;
  nghttp2_stream * stream;
  nghttp2_frame * frame;
  frame = &item->frame;
  stream = nghttp2_session_get_stream(session, frame->hd.stream_id);
  switch (frame->hd.type) {
  case NGHTTP2_DATA:
    if (!stream) {
      return NGHTTP2_ERR_STREAM_CLOSED;
    }
  if (stream->item) {
    return NGHTTP2_ERR_DATA_EXIST;
  }
  rv = session_attach_stream_item(session, stream, item);
  if (rv != 0) {
    return rv;
  }
  return 0;
  case NGHTTP2_HEADERS:
    if (frame->headers.cat == NGHTTP2_HCAT_REQUEST || (stream && stream->state == NGHTTP2_STREAM_RESERVED)) {
      nghttp2_outbound_queue_push(&session->ob_syn, item);
      item->queued = 1;
      return 0;
    }
  nghttp2_outbound_queue_push(&session->ob_reg, item);
  item->queued = 1;
  return 0;
  case NGHTTP2_SETTINGS:
  case NGHTTP2_PING:
    nghttp2_outbound_queue_push(&session->ob_urgent, item);
  item->queued = 1;
  return 0;
  case NGHTTP2_RST_STREAM:
    if (stream) {
      if (stream->state != NGHTTP2_STREAM_CLOSING && !(stream->flags & 1U) && !nghttp2_session_is_my_stream_id(session, stream->stream_id)) {
        ++session->num_incoming_closing_streams;
      }
      stream->state = NGHTTP2_STREAM_CLOSING;
    }
  nghttp2_outbound_queue_push(&session->ob_reg, item);
  item->queued = 1;
  return 0;
  case NGHTTP2_PUSH_PROMISE:
    {
      nghttp2_headers_aux_data * aux_data;
      aux_data = &item->aux_data.headers;
      if (!stream) {
        return NGHTTP2_ERR_STREAM_CLOSED;
      }
      if (!nghttp2_session_open_stream(session, frame->push_promise.promised_stream_id, 0U, NGHTTP2_STREAM_RESERVED, aux_data->stream_user_data)) {
        return NGHTTP2_ERR_NOMEM;
      }
      nghttp2_outbound_queue_push(&session->ob_reg, item);
      item->queued = 1;
      return 0;
    }
  case NGHTTP2_WINDOW_UPDATE:
    if (stream) {
      stream->window_update_queued = 1;
    } else
      if (frame->hd.stream_id == 0) {
        session->window_update_queued = 1;
      }
  nghttp2_outbound_queue_push(&session->ob_reg, item);
  item->queued = 1;
  return 0;
  default:
    nghttp2_outbound_queue_push(&session->ob_reg, item);
  item->queued = 1;
  return 0;
  }
}

c_fn int nghttp2_session_add_rst_stream(nghttp2_session * session, int32_t stream_id, uint32_t error_code) {
  return nghttp2_session_add_rst_stream_continue(session, stream_id, error_code, 1);
}

c_fn int nghttp2_session_add_rst_stream_continue(nghttp2_session * session, int32_t stream_id, uint32_t error_code, int continue_without_stream) {
  int rv;
  nghttp2_outbound_item * item;
  nghttp2_frame * frame;
  nghttp2_stream * stream;
  nghttp2_mem * mem;
  mem = &session->mem;
  stream = nghttp2_session_get_stream(session, stream_id);
  if (stream && stream->state == NGHTTP2_STREAM_CLOSING) {
    return 0;
  }
  if (nghttp2_session_is_my_stream_id(session, stream_id)) {
    if ((uint32_t)stream_id >= session->next_stream_id) {
      return 0;
    }
  } else
    if (session->last_recv_stream_id < stream_id) {
      return 0;
    }
  if (!session->server && nghttp2_session_is_my_stream_id(session, stream_id) && ((&session->ob_syn)->head)) {
    nghttp2_headers_aux_data * aux_data;
    nghttp2_frame * headers_frame;
    nghttp2_outbound_item * prev;
    headers_frame = &((&session->ob_syn)->head)->frame;
    ((void)(sizeof(((headers_frame->hd.type == NGHTTP2_HEADERS) ? 1 : 0))), __c_stmt_expr({ if (headers_frame->hd.type == NGHTTP2_HEADERS) { } else __assert_fail("headers_frame->hd.type == NGHTTP2_HEADERS", __FILE__, 1196, __PRETTY_FUNCTION__); }));
    if (headers_frame->hd.stream_id <= stream_id) {
      for (prev = ((void *)0), item = session->ob_syn.head; item; prev = item, item = item->qnext) {
        aux_data = &item->aux_data.headers;
        if (item->frame.hd.stream_id < stream_id) {
          continue;
        }
        if (item->frame.hd.stream_id > stream_id) {
          break;
        }
        aux_data->error_code = error_code;
        aux_data->canceled = 1;
        nghttp2_outbound_queue_remove(&session->ob_syn, prev, item);
        nghttp2_outbound_queue_push(&session->ob_reg, item);
        return 0;
      }
    }
  }
  if (!continue_without_stream && !stream) {
    return 0;
  }
  item = nghttp2_mem_malloc(mem, (sizeof(nghttp2_outbound_item)));
  if (item == ((void *)0)) {
    return NGHTTP2_ERR_NOMEM;
  }
  nghttp2_outbound_item_init(item);
  frame = &item->frame;
  nghttp2_frame_rst_stream_init(&frame->rst_stream, stream_id, error_code);
  item->aux_data.rst_stream.continue_without_stream = (uint8_t)(continue_without_stream != 0);
  rv = nghttp2_session_add_item(session, item);
  if (rv != 0) {
    nghttp2_frame_rst_stream_free(&frame->rst_stream);
    nghttp2_mem_free(mem, item);
    return rv;
  }
  return 0;
}

c_fn nghttp2_stream * nghttp2_session_open_stream(nghttp2_session * session, int32_t stream_id, uint8_t flags, nghttp2_stream_state initial_state, void * stream_user_data) {
  int rv;
  nghttp2_stream * stream;
  int stream_alloc = 0;
  nghttp2_mem * mem;
  mem = &session->mem;
  stream = nghttp2_session_get_stream_raw(session, stream_id);
  if (session->opt_flags & 64U) {
    flags |= 64U;
  }
  if (stream) {
    ((void)(sizeof(((stream->state == NGHTTP2_STREAM_IDLE) ? 1 : 0))), __c_stmt_expr({ if (stream->state == NGHTTP2_STREAM_IDLE) { } else __assert_fail("stream->state == NGHTTP2_STREAM_IDLE", __FILE__, 1277, __PRETTY_FUNCTION__); }));
    ((void)(sizeof(((initial_state != NGHTTP2_STREAM_IDLE) ? 1 : 0))), __c_stmt_expr({ if (initial_state != NGHTTP2_STREAM_IDLE) { } else __assert_fail("initial_state != NGHTTP2_STREAM_IDLE", __FILE__, 1278, __PRETTY_FUNCTION__); }));
    .-session->num_idle_streams;
  } else {
    stream = nghttp2_mem_malloc(mem, (sizeof(nghttp2_stream)));
    if (stream == ((void *)0)) {
      return ((void *)0);
    }
    stream_alloc = 1;
  }
  if (initial_state == NGHTTP2_STREAM_RESERVED) {
    flags |= 1U;
  }
  if (stream_alloc) {
    nghttp2_stream_init(stream, stream_id, flags, initial_state, (int32_t)session->remote_settings.initial_window_size, (int32_t)session->local_settings.initial_window_size, stream_user_data);
    stream->seq = session->stream_seq++;
    if (!session->server) {
      stream->extpri |= 128U;
    }
    rv = nghttp2_map_insert(&session->streams, (nghttp2_map_key_type)stream_id, stream);
    if (rv != 0) {
      nghttp2_stream_free(stream);
      nghttp2_mem_free(mem, stream);
      return ((void *)0);
    }
  } else {
    stream->flags = flags;
    stream->state = initial_state;
    stream->stream_user_data = stream_user_data;
  }
  switch (initial_state) {
  case NGHTTP2_STREAM_RESERVED:
    if (nghttp2_session_is_my_stream_id(session, stream_id)) {
      nghttp2_stream_shutdown(stream, 1U);
    } else {
      nghttp2_stream_shutdown(stream, 2U);
      ++session->num_incoming_reserved_streams;
    }
  break;
  case NGHTTP2_STREAM_IDLE:
    ++session->num_idle_streams;
  break;
  default:
    if (nghttp2_session_is_my_stream_id(session, stream_id)) {
      ++session->num_outgoing_streams;
    } else {
      ++session->num_incoming_streams;
    }
  }
  return stream;
}

c_fn int nghttp2_session_close_stream(nghttp2_session * session, int32_t stream_id, uint32_t error_code) {
  nghttp2_stream * stream;
  nghttp2_mem * mem;
  int is_my_stream_id;
  mem = &session->mem;
  stream = nghttp2_session_get_stream(session, stream_id);
  if (!stream) {
    return NGHTTP2_ERR_INVALID_ARGUMENT;
  }
  do {
  } while (0);
  if (session->callbacks.on_stream_close_callback) {
    if (session->callbacks.on_stream_close_callback(session, stream_id, error_code, session->user_data) != 0) {
      return NGHTTP2_ERR_CALLBACK_FAILURE;
    }
  }
  if (stream->item) {
    nghttp2_outbound_item * item;
    item = stream->item;
    session_detach_stream_item(session, stream);
    if (!item->queued && item != session->aob.item) {
      nghttp2_outbound_item_free(item, mem);
      nghttp2_mem_free(mem, item);
    }
  }
  is_my_stream_id = nghttp2_session_is_my_stream_id(session, stream_id);
  if ((stream->flags & 1U)) {
    if (!is_my_stream_id) {
      .-session->num_incoming_reserved_streams;
    }
  } else {
    if (is_my_stream_id) {
      .-session->num_outgoing_streams;
    } else {
      .-session->num_incoming_streams;
      if (stream->state == NGHTTP2_STREAM_CLOSING) {
        .-session->num_incoming_closing_streams;
      }
    }
  }
  stream->flags |= 2U;
  nghttp2_session_destroy_stream(session, stream);
  return 0;
}

c_fn void nghttp2_session_destroy_stream(nghttp2_session * session, nghttp2_stream * stream) {
  nghttp2_mem * mem;
  do {
  } while (0);
  mem = &session->mem;
  if (stream->queued) {
    session_ob_data_remove(session, stream);
  }
  nghttp2_map_remove(&session->streams, (nghttp2_map_key_type)stream->stream_id);
  nghttp2_stream_free(stream);
  nghttp2_mem_free(mem, stream);
}

c_fn int nghttp2_session_close_stream_if_shut_rdwr(nghttp2_session * session, nghttp2_stream * stream) {
  if ((stream->shut_flags & (1U | 2U)) == (1U | 2U)) {
    return nghttp2_session_close_stream(session, stream->stream_id, NGHTTP2_NO_ERROR);
  }
  return 0;
}

c_fn static int session_allow_incoming_new_stream(nghttp2_session * session) {
  return (session->goaway_flags & (1U | 4U)) == 0;
}

c_fn static int session_is_closing(nghttp2_session * session) {
  return (session->goaway_flags & 1U) != 0 || session->iframe.state == NGHTTP2_IB_IGN_ALL || (nghttp2_session_want_read(session) == 0 && nghttp2_session_want_write(session) == 0);
}

c_fn static int session_predicate_for_stream_send(nghttp2_session * session, nghttp2_stream * stream) {
  if (stream == ((void *)0)) {
    return NGHTTP2_ERR_STREAM_CLOSED;
  }
  if (session_is_closing(session)) {
    return NGHTTP2_ERR_SESSION_CLOSING;
  }
  if (stream->shut_flags & 2U) {
    return NGHTTP2_ERR_STREAM_SHUT_WR;
  }
  return 0;
}

c_fn int nghttp2_session_check_request_allowed(nghttp2_session * session) {
  return !session->server && session->next_stream_id <= (2147483647) && (session->goaway_flags & 8U) == 0 && !session_is_closing(session);
}

c_fn static int session_predicate_request_headers_send(nghttp2_session * session, nghttp2_outbound_item * item) {
  if (item->aux_data.headers.canceled) {
    return NGHTTP2_ERR_STREAM_CLOSING;
  }
  if ((session->goaway_flags & 8U) || session_is_closing(session)) {
    return NGHTTP2_ERR_START_STREAM_NOT_ALLOWED;
  }
  return 0;
}

c_fn static int session_predicate_response_headers_send(nghttp2_session * session, nghttp2_stream * stream) {
  int rv;
  rv = session_predicate_for_stream_send(session, stream);
  if (rv != 0) {
    return rv;
  }
  ((void)(sizeof(((stream) ? 1 : 0))), __c_stmt_expr({ if (stream) { } else __assert_fail("stream", __FILE__, 1569, __PRETTY_FUNCTION__); }));
  if (!session->server) {
    return NGHTTP2_ERR_PROTO;
  }
  if (nghttp2_session_is_my_stream_id(session, stream->stream_id)) {
    return NGHTTP2_ERR_INVALID_STREAM_ID;
  }
  switch (stream->state) {
  case NGHTTP2_STREAM_OPENING:
    return 0;
  case NGHTTP2_STREAM_CLOSING:
    return NGHTTP2_ERR_STREAM_CLOSING;
  default:
    return NGHTTP2_ERR_INVALID_STREAM_STATE;
  }
}

c_fn static int session_predicate_push_response_headers_send(nghttp2_session * session, nghttp2_stream * stream) {
  int rv;
  rv = session_predicate_for_stream_send(session, stream);
  if (rv != 0) {
    return rv;
  }
  ((void)(sizeof(((stream) ? 1 : 0))), __c_stmt_expr({ if (stream) { } else __assert_fail("stream", __FILE__, 1619, __PRETTY_FUNCTION__); }));
  if (!session->server) {
    return NGHTTP2_ERR_PROTO;
  }
  if (stream->state != NGHTTP2_STREAM_RESERVED) {
    return NGHTTP2_ERR_PROTO;
  }
  if (session->goaway_flags & 8U) {
    return NGHTTP2_ERR_START_STREAM_NOT_ALLOWED;
  }
  return 0;
}

c_fn static int session_predicate_headers_send(nghttp2_session * session, nghttp2_stream * stream) {
  int rv;
  rv = session_predicate_for_stream_send(session, stream);
  if (rv != 0) {
    return rv;
  }
  ((void)(sizeof(((stream) ? 1 : 0))), __c_stmt_expr({ if (stream) { } else __assert_fail("stream", __FILE__, 1659, __PRETTY_FUNCTION__); }));
  switch (stream->state) {
  case NGHTTP2_STREAM_OPENED:
    return 0;
  case NGHTTP2_STREAM_CLOSING:
    return NGHTTP2_ERR_STREAM_CLOSING;
  default:
    if (nghttp2_session_is_my_stream_id(session, stream->stream_id)) {
      return 0;
    }
  return NGHTTP2_ERR_INVALID_STREAM_STATE;
  }
}

c_fn static int session_predicate_push_promise_send(nghttp2_session * session, nghttp2_stream * stream) {
  int rv;
  if (!session->server) {
    return NGHTTP2_ERR_PROTO;
  }
  rv = session_predicate_for_stream_send(session, stream);
  if (rv != 0) {
    return rv;
  }
  ((void)(sizeof(((stream) ? 1 : 0))), __c_stmt_expr({ if (stream) { } else __assert_fail("stream", __FILE__, 1712, __PRETTY_FUNCTION__); }));
  if (session->remote_settings.enable_push == 0) {
    return NGHTTP2_ERR_PUSH_DISABLED;
  }
  if (stream->state == NGHTTP2_STREAM_CLOSING) {
    return NGHTTP2_ERR_STREAM_CLOSING;
  }
  if (session->goaway_flags & 8U) {
    return NGHTTP2_ERR_START_STREAM_NOT_ALLOWED;
  }
  return 0;
}

c_fn static int session_predicate_window_update_send(nghttp2_session * session, int32_t stream_id) {
  nghttp2_stream * stream;
  if (session_is_closing(session)) {
    return NGHTTP2_ERR_SESSION_CLOSING;
  }
  if (stream_id == 0) {
    return 0;
  }
  stream = nghttp2_session_get_stream(session, stream_id);
  if (stream == ((void *)0)) {
    return NGHTTP2_ERR_STREAM_CLOSED;
  }
  if (stream->state == NGHTTP2_STREAM_CLOSING) {
    return NGHTTP2_ERR_STREAM_CLOSING;
  }
  if (state_reserved_local(session, stream)) {
    return NGHTTP2_ERR_INVALID_STREAM_STATE;
  }
  return 0;
}

c_fn static int session_predicate_altsvc_send(nghttp2_session * session, int32_t stream_id) {
  nghttp2_stream * stream;
  if (session_is_closing(session)) {
    return NGHTTP2_ERR_SESSION_CLOSING;
  }
  if (stream_id == 0) {
    return 0;
  }
  stream = nghttp2_session_get_stream(session, stream_id);
  if (stream == ((void *)0)) {
    return NGHTTP2_ERR_STREAM_CLOSED;
  }
  if (stream->state == NGHTTP2_STREAM_CLOSING) {
    return NGHTTP2_ERR_STREAM_CLOSING;
  }
  return 0;
}

c_fn static int session_predicate_origin_send(nghttp2_session * session) {
  if (session_is_closing(session)) {
    return NGHTTP2_ERR_SESSION_CLOSING;
  }
  return 0;
}

c_fn static int session_predicate_priority_update_send(nghttp2_session * session, int32_t stream_id) {
  nghttp2_stream * stream;
  if (session_is_closing(session)) {
    return NGHTTP2_ERR_SESSION_CLOSING;
  }
  stream = nghttp2_session_get_stream(session, stream_id);
  if (stream == ((void *)0)) {
    return 0;
  }
  if (stream->state == NGHTTP2_STREAM_CLOSING) {
    return NGHTTP2_ERR_STREAM_CLOSING;
  }
  if (stream->shut_flags & 1U) {
    return NGHTTP2_ERR_INVALID_STREAM_STATE;
  }
  return 0;
}

c_fn static nghttp2_ssize nghttp2_session_enforce_flow_control_limits(nghttp2_session * session, nghttp2_stream * stream, nghttp2_ssize requested_window_size) {
  do {
  } while (0);
  return nghttp2_min_int32(nghttp2_min_int32(nghttp2_min_int32((int32_t)requested_window_size, stream->remote_window_size), session->remote_window_size), (int32_t)session->remote_settings.max_frame_size);
}

c_fn static size_t nghttp2_session_next_data_read(nghttp2_session * session, nghttp2_stream * stream) {
  nghttp2_ssize window_size;
  window_size = nghttp2_session_enforce_flow_control_limits(session, stream, (1 << 14));
  do {
  } while (0);
  return window_size > 0 ? (size_t)window_size : 0;
}

c_fn static int nghttp2_session_predicate_data_send(nghttp2_session * session, nghttp2_stream * stream) {
  int rv;
  rv = session_predicate_for_stream_send(session, stream);
  if (rv != 0) {
    return rv;
  }
  ((void)(sizeof(((stream) ? 1 : 0))), __c_stmt_expr({ if (stream) { } else __assert_fail("stream", __FILE__, 1881, __PRETTY_FUNCTION__); }));
  if (nghttp2_session_is_my_stream_id(session, stream->stream_id)) {
    if (stream->state == NGHTTP2_STREAM_CLOSING) {
      return NGHTTP2_ERR_STREAM_CLOSING;
    }
    if (stream->state == NGHTTP2_STREAM_RESERVED) {
      return NGHTTP2_ERR_INVALID_STREAM_STATE;
    }
    return 0;
  }
  if (stream->state == NGHTTP2_STREAM_OPENED) {
    return 0;
  }
  if (stream->state == NGHTTP2_STREAM_CLOSING) {
    return NGHTTP2_ERR_STREAM_CLOSING;
  }
  return NGHTTP2_ERR_INVALID_STREAM_STATE;
}

c_fn static nghttp2_ssize session_call_select_padding(nghttp2_session * session, const nghttp2_frame * frame, size_t max_payloadlen) {
  nghttp2_ssize rv;
  size_t max_paddedlen;
  if (frame->hd.length >= max_payloadlen || (!session->callbacks.select_padding_callback2 && !session->callbacks.select_padding_callback)) {
    return (nghttp2_ssize)frame->hd.length;
  }
  max_paddedlen = nghttp2_min_size(frame->hd.length + 256, max_payloadlen);
  if (session->callbacks.select_padding_callback2) {
    rv = session->callbacks.select_padding_callback2(session, frame, max_paddedlen, session->user_data);
  } else {
    rv = (nghttp2_ssize)session->callbacks.select_padding_callback(session, frame, max_paddedlen, session->user_data);
  }
  if (rv < (nghttp2_ssize)frame->hd.length || rv > (nghttp2_ssize)max_paddedlen) {
    return NGHTTP2_ERR_CALLBACK_FAILURE;
  }
  return rv;
}

c_fn static int session_headers_add_pad(nghttp2_session * session, nghttp2_frame * frame) {
  nghttp2_ssize padded_payloadlen;
  nghttp2_active_outbound_item * aob;
  nghttp2_bufs * framebufs;
  size_t padlen;
  size_t max_payloadlen;
  aob = &session->aob;
  framebufs = &aob->framebufs;
  max_payloadlen = nghttp2_min_size(16384, frame->hd.length + 256);
  padded_payloadlen = session_call_select_padding(session, frame, max_payloadlen);
  if (nghttp2_is_fatal((int)padded_payloadlen)) {
    return (int)padded_payloadlen;
  }
  padlen = (size_t)padded_payloadlen - frame->hd.length;
  do {
  } while (0);
  nghttp2_frame_add_pad(framebufs, &frame->hd, padlen, 0);
  frame->headers.padlen = padlen;
  return 0;
}

c_fn static size_t session_estimate_headers_payload(nghttp2_session * session, const nghttp2_nv * nva, size_t nvlen, size_t additional) {
  size_t n = nghttp2_hd_deflate_bound(&session->hd_deflater, nva, nvlen);
  if (additional > (18446744073709551615UL) - n) {
    return (18446744073709551615UL);
  }
  return n + additional;
}

c_fn static int session_pack_extension(nghttp2_session * session, nghttp2_bufs * bufs, nghttp2_frame * frame) {
  nghttp2_ssize rv;
  nghttp2_buf * buf;
  size_t buflen;
  size_t framelen;
  ((void)(sizeof(((session->callbacks.pack_extension_callback2 || session->callbacks.pack_extension_callback) ? 1 : 0))), __c_stmt_expr({ if (session->callbacks.pack_extension_callback2 || session->callbacks.pack_extension_callback) { } else __assert_fail("session->callbacks.pack_extension_callback2 || session->callbacks.pack_extension_callback", __FILE__, 1991, __PRETTY_FUNCTION__); }));
  buf = &bufs->head->buf;
  buflen = nghttp2_min_size(((size_t)((buf)->end - (buf)->last)), 16384);
  if (session->callbacks.pack_extension_callback2) {
    rv = session->callbacks.pack_extension_callback2(session, buf->last, buflen, frame, session->user_data);
  } else {
    rv = (nghttp2_ssize)session->callbacks.pack_extension_callback(session, buf->last, buflen, frame, session->user_data);
  }
  if (rv == NGHTTP2_ERR_CANCEL) {
    return (int)rv;
  }
  if (rv < 0 || (size_t)rv > buflen) {
    return NGHTTP2_ERR_CALLBACK_FAILURE;
  }
  framelen = (size_t)rv;
  frame->hd.length = framelen;
  ((void)(sizeof(((buf->pos == buf->last) ? 1 : 0))), __c_stmt_expr({ if (buf->pos == buf->last) { } else __assert_fail("buf->pos == buf->last", __FILE__, 2015, __PRETTY_FUNCTION__); }));
  buf->last += framelen;
  buf->pos -= 9;
  nghttp2_frame_pack_frame_hd(buf->pos, &frame->hd);
  return 0;
}

c_fn static int session_prep_frame(nghttp2_session * session, nghttp2_outbound_item * item) {
  int rv;
  nghttp2_frame * frame;
  nghttp2_mem * mem;
  mem = &session->mem;
  frame = &item->frame;
  switch (frame->hd.type) {
  case NGHTTP2_DATA:
    {
      size_t next_readmax;
      nghttp2_stream * stream;
      stream = nghttp2_session_get_stream(session, frame->hd.stream_id);
      if (stream) {
        ((void)(sizeof(((stream->item == item) ? 1 : 0))), __c_stmt_expr({ if (stream->item == item) { } else __assert_fail("stream->item == item", __FILE__, 2047, __PRETTY_FUNCTION__); }));
      }
      rv = nghttp2_session_predicate_data_send(session, stream);
      if (rv != 0) {
        stream = nghttp2_session_get_stream_raw(session, frame->hd.stream_id);
        if (stream) {
          session_detach_stream_item(session, stream);
        }
        return rv;
      }
      ((void)(sizeof(((stream) ? 1 : 0))), __c_stmt_expr({ if (stream) { } else __assert_fail("stream", __FILE__, 2063, __PRETTY_FUNCTION__); }));
      next_readmax = nghttp2_session_next_data_read(session, stream);
      if (next_readmax == 0) {
        ((void)(sizeof(((session->remote_window_size > 0) ? 1 : 0))), __c_stmt_expr({ if (session->remote_window_size > 0) { } else __assert_fail("session->remote_window_size > 0", __FILE__, 2069, __PRETTY_FUNCTION__); }));
        session_defer_stream_item(session, stream, 4U);
        session->aob.item = ((void *)0);
        active_outbound_item_reset(&session->aob, mem);
        return NGHTTP2_ERR_DEFERRED;
      }
      rv = nghttp2_session_pack_data(session, &session->aob.framebufs, next_readmax, frame, &item->aux_data.data, stream);
      if (rv == NGHTTP2_ERR_PAUSE) {
        return rv;
      }
      if (rv == NGHTTP2_ERR_DEFERRED) {
        session_defer_stream_item(session, stream, 8U);
        session->aob.item = ((void *)0);
        active_outbound_item_reset(&session->aob, mem);
        return NGHTTP2_ERR_DEFERRED;
      }
      if (rv == NGHTTP2_ERR_TEMPORAL_CALLBACK_FAILURE) {
        session_detach_stream_item(session, stream);
        rv = nghttp2_session_add_rst_stream(session, frame->hd.stream_id, NGHTTP2_INTERNAL_ERROR);
        if (nghttp2_is_fatal(rv)) {
          return rv;
        }
        return NGHTTP2_ERR_TEMPORAL_CALLBACK_FAILURE;
      }
      if (rv != 0) {
        session_detach_stream_item(session, stream);
        return rv;
      }
      return 0;
    }
  case NGHTTP2_HEADERS:
    {
      nghttp2_headers_aux_data * aux_data;
      size_t estimated_payloadlen;
      aux_data = &item->aux_data.headers;
      if (frame->headers.cat == NGHTTP2_HCAT_REQUEST) {
        nghttp2_stream * stream;
        stream = nghttp2_session_open_stream(session, frame->hd.stream_id, 0U, NGHTTP2_STREAM_INITIAL, aux_data->stream_user_data);
        if (stream == ((void *)0)) {
          return NGHTTP2_ERR_NOMEM;
        }
        rv = session_predicate_request_headers_send(session, item);
        if (rv != 0) {
          return rv;
        }
        if (session_enforce_http_messaging(session)) {
          nghttp2_http_record_request_method(stream, frame);
        }
      } else {
        nghttp2_stream * stream;
        stream = nghttp2_session_get_stream(session, frame->hd.stream_id);
        if (stream && stream->state == NGHTTP2_STREAM_RESERVED) {
          rv = session_predicate_push_response_headers_send(session, stream);
          if (rv == 0) {
            frame->headers.cat = NGHTTP2_HCAT_PUSH_RESPONSE;
            if (aux_data->stream_user_data) {
              stream->stream_user_data = aux_data->stream_user_data;
            }
          }
        } else
          if (session_predicate_response_headers_send(session, stream) == 0) {
            frame->headers.cat = NGHTTP2_HCAT_RESPONSE;
            rv = 0;
          } else {
            frame->headers.cat = NGHTTP2_HCAT_HEADERS;
            rv = session_predicate_headers_send(session, stream);
          }
        if (rv != 0) {
          return rv;
        }
      }
      estimated_payloadlen = session_estimate_headers_payload(session, frame->headers.nva, frame->headers.nvlen, 5);
      if (estimated_payloadlen > session->max_send_header_block_length) {
        return NGHTTP2_ERR_FRAME_SIZE_ERROR;
      }
      rv = nghttp2_frame_pack_headers(&session->aob.framebufs, &frame->headers, &session->hd_deflater);
      if (rv != 0) {
        return rv;
      }
      do {
      } while (0);
      rv = session_headers_add_pad(session, frame);
      if (rv != 0) {
        return rv;
      }
      do {
      } while (0);
      if (frame->headers.cat == NGHTTP2_HCAT_REQUEST) {
        ((void)(sizeof(((session->last_sent_stream_id < frame->hd.stream_id) ? 1 : 0))), __c_stmt_expr({ if (session->last_sent_stream_id < frame->hd.stream_id) { } else __assert_fail("session->last_sent_stream_id < frame->hd.stream_id", __FILE__, 2193, __PRETTY_FUNCTION__); }));
        session->last_sent_stream_id = frame->hd.stream_id;
      }
      return 0;
    }
  case NGHTTP2_PRIORITY:
    {
      if (session_is_closing(session)) {
        return NGHTTP2_ERR_SESSION_CLOSING;
      }
      nghttp2_frame_pack_priority(&session->aob.framebufs, &frame->priority);
      return 0;
    }
  case NGHTTP2_RST_STREAM:
    if (session_is_closing(session)) {
      return NGHTTP2_ERR_SESSION_CLOSING;
    }
  if (!item->aux_data.rst_stream.continue_without_stream && !nghttp2_session_get_stream(session, frame->rst_stream.hd.stream_id)) {
    return NGHTTP2_ERR_STREAM_CLOSED;
  }
  nghttp2_frame_pack_rst_stream(&session->aob.framebufs, &frame->rst_stream);
  return 0;
  case NGHTTP2_SETTINGS:
    {
      if (frame->hd.flags & NGHTTP2_FLAG_ACK) {
        ((void)(sizeof(((session->obq_flood_counter_ > 0) ? 1 : 0))), __c_stmt_expr({ if (session->obq_flood_counter_ > 0) { } else __assert_fail("session->obq_flood_counter_ > 0", __FILE__, 2227, __PRETTY_FUNCTION__); }));
        .-session->obq_flood_counter_;
        if (session_is_closing(session)) {
          return NGHTTP2_ERR_SESSION_CLOSING;
        }
      }
      rv = nghttp2_frame_pack_settings(&session->aob.framebufs, &frame->settings);
      if (rv != 0) {
        return rv;
      }
      return 0;
    }
  case NGHTTP2_PUSH_PROMISE:
    {
      nghttp2_stream * stream;
      size_t estimated_payloadlen;
      stream = nghttp2_session_get_stream(session, frame->hd.stream_id);
      rv = session_predicate_push_promise_send(session, stream);
      if (rv != 0) {
        return rv;
      }
      ((void)(sizeof(((stream) ? 1 : 0))), __c_stmt_expr({ if (stream) { } else __assert_fail("stream", __FILE__, 2258, __PRETTY_FUNCTION__); }));
      estimated_payloadlen = session_estimate_headers_payload(session, frame->push_promise.nva, frame->push_promise.nvlen, 0);
      if (estimated_payloadlen > session->max_send_header_block_length) {
        return NGHTTP2_ERR_FRAME_SIZE_ERROR;
      }
      rv = nghttp2_frame_pack_push_promise(&session->aob.framebufs, &frame->push_promise, &session->hd_deflater);
      if (rv != 0) {
        return rv;
      }
      rv = session_headers_add_pad(session, frame);
      if (rv != 0) {
        return rv;
      }
      ((void)(sizeof(((session->last_sent_stream_id + 2 <= frame->push_promise.promised_stream_id) ? 1 : 0))), __c_stmt_expr({ if (session->last_sent_stream_id + 2 <= frame->push_promise.promised_stream_id) { } else __assert_fail("session->last_sent_stream_id + 2 <= frame->push_promise.promised_stream_id", __FILE__, 2278, __PRETTY_FUNCTION__); }));
      session->last_sent_stream_id = frame->push_promise.promised_stream_id;
      return 0;
    }
  case NGHTTP2_PING:
    if (frame->hd.flags & NGHTTP2_FLAG_ACK) {
      ((void)(sizeof(((session->obq_flood_counter_ > 0) ? 1 : 0))), __c_stmt_expr({ if (session->obq_flood_counter_ > 0) { } else __assert_fail("session->obq_flood_counter_ > 0", __FILE__, 2285, __PRETTY_FUNCTION__); }));
      .-session->obq_flood_counter_;
    }
  if (session->goaway_flags & 1U) {
    return NGHTTP2_ERR_SESSION_CLOSING;
  }
  nghttp2_frame_pack_ping(&session->aob.framebufs, &frame->ping);
  return 0;
  case NGHTTP2_GOAWAY:
    rv = nghttp2_frame_pack_goaway(&session->aob.framebufs, &frame->goaway);
  if (rv != 0) {
    return rv;
  }
  return 0;
  case NGHTTP2_WINDOW_UPDATE:
    rv = session_predicate_window_update_send(session, frame->hd.stream_id);
  if (rv != 0) {
    return rv;
  }
  nghttp2_frame_pack_window_update(&session->aob.framebufs, &frame->window_update);
  return 0;
  case NGHTTP2_CONTINUATION:
    ((void)(sizeof(((0) ? 1 : 0))), __c_stmt_expr({ if (0) { } else __assert_fail("0", __FILE__, 2312, __PRETTY_FUNCTION__); }));
  return 0;
  default:
    {
      nghttp2_ext_aux_data * aux_data;
      aux_data = &item->aux_data.ext;
      if (aux_data->builtin == 0) {
        if (session_is_closing(session)) {
          return NGHTTP2_ERR_SESSION_CLOSING;
        }
        return session_pack_extension(session, &session->aob.framebufs, frame);
      }
      switch (frame->hd.type) {
      case NGHTTP2_ALTSVC:
        rv = session_predicate_altsvc_send(session, frame->hd.stream_id);
      if (rv != 0) {
        return rv;
      }
      nghttp2_frame_pack_altsvc(&session->aob.framebufs, &frame->ext);
      return 0;
      case NGHTTP2_ORIGIN:
        rv = session_predicate_origin_send(session);
      if (rv != 0) {
        return rv;
      }
      rv = nghttp2_frame_pack_origin(&session->aob.framebufs, &frame->ext);
      if (rv != 0) {
        return rv;
      }
      return 0;
      case NGHTTP2_PRIORITY_UPDATE:
        {
          nghttp2_ext_priority_update * priority_update = frame->ext.payload;
          rv = session_predicate_priority_update_send(session, priority_update->stream_id);
          if (rv != 0) {
            return rv;
          }
          nghttp2_frame_pack_priority_update(&session->aob.framebufs, &frame->ext);
          return 0;
        }
      default:
        ((void)(sizeof(((0) ? 1 : 0))), __c_stmt_expr({ if (0) { } else __assert_fail("0", __FILE__, 2365, __PRETTY_FUNCTION__); }));
      return 0;
      }
    }
  }
}

c_fn nghttp2_outbound_item * nghttp2_session_get_next_ob_item(nghttp2_session * session) {
  if (((&session->ob_urgent)->head)) {
    return ((&session->ob_urgent)->head);
  }
  if (((&session->ob_reg)->head)) {
    return ((&session->ob_reg)->head);
  }
  if (!session_is_outgoing_concurrent_streams_max(session)) {
    if (((&session->ob_syn)->head)) {
      return ((&session->ob_syn)->head);
    }
  }
  if (session->remote_window_size > 0) {
    return session_sched_get_next_outbound_item(session);
  }
  return ((void *)0);
}

c_fn nghttp2_outbound_item * nghttp2_session_pop_next_ob_item(nghttp2_session * session) {
  nghttp2_outbound_item * item;
  item = ((&session->ob_urgent)->head);
  if (item) {
    nghttp2_outbound_queue_pop(&session->ob_urgent);
    item->queued = 0;
    return item;
  }
  item = ((&session->ob_reg)->head);
  if (item) {
    nghttp2_outbound_queue_pop(&session->ob_reg);
    item->queued = 0;
    return item;
  }
  if (!session_is_outgoing_concurrent_streams_max(session)) {
    item = ((&session->ob_syn)->head);
    if (item) {
      nghttp2_outbound_queue_pop(&session->ob_syn);
      item->queued = 0;
      return item;
    }
  }
  if (session->remote_window_size > 0) {
    return session_sched_get_next_outbound_item(session);
  }
  return ((void *)0);
}

c_fn static int session_call_before_frame_send(nghttp2_session * session, nghttp2_frame * frame) {
  int rv;
  if (session->callbacks.before_frame_send_callback) {
    rv = session->callbacks.before_frame_send_callback(session, frame, session->user_data);
    if (rv == NGHTTP2_ERR_CANCEL) {
      return rv;
    }
    if (rv != 0) {
      return NGHTTP2_ERR_CALLBACK_FAILURE;
    }
  }
  return 0;
}

c_fn static int session_call_on_frame_send(nghttp2_session * session, nghttp2_frame * frame) {
  int rv;
  if (session->callbacks.on_frame_send_callback) {
    rv = session->callbacks.on_frame_send_callback(session, frame, session->user_data);
    if (rv != 0) {
      return NGHTTP2_ERR_CALLBACK_FAILURE;
    }
  }
  return 0;
}

c_fn static int find_stream_on_goaway_func(void * entry, void * ptr) {
  nghttp2_close_stream_on_goaway_arg * arg;
  nghttp2_stream * stream;
  arg = (nghttp2_close_stream_on_goaway_arg *)ptr;
  stream = (nghttp2_stream *)entry;
  if (nghttp2_session_is_my_stream_id(arg->session, stream->stream_id)) {
    if (arg->incoming) {
      return 0;
    }
  } else
    if (!arg->incoming) {
      return 0;
    }
  if (stream->state != NGHTTP2_STREAM_IDLE && (stream->flags & 2U) == 0 && stream->stream_id > arg->last_stream_id) {
    ((void)(sizeof(((stream->closed_next == ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (stream->closed_next == ((void *)0)) { } else __assert_fail("stream->closed_next == NULL", __FILE__, 2480, __PRETTY_FUNCTION__); }));
    if (arg->head) {
      stream->closed_next = arg->head;
      arg->head = stream;
    } else {
      arg->head = stream;
    }
  }
  return 0;
}

c_fn static int session_close_stream_on_goaway(nghttp2_session * session, int32_t last_stream_id, int incoming) {
  int rv;
  nghttp2_stream * stream;
  nghttp2_stream * next_stream;
  nghttp2_close_stream_on_goaway_arg arg = { session, ((void *)0), last_stream_id, incoming };
  rv = nghttp2_map_each(&session->streams, find_stream_on_goaway_func, &arg);
  ((void)(sizeof(((rv == 0) ? 1 : 0))), __c_stmt_expr({ if (rv == 0) { } else __assert_fail("rv == 0", __FILE__, 2505, __PRETTY_FUNCTION__); }));
  stream = arg.head;
  while (stream) {
    next_stream = stream->closed_next;
    stream->closed_next = ((void *)0);
    rv = nghttp2_session_close_stream(session, stream->stream_id, NGHTTP2_REFUSED_STREAM);
    stream = next_stream;
    if (nghttp2_is_fatal(rv)) {
      while (stream) {
        next_stream = stream->closed_next;
        stream->closed_next = ((void *)0);
        stream = next_stream;
      }
      return rv;
    }
  }
  return 0;
}

c_fn static void session_reschedule_stream(nghttp2_session * session, nghttp2_stream * stream) {
  stream->last_writelen = stream->item->frame.hd.length;
  session_sched_reschedule_stream(session, stream);
}

c_proto static int session_update_stream_consumed_size(nghttp2_session * session, nghttp2_stream * stream, size_t delta_size);

c_proto static int session_update_connection_consumed_size(nghttp2_session * session, size_t delta_size);

c_fn static int session_after_frame_sent1(nghttp2_session * session) {
  int rv;
  nghttp2_active_outbound_item * aob = &session->aob;
  nghttp2_outbound_item * item = aob->item;
  nghttp2_bufs * framebufs = &aob->framebufs;
  nghttp2_frame * frame;
  nghttp2_stream * stream;
  frame = &item->frame;
  if (frame->hd.type == NGHTTP2_DATA) {
    nghttp2_data_aux_data * aux_data;
    aux_data = &item->aux_data.data;
    stream = nghttp2_session_get_stream(session, frame->hd.stream_id);
    if (stream && aux_data->eof) {
      session_detach_stream_item(session, stream);
      if (session->callbacks.on_frame_send_callback) {
        rv = session_call_on_frame_send(session, frame);
        if (nghttp2_is_fatal(rv)) {
          return rv;
        }
      }
      if (frame->hd.flags & NGHTTP2_FLAG_END_STREAM) {
        int stream_closed;
        stream_closed = (stream->shut_flags & (1U | 2U)) == (1U | 2U);
        nghttp2_stream_shutdown(stream, 2U);
        if (stream->state != NGHTTP2_STREAM_CLOSING) {
          rv = nghttp2_session_close_stream_if_shut_rdwr(session, stream);
          if (nghttp2_is_fatal(rv)) {
            return rv;
          }
        }
        if (stream_closed) {
          stream = ((void *)0);
        }
      }
      return 0;
    }
    if (session->callbacks.on_frame_send_callback) {
      rv = session_call_on_frame_send(session, frame);
      if (nghttp2_is_fatal(rv)) {
        return rv;
      }
    }
    return 0;
  }
  if (frame->hd.type == NGHTTP2_HEADERS || frame->hd.type == NGHTTP2_PUSH_PROMISE) {
    if (nghttp2_bufs_next_present(framebufs)) {
      do {
      } while (0);
      return 0;
    }
  }
  rv = session_call_on_frame_send(session, frame);
  if (nghttp2_is_fatal(rv)) {
    return rv;
  }
  switch (frame->hd.type) {
  case NGHTTP2_HEADERS:
    {
      nghttp2_headers_aux_data * aux_data;
      stream = nghttp2_session_get_stream(session, frame->hd.stream_id);
      if (!stream) {
        return 0;
      }
      switch (frame->headers.cat) {
      case NGHTTP2_HCAT_REQUEST:
        {
          if (stream->state != NGHTTP2_STREAM_CLOSING) {
            stream->state = NGHTTP2_STREAM_OPENING;
          }
          if (frame->hd.flags & NGHTTP2_FLAG_END_STREAM) {
            nghttp2_stream_shutdown(stream, 2U);
          }
          rv = nghttp2_session_close_stream_if_shut_rdwr(session, stream);
          if (nghttp2_is_fatal(rv)) {
            return rv;
          }
          aux_data = &item->aux_data.headers;
          if (nghttp2_data_provider_wrap_contains_read_callback(&aux_data->dpw)) {
            rv = nghttp2_submit_data_shared(session, NGHTTP2_FLAG_END_STREAM, frame->hd.stream_id, &aux_data->dpw);
            if (nghttp2_is_fatal(rv)) {
              return rv;
            }
          }
          return 0;
        }
      case NGHTTP2_HCAT_PUSH_RESPONSE:
        stream->flags = (uint8_t)(stream->flags & ~1U);
      ++session->num_outgoing_streams;
      case NGHTTP2_HCAT_RESPONSE:
        if (stream->state != NGHTTP2_STREAM_CLOSING) {
          stream->state = NGHTTP2_STREAM_OPENED;
        }
      case NGHTTP2_HCAT_HEADERS:
        if (frame->hd.flags & NGHTTP2_FLAG_END_STREAM) {
          nghttp2_stream_shutdown(stream, 2U);
        }
      if (stream->state != NGHTTP2_STREAM_CLOSING) {
        rv = nghttp2_session_close_stream_if_shut_rdwr(session, stream);
        if (nghttp2_is_fatal(rv)) {
          return rv;
        }
      }
      aux_data = &item->aux_data.headers;
      if (nghttp2_data_provider_wrap_contains_read_callback(&aux_data->dpw)) {
        rv = nghttp2_submit_data_shared(session, NGHTTP2_FLAG_END_STREAM, frame->hd.stream_id, &aux_data->dpw);
        if (nghttp2_is_fatal(rv)) {
          return rv;
        }
      }
      return 0;
      default:
        ((void)(sizeof(((0) ? 1 : 0))), __c_stmt_expr({ if (0) { } else __assert_fail("0", __FILE__, 2714, __PRETTY_FUNCTION__); }));
      return 0;
      }
    }
  case NGHTTP2_PRIORITY:
    return 0;
  case NGHTTP2_RST_STREAM:
    rv = nghttp2_session_close_stream(session, frame->hd.stream_id, frame->rst_stream.error_code);
  if (nghttp2_is_fatal(rv)) {
    return rv;
  }
  return 0;
  case NGHTTP2_GOAWAY:
    {
      nghttp2_goaway_aux_data * aux_data;
      aux_data = &item->aux_data.goaway;
      if ((aux_data->flags & NGHTTP2_GOAWAY_AUX_SHUTDOWN_NOTICE) == 0) {
        if (aux_data->flags & NGHTTP2_GOAWAY_AUX_TERM_ON_SEND) {
          session->goaway_flags |= 2U;
        }
        session->goaway_flags |= 4U;
        rv = session_close_stream_on_goaway(session, frame->goaway.last_stream_id, 1);
        if (nghttp2_is_fatal(rv)) {
          return rv;
        }
      }
      return 0;
    }
  case NGHTTP2_WINDOW_UPDATE:
    if (frame->hd.stream_id == 0) {
      session->window_update_queued = 0;
      if (session->opt_flags & 1U) {
        rv = session_update_connection_consumed_size(session, 0);
      } else {
        rv = nghttp2_session_update_recv_connection_window_size(session, 0);
      }
      if (nghttp2_is_fatal(rv)) {
        return rv;
      }
      return 0;
    }
  stream = nghttp2_session_get_stream(session, frame->hd.stream_id);
  if (!stream) {
    return 0;
  }
  stream->window_update_queued = 0;
  if (stream->shut_flags & 1U) {
    return 0;
  }
  if (session->opt_flags & 1U) {
    rv = session_update_stream_consumed_size(session, stream, 0);
  } else {
    rv = nghttp2_session_update_recv_stream_window_size(session, stream, 0, 1);
  }
  if (nghttp2_is_fatal(rv)) {
    return rv;
  }
  return 0;
  default:
    return 0;
  }
}

c_fn static void session_after_frame_sent2(nghttp2_session * session) {
  nghttp2_active_outbound_item * aob = &session->aob;
  nghttp2_outbound_item * item = aob->item;
  nghttp2_bufs * framebufs = &aob->framebufs;
  nghttp2_frame * frame;
  nghttp2_mem * mem;
  nghttp2_stream * stream;
  nghttp2_data_aux_data * aux_data;
  mem = &session->mem;
  frame = &item->frame;
  if (frame->hd.type != NGHTTP2_DATA) {
    if (frame->hd.type == NGHTTP2_HEADERS || frame->hd.type == NGHTTP2_PUSH_PROMISE) {
      if (nghttp2_bufs_next_present(framebufs)) {
        framebufs->cur = framebufs->cur->next;
        do {
        } while (0);
        return;
      }
    }
    active_outbound_item_reset(&session->aob, mem);
    return;
  }
  aux_data = &item->aux_data.data;
  if (aux_data->eof) {
    active_outbound_item_reset(aob, mem);
    return;
  }
  aux_data->no_copy = 0;
  stream = nghttp2_session_get_stream(session, frame->hd.stream_id);
  if (nghttp2_session_predicate_data_send(session, stream) != 0) {
    if (stream) {
      session_detach_stream_item(session, stream);
    }
    active_outbound_item_reset(aob, mem);
    return;
  }
  aob->item = ((void *)0);
  active_outbound_item_reset(&session->aob, mem);
  return;
}

c_fn static int session_call_send_data(nghttp2_session * session, nghttp2_outbound_item * item, nghttp2_bufs * framebufs) {
  int rv;
  nghttp2_buf * buf;
  size_t length;
  nghttp2_frame * frame;
  nghttp2_data_aux_data * aux_data;
  buf = &framebufs->cur->buf;
  frame = &item->frame;
  length = frame->hd.length - frame->data.padlen;
  aux_data = &item->aux_data.data;
  rv = session->callbacks.send_data_callback(session, frame, buf->pos, length, &aux_data->dpw.data_prd.v2.source, session->user_data);
  switch (rv) {
  case 0:
  case NGHTTP2_ERR_WOULDBLOCK:
  case NGHTTP2_ERR_PAUSE:
  case NGHTTP2_ERR_TEMPORAL_CALLBACK_FAILURE:
    return rv;
  default:
    return NGHTTP2_ERR_CALLBACK_FAILURE;
  }
}

c_fn static void session_update_remote_window(nghttp2_session * session, int32_t stream_id, size_t datalen) {
  nghttp2_stream * stream;
  session->remote_window_size -= (int32_t)datalen;
  stream = nghttp2_session_get_stream(session, stream_id);
  if (!stream) {
    return;
  }
  stream->remote_window_size -= (int32_t)datalen;
}

c_fn static nghttp2_ssize nghttp2_session_mem_send_internal(nghttp2_session * session, const uint8_t * * data_ptr, int fast_cb) {
  int rv;
  nghttp2_active_outbound_item * aob;
  nghttp2_bufs * framebufs;
  nghttp2_mem * mem;
  mem = &session->mem;
  aob = &session->aob;
  framebufs = &aob->framebufs;
  for (; ; ) {
    switch (aob->state) {
    case NGHTTP2_OB_POP_ITEM:
      {
        nghttp2_outbound_item * item;
        item = nghttp2_session_pop_next_ob_item(session);
        if (item == ((void *)0)) {
          return 0;
        }
        rv = session_prep_frame(session, item);
        if (rv == NGHTTP2_ERR_PAUSE) {
          return 0;
        }
        if (rv == NGHTTP2_ERR_DEFERRED) {
          do {
          } while (0);
          break;
        }
        if (rv < 0) {
          int32_t opened_stream_id = 0;
          uint32_t error_code = NGHTTP2_INTERNAL_ERROR;
          int rv2 = 0;
          do {
          } while (0);
          if (item->frame.hd.type != NGHTTP2_DATA && session->callbacks.on_frame_not_send_callback && is_non_fatal(rv)) {
            nghttp2_frame * frame = &item->frame;
            if (frame->hd.type != NGHTTP2_WINDOW_UPDATE && (frame->hd.type != NGHTTP2_RST_STREAM || rv != NGHTTP2_ERR_STREAM_CLOSED) && session->callbacks.on_frame_not_send_callback(session, frame, rv, session->user_data) != 0) {
              nghttp2_outbound_item_free(item, mem);
              nghttp2_mem_free(mem, item);
              return NGHTTP2_ERR_CALLBACK_FAILURE;
            }
          }
          switch (item->frame.hd.type) {
          case NGHTTP2_HEADERS:
            if (item->frame.headers.cat == NGHTTP2_HCAT_REQUEST) {
              opened_stream_id = item->frame.hd.stream_id;
              if (item->aux_data.headers.canceled) {
                error_code = item->aux_data.headers.error_code;
              } else {
                error_code = NGHTTP2_REFUSED_STREAM;
              }
            }
          break;
          case NGHTTP2_PUSH_PROMISE:
            opened_stream_id = item->frame.push_promise.promised_stream_id;
          break;
          }
          if (opened_stream_id) {
            rv2 = nghttp2_session_close_stream(session, opened_stream_id, error_code);
          }
          nghttp2_outbound_item_free(item, mem);
          nghttp2_mem_free(mem, item);
          active_outbound_item_reset(aob, mem);
          if (nghttp2_is_fatal(rv2)) {
            return rv2;
          }
          if (rv == NGHTTP2_ERR_HEADER_COMP) {
            rv = nghttp2_session_terminate_session(session, NGHTTP2_INTERNAL_ERROR);
          }
          if (nghttp2_is_fatal(rv)) {
            return rv;
          }
          break;
        }
        aob->item = item;
        do {
          (framebufs)->cur = (framebufs)->head;
        } while (0);
        if (item->frame.hd.type != NGHTTP2_DATA) {
          nghttp2_frame * frame;
          frame = &item->frame;
          do {
          } while (0);
          rv = session_call_before_frame_send(session, frame);
          if (nghttp2_is_fatal(rv)) {
            return rv;
          }
          if (rv == NGHTTP2_ERR_CANCEL) {
            int32_t opened_stream_id = 0;
            uint32_t error_code = NGHTTP2_INTERNAL_ERROR;
            if (session->callbacks.on_frame_not_send_callback) {
              if (session->callbacks.on_frame_not_send_callback(session, frame, rv, session->user_data) != 0) {
                return NGHTTP2_ERR_CALLBACK_FAILURE;
              }
            }
            switch (item->frame.hd.type) {
            case NGHTTP2_HEADERS:
            case NGHTTP2_PUSH_PROMISE:
              nghttp2_hd_deflate_change_table_size(&session->hd_deflater, 0);
            nghttp2_hd_deflate_change_table_size(&session->hd_deflater, session->remote_settings.header_table_size);
            break;
            }
            switch (item->frame.hd.type) {
            case NGHTTP2_HEADERS:
              if (item->frame.headers.cat == NGHTTP2_HCAT_REQUEST) {
                opened_stream_id = item->frame.hd.stream_id;
                error_code = NGHTTP2_REFUSED_STREAM;
              }
            break;
            case NGHTTP2_PUSH_PROMISE:
              opened_stream_id = item->frame.push_promise.promised_stream_id;
            break;
            }
            if (opened_stream_id) {
              int rv2;
              rv2 = nghttp2_session_close_stream(session, opened_stream_id, error_code);
              if (nghttp2_is_fatal(rv2)) {
                return rv2;
              }
            }
            active_outbound_item_reset(aob, mem);
            break;
          }
        } else {
          do {
          } while (0);
          if (item->aux_data.data.no_copy) {
            aob->state = NGHTTP2_OB_SEND_NO_COPY;
            break;
          }
        }
        do {
        } while (0);
        aob->state = NGHTTP2_OB_SEND_DATA;
        break;
      }
    case NGHTTP2_OB_SEND_DATA:
      {
        size_t datalen;
        nghttp2_buf * buf;
        buf = &framebufs->cur->buf;
        if (buf->pos == buf->last) {
          do {
          } while (0);
          if (fast_cb) {
            session_after_frame_sent2(session);
          } else {
            rv = session_after_frame_sent1(session);
            if (rv < 0) {
              ((void)(sizeof(((nghttp2_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (nghttp2_is_fatal(rv)) { } else __assert_fail("nghttp2_is_fatal(rv)", __FILE__, 3129, __PRETTY_FUNCTION__); }));
              return rv;
            }
            session_after_frame_sent2(session);
          }
          break;
        }
        *data_ptr = buf->pos;
        datalen = ((size_t)((buf)->last - (buf)->pos));
        buf->pos += datalen;
        return (nghttp2_ssize)datalen;
      }
    case NGHTTP2_OB_SEND_NO_COPY:
      {
        nghttp2_stream * stream;
        nghttp2_frame * frame;
        int pause;
        do {
        } while (0);
        frame = &aob->item->frame;
        stream = nghttp2_session_get_stream(session, frame->hd.stream_id);
        if (stream == ((void *)0)) {
          do {
          } while (0);
          active_outbound_item_reset(aob, mem);
          break;
        }
        rv = session_call_send_data(session, aob->item, framebufs);
        if (nghttp2_is_fatal(rv)) {
          return rv;
        }
        if (rv == NGHTTP2_ERR_TEMPORAL_CALLBACK_FAILURE) {
          session_detach_stream_item(session, stream);
          rv = nghttp2_session_add_rst_stream(session, frame->hd.stream_id, NGHTTP2_INTERNAL_ERROR);
          if (nghttp2_is_fatal(rv)) {
            return rv;
          }
          active_outbound_item_reset(aob, mem);
          break;
        }
        if (rv == NGHTTP2_ERR_WOULDBLOCK) {
          return 0;
        }
        session_update_remote_window(session, frame->hd.stream_id, frame->hd.length);
        pause = (rv == NGHTTP2_ERR_PAUSE);
        rv = session_after_frame_sent1(session);
        if (rv < 0) {
          ((void)(sizeof(((nghttp2_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (nghttp2_is_fatal(rv)) { } else __assert_fail("nghttp2_is_fatal(rv)", __FILE__, 3195, __PRETTY_FUNCTION__); }));
          return rv;
        }
        session_after_frame_sent2(session);
        if (pause) {
          return 0;
        }
        break;
      }
    case NGHTTP2_OB_SEND_CLIENT_MAGIC:
      {
        size_t datalen;
        nghttp2_buf * buf;
        buf = &framebufs->cur->buf;
        if (buf->pos == buf->last) {
          do {
          } while (0);
          active_outbound_item_reset(aob, mem);
          break;
        }
        *data_ptr = buf->pos;
        datalen = ((size_t)((buf)->last - (buf)->pos));
        buf->pos += datalen;
        return (nghttp2_ssize)datalen;
      }
    }
  }
}

c_fn ssize_t nghttp2_session_mem_send(nghttp2_session * session, const uint8_t * * data_ptr) {
  return (ssize_t)nghttp2_session_mem_send2(session, data_ptr);
}

c_fn nghttp2_ssize nghttp2_session_mem_send2(nghttp2_session * session, const uint8_t * * data_ptr) {
  int rv;
  nghttp2_ssize len;
  const nghttp2_frame * frame;
  *data_ptr = ((void *)0);
  len = nghttp2_session_mem_send_internal(session, data_ptr, 1);
  if (len <= 0) {
    return len;
  }
  if (session->aob.item) {
    frame = &session->aob.item->frame;
    if (frame->hd.type == NGHTTP2_DATA && (size_t)len == 9 + frame->hd.length) {
      session_update_remote_window(session, frame->hd.stream_id, frame->hd.length);
    }
    rv = session_after_frame_sent1(session);
    if (rv < 0) {
      ((void)(sizeof(((nghttp2_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (nghttp2_is_fatal(rv)) { } else __assert_fail("nghttp2_is_fatal(rv)", __FILE__, 3264, __PRETTY_FUNCTION__); }));
      return (nghttp2_ssize)rv;
    }
  }
  return len;
}

c_fn int nghttp2_session_send(nghttp2_session * session) {
  const uint8_t * data = ((void *)0);
  nghttp2_ssize datalen;
  nghttp2_ssize sentlen;
  nghttp2_bufs * framebufs;
  const nghttp2_frame * frame;
  framebufs = &session->aob.framebufs;
  for (; ; ) {
    datalen = nghttp2_session_mem_send_internal(session, &data, 0);
    if (datalen <= 0) {
      return (int)datalen;
    }
    if (session->callbacks.send_callback2) {
      sentlen = session->callbacks.send_callback2(session, data, (size_t)datalen, 0, session->user_data);
    } else
      if (session->callbacks.send_callback) {
        sentlen = (nghttp2_ssize)session->callbacks.send_callback(session, data, (size_t)datalen, 0, session->user_data);
      } else {
        framebufs->cur->buf.pos -= datalen;
        return NGHTTP2_ERR_CALLBACK_FAILURE;
      }
    if (sentlen < 0) {
      if (sentlen == NGHTTP2_ERR_WOULDBLOCK) {
        framebufs->cur->buf.pos -= datalen;
        return 0;
      }
      return NGHTTP2_ERR_CALLBACK_FAILURE;
    }
    if (sentlen > datalen) {
      return NGHTTP2_ERR_CALLBACK_FAILURE;
    }
    if (sentlen > 0 && session->aob.item) {
      frame = &session->aob.item->frame;
      if (frame->hd.type == NGHTTP2_DATA && (size_t)datalen == 9 + frame->hd.length) {
        session_update_remote_window(session, frame->hd.stream_id, frame->hd.length);
      }
    }
    framebufs->cur->buf.pos -= datalen - sentlen;
  }
}

c_fn static nghttp2_ssize session_recv(nghttp2_session * session, uint8_t * buf, size_t len) {
  nghttp2_ssize rv;
  if (session->callbacks.recv_callback2) {
    rv = session->callbacks.recv_callback2(session, buf, len, 0, session->user_data);
  } else
    if (session->callbacks.recv_callback) {
      rv = (nghttp2_ssize)session->callbacks.recv_callback(session, buf, len, 0, session->user_data);
    } else {
      return NGHTTP2_ERR_CALLBACK_FAILURE;
    }
  if (rv > 0) {
    if ((size_t)rv > len) {
      return NGHTTP2_ERR_CALLBACK_FAILURE;
    }
  } else
    if (rv < 0 && rv != NGHTTP2_ERR_WOULDBLOCK && rv != NGHTTP2_ERR_EOF) {
      return NGHTTP2_ERR_CALLBACK_FAILURE;
    }
  return rv;
}

c_fn static int session_call_on_begin_frame(nghttp2_session * session, const nghttp2_frame_hd * hd) {
  int rv;
  if (session->callbacks.on_begin_frame_callback) {
    rv = session->callbacks.on_begin_frame_callback(session, hd, session->user_data);
    if (rv != 0) {
      return NGHTTP2_ERR_CALLBACK_FAILURE;
    }
  }
  return 0;
}

c_fn static int session_call_on_frame_received(nghttp2_session * session, nghttp2_frame * frame) {
  int rv;
  if (session->callbacks.on_frame_recv_callback) {
    rv = session->callbacks.on_frame_recv_callback(session, frame, session->user_data);
    if (rv != 0) {
      return NGHTTP2_ERR_CALLBACK_FAILURE;
    }
  }
  return 0;
}

c_fn static int session_call_on_begin_headers(nghttp2_session * session, nghttp2_frame * frame) {
  int rv;
  do {
  } while (0);
  if (session->callbacks.on_begin_headers_callback) {
    rv = session->callbacks.on_begin_headers_callback(session, frame, session->user_data);
    if (rv == NGHTTP2_ERR_TEMPORAL_CALLBACK_FAILURE) {
      return rv;
    }
    if (rv != 0) {
      return NGHTTP2_ERR_CALLBACK_FAILURE;
    }
  }
  return 0;
}

c_fn static int session_call_on_header(nghttp2_session * session, const nghttp2_frame * frame, const nghttp2_hd_nv * nv) {
  int rv = 0;
  if (session->callbacks.on_header_callback2) {
    rv = session->callbacks.on_header_callback2(session, frame, nv->name, nv->value, nv->flags, session->user_data);
  } else
    if (session->callbacks.on_header_callback) {
      rv = session->callbacks.on_header_callback(session, frame, nv->name->base, nv->name->len, nv->value->base, nv->value->len, nv->flags, session->user_data);
    }
  if (rv == NGHTTP2_ERR_PAUSE || rv == NGHTTP2_ERR_TEMPORAL_CALLBACK_FAILURE) {
    return rv;
  }
  if (rv != 0) {
    return NGHTTP2_ERR_CALLBACK_FAILURE;
  }
  return 0;
}

c_fn static int session_call_on_invalid_header(nghttp2_session * session, const nghttp2_frame * frame, const nghttp2_hd_nv * nv) {
  int rv;
  if (session->callbacks.on_invalid_header_callback2) {
    rv = session->callbacks.on_invalid_header_callback2(session, frame, nv->name, nv->value, nv->flags, session->user_data);
  } else
    if (session->callbacks.on_invalid_header_callback) {
      rv = session->callbacks.on_invalid_header_callback(session, frame, nv->name->base, nv->name->len, nv->value->base, nv->value->len, nv->flags, session->user_data);
    } else {
      return 0;
    }
  if (rv == NGHTTP2_ERR_PAUSE || rv == NGHTTP2_ERR_TEMPORAL_CALLBACK_FAILURE) {
    return rv;
  }
  if (rv != 0) {
    return NGHTTP2_ERR_CALLBACK_FAILURE;
  }
  return 0;
}

c_fn static int session_call_on_extension_chunk_recv_callback(nghttp2_session * session, const uint8_t * data, size_t len) {
  int rv;
  nghttp2_inbound_frame * iframe = &session->iframe;
  nghttp2_frame * frame = &iframe->frame;
  if (session->callbacks.on_extension_chunk_recv_callback) {
    rv = session->callbacks.on_extension_chunk_recv_callback(session, &frame->hd, data, len, session->user_data);
    if (rv == NGHTTP2_ERR_CANCEL) {
      return rv;
    }
    if (rv != 0) {
      return NGHTTP2_ERR_CALLBACK_FAILURE;
    }
  }
  return 0;
}

c_fn static int session_call_unpack_extension_callback(nghttp2_session * session) {
  int rv;
  nghttp2_inbound_frame * iframe = &session->iframe;
  nghttp2_frame * frame = &iframe->frame;
  void * payload = ((void *)0);
  rv = session->callbacks.unpack_extension_callback(session, &payload, &frame->hd, session->user_data);
  if (rv == NGHTTP2_ERR_CANCEL) {
    return rv;
  }
  if (rv != 0) {
    return NGHTTP2_ERR_CALLBACK_FAILURE;
  }
  frame->ext.payload = payload;
  return 0;
}

c_fn static int session_handle_frame_size_error(nghttp2_session * session) {
  return nghttp2_session_terminate_session(session, NGHTTP2_FRAME_SIZE_ERROR);
}

c_fn static uint32_t get_error_code_from_lib_error_code(int lib_error_code) {
  switch (lib_error_code) {
  case NGHTTP2_ERR_STREAM_CLOSED:
    return NGHTTP2_STREAM_CLOSED;
  case NGHTTP2_ERR_HEADER_COMP:
    return NGHTTP2_COMPRESSION_ERROR;
  case NGHTTP2_ERR_FRAME_SIZE_ERROR:
    return NGHTTP2_FRAME_SIZE_ERROR;
  case NGHTTP2_ERR_FLOW_CONTROL:
    return NGHTTP2_FLOW_CONTROL_ERROR;
  case NGHTTP2_ERR_REFUSED_STREAM:
    return NGHTTP2_REFUSED_STREAM;
  case NGHTTP2_ERR_PROTO:
  case NGHTTP2_ERR_HTTP_HEADER:
  case NGHTTP2_ERR_HTTP_MESSAGING:
    return NGHTTP2_PROTOCOL_ERROR;
  case NGHTTP2_ERR_INTERNAL:
    return NGHTTP2_INTERNAL_ERROR;
  case NGHTTP2_ERR_PUSH_CANCEL:
    return NGHTTP2_CANCEL;
  default:
    return NGHTTP2_INTERNAL_ERROR;
  }
}

c_fn static int session_call_on_invalid_frame_recv_callback(nghttp2_session * session, nghttp2_frame * frame, int lib_error_code) {
  if (session->callbacks.on_invalid_frame_recv_callback) {
    if (session->callbacks.on_invalid_frame_recv_callback(session, frame, lib_error_code, session->user_data) != 0) {
      return NGHTTP2_ERR_CALLBACK_FAILURE;
    }
  }
  return 0;
}

c_fn static int session_update_glitch_ratelim(nghttp2_session * session) {
  if (session->goaway_flags & 1U) {
    return 0;
  }
  nghttp2_ratelim_update(&session->glitch_ratelim, nghttp2_time_now_sec());
  if (nghttp2_ratelim_drain(&session->glitch_ratelim, 1) == 0) {
    return 0;
  }
  return nghttp2_session_terminate_session(session, NGHTTP2_ENHANCE_YOUR_CALM);
}

c_fn static int session_handle_invalid_stream2(nghttp2_session * session, int32_t stream_id, nghttp2_frame * frame, int lib_error_code) {
  int rv;
  rv = nghttp2_session_add_rst_stream(session, stream_id, get_error_code_from_lib_error_code(lib_error_code));
  if (rv != 0) {
    return rv;
  }
  if (frame && session->callbacks.on_invalid_frame_recv_callback) {
    if (session->callbacks.on_invalid_frame_recv_callback(session, frame, lib_error_code, session->user_data) != 0) {
      return NGHTTP2_ERR_CALLBACK_FAILURE;
    }
  }
  return 0;
}

c_fn static int session_handle_invalid_stream(nghttp2_session * session, nghttp2_frame * frame, int lib_error_code) {
  return session_handle_invalid_stream2(session, frame->hd.stream_id, frame, lib_error_code);
}

c_fn static int session_inflate_handle_invalid_stream(nghttp2_session * session, nghttp2_frame * frame, int lib_error_code) {
  int rv;
  rv = session_handle_invalid_stream(session, frame, lib_error_code);
  if (nghttp2_is_fatal(rv)) {
    return rv;
  }
  return NGHTTP2_ERR_IGN_HEADER_BLOCK;
}

c_fn static int session_handle_invalid_connection(nghttp2_session * session, nghttp2_frame * frame, int lib_error_code, const char * reason) {
  if (session->callbacks.on_invalid_frame_recv_callback) {
    if (session->callbacks.on_invalid_frame_recv_callback(session, frame, lib_error_code, session->user_data) != 0) {
      return NGHTTP2_ERR_CALLBACK_FAILURE;
    }
  }
  return nghttp2_session_terminate_session_with_reason(session, get_error_code_from_lib_error_code(lib_error_code), reason);
}

c_fn static int session_inflate_handle_invalid_connection(nghttp2_session * session, nghttp2_frame * frame, int lib_error_code, const char * reason) {
  int rv;
  rv = session_handle_invalid_connection(session, frame, lib_error_code, reason);
  if (nghttp2_is_fatal(rv)) {
    return rv;
  }
  return NGHTTP2_ERR_IGN_HEADER_BLOCK;
}

c_fn static int inflate_header_block(nghttp2_session * session, nghttp2_frame * frame, size_t * readlen_ptr, uint8_t * in, size_t inlen, int final, int call_header_cb) {
  nghttp2_inbound_frame * iframe = &session->iframe;
  nghttp2_ssize proclen;
  int rv;
  int inflate_flags;
  nghttp2_hd_nv nv;
  nghttp2_stream * stream;
  nghttp2_stream * subject_stream;
  size_t fieldlen;
  int trailer = 0;
  *readlen_ptr = 0;
  stream = nghttp2_session_get_stream(session, frame->hd.stream_id);
  if (frame->hd.type == NGHTTP2_PUSH_PROMISE) {
    if (!stream || stream->state == NGHTTP2_STREAM_CLOSING) {
      subject_stream = ((void *)0);
    } else {
      subject_stream = nghttp2_session_get_stream(session, frame->push_promise.promised_stream_id);
    }
  } else {
    subject_stream = stream;
    trailer = session_trailer_headers(session, stream, frame);
  }
  do {
  } while (0);
  for (; ; ) {
    inflate_flags = 0;
    proclen = nghttp2_hd_inflate_hd_nv(&session->hd_inflater, &nv, &inflate_flags, in, inlen, final);
    if (nghttp2_is_fatal((int)proclen)) {
      return (int)proclen;
    }
    if (proclen < 0) {
      if (session->iframe.state == NGHTTP2_IB_READ_HEADER_BLOCK) {
        if (subject_stream && subject_stream->state != NGHTTP2_STREAM_CLOSING) {
          rv = nghttp2_session_add_rst_stream(session, subject_stream->stream_id, NGHTTP2_COMPRESSION_ERROR);
          if (nghttp2_is_fatal(rv)) {
            return rv;
          }
        }
      }
      rv = nghttp2_session_terminate_session(session, NGHTTP2_COMPRESSION_ERROR);
      if (nghttp2_is_fatal(rv)) {
        return rv;
      }
      return NGHTTP2_ERR_HEADER_COMP;
    }
    in += proclen;
    inlen -= (size_t)proclen;
    *readlen_ptr += (size_t)proclen;
    do {
    } while (0);
    if (call_header_cb && subject_stream && (inflate_flags & NGHTTP2_HD_INFLATE_EMIT)) {
      fieldlen = nv.name->len + nv.value->len + 32;
      if (fieldlen > session->pending_max_header_list_size || iframe->field_blocklen > session->pending_max_header_list_size - fieldlen) {
        rv = session_handle_invalid_stream2(session, subject_stream->stream_id, frame, NGHTTP2_ERR_PROTO);
        if (nghttp2_is_fatal(rv)) {
          return rv;
        }
        rv = session_update_glitch_ratelim(session);
        if (rv != 0) {
          return rv;
        }
        if (iframe->state == NGHTTP2_IB_IGN_ALL) {
          return 0;
        }
        return NGHTTP2_ERR_TEMPORAL_CALLBACK_FAILURE;
      }
      iframe->field_blocklen += fieldlen;
    }
    if (call_header_cb && (inflate_flags & NGHTTP2_HD_INFLATE_EMIT)) {
      rv = 0;
      if (subject_stream) {
        if (session_enforce_http_messaging(session)) {
          rv = nghttp2_http_on_header(session, subject_stream, frame, &nv, trailer);
          if (rv == NGHTTP2_ERR_IGN_HTTP_HEADER) {
            int rv2;
            rv2 = session_call_on_invalid_header(session, frame, &nv);
            if (rv2 == NGHTTP2_ERR_TEMPORAL_CALLBACK_FAILURE) {
              do {
              } while (0);
              rv = session_call_error_callback(session, NGHTTP2_ERR_HTTP_HEADER, "Invalid HTTP header field was received: frame type: %u, stream: %d, name: [%.*s], value: [%.*s]", frame->hd.type, frame->hd.stream_id, (int)nv.name->len, nv.name->base, (int)nv.value->len, nv.value->base);
              if (nghttp2_is_fatal(rv)) {
                return rv;
              }
              rv = session_handle_invalid_stream2(session, subject_stream->stream_id, frame, NGHTTP2_ERR_HTTP_HEADER);
              if (nghttp2_is_fatal(rv)) {
                return rv;
              }
              rv = session_update_glitch_ratelim(session);
              if (rv != 0) {
                return rv;
              }
              if (iframe->state == NGHTTP2_IB_IGN_ALL) {
                return 0;
              }
              return NGHTTP2_ERR_TEMPORAL_CALLBACK_FAILURE;
            } else {
              if (rv2 != 0) {
                return rv2;
              }
              do {
              } while (0);
              rv2 = session_call_error_callback(session, NGHTTP2_ERR_HTTP_HEADER, "Ignoring received invalid HTTP header field: frame type: %u, stream: %d, name: [%.*s], value: [%.*s]", frame->hd.type, frame->hd.stream_id, (int)nv.name->len, nv.name->base, (int)nv.value->len, nv.value->base);
              if (nghttp2_is_fatal(rv2)) {
                return rv2;
              }
              rv2 = session_update_glitch_ratelim(session);
              if (rv2 != 0) {
                return rv2;
              }
              if (iframe->state == NGHTTP2_IB_IGN_ALL) {
                return 0;
              }
            }
          }
          if (rv == NGHTTP2_ERR_HTTP_HEADER) {
            do {
            } while (0);
            rv = session_call_error_callback(session, NGHTTP2_ERR_HTTP_HEADER, "Invalid HTTP header field was received: frame type: %u, stream: %d, name: [%.*s], value: [%.*s]", frame->hd.type, frame->hd.stream_id, (int)nv.name->len, nv.name->base, (int)nv.value->len, nv.value->base);
            if (nghttp2_is_fatal(rv)) {
              return rv;
            }
            rv = session_handle_invalid_stream2(session, subject_stream->stream_id, frame, NGHTTP2_ERR_HTTP_HEADER);
            if (nghttp2_is_fatal(rv)) {
              return rv;
            }
            rv = session_update_glitch_ratelim(session);
            if (rv != 0) {
              return rv;
            }
            if (iframe->state == NGHTTP2_IB_IGN_ALL) {
              return 0;
            }
            return NGHTTP2_ERR_TEMPORAL_CALLBACK_FAILURE;
          }
        }
        if (rv == 0) {
          rv = session_call_on_header(session, frame, &nv);
          if (rv == NGHTTP2_ERR_TEMPORAL_CALLBACK_FAILURE) {
            rv = session_update_glitch_ratelim(session);
            if (rv != 0) {
              return rv;
            }
            if (iframe->state == NGHTTP2_IB_IGN_ALL) {
              return 0;
            }
            return NGHTTP2_ERR_TEMPORAL_CALLBACK_FAILURE;
          }
          if (rv != 0) {
            return rv;
          }
        }
      }
      if (iframe->state == NGHTTP2_IB_IGN_ALL) {
        return 0;
      }
    }
    if (inflate_flags & NGHTTP2_HD_INFLATE_FINAL) {
      nghttp2_hd_inflate_end_headers(&session->hd_inflater);
      break;
    }
    if ((inflate_flags & NGHTTP2_HD_INFLATE_EMIT) == 0 && inlen == 0) {
      break;
    }
  }
  return 0;
}

c_fn static int session_end_stream_headers_received(nghttp2_session * session, nghttp2_frame * frame, nghttp2_stream * stream) {
  int rv;
  ((void)(sizeof(((frame->hd.type == NGHTTP2_HEADERS) ? 1 : 0))), __c_stmt_expr({ if (frame->hd.type == NGHTTP2_HEADERS) { } else __assert_fail("frame->hd.type == NGHTTP2_HEADERS", __FILE__, 3920, __PRETTY_FUNCTION__); }));
  if (session->server && session_enforce_http_messaging(session) && frame->headers.cat == NGHTTP2_HCAT_REQUEST && !(stream->flags & 32U) && (stream->http_flags & 65536U)) {
    rv = session_update_stream_priority(session, stream, stream->http_extpri);
    if (rv != 0) {
      ((void)(sizeof(((nghttp2_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (nghttp2_is_fatal(rv)) { } else __assert_fail("nghttp2_is_fatal(rv)", __FILE__, 3928, __PRETTY_FUNCTION__); }));
      return rv;
    }
  }
  if ((frame->hd.flags & NGHTTP2_FLAG_END_STREAM) == 0) {
    return 0;
  }
  nghttp2_stream_shutdown(stream, 1U);
  rv = nghttp2_session_close_stream_if_shut_rdwr(session, stream);
  if (nghttp2_is_fatal(rv)) {
    return rv;
  }
  return 0;
}

c_fn static int session_after_header_block_received(nghttp2_session * session) {
  int rv = 0;
  nghttp2_frame * frame = &session->iframe.frame;
  nghttp2_inbound_frame * iframe = &session->iframe;
  nghttp2_stream * stream;
  nghttp2_stream * subject_stream = ((void *)0);
  stream = nghttp2_session_get_stream(session, frame->hd.stream_id);
  if (!stream || stream->state == NGHTTP2_STREAM_CLOSING) {
    if (frame->hd.type == NGHTTP2_PUSH_PROMISE) {
      rv = session_handle_invalid_stream2(session, frame->push_promise.promised_stream_id, ((void *)0), NGHTTP2_ERR_PUSH_CANCEL);
      if (rv != 0) {
        return rv;
      }
    }
    return 0;
  }
  if (frame->hd.type == NGHTTP2_PUSH_PROMISE) {
    subject_stream = nghttp2_session_get_stream(session, frame->push_promise.promised_stream_id);
    if (!subject_stream || subject_stream->state == NGHTTP2_STREAM_CLOSING) {
      return 0;
    }
  }
  if (session_enforce_http_messaging(session)) {
    if (frame->hd.type == NGHTTP2_PUSH_PROMISE) {
      rv = nghttp2_http_on_request_headers(subject_stream, frame);
    } else {
      ((void)(sizeof(((frame->hd.type == NGHTTP2_HEADERS) ? 1 : 0))), __c_stmt_expr({ if (frame->hd.type == NGHTTP2_HEADERS) { } else __assert_fail("frame->hd.type == NGHTTP2_HEADERS", __FILE__, 3988, __PRETTY_FUNCTION__); }));
      switch (frame->headers.cat) {
      case NGHTTP2_HCAT_REQUEST:
        rv = nghttp2_http_on_request_headers(stream, frame);
      break;
      case NGHTTP2_HCAT_RESPONSE:
      case NGHTTP2_HCAT_PUSH_RESPONSE:
        rv = nghttp2_http_on_response_headers(stream);
      break;
      case NGHTTP2_HCAT_HEADERS:
        if (stream->http_flags & 16384U) {
          ((void)(sizeof(((!session->server) ? 1 : 0))), __c_stmt_expr({ if (!session->server) { } else __assert_fail("!session->server", __FILE__, 3999, __PRETTY_FUNCTION__); }));
          rv = nghttp2_http_on_response_headers(stream);
        } else {
          rv = nghttp2_http_on_trailer_headers(stream, frame);
        }
      break;
      default:
        ((void)(sizeof(((0) ? 1 : 0))), __c_stmt_expr({ if (0) { } else __assert_fail("0", __FILE__, 4006, __PRETTY_FUNCTION__); }));
      }
      if (rv == 0 && (frame->hd.flags & NGHTTP2_FLAG_END_STREAM)) {
        rv = nghttp2_http_on_remote_end_stream(stream);
      }
    }
    if (rv != 0) {
      int32_t stream_id;
      if (frame->hd.type == NGHTTP2_PUSH_PROMISE) {
        stream_id = frame->push_promise.promised_stream_id;
      } else {
        stream_id = frame->hd.stream_id;
      }
      rv = session_handle_invalid_stream2(session, stream_id, frame, NGHTTP2_ERR_HTTP_MESSAGING);
      if (nghttp2_is_fatal(rv)) {
        return rv;
      }
      rv = session_update_glitch_ratelim(session);
      if (rv != 0) {
        return rv;
      }
      if (iframe->state == NGHTTP2_IB_IGN_ALL) {
        return 0;
      }
      if (frame->hd.type == NGHTTP2_HEADERS && (frame->hd.flags & NGHTTP2_FLAG_END_STREAM)) {
        nghttp2_stream_shutdown(stream, 1U);
      }
      return 0;
    }
  }
  rv = session_call_on_frame_received(session, frame);
  if (nghttp2_is_fatal(rv)) {
    return rv;
  }
  if (frame->hd.type != NGHTTP2_HEADERS) {
    return 0;
  }
  return session_end_stream_headers_received(session, frame, stream);
}

c_fn int nghttp2_session_on_request_headers_received(nghttp2_session * session, nghttp2_frame * frame) {
  int rv = 0;
  nghttp2_stream * stream;
  if (frame->hd.stream_id == 0) {
    return session_inflate_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "request HEADERS: stream_id == 0");
  }
  if (!session->server) {
    if (session_detect_idle_stream(session, frame->hd.stream_id)) {
      return session_inflate_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "request HEADERS: client received request");
    }
    return NGHTTP2_ERR_IGN_HEADER_BLOCK;
  }
  ((void)(sizeof(((session->server) ? 1 : 0))), __c_stmt_expr({ if (session->server) { } else __assert_fail("session->server", __FILE__, 4081, __PRETTY_FUNCTION__); }));
  if (!session_is_new_peer_stream_id(session, frame->hd.stream_id)) {
    if (frame->hd.stream_id == 0 || nghttp2_session_is_my_stream_id(session, frame->hd.stream_id)) {
      return session_inflate_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "request HEADERS: invalid stream_id");
    }
    stream = nghttp2_session_get_stream_raw(session, frame->hd.stream_id);
    if (stream && (stream->shut_flags & 1U)) {
      return session_inflate_handle_invalid_connection(session, frame, NGHTTP2_ERR_STREAM_CLOSED, "HEADERS: stream closed");
    }
    return NGHTTP2_ERR_IGN_HEADER_BLOCK;
  }
  session->last_recv_stream_id = frame->hd.stream_id;
  if (session_is_incoming_concurrent_streams_max(session)) {
    return session_inflate_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "request HEADERS: max concurrent streams exceeded");
  }
  if (!session_allow_incoming_new_stream(session)) {
    return NGHTTP2_ERR_IGN_HEADER_BLOCK;
  }
  if (frame->headers.pri_spec.stream_id == frame->hd.stream_id) {
    return session_inflate_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "request HEADERS: depend on itself");
  }
  if (session_is_incoming_concurrent_streams_pending_max(session)) {
    rv = session_update_glitch_ratelim(session);
    if (rv != 0) {
      return rv;
    }
    if (session->iframe.state == NGHTTP2_IB_IGN_ALL) {
      return 0;
    }
    return session_inflate_handle_invalid_stream(session, frame, NGHTTP2_ERR_REFUSED_STREAM);
  }
  stream = nghttp2_session_open_stream(session, frame->hd.stream_id, 0U, NGHTTP2_STREAM_OPENING, ((void *)0));
  if (!stream) {
    return NGHTTP2_ERR_NOMEM;
  }
  session->last_proc_stream_id = session->last_recv_stream_id;
  rv = session_call_on_begin_headers(session, frame);
  if (rv != 0) {
    return rv;
  }
  return 0;
}

c_fn int nghttp2_session_on_response_headers_received(nghttp2_session * session, nghttp2_frame * frame, nghttp2_stream * stream) {
  int rv;
  ((void)(sizeof(((stream->state == NGHTTP2_STREAM_OPENING && nghttp2_session_is_my_stream_id(session, frame->hd.stream_id)) ? 1 : 0))), __c_stmt_expr({ if (stream->state == NGHTTP2_STREAM_OPENING && nghttp2_session_is_my_stream_id(session, frame->hd.stream_id)) { } else __assert_fail("stream->state == NGHTTP2_STREAM_OPENING && nghttp2_session_is_my_stream_id(session, frame->hd.stream_id)", __FILE__, 4177, __PRETTY_FUNCTION__); }));
  if (frame->hd.stream_id == 0) {
    return session_inflate_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "response HEADERS: stream_id == 0");
  }
  if (stream->shut_flags & 1U) {
    return session_inflate_handle_invalid_connection(session, frame, NGHTTP2_ERR_STREAM_CLOSED, "HEADERS: stream closed");
  }
  stream->state = NGHTTP2_STREAM_OPENED;
  rv = session_call_on_begin_headers(session, frame);
  if (rv != 0) {
    return rv;
  }
  return 0;
}

c_fn int nghttp2_session_on_push_response_headers_received(nghttp2_session * session, nghttp2_frame * frame, nghttp2_stream * stream) {
  int rv = 0;
  ((void)(sizeof(((stream->state == NGHTTP2_STREAM_RESERVED) ? 1 : 0))), __c_stmt_expr({ if (stream->state == NGHTTP2_STREAM_RESERVED) { } else __assert_fail("stream->state == NGHTTP2_STREAM_RESERVED", __FILE__, 4206, __PRETTY_FUNCTION__); }));
  if (frame->hd.stream_id == 0) {
    return session_inflate_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "push response HEADERS: stream_id == 0");
  }
  if (session->server) {
    return session_inflate_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "HEADERS: no HEADERS allowed from client in reserved state");
  }
  if (session_is_incoming_concurrent_streams_max(session)) {
    return session_inflate_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "push response HEADERS: max concurrent streams exceeded");
  }
  if (!session_allow_incoming_new_stream(session)) {
    return NGHTTP2_ERR_IGN_HEADER_BLOCK;
  }
  if (session_is_incoming_concurrent_streams_pending_max(session)) {
    return session_inflate_handle_invalid_stream(session, frame, NGHTTP2_ERR_REFUSED_STREAM);
  }
  nghttp2_stream_promise_fulfilled(stream);
  if (!nghttp2_session_is_my_stream_id(session, stream->stream_id)) {
    .-session->num_incoming_reserved_streams;
  }
  ++session->num_incoming_streams;
  rv = session_call_on_begin_headers(session, frame);
  if (rv != 0) {
    return rv;
  }
  return 0;
}

c_fn int nghttp2_session_on_headers_received(nghttp2_session * session, nghttp2_frame * frame, nghttp2_stream * stream) {
  int rv = 0;
  if (frame->hd.stream_id == 0) {
    return session_inflate_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "HEADERS: stream_id == 0");
  }
  if ((stream->shut_flags & 1U)) {
    return session_inflate_handle_invalid_connection(session, frame, NGHTTP2_ERR_STREAM_CLOSED, "HEADERS: stream closed");
  }
  if ((stream->http_flags & 128U) && (session->server || stream->status_code / 100 == 2)) {
    rv = session_update_glitch_ratelim(session);
    if (rv != 0) {
      return rv;
    }
    if (session->iframe.state == NGHTTP2_IB_IGN_ALL) {
      return 0;
    }
    return session_inflate_handle_invalid_stream(session, frame, NGHTTP2_ERR_PROTO);
  }
  if (nghttp2_session_is_my_stream_id(session, frame->hd.stream_id)) {
    if (stream->state == NGHTTP2_STREAM_OPENED) {
      rv = session_call_on_begin_headers(session, frame);
      if (rv != 0) {
        return rv;
      }
      return 0;
    }
    return NGHTTP2_ERR_IGN_HEADER_BLOCK;
  }
  if (stream->state != NGHTTP2_STREAM_CLOSING) {
    rv = session_call_on_begin_headers(session, frame);
    if (rv != 0) {
      return rv;
    }
    return 0;
  }
  return NGHTTP2_ERR_IGN_HEADER_BLOCK;
}

c_fn static int session_process_headers_frame(nghttp2_session * session) {
  nghttp2_inbound_frame * iframe = &session->iframe;
  nghttp2_frame * frame = &iframe->frame;
  nghttp2_stream * stream;
  nghttp2_frame_unpack_headers_payload(&frame->headers, iframe->sbuf.pos);
  stream = nghttp2_session_get_stream(session, frame->hd.stream_id);
  if (!stream) {
    frame->headers.cat = NGHTTP2_HCAT_REQUEST;
    return nghttp2_session_on_request_headers_received(session, frame);
  }
  if (stream->state == NGHTTP2_STREAM_RESERVED) {
    frame->headers.cat = NGHTTP2_HCAT_PUSH_RESPONSE;
    return nghttp2_session_on_push_response_headers_received(session, frame, stream);
  }
  if (stream->state == NGHTTP2_STREAM_OPENING && nghttp2_session_is_my_stream_id(session, frame->hd.stream_id)) {
    frame->headers.cat = NGHTTP2_HCAT_RESPONSE;
    return nghttp2_session_on_response_headers_received(session, frame, stream);
  }
  frame->headers.cat = NGHTTP2_HCAT_HEADERS;
  return nghttp2_session_on_headers_received(session, frame, stream);
}

c_fn static int session_update_stream_reset_ratelim(nghttp2_session * session) {
  if (!session->server || (session->goaway_flags & 1U)) {
    return 0;
  }
  nghttp2_ratelim_update(&session->stream_reset_ratelim, nghttp2_time_now_sec());
  if (nghttp2_ratelim_drain(&session->stream_reset_ratelim, 1) == 0) {
    return 0;
  }
  return nghttp2_session_terminate_session(session, NGHTTP2_INTERNAL_ERROR);
}

c_fn int nghttp2_session_on_rst_stream_received(nghttp2_session * session, nghttp2_frame * frame) {
  int rv;
  nghttp2_stream * stream;
  if (frame->hd.stream_id == 0) {
    return session_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "RST_STREAM: stream_id == 0");
  }
  if (session_detect_idle_stream(session, frame->hd.stream_id)) {
    return session_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "RST_STREAM: stream in idle");
  }
  stream = nghttp2_session_get_stream(session, frame->hd.stream_id);
  if (!stream) {
    return session_update_stream_reset_ratelim(session);
  }
  nghttp2_stream_shutdown(stream, 1U);
  rv = session_call_on_frame_received(session, frame);
  if (rv != 0) {
    return rv;
  }
  rv = nghttp2_session_close_stream(session, frame->hd.stream_id, frame->rst_stream.error_code);
  if (nghttp2_is_fatal(rv)) {
    return rv;
  }
  return session_update_stream_reset_ratelim(session);
}

c_fn static int session_process_rst_stream_frame(nghttp2_session * session) {
  nghttp2_inbound_frame * iframe = &session->iframe;
  nghttp2_frame * frame = &iframe->frame;
  nghttp2_frame_unpack_rst_stream_payload(&frame->rst_stream, iframe->sbuf.pos);
  return nghttp2_session_on_rst_stream_received(session, frame);
}

c_fn static int update_remote_initial_window_size_func(void * entry, void * ptr) {
  int rv;
  nghttp2_update_window_size_arg * arg;
  nghttp2_stream * stream;
  arg = (nghttp2_update_window_size_arg *)ptr;
  stream = (nghttp2_stream *)entry;
  rv = nghttp2_stream_update_remote_initial_window_size(stream, arg->new_window_size, arg->old_window_size);
  if (rv != 0) {
    return NGHTTP2_ERR_FLOW_CONTROL;
  }
  if (stream->remote_window_size > 0 && nghttp2_stream_check_deferred_by_flow_control(stream)) {
    rv = session_resume_deferred_stream_item(arg->session, stream, 4U);
    if (nghttp2_is_fatal(rv)) {
      return rv;
    }
  }
  return 0;
}

c_fn static int session_update_remote_initial_window_size(nghttp2_session * session, int32_t new_initial_window_size) {
  return nghttp2_map_each(&session->streams, update_remote_initial_window_size_func, &(nghttp2_update_window_size_arg){ session, new_initial_window_size, (int32_t)session->remote_settings.initial_window_size });
}

c_fn static int update_local_initial_window_size_func(void * entry, void * ptr) {
  int rv;
  nghttp2_update_window_size_arg * arg;
  nghttp2_stream * stream;
  arg = (nghttp2_update_window_size_arg *)ptr;
  stream = (nghttp2_stream *)entry;
  rv = nghttp2_stream_update_local_initial_window_size(stream, arg->new_window_size, arg->old_window_size);
  if (rv != 0) {
    return NGHTTP2_ERR_FLOW_CONTROL;
  }
  if ((int64_t)stream->local_window_size - (int64_t)stream->recv_window_size > ((int32_t)((1U << 31) - 1))) {
    return NGHTTP2_ERR_FLOW_CONTROL;
  }
  if (stream->window_update_queued) {
    return 0;
  }
  if (arg->session->opt_flags & 1U) {
    return session_update_stream_consumed_size(arg->session, stream, 0);
  }
  if (nghttp2_should_send_window_update(stream->local_window_size, stream->recv_window_size)) {
    rv = nghttp2_session_add_window_update(arg->session, NGHTTP2_FLAG_NONE, stream->stream_id, stream->recv_window_size);
    if (rv != 0) {
      return rv;
    }
    stream->recv_window_size = 0;
  }
  return 0;
}

c_fn static int session_update_local_initial_window_size(nghttp2_session * session, int32_t new_initial_window_size, int32_t old_initial_window_size) {
  return nghttp2_map_each(&session->streams, update_local_initial_window_size_func, &(nghttp2_update_window_size_arg){ session, new_initial_window_size, old_initial_window_size });
}

c_fn int nghttp2_session_update_local_settings(nghttp2_session * session, nghttp2_settings_entry * iv, size_t niv) {
  int rv;
  size_t i;
  int32_t new_initial_window_size = -1;
  uint32_t header_table_size = 0;
  uint32_t min_header_table_size = (4294967295U);
  uint8_t header_table_size_seen = 0;
  for (i = 0; i < niv; ++i) {
    switch (iv[i].settings_id) {
    case NGHTTP2_SETTINGS_HEADER_TABLE_SIZE:
      header_table_size_seen = 1;
    header_table_size = iv[i].value;
    min_header_table_size = nghttp2_min_uint32(min_header_table_size, iv[i].value);
    break;
    case NGHTTP2_SETTINGS_INITIAL_WINDOW_SIZE:
      new_initial_window_size = (int32_t)iv[i].value;
    break;
    }
  }
  if (header_table_size_seen) {
    if (min_header_table_size < header_table_size) {
      rv = nghttp2_hd_inflate_change_table_size(&session->hd_inflater, min_header_table_size);
      if (rv != 0) {
        return rv;
      }
    }
    rv = nghttp2_hd_inflate_change_table_size(&session->hd_inflater, header_table_size);
    if (rv != 0) {
      return rv;
    }
  }
  if (new_initial_window_size != -1) {
    rv = session_update_local_initial_window_size(session, new_initial_window_size, (int32_t)session->local_settings.initial_window_size);
    if (rv != 0) {
      return rv;
    }
  }
  for (i = 0; i < niv; ++i) {
    switch (iv[i].settings_id) {
    case NGHTTP2_SETTINGS_HEADER_TABLE_SIZE:
      session->local_settings.header_table_size = iv[i].value;
    break;
    case NGHTTP2_SETTINGS_ENABLE_PUSH:
      session->local_settings.enable_push = iv[i].value;
    break;
    case NGHTTP2_SETTINGS_MAX_CONCURRENT_STREAMS:
      session->local_settings.max_concurrent_streams = iv[i].value;
    break;
    case NGHTTP2_SETTINGS_INITIAL_WINDOW_SIZE:
      session->local_settings.initial_window_size = iv[i].value;
    break;
    case NGHTTP2_SETTINGS_MAX_FRAME_SIZE:
      session->local_settings.max_frame_size = iv[i].value;
    break;
    case NGHTTP2_SETTINGS_MAX_HEADER_LIST_SIZE:
      session->local_settings.max_header_list_size = iv[i].value;
    break;
    case NGHTTP2_SETTINGS_ENABLE_CONNECT_PROTOCOL:
      session->local_settings.enable_connect_protocol = iv[i].value;
    break;
    case NGHTTP2_SETTINGS_NO_RFC7540_PRIORITIES:
      session->local_settings.no_rfc7540_priorities = iv[i].value;
    break;
    }
  }
  return 0;
}

c_fn int nghttp2_session_on_settings_received(nghttp2_session * session, nghttp2_frame * frame, int noack) {
  int rv;
  size_t i;
  nghttp2_mem * mem;
  nghttp2_inflight_settings * settings;
  mem = &session->mem;
  if (frame->hd.stream_id != 0) {
    return session_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "SETTINGS: stream_id != 0");
  }
  if (frame->hd.flags & NGHTTP2_FLAG_ACK) {
    if (frame->settings.niv != 0) {
      return session_handle_invalid_connection(session, frame, NGHTTP2_ERR_FRAME_SIZE_ERROR, "SETTINGS: ACK and payload != 0");
    }
    settings = session->inflight_settings_head;
    if (!settings) {
      return session_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "SETTINGS: unexpected ACK");
    }
    rv = nghttp2_session_update_local_settings(session, settings->iv, settings->niv);
    session->inflight_settings_head = settings->next;
    inflight_settings_del(settings, mem);
    if (rv != 0) {
      if (nghttp2_is_fatal(rv)) {
        return rv;
      }
      return session_handle_invalid_connection(session, frame, rv, ((void *)0));
    }
    return session_call_on_frame_received(session, frame);
  }
  if (!session->remote_settings_received) {
    session->remote_settings.max_concurrent_streams = 4294967295U;
    session->remote_settings_received = 1;
  }
  for (i = 0; i < frame->settings.niv; ++i) {
    nghttp2_settings_entry * entry = &frame->settings.iv[i];
    switch (entry->settings_id) {
    case NGHTTP2_SETTINGS_HEADER_TABLE_SIZE:
      rv = nghttp2_hd_deflate_change_table_size(&session->hd_deflater, entry->value);
    if (rv != 0) {
      if (nghttp2_is_fatal(rv)) {
        return rv;
      } else {
        return session_handle_invalid_connection(session, frame, NGHTTP2_ERR_HEADER_COMP, ((void *)0));
      }
    }
    session->remote_settings.header_table_size = entry->value;
    break;
    case NGHTTP2_SETTINGS_ENABLE_PUSH:
      if (entry->value != 0 && entry->value != 1) {
        return session_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "SETTINGS: invalid SETTINGS_ENBLE_PUSH");
      }
    if (!session->server && entry->value != 0) {
      return session_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "SETTINGS: server attempted to enable push");
    }
    session->remote_settings.enable_push = entry->value;
    break;
    case NGHTTP2_SETTINGS_MAX_CONCURRENT_STREAMS:
      session->remote_settings.max_concurrent_streams = entry->value;
    break;
    case NGHTTP2_SETTINGS_INITIAL_WINDOW_SIZE:
      if (entry->value > ((int32_t)((1U << 31) - 1))) {
        return session_handle_invalid_connection(session, frame, NGHTTP2_ERR_FLOW_CONTROL, "SETTINGS: too large SETTINGS_INITIAL_WINDOW_SIZE");
      }
    rv = session_update_remote_initial_window_size(session, (int32_t)entry->value);
    if (nghttp2_is_fatal(rv)) {
      return rv;
    }
    if (rv != 0) {
      return session_handle_invalid_connection(session, frame, NGHTTP2_ERR_FLOW_CONTROL, ((void *)0));
    }
    session->remote_settings.initial_window_size = entry->value;
    break;
    case NGHTTP2_SETTINGS_MAX_FRAME_SIZE:
      if (entry->value < (1 << 14) || entry->value > ((1 << 24) - 1)) {
        return session_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "SETTINGS: invalid SETTINGS_MAX_FRAME_SIZE");
      }
    session->remote_settings.max_frame_size = entry->value;
    break;
    case NGHTTP2_SETTINGS_MAX_HEADER_LIST_SIZE:
      session->remote_settings.max_header_list_size = entry->value;
    break;
    case NGHTTP2_SETTINGS_ENABLE_CONNECT_PROTOCOL:
      if (entry->value != 0 && entry->value != 1) {
        return session_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "SETTINGS: invalid SETTINGS_ENABLE_CONNECT_PROTOCOL");
      }
    if (!session->server && session->remote_settings.enable_connect_protocol && entry->value == 0) {
      return session_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "SETTINGS: server attempted to disable SETTINGS_ENABLE_CONNECT_PROTOCOL");
    }
    session->remote_settings.enable_connect_protocol = entry->value;
    break;
    case NGHTTP2_SETTINGS_NO_RFC7540_PRIORITIES:
      if (entry->value != 0 && entry->value != 1) {
        return session_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "SETTINGS: invalid SETTINGS_NO_RFC7540_PRIORITIES");
      }
    if (session->remote_settings.no_rfc7540_priorities != (4294967295U) && session->remote_settings.no_rfc7540_priorities != entry->value) {
      return session_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "SETTINGS: SETTINGS_NO_RFC7540_PRIORITIES cannot be changed");
    }
    session->remote_settings.no_rfc7540_priorities = entry->value;
    break;
    }
  }
  if (session->remote_settings.no_rfc7540_priorities == (4294967295U)) {
    session->remote_settings.no_rfc7540_priorities = 0;
  }
  if (!noack && !session_is_closing(session)) {
    rv = nghttp2_session_add_settings(session, NGHTTP2_FLAG_ACK, ((void *)0), 0);
    if (rv != 0) {
      if (nghttp2_is_fatal(rv)) {
        return rv;
      }
      return session_handle_invalid_connection(session, frame, NGHTTP2_ERR_INTERNAL, ((void *)0));
    }
  }
  return session_call_on_frame_received(session, frame);
}

c_fn static int session_process_settings_frame(nghttp2_session * session) {
  nghttp2_inbound_frame * iframe = &session->iframe;
  nghttp2_frame * frame = &iframe->frame;
  size_t i;
  nghttp2_settings_entry min_header_size_entry;
  if (iframe->max_niv) {
    min_header_size_entry = iframe->iv[iframe->max_niv - 1];
    if (min_header_size_entry.value < (4294967295U)) {
      for (i = 0; i < iframe->niv; ++i) {
        if (iframe->iv[i].settings_id == NGHTTP2_SETTINGS_HEADER_TABLE_SIZE) {
          break;
        }
      }
      ((void)(sizeof(((i < iframe->niv) ? 1 : 0))), __c_stmt_expr({ if (i < iframe->niv) { } else __assert_fail("i < iframe->niv", __FILE__, 4821, __PRETTY_FUNCTION__); }));
      if (min_header_size_entry.value != iframe->iv[i].value) {
        iframe->iv[iframe->niv++] = iframe->iv[i];
        iframe->iv[i] = min_header_size_entry;
      }
    }
  }
  nghttp2_frame_unpack_settings_payload(&frame->settings, iframe->iv, iframe->niv);
  iframe->iv = ((void *)0);
  iframe->niv = 0;
  iframe->max_niv = 0;
  return nghttp2_session_on_settings_received(session, frame, 0);
}

c_fn int nghttp2_session_on_push_promise_received(nghttp2_session * session, nghttp2_frame * frame) {
  int rv;
  nghttp2_stream * stream;
  nghttp2_stream * promised_stream;
  if (frame->hd.stream_id == 0) {
    return session_inflate_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "PUSH_PROMISE: stream_id == 0");
  }
  if (session->server || session->local_settings.enable_push == 0) {
    return session_inflate_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "PUSH_PROMISE: push disabled");
  }
  if (!nghttp2_session_is_my_stream_id(session, frame->hd.stream_id)) {
    return session_inflate_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "PUSH_PROMISE: invalid stream_id");
  }
  if (!session_allow_incoming_new_stream(session)) {
    return NGHTTP2_ERR_IGN_HEADER_BLOCK;
  }
  if (!session_is_new_peer_stream_id(session, frame->push_promise.promised_stream_id)) {
    return session_inflate_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "PUSH_PROMISE: invalid promised_stream_id");
  }
  if (session_detect_idle_stream(session, frame->hd.stream_id)) {
    return session_inflate_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "PUSH_PROMISE: stream in idle");
  }
  session->last_recv_stream_id = frame->push_promise.promised_stream_id;
  stream = nghttp2_session_get_stream(session, frame->hd.stream_id);
  if (!stream || stream->state == NGHTTP2_STREAM_CLOSING || !session->pending_enable_push || session->num_incoming_reserved_streams >= session->max_incoming_reserved_streams) {
    rv = session_handle_invalid_stream2(session, frame->push_promise.promised_stream_id, ((void *)0), NGHTTP2_ERR_PUSH_CANCEL);
    if (rv != 0) {
      return rv;
    }
    return NGHTTP2_ERR_IGN_HEADER_BLOCK;
  }
  if (stream->shut_flags & 1U) {
    return session_inflate_handle_invalid_connection(session, frame, NGHTTP2_ERR_STREAM_CLOSED, "PUSH_PROMISE: stream closed");
  }
  if ((stream->http_flags & 128U) && stream->status_code / 100 == 2) {
    return session_inflate_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "PUSH_PROMISE: not allowed in CONNECT stream");
  }
  promised_stream = nghttp2_session_open_stream(session, frame->push_promise.promised_stream_id, 0U, NGHTTP2_STREAM_RESERVED, ((void *)0));
  if (!promised_stream) {
    return NGHTTP2_ERR_NOMEM;
  }
  session->last_proc_stream_id = session->last_recv_stream_id;
  rv = session_call_on_begin_headers(session, frame);
  if (rv != 0) {
    return rv;
  }
  return 0;
}

c_fn static int session_process_push_promise_frame(nghttp2_session * session) {
  nghttp2_inbound_frame * iframe = &session->iframe;
  nghttp2_frame * frame = &iframe->frame;
  nghttp2_frame_unpack_push_promise_payload(&frame->push_promise, iframe->sbuf.pos);
  return nghttp2_session_on_push_promise_received(session, frame);
}

c_fn int nghttp2_session_on_ping_received(nghttp2_session * session, nghttp2_frame * frame) {
  int rv = 0;
  if (frame->hd.stream_id != 0) {
    return session_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "PING: stream_id != 0");
  }
  if ((session->opt_flags & 8U) == 0 && (frame->hd.flags & NGHTTP2_FLAG_ACK) == 0 && !session_is_closing(session)) {
    rv = nghttp2_session_add_ping(session, NGHTTP2_FLAG_ACK, frame->ping.opaque_data);
    if (rv != 0) {
      return rv;
    }
  }
  return session_call_on_frame_received(session, frame);
}

c_fn static int session_process_ping_frame(nghttp2_session * session) {
  nghttp2_inbound_frame * iframe = &session->iframe;
  nghttp2_frame * frame = &iframe->frame;
  nghttp2_frame_unpack_ping_payload(&frame->ping, iframe->sbuf.pos);
  return nghttp2_session_on_ping_received(session, frame);
}

c_fn int nghttp2_session_on_goaway_received(nghttp2_session * session, nghttp2_frame * frame) {
  int rv;
  if (frame->hd.stream_id != 0) {
    return session_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "GOAWAY: stream_id != 0");
  }
  if ((frame->goaway.last_stream_id > 0 && !nghttp2_session_is_my_stream_id(session, frame->goaway.last_stream_id)) || session->remote_last_stream_id < frame->goaway.last_stream_id) {
    return session_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "GOAWAY: invalid last_stream_id");
  }
  session->goaway_flags |= 8U;
  session->remote_last_stream_id = frame->goaway.last_stream_id;
  rv = session_call_on_frame_received(session, frame);
  if (nghttp2_is_fatal(rv)) {
    return rv;
  }
  return session_close_stream_on_goaway(session, frame->goaway.last_stream_id, 0);
}

c_fn static int session_process_goaway_frame(nghttp2_session * session) {
  nghttp2_inbound_frame * iframe = &session->iframe;
  nghttp2_frame * frame = &iframe->frame;
  nghttp2_frame_unpack_goaway_payload(&frame->goaway, iframe->sbuf.pos, iframe->raw_lbuf, ((size_t)((&iframe->lbuf)->last - (&iframe->lbuf)->pos)));
  nghttp2_buf_init(&iframe->lbuf);
  return nghttp2_session_on_goaway_received(session, frame);
}

c_fn static int session_on_connection_window_update_received(nghttp2_session * session, nghttp2_frame * frame) {
  if (frame->window_update.window_size_increment == 0) {
    return session_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "WINDOW_UPDATE: window_size_increment == 0");
  }
  if (((int32_t)((1U << 31) - 1)) - frame->window_update.window_size_increment < session->remote_window_size) {
    return session_handle_invalid_connection(session, frame, NGHTTP2_ERR_FLOW_CONTROL, ((void *)0));
  }
  session->remote_window_size += frame->window_update.window_size_increment;
  return session_call_on_frame_received(session, frame);
}

c_fn static int session_on_stream_window_update_received(nghttp2_session * session, nghttp2_frame * frame) {
  int rv;
  nghttp2_stream * stream;
  if (session_detect_idle_stream(session, frame->hd.stream_id)) {
    return session_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "WINDOW_UPDATE to idle stream");
  }
  stream = nghttp2_session_get_stream(session, frame->hd.stream_id);
  if (!stream) {
    return 0;
  }
  if (state_reserved_remote(session, stream)) {
    return session_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "WINDOW_UPADATE to reserved stream");
  }
  if (frame->window_update.window_size_increment == 0) {
    return session_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "WINDOW_UPDATE: window_size_increment == 0");
  }
  if (((int32_t)((1U << 31) - 1)) - frame->window_update.window_size_increment < stream->remote_window_size) {
    return session_handle_invalid_connection(session, frame, NGHTTP2_ERR_FLOW_CONTROL, "WINDOW_UPDATE: window size overflow");
  }
  stream->remote_window_size += frame->window_update.window_size_increment;
  if (stream->remote_window_size > 0 && nghttp2_stream_check_deferred_by_flow_control(stream)) {
    rv = session_resume_deferred_stream_item(session, stream, 4U);
    if (nghttp2_is_fatal(rv)) {
      return rv;
    }
  }
  return session_call_on_frame_received(session, frame);
}

c_fn int nghttp2_session_on_window_update_received(nghttp2_session * session, nghttp2_frame * frame) {
  if (frame->hd.stream_id == 0) {
    return session_on_connection_window_update_received(session, frame);
  } else {
    return session_on_stream_window_update_received(session, frame);
  }
}

c_fn static int session_process_window_update_frame(nghttp2_session * session) {
  nghttp2_inbound_frame * iframe = &session->iframe;
  nghttp2_frame * frame = &iframe->frame;
  nghttp2_frame_unpack_window_update_payload(&frame->window_update, iframe->sbuf.pos);
  return nghttp2_session_on_window_update_received(session, frame);
}

c_fn static int session_handle_invalid_altsvc(nghttp2_session * session, nghttp2_frame * frame) {
  int rv;
  rv = session_update_glitch_ratelim(session);
  if (rv != 0) {
    return rv;
  }
  if (session->iframe.state == NGHTTP2_IB_IGN_ALL) {
    return 0;
  }
  return session_call_on_invalid_frame_recv_callback(session, frame, NGHTTP2_ERR_PROTO);
}

c_fn int nghttp2_session_on_altsvc_received(nghttp2_session * session, nghttp2_frame * frame) {
  nghttp2_ext_altsvc * altsvc;
  nghttp2_stream * stream;
  altsvc = frame->ext.payload;
  if (frame->hd.stream_id == 0) {
    if (altsvc->origin_len == 0) {
      return session_handle_invalid_altsvc(session, frame);
    }
  } else {
    if (altsvc->origin_len > 0) {
      return session_handle_invalid_altsvc(session, frame);
    }
    if (session_detect_idle_stream(session, frame->hd.stream_id)) {
      return session_update_glitch_ratelim(session);
    }
    stream = nghttp2_session_get_stream(session, frame->hd.stream_id);
    if (!stream) {
      return 0;
    }
    if (stream->state == NGHTTP2_STREAM_CLOSING) {
      return 0;
    }
  }
  if (altsvc->field_value_len == 0) {
    return session_handle_invalid_altsvc(session, frame);
  }
  return session_call_on_frame_received(session, frame);
}

c_fn int nghttp2_session_on_origin_received(nghttp2_session * session, nghttp2_frame * frame) {
  return session_call_on_frame_received(session, frame);
}

c_fn int nghttp2_session_on_priority_update_received(nghttp2_session * session, nghttp2_frame * frame) {
  nghttp2_ext_priority_update * priority_update;
  nghttp2_stream * stream;
  nghttp2_extpri extpri;
  int rv;
  ((void)(sizeof(((session->server) ? 1 : 0))), __c_stmt_expr({ if (session->server) { } else __assert_fail("session->server", __FILE__, 5162, __PRETTY_FUNCTION__); }));
  priority_update = frame->ext.payload;
  if (frame->hd.stream_id != 0) {
    return session_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "PRIORITY_UPDATE: stream_id == 0");
  }
  if (nghttp2_session_is_my_stream_id(session, priority_update->stream_id)) {
    if (session_detect_idle_stream(session, priority_update->stream_id)) {
      return session_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "PRIORITY_UPDATE: prioritizing idle push is not allowed");
    }
    return session_call_on_frame_received(session, frame);
  }
  stream = nghttp2_session_get_stream_raw(session, priority_update->stream_id);
  if (stream) {
    if (stream->flags & 32U) {
      return session_call_on_frame_received(session, frame);
    }
  } else
    if (session_detect_idle_stream(session, priority_update->stream_id)) {
      if (session->num_idle_streams + session->num_incoming_streams - session->num_incoming_closing_streams >= session->local_settings.max_concurrent_streams) {
        return session_handle_invalid_connection(session, frame, NGHTTP2_ERR_PROTO, "PRIORITY_UPDATE: max concurrent streams exceeded");
      }
      if (session->num_idle_streams + session->num_incoming_streams >= session->pending_local_max_concurrent_stream) {
        return session_call_on_frame_received(session, frame);
      }
      stream = nghttp2_session_open_stream(session, priority_update->stream_id, NGHTTP2_FLAG_NONE, NGHTTP2_STREAM_IDLE, ((void *)0));
      if (!stream) {
        return NGHTTP2_ERR_NOMEM;
      }
    } else {
      return session_call_on_frame_received(session, frame);
    }
  extpri.urgency = 3;
  extpri.inc = 0;
  rv = nghttp2_http_parse_priority(&extpri, priority_update->field_value, priority_update->field_value_len);
  if (rv != 0) {
    return session_call_on_frame_received(session, frame);
  }
  rv = session_update_stream_priority(session, stream, nghttp2_extpri_to_uint8(&extpri));
  if (rv != 0) {
    if (nghttp2_is_fatal(rv)) {
      return rv;
    }
  }
  return session_call_on_frame_received(session, frame);
}

c_fn static int session_process_altsvc_frame(nghttp2_session * session) {
  nghttp2_inbound_frame * iframe = &session->iframe;
  nghttp2_frame * frame = &iframe->frame;
  nghttp2_frame_unpack_altsvc_payload(&frame->ext, nghttp2_get_uint16(iframe->sbuf.pos), iframe->lbuf.pos, ((size_t)((&iframe->lbuf)->last - (&iframe->lbuf)->pos)));
  nghttp2_buf_init(&iframe->lbuf);
  return nghttp2_session_on_altsvc_received(session, frame);
}

c_fn static int session_process_origin_frame(nghttp2_session * session) {
  nghttp2_inbound_frame * iframe = &session->iframe;
  nghttp2_frame * frame = &iframe->frame;
  nghttp2_mem * mem = &session->mem;
  int rv;
  rv = nghttp2_frame_unpack_origin_payload(&frame->ext, iframe->lbuf.pos, ((size_t)((&iframe->lbuf)->last - (&iframe->lbuf)->pos)), mem);
  if (rv != 0) {
    if (nghttp2_is_fatal(rv)) {
      return rv;
    }
    return session_update_glitch_ratelim(session);
  }
  return nghttp2_session_on_origin_received(session, frame);
}

c_fn static int session_process_priority_update_frame(nghttp2_session * session) {
  nghttp2_inbound_frame * iframe = &session->iframe;
  nghttp2_frame * frame = &iframe->frame;
  nghttp2_frame_unpack_priority_update_payload(&frame->ext, iframe->sbuf.pos, ((size_t)((&iframe->sbuf)->last - (&iframe->sbuf)->pos)));
  return nghttp2_session_on_priority_update_received(session, frame);
}

c_fn static int session_process_extension_frame(nghttp2_session * session) {
  int rv;
  nghttp2_inbound_frame * iframe = &session->iframe;
  nghttp2_frame * frame = &iframe->frame;
  rv = session_call_unpack_extension_callback(session);
  if (nghttp2_is_fatal(rv)) {
    return rv;
  }
  if (rv != 0) {
    return 0;
  }
  return session_call_on_frame_received(session, frame);
}

c_fn int nghttp2_session_on_data_received(nghttp2_session * session, nghttp2_frame * frame) {
  int rv = 0;
  nghttp2_stream * stream;
  nghttp2_inbound_frame * iframe = &session->iframe;
  stream = nghttp2_session_get_stream(session, frame->hd.stream_id);
  if (!stream || stream->state == NGHTTP2_STREAM_CLOSING) {
    return 0;
  }
  if (session_enforce_http_messaging(session) && (frame->hd.flags & NGHTTP2_FLAG_END_STREAM)) {
    if (nghttp2_http_on_remote_end_stream(stream) != 0) {
      rv = session_handle_invalid_stream2(session, stream->stream_id, frame, NGHTTP2_ERR_HTTP_MESSAGING);
      if (nghttp2_is_fatal(rv)) {
        return rv;
      }
      rv = session_update_glitch_ratelim(session);
      if (rv != 0) {
        return rv;
      }
      if (iframe->state == NGHTTP2_IB_IGN_ALL) {
        return 0;
      }
      nghttp2_stream_shutdown(stream, 1U);
      return 0;
    }
  }
  rv = session_call_on_frame_received(session, frame);
  if (nghttp2_is_fatal(rv)) {
    return rv;
  }
  if (frame->hd.flags & NGHTTP2_FLAG_END_STREAM) {
    nghttp2_stream_shutdown(stream, 1U);
    rv = nghttp2_session_close_stream_if_shut_rdwr(session, stream);
    if (nghttp2_is_fatal(rv)) {
      return rv;
    }
  }
  return 0;
}

c_fn static int session_process_data_frame(nghttp2_session * session) {
  int rv;
  nghttp2_frame * public_data_frame = &session->iframe.frame;
  rv = nghttp2_session_on_data_received(session, public_data_frame);
  if (nghttp2_is_fatal(rv)) {
    return rv;
  }
  return 0;
}

c_fn static int adjust_recv_window_size(int32_t * recv_window_size_ptr, size_t delta, int32_t local_window_size) {
  if (delta == 0) {
    return 0;
  }
  if ((int64_t)*recv_window_size_ptr + (int64_t)delta > local_window_size || *recv_window_size_ptr > ((int32_t)((1U << 31) - 1)) - (int32_t)delta) {
    return -1;
  }
  *recv_window_size_ptr += (int32_t)delta;
  return 0;
}

c_fn int nghttp2_session_update_recv_stream_window_size(nghttp2_session * session, nghttp2_stream * stream, size_t delta_size, int send_window_update) {
  int rv;
  rv = adjust_recv_window_size(&stream->recv_window_size, delta_size, stream->local_window_size);
  if (rv != 0) {
    return nghttp2_session_terminate_session(session, NGHTTP2_FLOW_CONTROL_ERROR);
  }
  if (send_window_update && !(session->opt_flags & 1U) && stream->window_update_queued == 0 && nghttp2_should_send_window_update(stream->local_window_size, stream->recv_window_size)) {
    rv = nghttp2_session_add_window_update(session, NGHTTP2_FLAG_NONE, stream->stream_id, stream->recv_window_size);
    if (rv != 0) {
      return rv;
    }
    stream->recv_window_size = 0;
  }
  return 0;
}

c_fn int nghttp2_session_update_recv_connection_window_size(nghttp2_session * session, size_t delta_size) {
  int rv;
  rv = adjust_recv_window_size(&session->recv_window_size, delta_size, session->local_window_size);
  if (rv != 0) {
    return nghttp2_session_terminate_session(session, NGHTTP2_FLOW_CONTROL_ERROR);
  }
  if (!(session->opt_flags & 1U) && session->window_update_queued == 0 && nghttp2_should_send_window_update(session->local_window_size, session->recv_window_size)) {
    rv = nghttp2_session_add_window_update(session, NGHTTP2_FLAG_NONE, 0, session->recv_window_size);
    if (rv != 0) {
      return rv;
    }
    session->recv_window_size = 0;
  }
  return 0;
}

c_fn static int session_update_consumed_size(nghttp2_session * session, int32_t * consumed_size_ptr, int32_t * recv_window_size_ptr, int32_t recv_reduction, uint8_t window_update_queued, int32_t stream_id, size_t delta_size, int32_t local_window_size) {
  int32_t recv_size;
  int rv;
  if (delta_size > ((int32_t)((1U << 31) - 1)) || (size_t)*consumed_size_ptr > ((int32_t)((1U << 31) - 1)) - delta_size) {
    return nghttp2_session_terminate_session(session, NGHTTP2_FLOW_CONTROL_ERROR);
  }
  *consumed_size_ptr += (int32_t)delta_size;
  if (window_update_queued == 0) {
    recv_size = nghttp2_min_int32(*consumed_size_ptr - recv_reduction, *recv_window_size_ptr);
    if (nghttp2_should_send_window_update(local_window_size, recv_size)) {
      rv = nghttp2_session_add_window_update(session, NGHTTP2_FLAG_NONE, stream_id, recv_size);
      if (rv != 0) {
        return rv;
      }
      *recv_window_size_ptr -= recv_size;
      *consumed_size_ptr -= recv_size;
    }
  }
  return 0;
}

c_fn static int session_update_stream_consumed_size(nghttp2_session * session, nghttp2_stream * stream, size_t delta_size) {
  return session_update_consumed_size(session, &stream->consumed_size, &stream->recv_window_size, stream->recv_reduction, stream->window_update_queued, stream->stream_id, delta_size, stream->local_window_size);
}

c_fn static int session_update_connection_consumed_size(nghttp2_session * session, size_t delta_size) {
  return session_update_consumed_size(session, &session->consumed_size, &session->recv_window_size, session->recv_reduction, session->window_update_queued, 0, delta_size, session->local_window_size);
}

c_fn static int session_on_data_received_fail_fast(nghttp2_session * session) {
  int rv;
  nghttp2_stream * stream;
  nghttp2_inbound_frame * iframe;
  int32_t stream_id;
  const char * failure_reason;
  uint32_t error_code = NGHTTP2_PROTOCOL_ERROR;
  iframe = &session->iframe;
  stream_id = iframe->frame.hd.stream_id;
  if (stream_id == 0) {
    failure_reason = "DATA: stream_id == 0";
    goto fail;
  }
  if (session_detect_idle_stream(session, stream_id)) {
    failure_reason = "DATA: stream in idle";
    error_code = NGHTTP2_PROTOCOL_ERROR;
    goto fail;
  }
  stream = nghttp2_session_get_stream(session, stream_id);
  if (!stream) {
    stream = nghttp2_session_get_stream_raw(session, stream_id);
    if (stream && (stream->shut_flags & 1U)) {
      failure_reason = "DATA: stream closed";
      error_code = NGHTTP2_STREAM_CLOSED;
      goto fail;
    }
    return NGHTTP2_ERR_IGN_PAYLOAD;
  }
  if (stream->shut_flags & 1U) {
    failure_reason = "DATA: stream in half-closed(remote)";
    error_code = NGHTTP2_STREAM_CLOSED;
    goto fail;
  }
  if (nghttp2_session_is_my_stream_id(session, stream_id)) {
    if (stream->state == NGHTTP2_STREAM_CLOSING) {
      return NGHTTP2_ERR_IGN_PAYLOAD;
    }
    if (stream->state != NGHTTP2_STREAM_OPENED) {
      failure_reason = "DATA: stream not opened";
      goto fail;
    }
    return 0;
  }
  if (stream->state == NGHTTP2_STREAM_RESERVED) {
    failure_reason = "DATA: stream in reserved";
    goto fail;
  }
  if (stream->state == NGHTTP2_STREAM_CLOSING) {
    return NGHTTP2_ERR_IGN_PAYLOAD;
  }
  return 0;
  fail:
  rv = nghttp2_session_terminate_session_with_reason(session, error_code, failure_reason);
  if (nghttp2_is_fatal(rv)) {
    return rv;
  }
  return NGHTTP2_ERR_IGN_PAYLOAD;
}

c_fn static size_t inbound_frame_payload_readlen(nghttp2_inbound_frame * iframe, const uint8_t * in, const uint8_t * last) {
  return nghttp2_min_size((size_t)(last - in), iframe->payloadleft);
}

c_fn static void inbound_frame_set_mark(nghttp2_inbound_frame * iframe, size_t left) {
  nghttp2_buf_reset(&iframe->sbuf);
  iframe->sbuf.mark += left;
}

c_fn static size_t inbound_frame_buf_read(nghttp2_inbound_frame * iframe, const uint8_t * in, const uint8_t * last) {
  size_t readlen;
  readlen = nghttp2_min_size((size_t)(last - in), ((size_t)((&iframe->sbuf)->mark - (&iframe->sbuf)->last)));
  iframe->sbuf.last = nghttp2_cpymem(iframe->sbuf.last, in, readlen);
  return readlen;
}

c_fn static void inbound_frame_set_settings_entry(nghttp2_inbound_frame * iframe) {
  nghttp2_settings_entry iv;
  nghttp2_settings_entry * min_header_table_size_entry;
  size_t i;
  nghttp2_frame_unpack_settings_entry(&iv, iframe->sbuf.pos);
  switch (iv.settings_id) {
  case NGHTTP2_SETTINGS_HEADER_TABLE_SIZE:
  case NGHTTP2_SETTINGS_ENABLE_PUSH:
  case NGHTTP2_SETTINGS_MAX_CONCURRENT_STREAMS:
  case NGHTTP2_SETTINGS_INITIAL_WINDOW_SIZE:
  case NGHTTP2_SETTINGS_MAX_FRAME_SIZE:
  case NGHTTP2_SETTINGS_MAX_HEADER_LIST_SIZE:
  case NGHTTP2_SETTINGS_ENABLE_CONNECT_PROTOCOL:
  case NGHTTP2_SETTINGS_NO_RFC7540_PRIORITIES:
    break;
  default:
    do {
    } while (0);
  iframe->iv[iframe->niv++] = iv;
  return;
  }
  for (i = 0; i < iframe->niv; ++i) {
    if (iframe->iv[i].settings_id == iv.settings_id) {
      iframe->iv[i] = iv;
      break;
    }
  }
  if (i == iframe->niv) {
    iframe->iv[iframe->niv++] = iv;
  }
  if (iv.settings_id == NGHTTP2_SETTINGS_HEADER_TABLE_SIZE) {
    min_header_table_size_entry = &iframe->iv[iframe->max_niv - 1];
    if (iv.value < min_header_table_size_entry->value) {
      min_header_table_size_entry->value = iv.value;
    }
  }
}

c_fn static int inbound_frame_handle_pad(nghttp2_inbound_frame * iframe, nghttp2_frame_hd * hd) {
  if (hd->flags & NGHTTP2_FLAG_PADDED) {
    if (hd->length < 1) {
      return -1;
    }
    inbound_frame_set_mark(iframe, 1);
    return 1;
  }
  do {
  } while (0);
  return 0;
}

c_fn static nghttp2_ssize inbound_frame_compute_pad(nghttp2_inbound_frame * iframe) {
  size_t padlen;
  padlen = (size_t)(iframe->sbuf.pos[0] + 1);
  do {
  } while (0);
  if (padlen - 1 > iframe->payloadleft) {
    return -1;
  }
  iframe->padlen = padlen;
  return (nghttp2_ssize)padlen;
}

c_fn static nghttp2_ssize inbound_frame_effective_readlen(nghttp2_inbound_frame * iframe, size_t payloadleft, size_t readlen) {
  size_t trail_padlen = nghttp2_frame_trail_padlen(&iframe->frame, iframe->padlen);
  if (trail_padlen > payloadleft) {
    size_t padlen;
    padlen = trail_padlen - payloadleft;
    if (readlen < padlen) {
      return -1;
    }
    return (nghttp2_ssize)(readlen - padlen);
  }
  return (nghttp2_ssize)(readlen);
}

c_fn static int session_update_recv_window_on_data_hd(nghttp2_session * session) {
  const nghttp2_inbound_frame * iframe = &session->iframe;
  int32_t stream_id = iframe->frame.hd.stream_id;
  size_t datalen = iframe->frame.hd.length;
  nghttp2_stream * stream;
  int rv;
  if (datalen == 0) {
    return 0;
  }
  rv = nghttp2_session_update_recv_connection_window_size(session, datalen);
  if (nghttp2_is_fatal(rv)) {
    return rv;
  }
  if (iframe->state == NGHTTP2_IB_IGN_ALL) {
    return 0;
  }
  stream = nghttp2_session_get_stream(session, stream_id);
  if (!stream) {
    return 0;
  }
  rv = nghttp2_session_update_recv_stream_window_size(session, stream, datalen, !(iframe->frame.hd.flags & NGHTTP2_FLAG_END_STREAM) && stream->state != NGHTTP2_STREAM_CLOSING);
  if (nghttp2_is_fatal(rv)) {
    return rv;
  }
  return 0;
}

c_global static const uint8_t static_in[1] = { 0 };

c_fn ssize_t nghttp2_session_mem_recv(nghttp2_session * session, const uint8_t * in, size_t inlen) {
  return (ssize_t)nghttp2_session_mem_recv2(session, in, inlen);
}

c_fn static nghttp2_ssize session_mem_recv(nghttp2_session * session, const uint8_t * in, size_t inlen) {
  const uint8_t * first;
  const uint8_t * last;
  nghttp2_inbound_frame * iframe = &session->iframe;
  size_t readlen;
  nghttp2_ssize padlen;
  int rv;
  int busy = 0;
  nghttp2_frame_hd cont_hd;
  nghttp2_stream * stream;
  size_t pri_fieldlen;
  nghttp2_mem * mem;
  if (in == ((void *)0)) {
    ((void)(sizeof(((inlen == 0) ? 1 : 0))), __c_stmt_expr({ if (inlen == 0) { } else __assert_fail("inlen == 0", __FILE__, 5797, __PRETTY_FUNCTION__); }));
    in = static_in;
  }
  first = in;
  last = in + inlen;
  do {
  } while (0);
  mem = &session->mem;
  if (!nghttp2_session_want_read(session)) {
    iframe->state = NGHTTP2_IB_IGN_ALL;
    return (nghttp2_ssize)inlen;
  }
  for (; ; ) {
    switch (iframe->state) {
    case NGHTTP2_IB_READ_CLIENT_MAGIC:
      readlen = nghttp2_min_size(inlen, iframe->payloadleft);
    if (memcmp(&"PRI * HTTP/2.0\x0d\x0a\x0d\x0aSM\x0d\x0a\x0d\x0a"[24 - iframe->payloadleft], in, readlen) != 0) {
      return NGHTTP2_ERR_BAD_CLIENT_MAGIC;
    }
    iframe->payloadleft -= readlen;
    in += readlen;
    if (iframe->payloadleft == 0) {
      session_inbound_frame_reset(session);
      iframe->state = NGHTTP2_IB_READ_FIRST_SETTINGS;
    }
    break;
    case NGHTTP2_IB_READ_FIRST_SETTINGS:
      do {
      } while (0);
    readlen = inbound_frame_buf_read(iframe, in, last);
    in += readlen;
    if (((size_t)((&iframe->sbuf)->mark - (&iframe->sbuf)->last))) {
      return (nghttp2_ssize)(in - first);
    }
    if (iframe->sbuf.pos[3] != NGHTTP2_SETTINGS || (iframe->sbuf.pos[4] & NGHTTP2_FLAG_ACK)) {
      rv = session_call_error_callback(session, NGHTTP2_ERR_SETTINGS_EXPECTED, "Remote peer returned unexpected data while we expected SETTINGS frame.  Perhaps, peer does not support HTTP/2 properly.");
      if (nghttp2_is_fatal(rv)) {
        return rv;
      }
      rv = nghttp2_session_terminate_session_with_reason(session, NGHTTP2_PROTOCOL_ERROR, "SETTINGS expected");
      if (nghttp2_is_fatal(rv)) {
        return rv;
      }
      return (nghttp2_ssize)inlen;
    }
    iframe->state = NGHTTP2_IB_READ_HEAD;
    case NGHTTP2_IB_READ_HEAD:
      {
        int on_begin_frame_called = 0;
        do {
        } while (0);
        readlen = inbound_frame_buf_read(iframe, in, last);
        in += readlen;
        if (((size_t)((&iframe->sbuf)->mark - (&iframe->sbuf)->last))) {
          return (nghttp2_ssize)(in - first);
        }
        nghttp2_frame_unpack_frame_hd(&iframe->frame.hd, iframe->sbuf.pos);
        iframe->payloadleft = iframe->frame.hd.length;
        do {
        } while (0);
        if (iframe->frame.hd.length > session->local_settings.max_frame_size) {
          do {
          } while (0);
          rv = nghttp2_session_terminate_session_with_reason(session, NGHTTP2_FRAME_SIZE_ERROR, "too large frame size");
          if (nghttp2_is_fatal(rv)) {
            return rv;
          }
          return (nghttp2_ssize)inlen;
        }
        switch (iframe->frame.hd.type) {
        case NGHTTP2_DATA:
          {
            do {
            } while (0);
            iframe->frame.hd.flags &= (NGHTTP2_FLAG_END_STREAM | NGHTTP2_FLAG_PADDED);
            busy = 1;
            rv = session_on_data_received_fail_fast(session);
            if (nghttp2_is_fatal(rv)) {
              return rv;
            }
            if (iframe->state == NGHTTP2_IB_IGN_ALL) {
              return (nghttp2_ssize)inlen;
            }
            if (rv == NGHTTP2_ERR_IGN_PAYLOAD) {
              do {
              } while (0);
              rv = session_update_recv_window_on_data_hd(session);
              if (nghttp2_is_fatal(rv)) {
                return rv;
              }
              if (iframe->state == NGHTTP2_IB_IGN_ALL) {
                return (nghttp2_ssize)inlen;
              }
              if (iframe->payloadleft == 0 && (iframe->frame.hd.flags & NGHTTP2_FLAG_END_STREAM) == 0) {
                rv = session_update_glitch_ratelim(session);
                if (rv != 0) {
                  return rv;
                }
                if (iframe->state == NGHTTP2_IB_IGN_ALL) {
                  return (nghttp2_ssize)inlen;
                }
              }
              iframe->state = NGHTTP2_IB_IGN_DATA;
              break;
            }
            rv = session_update_recv_window_on_data_hd(session);
            if (nghttp2_is_fatal(rv)) {
              return rv;
            }
            if (iframe->state == NGHTTP2_IB_IGN_ALL) {
              return (nghttp2_ssize)inlen;
            }
            rv = inbound_frame_handle_pad(iframe, &iframe->frame.hd);
            if (rv < 0) {
              rv = nghttp2_session_terminate_session_with_reason(session, NGHTTP2_PROTOCOL_ERROR, "DATA: insufficient padding space");
              if (nghttp2_is_fatal(rv)) {
                return rv;
              }
              return (nghttp2_ssize)inlen;
            }
            if (rv == 1) {
              iframe->state = NGHTTP2_IB_READ_PAD_DATA;
              break;
            }
            if (iframe->payloadleft == 0 && (iframe->frame.hd.flags & NGHTTP2_FLAG_END_STREAM) == 0) {
              rv = session_update_glitch_ratelim(session);
              if (rv != 0) {
                return rv;
              }
              if (iframe->state == NGHTTP2_IB_IGN_ALL) {
                return (nghttp2_ssize)inlen;
              }
            }
            iframe->state = NGHTTP2_IB_READ_DATA;
            break;
          }
        case NGHTTP2_HEADERS:
          do {
          } while (0);
        iframe->frame.hd.flags &= (NGHTTP2_FLAG_END_STREAM | NGHTTP2_FLAG_END_HEADERS | NGHTTP2_FLAG_PADDED | NGHTTP2_FLAG_PRIORITY);
        rv = inbound_frame_handle_pad(iframe, &iframe->frame.hd);
        if (rv < 0) {
          rv = nghttp2_session_terminate_session_with_reason(session, NGHTTP2_PROTOCOL_ERROR, "HEADERS: insufficient padding space");
          if (nghttp2_is_fatal(rv)) {
            return rv;
          }
          return (nghttp2_ssize)inlen;
        }
        if (rv == 1) {
          iframe->state = NGHTTP2_IB_READ_NBYTE;
          break;
        }
        pri_fieldlen = nghttp2_frame_priority_len(iframe->frame.hd.flags);
        if (pri_fieldlen > 0) {
          if (iframe->payloadleft < pri_fieldlen) {
            busy = 1;
            iframe->state = NGHTTP2_IB_FRAME_SIZE_ERROR;
            break;
          }
          iframe->state = NGHTTP2_IB_READ_NBYTE;
          inbound_frame_set_mark(iframe, pri_fieldlen);
          break;
        }
        rv = session_call_on_begin_frame(session, &iframe->frame.hd);
        if (nghttp2_is_fatal(rv)) {
          return rv;
        }
        if (iframe->state == NGHTTP2_IB_IGN_ALL) {
          return (nghttp2_ssize)inlen;
        }
        on_begin_frame_called = 1;
        rv = session_process_headers_frame(session);
        if (nghttp2_is_fatal(rv)) {
          return rv;
        }
        busy = 1;
        if (iframe->state == NGHTTP2_IB_IGN_ALL) {
          return (nghttp2_ssize)inlen;
        }
        if (rv == NGHTTP2_ERR_TEMPORAL_CALLBACK_FAILURE) {
          rv = session_handle_invalid_stream2(session, iframe->frame.hd.stream_id, ((void *)0), NGHTTP2_ERR_INTERNAL);
          if (nghttp2_is_fatal(rv)) {
            return rv;
          }
          rv = session_update_glitch_ratelim(session);
          if (rv != 0) {
            return rv;
          }
          if (iframe->state == NGHTTP2_IB_IGN_ALL) {
            return (nghttp2_ssize)inlen;
          }
          iframe->state = NGHTTP2_IB_IGN_HEADER_BLOCK;
          break;
        }
        if (rv == NGHTTP2_ERR_IGN_HEADER_BLOCK) {
          iframe->state = NGHTTP2_IB_IGN_HEADER_BLOCK;
          break;
        }
        iframe->state = NGHTTP2_IB_READ_HEADER_BLOCK;
        break;
        case NGHTTP2_PRIORITY:
          do {
          } while (0);
        iframe->frame.hd.flags = NGHTTP2_FLAG_NONE;
        if (iframe->payloadleft != 5) {
          busy = 1;
          iframe->state = NGHTTP2_IB_FRAME_SIZE_ERROR;
          break;
        }
        rv = session_update_glitch_ratelim(session);
        if (rv != 0) {
          return rv;
        }
        if (iframe->state == NGHTTP2_IB_IGN_ALL) {
          return (nghttp2_ssize)inlen;
        }
        iframe->state = NGHTTP2_IB_READ_NBYTE;
        inbound_frame_set_mark(iframe, 5);
        break;
        case NGHTTP2_RST_STREAM:
        case NGHTTP2_WINDOW_UPDATE:
          iframe->frame.hd.flags = NGHTTP2_FLAG_NONE;
        if (iframe->payloadleft != 4) {
          busy = 1;
          iframe->state = NGHTTP2_IB_FRAME_SIZE_ERROR;
          break;
        }
        iframe->state = NGHTTP2_IB_READ_NBYTE;
        inbound_frame_set_mark(iframe, 4);
        break;
        case NGHTTP2_SETTINGS:
          do {
          } while (0);
        iframe->frame.hd.flags &= NGHTTP2_FLAG_ACK;
        if ((iframe->frame.hd.length % 6) || ((iframe->frame.hd.flags & NGHTTP2_FLAG_ACK) && iframe->payloadleft > 0)) {
          busy = 1;
          iframe->state = NGHTTP2_IB_FRAME_SIZE_ERROR;
          break;
        }
        if (session->obq_flood_counter_ >= session->max_outbound_ack && !(iframe->frame.hd.flags & NGHTTP2_FLAG_ACK)) {
          return NGHTTP2_ERR_FLOODED;
        }
        iframe->state = NGHTTP2_IB_READ_SETTINGS;
        if (iframe->payloadleft) {
          nghttp2_settings_entry * min_header_table_size_entry;
          iframe->max_niv = iframe->frame.hd.length / 6 + 1;
          if (iframe->max_niv - 1 > session->max_settings) {
            rv = nghttp2_session_terminate_session_with_reason(session, NGHTTP2_ENHANCE_YOUR_CALM, "SETTINGS: too many setting entries");
            if (nghttp2_is_fatal(rv)) {
              return rv;
            }
            return (nghttp2_ssize)inlen;
          }
          iframe->iv = nghttp2_mem_malloc(mem, (sizeof(nghttp2_settings_entry)) * iframe->max_niv);
          if (!iframe->iv) {
            return NGHTTP2_ERR_NOMEM;
          }
          min_header_table_size_entry = &iframe->iv[iframe->max_niv - 1];
          min_header_table_size_entry->settings_id = NGHTTP2_SETTINGS_HEADER_TABLE_SIZE;
          min_header_table_size_entry->value = (4294967295U);
          inbound_frame_set_mark(iframe, 6);
          break;
        }
        busy = 1;
        inbound_frame_set_mark(iframe, 0);
        break;
        case NGHTTP2_PUSH_PROMISE:
          do {
          } while (0);
        iframe->frame.hd.flags &= (NGHTTP2_FLAG_END_HEADERS | NGHTTP2_FLAG_PADDED);
        rv = inbound_frame_handle_pad(iframe, &iframe->frame.hd);
        if (rv < 0) {
          rv = nghttp2_session_terminate_session_with_reason(session, NGHTTP2_PROTOCOL_ERROR, "PUSH_PROMISE: insufficient padding space");
          if (nghttp2_is_fatal(rv)) {
            return rv;
          }
          return (nghttp2_ssize)inlen;
        }
        if (rv == 1) {
          iframe->state = NGHTTP2_IB_READ_NBYTE;
          break;
        }
        if (iframe->payloadleft < 4) {
          busy = 1;
          iframe->state = NGHTTP2_IB_FRAME_SIZE_ERROR;
          break;
        }
        iframe->state = NGHTTP2_IB_READ_NBYTE;
        inbound_frame_set_mark(iframe, 4);
        break;
        case NGHTTP2_PING:
          do {
          } while (0);
        iframe->frame.hd.flags &= NGHTTP2_FLAG_ACK;
        if (iframe->payloadleft != 8) {
          busy = 1;
          iframe->state = NGHTTP2_IB_FRAME_SIZE_ERROR;
          break;
        }
        iframe->state = NGHTTP2_IB_READ_NBYTE;
        inbound_frame_set_mark(iframe, 8);
        break;
        case NGHTTP2_GOAWAY:
          do {
          } while (0);
        iframe->frame.hd.flags = NGHTTP2_FLAG_NONE;
        if (iframe->payloadleft < 8) {
          busy = 1;
          iframe->state = NGHTTP2_IB_FRAME_SIZE_ERROR;
          break;
        }
        iframe->state = NGHTTP2_IB_READ_NBYTE;
        inbound_frame_set_mark(iframe, 8);
        break;
        case NGHTTP2_CONTINUATION:
          do {
          } while (0);
        rv = nghttp2_session_terminate_session_with_reason(session, NGHTTP2_PROTOCOL_ERROR, "CONTINUATION: unexpected");
        if (nghttp2_is_fatal(rv)) {
          return rv;
        }
        return (nghttp2_ssize)inlen;
        default:
          do {
          } while (0);
        if (check_ext_type_set(session->user_recv_ext_types, iframe->frame.hd.type)) {
          if (!session->callbacks.unpack_extension_callback) {
            rv = session_update_glitch_ratelim(session);
            if (rv != 0) {
              return rv;
            }
            if (iframe->state == NGHTTP2_IB_IGN_ALL) {
              return (nghttp2_ssize)inlen;
            }
            busy = 1;
            iframe->state = NGHTTP2_IB_IGN_PAYLOAD;
            break;
          }
          busy = 1;
          iframe->state = NGHTTP2_IB_READ_EXTENSION_PAYLOAD;
          break;
        } else {
          switch (iframe->frame.hd.type) {
          case NGHTTP2_ALTSVC:
            if ((session->builtin_recv_ext_types & 1U) == 0) {
              rv = session_update_glitch_ratelim(session);
              if (rv != 0) {
                return rv;
              }
              if (iframe->state == NGHTTP2_IB_IGN_ALL) {
                return (nghttp2_ssize)inlen;
              }
              busy = 1;
              iframe->state = NGHTTP2_IB_IGN_PAYLOAD;
              break;
            }
          do {
          } while (0);
          iframe->frame.hd.flags = NGHTTP2_FLAG_NONE;
          iframe->frame.ext.payload = &iframe->ext_frame_payload.altsvc;
          if (session->server) {
            rv = session_update_glitch_ratelim(session);
            if (rv != 0) {
              return rv;
            }
            if (iframe->state == NGHTTP2_IB_IGN_ALL) {
              return (nghttp2_ssize)inlen;
            }
            busy = 1;
            iframe->state = NGHTTP2_IB_IGN_PAYLOAD;
            break;
          }
          if (iframe->payloadleft < 2) {
            busy = 1;
            iframe->state = NGHTTP2_IB_FRAME_SIZE_ERROR;
            break;
          }
          busy = 1;
          iframe->state = NGHTTP2_IB_READ_NBYTE;
          inbound_frame_set_mark(iframe, 2);
          break;
          case NGHTTP2_ORIGIN:
            if (!(session->builtin_recv_ext_types & 2U)) {
              rv = session_update_glitch_ratelim(session);
              if (rv != 0) {
                return rv;
              }
              if (iframe->state == NGHTTP2_IB_IGN_ALL) {
                return (nghttp2_ssize)inlen;
              }
              busy = 1;
              iframe->state = NGHTTP2_IB_IGN_PAYLOAD;
              break;
            }
          do {
          } while (0);
          iframe->frame.ext.payload = &iframe->ext_frame_payload.origin;
          if (session->server || iframe->frame.hd.stream_id || (iframe->frame.hd.flags & 240)) {
            rv = session_update_glitch_ratelim(session);
            if (rv != 0) {
              return rv;
            }
            if (iframe->state == NGHTTP2_IB_IGN_ALL) {
              return (nghttp2_ssize)inlen;
            }
            busy = 1;
            iframe->state = NGHTTP2_IB_IGN_PAYLOAD;
            break;
          }
          iframe->frame.hd.flags = NGHTTP2_FLAG_NONE;
          if (iframe->payloadleft) {
            iframe->raw_lbuf = nghttp2_mem_malloc(mem, iframe->payloadleft);
            if (iframe->raw_lbuf == ((void *)0)) {
              return NGHTTP2_ERR_NOMEM;
            }
            nghttp2_buf_wrap_init(&iframe->lbuf, iframe->raw_lbuf, iframe->payloadleft);
          } else {
            busy = 1;
          }
          iframe->state = NGHTTP2_IB_READ_ORIGIN_PAYLOAD;
          break;
          case NGHTTP2_PRIORITY_UPDATE:
            if ((session->builtin_recv_ext_types & 4U) == 0) {
              rv = session_update_glitch_ratelim(session);
              if (rv != 0) {
                return rv;
              }
              if (iframe->state == NGHTTP2_IB_IGN_ALL) {
                return (nghttp2_ssize)inlen;
              }
              busy = 1;
              iframe->state = NGHTTP2_IB_IGN_PAYLOAD;
              break;
            }
          do {
          } while (0);
          iframe->frame.hd.flags = NGHTTP2_FLAG_NONE;
          iframe->frame.ext.payload = &iframe->ext_frame_payload.priority_update;
          if (!session->server) {
            rv = nghttp2_session_terminate_session_with_reason(session, NGHTTP2_PROTOCOL_ERROR, "PRIORITY_UPDATE is received from server");
            if (nghttp2_is_fatal(rv)) {
              return rv;
            }
            return (nghttp2_ssize)inlen;
          }
          if (iframe->payloadleft < 4) {
            busy = 1;
            iframe->state = NGHTTP2_IB_FRAME_SIZE_ERROR;
            break;
          }
          rv = session_update_glitch_ratelim(session);
          if (rv != 0) {
            return rv;
          }
          if (iframe->state == NGHTTP2_IB_IGN_ALL) {
            return (nghttp2_ssize)inlen;
          }
          if (iframe->payloadleft > (sizeof((iframe->raw_sbuf)))) {
            busy = 1;
            iframe->state = NGHTTP2_IB_IGN_PAYLOAD;
            break;
          }
          busy = 1;
          iframe->state = NGHTTP2_IB_READ_NBYTE;
          inbound_frame_set_mark(iframe, iframe->payloadleft);
          break;
          default:
            rv = session_update_glitch_ratelim(session);
          if (rv != 0) {
            return rv;
          }
          if (iframe->state == NGHTTP2_IB_IGN_ALL) {
            return (nghttp2_ssize)inlen;
          }
          busy = 1;
          iframe->state = NGHTTP2_IB_IGN_PAYLOAD;
          break;
          }
        }
        }
        if (!on_begin_frame_called) {
          switch (iframe->state) {
          case NGHTTP2_IB_IGN_HEADER_BLOCK:
          case NGHTTP2_IB_IGN_PAYLOAD:
          case NGHTTP2_IB_FRAME_SIZE_ERROR:
          case NGHTTP2_IB_IGN_DATA:
          case NGHTTP2_IB_IGN_ALL:
            break;
          default:
            rv = session_call_on_begin_frame(session, &iframe->frame.hd);
          if (nghttp2_is_fatal(rv)) {
            return rv;
          }
          if (iframe->state == NGHTTP2_IB_IGN_ALL) {
            return (nghttp2_ssize)inlen;
          }
          }
        }
        break;
      }
    case NGHTTP2_IB_READ_NBYTE:
      do {
      } while (0);
    readlen = inbound_frame_buf_read(iframe, in, last);
    in += readlen;
    iframe->payloadleft -= readlen;
    do {
    } while (0);
    if (((size_t)((&iframe->sbuf)->mark - (&iframe->sbuf)->last))) {
      return (nghttp2_ssize)(in - first);
    }
    switch (iframe->frame.hd.type) {
    case NGHTTP2_HEADERS:
      if (iframe->padlen == 0 && (iframe->frame.hd.flags & NGHTTP2_FLAG_PADDED)) {
        pri_fieldlen = nghttp2_frame_priority_len(iframe->frame.hd.flags);
        padlen = inbound_frame_compute_pad(iframe);
        if (padlen < 0 || (size_t)padlen + pri_fieldlen > 1 + iframe->payloadleft) {
          rv = nghttp2_session_terminate_session_with_reason(session, NGHTTP2_PROTOCOL_ERROR, "HEADERS: invalid padding");
          if (nghttp2_is_fatal(rv)) {
            return rv;
          }
          return (nghttp2_ssize)inlen;
        }
        iframe->frame.headers.padlen = (size_t)padlen;
        if (pri_fieldlen > 0) {
          if (iframe->payloadleft < pri_fieldlen) {
            busy = 1;
            iframe->state = NGHTTP2_IB_FRAME_SIZE_ERROR;
            break;
          }
          iframe->state = NGHTTP2_IB_READ_NBYTE;
          inbound_frame_set_mark(iframe, pri_fieldlen);
          break;
        } else {
          inbound_frame_set_mark(iframe, 0);
        }
      }
    rv = session_process_headers_frame(session);
    if (nghttp2_is_fatal(rv)) {
      return rv;
    }
    busy = 1;
    if (iframe->state == NGHTTP2_IB_IGN_ALL) {
      return (nghttp2_ssize)inlen;
    }
    if (rv == NGHTTP2_ERR_TEMPORAL_CALLBACK_FAILURE) {
      rv = session_handle_invalid_stream2(session, iframe->frame.hd.stream_id, ((void *)0), NGHTTP2_ERR_INTERNAL);
      if (nghttp2_is_fatal(rv)) {
        return rv;
      }
      rv = session_update_glitch_ratelim(session);
      if (rv != 0) {
        return rv;
      }
      if (iframe->state == NGHTTP2_IB_IGN_ALL) {
        return (nghttp2_ssize)inlen;
      }
      iframe->state = NGHTTP2_IB_IGN_HEADER_BLOCK;
      break;
    }
    if (rv == NGHTTP2_ERR_IGN_HEADER_BLOCK) {
      iframe->state = NGHTTP2_IB_IGN_HEADER_BLOCK;
      break;
    }
    iframe->state = NGHTTP2_IB_READ_HEADER_BLOCK;
    break;
    case NGHTTP2_PRIORITY:
      session_inbound_frame_reset(session);
    break;
    case NGHTTP2_RST_STREAM:
      rv = session_process_rst_stream_frame(session);
    if (nghttp2_is_fatal(rv)) {
      return rv;
    }
    if (iframe->state == NGHTTP2_IB_IGN_ALL) {
      return (nghttp2_ssize)inlen;
    }
    session_inbound_frame_reset(session);
    break;
    case NGHTTP2_PUSH_PROMISE:
      if (iframe->padlen == 0 && (iframe->frame.hd.flags & NGHTTP2_FLAG_PADDED)) {
        padlen = inbound_frame_compute_pad(iframe);
        if (padlen < 0 || (size_t)padlen + 4 > 1 + iframe->payloadleft) {
          rv = nghttp2_session_terminate_session_with_reason(session, NGHTTP2_PROTOCOL_ERROR, "PUSH_PROMISE: invalid padding");
          if (nghttp2_is_fatal(rv)) {
            return rv;
          }
          return (nghttp2_ssize)inlen;
        }
        iframe->frame.push_promise.padlen = (size_t)padlen;
        if (iframe->payloadleft < 4) {
          busy = 1;
          iframe->state = NGHTTP2_IB_FRAME_SIZE_ERROR;
          break;
        }
        iframe->state = NGHTTP2_IB_READ_NBYTE;
        inbound_frame_set_mark(iframe, 4);
        break;
      }
    rv = session_process_push_promise_frame(session);
    if (nghttp2_is_fatal(rv)) {
      return rv;
    }
    busy = 1;
    if (iframe->state == NGHTTP2_IB_IGN_ALL) {
      return (nghttp2_ssize)inlen;
    }
    if (rv == NGHTTP2_ERR_TEMPORAL_CALLBACK_FAILURE) {
      rv = session_handle_invalid_stream2(session, iframe->frame.push_promise.promised_stream_id, ((void *)0), NGHTTP2_ERR_INTERNAL);
      if (nghttp2_is_fatal(rv)) {
        return rv;
      }
      rv = session_update_glitch_ratelim(session);
      if (rv != 0) {
        return rv;
      }
      if (iframe->state == NGHTTP2_IB_IGN_ALL) {
        return (nghttp2_ssize)inlen;
      }
      iframe->state = NGHTTP2_IB_IGN_HEADER_BLOCK;
      break;
    }
    if (rv == NGHTTP2_ERR_IGN_HEADER_BLOCK) {
      iframe->state = NGHTTP2_IB_IGN_HEADER_BLOCK;
      break;
    }
    iframe->state = NGHTTP2_IB_READ_HEADER_BLOCK;
    break;
    case NGHTTP2_PING:
      rv = session_process_ping_frame(session);
    if (nghttp2_is_fatal(rv)) {
      return rv;
    }
    if (iframe->state == NGHTTP2_IB_IGN_ALL) {
      return (nghttp2_ssize)inlen;
    }
    session_inbound_frame_reset(session);
    break;
    case NGHTTP2_GOAWAY:
      {
        size_t debuglen;
        debuglen = iframe->frame.hd.length - 8;
        if (debuglen > 0) {
          iframe->raw_lbuf = nghttp2_mem_malloc(mem, debuglen);
          if (iframe->raw_lbuf == ((void *)0)) {
            return NGHTTP2_ERR_NOMEM;
          }
          nghttp2_buf_wrap_init(&iframe->lbuf, iframe->raw_lbuf, debuglen);
        }
        busy = 1;
        iframe->state = NGHTTP2_IB_READ_GOAWAY_DEBUG;
        break;
      }
    case NGHTTP2_WINDOW_UPDATE:
      rv = session_process_window_update_frame(session);
    if (nghttp2_is_fatal(rv)) {
      return rv;
    }
    if (iframe->state == NGHTTP2_IB_IGN_ALL) {
      return (nghttp2_ssize)inlen;
    }
    session_inbound_frame_reset(session);
    break;
    case NGHTTP2_ALTSVC:
      {
        size_t origin_len;
        origin_len = nghttp2_get_uint16(iframe->sbuf.pos);
        do {
        } while (0);
        if (origin_len > iframe->payloadleft) {
          busy = 1;
          iframe->state = NGHTTP2_IB_FRAME_SIZE_ERROR;
          break;
        }
        if (iframe->frame.hd.length > 2) {
          iframe->raw_lbuf = nghttp2_mem_malloc(mem, iframe->frame.hd.length - 2);
          if (iframe->raw_lbuf == ((void *)0)) {
            return NGHTTP2_ERR_NOMEM;
          }
          nghttp2_buf_wrap_init(&iframe->lbuf, iframe->raw_lbuf, iframe->frame.hd.length - 2);
        }
        busy = 1;
        iframe->state = NGHTTP2_IB_READ_ALTSVC_PAYLOAD;
        break;
        case NGHTTP2_PRIORITY_UPDATE:
          do {
          } while (0);
        rv = session_process_priority_update_frame(session);
        if (nghttp2_is_fatal(rv)) {
          return rv;
        }
        if (iframe->state == NGHTTP2_IB_IGN_ALL) {
          return (nghttp2_ssize)inlen;
        }
        session_inbound_frame_reset(session);
        break;
      }
    default:
      session_inbound_frame_reset(session);
    break;
    }
    break;
    case NGHTTP2_IB_READ_HEADER_BLOCK:
    case NGHTTP2_IB_IGN_HEADER_BLOCK:
      {
        nghttp2_ssize data_readlen;
        size_t trail_padlen;
        int final;
        readlen = inbound_frame_payload_readlen(iframe, in, last);
        do {
        } while (0);
        data_readlen = inbound_frame_effective_readlen(iframe, iframe->payloadleft - readlen, readlen);
        if (data_readlen == -1) {
          data_readlen = 0;
        }
        trail_padlen = nghttp2_frame_trail_padlen(&iframe->frame, iframe->padlen);
        final = (iframe->frame.hd.flags & NGHTTP2_FLAG_END_HEADERS) && iframe->payloadleft - (size_t)data_readlen == trail_padlen;
        if (data_readlen > 0 || (data_readlen == 0 && final)) {
          size_t hd_proclen = 0;
          do {
          } while (0);
          rv = inflate_header_block(session, &iframe->frame, &hd_proclen, (uint8_t *)in, (size_t)data_readlen, final, iframe->state == NGHTTP2_IB_READ_HEADER_BLOCK);
          if (nghttp2_is_fatal(rv)) {
            return rv;
          }
          if (iframe->state == NGHTTP2_IB_IGN_ALL) {
            return (nghttp2_ssize)inlen;
          }
          if (rv == NGHTTP2_ERR_PAUSE) {
            in += hd_proclen;
            iframe->payloadleft -= hd_proclen;
            return (nghttp2_ssize)(in - first);
          }
          if (rv == NGHTTP2_ERR_TEMPORAL_CALLBACK_FAILURE) {
            in += hd_proclen;
            iframe->payloadleft -= hd_proclen;
            rv = session_handle_invalid_stream2(session, iframe->frame.hd.type == NGHTTP2_PUSH_PROMISE ? iframe->frame.push_promise.promised_stream_id : iframe->frame.hd.stream_id, ((void *)0), NGHTTP2_ERR_INTERNAL);
            if (nghttp2_is_fatal(rv)) {
              return rv;
            }
            busy = 1;
            iframe->state = NGHTTP2_IB_IGN_HEADER_BLOCK;
            break;
          }
          in += readlen;
          iframe->payloadleft -= readlen;
          if (rv == NGHTTP2_ERR_HEADER_COMP) {
            if (iframe->payloadleft == 0) {
              session_inbound_frame_reset(session);
            } else {
              busy = 1;
              iframe->state = NGHTTP2_IB_IGN_PAYLOAD;
            }
            break;
          }
        } else {
          in += readlen;
          iframe->payloadleft -= readlen;
        }
        if (iframe->payloadleft) {
          break;
        }
        if ((iframe->frame.hd.flags & NGHTTP2_FLAG_END_HEADERS) == 0) {
          inbound_frame_set_mark(iframe, 9);
          iframe->padlen = 0;
          if (iframe->state == NGHTTP2_IB_READ_HEADER_BLOCK) {
            iframe->state = NGHTTP2_IB_EXPECT_CONTINUATION;
          } else {
            iframe->state = NGHTTP2_IB_IGN_CONTINUATION;
          }
        } else {
          if (iframe->state == NGHTTP2_IB_READ_HEADER_BLOCK) {
            rv = session_after_header_block_received(session);
            if (nghttp2_is_fatal(rv)) {
              return rv;
            }
            if (iframe->state == NGHTTP2_IB_IGN_ALL) {
              return (nghttp2_ssize)inlen;
            }
          }
          session_inbound_frame_reset(session);
          session->num_continuations = 0;
        }
        break;
      }
    case NGHTTP2_IB_IGN_PAYLOAD:
      do {
      } while (0);
    readlen = inbound_frame_payload_readlen(iframe, in, last);
    iframe->payloadleft -= readlen;
    in += readlen;
    do {
    } while (0);
    if (iframe->payloadleft) {
      break;
    }
    switch (iframe->frame.hd.type) {
    case NGHTTP2_HEADERS:
    case NGHTTP2_PUSH_PROMISE:
    case NGHTTP2_CONTINUATION:
      session->hd_inflater.ctx.bad = 1;
    break;
    default:
      break;
    }
    session_inbound_frame_reset(session);
    break;
    case NGHTTP2_IB_FRAME_SIZE_ERROR:
      do {
      } while (0);
    rv = session_handle_frame_size_error(session);
    if (nghttp2_is_fatal(rv)) {
      return rv;
    }
    ((void)(sizeof(((iframe->state == NGHTTP2_IB_IGN_ALL) ? 1 : 0))), __c_stmt_expr({ if (iframe->state == NGHTTP2_IB_IGN_ALL) { } else __assert_fail("iframe->state == NGHTTP2_IB_IGN_ALL", __FILE__, 6969, __PRETTY_FUNCTION__); }));
    return (nghttp2_ssize)inlen;
    case NGHTTP2_IB_READ_SETTINGS:
      do {
      } while (0);
    readlen = inbound_frame_buf_read(iframe, in, last);
    iframe->payloadleft -= readlen;
    in += readlen;
    do {
    } while (0);
    if (((size_t)((&iframe->sbuf)->mark - (&iframe->sbuf)->last))) {
      break;
    }
    if (readlen > 0) {
      inbound_frame_set_settings_entry(iframe);
    }
    if (iframe->payloadleft) {
      inbound_frame_set_mark(iframe, 6);
      break;
    }
    rv = session_process_settings_frame(session);
    if (nghttp2_is_fatal(rv)) {
      return rv;
    }
    if (iframe->state == NGHTTP2_IB_IGN_ALL) {
      return (nghttp2_ssize)inlen;
    }
    session_inbound_frame_reset(session);
    break;
    case NGHTTP2_IB_READ_GOAWAY_DEBUG:
      do {
      } while (0);
    readlen = inbound_frame_payload_readlen(iframe, in, last);
    if (readlen > 0) {
      iframe->lbuf.last = nghttp2_cpymem(iframe->lbuf.last, in, readlen);
      iframe->payloadleft -= readlen;
      in += readlen;
    }
    do {
    } while (0);
    if (iframe->payloadleft) {
      ((void)(sizeof(((((size_t)((&iframe->lbuf)->end - (&iframe->lbuf)->last)) > 0) ? 1 : 0))), __c_stmt_expr({ if (((size_t)((&iframe->lbuf)->end - (&iframe->lbuf)->last)) > 0) { } else __assert_fail("nghttp2_buf_avail(&iframe->lbuf) > 0", __FILE__, 7023, __PRETTY_FUNCTION__); }));
      break;
    }
    rv = session_process_goaway_frame(session);
    if (nghttp2_is_fatal(rv)) {
      return rv;
    }
    if (iframe->state == NGHTTP2_IB_IGN_ALL) {
      return (nghttp2_ssize)inlen;
    }
    session_inbound_frame_reset(session);
    break;
    case NGHTTP2_IB_EXPECT_CONTINUATION:
    case NGHTTP2_IB_IGN_CONTINUATION:
      readlen = inbound_frame_buf_read(iframe, in, last);
    in += readlen;
    if (((size_t)((&iframe->sbuf)->mark - (&iframe->sbuf)->last))) {
      return (nghttp2_ssize)(in - first);
    }
    nghttp2_frame_unpack_frame_hd(&cont_hd, iframe->sbuf.pos);
    iframe->payloadleft = cont_hd.length;
    do {
    } while (0);
    if (cont_hd.type != NGHTTP2_CONTINUATION || cont_hd.stream_id != iframe->frame.hd.stream_id) {
      do {
      } while (0);
      rv = nghttp2_session_terminate_session_with_reason(session, NGHTTP2_PROTOCOL_ERROR, "unexpected non-CONTINUATION frame or stream_id is invalid");
      if (nghttp2_is_fatal(rv)) {
        return rv;
      }
      return (nghttp2_ssize)inlen;
    }
    if (++session->num_continuations > session->max_continuations) {
      return NGHTTP2_ERR_TOO_MANY_CONTINUATIONS;
    }
    if (cont_hd.length > session->local_settings.max_frame_size) {
      do {
      } while (0);
      rv = nghttp2_session_terminate_session_with_reason(session, NGHTTP2_FRAME_SIZE_ERROR, "too large frame size");
      if (nghttp2_is_fatal(rv)) {
        return rv;
      }
      return (nghttp2_ssize)inlen;
    }
    iframe->frame.hd.flags = (uint8_t)(iframe->frame.hd.flags | (cont_hd.flags & NGHTTP2_FLAG_END_HEADERS));
    iframe->frame.hd.length += cont_hd.length;
    busy = 1;
    if (iframe->state == NGHTTP2_IB_EXPECT_CONTINUATION) {
      iframe->state = NGHTTP2_IB_READ_HEADER_BLOCK;
      rv = session_call_on_begin_frame(session, &cont_hd);
      if (nghttp2_is_fatal(rv)) {
        return rv;
      }
      if (iframe->state == NGHTTP2_IB_IGN_ALL) {
        return (nghttp2_ssize)inlen;
      }
    } else {
      iframe->state = NGHTTP2_IB_IGN_HEADER_BLOCK;
    }
    break;
    case NGHTTP2_IB_READ_PAD_DATA:
      do {
      } while (0);
    readlen = inbound_frame_buf_read(iframe, in, last);
    in += readlen;
    iframe->payloadleft -= readlen;
    do {
    } while (0);
    if (((size_t)((&iframe->sbuf)->mark - (&iframe->sbuf)->last))) {
      return (nghttp2_ssize)(in - first);
    }
    rv = nghttp2_session_consume(session, iframe->frame.hd.stream_id, readlen);
    if (nghttp2_is_fatal(rv)) {
      return rv;
    }
    if (iframe->state == NGHTTP2_IB_IGN_ALL) {
      return (nghttp2_ssize)inlen;
    }
    busy = 1;
    padlen = inbound_frame_compute_pad(iframe);
    if (padlen < 0) {
      rv = nghttp2_session_terminate_session_with_reason(session, NGHTTP2_PROTOCOL_ERROR, "DATA: invalid padding");
      if (nghttp2_is_fatal(rv)) {
        return rv;
      }
      return (nghttp2_ssize)inlen;
    }
    iframe->frame.data.padlen = (size_t)padlen;
    if (iframe->payloadleft == nghttp2_frame_trail_padlen(&iframe->frame, iframe->padlen) && (iframe->frame.hd.flags & NGHTTP2_FLAG_END_STREAM) == 0) {
      rv = session_update_glitch_ratelim(session);
      if (rv != 0) {
        return rv;
      }
      if (iframe->state == NGHTTP2_IB_IGN_ALL) {
        return (nghttp2_ssize)inlen;
      }
    }
    iframe->state = NGHTTP2_IB_READ_DATA;
    break;
    case NGHTTP2_IB_READ_DATA:
      stream = nghttp2_session_get_stream(session, iframe->frame.hd.stream_id);
    if (!stream || stream->state == NGHTTP2_STREAM_CLOSING) {
      busy = 1;
      iframe->state = NGHTTP2_IB_IGN_DATA;
      break;
    }
    do {
    } while (0);
    readlen = inbound_frame_payload_readlen(iframe, in, last);
    iframe->payloadleft -= readlen;
    in += readlen;
    do {
    } while (0);
    if (readlen > 0) {
      nghttp2_ssize data_readlen;
      data_readlen = inbound_frame_effective_readlen(iframe, iframe->payloadleft, readlen);
      if (data_readlen == -1) {
        data_readlen = 0;
      }
      padlen = (nghttp2_ssize)readlen - data_readlen;
      if (padlen > 0) {
        rv = nghttp2_session_consume(session, iframe->frame.hd.stream_id, (size_t)padlen);
        if (nghttp2_is_fatal(rv)) {
          return rv;
        }
        if (iframe->state == NGHTTP2_IB_IGN_ALL) {
          return (nghttp2_ssize)inlen;
        }
      }
      do {
      } while (0);
      if (data_readlen > 0) {
        if (session_enforce_http_messaging(session)) {
          if (nghttp2_http_on_data_chunk(stream, (size_t)data_readlen) != 0) {
            if (session->opt_flags & 1U) {
              rv = session_update_connection_consumed_size(session, (size_t)data_readlen);
              if (nghttp2_is_fatal(rv)) {
                return rv;
              }
              if (iframe->state == NGHTTP2_IB_IGN_DATA) {
                return (nghttp2_ssize)inlen;
              }
            }
            rv = session_handle_invalid_stream2(session, iframe->frame.hd.stream_id, &iframe->frame, NGHTTP2_ERR_PROTO);
            if (nghttp2_is_fatal(rv)) {
              return rv;
            }
            rv = session_update_glitch_ratelim(session);
            if (rv != 0) {
              return rv;
            }
            if (iframe->state == NGHTTP2_IB_IGN_ALL) {
              return (nghttp2_ssize)inlen;
            }
            busy = 1;
            iframe->state = NGHTTP2_IB_IGN_DATA;
            break;
          }
        }
        if (session->callbacks.on_data_chunk_recv_callback) {
          rv = session->callbacks.on_data_chunk_recv_callback(session, iframe->frame.hd.flags, iframe->frame.hd.stream_id, in - readlen, (size_t)data_readlen, session->user_data);
          if (rv != 0 && rv != NGHTTP2_ERR_PAUSE) {
            return NGHTTP2_ERR_CALLBACK_FAILURE;
          }
          if (iframe->state == NGHTTP2_IB_IGN_ALL) {
            return (nghttp2_ssize)inlen;
          }
          if (rv == NGHTTP2_ERR_PAUSE) {
            return (nghttp2_ssize)(in - first);
          }
        }
      }
    }
    if (iframe->payloadleft) {
      break;
    }
    rv = session_process_data_frame(session);
    if (nghttp2_is_fatal(rv)) {
      return rv;
    }
    if (iframe->state == NGHTTP2_IB_IGN_ALL) {
      return (nghttp2_ssize)inlen;
    }
    session_inbound_frame_reset(session);
    break;
    case NGHTTP2_IB_IGN_DATA:
      do {
      } while (0);
    readlen = inbound_frame_payload_readlen(iframe, in, last);
    iframe->payloadleft -= readlen;
    in += readlen;
    do {
    } while (0);
    if (readlen > 0) {
      if (session->opt_flags & 1U) {
        rv = session_update_connection_consumed_size(session, readlen);
        if (nghttp2_is_fatal(rv)) {
          return rv;
        }
        if (iframe->state == NGHTTP2_IB_IGN_ALL) {
          return (nghttp2_ssize)inlen;
        }
      }
    }
    if (iframe->payloadleft) {
      break;
    }
    session_inbound_frame_reset(session);
    break;
    case NGHTTP2_IB_IGN_ALL:
      return (nghttp2_ssize)inlen;
    case NGHTTP2_IB_READ_EXTENSION_PAYLOAD:
      do {
      } while (0);
    readlen = inbound_frame_payload_readlen(iframe, in, last);
    iframe->payloadleft -= readlen;
    in += readlen;
    do {
    } while (0);
    if (readlen > 0) {
      rv = session_call_on_extension_chunk_recv_callback(session, in - readlen, readlen);
      if (nghttp2_is_fatal(rv)) {
        return rv;
      }
      if (iframe->state == NGHTTP2_IB_IGN_ALL) {
        return (nghttp2_ssize)inlen;
      }
      if (rv != 0) {
        busy = 1;
        iframe->state = NGHTTP2_IB_IGN_PAYLOAD;
        break;
      }
    }
    if (iframe->payloadleft > 0) {
      break;
    }
    rv = session_process_extension_frame(session);
    if (nghttp2_is_fatal(rv)) {
      return rv;
    }
    if (iframe->state == NGHTTP2_IB_IGN_ALL) {
      return (nghttp2_ssize)inlen;
    }
    session_inbound_frame_reset(session);
    break;
    case NGHTTP2_IB_READ_ALTSVC_PAYLOAD:
      do {
      } while (0);
    readlen = inbound_frame_payload_readlen(iframe, in, last);
    if (readlen > 0) {
      iframe->lbuf.last = nghttp2_cpymem(iframe->lbuf.last, in, readlen);
      iframe->payloadleft -= readlen;
      in += readlen;
    }
    do {
    } while (0);
    if (iframe->payloadleft) {
      ((void)(sizeof(((((size_t)((&iframe->lbuf)->end - (&iframe->lbuf)->last)) > 0) ? 1 : 0))), __c_stmt_expr({ if (((size_t)((&iframe->lbuf)->end - (&iframe->lbuf)->last)) > 0) { } else __assert_fail("nghttp2_buf_avail(&iframe->lbuf) > 0", __FILE__, 7399, __PRETTY_FUNCTION__); }));
      break;
    }
    rv = session_process_altsvc_frame(session);
    if (nghttp2_is_fatal(rv)) {
      return rv;
    }
    if (iframe->state == NGHTTP2_IB_IGN_ALL) {
      return (nghttp2_ssize)inlen;
    }
    session_inbound_frame_reset(session);
    break;
    case NGHTTP2_IB_READ_ORIGIN_PAYLOAD:
      do {
      } while (0);
    readlen = inbound_frame_payload_readlen(iframe, in, last);
    if (readlen > 0) {
      iframe->lbuf.last = nghttp2_cpymem(iframe->lbuf.last, in, readlen);
      iframe->payloadleft -= readlen;
      in += readlen;
    }
    do {
    } while (0);
    if (iframe->payloadleft) {
      ((void)(sizeof(((((size_t)((&iframe->lbuf)->end - (&iframe->lbuf)->last)) > 0) ? 1 : 0))), __c_stmt_expr({ if (((size_t)((&iframe->lbuf)->end - (&iframe->lbuf)->last)) > 0) { } else __assert_fail("nghttp2_buf_avail(&iframe->lbuf) > 0", __FILE__, 7432, __PRETTY_FUNCTION__); }));
      break;
    }
    rv = session_process_origin_frame(session);
    if (nghttp2_is_fatal(rv)) {
      return rv;
    }
    if (iframe->state == NGHTTP2_IB_IGN_ALL) {
      return (nghttp2_ssize)inlen;
    }
    session_inbound_frame_reset(session);
    break;
    }
    if (!busy && in == last) {
      break;
    }
    busy = 0;
  }
  ((void)(sizeof(((in == last) ? 1 : 0))), __c_stmt_expr({ if (in == last) { } else __assert_fail("in == last", __FILE__, 7459, __PRETTY_FUNCTION__); }));
  return (nghttp2_ssize)(in - first);
}

c_fn nghttp2_ssize nghttp2_session_mem_recv2(nghttp2_session * session, const uint8_t * in, size_t inlen) {
  nghttp2_ssize nread;
  nread = session_mem_recv(session, in, inlen);
  if (nread < 0 && nghttp2_is_fatal((int)nread)) {
    return nread;
  }
  if (nghttp2_session_get_outbound_queue_size(session) > session->max_outbound_queue_size) {
    return NGHTTP2_ERR_FLOODED;
  }
  return nread;
}

c_fn int nghttp2_session_recv(nghttp2_session * session) {
  uint8_t buf[16384];
  while (1) {
    nghttp2_ssize readlen;
    readlen = session_recv(session, buf, (sizeof((buf))));
    if (readlen > 0) {
      nghttp2_ssize proclen = nghttp2_session_mem_recv2(session, buf, (size_t)readlen);
      if (proclen < 0) {
        return (int)proclen;
      }
      ((void)(sizeof(((proclen == readlen) ? 1 : 0))), __c_stmt_expr({ if (proclen == readlen) { } else __assert_fail("proclen == readlen", __FILE__, 7492, __PRETTY_FUNCTION__); }));
    } else
      if (readlen == 0 || readlen == NGHTTP2_ERR_WOULDBLOCK) {
        return 0;
      } else
        if (readlen == NGHTTP2_ERR_EOF) {
          return NGHTTP2_ERR_EOF;
        } else
          if (readlen < 0) {
            return NGHTTP2_ERR_CALLBACK_FAILURE;
          }
  }
}

c_fn static size_t session_get_num_active_streams(nghttp2_session * session) {
  return nghttp2_map_size(&session->streams) - session->num_closed_streams - session->num_idle_streams;
}

c_fn int nghttp2_session_want_read(nghttp2_session * session) {
  size_t num_active_streams;
  if (session->goaway_flags & 2U) {
    return 0;
  }
  num_active_streams = session_get_num_active_streams(session);
  if (num_active_streams > 0) {
    return 1;
  }
  if (!session->server && (session->goaway_flags & 8U) == 0 && ((&session->ob_syn)->head) && !session_is_outgoing_concurrent_streams_max(session)) {
    return 1;
  }
  return (session->goaway_flags & (4U | 8U)) == 0;
}

c_fn int nghttp2_session_want_write(nghttp2_session * session) {
  if (session->goaway_flags & 2U) {
    return 0;
  }
  return session->aob.item || ((&session->ob_urgent)->head) || ((&session->ob_reg)->head) || (!session_sched_empty(session) && session->remote_window_size > 0) || (((&session->ob_syn)->head) && !session_is_outgoing_concurrent_streams_max(session));
}

c_fn int nghttp2_session_add_ping(nghttp2_session * session, uint8_t flags, const uint8_t * opaque_data) {
  int rv;
  nghttp2_outbound_item * item;
  nghttp2_frame * frame;
  nghttp2_mem * mem;
  mem = &session->mem;
  if ((flags & NGHTTP2_FLAG_ACK) && session->obq_flood_counter_ >= session->max_outbound_ack) {
    return NGHTTP2_ERR_FLOODED;
  }
  item = nghttp2_mem_malloc(mem, (sizeof(nghttp2_outbound_item)));
  if (item == ((void *)0)) {
    return NGHTTP2_ERR_NOMEM;
  }
  nghttp2_outbound_item_init(item);
  frame = &item->frame;
  nghttp2_frame_ping_init(&frame->ping, flags, opaque_data);
  rv = nghttp2_session_add_item(session, item);
  if (rv != 0) {
    nghttp2_frame_ping_free(&frame->ping);
    nghttp2_mem_free(mem, item);
    return rv;
  }
  if (flags & NGHTTP2_FLAG_ACK) {
    ++session->obq_flood_counter_;
  }
  return 0;
}

c_fn int nghttp2_session_add_goaway(nghttp2_session * session, int32_t last_stream_id, uint32_t error_code, const uint8_t * opaque_data, size_t opaque_data_len, uint8_t aux_flags) {
  int rv;
  nghttp2_outbound_item * item;
  nghttp2_frame * frame;
  uint8_t * opaque_data_copy = ((void *)0);
  nghttp2_goaway_aux_data * aux_data;
  nghttp2_mem * mem;
  mem = &session->mem;
  if (nghttp2_session_is_my_stream_id(session, last_stream_id)) {
    return NGHTTP2_ERR_INVALID_ARGUMENT;
  }
  if (opaque_data_len) {
    if (opaque_data_len + 8 > 16384) {
      return NGHTTP2_ERR_INVALID_ARGUMENT;
    }
    opaque_data_copy = nghttp2_mem_malloc(mem, opaque_data_len);
    if (opaque_data_copy == ((void *)0)) {
      return NGHTTP2_ERR_NOMEM;
    }
    memcpy(opaque_data_copy, opaque_data, opaque_data_len);
  }
  item = nghttp2_mem_malloc(mem, (sizeof(nghttp2_outbound_item)));
  if (item == ((void *)0)) {
    nghttp2_mem_free(mem, opaque_data_copy);
    return NGHTTP2_ERR_NOMEM;
  }
  nghttp2_outbound_item_init(item);
  frame = &item->frame;
  last_stream_id = nghttp2_min_int32(last_stream_id, session->local_last_stream_id);
  nghttp2_frame_goaway_init(&frame->goaway, last_stream_id, error_code, opaque_data_copy, opaque_data_len);
  aux_data = &item->aux_data.goaway;
  aux_data->flags = aux_flags;
  rv = nghttp2_session_add_item(session, item);
  if (rv != 0) {
    nghttp2_frame_goaway_free(&frame->goaway, mem);
    nghttp2_mem_free(mem, item);
    return rv;
  }
  session->goaway_flags |= 16U;
  session->local_last_stream_id = last_stream_id;
  return 0;
}

c_fn int nghttp2_session_add_window_update(nghttp2_session * session, uint8_t flags, int32_t stream_id, int32_t window_size_increment) {
  int rv;
  nghttp2_outbound_item * item;
  nghttp2_frame * frame;
  nghttp2_mem * mem;
  mem = &session->mem;
  item = nghttp2_mem_malloc(mem, (sizeof(nghttp2_outbound_item)));
  if (item == ((void *)0)) {
    return NGHTTP2_ERR_NOMEM;
  }
  nghttp2_outbound_item_init(item);
  frame = &item->frame;
  nghttp2_frame_window_update_init(&frame->window_update, flags, stream_id, window_size_increment);
  rv = nghttp2_session_add_item(session, item);
  if (rv != 0) {
    nghttp2_frame_window_update_free(&frame->window_update);
    nghttp2_mem_free(mem, item);
    return rv;
  }
  return 0;
}

c_fn static void session_append_inflight_settings(nghttp2_session * session, nghttp2_inflight_settings * settings) {
  nghttp2_inflight_settings * * i;
  for (i = &session->inflight_settings_head; *i; i = &(*i)->next)
    ;
  *i = settings;
}

c_fn int nghttp2_session_add_settings(nghttp2_session * session, uint8_t flags, const nghttp2_settings_entry * iv, size_t niv) {
  nghttp2_outbound_item * item;
  nghttp2_frame * frame;
  nghttp2_settings_entry * iv_copy;
  size_t i;
  int rv;
  nghttp2_mem * mem;
  nghttp2_inflight_settings * inflight_settings = ((void *)0);
  uint8_t no_rfc7540_pri = session->pending_no_rfc7540_priorities;
  mem = &session->mem;
  if (flags & NGHTTP2_FLAG_ACK) {
    if (niv != 0) {
      return NGHTTP2_ERR_INVALID_ARGUMENT;
    }
    if (session->obq_flood_counter_ >= session->max_outbound_ack) {
      return NGHTTP2_ERR_FLOODED;
    }
  }
  if (!nghttp2_iv_check(iv, niv)) {
    return NGHTTP2_ERR_INVALID_ARGUMENT;
  }
  for (i = 0; i < niv; ++i) {
    if (iv[i].settings_id != NGHTTP2_SETTINGS_NO_RFC7540_PRIORITIES) {
      continue;
    }
    if (no_rfc7540_pri == (255)) {
      no_rfc7540_pri = (uint8_t)iv[i].value;
      continue;
    }
    if (iv[i].value != (uint32_t)no_rfc7540_pri) {
      return NGHTTP2_ERR_INVALID_ARGUMENT;
    }
  }
  item = nghttp2_mem_malloc(mem, (sizeof(nghttp2_outbound_item)));
  if (item == ((void *)0)) {
    return NGHTTP2_ERR_NOMEM;
  }
  if (niv > 0) {
    iv_copy = nghttp2_frame_iv_copy(iv, niv, mem);
    if (iv_copy == ((void *)0)) {
      nghttp2_mem_free(mem, item);
      return NGHTTP2_ERR_NOMEM;
    }
  } else {
    iv_copy = ((void *)0);
  }
  if ((flags & NGHTTP2_FLAG_ACK) == 0) {
    rv = inflight_settings_new(&inflight_settings, iv, niv, mem);
    if (rv != 0) {
      ((void)(sizeof(((nghttp2_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (nghttp2_is_fatal(rv)) { } else __assert_fail("nghttp2_is_fatal(rv)", __FILE__, 7770, __PRETTY_FUNCTION__); }));
      nghttp2_mem_free(mem, iv_copy);
      nghttp2_mem_free(mem, item);
      return rv;
    }
  }
  nghttp2_outbound_item_init(item);
  frame = &item->frame;
  nghttp2_frame_settings_init(&frame->settings, flags, iv_copy, niv);
  rv = nghttp2_session_add_item(session, item);
  if (rv != 0) {
    ((void)(sizeof(((nghttp2_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (nghttp2_is_fatal(rv)) { } else __assert_fail("nghttp2_is_fatal(rv)", __FILE__, 7785, __PRETTY_FUNCTION__); }));
    inflight_settings_del(inflight_settings, mem);
    nghttp2_frame_settings_free(&frame->settings, mem);
    nghttp2_mem_free(mem, item);
    return rv;
  }
  if (flags & NGHTTP2_FLAG_ACK) {
    ++session->obq_flood_counter_;
  } else {
    session_append_inflight_settings(session, inflight_settings);
  }
  for (i = niv; i > 0; .-i) {
    if (iv[i - 1].settings_id == NGHTTP2_SETTINGS_MAX_CONCURRENT_STREAMS) {
      session->pending_local_max_concurrent_stream = iv[i - 1].value;
      break;
    }
  }
  for (i = niv; i > 0; .-i) {
    if (iv[i - 1].settings_id == NGHTTP2_SETTINGS_ENABLE_PUSH) {
      session->pending_enable_push = (uint8_t)iv[i - 1].value;
      break;
    }
  }
  for (i = niv; i > 0; .-i) {
    if (iv[i - 1].settings_id == NGHTTP2_SETTINGS_ENABLE_CONNECT_PROTOCOL) {
      session->pending_enable_connect_protocol = (uint8_t)iv[i - 1].value;
      break;
    }
  }
  for (i = niv; i > 0; .-i) {
    if (iv[i - 1].settings_id == NGHTTP2_SETTINGS_MAX_HEADER_LIST_SIZE) {
      session->pending_max_header_list_size = iv[i - 1].value;
      break;
    }
  }
  if (no_rfc7540_pri == (255)) {
    session->pending_no_rfc7540_priorities = 0;
  } else {
    session->pending_no_rfc7540_priorities = no_rfc7540_pri;
  }
  return 0;
}

c_fn int nghttp2_session_pack_data(nghttp2_session * session, nghttp2_bufs * bufs, size_t datamax, nghttp2_frame * frame, nghttp2_data_aux_data * aux_data, nghttp2_stream * stream) {
  int rv;
  uint32_t data_flags;
  nghttp2_ssize payloadlen;
  nghttp2_ssize padded_payloadlen;
  nghttp2_buf * buf;
  size_t max_payloadlen;
  ((void)(sizeof(((bufs->head == bufs->cur) ? 1 : 0))), __c_stmt_expr({ if (bufs->head == bufs->cur) { } else __assert_fail("bufs->head == bufs->cur", __FILE__, 7853, __PRETTY_FUNCTION__); }));
  buf = &bufs->cur->buf;
  if (session->callbacks.read_length_callback2 || session->callbacks.read_length_callback) {
    if (session->callbacks.read_length_callback2) {
      payloadlen = session->callbacks.read_length_callback2(session, frame->hd.type, stream->stream_id, session->remote_window_size, stream->remote_window_size, session->remote_settings.max_frame_size, session->user_data);
    } else {
      payloadlen = (nghttp2_ssize)session->callbacks.read_length_callback(session, frame->hd.type, stream->stream_id, session->remote_window_size, stream->remote_window_size, session->remote_settings.max_frame_size, session->user_data);
    }
    do {
    } while (0);
    payloadlen = nghttp2_session_enforce_flow_control_limits(session, stream, payloadlen);
    do {
    } while (0);
    if (payloadlen <= 0) {
      return NGHTTP2_ERR_CALLBACK_FAILURE;
    }
    if ((size_t)payloadlen > ((size_t)((buf)->end - (buf)->last))) {
      rv = nghttp2_bufs_realloc(&session->aob.framebufs, (size_t)(9 + 1 + payloadlen));
      if (rv != 0) {
        do {
        } while (0);
        payloadlen = (nghttp2_ssize)datamax;
        do {
        } while (0);
      } else {
        ((void)(sizeof(((&session->aob.framebufs == bufs) ? 1 : 0))), __c_stmt_expr({ if (&session->aob.framebufs == bufs) { } else __assert_fail("&session->aob.framebufs == bufs", __FILE__, 7896, __PRETTY_FUNCTION__); }));
        buf = &bufs->cur->buf;
      }
    }
    datamax = (size_t)payloadlen;
  }
  ((void)(sizeof(((((size_t)((buf)->end - (buf)->last)) >= datamax) ? 1 : 0))), __c_stmt_expr({ if (((size_t)((buf)->end - (buf)->last)) >= datamax) { } else __assert_fail("nghttp2_buf_avail(buf) >= datamax", __FILE__, 7905, __PRETTY_FUNCTION__); }));
  data_flags = NGHTTP2_DATA_FLAG_NONE;
  switch (aux_data->dpw.version) {
  case 1:
    payloadlen = (nghttp2_ssize)aux_data->dpw.data_prd.v1.read_callback(session, frame->hd.stream_id, buf->pos, datamax, &data_flags, &aux_data->dpw.data_prd.v1.source, session->user_data);
  break;
  case 2:
    payloadlen = aux_data->dpw.data_prd.v2.read_callback(session, frame->hd.stream_id, buf->pos, datamax, &data_flags, &aux_data->dpw.data_prd.v2.source, session->user_data);
  break;
  default:
    ((void)(sizeof(((0) ? 1 : 0))), __c_stmt_expr({ if (0) { } else __assert_fail("0", __FILE__, 7922, __PRETTY_FUNCTION__); }));
  abort();
  }
  if (payloadlen == NGHTTP2_ERR_DEFERRED || payloadlen == NGHTTP2_ERR_TEMPORAL_CALLBACK_FAILURE || payloadlen == NGHTTP2_ERR_PAUSE) {
    do {
    } while (0);
    return (int)payloadlen;
  }
  if (payloadlen < 0 || datamax < (size_t)payloadlen) {
    return NGHTTP2_ERR_CALLBACK_FAILURE;
  }
  buf->last = buf->pos + payloadlen;
  buf->pos -= 9;
  frame->hd.flags = NGHTTP2_FLAG_NONE;
  if (data_flags & NGHTTP2_DATA_FLAG_EOF) {
    aux_data->eof = 1;
    if ((aux_data->flags & NGHTTP2_FLAG_END_STREAM) && (data_flags & NGHTTP2_DATA_FLAG_NO_END_STREAM) == 0) {
      frame->hd.flags |= NGHTTP2_FLAG_END_STREAM;
    }
  }
  if (data_flags & NGHTTP2_DATA_FLAG_NO_COPY) {
    if (session->callbacks.send_data_callback == ((void *)0)) {
      do {
      } while (0);
      return NGHTTP2_ERR_CALLBACK_FAILURE;
    }
    aux_data->no_copy = 1;
  }
  frame->hd.length = (size_t)payloadlen;
  frame->data.padlen = 0;
  max_payloadlen = nghttp2_min_size(datamax, frame->hd.length + 256);
  padded_payloadlen = session_call_select_padding(session, frame, max_payloadlen);
  if (nghttp2_is_fatal((int)padded_payloadlen)) {
    return (int)padded_payloadlen;
  }
  frame->data.padlen = (size_t)(padded_payloadlen - payloadlen);
  nghttp2_frame_pack_frame_hd(buf->pos, &frame->hd);
  nghttp2_frame_add_pad(bufs, &frame->hd, frame->data.padlen, aux_data->no_copy);
  session_reschedule_stream(session, stream);
  if (payloadlen == 0 && (data_flags & NGHTTP2_DATA_FLAG_EOF) && (data_flags & NGHTTP2_DATA_FLAG_NO_END_STREAM)) {
    return NGHTTP2_ERR_CANCEL;
  }
  return 0;
}

c_fn void * nghttp2_session_get_stream_user_data(nghttp2_session * session, int32_t stream_id) {
  nghttp2_stream * stream;
  stream = nghttp2_session_get_stream(session, stream_id);
  if (stream) {
    return stream->stream_user_data;
  } else {
    return ((void *)0);
  }
}

c_fn int nghttp2_session_set_stream_user_data(nghttp2_session * session, int32_t stream_id, void * stream_user_data) {
  nghttp2_stream * stream;
  nghttp2_frame * frame;
  nghttp2_outbound_item * item;
  stream = nghttp2_session_get_stream(session, stream_id);
  if (stream) {
    stream->stream_user_data = stream_user_data;
    return 0;
  }
  if (session->server || !nghttp2_session_is_my_stream_id(session, stream_id) || (uint32_t)stream_id >= session->next_stream_id) {
    return NGHTTP2_ERR_INVALID_ARGUMENT;
  }
  for (item = session->ob_syn.head; item; item = item->qnext) {
    if (item->frame.hd.stream_id < stream_id) {
      continue;
    }
    if (item->frame.hd.stream_id > stream_id) {
      break;
    }
    item->aux_data.headers.stream_user_data = stream_user_data;
    return 0;
  }
  for (item = session->ob_reg.head; item; item = item->qnext) {
    frame = &item->frame;
    if (frame->hd.type != NGHTTP2_HEADERS || frame->headers.cat != NGHTTP2_HCAT_REQUEST || frame->hd.stream_id != stream_id) {
      continue;
    }
    item->aux_data.headers.stream_user_data = stream_user_data;
    return 0;
  }
  return NGHTTP2_ERR_INVALID_ARGUMENT;
}

c_fn int nghttp2_session_resume_data(nghttp2_session * session, int32_t stream_id) {
  int rv;
  nghttp2_stream * stream;
  stream = nghttp2_session_get_stream(session, stream_id);
  if (stream == ((void *)0) || !nghttp2_stream_check_deferred_item(stream)) {
    return NGHTTP2_ERR_INVALID_ARGUMENT;
  }
  rv = session_resume_deferred_stream_item(session, stream, 8U);
  if (nghttp2_is_fatal(rv)) {
    return rv;
  }
  return 0;
}

c_fn size_t nghttp2_session_get_outbound_queue_size(nghttp2_session * session)
  requires readable(session, 0) &&
           lean((∃ b off, session = Machine.Val.ptr b off ∧
                   (C99.Sem.readVal tags m b (Int64.ofInt (off.toInt + 72))
                     (.typedef "size_t" (.int .u64))).isSome) ∧
                (∃ b off, session = Machine.Val.ptr b off ∧
                   (C99.Sem.readVal tags m b (Int64.ofInt (off.toInt + 96))
                     (.typedef "size_t" (.int .u64))).isSome) ∧
                (∃ b off, session = Machine.Val.ptr b off ∧
                   (C99.Sem.readVal tags m b (Int64.ofInt (off.toInt + 120))
                     (.typedef "size_t" (.int .u64))).isSome));
  modifies nothing;
  ensures true;
{
  return ((&session->ob_urgent)->n) + ((&session->ob_reg)->n) + ((&session->ob_syn)->n);
}

c_fn int32_t nghttp2_session_get_stream_effective_recv_data_length(nghttp2_session * session, int32_t stream_id) {
  nghttp2_stream * stream;
  stream = nghttp2_session_get_stream(session, stream_id);
  if (stream == ((void *)0)) {
    return -1;
  }
  return stream->recv_window_size < 0 ? 0 : stream->recv_window_size;
}

c_fn int32_t nghttp2_session_get_stream_effective_local_window_size(nghttp2_session * session, int32_t stream_id) {
  nghttp2_stream * stream;
  stream = nghttp2_session_get_stream(session, stream_id);
  if (stream == ((void *)0)) {
    return -1;
  }
  return stream->local_window_size;
}

c_fn int32_t nghttp2_session_get_stream_local_window_size(nghttp2_session * session, int32_t stream_id) {
  nghttp2_stream * stream;
  int64_t size;
  stream = nghttp2_session_get_stream(session, stream_id);
  if (stream == ((void *)0)) {
    return -1;
  }
  size = (int64_t)stream->local_window_size - (int64_t)stream->recv_window_size;
  if (size < 0) {
    return 0;
  }
  if (size > ((int32_t)((1U << 31) - 1))) {
    return ((int32_t)((1U << 31) - 1));
  }
  return (int32_t)size;
}

c_fn int32_t nghttp2_session_get_effective_recv_data_length(nghttp2_session * session)
  requires readable(session, 0) && field_init(session, lean("nghttp2_session"), lean("recv_window_size"));
  modifies nothing;
  ensures lean(0 ≤ ret.toInt);
{
  return session->recv_window_size < 0 ? 0 : session->recv_window_size;
}

c_fn int32_t nghttp2_session_get_effective_local_window_size(nghttp2_session * session)
  requires readable(session, 0) && field_init(session, lean("nghttp2_session"), lean("local_window_size"));
  modifies nothing;
  ensures field_eq(session, lean("nghttp2_session"), lean("local_window_size"), lean(Machine.Val.int .i32 ret.toBitVec));
{
  return session->local_window_size;
}

c_fn int32_t nghttp2_session_get_local_window_size(nghttp2_session * session) {
  return session->local_window_size - session->recv_window_size;
}

c_fn int32_t nghttp2_session_get_stream_remote_window_size(nghttp2_session * session, int32_t stream_id) {
  nghttp2_stream * stream;
  stream = nghttp2_session_get_stream(session, stream_id);
  if (stream == ((void *)0)) {
    return -1;
  }
  return nghttp2_max_int32(0, stream->remote_window_size);
}

c_fn int32_t nghttp2_session_get_remote_window_size(nghttp2_session * session)
  requires readable(session, 0) && field_init(session, lean("nghttp2_session"), lean("remote_window_size"));
  modifies nothing;
  ensures field_eq(session, lean("nghttp2_session"), lean("remote_window_size"), lean(Machine.Val.int .i32 ret.toBitVec));
{
  return session->remote_window_size;
}

c_fn uint32_t nghttp2_session_get_remote_settings(nghttp2_session * session, nghttp2_settings_id id) {
  switch (id) {
  case NGHTTP2_SETTINGS_HEADER_TABLE_SIZE:
    return session->remote_settings.header_table_size;
  case NGHTTP2_SETTINGS_ENABLE_PUSH:
    return session->remote_settings.enable_push;
  case NGHTTP2_SETTINGS_MAX_CONCURRENT_STREAMS:
    return session->remote_settings.max_concurrent_streams;
  case NGHTTP2_SETTINGS_INITIAL_WINDOW_SIZE:
    return session->remote_settings.initial_window_size;
  case NGHTTP2_SETTINGS_MAX_FRAME_SIZE:
    return session->remote_settings.max_frame_size;
  case NGHTTP2_SETTINGS_MAX_HEADER_LIST_SIZE:
    return session->remote_settings.max_header_list_size;
  case NGHTTP2_SETTINGS_ENABLE_CONNECT_PROTOCOL:
    return session->remote_settings.enable_connect_protocol;
  case NGHTTP2_SETTINGS_NO_RFC7540_PRIORITIES:
    return session->remote_settings.no_rfc7540_priorities;
  }
  ((void)(sizeof(((0) ? 1 : 0))), __c_stmt_expr({ if (0) { } else __assert_fail("0", __FILE__, 8187, __PRETTY_FUNCTION__); }));
  abort();
}

c_fn uint32_t nghttp2_session_get_local_settings(nghttp2_session * session, nghttp2_settings_id id) {
  switch (id) {
  case NGHTTP2_SETTINGS_HEADER_TABLE_SIZE:
    return session->local_settings.header_table_size;
  case NGHTTP2_SETTINGS_ENABLE_PUSH:
    return session->local_settings.enable_push;
  case NGHTTP2_SETTINGS_MAX_CONCURRENT_STREAMS:
    return session->local_settings.max_concurrent_streams;
  case NGHTTP2_SETTINGS_INITIAL_WINDOW_SIZE:
    return session->local_settings.initial_window_size;
  case NGHTTP2_SETTINGS_MAX_FRAME_SIZE:
    return session->local_settings.max_frame_size;
  case NGHTTP2_SETTINGS_MAX_HEADER_LIST_SIZE:
    return session->local_settings.max_header_list_size;
  case NGHTTP2_SETTINGS_ENABLE_CONNECT_PROTOCOL:
    return session->local_settings.enable_connect_protocol;
  case NGHTTP2_SETTINGS_NO_RFC7540_PRIORITIES:
    return session->local_settings.no_rfc7540_priorities;
  }
  ((void)(sizeof(((0) ? 1 : 0))), __c_stmt_expr({ if (0) { } else __assert_fail("0", __FILE__, 8212, __PRETTY_FUNCTION__); }));
  abort();
}

c_fn static int nghttp2_session_upgrade_internal(nghttp2_session * session, const uint8_t * settings_payload, size_t settings_payloadlen, void * stream_user_data) {
  nghttp2_stream * stream;
  nghttp2_frame frame;
  nghttp2_settings_entry * iv;
  size_t niv;
  int rv;
  nghttp2_mem * mem;
  mem = &session->mem;
  if ((!session->server && session->next_stream_id != 1) || (session->server && session->last_recv_stream_id >= 1)) {
    return NGHTTP2_ERR_PROTO;
  }
  if (settings_payloadlen % 6) {
    return NGHTTP2_ERR_INVALID_ARGUMENT;
  }
  if (settings_payloadlen / 6 > session->max_settings) {
    return NGHTTP2_ERR_TOO_MANY_SETTINGS;
  }
  rv = nghttp2_frame_unpack_settings_payload2(&iv, &niv, settings_payload, settings_payloadlen, mem);
  if (rv != 0) {
    return rv;
  }
  if (session->server) {
    nghttp2_frame_hd_init(&frame.hd, settings_payloadlen, NGHTTP2_SETTINGS, NGHTTP2_FLAG_NONE, 0);
    frame.settings.iv = iv;
    frame.settings.niv = niv;
    rv = nghttp2_session_on_settings_received(session, &frame, 1);
  } else {
    rv = nghttp2_submit_settings(session, NGHTTP2_FLAG_NONE, iv, niv);
    if (rv == 0) {
      rv = nghttp2_session_update_local_settings(session, iv, niv);
    }
  }
  nghttp2_mem_free(mem, iv);
  if (rv != 0) {
    return rv;
  }
  stream = nghttp2_session_open_stream(session, 1, 0U, NGHTTP2_STREAM_OPENING, session->server ? ((void *)0) : stream_user_data);
  if (stream == ((void *)0)) {
    return NGHTTP2_ERR_NOMEM;
  }
  if (session->server) {
    nghttp2_stream_shutdown(stream, 1U);
    session->last_recv_stream_id = 1;
    session->last_proc_stream_id = 1;
  } else {
    nghttp2_stream_shutdown(stream, 2U);
    session->last_sent_stream_id = 1;
    session->next_stream_id += 2;
  }
  return 0;
}

c_fn int nghttp2_session_upgrade(nghttp2_session * session, const uint8_t * settings_payload, size_t settings_payloadlen, void * stream_user_data) {
  int rv;
  nghttp2_stream * stream;
  rv = nghttp2_session_upgrade_internal(session, settings_payload, settings_payloadlen, stream_user_data);
  if (rv != 0) {
    return rv;
  }
  stream = nghttp2_session_get_stream(session, 1);
  ((void)(sizeof(((stream) ? 1 : 0))), __c_stmt_expr({ if (stream) { } else __assert_fail("stream", __FILE__, 8303, __PRETTY_FUNCTION__); }));
  stream->http_flags |= 1024U;
  return 0;
}

c_fn int nghttp2_session_upgrade2(nghttp2_session * session, const uint8_t * settings_payload, size_t settings_payloadlen, int head_request, void * stream_user_data) {
  int rv;
  nghttp2_stream * stream;
  rv = nghttp2_session_upgrade_internal(session, settings_payload, settings_payloadlen, stream_user_data);
  if (rv != 0) {
    return rv;
  }
  stream = nghttp2_session_get_stream(session, 1);
  ((void)(sizeof(((stream) ? 1 : 0))), __c_stmt_expr({ if (stream) { } else __assert_fail("stream", __FILE__, 8332, __PRETTY_FUNCTION__); }));
  if (head_request) {
    stream->http_flags |= 256U;
  }
  return 0;
}

c_fn int nghttp2_session_get_stream_local_close(nghttp2_session * session, int32_t stream_id) {
  nghttp2_stream * stream;
  stream = nghttp2_session_get_stream(session, stream_id);
  if (!stream) {
    return -1;
  }
  return (stream->shut_flags & 2U) != 0;
}

c_fn int nghttp2_session_get_stream_remote_close(nghttp2_session * session, int32_t stream_id) {
  nghttp2_stream * stream;
  stream = nghttp2_session_get_stream(session, stream_id);
  if (!stream) {
    return -1;
  }
  return (stream->shut_flags & 1U) != 0;
}

c_fn int nghttp2_session_consume(nghttp2_session * session, int32_t stream_id, size_t size) {
  int rv;
  nghttp2_stream * stream;
  if (stream_id == 0) {
    return NGHTTP2_ERR_INVALID_ARGUMENT;
  }
  if (!(session->opt_flags & 1U)) {
    return NGHTTP2_ERR_INVALID_STATE;
  }
  rv = session_update_connection_consumed_size(session, size);
  if (nghttp2_is_fatal(rv)) {
    return rv;
  }
  stream = nghttp2_session_get_stream(session, stream_id);
  if (!stream) {
    return 0;
  }
  rv = session_update_stream_consumed_size(session, stream, size);
  if (nghttp2_is_fatal(rv)) {
    return rv;
  }
  return 0;
}

c_fn int nghttp2_session_consume_connection(nghttp2_session * session, size_t size) {
  int rv;
  if (!(session->opt_flags & 1U)) {
    return NGHTTP2_ERR_INVALID_STATE;
  }
  rv = session_update_connection_consumed_size(session, size);
  if (nghttp2_is_fatal(rv)) {
    return rv;
  }
  return 0;
}

c_fn int nghttp2_session_consume_stream(nghttp2_session * session, int32_t stream_id, size_t size) {
  int rv;
  nghttp2_stream * stream;
  if (stream_id == 0) {
    return NGHTTP2_ERR_INVALID_ARGUMENT;
  }
  if (!(session->opt_flags & 1U)) {
    return NGHTTP2_ERR_INVALID_STATE;
  }
  stream = nghttp2_session_get_stream(session, stream_id);
  if (!stream) {
    return 0;
  }
  rv = session_update_stream_consumed_size(session, stream, size);
  if (nghttp2_is_fatal(rv)) {
    return rv;
  }
  return 0;
}

c_fn int nghttp2_session_set_next_stream_id(nghttp2_session * session, int32_t next_stream_id) {
  if (next_stream_id <= 0 || session->next_stream_id > (uint32_t)next_stream_id) {
    return NGHTTP2_ERR_INVALID_ARGUMENT;
  }
  if (session->server) {
    if (next_stream_id % 2) {
      return NGHTTP2_ERR_INVALID_ARGUMENT;
    }
  } else
    if (next_stream_id % 2 == 0) {
      return NGHTTP2_ERR_INVALID_ARGUMENT;
    }
  session->next_stream_id = (uint32_t)next_stream_id;
  return 0;
}

c_fn uint32_t nghttp2_session_get_next_stream_id(nghttp2_session * session)
  requires readable(session, 0) && field_init(session, lean("nghttp2_session"), lean("next_stream_id"));
  modifies nothing;
  ensures field_eq(session, lean("nghttp2_session"), lean("next_stream_id"), lean(Machine.Val.int .u32 ret.toBitVec));
{
  return session->next_stream_id;
}

c_fn int32_t nghttp2_session_get_last_proc_stream_id(nghttp2_session * session)
  requires readable(session, 0) && field_init(session, lean("nghttp2_session"), lean("last_proc_stream_id"));
  modifies nothing;
  ensures field_eq(session, lean("nghttp2_session"), lean("last_proc_stream_id"), lean(Machine.Val.int .i32 ret.toBitVec));
{
  return session->last_proc_stream_id;
}

c_fn nghttp2_stream * nghttp2_session_find_stream(nghttp2_session * session, int32_t stream_id) {
  if (stream_id == 0) {
    return &nghttp2_stream_root;
  }
  return nghttp2_session_get_stream_raw(session, stream_id);
}

c_fn nghttp2_stream * nghttp2_session_get_root_stream(nghttp2_session * session)
  requires true;
  modifies nothing;
  ensures ret != NULL &&
          field_init_post(ret, lean("nghttp2_stream"), lean("flags")) &&
          field_init_post(ret, lean("nghttp2_stream"), lean("shut_flags")) &&
          field_init_post(ret, lean("nghttp2_stream"), lean("state"));
{
  (void)session;
  return &nghttp2_stream_root;
}

c_fn int nghttp2_session_check_server_session(nghttp2_session * session)
  requires readable(session, 0) && field_init(session, lean("nghttp2_session"), lean("server"));
  modifies nothing;
  ensures lean(0 ≤ ret.toInt ∧ ret.toInt ≤ 255);
{
  return session->server;
}

c_fn int nghttp2_session_change_stream_priority(nghttp2_session * session, int32_t stream_id, const nghttp2_priority_spec * pri_spec)
  requires true;
  modifies nothing;
  ensures ret == 0;
{
  (void)session;
  (void)stream_id;
  (void)pri_spec;
  return 0;
}

c_fn int nghttp2_session_create_idle_stream(nghttp2_session * session, int32_t stream_id, const nghttp2_priority_spec * pri_spec)
  requires true;
  modifies nothing;
  ensures ret == 0;
{
  (void)session;
  (void)stream_id;
  (void)pri_spec;
  return 0;
}

c_fn size_t nghttp2_session_get_hd_inflate_dynamic_table_size(nghttp2_session * session) {
  return nghttp2_hd_inflate_get_dynamic_table_size(&session->hd_inflater);
}

c_fn size_t nghttp2_session_get_hd_deflate_dynamic_table_size(nghttp2_session * session) {
  return nghttp2_hd_deflate_get_dynamic_table_size(&session->hd_deflater);
}

c_fn void nghttp2_session_set_user_data(nghttp2_session * session, void * user_data) {
  session->user_data = user_data;
}

c_fn int nghttp2_session_change_extpri_stream_priority(nghttp2_session * session, int32_t stream_id, const nghttp2_extpri * extpri_in, int ignore_client_signal) {
  nghttp2_stream * stream;
  nghttp2_extpri extpri = *extpri_in;
  if (!session->server) {
    return NGHTTP2_ERR_INVALID_STATE;
  }
  if (session->pending_no_rfc7540_priorities != 1) {
    return 0;
  }
  if (stream_id == 0) {
    return NGHTTP2_ERR_INVALID_ARGUMENT;
  }
  stream = nghttp2_session_get_stream_raw(session, stream_id);
  if (!stream) {
    return NGHTTP2_ERR_INVALID_ARGUMENT;
  }
  if (extpri.urgency > 7) {
    extpri.urgency = 7;
  }
  if (ignore_client_signal) {
    stream->flags |= 32U;
  }
  return session_update_stream_priority(session, stream, nghttp2_extpri_to_uint8(&extpri));
}

c_fn int nghttp2_session_get_extpri_stream_priority(nghttp2_session * session, nghttp2_extpri * extpri, int32_t stream_id) {
  nghttp2_stream * stream;
  if (!session->server) {
    return NGHTTP2_ERR_INVALID_STATE;
  }
  if (session->pending_no_rfc7540_priorities != 1) {
    return 0;
  }
  if (stream_id == 0) {
    return NGHTTP2_ERR_INVALID_ARGUMENT;
  }
  stream = nghttp2_session_get_stream_raw(session, stream_id);
  if (!stream) {
    return NGHTTP2_ERR_INVALID_ARGUMENT;
  }
  nghttp2_extpri_from_uint8(extpri, stream->extpri);
  return 0;
}

c_tu_end sessionTU

end Nghttp2.Lib.Session
