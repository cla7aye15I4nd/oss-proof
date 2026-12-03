import C99.DSL
import Nghttp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp2.Lib.Submit

open C99

c_spec_lib C99.Spec

c_tu_begin submitTU "lib/nghttp2_submit.c"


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

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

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

c_proto int nghttp2_submit_shutdown_notice(nghttp2_session * session);

c_proto ssize_t nghttp2_pack_settings_payload(uint8_t * buf, size_t buflen, const nghttp2_settings_entry * iv, size_t niv);

c_proto nghttp2_ssize nghttp2_pack_settings_payload2(uint8_t * buf, size_t buflen, const nghttp2_settings_entry * iv, size_t niv);

c_proto int32_t nghttp2_submit_request(nghttp2_session * session, const nghttp2_priority_spec * pri_spec, const nghttp2_nv * nva, size_t nvlen, const nghttp2_data_provider * data_prd, void * stream_user_data);

c_proto int32_t nghttp2_submit_request2(nghttp2_session * session, const nghttp2_priority_spec * pri_spec, const nghttp2_nv * nva, size_t nvlen, const nghttp2_data_provider2 * data_prd, void * stream_user_data);

c_proto int nghttp2_submit_response(nghttp2_session * session, int32_t stream_id, const nghttp2_nv * nva, size_t nvlen, const nghttp2_data_provider * data_prd);

c_proto int nghttp2_submit_response2(nghttp2_session * session, int32_t stream_id, const nghttp2_nv * nva, size_t nvlen, const nghttp2_data_provider2 * data_prd);

c_proto int nghttp2_submit_trailer(nghttp2_session * session, int32_t stream_id, const nghttp2_nv * nva, size_t nvlen);

c_proto int32_t nghttp2_submit_headers(nghttp2_session * session, uint8_t flags, int32_t stream_id, const nghttp2_priority_spec * pri_spec, const nghttp2_nv * nva, size_t nvlen, void * stream_user_data);

c_proto int nghttp2_submit_data(nghttp2_session * session, uint8_t flags, int32_t stream_id, const nghttp2_data_provider * data_prd);

c_proto int nghttp2_submit_data2(nghttp2_session * session, uint8_t flags, int32_t stream_id, const nghttp2_data_provider2 * data_prd);

c_proto int nghttp2_submit_priority(nghttp2_session * session, uint8_t flags, int32_t stream_id, const nghttp2_priority_spec * pri_spec);

c_proto int nghttp2_submit_rst_stream(nghttp2_session * session, uint8_t flags, int32_t stream_id, uint32_t error_code);

c_proto int nghttp2_submit_settings(nghttp2_session * session, uint8_t flags, const nghttp2_settings_entry * iv, size_t niv);

c_proto int32_t nghttp2_submit_push_promise(nghttp2_session * session, uint8_t flags, int32_t stream_id, const nghttp2_nv * nva, size_t nvlen, void * promised_stream_user_data);

c_proto int nghttp2_submit_ping(nghttp2_session * session, uint8_t flags, const uint8_t * opaque_data);

c_proto int nghttp2_submit_goaway(nghttp2_session * session, uint8_t flags, int32_t last_stream_id, uint32_t error_code, const uint8_t * opaque_data, size_t opaque_data_len);

c_proto int nghttp2_submit_window_update(nghttp2_session * session, uint8_t flags, int32_t stream_id, int32_t window_size_increment);

c_proto int nghttp2_session_set_local_window_size(nghttp2_session * session, uint8_t flags, int32_t stream_id, int32_t window_size);

c_proto int nghttp2_submit_extension(nghttp2_session * session, uint8_t type, uint8_t flags, int32_t stream_id, void * payload);

c_typedef struct {
  uint8_t * origin;
  size_t origin_len;
  uint8_t * field_value;
  size_t field_value_len;
} nghttp2_ext_altsvc;

c_proto int nghttp2_submit_altsvc(nghttp2_session * session, uint8_t flags, int32_t stream_id, const uint8_t * origin, size_t origin_len, const uint8_t * field_value, size_t field_value_len);

c_typedef struct {
  uint8_t * origin;
  size_t origin_len;
} nghttp2_origin_entry;

c_typedef struct {
  size_t nov;
  nghttp2_origin_entry * ov;
} nghttp2_ext_origin;

c_proto int nghttp2_submit_origin(nghttp2_session * session, uint8_t flags, const nghttp2_origin_entry * ov, size_t nov);

c_typedef struct {
  int32_t stream_id;
  uint8_t * field_value;
  size_t field_value_len;
} nghttp2_ext_priority_update;

c_proto int nghttp2_submit_priority_update(nghttp2_session * session, uint8_t flags, int32_t stream_id, const uint8_t * field_value, size_t field_value_len);

c_fwd struct nghttp2_hd_deflater;

c_typedef struct nghttp2_hd_deflater nghttp2_hd_deflater;

c_fwd struct nghttp2_hd_inflater;

c_typedef struct nghttp2_hd_inflater nghttp2_hd_inflater;

c_fwd struct nghttp2_stream;

c_typedef struct nghttp2_stream nghttp2_stream;

c_typedef struct {
  uint16_t fstate;
  uint8_t flags;
} nghttp2_hd_huff_decode_context;

c_fn static inline size_t nghttp2_huff_estimate_decode_length(size_t len) {
  return len * 8 / 5;
}

c_typedef int (*nghttp2_less)(const void *, const void *);

c_proto void * nghttp2_mem_malloc(nghttp2_mem * mem, size_t size);

c_proto void nghttp2_mem_free(nghttp2_mem * mem, void * ptr);

c_typedef struct {
  uint8_t * begin;
  uint8_t * end;
  uint8_t * pos;
  uint8_t * last;
  uint8_t * mark;
} nghttp2_buf;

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

c_typedef union {
  nghttp2_ext_altsvc altsvc;
  nghttp2_ext_origin origin;
  nghttp2_ext_priority_update priority_update;
} nghttp2_ext_frame_payload;

c_proto size_t nghttp2_frame_pack_settings_payload(uint8_t * buf, const nghttp2_settings_entry * iv, size_t niv);

c_proto void nghttp2_frame_headers_init(nghttp2_headers * frame, uint8_t flags, int32_t stream_id, nghttp2_headers_category cat, const nghttp2_priority_spec * pri_spec, nghttp2_nv * nva, size_t nvlen);

c_proto void nghttp2_frame_headers_free(nghttp2_headers * frame, nghttp2_mem * mem);

c_proto void nghttp2_frame_push_promise_init(nghttp2_push_promise * frame, uint8_t flags, int32_t stream_id, int32_t promised_stream_id, nghttp2_nv * nva, size_t nvlen);

c_proto void nghttp2_frame_push_promise_free(nghttp2_push_promise * frame, nghttp2_mem * mem);

c_proto void nghttp2_frame_extension_init(nghttp2_extension * frame, uint8_t type, uint8_t flags, int32_t stream_id, void * payload);

c_proto void nghttp2_frame_extension_free(nghttp2_extension * frame);

c_proto void nghttp2_frame_altsvc_init(nghttp2_extension * frame, int32_t stream_id, uint8_t * origin, size_t origin_len, uint8_t * field_value, size_t field_value_len);

c_proto void nghttp2_frame_altsvc_free(nghttp2_extension * frame, nghttp2_mem * mem);

c_proto void nghttp2_frame_origin_init(nghttp2_extension * frame, nghttp2_origin_entry * ov, size_t nov);

c_proto void nghttp2_frame_origin_free(nghttp2_extension * frame, nghttp2_mem * mem);

c_proto void nghttp2_frame_priority_update_init(nghttp2_extension * frame, int32_t stream_id, uint8_t * field_value, size_t field_value_len);

c_proto void nghttp2_frame_priority_update_free(nghttp2_extension * frame, nghttp2_mem * mem);

c_proto void nghttp2_frame_data_init(nghttp2_data * frame, uint8_t flags, int32_t stream_id);

c_proto void nghttp2_frame_data_free(nghttp2_data * frame);

c_proto int nghttp2_nv_array_copy(nghttp2_nv * * nva_ptr, const nghttp2_nv * nva, size_t nvlen, nghttp2_mem * mem);

c_proto void nghttp2_nv_array_del(nghttp2_nv * nva, nghttp2_mem * mem);

c_proto int nghttp2_iv_check(const nghttp2_settings_entry * iv, size_t niv);

c_struct nghttp2_data_provider_wrap {
  int version;
  union {
    nghttp2_data_provider v1;
    nghttp2_data_provider2 v2;
  } data_prd;
};

c_typedef struct nghttp2_data_provider_wrap nghttp2_data_provider_wrap;

c_proto nghttp2_data_provider_wrap * nghttp2_data_provider_wrap_v1(nghttp2_data_provider_wrap * dpw, const nghttp2_data_provider * data_prd);

c_proto nghttp2_data_provider_wrap * nghttp2_data_provider_wrap_v2(nghttp2_data_provider_wrap * dpw, const nghttp2_data_provider2 * data_prd);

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

c_typedef struct {
  nghttp2_outbound_item * head;
  nghttp2_outbound_item * tail;
  size_t n;
} nghttp2_outbound_queue;

c_proto int nghttp2_submit_data_shared(nghttp2_session * session, uint8_t flags, int32_t stream_id, const nghttp2_data_provider_wrap * dpw);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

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

c_proto int nghttp2_session_is_my_stream_id(nghttp2_session * session, int32_t stream_id);

c_proto int nghttp2_session_add_item(nghttp2_session * session, nghttp2_outbound_item * item);

c_proto int nghttp2_session_add_rst_stream_continue(nghttp2_session * session, int32_t stream_id, uint32_t error_code, int continue_without_stream);

c_proto int nghttp2_session_add_ping(nghttp2_session * session, uint8_t flags, const uint8_t * opaque_data);

c_proto int nghttp2_session_add_goaway(nghttp2_session * session, int32_t last_stream_id, uint32_t error_code, const uint8_t * opaque_data, size_t opaque_data_len, uint8_t aux_flags);

c_proto int nghttp2_session_add_window_update(nghttp2_session * session, uint8_t flags, int32_t stream_id, int32_t window_size_increment);

c_proto int nghttp2_session_add_settings(nghttp2_session * session, uint8_t flags, const nghttp2_settings_entry * iv, size_t niv);

c_proto nghttp2_stream * nghttp2_session_get_stream(nghttp2_session * session, int32_t stream_id);

c_proto int nghttp2_session_update_recv_connection_window_size(nghttp2_session * session, size_t delta_size);

c_proto int nghttp2_session_update_recv_stream_window_size(nghttp2_session * session, nghttp2_stream * stream, size_t delta_size, int send_window_update);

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

c_global extern const uint8_t nghttp2_downcase_tbl[];

c_fn static inline uint8_t nghttp2_downcase_byte(uint8_t c) {
  return nghttp2_downcase_tbl[c];
}

c_proto int nghttp2_adjust_local_window_size(int32_t * local_window_size_ptr, int32_t * recv_window_size_ptr, int32_t * recv_reduction_ptr, int32_t * delta_ptr);

c_proto int nghttp2_increase_local_window_size(int32_t * local_window_size_ptr, int32_t * recv_window_size_ptr, int32_t * recv_reduction_ptr, int32_t * delta_ptr);

c_proto uint8_t * nghttp2_cpymem(uint8_t * dest, const void * src, size_t len);

c_fn static int32_t submit_headers_shared(nghttp2_session * session, uint8_t flags, int32_t stream_id, nghttp2_nv * nva_copy, size_t nvlen, const nghttp2_data_provider_wrap * dpw, void * stream_user_data) {
  int rv;
  uint8_t flags_copy;
  nghttp2_outbound_item * item = ((void *)0);
  nghttp2_frame * frame = ((void *)0);
  nghttp2_headers_category hcat;
  nghttp2_mem * mem;
  mem = &session->mem;
  item = nghttp2_mem_malloc(mem, (sizeof(nghttp2_outbound_item)));
  if (item == ((void *)0)) {
    rv = NGHTTP2_ERR_NOMEM;
    goto fail;
  }
  nghttp2_outbound_item_init(item);
  if (dpw != ((void *)0) && nghttp2_data_provider_wrap_contains_read_callback(dpw)) {
    item->aux_data.headers.dpw = *dpw;
  }
  item->aux_data.headers.stream_user_data = stream_user_data;
  flags_copy = (uint8_t)((flags & (NGHTTP2_FLAG_END_STREAM | NGHTTP2_FLAG_PRIORITY)) | NGHTTP2_FLAG_END_HEADERS);
  if (stream_id == -1) {
    if (session->next_stream_id > (2147483647)) {
      rv = NGHTTP2_ERR_STREAM_ID_NOT_AVAILABLE;
      goto fail;
    }
    stream_id = (int32_t)session->next_stream_id;
    session->next_stream_id += 2;
    hcat = NGHTTP2_HCAT_REQUEST;
  } else {
    hcat = NGHTTP2_HCAT_HEADERS;
  }
  frame = &item->frame;
  nghttp2_frame_headers_init(&frame->headers, flags_copy, stream_id, hcat, ((void *)0), nva_copy, nvlen);
  rv = nghttp2_session_add_item(session, item);
  if (rv != 0) {
    nghttp2_frame_headers_free(&frame->headers, mem);
    goto fail2;
  }
  if (hcat == NGHTTP2_HCAT_REQUEST) {
    return stream_id;
  }
  return 0;
  fail:
  nghttp2_nv_array_del(nva_copy, mem);
  fail2:
  nghttp2_mem_free(mem, item);
  return rv;
}

c_fn static int32_t submit_headers_shared_nva(nghttp2_session * session, uint8_t flags, int32_t stream_id, const nghttp2_nv * nva, size_t nvlen, const nghttp2_data_provider_wrap * dpw, void * stream_user_data) {
  int rv;
  nghttp2_nv * nva_copy;
  nghttp2_mem * mem;
  mem = &session->mem;
  rv = nghttp2_nv_array_copy(&nva_copy, nva, nvlen, mem);
  if (rv < 0) {
    return rv;
  }
  return submit_headers_shared(session, flags, stream_id, nva_copy, nvlen, dpw, stream_user_data);
}

c_fn int nghttp2_submit_trailer(nghttp2_session * session, int32_t stream_id, const nghttp2_nv * nva, size_t nvlen) {
  if (stream_id <= 0) {
    return NGHTTP2_ERR_INVALID_ARGUMENT;
  }
  return (int)submit_headers_shared_nva(session, NGHTTP2_FLAG_END_STREAM, stream_id, nva, nvlen, ((void *)0), ((void *)0));
}

c_fn int32_t nghttp2_submit_headers(nghttp2_session * session, uint8_t flags, int32_t stream_id, const nghttp2_priority_spec * pri_spec, const nghttp2_nv * nva, size_t nvlen, void * stream_user_data) {
  (void)pri_spec;
  if (stream_id == -1) {
    if (session->server) {
      return NGHTTP2_ERR_PROTO;
    }
  } else
    if (stream_id <= 0) {
      return NGHTTP2_ERR_INVALID_ARGUMENT;
    }
  flags &= NGHTTP2_FLAG_END_STREAM;
  return submit_headers_shared_nva(session, flags, stream_id, nva, nvlen, ((void *)0), stream_user_data);
}

c_fn int nghttp2_submit_ping(nghttp2_session * session, uint8_t flags, const uint8_t * opaque_data) {
  flags &= NGHTTP2_FLAG_ACK;
  return nghttp2_session_add_ping(session, flags, opaque_data);
}

c_fn int nghttp2_submit_priority(nghttp2_session * session, uint8_t flags, int32_t stream_id, const nghttp2_priority_spec * pri_spec)
  requires true;
  modifies nothing;
  ensures ret == 0;
{
  (void)session;
  (void)flags;
  (void)stream_id;
  (void)pri_spec;
  return 0;
}

c_fn int nghttp2_submit_rst_stream(nghttp2_session * session, uint8_t flags, int32_t stream_id, uint32_t error_code) {
  (void)flags;
  if (stream_id == 0) {
    return NGHTTP2_ERR_INVALID_ARGUMENT;
  }
  return nghttp2_session_add_rst_stream_continue(session, stream_id, error_code, 0);
}

c_fn int nghttp2_submit_goaway(nghttp2_session * session, uint8_t flags, int32_t last_stream_id, uint32_t error_code, const uint8_t * opaque_data, size_t opaque_data_len) {
  (void)flags;
  if (session->goaway_flags & 1U) {
    return 0;
  }
  return nghttp2_session_add_goaway(session, last_stream_id, error_code, opaque_data, opaque_data_len, NGHTTP2_GOAWAY_AUX_NONE);
}

c_fn int nghttp2_submit_shutdown_notice(nghttp2_session * session) {
  if (!session->server) {
    return NGHTTP2_ERR_INVALID_STATE;
  }
  if (session->goaway_flags) {
    return 0;
  }
  return nghttp2_session_add_goaway(session, (1U << 31) - 1, NGHTTP2_NO_ERROR, ((void *)0), 0, NGHTTP2_GOAWAY_AUX_SHUTDOWN_NOTICE);
}

c_fn int nghttp2_submit_settings(nghttp2_session * session, uint8_t flags, const nghttp2_settings_entry * iv, size_t niv) {
  (void)flags;
  return nghttp2_session_add_settings(session, NGHTTP2_FLAG_NONE, iv, niv);
}

c_fn int32_t nghttp2_submit_push_promise(nghttp2_session * session, uint8_t flags, int32_t stream_id, const nghttp2_nv * nva, size_t nvlen, void * promised_stream_user_data) {
  nghttp2_outbound_item * item;
  nghttp2_frame * frame;
  nghttp2_nv * nva_copy;
  uint8_t flags_copy;
  int32_t promised_stream_id;
  int rv;
  nghttp2_mem * mem;
  (void)flags;
  mem = &session->mem;
  if (stream_id <= 0 || nghttp2_session_is_my_stream_id(session, stream_id)) {
    return NGHTTP2_ERR_INVALID_ARGUMENT;
  }
  if (!session->server) {
    return NGHTTP2_ERR_PROTO;
  }
  if (session->next_stream_id > (2147483647)) {
    return NGHTTP2_ERR_STREAM_ID_NOT_AVAILABLE;
  }
  item = nghttp2_mem_malloc(mem, (sizeof(nghttp2_outbound_item)));
  if (item == ((void *)0)) {
    return NGHTTP2_ERR_NOMEM;
  }
  nghttp2_outbound_item_init(item);
  item->aux_data.headers.stream_user_data = promised_stream_user_data;
  frame = &item->frame;
  rv = nghttp2_nv_array_copy(&nva_copy, nva, nvlen, mem);
  if (rv < 0) {
    nghttp2_mem_free(mem, item);
    return rv;
  }
  flags_copy = NGHTTP2_FLAG_END_HEADERS;
  promised_stream_id = (int32_t)session->next_stream_id;
  session->next_stream_id += 2;
  nghttp2_frame_push_promise_init(&frame->push_promise, flags_copy, stream_id, promised_stream_id, nva_copy, nvlen);
  rv = nghttp2_session_add_item(session, item);
  if (rv != 0) {
    nghttp2_frame_push_promise_free(&frame->push_promise, mem);
    nghttp2_mem_free(mem, item);
    return rv;
  }
  return promised_stream_id;
}

c_fn int nghttp2_submit_window_update(nghttp2_session * session, uint8_t flags, int32_t stream_id, int32_t window_size_increment) {
  int rv;
  nghttp2_stream * stream = 0;
  int increase;
  (void)flags;
  if (window_size_increment == 0) {
    return 0;
  }
  increase = window_size_increment > 0;
  if (stream_id == 0) {
    rv = nghttp2_adjust_local_window_size(&session->local_window_size, &session->recv_window_size, &session->recv_reduction, &window_size_increment);
    if (rv != 0) {
      return rv;
    }
  } else {
    stream = nghttp2_session_get_stream(session, stream_id);
    if (!stream) {
      return 0;
    }
    rv = nghttp2_adjust_local_window_size(&stream->local_window_size, &stream->recv_window_size, &stream->recv_reduction, &window_size_increment);
    if (rv != 0) {
      return rv;
    }
  }
  if (window_size_increment > 0) {
    if (stream_id == 0) {
      session->consumed_size = nghttp2_max_int32(0, session->consumed_size - window_size_increment);
    } else {
      stream->consumed_size = nghttp2_max_int32(0, stream->consumed_size - window_size_increment);
    }
    return nghttp2_session_add_window_update(session, 0, stream_id, window_size_increment);
  }
  if (!increase) {
    return 0;
  }
  if (stream_id == 0) {
    return nghttp2_session_update_recv_connection_window_size(session, 0);
  }
  return nghttp2_session_update_recv_stream_window_size(session, stream, 0, 1);
}

c_fn int nghttp2_session_set_local_window_size(nghttp2_session * session, uint8_t flags, int32_t stream_id, int32_t window_size) {
  int32_t window_size_increment;
  nghttp2_stream * stream;
  int rv;
  (void)flags;
  if (window_size < 0) {
    return NGHTTP2_ERR_INVALID_ARGUMENT;
  }
  if (stream_id == 0) {
    window_size_increment = window_size - session->local_window_size;
    if (window_size_increment == 0) {
      return 0;
    }
    if (window_size_increment < 0) {
      return nghttp2_adjust_local_window_size(&session->local_window_size, &session->recv_window_size, &session->recv_reduction, &window_size_increment);
    }
    rv = nghttp2_increase_local_window_size(&session->local_window_size, &session->recv_window_size, &session->recv_reduction, &window_size_increment);
    if (rv != 0) {
      return rv;
    }
    if (window_size_increment > 0) {
      return nghttp2_session_add_window_update(session, 0, stream_id, window_size_increment);
    }
    return nghttp2_session_update_recv_connection_window_size(session, 0);
  } else {
    stream = nghttp2_session_get_stream(session, stream_id);
    if (stream == ((void *)0)) {
      return 0;
    }
    if ((int64_t)window_size - (int64_t)stream->local_window_size > ((int32_t)((1U << 31) - 1))) {
      return NGHTTP2_ERR_FLOW_CONTROL;
    }
    window_size_increment = window_size - stream->local_window_size;
    if (window_size_increment == 0) {
      return 0;
    }
    if (window_size_increment < 0) {
      return nghttp2_adjust_local_window_size(&stream->local_window_size, &stream->recv_window_size, &stream->recv_reduction, &window_size_increment);
    }
    rv = nghttp2_increase_local_window_size(&stream->local_window_size, &stream->recv_window_size, &stream->recv_reduction, &window_size_increment);
    if (rv != 0) {
      return rv;
    }
    if (window_size_increment > 0) {
      return nghttp2_session_add_window_update(session, 0, stream_id, window_size_increment);
    }
    return nghttp2_session_update_recv_stream_window_size(session, stream, 0, 1);
  }
}

c_fn int nghttp2_submit_altsvc(nghttp2_session * session, uint8_t flags, int32_t stream_id, const uint8_t * origin, size_t origin_len, const uint8_t * field_value, size_t field_value_len) {
  nghttp2_mem * mem;
  uint8_t * buf;
  uint8_t * p;
  uint8_t * origin_copy;
  uint8_t * field_value_copy;
  nghttp2_outbound_item * item;
  nghttp2_frame * frame;
  nghttp2_ext_altsvc * altsvc;
  int rv;
  (void)flags;
  mem = &session->mem;
  if (!session->server) {
    return NGHTTP2_ERR_INVALID_STATE;
  }
  if (origin_len > 16384 - 2 || field_value_len > 16384 - 2 - origin_len) {
    return NGHTTP2_ERR_INVALID_ARGUMENT;
  }
  if (stream_id == 0) {
    if (origin_len == 0) {
      return NGHTTP2_ERR_INVALID_ARGUMENT;
    }
  } else
    if (origin_len != 0) {
      return NGHTTP2_ERR_INVALID_ARGUMENT;
    }
  buf = nghttp2_mem_malloc(mem, origin_len + field_value_len + 2);
  if (buf == ((void *)0)) {
    return NGHTTP2_ERR_NOMEM;
  }
  p = buf;
  origin_copy = p;
  if (origin_len) {
    p = nghttp2_cpymem(p, origin, origin_len);
  }
  *p++ = '\x00';
  field_value_copy = p;
  if (field_value_len) {
    p = nghttp2_cpymem(p, field_value, field_value_len);
  }
  *p++ = '\x00';
  item = nghttp2_mem_malloc(mem, (sizeof(nghttp2_outbound_item)));
  if (item == ((void *)0)) {
    rv = NGHTTP2_ERR_NOMEM;
    goto fail_item_malloc;
  }
  nghttp2_outbound_item_init(item);
  item->aux_data.ext.builtin = 1;
  altsvc = &item->ext_frame_payload.altsvc;
  frame = &item->frame;
  frame->ext.payload = altsvc;
  nghttp2_frame_altsvc_init(&frame->ext, stream_id, origin_copy, origin_len, field_value_copy, field_value_len);
  rv = nghttp2_session_add_item(session, item);
  if (rv != 0) {
    nghttp2_frame_altsvc_free(&frame->ext, mem);
    nghttp2_mem_free(mem, item);
    return rv;
  }
  return 0;
  fail_item_malloc:
  nghttp2_mem_free(mem, buf);
  return rv;
}

c_fn int nghttp2_submit_origin(nghttp2_session * session, uint8_t flags, const nghttp2_origin_entry * ov, size_t nov) {
  nghttp2_mem * mem;
  uint8_t * p;
  nghttp2_outbound_item * item;
  nghttp2_frame * frame;
  nghttp2_ext_origin * origin;
  nghttp2_origin_entry * ov_copy;
  size_t len = 0;
  size_t i;
  int rv;
  (void)flags;
  mem = &session->mem;
  if (!session->server) {
    return NGHTTP2_ERR_INVALID_STATE;
  }
  if (nov) {
    if (nov > 16384 / 2) {
      return NGHTTP2_ERR_INVALID_ARGUMENT;
    }
    for (i = 0; i < nov; ++i) {
      if (ov[i].origin_len > 16384 - 2 * nov - len) {
        return NGHTTP2_ERR_INVALID_ARGUMENT;
      }
      len += ov[i].origin_len;
    }
    ov_copy = nghttp2_mem_malloc(mem, nov * (sizeof(nghttp2_origin_entry)) + len + nov);
    if (ov_copy == ((void *)0)) {
      return NGHTTP2_ERR_NOMEM;
    }
    p = (uint8_t *)ov_copy + nov * (sizeof(nghttp2_origin_entry));
    for (i = 0; i < nov; ++i) {
      ov_copy[i].origin = p;
      ov_copy[i].origin_len = ov[i].origin_len;
      p = nghttp2_cpymem(p, ov[i].origin, ov[i].origin_len);
      *p++ = '\x00';
    }
    ((void)(sizeof((((size_t)(p - (uint8_t *)ov_copy) == nov * (sizeof(nghttp2_origin_entry)) + len + nov) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - (uint8_t *)ov_copy) == nov * (sizeof(nghttp2_origin_entry)) + len + nov) { } else __assert_fail("(size_t)(p - (uint8_t *)ov_copy) == nov * sizeof(nghttp2_origin_entry) + len + nov", __FILE__, 570, __PRETTY_FUNCTION__); }));
  } else {
    ov_copy = ((void *)0);
  }
  item = nghttp2_mem_malloc(mem, (sizeof(nghttp2_outbound_item)));
  if (item == ((void *)0)) {
    rv = NGHTTP2_ERR_NOMEM;
    goto fail_item_malloc;
  }
  nghttp2_outbound_item_init(item);
  item->aux_data.ext.builtin = 1;
  origin = &item->ext_frame_payload.origin;
  frame = &item->frame;
  frame->ext.payload = origin;
  nghttp2_frame_origin_init(&frame->ext, ov_copy, nov);
  rv = nghttp2_session_add_item(session, item);
  if (rv != 0) {
    nghttp2_frame_origin_free(&frame->ext, mem);
    nghttp2_mem_free(mem, item);
    return rv;
  }
  return 0;
  fail_item_malloc:
  nghttp2_mem_free(mem, ov_copy);
  return rv;
}

c_fn int nghttp2_submit_priority_update(nghttp2_session * session, uint8_t flags, int32_t stream_id, const uint8_t * field_value, size_t field_value_len) {
  nghttp2_mem * mem;
  uint8_t * buf;
  uint8_t * p;
  nghttp2_outbound_item * item;
  nghttp2_frame * frame;
  nghttp2_ext_priority_update * priority_update;
  int rv;
  (void)flags;
  mem = &session->mem;
  if (session->server) {
    return NGHTTP2_ERR_INVALID_STATE;
  }
  if (session->remote_settings.no_rfc7540_priorities == 0) {
    return 0;
  }
  if (stream_id == 0 || field_value_len > 16384 - 4) {
    return NGHTTP2_ERR_INVALID_ARGUMENT;
  }
  if (field_value_len) {
    buf = nghttp2_mem_malloc(mem, field_value_len + 1);
    if (buf == ((void *)0)) {
      return NGHTTP2_ERR_NOMEM;
    }
    p = nghttp2_cpymem(buf, field_value, field_value_len);
    *p = '\x00';
  } else {
    buf = ((void *)0);
  }
  item = nghttp2_mem_malloc(mem, (sizeof(nghttp2_outbound_item)));
  if (item == ((void *)0)) {
    rv = NGHTTP2_ERR_NOMEM;
    goto fail_item_malloc;
  }
  nghttp2_outbound_item_init(item);
  item->aux_data.ext.builtin = 1;
  priority_update = &item->ext_frame_payload.priority_update;
  frame = &item->frame;
  frame->ext.payload = priority_update;
  nghttp2_frame_priority_update_init(&frame->ext, stream_id, buf, field_value_len);
  rv = nghttp2_session_add_item(session, item);
  if (rv != 0) {
    nghttp2_frame_priority_update_free(&frame->ext, mem);
    nghttp2_mem_free(mem, item);
    return rv;
  }
  return 0;
  fail_item_malloc:
  nghttp2_mem_free(mem, buf);
  return rv;
}

c_fn static uint8_t set_request_flags(const nghttp2_data_provider_wrap * dpw) {
  uint8_t flags = NGHTTP2_FLAG_NONE;
  if (dpw == ((void *)0) || !nghttp2_data_provider_wrap_contains_read_callback(dpw)) {
    flags |= NGHTTP2_FLAG_END_STREAM;
  }
  return flags;
}

c_fn static int32_t submit_request_shared(nghttp2_session * session, const nghttp2_nv * nva, size_t nvlen, const nghttp2_data_provider_wrap * dpw, void * stream_user_data) {
  uint8_t flags;
  if (session->server) {
    return NGHTTP2_ERR_PROTO;
  }
  flags = set_request_flags(dpw);
  return submit_headers_shared_nva(session, flags, -1, nva, nvlen, dpw, stream_user_data);
}

c_fn int32_t nghttp2_submit_request(nghttp2_session * session, const nghttp2_priority_spec * pri_spec, const nghttp2_nv * nva, size_t nvlen, const nghttp2_data_provider * data_prd, void * stream_user_data) {
  nghttp2_data_provider_wrap dpw;
  (void)pri_spec;
  return submit_request_shared(session, nva, nvlen, nghttp2_data_provider_wrap_v1(&dpw, data_prd), stream_user_data);
}

c_fn int32_t nghttp2_submit_request2(nghttp2_session * session, const nghttp2_priority_spec * pri_spec, const nghttp2_nv * nva, size_t nvlen, const nghttp2_data_provider2 * data_prd, void * stream_user_data) {
  nghttp2_data_provider_wrap dpw;
  (void)pri_spec;
  return submit_request_shared(session, nva, nvlen, nghttp2_data_provider_wrap_v2(&dpw, data_prd), stream_user_data);
}

c_fn static uint8_t set_response_flags(const nghttp2_data_provider_wrap * dpw) {
  uint8_t flags = NGHTTP2_FLAG_NONE;
  if (dpw == ((void *)0) || !nghttp2_data_provider_wrap_contains_read_callback(dpw)) {
    flags |= NGHTTP2_FLAG_END_STREAM;
  }
  return flags;
}

c_fn static int submit_response_shared(nghttp2_session * session, int32_t stream_id, const nghttp2_nv * nva, size_t nvlen, const nghttp2_data_provider_wrap * dpw) {
  uint8_t flags;
  if (stream_id <= 0) {
    return NGHTTP2_ERR_INVALID_ARGUMENT;
  }
  if (!session->server) {
    return NGHTTP2_ERR_PROTO;
  }
  flags = set_response_flags(dpw);
  return submit_headers_shared_nva(session, flags, stream_id, nva, nvlen, dpw, ((void *)0));
}

c_fn int nghttp2_submit_response(nghttp2_session * session, int32_t stream_id, const nghttp2_nv * nva, size_t nvlen, const nghttp2_data_provider * data_prd) {
  nghttp2_data_provider_wrap dpw;
  return submit_response_shared(session, stream_id, nva, nvlen, nghttp2_data_provider_wrap_v1(&dpw, data_prd));
}

c_fn int nghttp2_submit_response2(nghttp2_session * session, int32_t stream_id, const nghttp2_nv * nva, size_t nvlen, const nghttp2_data_provider2 * data_prd) {
  nghttp2_data_provider_wrap dpw;
  return submit_response_shared(session, stream_id, nva, nvlen, nghttp2_data_provider_wrap_v2(&dpw, data_prd));
}

c_fn int nghttp2_submit_data_shared(nghttp2_session * session, uint8_t flags, int32_t stream_id, const nghttp2_data_provider_wrap * dpw) {
  int rv;
  nghttp2_outbound_item * item;
  nghttp2_frame * frame;
  uint8_t nflags = flags & NGHTTP2_FLAG_END_STREAM;
  nghttp2_mem * mem;
  mem = &session->mem;
  if (stream_id == 0) {
    return NGHTTP2_ERR_INVALID_ARGUMENT;
  }
  item = nghttp2_mem_malloc(mem, (sizeof(nghttp2_outbound_item)));
  if (item == ((void *)0)) {
    return NGHTTP2_ERR_NOMEM;
  }
  nghttp2_outbound_item_init(item);
  frame = &item->frame;
  item->aux_data.data = (nghttp2_data_aux_data){ *dpw, nflags, 0, 0 };
  nghttp2_frame_data_init(&frame->data, NGHTTP2_FLAG_NONE, stream_id);
  rv = nghttp2_session_add_item(session, item);
  if (rv != 0) {
    nghttp2_frame_data_free(&frame->data);
    nghttp2_mem_free(mem, item);
    return rv;
  }
  return 0;
}

c_fn int nghttp2_submit_data(nghttp2_session * session, uint8_t flags, int32_t stream_id, const nghttp2_data_provider * data_prd) {
  nghttp2_data_provider_wrap dpw;
  ((void)(sizeof(((data_prd) ? 1 : 0))), __c_stmt_expr({ if (data_prd) { } else __assert_fail("data_prd", __FILE__, 820, __PRETTY_FUNCTION__); }));
  return nghttp2_submit_data_shared(session, flags, stream_id, nghttp2_data_provider_wrap_v1(&dpw, data_prd));
}

c_fn int nghttp2_submit_data2(nghttp2_session * session, uint8_t flags, int32_t stream_id, const nghttp2_data_provider2 * data_prd) {
  nghttp2_data_provider_wrap dpw;
  ((void)(sizeof(((data_prd) ? 1 : 0))), __c_stmt_expr({ if (data_prd) { } else __assert_fail("data_prd", __FILE__, 831, __PRETTY_FUNCTION__); }));
  return nghttp2_submit_data_shared(session, flags, stream_id, nghttp2_data_provider_wrap_v2(&dpw, data_prd));
}

c_fn ssize_t nghttp2_pack_settings_payload(uint8_t * buf, size_t buflen, const nghttp2_settings_entry * iv, size_t niv) {
  return (ssize_t)nghttp2_pack_settings_payload2(buf, buflen, iv, niv);
}

c_fn nghttp2_ssize nghttp2_pack_settings_payload2(uint8_t * buf, size_t buflen, const nghttp2_settings_entry * iv, size_t niv) {
  if (!nghttp2_iv_check(iv, niv)) {
    return NGHTTP2_ERR_INVALID_ARGUMENT;
  }
  if (buflen < (niv * 6)) {
    return NGHTTP2_ERR_INSUFF_BUFSIZE;
  }
  return (nghttp2_ssize)nghttp2_frame_pack_settings_payload(buf, iv, niv);
}

c_fn int nghttp2_submit_extension(nghttp2_session * session, uint8_t type, uint8_t flags, int32_t stream_id, void * payload) {
  int rv;
  nghttp2_outbound_item * item;
  nghttp2_frame * frame;
  nghttp2_mem * mem;
  mem = &session->mem;
  if (type <= NGHTTP2_CONTINUATION) {
    return NGHTTP2_ERR_INVALID_ARGUMENT;
  }
  if (!session->callbacks.pack_extension_callback2 && !session->callbacks.pack_extension_callback) {
    return NGHTTP2_ERR_INVALID_STATE;
  }
  item = nghttp2_mem_malloc(mem, (sizeof(nghttp2_outbound_item)));
  if (item == ((void *)0)) {
    return NGHTTP2_ERR_NOMEM;
  }
  nghttp2_outbound_item_init(item);
  frame = &item->frame;
  nghttp2_frame_extension_init(&frame->ext, type, flags, stream_id, payload);
  rv = nghttp2_session_add_item(session, item);
  if (rv != 0) {
    nghttp2_frame_extension_free(&frame->ext);
    nghttp2_mem_free(mem, item);
    return rv;
  }
  return 0;
}

c_tu_end submitTU

end Nghttp2.Lib.Submit
