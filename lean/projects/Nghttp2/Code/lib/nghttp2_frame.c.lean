import C99.DSL
import Nghttp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp2.Lib.Frame

open C99

c_spec_lib C99.Spec
c_spec_pred struct_cell [tags, owned, m] := Nghttp2.Spec.StructCell
c_spec_pred field_init [tags, m] := Nghttp2.Spec.FieldInit
c_spec_pred field_eq [tags, m'] := Nghttp2.Spec.FieldEq
c_spec_pred readable [m] := C99.Spec.Readable

c_tu_begin frameTU "lib/nghttp2_frame.c"


c_typedef unsigned long size_t;

c_typedef signed char __int8_t;

c_typedef unsigned char __uint8_t;

c_typedef short __int16_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int8_t int8_t;

c_typedef __int16_t int16_t;

c_typedef __int32_t int32_t;

c_typedef __int64_t int64_t;

c_typedef int (*__compar_fn_t)(const void *, const void *);

c_pp "extern void qsort(void *, size_t, size_t, __compar_fn_t) __attribute__((nonnull(1, 4)));"
c_proto extern void qsort(void * __base, size_t __nmemb, size_t __size, __compar_fn_t __compar);

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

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

c_fwd struct nghttp2_rcbuf;

c_typedef struct nghttp2_rcbuf nghttp2_rcbuf;

c_enum { NGHTTP2_NV_FLAG_NONE = 0, NGHTTP2_NV_FLAG_NO_INDEX = 1, NGHTTP2_NV_FLAG_NO_COPY_NAME = 2, NGHTTP2_NV_FLAG_NO_COPY_VALUE = 4 };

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
  NGHTTP2_SETTINGS_HEADER_TABLE_SIZE = 1,
  NGHTTP2_SETTINGS_ENABLE_PUSH = 2,
  NGHTTP2_SETTINGS_MAX_CONCURRENT_STREAMS = 3,
  NGHTTP2_SETTINGS_INITIAL_WINDOW_SIZE = 4,
  NGHTTP2_SETTINGS_MAX_FRAME_SIZE = 5,
  NGHTTP2_SETTINGS_MAX_HEADER_LIST_SIZE = 6,
  NGHTTP2_SETTINGS_ENABLE_CONNECT_PROTOCOL = 8,
  NGHTTP2_SETTINGS_NO_RFC7540_PRIORITIES = 9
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

c_proto void nghttp2_priority_spec_init(nghttp2_priority_spec * pri_spec, int32_t stream_id, int32_t weight, int exclusive);

c_proto void nghttp2_priority_spec_default_init(nghttp2_priority_spec * pri_spec);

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

c_proto int nghttp2_nv_compare_name(const nghttp2_nv * lhs, const nghttp2_nv * rhs);

c_fwd struct nghttp2_hd_deflater;

c_typedef struct nghttp2_hd_deflater nghttp2_hd_deflater;

c_fn static inline size_t nghttp2_huff_estimate_decode_length(size_t len) {
  return len * 8 / 5;
}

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

c_proto int nghttp2_bufs_add(nghttp2_bufs * bufs, const void * data, size_t len);

c_proto size_t nghttp2_bufs_len(nghttp2_bufs * bufs);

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

c_proto int nghttp2_hd_deflate_hd_bufs(nghttp2_hd_deflater * deflater, nghttp2_bufs * bufs, const nghttp2_nv * nva, size_t nvlen);

c_proto void nghttp2_frame_pack_frame_hd(uint8_t * buf, const nghttp2_frame_hd * hd);

c_proto void nghttp2_frame_unpack_frame_hd(nghttp2_frame_hd * hd, const uint8_t * buf);

c_proto void nghttp2_frame_hd_init(nghttp2_frame_hd * hd, size_t length, uint8_t type, uint8_t flags, int32_t stream_id);

c_proto size_t nghttp2_frame_priority_len(uint8_t flags);

c_proto void nghttp2_frame_pack_priority_spec(uint8_t * buf, const nghttp2_priority_spec * pri_spec);

c_proto void nghttp2_frame_unpack_priority_spec(nghttp2_priority_spec * pri_spec, const uint8_t * payload);

c_proto size_t nghttp2_frame_headers_payload_nv_offset(nghttp2_headers * frame);

c_proto int nghttp2_frame_pack_headers(nghttp2_bufs * bufs, nghttp2_headers * frame, nghttp2_hd_deflater * deflater);

c_proto void nghttp2_frame_unpack_headers_payload(nghttp2_headers * frame, const uint8_t * payload);

c_proto void nghttp2_frame_pack_priority(nghttp2_bufs * bufs, nghttp2_priority * frame);

c_proto void nghttp2_frame_unpack_priority_payload(nghttp2_priority * frame, const uint8_t * payload);

c_proto void nghttp2_frame_pack_rst_stream(nghttp2_bufs * bufs, nghttp2_rst_stream * frame);

c_proto void nghttp2_frame_unpack_rst_stream_payload(nghttp2_rst_stream * frame, const uint8_t * payload);

c_proto int nghttp2_frame_pack_settings(nghttp2_bufs * bufs, nghttp2_settings * frame);

c_proto size_t nghttp2_frame_pack_settings_payload(uint8_t * buf, const nghttp2_settings_entry * iv, size_t niv);

c_proto void nghttp2_frame_unpack_settings_entry(nghttp2_settings_entry * iv, const uint8_t * payload);

c_proto void nghttp2_frame_unpack_settings_payload(nghttp2_settings * frame, nghttp2_settings_entry * iv, size_t niv);

c_proto int nghttp2_frame_unpack_settings_payload2(nghttp2_settings_entry * * iv_ptr, size_t * niv_ptr, const uint8_t * payload, size_t payloadlen, nghttp2_mem * mem);

c_proto int nghttp2_frame_pack_push_promise(nghttp2_bufs * bufs, nghttp2_push_promise * frame, nghttp2_hd_deflater * deflater);

c_proto void nghttp2_frame_unpack_push_promise_payload(nghttp2_push_promise * frame, const uint8_t * payload);

c_proto void nghttp2_frame_pack_ping(nghttp2_bufs * bufs, nghttp2_ping * frame);

c_proto void nghttp2_frame_unpack_ping_payload(nghttp2_ping * frame, const uint8_t * payload);

c_proto int nghttp2_frame_pack_goaway(nghttp2_bufs * bufs, nghttp2_goaway * frame);

c_proto void nghttp2_frame_unpack_goaway_payload(nghttp2_goaway * frame, const uint8_t * payload, uint8_t * var_gift_payload, size_t var_gift_payloadlen);

c_proto int nghttp2_frame_unpack_goaway_payload2(nghttp2_goaway * frame, const uint8_t * payload, size_t payloadlen, nghttp2_mem * mem);

c_proto void nghttp2_frame_pack_window_update(nghttp2_bufs * bufs, nghttp2_window_update * frame);

c_proto void nghttp2_frame_unpack_window_update_payload(nghttp2_window_update * frame, const uint8_t * payload);

c_proto void nghttp2_frame_pack_altsvc(nghttp2_bufs * bufs, nghttp2_extension * ext);

c_proto void nghttp2_frame_unpack_altsvc_payload(nghttp2_extension * frame, size_t origin_len, uint8_t * payload, size_t payloadlen);

c_proto int nghttp2_frame_unpack_altsvc_payload2(nghttp2_extension * frame, const uint8_t * payload, size_t payloadlen, nghttp2_mem * mem);

c_proto int nghttp2_frame_pack_origin(nghttp2_bufs * bufs, nghttp2_extension * ext);

c_proto int nghttp2_frame_unpack_origin_payload(nghttp2_extension * frame, const uint8_t * payload, size_t payloadlen, nghttp2_mem * mem);

c_proto void nghttp2_frame_pack_priority_update(nghttp2_bufs * bufs, nghttp2_extension * ext);

c_proto void nghttp2_frame_unpack_priority_update_payload(nghttp2_extension * frame, uint8_t * payload, size_t payloadlen);

c_proto void nghttp2_frame_headers_init(nghttp2_headers * frame, uint8_t flags, int32_t stream_id, nghttp2_headers_category cat, const nghttp2_priority_spec * pri_spec, nghttp2_nv * nva, size_t nvlen);

c_proto void nghttp2_frame_headers_free(nghttp2_headers * frame, nghttp2_mem * mem);

c_proto void nghttp2_frame_priority_init(nghttp2_priority * frame, int32_t stream_id, const nghttp2_priority_spec * pri_spec);

c_proto void nghttp2_frame_priority_free(nghttp2_priority * frame);

c_proto void nghttp2_frame_rst_stream_init(nghttp2_rst_stream * frame, int32_t stream_id, uint32_t error_code);

c_proto void nghttp2_frame_rst_stream_free(nghttp2_rst_stream * frame);

c_proto void nghttp2_frame_push_promise_init(nghttp2_push_promise * frame, uint8_t flags, int32_t stream_id, int32_t promised_stream_id, nghttp2_nv * nva, size_t nvlen);

c_proto void nghttp2_frame_push_promise_free(nghttp2_push_promise * frame, nghttp2_mem * mem);

c_proto void nghttp2_frame_settings_init(nghttp2_settings * frame, uint8_t flags, nghttp2_settings_entry * iv, size_t niv);

c_proto void nghttp2_frame_settings_free(nghttp2_settings * frame, nghttp2_mem * mem);

c_proto void nghttp2_frame_ping_init(nghttp2_ping * frame, uint8_t flags, const uint8_t * opque_data);

c_proto void nghttp2_frame_ping_free(nghttp2_ping * frame);

c_proto void nghttp2_frame_goaway_init(nghttp2_goaway * frame, int32_t last_stream_id, uint32_t error_code, uint8_t * opaque_data, size_t opaque_data_len);

c_proto void nghttp2_frame_goaway_free(nghttp2_goaway * frame, nghttp2_mem * mem);

c_proto void nghttp2_frame_window_update_init(nghttp2_window_update * frame, uint8_t flags, int32_t stream_id, int32_t window_size_increment);

c_proto void nghttp2_frame_window_update_free(nghttp2_window_update * frame);

c_proto void nghttp2_frame_extension_init(nghttp2_extension * frame, uint8_t type, uint8_t flags, int32_t stream_id, void * payload);

c_proto void nghttp2_frame_extension_free(nghttp2_extension * frame);

c_proto void nghttp2_frame_altsvc_init(nghttp2_extension * frame, int32_t stream_id, uint8_t * origin, size_t origin_len, uint8_t * field_value, size_t field_value_len);

c_proto void nghttp2_frame_altsvc_free(nghttp2_extension * frame, nghttp2_mem * mem);

c_proto void nghttp2_frame_origin_init(nghttp2_extension * frame, nghttp2_origin_entry * ov, size_t nov);

c_proto void nghttp2_frame_origin_free(nghttp2_extension * frame, nghttp2_mem * mem);

c_proto void nghttp2_frame_priority_update_init(nghttp2_extension * frame, int32_t stream_id, uint8_t * field_value, size_t field_value_len);

c_proto void nghttp2_frame_priority_update_free(nghttp2_extension * frame, nghttp2_mem * mem);

c_proto size_t nghttp2_frame_trail_padlen(nghttp2_frame * frame, size_t padlen);

c_proto void nghttp2_frame_data_init(nghttp2_data * frame, uint8_t flags, int32_t stream_id);

c_proto void nghttp2_frame_data_free(nghttp2_data * frame);

c_proto nghttp2_settings_entry * nghttp2_frame_iv_copy(const nghttp2_settings_entry * iv, size_t niv, nghttp2_mem * mem);

c_proto void nghttp2_nv_array_sort(nghttp2_nv * nva, size_t nvlen);

c_proto int nghttp2_nv_array_copy(nghttp2_nv * * nva_ptr, const nghttp2_nv * nva, size_t nvlen, nghttp2_mem * mem);

c_proto int nghttp2_nv_equal(const nghttp2_nv * a, const nghttp2_nv * b);

c_proto void nghttp2_nv_array_del(nghttp2_nv * nva, nghttp2_mem * mem);

c_proto int nghttp2_iv_check(const nghttp2_settings_entry * iv, size_t niv);

c_proto void nghttp2_frame_add_pad(nghttp2_bufs * bufs, nghttp2_frame_hd * hd, size_t padlen, int framehd_only);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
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

c_proto void nghttp2_put_uint16be(uint8_t * buf, uint16_t n);

c_proto void nghttp2_put_uint32be(uint8_t * buf, uint32_t n);

c_proto uint16_t nghttp2_get_uint16(const uint8_t * data);

c_proto uint32_t nghttp2_get_uint32(const uint8_t * data);

c_proto void nghttp2_downcase(uint8_t * s, size_t len);

c_global extern const uint8_t nghttp2_downcase_tbl[];

c_fn static inline uint8_t nghttp2_downcase_byte(uint8_t c) {
  return nghttp2_downcase_tbl[c];
}

c_proto uint8_t * nghttp2_cpymem(uint8_t * dest, const void * src, size_t len);

c_fn void nghttp2_frame_pack_frame_hd(uint8_t * buf, const nghttp2_frame_hd * hd) {
  nghttp2_put_uint32be(&buf[0], (uint32_t)(hd->length << 8));
  buf[3] = hd->type;
  buf[4] = hd->flags;
  nghttp2_put_uint32be(&buf[5], (uint32_t)hd->stream_id);
}

c_fn void nghttp2_frame_unpack_frame_hd(nghttp2_frame_hd * hd, const uint8_t * buf) {
  *hd = (nghttp2_frame_hd){ nghttp2_get_uint32(&buf[0]) >> 8, nghttp2_get_uint32(&buf[5]) & ((1U << 31) - 1), buf[3], buf[4], 0 };
}

c_fn void nghttp2_frame_hd_init(nghttp2_frame_hd * hd, size_t length, uint8_t type, uint8_t flags, int32_t stream_id) {
  *hd = (nghttp2_frame_hd){ length, stream_id, type, flags, 0 };
}

c_fn void nghttp2_frame_headers_init(nghttp2_headers * frame, uint8_t flags, int32_t stream_id, nghttp2_headers_category cat, const nghttp2_priority_spec * pri_spec, nghttp2_nv * nva, size_t nvlen) {
  nghttp2_frame_hd_init(&frame->hd, 0, NGHTTP2_HEADERS, flags, stream_id);
  frame->padlen = 0;
  frame->nva = nva;
  frame->nvlen = nvlen;
  frame->cat = cat;
  if (pri_spec) {
    frame->pri_spec = *pri_spec;
  } else {
    nghttp2_priority_spec_default_init(&frame->pri_spec);
  }
}

c_fn void nghttp2_frame_headers_free(nghttp2_headers * frame, nghttp2_mem * mem) {
  nghttp2_nv_array_del(frame->nva, mem);
}

c_fn void nghttp2_frame_priority_init(nghttp2_priority * frame, int32_t stream_id, const nghttp2_priority_spec * pri_spec) {
  nghttp2_frame_hd_init(&frame->hd, 5, NGHTTP2_PRIORITY, NGHTTP2_FLAG_NONE, stream_id);
  frame->pri_spec = *pri_spec;
}

c_fn void nghttp2_frame_priority_free(nghttp2_priority * frame)
  requires true;
  modifies nothing;
  ensures true;
{
  (void)frame;
}

c_fn void nghttp2_frame_rst_stream_init(nghttp2_rst_stream * frame, int32_t stream_id, uint32_t error_code) {
  nghttp2_frame_hd_init(&frame->hd, 4, NGHTTP2_RST_STREAM, NGHTTP2_FLAG_NONE, stream_id);
  frame->error_code = error_code;
}

c_fn void nghttp2_frame_rst_stream_free(nghttp2_rst_stream * frame)
  requires true;
  modifies nothing;
  ensures true;
{
  (void)frame;
}

c_fn void nghttp2_frame_settings_init(nghttp2_settings * frame, uint8_t flags, nghttp2_settings_entry * iv, size_t niv) {
  nghttp2_frame_hd_init(&frame->hd, niv * 6, NGHTTP2_SETTINGS, flags, 0);
  frame->niv = niv;
  frame->iv = iv;
}

c_fn void nghttp2_frame_settings_free(nghttp2_settings * frame, nghttp2_mem * mem) {
  nghttp2_mem_free(mem, frame->iv);
}

c_fn void nghttp2_frame_push_promise_init(nghttp2_push_promise * frame, uint8_t flags, int32_t stream_id, int32_t promised_stream_id, nghttp2_nv * nva, size_t nvlen) {
  nghttp2_frame_hd_init(&frame->hd, 0, NGHTTP2_PUSH_PROMISE, flags, stream_id);
  frame->padlen = 0;
  frame->nva = nva;
  frame->nvlen = nvlen;
  frame->promised_stream_id = promised_stream_id;
  frame->reserved = 0;
}

c_fn void nghttp2_frame_push_promise_free(nghttp2_push_promise * frame, nghttp2_mem * mem) {
  nghttp2_nv_array_del(frame->nva, mem);
}

c_fn void nghttp2_frame_ping_init(nghttp2_ping * frame, uint8_t flags, const uint8_t * opaque_data) {
  nghttp2_frame_hd_init(&frame->hd, 8, NGHTTP2_PING, flags, 0);
  if (opaque_data) {
    memcpy(frame->opaque_data, opaque_data, (sizeof((frame->opaque_data))));
  } else {
    memset(frame->opaque_data, 0, (sizeof((frame->opaque_data))));
  }
}

c_fn void nghttp2_frame_ping_free(nghttp2_ping * frame)
  requires true;
  modifies nothing;
  ensures true;
{
  (void)frame;
}

c_fn void nghttp2_frame_goaway_init(nghttp2_goaway * frame, int32_t last_stream_id, uint32_t error_code, uint8_t * opaque_data, size_t opaque_data_len) {
  nghttp2_frame_hd_init(&frame->hd, 8 + opaque_data_len, NGHTTP2_GOAWAY, NGHTTP2_FLAG_NONE, 0);
  frame->last_stream_id = last_stream_id;
  frame->error_code = error_code;
  frame->opaque_data = opaque_data;
  frame->opaque_data_len = opaque_data_len;
  frame->reserved = 0;
}

c_fn void nghttp2_frame_goaway_free(nghttp2_goaway * frame, nghttp2_mem * mem) {
  nghttp2_mem_free(mem, frame->opaque_data);
}

c_fn void nghttp2_frame_window_update_init(nghttp2_window_update * frame, uint8_t flags, int32_t stream_id, int32_t window_size_increment) {
  nghttp2_frame_hd_init(&frame->hd, 4, NGHTTP2_WINDOW_UPDATE, flags, stream_id);
  frame->window_size_increment = window_size_increment;
  frame->reserved = 0;
}

c_fn void nghttp2_frame_window_update_free(nghttp2_window_update * frame)
  requires true;
  modifies nothing;
  ensures true;
{
  (void)frame;
}

c_fn size_t nghttp2_frame_trail_padlen(nghttp2_frame * frame, size_t padlen)
  requires padlen == 0 || field_init(frame, lean("nghttp2_frame_hd"), lean("flags"));
  modifies nothing;
  ensures ret <= padlen;
{
  if (padlen == 0) {
    return 0;
  }
  return padlen - ((frame->hd.flags & NGHTTP2_FLAG_PADDED) > 0);
}

c_fn void nghttp2_frame_data_init(nghttp2_data * frame, uint8_t flags, int32_t stream_id) {
  nghttp2_frame_hd_init(&frame->hd, 0, NGHTTP2_DATA, flags, stream_id);
  frame->padlen = 0;
}

c_fn void nghttp2_frame_data_free(nghttp2_data * frame)
  requires true;
  modifies nothing;
  ensures true;
{
  (void)frame;
}

c_fn void nghttp2_frame_extension_init(nghttp2_extension * frame, uint8_t type, uint8_t flags, int32_t stream_id, void * payload) {
  nghttp2_frame_hd_init(&frame->hd, 0, type, flags, stream_id);
  frame->payload = payload;
}

c_fn void nghttp2_frame_extension_free(nghttp2_extension * frame)
  requires true;
  modifies nothing;
  ensures true;
{
  (void)frame;
}

c_fn void nghttp2_frame_altsvc_init(nghttp2_extension * frame, int32_t stream_id, uint8_t * origin, size_t origin_len, uint8_t * field_value, size_t field_value_len) {
  nghttp2_frame_hd_init(&frame->hd, 2 + origin_len + field_value_len, NGHTTP2_ALTSVC, NGHTTP2_FLAG_NONE, stream_id);
  *(nghttp2_ext_altsvc *)frame->payload = (nghttp2_ext_altsvc){ origin, origin_len, field_value, field_value_len };
}

c_fn void nghttp2_frame_altsvc_free(nghttp2_extension * frame, nghttp2_mem * mem) {
  nghttp2_ext_altsvc * altsvc;
  altsvc = frame->payload;
  if (altsvc == ((void *)0)) {
    return;
  }
  nghttp2_mem_free(mem, altsvc->origin);
}

c_fn void nghttp2_frame_origin_init(nghttp2_extension * frame, nghttp2_origin_entry * ov, size_t nov) {
  size_t payloadlen = 0;
  size_t i;
  for (i = 0; i < nov; ++i) {
    payloadlen += 2 + ov[i].origin_len;
  }
  nghttp2_frame_hd_init(&frame->hd, payloadlen, NGHTTP2_ORIGIN, NGHTTP2_FLAG_NONE, 0);
  *(nghttp2_ext_origin *)frame->payload = (nghttp2_ext_origin){ nov, ov };
}

c_fn void nghttp2_frame_origin_free(nghttp2_extension * frame, nghttp2_mem * mem) {
  nghttp2_ext_origin * origin;
  origin = frame->payload;
  if (origin == ((void *)0)) {
    return;
  }
  nghttp2_mem_free(mem, origin->ov);
}

c_fn void nghttp2_frame_priority_update_init(nghttp2_extension * frame, int32_t stream_id, uint8_t * field_value, size_t field_value_len) {
  nghttp2_frame_hd_init(&frame->hd, 4 + field_value_len, NGHTTP2_PRIORITY_UPDATE, NGHTTP2_FLAG_NONE, 0);
  *(nghttp2_ext_priority_update *)frame->payload = (nghttp2_ext_priority_update){ stream_id, field_value, field_value_len };
}

c_fn void nghttp2_frame_priority_update_free(nghttp2_extension * frame, nghttp2_mem * mem) {
  nghttp2_ext_priority_update * priority_update;
  priority_update = frame->payload;
  if (priority_update == ((void *)0)) {
    return;
  }
  nghttp2_mem_free(mem, priority_update->field_value);
}

c_fn size_t nghttp2_frame_priority_len(uint8_t flags)
  requires true;
  modifies nothing;
  ensures ret == 0 || ret == 5;
{
  if (flags & NGHTTP2_FLAG_PRIORITY) {
    return 5;
  }
  return 0;
}

c_fn size_t nghttp2_frame_headers_payload_nv_offset(nghttp2_headers * frame)
  requires field_init(frame, lean("nghttp2_frame_hd"), lean("flags"));
  modifies nothing;
  ensures ret == 0 || ret == 5;
{
  return nghttp2_frame_priority_len(frame->hd.flags);
}

c_fn static int frame_pack_headers_shared(nghttp2_bufs * bufs, nghttp2_frame_hd * frame_hd) {
  nghttp2_buf * buf;
  nghttp2_buf_chain * ci;
  nghttp2_buf_chain * ce;
  nghttp2_frame_hd hd;
  buf = &bufs->head->buf;
  hd = *frame_hd;
  hd.length = ((size_t)((buf)->last - (buf)->pos));
  do {
  } while (0);
  if (bufs->head != bufs->cur) {
    hd.flags = (uint8_t)(hd.flags & ~NGHTTP2_FLAG_END_HEADERS);
  }
  buf->pos -= 9;
  nghttp2_frame_pack_frame_hd(buf->pos, &hd);
  if (bufs->head != bufs->cur) {
    hd.type = NGHTTP2_CONTINUATION;
    hd.flags = NGHTTP2_FLAG_NONE;
    ce = bufs->cur;
    for (ci = bufs->head->next; ci != ce; ci = ci->next) {
      buf = &ci->buf;
      hd.length = ((size_t)((buf)->last - (buf)->pos));
      do {
      } while (0);
      buf->pos -= 9;
      nghttp2_frame_pack_frame_hd(buf->pos, &hd);
    }
    buf = &ci->buf;
    hd.length = ((size_t)((buf)->last - (buf)->pos));
    hd.flags = NGHTTP2_FLAG_END_HEADERS;
    do {
    } while (0);
    buf->pos -= 9;
    nghttp2_frame_pack_frame_hd(buf->pos, &hd);
  }
  return 0;
}

c_fn int nghttp2_frame_pack_headers(nghttp2_bufs * bufs, nghttp2_headers * frame, nghttp2_hd_deflater * deflater) {
  size_t nv_offset;
  int rv;
  nghttp2_buf * buf;
  ((void)(sizeof(((bufs->head == bufs->cur) ? 1 : 0))), __c_stmt_expr({ if (bufs->head == bufs->cur) { } else __assert_fail("bufs->head == bufs->cur", __FILE__, 368, __PRETTY_FUNCTION__); }));
  nv_offset = nghttp2_frame_headers_payload_nv_offset(frame);
  buf = &bufs->cur->buf;
  buf->pos += nv_offset;
  buf->last = buf->pos;
  rv = nghttp2_hd_deflate_hd_bufs(deflater, bufs, frame->nva, frame->nvlen);
  if (rv == NGHTTP2_ERR_BUFFER_ERROR) {
    rv = NGHTTP2_ERR_HEADER_COMP;
  }
  buf->pos -= nv_offset;
  if (rv != 0) {
    return rv;
  }
  if (frame->hd.flags & NGHTTP2_FLAG_PRIORITY) {
    nghttp2_frame_pack_priority_spec(buf->pos, &frame->pri_spec);
  }
  frame->padlen = 0;
  frame->hd.length = nghttp2_bufs_len(bufs);
  return frame_pack_headers_shared(bufs, &frame->hd);
}

c_fn void nghttp2_frame_pack_priority_spec(uint8_t * buf, const nghttp2_priority_spec * pri_spec) {
  nghttp2_put_uint32be(buf, (uint32_t)pri_spec->stream_id);
  if (pri_spec->exclusive) {
    buf[0] |= 128;
  }
  buf[4] = (uint8_t)(pri_spec->weight - 1);
}

c_fn void nghttp2_frame_unpack_priority_spec(nghttp2_priority_spec * pri_spec, const uint8_t * payload) {
  int32_t dep_stream_id;
  uint8_t exclusive;
  int32_t weight;
  dep_stream_id = nghttp2_get_uint32(payload) & ((1U << 31) - 1);
  exclusive = (payload[0] & 128) > 0;
  weight = payload[4] + 1;
  nghttp2_priority_spec_init(pri_spec, dep_stream_id, weight, exclusive);
}

c_fn void nghttp2_frame_unpack_headers_payload(nghttp2_headers * frame, const uint8_t * payload) {
  if (frame->hd.flags & NGHTTP2_FLAG_PRIORITY) {
    nghttp2_frame_unpack_priority_spec(&frame->pri_spec, payload);
  } else {
    nghttp2_priority_spec_default_init(&frame->pri_spec);
  }
  frame->nva = ((void *)0);
  frame->nvlen = 0;
}

c_fn void nghttp2_frame_pack_priority(nghttp2_bufs * bufs, nghttp2_priority * frame) {
  nghttp2_buf * buf;
  ((void)(sizeof(((bufs->head == bufs->cur) ? 1 : 0))), __c_stmt_expr({ if (bufs->head == bufs->cur) { } else __assert_fail("bufs->head == bufs->cur", __FILE__, 437, __PRETTY_FUNCTION__); }));
  buf = &bufs->head->buf;
  ((void)(sizeof(((((size_t)((buf)->end - (buf)->last)) >= 5) ? 1 : 0))), __c_stmt_expr({ if (((size_t)((buf)->end - (buf)->last)) >= 5) { } else __assert_fail("nghttp2_buf_avail(buf) >= NGHTTP2_PRIORITY_SPECLEN", __FILE__, 441, __PRETTY_FUNCTION__); }));
  buf->pos -= 9;
  nghttp2_frame_pack_frame_hd(buf->pos, &frame->hd);
  nghttp2_frame_pack_priority_spec(buf->last, &frame->pri_spec);
  buf->last += 5;
}

c_fn void nghttp2_frame_unpack_priority_payload(nghttp2_priority * frame, const uint8_t * payload) {
  nghttp2_frame_unpack_priority_spec(&frame->pri_spec, payload);
}

c_fn void nghttp2_frame_pack_rst_stream(nghttp2_bufs * bufs, nghttp2_rst_stream * frame) {
  nghttp2_buf * buf;
  ((void)(sizeof(((bufs->head == bufs->cur) ? 1 : 0))), __c_stmt_expr({ if (bufs->head == bufs->cur) { } else __assert_fail("bufs->head == bufs->cur", __FILE__, 461, __PRETTY_FUNCTION__); }));
  buf = &bufs->head->buf;
  ((void)(sizeof(((((size_t)((buf)->end - (buf)->last)) >= 4) ? 1 : 0))), __c_stmt_expr({ if (((size_t)((buf)->end - (buf)->last)) >= 4) { } else __assert_fail("nghttp2_buf_avail(buf) >= 4", __FILE__, 465, __PRETTY_FUNCTION__); }));
  buf->pos -= 9;
  nghttp2_frame_pack_frame_hd(buf->pos, &frame->hd);
  nghttp2_put_uint32be(buf->last, frame->error_code);
  buf->last += 4;
}

c_fn void nghttp2_frame_unpack_rst_stream_payload(nghttp2_rst_stream * frame, const uint8_t * payload) {
  frame->error_code = nghttp2_get_uint32(payload);
}

c_fn int nghttp2_frame_pack_settings(nghttp2_bufs * bufs, nghttp2_settings * frame) {
  nghttp2_buf * buf;
  ((void)(sizeof(((bufs->head == bufs->cur) ? 1 : 0))), __c_stmt_expr({ if (bufs->head == bufs->cur) { } else __assert_fail("bufs->head == bufs->cur", __FILE__, 483, __PRETTY_FUNCTION__); }));
  buf = &bufs->head->buf;
  if (((size_t)((buf)->end - (buf)->last)) < frame->hd.length) {
    return NGHTTP2_ERR_FRAME_SIZE_ERROR;
  }
  buf->pos -= 9;
  nghttp2_frame_pack_frame_hd(buf->pos, &frame->hd);
  buf->last += nghttp2_frame_pack_settings_payload(buf->last, frame->iv, frame->niv);
  return 0;
}

c_fn size_t nghttp2_frame_pack_settings_payload(uint8_t * buf, const nghttp2_settings_entry * iv, size_t niv) {
  size_t i;
  for (i = 0; i < niv; ++i, buf += 6) {
    nghttp2_put_uint16be(buf, (uint16_t)iv[i].settings_id);
    nghttp2_put_uint32be(buf + 2, iv[i].value);
  }
  return 6 * niv;
}

c_fn void nghttp2_frame_unpack_settings_payload(nghttp2_settings * frame, nghttp2_settings_entry * iv, size_t niv)
  requires struct_cell(frame, lean("nghttp2_settings"));
  modifies frame;
  ensures field_eq(frame, lean("nghttp2_settings"), lean("iv"), iv) &&
          field_eq(frame, lean("nghttp2_settings"), lean("niv"), lean(Machine.Val.int .u64 niv.toBitVec));
{
  frame->iv = iv;
  frame->niv = niv;
}

c_fn void nghttp2_frame_unpack_settings_entry(nghttp2_settings_entry * iv, const uint8_t * payload) {
  *iv = (nghttp2_settings_entry){ nghttp2_get_uint16(&payload[0]), nghttp2_get_uint32(&payload[2]) };
}

c_fn int nghttp2_frame_unpack_settings_payload2(nghttp2_settings_entry * * iv_ptr, size_t * niv_ptr, const uint8_t * payload, size_t payloadlen, nghttp2_mem * mem) {
  size_t i;
  *niv_ptr = payloadlen / 6;
  if (*niv_ptr == 0) {
    *iv_ptr = ((void *)0);
    return 0;
  }
  *iv_ptr = nghttp2_mem_malloc(mem, (*niv_ptr) * (sizeof(nghttp2_settings_entry)));
  if (*iv_ptr == ((void *)0)) {
    return NGHTTP2_ERR_NOMEM;
  }
  for (i = 0; i < *niv_ptr; ++i) {
    size_t off = i * 6;
    nghttp2_frame_unpack_settings_entry(&(*iv_ptr)[i], &payload[off]);
  }
  return 0;
}

c_fn int nghttp2_frame_pack_push_promise(nghttp2_bufs * bufs, nghttp2_push_promise * frame, nghttp2_hd_deflater * deflater) {
  size_t nv_offset = 4;
  int rv;
  nghttp2_buf * buf;
  ((void)(sizeof(((bufs->head == bufs->cur) ? 1 : 0))), __c_stmt_expr({ if (bufs->head == bufs->cur) { } else __assert_fail("bufs->head == bufs->cur", __FILE__, 564, __PRETTY_FUNCTION__); }));
  buf = &bufs->cur->buf;
  buf->pos += nv_offset;
  buf->last = buf->pos;
  rv = nghttp2_hd_deflate_hd_bufs(deflater, bufs, frame->nva, frame->nvlen);
  if (rv == NGHTTP2_ERR_BUFFER_ERROR) {
    rv = NGHTTP2_ERR_HEADER_COMP;
  }
  buf->pos -= nv_offset;
  if (rv != 0) {
    return rv;
  }
  nghttp2_put_uint32be(buf->pos, (uint32_t)frame->promised_stream_id);
  frame->padlen = 0;
  frame->hd.length = nghttp2_bufs_len(bufs);
  return frame_pack_headers_shared(bufs, &frame->hd);
}

c_fn void nghttp2_frame_unpack_push_promise_payload(nghttp2_push_promise * frame, const uint8_t * payload) {
  frame->promised_stream_id = nghttp2_get_uint32(payload) & ((1U << 31) - 1);
  frame->nva = ((void *)0);
  frame->nvlen = 0;
}

c_fn void nghttp2_frame_pack_ping(nghttp2_bufs * bufs, nghttp2_ping * frame) {
  nghttp2_buf * buf;
  ((void)(sizeof(((bufs->head == bufs->cur) ? 1 : 0))), __c_stmt_expr({ if (bufs->head == bufs->cur) { } else __assert_fail("bufs->head == bufs->cur", __FILE__, 603, __PRETTY_FUNCTION__); }));
  buf = &bufs->head->buf;
  ((void)(sizeof(((((size_t)((buf)->end - (buf)->last)) >= 8) ? 1 : 0))), __c_stmt_expr({ if (((size_t)((buf)->end - (buf)->last)) >= 8) { } else __assert_fail("nghttp2_buf_avail(buf) >= 8", __FILE__, 607, __PRETTY_FUNCTION__); }));
  buf->pos -= 9;
  nghttp2_frame_pack_frame_hd(buf->pos, &frame->hd);
  buf->last = nghttp2_cpymem(buf->last, frame->opaque_data, (sizeof((frame->opaque_data))));
}

c_fn void nghttp2_frame_unpack_ping_payload(nghttp2_ping * frame, const uint8_t * payload)
  requires struct_cell(frame, lean("nghttp2_ping")) &&
           readable(payload, 8) &&
           lean(∃ bf of bp op foff fty, frame = .ptr bf of ∧ payload = .ptr bp op ∧
             C99.fieldLayout? tags (.structTy "nghttp2_ping") "opaque_data" = some (foff, fty) ∧
             Machine.Libc.ptrDisjointOrEq bf (Int64.ofInt (of.toInt + foff)) bp op 8 = true);
  modifies frame;
  ensures lean(∃ bf of bp op foff fty bs, frame = .ptr bf of ∧ payload = .ptr bp op ∧
            C99.fieldLayout? tags (.structTy "nghttp2_ping") "opaque_data" = some (foff, fty) ∧
            m.readBytes bp op 8 = some bs ∧
            m'.readBytes bf (Int64.ofInt (of.toInt + foff)) 8 = some bs);
{
  memcpy(frame->opaque_data, payload, (sizeof((frame->opaque_data))));
}

c_fn int nghttp2_frame_pack_goaway(nghttp2_bufs * bufs, nghttp2_goaway * frame) {
  int rv;
  nghttp2_buf * buf;
  ((void)(sizeof(((bufs->head == bufs->cur) ? 1 : 0))), __c_stmt_expr({ if (bufs->head == bufs->cur) { } else __assert_fail("bufs->head == bufs->cur", __FILE__, 626, __PRETTY_FUNCTION__); }));
  buf = &bufs->head->buf;
  buf->pos -= 9;
  nghttp2_frame_pack_frame_hd(buf->pos, &frame->hd);
  nghttp2_put_uint32be(buf->last, (uint32_t)frame->last_stream_id);
  buf->last += 4;
  nghttp2_put_uint32be(buf->last, frame->error_code);
  buf->last += 4;
  rv = nghttp2_bufs_add(bufs, frame->opaque_data, frame->opaque_data_len);
  if (rv == NGHTTP2_ERR_BUFFER_ERROR) {
    return NGHTTP2_ERR_FRAME_SIZE_ERROR;
  }
  if (rv != 0) {
    return rv;
  }
  return 0;
}

c_fn void nghttp2_frame_unpack_goaway_payload(nghttp2_goaway * frame, const uint8_t * payload, uint8_t * var_gift_payload, size_t var_gift_payloadlen) {
  frame->last_stream_id = nghttp2_get_uint32(payload) & ((1U << 31) - 1);
  frame->error_code = nghttp2_get_uint32(payload + 4);
  frame->opaque_data = var_gift_payload;
  frame->opaque_data_len = var_gift_payloadlen;
}

c_fn int nghttp2_frame_unpack_goaway_payload2(nghttp2_goaway * frame, const uint8_t * payload, size_t payloadlen, nghttp2_mem * mem) {
  uint8_t * var_gift_payload;
  size_t var_gift_payloadlen;
  if (payloadlen > 8) {
    var_gift_payloadlen = payloadlen - 8;
  } else {
    var_gift_payloadlen = 0;
  }
  if (!var_gift_payloadlen) {
    var_gift_payload = ((void *)0);
  } else {
    var_gift_payload = nghttp2_mem_malloc(mem, var_gift_payloadlen);
    if (var_gift_payload == ((void *)0)) {
      return NGHTTP2_ERR_NOMEM;
    }
    memcpy(var_gift_payload, payload + 8, var_gift_payloadlen);
  }
  nghttp2_frame_unpack_goaway_payload(frame, payload, var_gift_payload, var_gift_payloadlen);
  return 0;
}

c_fn void nghttp2_frame_pack_window_update(nghttp2_bufs * bufs, nghttp2_window_update * frame) {
  nghttp2_buf * buf;
  ((void)(sizeof(((bufs->head == bufs->cur) ? 1 : 0))), __c_stmt_expr({ if (bufs->head == bufs->cur) { } else __assert_fail("bufs->head == bufs->cur", __FILE__, 698, __PRETTY_FUNCTION__); }));
  buf = &bufs->head->buf;
  ((void)(sizeof(((((size_t)((buf)->end - (buf)->last)) >= 4) ? 1 : 0))), __c_stmt_expr({ if (((size_t)((buf)->end - (buf)->last)) >= 4) { } else __assert_fail("nghttp2_buf_avail(buf) >= 4", __FILE__, 702, __PRETTY_FUNCTION__); }));
  buf->pos -= 9;
  nghttp2_frame_pack_frame_hd(buf->pos, &frame->hd);
  nghttp2_put_uint32be(buf->last, (uint32_t)frame->window_size_increment);
  buf->last += 4;
}

c_fn void nghttp2_frame_unpack_window_update_payload(nghttp2_window_update * frame, const uint8_t * payload) {
  frame->window_size_increment = nghttp2_get_uint32(payload) & ((1U << 31) - 1);
}

c_fn void nghttp2_frame_pack_altsvc(nghttp2_bufs * bufs, nghttp2_extension * frame) {
  int rv;
  nghttp2_buf * buf;
  nghttp2_ext_altsvc * altsvc;
  (void)rv;
  altsvc = frame->payload;
  buf = &bufs->head->buf;
  ((void)(sizeof(((((size_t)((buf)->end - (buf)->last)) >= 2 + altsvc->origin_len + altsvc->field_value_len) ? 1 : 0))), __c_stmt_expr({ if (((size_t)((buf)->end - (buf)->last)) >= 2 + altsvc->origin_len + altsvc->field_value_len) { } else __assert_fail("nghttp2_buf_avail(buf) >= 2 + altsvc->origin_len + altsvc->field_value_len", __FILE__, 731, __PRETTY_FUNCTION__); }));
  buf->pos -= 9;
  nghttp2_frame_pack_frame_hd(buf->pos, &frame->hd);
  nghttp2_put_uint16be(buf->last, (uint16_t)altsvc->origin_len);
  buf->last += 2;
  rv = nghttp2_bufs_add(bufs, altsvc->origin, altsvc->origin_len);
  ((void)(sizeof(((rv == 0) ? 1 : 0))), __c_stmt_expr({ if (rv == 0) { } else __assert_fail("rv == 0", __FILE__, 742, __PRETTY_FUNCTION__); }));
  rv = nghttp2_bufs_add(bufs, altsvc->field_value, altsvc->field_value_len);
  ((void)(sizeof(((rv == 0) ? 1 : 0))), __c_stmt_expr({ if (rv == 0) { } else __assert_fail("rv == 0", __FILE__, 746, __PRETTY_FUNCTION__); }));
}

c_fn void nghttp2_frame_unpack_altsvc_payload(nghttp2_extension * frame, size_t origin_len, uint8_t * payload, size_t payloadlen) {
  nghttp2_ext_altsvc * altsvc;
  uint8_t * p;
  altsvc = frame->payload;
  if (payloadlen == 0) {
    *altsvc = (nghttp2_ext_altsvc){ 0, 0, 0, 0 };
    return;
  }
  p = payload;
  altsvc->origin = p;
  p += origin_len;
  altsvc->origin_len = origin_len;
  altsvc->field_value = p;
  altsvc->field_value_len = (size_t)(payload + payloadlen - p);
}

c_fn int nghttp2_frame_unpack_altsvc_payload2(nghttp2_extension * frame, const uint8_t * payload, size_t payloadlen, nghttp2_mem * mem) {
  uint8_t * buf;
  size_t origin_len;
  if (payloadlen < 2) {
    return NGHTTP2_FRAME_SIZE_ERROR;
  }
  origin_len = nghttp2_get_uint16(payload);
  buf = nghttp2_mem_malloc(mem, payloadlen - 2);
  if (!buf) {
    return NGHTTP2_ERR_NOMEM;
  }
  nghttp2_cpymem(buf, payload + 2, payloadlen - 2);
  nghttp2_frame_unpack_altsvc_payload(frame, origin_len, buf, payloadlen - 2);
  return 0;
}

c_fn int nghttp2_frame_pack_origin(nghttp2_bufs * bufs, nghttp2_extension * frame) {
  nghttp2_buf * buf;
  nghttp2_ext_origin * origin;
  nghttp2_origin_entry * orig;
  size_t i;
  origin = frame->payload;
  buf = &bufs->head->buf;
  if (((size_t)((buf)->end - (buf)->last)) < frame->hd.length) {
    return NGHTTP2_ERR_FRAME_SIZE_ERROR;
  }
  buf->pos -= 9;
  nghttp2_frame_pack_frame_hd(buf->pos, &frame->hd);
  for (i = 0; i < origin->nov; ++i) {
    orig = &origin->ov[i];
    nghttp2_put_uint16be(buf->last, (uint16_t)orig->origin_len);
    buf->last += 2;
    buf->last = nghttp2_cpymem(buf->last, orig->origin, orig->origin_len);
  }
  ((void)(sizeof(((((size_t)((buf)->last - (buf)->pos)) == 9 + frame->hd.length) ? 1 : 0))), __c_stmt_expr({ if (((size_t)((buf)->last - (buf)->pos)) == 9 + frame->hd.length) { } else __assert_fail("nghttp2_buf_len(buf) == NGHTTP2_FRAME_HDLEN + frame->hd.length", __FILE__, 824, __PRETTY_FUNCTION__); }));
  return 0;
}

c_fn int nghttp2_frame_unpack_origin_payload(nghttp2_extension * frame, const uint8_t * payload, size_t payloadlen, nghttp2_mem * mem) {
  nghttp2_ext_origin * origin;
  const uint8_t * p;
  const uint8_t * end;
  uint8_t * dst;
  size_t originlen;
  nghttp2_origin_entry * ov;
  size_t nov = 0;
  size_t len = 0;
  origin = frame->payload;
  p = end = payload;
  if (payloadlen) {
    end += payloadlen;
  }
  for (; p != end; ) {
    if (end - p < 2) {
      return NGHTTP2_ERR_FRAME_SIZE_ERROR;
    }
    originlen = nghttp2_get_uint16(p);
    p += 2;
    if (originlen == 0) {
      continue;
    }
    if (originlen > (size_t)(end - p)) {
      return NGHTTP2_ERR_FRAME_SIZE_ERROR;
    }
    p += originlen;
    len += originlen + 1;
    ++nov;
  }
  if (nov == 0) {
    *origin = (nghttp2_ext_origin){ 0, 0 };
    return 0;
  }
  len += nov * (sizeof(nghttp2_origin_entry));
  ov = nghttp2_mem_malloc(mem, len);
  if (ov == ((void *)0)) {
    return NGHTTP2_ERR_NOMEM;
  }
  *origin = (nghttp2_ext_origin){ nov, ov };
  dst = (uint8_t *)ov + nov * (sizeof(nghttp2_origin_entry));
  p = payload;
  for (; p != end; ) {
    originlen = nghttp2_get_uint16(p);
    p += 2;
    if (originlen == 0) {
      continue;
    }
    *ov = (nghttp2_origin_entry){ dst, originlen };
    dst = nghttp2_cpymem(dst, p, originlen);
    *dst++ = '\x00';
    p += originlen;
    ++ov;
  }
  return 0;
}

c_fn void nghttp2_frame_pack_priority_update(nghttp2_bufs * bufs, nghttp2_extension * frame) {
  int rv;
  nghttp2_buf * buf;
  nghttp2_ext_priority_update * priority_update;
  (void)rv;
  priority_update = frame->payload;
  buf = &bufs->head->buf;
  ((void)(sizeof(((((size_t)((buf)->end - (buf)->last)) >= 4 + priority_update->field_value_len) ? 1 : 0))), __c_stmt_expr({ if (((size_t)((buf)->end - (buf)->last)) >= 4 + priority_update->field_value_len) { } else __assert_fail("nghttp2_buf_avail(buf) >= 4 + priority_update->field_value_len", __FILE__, 917, __PRETTY_FUNCTION__); }));
  buf->pos -= 9;
  nghttp2_frame_pack_frame_hd(buf->pos, &frame->hd);
  nghttp2_put_uint32be(buf->last, (uint32_t)priority_update->stream_id);
  buf->last += 4;
  rv = nghttp2_bufs_add(bufs, priority_update->field_value, priority_update->field_value_len);
  ((void)(sizeof(((rv == 0) ? 1 : 0))), __c_stmt_expr({ if (rv == 0) { } else __assert_fail("rv == 0", __FILE__, 929, __PRETTY_FUNCTION__); }));
}

c_fn void nghttp2_frame_unpack_priority_update_payload(nghttp2_extension * frame, uint8_t * payload, size_t payloadlen) {
  nghttp2_ext_priority_update * priority_update;
  ((void)(sizeof(((payloadlen >= 4) ? 1 : 0))), __c_stmt_expr({ if (payloadlen >= 4) { } else __assert_fail("payloadlen >= 4", __FILE__, 937, __PRETTY_FUNCTION__); }));
  priority_update = frame->payload;
  priority_update->stream_id = nghttp2_get_uint32(payload) & ((1U << 31) - 1);
  if (payloadlen > 4) {
    priority_update->field_value = payload + 4;
    priority_update->field_value_len = payloadlen - 4;
  } else {
    priority_update->field_value = ((void *)0);
    priority_update->field_value_len = 0;
  }
}

c_fn nghttp2_settings_entry * nghttp2_frame_iv_copy(const nghttp2_settings_entry * iv, size_t niv, nghttp2_mem * mem) {
  nghttp2_settings_entry * iv_copy;
  size_t len = niv * (sizeof(nghttp2_settings_entry));
  if (len == 0) {
    return ((void *)0);
  }
  iv_copy = nghttp2_mem_malloc(mem, len);
  if (iv_copy == ((void *)0)) {
    return ((void *)0);
  }
  memcpy(iv_copy, iv, len);
  return iv_copy;
}

c_fn int nghttp2_nv_equal(const nghttp2_nv * a, const nghttp2_nv * b) {
  if (a->namelen != b->namelen || a->valuelen != b->valuelen) {
    return 0;
  }
  if (a->name == ((void *)0) || b->name == ((void *)0)) {
    ((void)(sizeof(((a->namelen == 0) ? 1 : 0))), __c_stmt_expr({ if (a->namelen == 0) { } else __assert_fail("a->namelen == 0", __FILE__, 979, __PRETTY_FUNCTION__); }));
    ((void)(sizeof(((b->namelen == 0) ? 1 : 0))), __c_stmt_expr({ if (b->namelen == 0) { } else __assert_fail("b->namelen == 0", __FILE__, 980, __PRETTY_FUNCTION__); }));
  } else
    if (memcmp(a->name, b->name, a->namelen) != 0) {
      return 0;
    }
  if (a->value == ((void *)0) || b->value == ((void *)0)) {
    ((void)(sizeof(((a->valuelen == 0) ? 1 : 0))), __c_stmt_expr({ if (a->valuelen == 0) { } else __assert_fail("a->valuelen == 0", __FILE__, 986, __PRETTY_FUNCTION__); }));
    ((void)(sizeof(((b->valuelen == 0) ? 1 : 0))), __c_stmt_expr({ if (b->valuelen == 0) { } else __assert_fail("b->valuelen == 0", __FILE__, 987, __PRETTY_FUNCTION__); }));
  } else
    if (memcmp(a->value, b->value, a->valuelen) != 0) {
      return 0;
    }
  return 1;
}

c_fn void nghttp2_nv_array_del(nghttp2_nv * nva, nghttp2_mem * mem) {
  nghttp2_mem_free(mem, nva);
}

c_fn static int bytes_compar(const uint8_t * a, size_t alen, const uint8_t * b, size_t blen) {
  int rv;
  if (alen == blen) {
    return memcmp(a, b, alen);
  }
  if (alen < blen) {
    rv = memcmp(a, b, alen);
    if (rv == 0) {
      return -1;
    }
    return rv;
  }
  rv = memcmp(a, b, blen);
  if (rv == 0) {
    return 1;
  }
  return rv;
}

c_fn int nghttp2_nv_compare_name(const nghttp2_nv * lhs, const nghttp2_nv * rhs)
  requires lean(∃ ln rn : BitVec 64, ∃ lp rp : Machine.Val,
             C99.Spec.readField? tags m lhs "nghttp2_nv" "name" = some lp ∧
             C99.Spec.readField? tags m lhs "nghttp2_nv" "namelen" = some (.int .u64 ln) ∧
             C99.Spec.readField? tags m rhs "nghttp2_nv" "name" = some rp ∧
             C99.Spec.readField? tags m rhs "nghttp2_nv" "namelen" = some (.int .u64 rn) ∧
             C99.Spec.Readable m lp (min ln.toNat rn.toNat) ∧
             C99.Spec.Readable m rp (min ln.toNat rn.toNat));
  modifies nothing;
  ensures ret == -1 || ret == 0 || ret == 1;
{
  return bytes_compar(lhs->name, lhs->namelen, rhs->name, rhs->namelen);
}

c_fn static int nv_compar(const void * lhs, const void * rhs) {
  const nghttp2_nv * a = (const nghttp2_nv *)lhs;
  const nghttp2_nv * b = (const nghttp2_nv *)rhs;
  int rv;
  rv = bytes_compar(a->name, a->namelen, b->name, b->namelen);
  if (rv == 0) {
    return bytes_compar(a->value, a->valuelen, b->value, b->valuelen);
  }
  return rv;
}

c_fn void nghttp2_nv_array_sort(nghttp2_nv * nva, size_t nvlen) {
  qsort(nva, nvlen, (sizeof(nghttp2_nv)), nv_compar);
}

c_fn int nghttp2_nv_array_copy(nghttp2_nv * * nva_ptr, const nghttp2_nv * nva, size_t nvlen, nghttp2_mem * mem) {
  size_t i;
  uint8_t * data;
  size_t buflen;
  nghttp2_nv * p;
  if (nvlen == 0) {
    *nva_ptr = ((void *)0);
    return 0;
  }
  if ((sizeof(nghttp2_nv)) > (18446744073709551615UL) / nvlen) {
    return NGHTTP2_ERR_INVALID_ARGUMENT;
  }
  buflen = (sizeof(nghttp2_nv)) * nvlen;
  for (i = 0; i < nvlen; ++i) {
    if ((nva[i].flags & NGHTTP2_NV_FLAG_NO_COPY_NAME) == 0) {
      if (nva[i].namelen == (18446744073709551615UL) || buflen > (18446744073709551615UL) - nva[i].namelen - 1) {
        return NGHTTP2_ERR_INVALID_ARGUMENT;
      }
      buflen += nva[i].namelen + 1;
    }
    if ((nva[i].flags & NGHTTP2_NV_FLAG_NO_COPY_VALUE) == 0) {
      if (nva[i].valuelen == (18446744073709551615UL) || buflen > (18446744073709551615UL) - nva[i].valuelen - 1) {
        return NGHTTP2_ERR_INVALID_ARGUMENT;
      }
      buflen += nva[i].valuelen + 1;
    }
  }
  *nva_ptr = nghttp2_mem_malloc(mem, buflen);
  if (*nva_ptr == ((void *)0)) {
    return NGHTTP2_ERR_NOMEM;
  }
  p = *nva_ptr;
  data = (uint8_t *)(*nva_ptr) + (sizeof(nghttp2_nv)) * nvlen;
  for (i = 0; i < nvlen; ++i) {
    p->flags = nva[i].flags;
    if (nva[i].flags & NGHTTP2_NV_FLAG_NO_COPY_NAME) {
      p->name = nva[i].name;
      p->namelen = nva[i].namelen;
    } else {
      if (nva[i].namelen) {
        memcpy(data, nva[i].name, nva[i].namelen);
      }
      p->name = data;
      p->namelen = nva[i].namelen;
      data[p->namelen] = '\x00';
      nghttp2_downcase(p->name, p->namelen);
      data += nva[i].namelen + 1;
    }
    if (nva[i].flags & NGHTTP2_NV_FLAG_NO_COPY_VALUE) {
      p->value = nva[i].value;
      p->valuelen = nva[i].valuelen;
    } else {
      if (nva[i].valuelen) {
        memcpy(data, nva[i].value, nva[i].valuelen);
      }
      p->value = data;
      p->valuelen = nva[i].valuelen;
      data[p->valuelen] = '\x00';
      data += nva[i].valuelen + 1;
    }
    ++p;
  }
  return 0;
}

c_fn int nghttp2_iv_check(const nghttp2_settings_entry * iv, size_t niv)
  requires niv == 0 ||
           lean(∃ b off blk, iv = .ptr b off ∧ m.blocks b = some blk ∧
             Machine.Mem.inBounds blk off (8 * niv.toNat) = true ∧
             Machine.Mem.isAligned blk off 4 = true ∧
             ∀ i < niv.toNat,
               (C99.Sem.readVal tags m b (Int64.ofInt (off.toInt + 8 * i)) (.int .i32)).isSome ∧
               (C99.Sem.readVal tags m b (Int64.ofInt (off.toInt + 8 * i + 4)) (.int .u32)).isSome);
  modifies nothing;
  ensures ret == 0 || ret == 1;
{
  size_t i;
  for (i = 0; i < niv; ++i) {
    switch (iv[i].settings_id) {
    case NGHTTP2_SETTINGS_HEADER_TABLE_SIZE:
      break;
    case NGHTTP2_SETTINGS_MAX_CONCURRENT_STREAMS:
      break;
    case NGHTTP2_SETTINGS_ENABLE_PUSH:
      if (iv[i].value != 0 && iv[i].value != 1) {
        return 0;
      }
    break;
    case NGHTTP2_SETTINGS_INITIAL_WINDOW_SIZE:
      if (iv[i].value > (uint32_t)((int32_t)((1U << 31) - 1))) {
        return 0;
      }
    break;
    case NGHTTP2_SETTINGS_MAX_FRAME_SIZE:
      if (iv[i].value < (1 << 14) || iv[i].value > ((1 << 24) - 1)) {
        return 0;
      }
    break;
    case NGHTTP2_SETTINGS_MAX_HEADER_LIST_SIZE:
      break;
    case NGHTTP2_SETTINGS_ENABLE_CONNECT_PROTOCOL:
      if (iv[i].value != 0 && iv[i].value != 1) {
        return 0;
      }
    break;
    case NGHTTP2_SETTINGS_NO_RFC7540_PRIORITIES:
      if (iv[i].value != 0 && iv[i].value != 1) {
        return 0;
      }
    break;
    }
  }
  return 1;
}

c_fn static void frame_set_pad(nghttp2_buf * buf, size_t padlen, int framehd_only) {
  size_t trail_padlen;
  size_t newlen;
  do {
  } while (0);
  memmove(buf->pos - 1, buf->pos, 9);
  .-buf->pos;
  buf->pos[4] |= NGHTTP2_FLAG_PADDED;
  newlen = (nghttp2_get_uint32(buf->pos) >> 8) + padlen;
  nghttp2_put_uint32be(buf->pos, (uint32_t)((newlen << 8) + buf->pos[3]));
  if (framehd_only) {
    return;
  }
  trail_padlen = padlen - 1;
  buf->pos[9] = (uint8_t)trail_padlen;
  memset(buf->last, 0, trail_padlen);
  buf->last += trail_padlen;
}

c_fn void nghttp2_frame_add_pad(nghttp2_bufs * bufs, nghttp2_frame_hd * hd, size_t padlen, int framehd_only) {
  nghttp2_buf * buf;
  if (padlen == 0) {
    do {
    } while (0);
    return;
  }
  buf = &bufs->head->buf;
  ((void)(sizeof(((((size_t)((buf)->end - (buf)->last)) >= padlen - 1) ? 1 : 0))), __c_stmt_expr({ if (((size_t)((buf)->end - (buf)->last)) >= padlen - 1) { } else __assert_fail("nghttp2_buf_avail(buf) >= padlen - 1", __FILE__, 1233, __PRETTY_FUNCTION__); }));
  frame_set_pad(buf, padlen, framehd_only);
  hd->length += padlen;
  hd->flags |= NGHTTP2_FLAG_PADDED;
  do {
  } while (0);
}

c_tu_end frameTU

end Nghttp2.Lib.Frame
