import C99.DSL
import Nghttp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp2.Lib.Stream

open C99

c_spec_lib C99.Spec
c_spec_pred struct_cell [tags, owned, m] := Nghttp2.Spec.StructCell
c_spec_pred field_init [tags, m] := Nghttp2.Spec.FieldInit
c_spec_pred field_init_post [tags, m'] := Nghttp2.Spec.FieldInit
c_spec_pred field_eq [tags, m'] := Nghttp2.Spec.FieldEq

c_tu_begin streamTU "lib/nghttp2_stream.c"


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

c_fwd struct nghttp2_rcbuf;

c_typedef struct nghttp2_rcbuf nghttp2_rcbuf;

c_typedef struct {
  uint8_t * name;
  uint8_t * value;
  size_t namelen;
  size_t valuelen;
  uint8_t flags;
} nghttp2_nv;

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

c_fwd struct nghttp2_hd_deflater;

c_typedef struct nghttp2_hd_deflater nghttp2_hd_deflater;

c_fwd struct nghttp2_hd_inflater;

c_typedef struct nghttp2_hd_inflater nghttp2_hd_inflater;

c_fwd struct nghttp2_stream;

c_typedef struct nghttp2_stream nghttp2_stream;

c_typedef enum { NGHTTP2_STREAM_STATE_IDLE = 1, NGHTTP2_STREAM_STATE_OPEN, NGHTTP2_STREAM_STATE_RESERVED_LOCAL, NGHTTP2_STREAM_STATE_RESERVED_REMOTE, NGHTTP2_STREAM_STATE_HALF_CLOSED_LOCAL, NGHTTP2_STREAM_STATE_HALF_CLOSED_REMOTE, NGHTTP2_STREAM_STATE_CLOSED } nghttp2_stream_proto_state;

c_proto nghttp2_stream_proto_state nghttp2_stream_get_state(nghttp2_stream * stream);

c_proto nghttp2_stream * nghttp2_stream_get_parent(nghttp2_stream * stream);

c_proto int32_t nghttp2_stream_get_stream_id(nghttp2_stream * stream);

c_proto nghttp2_stream * nghttp2_stream_get_next_sibling(nghttp2_stream * stream);

c_proto nghttp2_stream * nghttp2_stream_get_previous_sibling(nghttp2_stream * stream);

c_proto nghttp2_stream * nghttp2_stream_get_first_child(nghttp2_stream * stream);

c_proto int32_t nghttp2_stream_get_weight(nghttp2_stream * stream);

c_proto int32_t nghttp2_stream_get_sum_dependency_weight(nghttp2_stream * stream);

c_typedef struct {
  uint16_t fstate;
  uint8_t flags;
} nghttp2_hd_huff_decode_context;

c_fn static inline size_t nghttp2_huff_estimate_decode_length(size_t len) {
  return len * 8 / 5;
}

c_typedef int (*nghttp2_less)(const void *, const void *);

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

c_struct nghttp2_data_provider_wrap {
  int version;
  union {
    nghttp2_data_provider v1;
    nghttp2_data_provider2 v2;
  } data_prd;
};

c_typedef struct nghttp2_data_provider_wrap nghttp2_data_provider_wrap;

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

c_typedef struct {
  nghttp2_outbound_item * head;
  nghttp2_outbound_item * tail;
  size_t n;
} nghttp2_outbound_queue;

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

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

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

c_fn void nghttp2_stream_init(nghttp2_stream * stream, int32_t stream_id, uint8_t flags, nghttp2_stream_state initial_state, int32_t remote_initial_window_size, int32_t local_initial_window_size, void * stream_user_data) {
  *stream = (nghttp2_stream){
  initial_state, { 0 }, -1, 0, 0, 0, 0, stream_user_data,
  0, 0, stream_id, remote_initial_window_size, 0, 0, 0, local_initial_window_size,
  0, -1, 0U, flags, 0U, 0, 0, 3,
  3
};
}

c_fn void nghttp2_stream_free(nghttp2_stream * stream)
  requires true;
  modifies nothing;
  ensures true;
{
  (void)stream;
}

c_fn void nghttp2_stream_shutdown(nghttp2_stream * stream, uint8_t flag)
  requires struct_cell(stream, lean("nghttp2_stream")) &&
           field_init(stream, lean("nghttp2_stream"), lean("shut_flags"));
  modifies stream;
  ensures field_init_post(stream, lean("nghttp2_stream"), lean("shut_flags"));
{
  stream->shut_flags = (uint8_t)(stream->shut_flags | flag);
}

c_fn void nghttp2_stream_attach_item(nghttp2_stream * stream, nghttp2_outbound_item * item) {
  ((void)(sizeof((((stream->flags & (4U | 8U)) == 0) ? 1 : 0))), __c_stmt_expr({ if ((stream->flags & (4U | 8U)) == 0) { } else __assert_fail("(stream->flags & NGHTTP2_STREAM_FLAG_DEFERRED_ALL) == 0", __FILE__, 63, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((stream->item == ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (stream->item == ((void *)0)) { } else __assert_fail("stream->item == NULL", __FILE__, 64, __PRETTY_FUNCTION__); }));
  do {
  } while (0);
  stream->item = item;
}

c_fn void nghttp2_stream_detach_item(nghttp2_stream * stream) {
  do {
  } while (0);
  stream->item = ((void *)0);
  stream->flags = (uint8_t)(stream->flags & ~(4U | 8U));
}

c_fn void nghttp2_stream_defer_item(nghttp2_stream * stream, uint8_t flags) {
  ((void)(sizeof(((stream->item) ? 1 : 0))), __c_stmt_expr({ if (stream->item) { } else __assert_fail("stream->item", __FILE__, 79, __PRETTY_FUNCTION__); }));
  do {
  } while (0);
  stream->flags |= flags;
}

c_fn void nghttp2_stream_resume_deferred_item(nghttp2_stream * stream, uint8_t flags) {
  ((void)(sizeof(((stream->item) ? 1 : 0))), __c_stmt_expr({ if (stream->item) { } else __assert_fail("stream->item", __FILE__, 89, __PRETTY_FUNCTION__); }));
  do {
  } while (0);
  stream->flags = (uint8_t)(stream->flags & ~flags);
}

c_fn int nghttp2_stream_check_deferred_item(nghttp2_stream * stream)
  requires field_init(stream, lean("nghttp2_stream"), lean("item")) &&
           field_init(stream, lean("nghttp2_stream"), lean("flags"));
  modifies nothing;
  ensures ret == 0 || ret == 1;
{
  return stream->item && (stream->flags & (4U | 8U));
}

c_fn int nghttp2_stream_check_deferred_by_flow_control(nghttp2_stream * stream)
  requires field_init(stream, lean("nghttp2_stream"), lean("item")) &&
           field_init(stream, lean("nghttp2_stream"), lean("flags"));
  modifies nothing;
  ensures ret == 0 || ret == 1;
{
  return stream->item && (stream->flags & 4U);
}

c_fn static int update_initial_window_size(int32_t * window_size_ptr, int32_t new_initial_window_size, int32_t old_initial_window_size) {
  int64_t new_window_size = (int64_t)(*window_size_ptr) + new_initial_window_size - old_initial_window_size;
  if ((-2147483647 - 1) > new_window_size || new_window_size > ((int32_t)((1U << 31) - 1))) {
    return -1;
  }
  *window_size_ptr = (int32_t)new_window_size;
  return 0;
}

c_fn int nghttp2_stream_update_remote_initial_window_size(nghttp2_stream * stream, int32_t new_initial_window_size, int32_t old_initial_window_size)
  requires struct_cell(stream, lean("nghttp2_stream")) &&
           field_init(stream, lean("nghttp2_stream"), lean("remote_window_size"));
  modifies stream;
  ensures (ret == 0 || ret == -1) &&
          field_init_post(stream, lean("nghttp2_stream"), lean("remote_window_size"));
{
  return update_initial_window_size(&stream->remote_window_size, new_initial_window_size, old_initial_window_size);
}

c_fn int nghttp2_stream_update_local_initial_window_size(nghttp2_stream * stream, int32_t new_initial_window_size, int32_t old_initial_window_size)
  requires struct_cell(stream, lean("nghttp2_stream")) &&
           field_init(stream, lean("nghttp2_stream"), lean("local_window_size"));
  modifies stream;
  ensures (ret == 0 || ret == -1) &&
          field_init_post(stream, lean("nghttp2_stream"), lean("local_window_size"));
{
  return update_initial_window_size(&stream->local_window_size, new_initial_window_size, old_initial_window_size);
}

c_fn void nghttp2_stream_promise_fulfilled(nghttp2_stream * stream)
  requires struct_cell(stream, lean("nghttp2_stream")) &&
           field_init(stream, lean("nghttp2_stream"), lean("flags"));
  modifies stream;
  ensures field_eq(stream, lean("nghttp2_stream"), lean("state"), lean(Machine.Val.int .u32 2)) &&
          field_init_post(stream, lean("nghttp2_stream"), lean("flags"));
{
  stream->state = NGHTTP2_STREAM_OPENED;
  stream->flags = (uint8_t)(stream->flags & ~1U);
}

c_fn nghttp2_stream_proto_state nghttp2_stream_get_state(nghttp2_stream * stream) {
  if (stream == &nghttp2_stream_root) {
    return NGHTTP2_STREAM_STATE_IDLE;
  }
  if (stream->flags & 2U) {
    return NGHTTP2_STREAM_STATE_CLOSED;
  }
  if (stream->flags & 1U) {
    if (stream->shut_flags & 1U) {
      return NGHTTP2_STREAM_STATE_RESERVED_LOCAL;
    }
    if (stream->shut_flags & 2U) {
      return NGHTTP2_STREAM_STATE_RESERVED_REMOTE;
    }
  }
  if (stream->shut_flags & 1U) {
    return NGHTTP2_STREAM_STATE_HALF_CLOSED_REMOTE;
  }
  if (stream->shut_flags & 2U) {
    return NGHTTP2_STREAM_STATE_HALF_CLOSED_LOCAL;
  }
  if (stream->state == NGHTTP2_STREAM_IDLE) {
    return NGHTTP2_STREAM_STATE_IDLE;
  }
  return NGHTTP2_STREAM_STATE_OPEN;
}

c_fn nghttp2_stream * nghttp2_stream_get_parent(nghttp2_stream * stream)
  requires true;
  modifies nothing;
  ensures ret == NULL;
{
  (void)stream;
  return ((void *)0);
}

c_fn nghttp2_stream * nghttp2_stream_get_next_sibling(nghttp2_stream * stream)
  requires true;
  modifies nothing;
  ensures ret == NULL;
{
  (void)stream;
  return ((void *)0);
}

c_fn nghttp2_stream * nghttp2_stream_get_previous_sibling(nghttp2_stream * stream)
  requires true;
  modifies nothing;
  ensures ret == NULL;
{
  (void)stream;
  return ((void *)0);
}

c_fn nghttp2_stream * nghttp2_stream_get_first_child(nghttp2_stream * stream)
  requires true;
  modifies nothing;
  ensures ret == NULL;
{
  (void)stream;
  return ((void *)0);
}

c_fn int32_t nghttp2_stream_get_weight(nghttp2_stream * stream)
  requires true;
  modifies nothing;
  ensures ret == 16;
{
  (void)stream;
  return 16;
}

c_fn int32_t nghttp2_stream_get_sum_dependency_weight(nghttp2_stream * stream)
  requires true;
  modifies nothing;
  ensures ret == 0;
{
  (void)stream;
  return 0;
}

c_fn int32_t nghttp2_stream_get_stream_id(nghttp2_stream * stream)
  requires field_init(stream, lean("nghttp2_stream"), lean("stream_id"));
  modifies nothing;
  ensures field_eq(stream, lean("nghttp2_stream"), lean("stream_id"), lean(Machine.Val.int .i32 ret.toBitVec));
{
  return stream->stream_id;
}

c_tu_end streamTU

end Nghttp2.Lib.Stream
