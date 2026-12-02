import C99.DSL
import Nghttp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp2.Lib.Callbacks

open C99

c_spec_lib C99.Spec
c_spec_pred out_ptr_cell [tags, owned, m] := Nghttp2.Spec.OutPtrCell
c_spec_pred alloc_writes [m] := Nghttp2.Spec.allocWrites
c_spec_pred alloc_out_post [tags, m, m'] := Nghttp2.Spec.AllocOutPost
c_spec_pred free_pre [owned, m] := Nghttp2.Spec.FreePre
c_spec_pred free_post [m, m'] := Nghttp2.Spec.FreePost
c_spec_pred struct_cell [tags, owned, m] := Nghttp2.Spec.StructCell
c_spec_pred field_eq [tags, m'] := Nghttp2.Spec.FieldEq

c_tu_begin callbacksTU "lib/nghttp2_callbacks.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef long __ssize_t;

c_typedef __ssize_t ssize_t;

c_typedef __int32_t int32_t;

c_pp "extern void * calloc(size_t, size_t) __attribute__((nothrow, malloc));"
c_proto extern void * calloc(size_t __nmemb, size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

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

c_proto int nghttp2_session_callbacks_new(nghttp2_session_callbacks * * callbacks_ptr);

c_proto void nghttp2_session_callbacks_del(nghttp2_session_callbacks * callbacks);

c_proto void nghttp2_session_callbacks_set_send_callback(nghttp2_session_callbacks * cbs, nghttp2_send_callback send_callback);

c_proto void nghttp2_session_callbacks_set_send_callback2(nghttp2_session_callbacks * cbs, nghttp2_send_callback2 send_callback);

c_proto void nghttp2_session_callbacks_set_recv_callback(nghttp2_session_callbacks * cbs, nghttp2_recv_callback recv_callback);

c_proto void nghttp2_session_callbacks_set_recv_callback2(nghttp2_session_callbacks * cbs, nghttp2_recv_callback2 recv_callback);

c_proto void nghttp2_session_callbacks_set_on_frame_recv_callback(nghttp2_session_callbacks * cbs, nghttp2_on_frame_recv_callback on_frame_recv_callback);

c_proto void nghttp2_session_callbacks_set_on_invalid_frame_recv_callback(nghttp2_session_callbacks * cbs, nghttp2_on_invalid_frame_recv_callback on_invalid_frame_recv_callback);

c_proto void nghttp2_session_callbacks_set_on_data_chunk_recv_callback(nghttp2_session_callbacks * cbs, nghttp2_on_data_chunk_recv_callback on_data_chunk_recv_callback);

c_proto void nghttp2_session_callbacks_set_before_frame_send_callback(nghttp2_session_callbacks * cbs, nghttp2_before_frame_send_callback before_frame_send_callback);

c_proto void nghttp2_session_callbacks_set_on_frame_send_callback(nghttp2_session_callbacks * cbs, nghttp2_on_frame_send_callback on_frame_send_callback);

c_proto void nghttp2_session_callbacks_set_on_frame_not_send_callback(nghttp2_session_callbacks * cbs, nghttp2_on_frame_not_send_callback on_frame_not_send_callback);

c_proto void nghttp2_session_callbacks_set_on_stream_close_callback(nghttp2_session_callbacks * cbs, nghttp2_on_stream_close_callback on_stream_close_callback);

c_proto void nghttp2_session_callbacks_set_on_begin_headers_callback(nghttp2_session_callbacks * cbs, nghttp2_on_begin_headers_callback on_begin_headers_callback);

c_proto void nghttp2_session_callbacks_set_on_header_callback(nghttp2_session_callbacks * cbs, nghttp2_on_header_callback on_header_callback);

c_proto void nghttp2_session_callbacks_set_on_header_callback2(nghttp2_session_callbacks * cbs, nghttp2_on_header_callback2 on_header_callback2);

c_proto void nghttp2_session_callbacks_set_on_invalid_header_callback(nghttp2_session_callbacks * cbs, nghttp2_on_invalid_header_callback on_invalid_header_callback);

c_proto void nghttp2_session_callbacks_set_on_invalid_header_callback2(nghttp2_session_callbacks * cbs, nghttp2_on_invalid_header_callback2 on_invalid_header_callback2);

c_proto void nghttp2_session_callbacks_set_select_padding_callback(nghttp2_session_callbacks * cbs, nghttp2_select_padding_callback select_padding_callback);

c_proto void nghttp2_session_callbacks_set_select_padding_callback2(nghttp2_session_callbacks * cbs, nghttp2_select_padding_callback2 select_padding_callback);

c_proto void nghttp2_session_callbacks_set_data_source_read_length_callback(nghttp2_session_callbacks * cbs, nghttp2_data_source_read_length_callback data_source_read_length_callback);

c_proto void nghttp2_session_callbacks_set_data_source_read_length_callback2(nghttp2_session_callbacks * cbs, nghttp2_data_source_read_length_callback2 data_source_read_length_callback);

c_proto void nghttp2_session_callbacks_set_on_begin_frame_callback(nghttp2_session_callbacks * cbs, nghttp2_on_begin_frame_callback on_begin_frame_callback);

c_proto void nghttp2_session_callbacks_set_send_data_callback(nghttp2_session_callbacks * cbs, nghttp2_send_data_callback send_data_callback);

c_proto void nghttp2_session_callbacks_set_pack_extension_callback(nghttp2_session_callbacks * cbs, nghttp2_pack_extension_callback pack_extension_callback);

c_proto void nghttp2_session_callbacks_set_pack_extension_callback2(nghttp2_session_callbacks * cbs, nghttp2_pack_extension_callback2 pack_extension_callback);

c_proto void nghttp2_session_callbacks_set_unpack_extension_callback(nghttp2_session_callbacks * cbs, nghttp2_unpack_extension_callback unpack_extension_callback);

c_proto void nghttp2_session_callbacks_set_on_extension_chunk_recv_callback(nghttp2_session_callbacks * cbs, nghttp2_on_extension_chunk_recv_callback on_extension_chunk_recv_callback);

c_proto void nghttp2_session_callbacks_set_error_callback(nghttp2_session_callbacks * cbs, nghttp2_error_callback error_callback);

c_proto void nghttp2_session_callbacks_set_error_callback2(nghttp2_session_callbacks * cbs, nghttp2_error_callback2 error_callback2);

c_proto void nghttp2_session_callbacks_set_rand_callback(nghttp2_session_callbacks * cbs, nghttp2_rand_callback rand_callback);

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

c_fn int nghttp2_session_callbacks_new(nghttp2_session_callbacks * * callbacks_ptr)
  requires out_ptr_cell(callbacks_ptr);
  modifies alloc_writes(callbacks_ptr);
  ensures alloc_out_post(callbacks_ptr, lean("nghttp2_session_callbacks"), ret);
{
  *callbacks_ptr = calloc(1, (sizeof(nghttp2_session_callbacks)));
  if (*callbacks_ptr == ((void *)0)) {
    return NGHTTP2_ERR_NOMEM;
  }
  return 0;
}

c_fn void nghttp2_session_callbacks_del(nghttp2_session_callbacks * callbacks)
  requires free_pre(callbacks);
  modifies callbacks;
  ensures free_post(callbacks);
{
  free(callbacks);
}

c_fn void nghttp2_session_callbacks_set_send_callback(nghttp2_session_callbacks * cbs, nghttp2_send_callback send_callback)
  requires struct_cell(cbs, lean("nghttp2_session_callbacks"));
  modifies cbs;
  ensures field_eq(cbs, lean("nghttp2_session_callbacks"), lean("send_callback"), send_callback);
{
  cbs->send_callback = send_callback;
}

c_fn void nghttp2_session_callbacks_set_send_callback2(nghttp2_session_callbacks * cbs, nghttp2_send_callback2 send_callback)
  requires struct_cell(cbs, lean("nghttp2_session_callbacks"));
  modifies cbs;
  ensures field_eq(cbs, lean("nghttp2_session_callbacks"), lean("send_callback2"), send_callback);
{
  cbs->send_callback2 = send_callback;
}

c_fn void nghttp2_session_callbacks_set_recv_callback(nghttp2_session_callbacks * cbs, nghttp2_recv_callback recv_callback)
  requires struct_cell(cbs, lean("nghttp2_session_callbacks"));
  modifies cbs;
  ensures field_eq(cbs, lean("nghttp2_session_callbacks"), lean("recv_callback"), recv_callback);
{
  cbs->recv_callback = recv_callback;
}

c_fn void nghttp2_session_callbacks_set_recv_callback2(nghttp2_session_callbacks * cbs, nghttp2_recv_callback2 recv_callback)
  requires struct_cell(cbs, lean("nghttp2_session_callbacks"));
  modifies cbs;
  ensures field_eq(cbs, lean("nghttp2_session_callbacks"), lean("recv_callback2"), recv_callback);
{
  cbs->recv_callback2 = recv_callback;
}

c_fn void nghttp2_session_callbacks_set_on_frame_recv_callback(nghttp2_session_callbacks * cbs, nghttp2_on_frame_recv_callback on_frame_recv_callback)
  requires struct_cell(cbs, lean("nghttp2_session_callbacks"));
  modifies cbs;
  ensures field_eq(cbs, lean("nghttp2_session_callbacks"), lean("on_frame_recv_callback"), on_frame_recv_callback);
{
  cbs->on_frame_recv_callback = on_frame_recv_callback;
}

c_fn void nghttp2_session_callbacks_set_on_invalid_frame_recv_callback(nghttp2_session_callbacks * cbs, nghttp2_on_invalid_frame_recv_callback on_invalid_frame_recv_callback)
  requires struct_cell(cbs, lean("nghttp2_session_callbacks"));
  modifies cbs;
  ensures field_eq(cbs, lean("nghttp2_session_callbacks"), lean("on_invalid_frame_recv_callback"), on_invalid_frame_recv_callback);
{
  cbs->on_invalid_frame_recv_callback = on_invalid_frame_recv_callback;
}

c_fn void nghttp2_session_callbacks_set_on_data_chunk_recv_callback(nghttp2_session_callbacks * cbs, nghttp2_on_data_chunk_recv_callback on_data_chunk_recv_callback)
  requires struct_cell(cbs, lean("nghttp2_session_callbacks"));
  modifies cbs;
  ensures field_eq(cbs, lean("nghttp2_session_callbacks"), lean("on_data_chunk_recv_callback"), on_data_chunk_recv_callback);
{
  cbs->on_data_chunk_recv_callback = on_data_chunk_recv_callback;
}

c_fn void nghttp2_session_callbacks_set_before_frame_send_callback(nghttp2_session_callbacks * cbs, nghttp2_before_frame_send_callback before_frame_send_callback)
  requires struct_cell(cbs, lean("nghttp2_session_callbacks"));
  modifies cbs;
  ensures field_eq(cbs, lean("nghttp2_session_callbacks"), lean("before_frame_send_callback"), before_frame_send_callback);
{
  cbs->before_frame_send_callback = before_frame_send_callback;
}

c_fn void nghttp2_session_callbacks_set_on_frame_send_callback(nghttp2_session_callbacks * cbs, nghttp2_on_frame_send_callback on_frame_send_callback)
  requires struct_cell(cbs, lean("nghttp2_session_callbacks"));
  modifies cbs;
  ensures field_eq(cbs, lean("nghttp2_session_callbacks"), lean("on_frame_send_callback"), on_frame_send_callback);
{
  cbs->on_frame_send_callback = on_frame_send_callback;
}

c_fn void nghttp2_session_callbacks_set_on_frame_not_send_callback(nghttp2_session_callbacks * cbs, nghttp2_on_frame_not_send_callback on_frame_not_send_callback)
  requires struct_cell(cbs, lean("nghttp2_session_callbacks"));
  modifies cbs;
  ensures field_eq(cbs, lean("nghttp2_session_callbacks"), lean("on_frame_not_send_callback"), on_frame_not_send_callback);
{
  cbs->on_frame_not_send_callback = on_frame_not_send_callback;
}

c_fn void nghttp2_session_callbacks_set_on_stream_close_callback(nghttp2_session_callbacks * cbs, nghttp2_on_stream_close_callback on_stream_close_callback)
  requires struct_cell(cbs, lean("nghttp2_session_callbacks"));
  modifies cbs;
  ensures field_eq(cbs, lean("nghttp2_session_callbacks"), lean("on_stream_close_callback"), on_stream_close_callback);
{
  cbs->on_stream_close_callback = on_stream_close_callback;
}

c_fn void nghttp2_session_callbacks_set_on_begin_headers_callback(nghttp2_session_callbacks * cbs, nghttp2_on_begin_headers_callback on_begin_headers_callback)
  requires struct_cell(cbs, lean("nghttp2_session_callbacks"));
  modifies cbs;
  ensures field_eq(cbs, lean("nghttp2_session_callbacks"), lean("on_begin_headers_callback"), on_begin_headers_callback);
{
  cbs->on_begin_headers_callback = on_begin_headers_callback;
}

c_fn void nghttp2_session_callbacks_set_on_header_callback(nghttp2_session_callbacks * cbs, nghttp2_on_header_callback on_header_callback)
  requires struct_cell(cbs, lean("nghttp2_session_callbacks"));
  modifies cbs;
  ensures field_eq(cbs, lean("nghttp2_session_callbacks"), lean("on_header_callback"), on_header_callback);
{
  cbs->on_header_callback = on_header_callback;
}

c_fn void nghttp2_session_callbacks_set_on_header_callback2(nghttp2_session_callbacks * cbs, nghttp2_on_header_callback2 on_header_callback2)
  requires struct_cell(cbs, lean("nghttp2_session_callbacks"));
  modifies cbs;
  ensures field_eq(cbs, lean("nghttp2_session_callbacks"), lean("on_header_callback2"), on_header_callback2);
{
  cbs->on_header_callback2 = on_header_callback2;
}

c_fn void nghttp2_session_callbacks_set_on_invalid_header_callback(nghttp2_session_callbacks * cbs, nghttp2_on_invalid_header_callback on_invalid_header_callback)
  requires struct_cell(cbs, lean("nghttp2_session_callbacks"));
  modifies cbs;
  ensures field_eq(cbs, lean("nghttp2_session_callbacks"), lean("on_invalid_header_callback"), on_invalid_header_callback);
{
  cbs->on_invalid_header_callback = on_invalid_header_callback;
}

c_fn void nghttp2_session_callbacks_set_on_invalid_header_callback2(nghttp2_session_callbacks * cbs, nghttp2_on_invalid_header_callback2 on_invalid_header_callback2)
  requires struct_cell(cbs, lean("nghttp2_session_callbacks"));
  modifies cbs;
  ensures field_eq(cbs, lean("nghttp2_session_callbacks"), lean("on_invalid_header_callback2"), on_invalid_header_callback2);
{
  cbs->on_invalid_header_callback2 = on_invalid_header_callback2;
}

c_fn void nghttp2_session_callbacks_set_select_padding_callback(nghttp2_session_callbacks * cbs, nghttp2_select_padding_callback select_padding_callback)
  requires struct_cell(cbs, lean("nghttp2_session_callbacks"));
  modifies cbs;
  ensures field_eq(cbs, lean("nghttp2_session_callbacks"), lean("select_padding_callback"), select_padding_callback);
{
  cbs->select_padding_callback = select_padding_callback;
}

c_fn void nghttp2_session_callbacks_set_select_padding_callback2(nghttp2_session_callbacks * cbs, nghttp2_select_padding_callback2 select_padding_callback)
  requires struct_cell(cbs, lean("nghttp2_session_callbacks"));
  modifies cbs;
  ensures field_eq(cbs, lean("nghttp2_session_callbacks"), lean("select_padding_callback2"), select_padding_callback);
{
  cbs->select_padding_callback2 = select_padding_callback;
}

c_fn void nghttp2_session_callbacks_set_data_source_read_length_callback(nghttp2_session_callbacks * cbs, nghttp2_data_source_read_length_callback data_source_read_length_callback)
  requires struct_cell(cbs, lean("nghttp2_session_callbacks"));
  modifies cbs;
  ensures field_eq(cbs, lean("nghttp2_session_callbacks"), lean("read_length_callback"), data_source_read_length_callback);
{
  cbs->read_length_callback = data_source_read_length_callback;
}

c_fn void nghttp2_session_callbacks_set_data_source_read_length_callback2(nghttp2_session_callbacks * cbs, nghttp2_data_source_read_length_callback2 data_source_read_length_callback)
  requires struct_cell(cbs, lean("nghttp2_session_callbacks"));
  modifies cbs;
  ensures field_eq(cbs, lean("nghttp2_session_callbacks"), lean("read_length_callback2"), data_source_read_length_callback);
{
  cbs->read_length_callback2 = data_source_read_length_callback;
}

c_fn void nghttp2_session_callbacks_set_on_begin_frame_callback(nghttp2_session_callbacks * cbs, nghttp2_on_begin_frame_callback on_begin_frame_callback)
  requires struct_cell(cbs, lean("nghttp2_session_callbacks"));
  modifies cbs;
  ensures field_eq(cbs, lean("nghttp2_session_callbacks"), lean("on_begin_frame_callback"), on_begin_frame_callback);
{
  cbs->on_begin_frame_callback = on_begin_frame_callback;
}

c_fn void nghttp2_session_callbacks_set_send_data_callback(nghttp2_session_callbacks * cbs, nghttp2_send_data_callback send_data_callback)
  requires struct_cell(cbs, lean("nghttp2_session_callbacks"));
  modifies cbs;
  ensures field_eq(cbs, lean("nghttp2_session_callbacks"), lean("send_data_callback"), send_data_callback);
{
  cbs->send_data_callback = send_data_callback;
}

c_fn void nghttp2_session_callbacks_set_pack_extension_callback(nghttp2_session_callbacks * cbs, nghttp2_pack_extension_callback pack_extension_callback)
  requires struct_cell(cbs, lean("nghttp2_session_callbacks"));
  modifies cbs;
  ensures field_eq(cbs, lean("nghttp2_session_callbacks"), lean("pack_extension_callback"), pack_extension_callback);
{
  cbs->pack_extension_callback = pack_extension_callback;
}

c_fn void nghttp2_session_callbacks_set_pack_extension_callback2(nghttp2_session_callbacks * cbs, nghttp2_pack_extension_callback2 pack_extension_callback)
  requires struct_cell(cbs, lean("nghttp2_session_callbacks"));
  modifies cbs;
  ensures field_eq(cbs, lean("nghttp2_session_callbacks"), lean("pack_extension_callback2"), pack_extension_callback);
{
  cbs->pack_extension_callback2 = pack_extension_callback;
}

c_fn void nghttp2_session_callbacks_set_unpack_extension_callback(nghttp2_session_callbacks * cbs, nghttp2_unpack_extension_callback unpack_extension_callback)
  requires struct_cell(cbs, lean("nghttp2_session_callbacks"));
  modifies cbs;
  ensures field_eq(cbs, lean("nghttp2_session_callbacks"), lean("unpack_extension_callback"), unpack_extension_callback);
{
  cbs->unpack_extension_callback = unpack_extension_callback;
}

c_fn void nghttp2_session_callbacks_set_on_extension_chunk_recv_callback(nghttp2_session_callbacks * cbs, nghttp2_on_extension_chunk_recv_callback on_extension_chunk_recv_callback)
  requires struct_cell(cbs, lean("nghttp2_session_callbacks"));
  modifies cbs;
  ensures field_eq(cbs, lean("nghttp2_session_callbacks"), lean("on_extension_chunk_recv_callback"), on_extension_chunk_recv_callback);
{
  cbs->on_extension_chunk_recv_callback = on_extension_chunk_recv_callback;
}

c_fn void nghttp2_session_callbacks_set_error_callback(nghttp2_session_callbacks * cbs, nghttp2_error_callback error_callback)
  requires struct_cell(cbs, lean("nghttp2_session_callbacks"));
  modifies cbs;
  ensures field_eq(cbs, lean("nghttp2_session_callbacks"), lean("error_callback"), error_callback);
{
  cbs->error_callback = error_callback;
}

c_fn void nghttp2_session_callbacks_set_error_callback2(nghttp2_session_callbacks * cbs, nghttp2_error_callback2 error_callback2)
  requires struct_cell(cbs, lean("nghttp2_session_callbacks"));
  modifies cbs;
  ensures field_eq(cbs, lean("nghttp2_session_callbacks"), lean("error_callback2"), error_callback2);
{
  cbs->error_callback2 = error_callback2;
}

c_fn void nghttp2_session_callbacks_set_rand_callback(nghttp2_session_callbacks * cbs, nghttp2_rand_callback rand_callback)
  requires struct_cell(cbs, lean("nghttp2_session_callbacks"));
  modifies cbs;
  ensures field_eq(cbs, lean("nghttp2_session_callbacks"), lean("rand_callback"), rand_callback);
{
  cbs->rand_callback = rand_callback;
}

c_tu_end callbacksTU

end Nghttp2.Lib.Callbacks
