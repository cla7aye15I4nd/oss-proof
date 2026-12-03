import C99.DSL
import Nghttp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp2.Lib.Rcbuf

open C99

c_spec_lib C99.Spec
c_spec_pred struct_cell [tags, owned, m] := Nghttp2.Spec.StructCell
c_spec_pred field_init [tags, m] := Nghttp2.Spec.FieldInit
c_spec_pred field_init_post [tags, m'] := Nghttp2.Spec.FieldInit
c_spec_pred field_eq_pre [tags, m] := Nghttp2.Spec.FieldEq

c_tu_begin rcbufTU "lib/nghttp2_rcbuf.c"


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

c_typedef struct {
  uint8_t * base;
  size_t len;
} nghttp2_vec;

c_fwd struct nghttp2_rcbuf;

c_typedef struct nghttp2_rcbuf nghttp2_rcbuf;

c_proto void nghttp2_rcbuf_incref(nghttp2_rcbuf * rcbuf);

c_proto void nghttp2_rcbuf_decref(nghttp2_rcbuf * rcbuf);

c_proto nghttp2_vec nghttp2_rcbuf_get_buf(nghttp2_rcbuf * rcbuf);

c_proto int nghttp2_rcbuf_is_static(const nghttp2_rcbuf * rcbuf);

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

c_struct nghttp2_rcbuf {
  void * mem_user_data;
  nghttp2_free free;
  uint8_t * base;
  size_t len;
  int32_t ref;
};

c_proto int nghttp2_rcbuf_new(nghttp2_rcbuf * * rcbuf_ptr, size_t size, nghttp2_mem * mem);

c_proto int nghttp2_rcbuf_new2(nghttp2_rcbuf * * rcbuf_ptr, const uint8_t * src, size_t srclen, nghttp2_mem * mem);

c_proto void nghttp2_rcbuf_del(nghttp2_rcbuf * rcbuf);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto void * nghttp2_mem_malloc(nghttp2_mem * mem, size_t size);

c_proto void nghttp2_mem_free2(nghttp2_free free_func, void * ptr, void * mem_user_data);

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

c_proto uint8_t * nghttp2_cpymem(uint8_t * dest, const void * src, size_t len);

c_fn int nghttp2_rcbuf_new(nghttp2_rcbuf * * rcbuf_ptr, size_t size, nghttp2_mem * mem) {
  uint8_t * p;
  if (size > (18446744073709551615UL) - (sizeof(nghttp2_rcbuf))) {
    return NGHTTP2_ERR_NOMEM;
  }
  p = nghttp2_mem_malloc(mem, (sizeof(nghttp2_rcbuf)) + size);
  if (p == ((void *)0)) {
    return NGHTTP2_ERR_NOMEM;
  }
  *rcbuf_ptr = (void *)p;
  **rcbuf_ptr = (nghttp2_rcbuf){ mem->mem_user_data, mem->free, p + (sizeof(nghttp2_rcbuf)), size, 1 };
  return 0;
}

c_fn int nghttp2_rcbuf_new2(nghttp2_rcbuf * * rcbuf_ptr, const uint8_t * src, size_t srclen, nghttp2_mem * mem) {
  int rv;
  if (srclen == (18446744073709551615UL)) {
    return NGHTTP2_ERR_NOMEM;
  }
  rv = nghttp2_rcbuf_new(rcbuf_ptr, srclen + 1, mem);
  if (rv != 0) {
    return rv;
  }
  (*rcbuf_ptr)->len = srclen;
  *nghttp2_cpymem((*rcbuf_ptr)->base, src, srclen) = '\x00';
  return 0;
}

c_fn void nghttp2_rcbuf_del(nghttp2_rcbuf * rcbuf) {
  nghttp2_mem_free2(rcbuf->free, rcbuf, rcbuf->mem_user_data);
}

c_fn void nghttp2_rcbuf_incref(nghttp2_rcbuf * rcbuf)
  requires field_eq_pre(rcbuf, lean("nghttp2_rcbuf"), lean("ref"), lean(Machine.Val.int .i32 (-1))) ||
           (struct_cell(rcbuf, lean("nghttp2_rcbuf")) &&
            lean(∃ v : BitVec Machine.IntKind.i32.bits,
              C99.Spec.readField? tags m rcbuf "nghttp2_rcbuf" "ref" = some (.int .i32 v) ∧
              v.toInt < 2147483647));
  modifies rcbuf;
  ensures field_init_post(rcbuf, lean("nghttp2_rcbuf"), lean("ref"));
{
  if (rcbuf->ref == -1) {
    return;
  }
  ++rcbuf->ref;
}

c_fn void nghttp2_rcbuf_decref(nghttp2_rcbuf * rcbuf) {
  if (rcbuf == ((void *)0) || rcbuf->ref == -1) {
    return;
  }
  ((void)(sizeof(((rcbuf->ref > 0) ? 1 : 0))), __c_stmt_expr({ if (rcbuf->ref > 0) { } else __assert_fail("rcbuf->ref > 0", __FILE__, 98, __PRETTY_FUNCTION__); }));
  if (.-rcbuf->ref == 0) {
    nghttp2_rcbuf_del(rcbuf);
  }
}

c_fn nghttp2_vec nghttp2_rcbuf_get_buf(nghttp2_rcbuf * rcbuf)
  requires field_init(rcbuf, lean("nghttp2_rcbuf"), lean("base")) &&
           field_init(rcbuf, lean("nghttp2_rcbuf"), lean("len"));
  modifies nothing;
  ensures true;
{
  nghttp2_vec res = { rcbuf->base, rcbuf->len };
  return res;
}

c_fn int nghttp2_rcbuf_is_static(const nghttp2_rcbuf * rcbuf)
  requires field_init(rcbuf, lean("nghttp2_rcbuf"), lean("ref"));
  modifies nothing;
  ensures ret == 0 || ret == 1;
{
  return rcbuf->ref == -1;
}

c_tu_end rcbufTU

end Nghttp2.Lib.Rcbuf
