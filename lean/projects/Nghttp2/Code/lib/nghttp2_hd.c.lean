import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp2.Lib.Hd

open C99

c_tu_begin hdTU "lib/nghttp2_hd.c"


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

c_enum { NGHTTP2_NV_FLAG_NONE = 0, NGHTTP2_NV_FLAG_NO_INDEX = 1, NGHTTP2_NV_FLAG_NO_COPY_NAME = 2, NGHTTP2_NV_FLAG_NO_COPY_VALUE = 4 };

c_typedef struct {
  uint8_t * name;
  uint8_t * value;
  size_t namelen;
  size_t valuelen;
  uint8_t flags;
} nghttp2_nv;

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

c_fwd struct nghttp2_hd_deflater;

c_typedef struct nghttp2_hd_deflater nghttp2_hd_deflater;

c_proto int nghttp2_hd_deflate_new(nghttp2_hd_deflater * * deflater_ptr, size_t max_deflate_dynamic_table_size);

c_proto int nghttp2_hd_deflate_new2(nghttp2_hd_deflater * * deflater_ptr, size_t max_deflate_dynamic_table_size, nghttp2_mem * mem);

c_proto void nghttp2_hd_deflate_del(nghttp2_hd_deflater * deflater);

c_proto int nghttp2_hd_deflate_change_table_size(nghttp2_hd_deflater * deflater, size_t settings_max_dynamic_table_size);

c_proto ssize_t nghttp2_hd_deflate_hd(nghttp2_hd_deflater * deflater, uint8_t * buf, size_t buflen, const nghttp2_nv * nva, size_t nvlen);

c_proto nghttp2_ssize nghttp2_hd_deflate_hd2(nghttp2_hd_deflater * deflater, uint8_t * buf, size_t buflen, const nghttp2_nv * nva, size_t nvlen);

c_proto ssize_t nghttp2_hd_deflate_hd_vec(nghttp2_hd_deflater * deflater, const nghttp2_vec * vec, size_t veclen, const nghttp2_nv * nva, size_t nvlen);

c_proto nghttp2_ssize nghttp2_hd_deflate_hd_vec2(nghttp2_hd_deflater * deflater, const nghttp2_vec * vec, size_t veclen, const nghttp2_nv * nva, size_t nvlen);

c_proto size_t nghttp2_hd_deflate_bound(nghttp2_hd_deflater * deflater, const nghttp2_nv * nva, size_t nvlen);

c_proto size_t nghttp2_hd_deflate_get_num_table_entries(nghttp2_hd_deflater * deflater);

c_proto const nghttp2_nv * nghttp2_hd_deflate_get_table_entry(nghttp2_hd_deflater * deflater, size_t idx);

c_proto size_t nghttp2_hd_deflate_get_dynamic_table_size(nghttp2_hd_deflater * deflater);

c_proto size_t nghttp2_hd_deflate_get_max_dynamic_table_size(nghttp2_hd_deflater * deflater);

c_fwd struct nghttp2_hd_inflater;

c_typedef struct nghttp2_hd_inflater nghttp2_hd_inflater;

c_proto int nghttp2_hd_inflate_new(nghttp2_hd_inflater * * inflater_ptr);

c_proto int nghttp2_hd_inflate_new2(nghttp2_hd_inflater * * inflater_ptr, nghttp2_mem * mem);

c_proto void nghttp2_hd_inflate_del(nghttp2_hd_inflater * inflater);

c_proto int nghttp2_hd_inflate_change_table_size(nghttp2_hd_inflater * inflater, size_t settings_max_dynamic_table_size);

c_enum { NGHTTP2_HD_INFLATE_NONE = 0, NGHTTP2_HD_INFLATE_FINAL = 1, NGHTTP2_HD_INFLATE_EMIT = 2 };

c_proto ssize_t nghttp2_hd_inflate_hd(nghttp2_hd_inflater * inflater, nghttp2_nv * nv_out, int * inflate_flags, uint8_t * in, size_t inlen, int in_final);

c_proto ssize_t nghttp2_hd_inflate_hd2(nghttp2_hd_inflater * inflater, nghttp2_nv * nv_out, int * inflate_flags, const uint8_t * in, size_t inlen, int in_final);

c_proto nghttp2_ssize nghttp2_hd_inflate_hd3(nghttp2_hd_inflater * inflater, nghttp2_nv * nv_out, int * inflate_flags, const uint8_t * in, size_t inlen, int in_final);

c_proto int nghttp2_hd_inflate_end_headers(nghttp2_hd_inflater * inflater);

c_proto size_t nghttp2_hd_inflate_get_num_table_entries(nghttp2_hd_inflater * inflater);

c_proto const nghttp2_nv * nghttp2_hd_inflate_get_table_entry(nghttp2_hd_inflater * inflater, size_t idx);

c_proto size_t nghttp2_hd_inflate_get_dynamic_table_size(nghttp2_hd_inflater * inflater);

c_proto size_t nghttp2_hd_inflate_get_max_dynamic_table_size(nghttp2_hd_inflater * inflater);

c_typedef struct {
  uint16_t fstate;
  uint8_t flags;
} nghttp2_hd_huff_decode_context;

c_fn static inline size_t nghttp2_huff_estimate_decode_length(size_t len) {
  return len * 8 / 5;
}

c_proto nghttp2_mem * nghttp2_mem_default(void);

c_proto void * nghttp2_mem_malloc(nghttp2_mem * mem, size_t size);

c_proto void nghttp2_mem_free(nghttp2_mem * mem, void * ptr);

c_typedef struct {
  uint8_t * begin;
  uint8_t * end;
  uint8_t * pos;
  uint8_t * last;
  uint8_t * mark;
} nghttp2_buf;

c_proto void nghttp2_buf_init(nghttp2_buf * buf);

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

c_proto int nghttp2_bufs_wrap_init(nghttp2_bufs * bufs, uint8_t * begin, size_t len, nghttp2_mem * mem);

c_proto int nghttp2_bufs_wrap_init2(nghttp2_bufs * bufs, const nghttp2_vec * vec, size_t veclen, nghttp2_mem * mem);

c_proto void nghttp2_bufs_wrap_free(nghttp2_bufs * bufs);

c_proto int nghttp2_bufs_add(nghttp2_bufs * bufs, const void * data, size_t len);

c_proto int nghttp2_bufs_addb(nghttp2_bufs * bufs, uint8_t b);

c_proto size_t nghttp2_bufs_len(nghttp2_bufs * bufs);

c_struct nghttp2_rcbuf {
  void * mem_user_data;
  nghttp2_free free;
  uint8_t * base;
  size_t len;
  int32_t ref;
};

c_proto int nghttp2_rcbuf_new(nghttp2_rcbuf * * rcbuf_ptr, size_t size, nghttp2_mem * mem);

c_proto int nghttp2_rcbuf_new2(nghttp2_rcbuf * * rcbuf_ptr, const uint8_t * src, size_t srclen, nghttp2_mem * mem);

c_enum {
  NGHTTP2_TOKEN__AUTHORITY = 0,
  NGHTTP2_TOKEN__METHOD = 1,
  NGHTTP2_TOKEN__PATH = 3,
  NGHTTP2_TOKEN__SCHEME = 5,
  NGHTTP2_TOKEN__STATUS = 7,
  NGHTTP2_TOKEN_ACCEPT_CHARSET = 14,
  NGHTTP2_TOKEN_ACCEPT_ENCODING = 15,
  NGHTTP2_TOKEN_ACCEPT_LANGUAGE = 16,
  NGHTTP2_TOKEN_ACCEPT_RANGES = 17,
  NGHTTP2_TOKEN_ACCEPT = 18,
  NGHTTP2_TOKEN_ACCESS_CONTROL_ALLOW_ORIGIN = 19,
  NGHTTP2_TOKEN_AGE = 20,
  NGHTTP2_TOKEN_ALLOW = 21,
  NGHTTP2_TOKEN_AUTHORIZATION = 22,
  NGHTTP2_TOKEN_CACHE_CONTROL = 23,
  NGHTTP2_TOKEN_CONTENT_DISPOSITION = 24,
  NGHTTP2_TOKEN_CONTENT_ENCODING = 25,
  NGHTTP2_TOKEN_CONTENT_LANGUAGE = 26,
  NGHTTP2_TOKEN_CONTENT_LENGTH = 27,
  NGHTTP2_TOKEN_CONTENT_LOCATION = 28,
  NGHTTP2_TOKEN_CONTENT_RANGE = 29,
  NGHTTP2_TOKEN_CONTENT_TYPE = 30,
  NGHTTP2_TOKEN_COOKIE = 31,
  NGHTTP2_TOKEN_DATE = 32,
  NGHTTP2_TOKEN_ETAG = 33,
  NGHTTP2_TOKEN_EXPECT = 34,
  NGHTTP2_TOKEN_EXPIRES = 35,
  NGHTTP2_TOKEN_FROM = 36,
  NGHTTP2_TOKEN_HOST = 37,
  NGHTTP2_TOKEN_IF_MATCH = 38,
  NGHTTP2_TOKEN_IF_MODIFIED_SINCE = 39,
  NGHTTP2_TOKEN_IF_NONE_MATCH = 40,
  NGHTTP2_TOKEN_IF_RANGE = 41,
  NGHTTP2_TOKEN_IF_UNMODIFIED_SINCE = 42,
  NGHTTP2_TOKEN_LAST_MODIFIED = 43,
  NGHTTP2_TOKEN_LINK = 44,
  NGHTTP2_TOKEN_LOCATION = 45,
  NGHTTP2_TOKEN_MAX_FORWARDS = 46,
  NGHTTP2_TOKEN_PROXY_AUTHENTICATE = 47,
  NGHTTP2_TOKEN_PROXY_AUTHORIZATION = 48,
  NGHTTP2_TOKEN_RANGE = 49,
  NGHTTP2_TOKEN_REFERER = 50,
  NGHTTP2_TOKEN_REFRESH = 51,
  NGHTTP2_TOKEN_RETRY_AFTER = 52,
  NGHTTP2_TOKEN_SERVER = 53,
  NGHTTP2_TOKEN_SET_COOKIE = 54,
  NGHTTP2_TOKEN_STRICT_TRANSPORT_SECURITY = 55,
  NGHTTP2_TOKEN_TRANSFER_ENCODING = 56,
  NGHTTP2_TOKEN_USER_AGENT = 57,
  NGHTTP2_TOKEN_VARY = 58,
  NGHTTP2_TOKEN_VIA = 59,
  NGHTTP2_TOKEN_WWW_AUTHENTICATE = 60,
  NGHTTP2_TOKEN_TE,
  NGHTTP2_TOKEN_CONNECTION,
  NGHTTP2_TOKEN_KEEP_ALIVE,
  NGHTTP2_TOKEN_PROXY_CONNECTION,
  NGHTTP2_TOKEN_UPGRADE,
  NGHTTP2_TOKEN__PROTOCOL,
  NGHTTP2_TOKEN_PRIORITY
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
  nghttp2_rcbuf name;
  nghttp2_rcbuf value;
  nghttp2_nv cnv;
  int32_t token;
  uint32_t hash;
} nghttp2_hd_static_entry;

c_typedef struct {
  nghttp2_hd_entry * * buffer;
  size_t mask;
  size_t first;
  size_t len;
} nghttp2_hd_ringbuf;

c_typedef enum { NGHTTP2_HD_OPCODE_NONE, NGHTTP2_HD_OPCODE_INDEXED, NGHTTP2_HD_OPCODE_NEWNAME, NGHTTP2_HD_OPCODE_INDNAME } nghttp2_hd_opcode;

c_typedef enum { NGHTTP2_HD_STATE_EXPECT_TABLE_SIZE, NGHTTP2_HD_STATE_INFLATE_START, NGHTTP2_HD_STATE_OPCODE, NGHTTP2_HD_STATE_READ_TABLE_SIZE, NGHTTP2_HD_STATE_READ_INDEX, NGHTTP2_HD_STATE_NEWNAME_CHECK_NAMELEN, NGHTTP2_HD_STATE_NEWNAME_READ_NAMELEN, NGHTTP2_HD_STATE_NEWNAME_READ_NAMEHUFF, NGHTTP2_HD_STATE_NEWNAME_READ_NAME, NGHTTP2_HD_STATE_CHECK_VALUELEN, NGHTTP2_HD_STATE_READ_VALUELEN, NGHTTP2_HD_STATE_READ_VALUEHUFF, NGHTTP2_HD_STATE_READ_VALUE } nghttp2_hd_inflate_state;

c_enum { NGHTTP2_HD_WITH_INDEXING, NGHTTP2_HD_WITHOUT_INDEXING, NGHTTP2_HD_NEVER_INDEXING };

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

c_proto void nghttp2_hd_entry_init(nghttp2_hd_entry * ent, nghttp2_hd_nv * nv);

c_proto void nghttp2_hd_entry_free(nghttp2_hd_entry * ent);

c_proto int nghttp2_hd_deflate_init(nghttp2_hd_deflater * deflater, nghttp2_mem * mem);

c_proto int nghttp2_hd_deflate_init2(nghttp2_hd_deflater * deflater, size_t max_deflate_dynamic_table_size, nghttp2_mem * mem);

c_proto void nghttp2_hd_deflate_free(nghttp2_hd_deflater * deflater);

c_proto int nghttp2_hd_deflate_hd_bufs(nghttp2_hd_deflater * deflater, nghttp2_bufs * bufs, const nghttp2_nv * nva, size_t nvlen);

c_proto int nghttp2_hd_inflate_init(nghttp2_hd_inflater * inflater, nghttp2_mem * mem);

c_proto void nghttp2_hd_inflate_free(nghttp2_hd_inflater * inflater);

c_proto nghttp2_ssize nghttp2_hd_inflate_hd_nv(nghttp2_hd_inflater * inflater, nghttp2_hd_nv * nv_out, int * inflate_flags, const uint8_t * in, size_t inlen, int in_final);

c_proto int nghttp2_hd_emit_indname_block(nghttp2_bufs * bufs, size_t index, const nghttp2_nv * nv, int indexing_mode);

c_proto int nghttp2_hd_emit_newname_block(nghttp2_bufs * bufs, const nghttp2_nv * nv, int indexing_mode);

c_proto int nghttp2_hd_emit_table_size(nghttp2_bufs * bufs, size_t table_size);

c_proto nghttp2_hd_nv nghttp2_hd_table_get(nghttp2_hd_context * context, size_t index);

c_proto nghttp2_ssize nghttp2_hd_decode_length(uint32_t * res, size_t * shift_ptr, int * fin, uint32_t initial, size_t shift, uint8_t * in, uint8_t * last, size_t prefix);

c_proto size_t nghttp2_hd_huff_encode_count(const uint8_t * src, size_t len);

c_proto int nghttp2_hd_huff_encode(nghttp2_bufs * bufs, const uint8_t * src, size_t srclen);

c_proto void nghttp2_hd_huff_decode_context_init(nghttp2_hd_huff_decode_context * ctx);

c_proto nghttp2_ssize nghttp2_hd_huff_decode(nghttp2_hd_huff_decode_context * ctx, nghttp2_buf * buf, const uint8_t * src, size_t srclen, int fin);

c_proto int nghttp2_hd_huff_decode_failure_state(nghttp2_hd_huff_decode_context * ctx);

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

c_global extern const uint8_t nghttp2_downcase_tbl[];

c_fn static inline uint8_t nghttp2_downcase_byte(uint8_t c) {
  return nghttp2_downcase_tbl[c];
}

c_proto uint8_t * nghttp2_cpymem(uint8_t * dest, const void * src, size_t len);

c_global static const nghttp2_hd_static_entry static_table[61] = {
  { { 0, 0, (uint8_t *)(":authority"), ((sizeof(((":authority")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)(":authority"), (uint8_t *)(""), ((sizeof(((":authority")))) - 1), ((sizeof((("")))) - 1), 0 }, 0, 3153725150U }, { { 0, 0, (uint8_t *)(":method"), ((sizeof(((":method")))) - 1), -1 }, { 0, 0, (uint8_t *)("GET"), ((sizeof((("GET")))) - 1), -1 }, { (uint8_t *)(":method"), (uint8_t *)("GET"), ((sizeof(((":method")))) - 1), ((sizeof((("GET")))) - 1), 0 }, 1, 695666056U }, { { 0, 0, (uint8_t *)(":method"), ((sizeof(((":method")))) - 1), -1 }, { 0, 0, (uint8_t *)("POST"), ((sizeof((("POST")))) - 1), -1 }, { (uint8_t *)(":method"), (uint8_t *)("POST"), ((sizeof(((":method")))) - 1), ((sizeof((("POST")))) - 1), 0 }, 1, 695666056U }, { { 0, 0, (uint8_t *)(":path"), ((sizeof(((":path")))) - 1), -1 }, { 0, 0, (uint8_t *)("/"), ((sizeof((("/")))) - 1), -1 }, { (uint8_t *)(":path"), (uint8_t *)("/"), ((sizeof(((":path")))) - 1), ((sizeof((("/")))) - 1), 0 }, 3, 3292848686U }, { { 0, 0, (uint8_t *)(":path"), ((sizeof(((":path")))) - 1), -1 }, { 0, 0, (uint8_t *)("/index.html"), ((sizeof((("/index.html")))) - 1), -1 }, { (uint8_t *)(":path"), (uint8_t *)("/index.html"), ((sizeof(((":path")))) - 1), ((sizeof((("/index.html")))) - 1), 0 }, 3, 3292848686U }, { { 0, 0, (uint8_t *)(":scheme"), ((sizeof(((":scheme")))) - 1), -1 }, { 0, 0, (uint8_t *)("http"), ((sizeof((("http")))) - 1), -1 }, { (uint8_t *)(":scheme"), (uint8_t *)("http"), ((sizeof(((":scheme")))) - 1), ((sizeof((("http")))) - 1), 0 }, 5, 2510477674U }, { { 0, 0, (uint8_t *)(":scheme"), ((sizeof(((":scheme")))) - 1), -1 }, { 0, 0, (uint8_t *)("https"), ((sizeof((("https")))) - 1), -1 }, { (uint8_t *)(":scheme"), (uint8_t *)("https"), ((sizeof(((":scheme")))) - 1), ((sizeof((("https")))) - 1), 0 }, 5, 2510477674U }, { { 0, 0, (uint8_t *)(":status"), ((sizeof(((":status")))) - 1), -1 }, { 0, 0, (uint8_t *)("200"), ((sizeof((("200")))) - 1), -1 }, { (uint8_t *)(":status"), (uint8_t *)("200"), ((sizeof(((":status")))) - 1), ((sizeof((("200")))) - 1), 0 }, 7, 4000288983U },
  { { 0, 0, (uint8_t *)(":status"), ((sizeof(((":status")))) - 1), -1 }, { 0, 0, (uint8_t *)("204"), ((sizeof((("204")))) - 1), -1 }, { (uint8_t *)(":status"), (uint8_t *)("204"), ((sizeof(((":status")))) - 1), ((sizeof((("204")))) - 1), 0 }, 7, 4000288983U }, { { 0, 0, (uint8_t *)(":status"), ((sizeof(((":status")))) - 1), -1 }, { 0, 0, (uint8_t *)("206"), ((sizeof((("206")))) - 1), -1 }, { (uint8_t *)(":status"), (uint8_t *)("206"), ((sizeof(((":status")))) - 1), ((sizeof((("206")))) - 1), 0 }, 7, 4000288983U }, { { 0, 0, (uint8_t *)(":status"), ((sizeof(((":status")))) - 1), -1 }, { 0, 0, (uint8_t *)("304"), ((sizeof((("304")))) - 1), -1 }, { (uint8_t *)(":status"), (uint8_t *)("304"), ((sizeof(((":status")))) - 1), ((sizeof((("304")))) - 1), 0 }, 7, 4000288983U }, { { 0, 0, (uint8_t *)(":status"), ((sizeof(((":status")))) - 1), -1 }, { 0, 0, (uint8_t *)("400"), ((sizeof((("400")))) - 1), -1 }, { (uint8_t *)(":status"), (uint8_t *)("400"), ((sizeof(((":status")))) - 1), ((sizeof((("400")))) - 1), 0 }, 7, 4000288983U }, { { 0, 0, (uint8_t *)(":status"), ((sizeof(((":status")))) - 1), -1 }, { 0, 0, (uint8_t *)("404"), ((sizeof((("404")))) - 1), -1 }, { (uint8_t *)(":status"), (uint8_t *)("404"), ((sizeof(((":status")))) - 1), ((sizeof((("404")))) - 1), 0 }, 7, 4000288983U }, { { 0, 0, (uint8_t *)(":status"), ((sizeof(((":status")))) - 1), -1 }, { 0, 0, (uint8_t *)("500"), ((sizeof((("500")))) - 1), -1 }, { (uint8_t *)(":status"), (uint8_t *)("500"), ((sizeof(((":status")))) - 1), ((sizeof((("500")))) - 1), 0 }, 7, 4000288983U }, { { 0, 0, (uint8_t *)("accept-charset"), ((sizeof((("accept-charset")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("accept-charset"), (uint8_t *)(""), ((sizeof((("accept-charset")))) - 1), ((sizeof((("")))) - 1), 0 }, 14, 3664010344U }, { { 0, 0, (uint8_t *)("accept-encoding"), ((sizeof((("accept-encoding")))) - 1), -1 }, { 0, 0, (uint8_t *)("gzip, deflate"), ((sizeof((("gzip, deflate")))) - 1), -1 }, { (uint8_t *)("accept-encoding"), (uint8_t *)("gzip, deflate"), ((sizeof((("accept-encoding")))) - 1), ((sizeof((("gzip, deflate")))) - 1), 0 }, 15, 3379649177U },
  { { 0, 0, (uint8_t *)("accept-language"), ((sizeof((("accept-language")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("accept-language"), (uint8_t *)(""), ((sizeof((("accept-language")))) - 1), ((sizeof((("")))) - 1), 0 }, 16, 1979086614U }, { { 0, 0, (uint8_t *)("accept-ranges"), ((sizeof((("accept-ranges")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("accept-ranges"), (uint8_t *)(""), ((sizeof((("accept-ranges")))) - 1), ((sizeof((("")))) - 1), 0 }, 17, 1713753958U }, { { 0, 0, (uint8_t *)("accept"), ((sizeof((("accept")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("accept"), (uint8_t *)(""), ((sizeof((("accept")))) - 1), ((sizeof((("")))) - 1), 0 }, 18, 136609321U }, { { 0, 0, (uint8_t *)("access-control-allow-origin"), ((sizeof((("access-control-allow-origin")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("access-control-allow-origin"), (uint8_t *)(""), ((sizeof((("access-control-allow-origin")))) - 1), ((sizeof((("")))) - 1), 0 }, 19, 2710797292U }, { { 0, 0, (uint8_t *)("age"), ((sizeof((("age")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("age"), (uint8_t *)(""), ((sizeof((("age")))) - 1), ((sizeof((("")))) - 1), 0 }, 20, 742476188U }, { { 0, 0, (uint8_t *)("allow"), ((sizeof((("allow")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("allow"), (uint8_t *)(""), ((sizeof((("allow")))) - 1), ((sizeof((("")))) - 1), 0 }, 21, 2930878514U }, { { 0, 0, (uint8_t *)("authorization"), ((sizeof((("authorization")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("authorization"), (uint8_t *)(""), ((sizeof((("authorization")))) - 1), ((sizeof((("")))) - 1), 0 }, 22, 2436257726U }, { { 0, 0, (uint8_t *)("cache-control"), ((sizeof((("cache-control")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("cache-control"), (uint8_t *)(""), ((sizeof((("cache-control")))) - 1), ((sizeof((("")))) - 1), 0 }, 23, 1355326669U },
  { { 0, 0, (uint8_t *)("content-disposition"), ((sizeof((("content-disposition")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("content-disposition"), (uint8_t *)(""), ((sizeof((("content-disposition")))) - 1), ((sizeof((("")))) - 1), 0 }, 24, 3889184348U }, { { 0, 0, (uint8_t *)("content-encoding"), ((sizeof((("content-encoding")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("content-encoding"), (uint8_t *)(""), ((sizeof((("content-encoding")))) - 1), ((sizeof((("")))) - 1), 0 }, 25, 65203592U }, { { 0, 0, (uint8_t *)("content-language"), ((sizeof((("content-language")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("content-language"), (uint8_t *)(""), ((sizeof((("content-language")))) - 1), ((sizeof((("")))) - 1), 0 }, 26, 24973587U }, { { 0, 0, (uint8_t *)("content-length"), ((sizeof((("content-length")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("content-length"), (uint8_t *)(""), ((sizeof((("content-length")))) - 1), ((sizeof((("")))) - 1), 0 }, 27, 1308181789U }, { { 0, 0, (uint8_t *)("content-location"), ((sizeof((("content-location")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("content-location"), (uint8_t *)(""), ((sizeof((("content-location")))) - 1), ((sizeof((("")))) - 1), 0 }, 28, 2302364718U }, { { 0, 0, (uint8_t *)("content-range"), ((sizeof((("content-range")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("content-range"), (uint8_t *)(""), ((sizeof((("content-range")))) - 1), ((sizeof((("")))) - 1), 0 }, 29, 3555523146U }, { { 0, 0, (uint8_t *)("content-type"), ((sizeof((("content-type")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("content-type"), (uint8_t *)(""), ((sizeof((("content-type")))) - 1), ((sizeof((("")))) - 1), 0 }, 30, 4244048277U }, { { 0, 0, (uint8_t *)("cookie"), ((sizeof((("cookie")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("cookie"), (uint8_t *)(""), ((sizeof((("cookie")))) - 1), ((sizeof((("")))) - 1), 0 }, 31, 2007449791U },
  { { 0, 0, (uint8_t *)("date"), ((sizeof((("date")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("date"), (uint8_t *)(""), ((sizeof((("date")))) - 1), ((sizeof((("")))) - 1), 0 }, 32, 3564297305U }, { { 0, 0, (uint8_t *)("etag"), ((sizeof((("etag")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("etag"), (uint8_t *)(""), ((sizeof((("etag")))) - 1), ((sizeof((("")))) - 1), 0 }, 33, 113792960U }, { { 0, 0, (uint8_t *)("expect"), ((sizeof((("expect")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("expect"), (uint8_t *)(""), ((sizeof((("expect")))) - 1), ((sizeof((("")))) - 1), 0 }, 34, 2530896728U }, { { 0, 0, (uint8_t *)("expires"), ((sizeof((("expires")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("expires"), (uint8_t *)(""), ((sizeof((("expires")))) - 1), ((sizeof((("")))) - 1), 0 }, 35, 1049544579U }, { { 0, 0, (uint8_t *)("from"), ((sizeof((("from")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("from"), (uint8_t *)(""), ((sizeof((("from")))) - 1), ((sizeof((("")))) - 1), 0 }, 36, 2513272949U }, { { 0, 0, (uint8_t *)("host"), ((sizeof((("host")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("host"), (uint8_t *)(""), ((sizeof((("host")))) - 1), ((sizeof((("")))) - 1), 0 }, 37, 2952701295U }, { { 0, 0, (uint8_t *)("if-match"), ((sizeof((("if-match")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("if-match"), (uint8_t *)(""), ((sizeof((("if-match")))) - 1), ((sizeof((("")))) - 1), 0 }, 38, 3597694698U }, { { 0, 0, (uint8_t *)("if-modified-since"), ((sizeof((("if-modified-since")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("if-modified-since"), (uint8_t *)(""), ((sizeof((("if-modified-since")))) - 1), ((sizeof((("")))) - 1), 0 }, 39, 2213050793U },
  { { 0, 0, (uint8_t *)("if-none-match"), ((sizeof((("if-none-match")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("if-none-match"), (uint8_t *)(""), ((sizeof((("if-none-match")))) - 1), ((sizeof((("")))) - 1), 0 }, 40, 2536202615U }, { { 0, 0, (uint8_t *)("if-range"), ((sizeof((("if-range")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("if-range"), (uint8_t *)(""), ((sizeof((("if-range")))) - 1), ((sizeof((("")))) - 1), 0 }, 41, 2340978238U }, { { 0, 0, (uint8_t *)("if-unmodified-since"), ((sizeof((("if-unmodified-since")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("if-unmodified-since"), (uint8_t *)(""), ((sizeof((("if-unmodified-since")))) - 1), ((sizeof((("")))) - 1), 0 }, 42, 3794814858U }, { { 0, 0, (uint8_t *)("last-modified"), ((sizeof((("last-modified")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("last-modified"), (uint8_t *)(""), ((sizeof((("last-modified")))) - 1), ((sizeof((("")))) - 1), 0 }, 43, 3226950251U }, { { 0, 0, (uint8_t *)("link"), ((sizeof((("link")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("link"), (uint8_t *)(""), ((sizeof((("link")))) - 1), ((sizeof((("")))) - 1), 0 }, 44, 232457833U }, { { 0, 0, (uint8_t *)("location"), ((sizeof((("location")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("location"), (uint8_t *)(""), ((sizeof((("location")))) - 1), ((sizeof((("")))) - 1), 0 }, 45, 200649126U }, { { 0, 0, (uint8_t *)("max-forwards"), ((sizeof((("max-forwards")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("max-forwards"), (uint8_t *)(""), ((sizeof((("max-forwards")))) - 1), ((sizeof((("")))) - 1), 0 }, 46, 1826162134U }, { { 0, 0, (uint8_t *)("proxy-authenticate"), ((sizeof((("proxy-authenticate")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("proxy-authenticate"), (uint8_t *)(""), ((sizeof((("proxy-authenticate")))) - 1), ((sizeof((("")))) - 1), 0 }, 47, 2709445359U },
  { { 0, 0, (uint8_t *)("proxy-authorization"), ((sizeof((("proxy-authorization")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("proxy-authorization"), (uint8_t *)(""), ((sizeof((("proxy-authorization")))) - 1), ((sizeof((("")))) - 1), 0 }, 48, 2686392507U }, { { 0, 0, (uint8_t *)("range"), ((sizeof((("range")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("range"), (uint8_t *)(""), ((sizeof((("range")))) - 1), ((sizeof((("")))) - 1), 0 }, 49, 4208725202U }, { { 0, 0, (uint8_t *)("referer"), ((sizeof((("referer")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("referer"), (uint8_t *)(""), ((sizeof((("referer")))) - 1), ((sizeof((("")))) - 1), 0 }, 50, 3969579366U }, { { 0, 0, (uint8_t *)("refresh"), ((sizeof((("refresh")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("refresh"), (uint8_t *)(""), ((sizeof((("refresh")))) - 1), ((sizeof((("")))) - 1), 0 }, 51, 3572655668U }, { { 0, 0, (uint8_t *)("retry-after"), ((sizeof((("retry-after")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("retry-after"), (uint8_t *)(""), ((sizeof((("retry-after")))) - 1), ((sizeof((("")))) - 1), 0 }, 52, 3336180598U }, { { 0, 0, (uint8_t *)("server"), ((sizeof((("server")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("server"), (uint8_t *)(""), ((sizeof((("server")))) - 1), ((sizeof((("")))) - 1), 0 }, 53, 1085029842U }, { { 0, 0, (uint8_t *)("set-cookie"), ((sizeof((("set-cookie")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("set-cookie"), (uint8_t *)(""), ((sizeof((("set-cookie")))) - 1), ((sizeof((("")))) - 1), 0 }, 54, 1848371000U }, { { 0, 0, (uint8_t *)("strict-transport-security"), ((sizeof((("strict-transport-security")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("strict-transport-security"), (uint8_t *)(""), ((sizeof((("strict-transport-security")))) - 1), ((sizeof((("")))) - 1), 0 }, 55, 4138147361U },
  { { 0, 0, (uint8_t *)("transfer-encoding"), ((sizeof((("transfer-encoding")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("transfer-encoding"), (uint8_t *)(""), ((sizeof((("transfer-encoding")))) - 1), ((sizeof((("")))) - 1), 0 }, 56, 3719590988U }, { { 0, 0, (uint8_t *)("user-agent"), ((sizeof((("user-agent")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("user-agent"), (uint8_t *)(""), ((sizeof((("user-agent")))) - 1), ((sizeof((("")))) - 1), 0 }, 57, 606444526U }, { { 0, 0, (uint8_t *)("vary"), ((sizeof((("vary")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("vary"), (uint8_t *)(""), ((sizeof((("vary")))) - 1), ((sizeof((("")))) - 1), 0 }, 58, 1085005381U }, { { 0, 0, (uint8_t *)("via"), ((sizeof((("via")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("via"), (uint8_t *)(""), ((sizeof((("via")))) - 1), ((sizeof((("")))) - 1), 0 }, 59, 1762798611U }, { { 0, 0, (uint8_t *)("www-authenticate"), ((sizeof((("www-authenticate")))) - 1), -1 }, { 0, 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, { (uint8_t *)("www-authenticate"), (uint8_t *)(""), ((sizeof((("www-authenticate")))) - 1), ((sizeof((("")))) - 1), 0 }, 60, 779865858U }
};

c_fn static int memeq(const void * s1, const void * s2, size_t n) {
  return memcmp(s1, s2, n) == 0;
}

c_fn static int32_t lookup_token(const uint8_t * name, size_t namelen) {
  switch (namelen) {
  case 2:
    switch (name[1]) {
    case 'e':
      if (memeq("t", name, 1)) {
        return NGHTTP2_TOKEN_TE;
      }
    break;
    }
  break;
  case 3:
    switch (name[2]) {
    case 'a':
      if (memeq("vi", name, 2)) {
        return NGHTTP2_TOKEN_VIA;
      }
    break;
    case 'e':
      if (memeq("ag", name, 2)) {
        return NGHTTP2_TOKEN_AGE;
      }
    break;
    }
  break;
  case 4:
    switch (name[3]) {
    case 'e':
      if (memeq("dat", name, 3)) {
        return NGHTTP2_TOKEN_DATE;
      }
    break;
    case 'g':
      if (memeq("eta", name, 3)) {
        return NGHTTP2_TOKEN_ETAG;
      }
    break;
    case 'k':
      if (memeq("lin", name, 3)) {
        return NGHTTP2_TOKEN_LINK;
      }
    break;
    case 'm':
      if (memeq("fro", name, 3)) {
        return NGHTTP2_TOKEN_FROM;
      }
    break;
    case 't':
      if (memeq("hos", name, 3)) {
        return NGHTTP2_TOKEN_HOST;
      }
    break;
    case 'y':
      if (memeq("var", name, 3)) {
        return NGHTTP2_TOKEN_VARY;
      }
    break;
    }
  break;
  case 5:
    switch (name[4]) {
    case 'e':
      if (memeq("rang", name, 4)) {
        return NGHTTP2_TOKEN_RANGE;
      }
    break;
    case 'h':
      if (memeq(":pat", name, 4)) {
        return NGHTTP2_TOKEN__PATH;
      }
    break;
    case 'w':
      if (memeq("allo", name, 4)) {
        return NGHTTP2_TOKEN_ALLOW;
      }
    break;
    }
  break;
  case 6:
    switch (name[5]) {
    case 'e':
      if (memeq("cooki", name, 5)) {
        return NGHTTP2_TOKEN_COOKIE;
      }
    break;
    case 'r':
      if (memeq("serve", name, 5)) {
        return NGHTTP2_TOKEN_SERVER;
      }
    break;
    case 't':
      if (memeq("accep", name, 5)) {
        return NGHTTP2_TOKEN_ACCEPT;
      }
    if (memeq("expec", name, 5)) {
      return NGHTTP2_TOKEN_EXPECT;
    }
    break;
    }
  break;
  case 7:
    switch (name[6]) {
    case 'd':
      if (memeq(":metho", name, 6)) {
        return NGHTTP2_TOKEN__METHOD;
      }
    break;
    case 'e':
      if (memeq(":schem", name, 6)) {
        return NGHTTP2_TOKEN__SCHEME;
      }
    if (memeq("upgrad", name, 6)) {
      return NGHTTP2_TOKEN_UPGRADE;
    }
    break;
    case 'h':
      if (memeq("refres", name, 6)) {
        return NGHTTP2_TOKEN_REFRESH;
      }
    break;
    case 'r':
      if (memeq("refere", name, 6)) {
        return NGHTTP2_TOKEN_REFERER;
      }
    break;
    case 's':
      if (memeq(":statu", name, 6)) {
        return NGHTTP2_TOKEN__STATUS;
      }
    if (memeq("expire", name, 6)) {
      return NGHTTP2_TOKEN_EXPIRES;
    }
    break;
    }
  break;
  case 8:
    switch (name[7]) {
    case 'e':
      if (memeq("if-rang", name, 7)) {
        return NGHTTP2_TOKEN_IF_RANGE;
      }
    break;
    case 'h':
      if (memeq("if-matc", name, 7)) {
        return NGHTTP2_TOKEN_IF_MATCH;
      }
    break;
    case 'n':
      if (memeq("locatio", name, 7)) {
        return NGHTTP2_TOKEN_LOCATION;
      }
    break;
    case 'y':
      if (memeq("priorit", name, 7)) {
        return NGHTTP2_TOKEN_PRIORITY;
      }
    break;
    }
  break;
  case 9:
    switch (name[8]) {
    case 'l':
      if (memeq(":protoco", name, 8)) {
        return NGHTTP2_TOKEN__PROTOCOL;
      }
    break;
    }
  break;
  case 10:
    switch (name[9]) {
    case 'e':
      if (memeq("keep-aliv", name, 9)) {
        return NGHTTP2_TOKEN_KEEP_ALIVE;
      }
    if (memeq("set-cooki", name, 9)) {
      return NGHTTP2_TOKEN_SET_COOKIE;
    }
    break;
    case 'n':
      if (memeq("connectio", name, 9)) {
        return NGHTTP2_TOKEN_CONNECTION;
      }
    break;
    case 't':
      if (memeq("user-agen", name, 9)) {
        return NGHTTP2_TOKEN_USER_AGENT;
      }
    break;
    case 'y':
      if (memeq(":authorit", name, 9)) {
        return NGHTTP2_TOKEN__AUTHORITY;
      }
    break;
    }
  break;
  case 11:
    switch (name[10]) {
    case 'r':
      if (memeq("retry-afte", name, 10)) {
        return NGHTTP2_TOKEN_RETRY_AFTER;
      }
    break;
    }
  break;
  case 12:
    switch (name[11]) {
    case 'e':
      if (memeq("content-typ", name, 11)) {
        return NGHTTP2_TOKEN_CONTENT_TYPE;
      }
    break;
    case 's':
      if (memeq("max-forward", name, 11)) {
        return NGHTTP2_TOKEN_MAX_FORWARDS;
      }
    break;
    }
  break;
  case 13:
    switch (name[12]) {
    case 'd':
      if (memeq("last-modifie", name, 12)) {
        return NGHTTP2_TOKEN_LAST_MODIFIED;
      }
    break;
    case 'e':
      if (memeq("content-rang", name, 12)) {
        return NGHTTP2_TOKEN_CONTENT_RANGE;
      }
    break;
    case 'h':
      if (memeq("if-none-matc", name, 12)) {
        return NGHTTP2_TOKEN_IF_NONE_MATCH;
      }
    break;
    case 'l':
      if (memeq("cache-contro", name, 12)) {
        return NGHTTP2_TOKEN_CACHE_CONTROL;
      }
    break;
    case 'n':
      if (memeq("authorizatio", name, 12)) {
        return NGHTTP2_TOKEN_AUTHORIZATION;
      }
    break;
    case 's':
      if (memeq("accept-range", name, 12)) {
        return NGHTTP2_TOKEN_ACCEPT_RANGES;
      }
    break;
    }
  break;
  case 14:
    switch (name[13]) {
    case 'h':
      if (memeq("content-lengt", name, 13)) {
        return NGHTTP2_TOKEN_CONTENT_LENGTH;
      }
    break;
    case 't':
      if (memeq("accept-charse", name, 13)) {
        return NGHTTP2_TOKEN_ACCEPT_CHARSET;
      }
    break;
    }
  break;
  case 15:
    switch (name[14]) {
    case 'e':
      if (memeq("accept-languag", name, 14)) {
        return NGHTTP2_TOKEN_ACCEPT_LANGUAGE;
      }
    break;
    case 'g':
      if (memeq("accept-encodin", name, 14)) {
        return NGHTTP2_TOKEN_ACCEPT_ENCODING;
      }
    break;
    }
  break;
  case 16:
    switch (name[15]) {
    case 'e':
      if (memeq("content-languag", name, 15)) {
        return NGHTTP2_TOKEN_CONTENT_LANGUAGE;
      }
    if (memeq("www-authenticat", name, 15)) {
      return NGHTTP2_TOKEN_WWW_AUTHENTICATE;
    }
    break;
    case 'g':
      if (memeq("content-encodin", name, 15)) {
        return NGHTTP2_TOKEN_CONTENT_ENCODING;
      }
    break;
    case 'n':
      if (memeq("content-locatio", name, 15)) {
        return NGHTTP2_TOKEN_CONTENT_LOCATION;
      }
    if (memeq("proxy-connectio", name, 15)) {
      return NGHTTP2_TOKEN_PROXY_CONNECTION;
    }
    break;
    }
  break;
  case 17:
    switch (name[16]) {
    case 'e':
      if (memeq("if-modified-sinc", name, 16)) {
        return NGHTTP2_TOKEN_IF_MODIFIED_SINCE;
      }
    break;
    case 'g':
      if (memeq("transfer-encodin", name, 16)) {
        return NGHTTP2_TOKEN_TRANSFER_ENCODING;
      }
    break;
    }
  break;
  case 18:
    switch (name[17]) {
    case 'e':
      if (memeq("proxy-authenticat", name, 17)) {
        return NGHTTP2_TOKEN_PROXY_AUTHENTICATE;
      }
    break;
    }
  break;
  case 19:
    switch (name[18]) {
    case 'e':
      if (memeq("if-unmodified-sinc", name, 18)) {
        return NGHTTP2_TOKEN_IF_UNMODIFIED_SINCE;
      }
    break;
    case 'n':
      if (memeq("content-dispositio", name, 18)) {
        return NGHTTP2_TOKEN_CONTENT_DISPOSITION;
      }
    if (memeq("proxy-authorizatio", name, 18)) {
      return NGHTTP2_TOKEN_PROXY_AUTHORIZATION;
    }
    break;
    }
  break;
  case 25:
    switch (name[24]) {
    case 'y':
      if (memeq("strict-transport-securit", name, 24)) {
        return NGHTTP2_TOKEN_STRICT_TRANSPORT_SECURITY;
      }
    break;
    }
  break;
  case 27:
    switch (name[26]) {
    case 'n':
      if (memeq("access-control-allow-origi", name, 26)) {
        return NGHTTP2_TOKEN_ACCESS_CONTROL_ALLOW_ORIGIN;
      }
    break;
    }
  break;
  }
  return -1;
}

c_fn void nghttp2_hd_entry_init(nghttp2_hd_entry * ent, nghttp2_hd_nv * nv) {
  *ent = (nghttp2_hd_entry){ *nv, { nv->name->base, nv->value->base, nv->name->len, nv->value->len, nv->flags }, 0, 0, 0 };
  nghttp2_rcbuf_incref(ent->nv.name);
  nghttp2_rcbuf_incref(ent->nv.value);
}

c_fn void nghttp2_hd_entry_free(nghttp2_hd_entry * ent) {
  nghttp2_rcbuf_decref(ent->nv.value);
  nghttp2_rcbuf_decref(ent->nv.name);
}

c_fn static int name_eq(const nghttp2_hd_nv * a, const nghttp2_nv * b) {
  return a->name->len == b->namelen && memeq(a->name->base, b->name, b->namelen);
}

c_fn static int value_eq(const nghttp2_hd_nv * a, const nghttp2_nv * b) {
  return a->value->len == b->valuelen && memeq(a->value->base, b->value, b->valuelen);
}

c_fn static uint32_t name_hash(const nghttp2_nv * nv) {
  uint32_t h = 2166136261U;
  size_t i;
  for (i = 0; i < nv->namelen; ++i) {
    h ^= nv->name[i];
    h += (h << 1) + (h << 4) + (h << 7) + (h << 8) + (h << 24);
  }
  return h;
}

c_fn static void hd_map_init(nghttp2_hd_map * map) {
  *map = (nghttp2_hd_map){ { 0 } };
}

c_fn static void hd_map_insert(nghttp2_hd_map * map, nghttp2_hd_entry * ent) {
  nghttp2_hd_entry * * bucket;
  bucket = &map->table[ent->hash & (128 - 1)];
  if (*bucket == ((void *)0)) {
    *bucket = ent;
    return;
  }
  ent->next = *bucket;
  *bucket = ent;
}

c_fn static nghttp2_hd_entry * hd_map_find(nghttp2_hd_map * map, int * exact_match, const nghttp2_nv * nv, int32_t token, uint32_t hash, int name_only) {
  nghttp2_hd_entry * p;
  nghttp2_hd_entry * res = ((void *)0);
  *exact_match = 0;
  for (p = map->table[hash & (128 - 1)]; p; p = p->next) {
    if (token != p->nv.token || (token == -1 && (hash != p->hash || !name_eq(&p->nv, nv)))) {
      continue;
    }
    if (!res) {
      res = p;
      if (name_only) {
        break;
      }
    }
    if (value_eq(&p->nv, nv)) {
      res = p;
      *exact_match = 1;
      break;
    }
  }
  return res;
}

c_fn static void hd_map_remove(nghttp2_hd_map * map, nghttp2_hd_entry * ent) {
  nghttp2_hd_entry * * dst;
  dst = &map->table[ent->hash & (128 - 1)];
  for (; *dst; dst = &(*dst)->next) {
    if (*dst != ent) {
      continue;
    }
    *dst = ent->next;
    ent->next = ((void *)0);
    return;
  }
}

c_fn static int hd_ringbuf_init(nghttp2_hd_ringbuf * ringbuf, size_t bufsize, nghttp2_mem * mem) {
  size_t size;
  const size_t max_size = (18446744073709551615UL) / (sizeof(nghttp2_hd_entry *));
  if (bufsize > max_size) {
    return NGHTTP2_ERR_NOMEM;
  }
  for (size = 1; size < bufsize; size <<= 1)
    ;
  if (size > max_size) {
    return NGHTTP2_ERR_NOMEM;
  }
  ringbuf->buffer = nghttp2_mem_malloc(mem, (sizeof(nghttp2_hd_entry *)) * size);
  if (ringbuf->buffer == ((void *)0)) {
    return NGHTTP2_ERR_NOMEM;
  }
  ringbuf->mask = size - 1;
  ringbuf->first = 0;
  ringbuf->len = 0;
  return 0;
}

c_fn static nghttp2_hd_entry * hd_ringbuf_get(nghttp2_hd_ringbuf * ringbuf, size_t idx) {
  ((void)(sizeof(((idx < ringbuf->len) ? 1 : 0))), __c_stmt_expr({ if (idx < ringbuf->len) { } else __assert_fail("idx < ringbuf->len", __FILE__, 639, __PRETTY_FUNCTION__); }));
  return ringbuf->buffer[(ringbuf->first + idx) & ringbuf->mask];
}

c_fn static int hd_ringbuf_reserve(nghttp2_hd_ringbuf * ringbuf, size_t bufsize, nghttp2_mem * mem) {
  size_t i;
  size_t size;
  nghttp2_hd_entry * * buffer;
  if (ringbuf->mask + 1 >= bufsize) {
    return 0;
  }
  for (size = 1; size < bufsize; size <<= 1)
    ;
  buffer = nghttp2_mem_malloc(mem, (sizeof(nghttp2_hd_entry *)) * size);
  if (buffer == ((void *)0)) {
    return NGHTTP2_ERR_NOMEM;
  }
  for (i = 0; i < ringbuf->len; ++i) {
    buffer[i] = hd_ringbuf_get(ringbuf, i);
  }
  nghttp2_mem_free(mem, ringbuf->buffer);
  ringbuf->buffer = buffer;
  ringbuf->mask = size - 1;
  ringbuf->first = 0;
  return 0;
}

c_fn static void hd_ringbuf_free(nghttp2_hd_ringbuf * ringbuf, nghttp2_mem * mem) {
  size_t i;
  if (ringbuf == ((void *)0)) {
    return;
  }
  for (i = 0; i < ringbuf->len; ++i) {
    nghttp2_hd_entry * ent = hd_ringbuf_get(ringbuf, i);
    nghttp2_hd_entry_free(ent);
    nghttp2_mem_free(mem, ent);
  }
  nghttp2_mem_free(mem, ringbuf->buffer);
}

c_fn static int hd_ringbuf_push_front(nghttp2_hd_ringbuf * ringbuf, nghttp2_hd_entry * ent, nghttp2_mem * mem) {
  int rv;
  rv = hd_ringbuf_reserve(ringbuf, ringbuf->len + 1, mem);
  if (rv != 0) {
    return rv;
  }
  ringbuf->buffer[.-ringbuf->first & ringbuf->mask] = ent;
  ++ringbuf->len;
  return 0;
}

c_fn static void hd_ringbuf_pop_back(nghttp2_hd_ringbuf * ringbuf) {
  ((void)(sizeof(((ringbuf->len > 0) ? 1 : 0))), __c_stmt_expr({ if (ringbuf->len > 0) { } else __assert_fail("ringbuf->len > 0", __FILE__, 699, __PRETTY_FUNCTION__); }));
  .-ringbuf->len;
}

c_fn static int hd_context_init(nghttp2_hd_context * context, nghttp2_mem * mem) {
  int rv;
  context->mem = mem;
  context->bad = 0;
  context->hd_table_bufsize_max = (1 << 12);
  rv = hd_ringbuf_init(&context->hd_table, context->hd_table_bufsize_max / 32, mem);
  if (rv != 0) {
    return rv;
  }
  context->hd_table_bufsize = 0;
  context->next_seq = 0;
  return 0;
}

c_fn static void hd_context_free(nghttp2_hd_context * context) {
  hd_ringbuf_free(&context->hd_table, context->mem);
}

c_fn int nghttp2_hd_deflate_init(nghttp2_hd_deflater * deflater, nghttp2_mem * mem) {
  return nghttp2_hd_deflate_init2(deflater, (1 << 12), mem);
}

c_fn int nghttp2_hd_deflate_init2(nghttp2_hd_deflater * deflater, size_t max_deflate_dynamic_table_size, nghttp2_mem * mem) {
  int rv;
  rv = hd_context_init(&deflater->ctx, mem);
  if (rv != 0) {
    return rv;
  }
  hd_map_init(&deflater->map);
  if (max_deflate_dynamic_table_size < (1 << 12)) {
    deflater->notify_table_size_change = 1;
    deflater->ctx.hd_table_bufsize_max = max_deflate_dynamic_table_size;
  } else {
    deflater->notify_table_size_change = 0;
  }
  deflater->deflate_hd_table_bufsize_max = max_deflate_dynamic_table_size;
  deflater->min_hd_table_bufsize_max = (4294967295U);
  return 0;
}

c_fn int nghttp2_hd_inflate_init(nghttp2_hd_inflater * inflater, nghttp2_mem * mem) {
  int rv;
  rv = hd_context_init(&inflater->ctx, mem);
  if (rv != 0) {
    goto fail;
  }
  inflater->settings_hd_table_bufsize_max = (1 << 12);
  inflater->min_hd_table_bufsize_max = (4294967295U);
  inflater->nv_name_keep = ((void *)0);
  inflater->nv_value_keep = ((void *)0);
  inflater->opcode = NGHTTP2_HD_OPCODE_NONE;
  inflater->state = NGHTTP2_HD_STATE_INFLATE_START;
  nghttp2_buf_init(&inflater->namebuf);
  nghttp2_buf_init(&inflater->valuebuf);
  inflater->namercbuf = ((void *)0);
  inflater->valuercbuf = ((void *)0);
  inflater->huffman_encoded = 0;
  inflater->index = 0;
  inflater->left = 0;
  inflater->shift = 0;
  inflater->index_required = 0;
  inflater->no_index = 0;
  return 0;
  fail:
  return rv;
}

c_fn static void hd_inflate_keep_free(nghttp2_hd_inflater * inflater) {
  nghttp2_rcbuf_decref(inflater->nv_value_keep);
  nghttp2_rcbuf_decref(inflater->nv_name_keep);
  inflater->nv_value_keep = ((void *)0);
  inflater->nv_name_keep = ((void *)0);
}

c_fn void nghttp2_hd_deflate_free(nghttp2_hd_deflater * deflater) {
  hd_context_free(&deflater->ctx);
}

c_fn void nghttp2_hd_inflate_free(nghttp2_hd_inflater * inflater) {
  hd_inflate_keep_free(inflater);
  nghttp2_rcbuf_decref(inflater->valuercbuf);
  nghttp2_rcbuf_decref(inflater->namercbuf);
  hd_context_free(&inflater->ctx);
}

c_fn static size_t entry_room(size_t namelen, size_t valuelen) {
  return 32 + namelen + valuelen;
}

c_fn static void emit_header(nghttp2_hd_nv * nv_out, nghttp2_hd_nv * nv) {
  do {
  } while (0);
  *nv_out = *nv;
}

c_fn static size_t count_encoded_length(size_t n, size_t prefix) {
  size_t k = (size_t)((1 << prefix) - 1);
  size_t len = 0;
  if (n < k) {
    return 1;
  }
  n -= k;
  ++len;
  for (; n >= 128; n >>= 7, ++len)
    ;
  return len + 1;
}

c_fn static size_t encode_length(uint8_t * buf, size_t n, size_t prefix) {
  size_t k = (size_t)((1 << prefix) - 1);
  uint8_t * begin = buf;
  *buf = (uint8_t)(*buf & ~k);
  if (n < k) {
    *buf = (uint8_t)(*buf | n);
    return 1;
  }
  *buf = (uint8_t)(*buf | k);
  ++buf;
  n -= k;
  for (; n >= 128; n >>= 7) {
    *buf++ = (uint8_t)((1 << 7) | (n & 127));
  }
  *buf++ = (uint8_t)n;
  return (size_t)(buf - begin);
}

c_fn static nghttp2_ssize decode_length(uint32_t * res, size_t * shift_ptr, int * fin, uint32_t initial, size_t shift, const uint8_t * in, const uint8_t * last, size_t prefix) {
  uint32_t k = (uint8_t)((1 << prefix) - 1);
  uint32_t n = initial;
  const uint8_t * start = in;
  *shift_ptr = 0;
  *fin = 0;
  if (n == 0) {
    if ((*in & k) != k) {
      *res = (*in) & k;
      *fin = 1;
      return 1;
    }
    n = k;
    if (++in == last) {
      *res = n;
      return (nghttp2_ssize)(in - start);
    }
  }
  for (; in != last; ++in, shift += 7) {
    uint32_t add = *in & 127;
    if (shift >= 32) {
      do {
      } while (0);
      return -1;
    }
    if (((4294967295U) >> shift) < add) {
      do {
      } while (0);
      return -1;
    }
    add <<= shift;
    if ((4294967295U) - add < n) {
      do {
      } while (0);
      return -1;
    }
    n += add;
    if ((*in & (1 << 7)) == 0) {
      break;
    }
  }
  *shift_ptr = shift;
  if (in == last) {
    *res = n;
    return (nghttp2_ssize)(in - start);
  }
  *res = n;
  *fin = 1;
  return (nghttp2_ssize)(in + 1 - start);
}

c_fn static int emit_table_size(nghttp2_bufs * bufs, size_t table_size) {
  int rv;
  uint8_t * bufp;
  size_t blocklen;
  uint8_t sb[16];
  do {
  } while (0);
  blocklen = count_encoded_length(table_size, 5);
  if ((sizeof((sb))) < blocklen) {
    return NGHTTP2_ERR_HEADER_COMP;
  }
  bufp = sb;
  *bufp = 32U;
  encode_length(bufp, table_size, 5);
  rv = nghttp2_bufs_add(bufs, sb, blocklen);
  if (rv != 0) {
    return rv;
  }
  return 0;
}

c_fn static int emit_indexed_block(nghttp2_bufs * bufs, size_t idx) {
  int rv;
  size_t blocklen;
  uint8_t sb[16];
  uint8_t * bufp;
  blocklen = count_encoded_length(idx + 1, 7);
  do {
  } while (0);
  if ((sizeof((sb))) < blocklen) {
    return NGHTTP2_ERR_HEADER_COMP;
  }
  bufp = sb;
  *bufp = 128U;
  encode_length(bufp, idx + 1, 7);
  rv = nghttp2_bufs_add(bufs, sb, blocklen);
  if (rv != 0) {
    return rv;
  }
  return 0;
}

c_fn static int emit_string(nghttp2_bufs * bufs, const uint8_t * str, size_t len) {
  int rv;
  uint8_t sb[16];
  uint8_t * bufp;
  size_t blocklen;
  size_t enclen;
  int huffman = 0;
  enclen = nghttp2_hd_huff_encode_count(str, len);
  if (enclen < len) {
    huffman = 1;
  } else {
    enclen = len;
  }
  blocklen = count_encoded_length(enclen, 7);
  do {
  } while (0);
  if ((sizeof((sb))) < blocklen) {
    return NGHTTP2_ERR_HEADER_COMP;
  }
  bufp = sb;
  *bufp = huffman ? 1 << 7 : 0;
  encode_length(bufp, enclen, 7);
  rv = nghttp2_bufs_add(bufs, sb, blocklen);
  if (rv != 0) {
    return rv;
  }
  if (huffman) {
    rv = nghttp2_hd_huff_encode(bufs, str, len);
  } else {
    ((void)(sizeof(((enclen == len) ? 1 : 0))), __c_stmt_expr({ if (enclen == len) { } else __assert_fail("enclen == len", __FILE__, 1039, __PRETTY_FUNCTION__); }));
    rv = nghttp2_bufs_add(bufs, str, len);
  }
  return rv;
}

c_fn static uint8_t pack_first_byte(int indexing_mode) {
  switch (indexing_mode) {
  case NGHTTP2_HD_WITH_INDEXING:
    return 64U;
  case NGHTTP2_HD_WITHOUT_INDEXING:
    return 0;
  case NGHTTP2_HD_NEVER_INDEXING:
    return 16U;
  default:
    ((void)(sizeof(((0) ? 1 : 0))), __c_stmt_expr({ if (0) { } else __assert_fail("0", __FILE__, 1055, __PRETTY_FUNCTION__); }));
  }
  return 0;
}

c_fn static int emit_indname_block(nghttp2_bufs * bufs, size_t idx, const nghttp2_nv * nv, int indexing_mode) {
  int rv;
  uint8_t * bufp;
  size_t blocklen;
  uint8_t sb[16];
  size_t prefixlen;
  if (indexing_mode == NGHTTP2_HD_WITH_INDEXING) {
    prefixlen = 6;
  } else {
    prefixlen = 4;
  }
  do {
  } while (0);
  blocklen = count_encoded_length(idx + 1, prefixlen);
  if ((sizeof((sb))) < blocklen) {
    return NGHTTP2_ERR_HEADER_COMP;
  }
  bufp = sb;
  *bufp = pack_first_byte(indexing_mode);
  encode_length(bufp, idx + 1, prefixlen);
  rv = nghttp2_bufs_add(bufs, sb, blocklen);
  if (rv != 0) {
    return rv;
  }
  rv = emit_string(bufs, nv->value, nv->valuelen);
  if (rv != 0) {
    return rv;
  }
  return 0;
}

c_fn static int emit_newname_block(nghttp2_bufs * bufs, const nghttp2_nv * nv, int indexing_mode) {
  int rv;
  do {
  } while (0);
  rv = nghttp2_bufs_addb(bufs, pack_first_byte(indexing_mode));
  if (rv != 0) {
    return rv;
  }
  rv = emit_string(bufs, nv->name, nv->namelen);
  if (rv != 0) {
    return rv;
  }
  rv = emit_string(bufs, nv->value, nv->valuelen);
  if (rv != 0) {
    return rv;
  }
  return 0;
}

c_fn static int add_hd_table_incremental(nghttp2_hd_context * context, nghttp2_hd_nv * nv, nghttp2_hd_map * map, uint32_t hash) {
  int rv;
  nghttp2_hd_entry * new_ent;
  size_t room;
  nghttp2_mem * mem;
  mem = context->mem;
  room = entry_room(nv->name->len, nv->value->len);
  while (context->hd_table_bufsize + room > context->hd_table_bufsize_max && context->hd_table.len > 0) {
    size_t idx = context->hd_table.len - 1;
    nghttp2_hd_entry * ent = hd_ringbuf_get(&context->hd_table, idx);
    context->hd_table_bufsize -= entry_room(ent->nv.name->len, ent->nv.value->len);
    do {
    } while (0);
    hd_ringbuf_pop_back(&context->hd_table);
    if (map) {
      hd_map_remove(map, ent);
    }
    nghttp2_hd_entry_free(ent);
    nghttp2_mem_free(mem, ent);
  }
  if (room > context->hd_table_bufsize_max) {
    return 0;
  }
  new_ent = nghttp2_mem_malloc(mem, (sizeof(nghttp2_hd_entry)));
  if (new_ent == ((void *)0)) {
    return NGHTTP2_ERR_NOMEM;
  }
  nghttp2_hd_entry_init(new_ent, nv);
  rv = hd_ringbuf_push_front(&context->hd_table, new_ent, mem);
  if (rv != 0) {
    nghttp2_hd_entry_free(new_ent);
    nghttp2_mem_free(mem, new_ent);
    return rv;
  }
  new_ent->seq = context->next_seq++;
  new_ent->hash = hash;
  if (map) {
    hd_map_insert(map, new_ent);
  }
  context->hd_table_bufsize += room;
  return 0;
}

c_typedef struct {
  nghttp2_ssize index;
  int name_value_match;
} search_result;

c_fn static search_result search_static_table(const nghttp2_nv * nv, int32_t token, int name_only) {
  search_result res = { token, 0 };
  int i;
  const nghttp2_hd_static_entry * ent;
  if (name_only) {
    return res;
  }
  for (i = token; i <= NGHTTP2_TOKEN_WWW_AUTHENTICATE && static_table[i].token == token; ++i) {
    ent = &static_table[i];
    if (ent->value.len == nv->valuelen && memcmp(ent->value.base, nv->value, nv->valuelen) == 0) {
      res.index = i;
      res.name_value_match = 1;
      return res;
    }
  }
  return res;
}

c_fn static search_result search_hd_table(nghttp2_hd_context * context, const nghttp2_nv * nv, int32_t token, int indexing_mode, nghttp2_hd_map * map, uint32_t hash) {
  search_result res = { -1, 0 };
  const nghttp2_hd_entry * ent;
  int exact_match;
  int name_only = indexing_mode == NGHTTP2_HD_NEVER_INDEXING;
  exact_match = 0;
  ent = hd_map_find(map, &exact_match, nv, token, hash, name_only);
  if (!exact_match && token >= 0 && token <= NGHTTP2_TOKEN_WWW_AUTHENTICATE) {
    return search_static_table(nv, token, name_only);
  }
  if (ent == ((void *)0)) {
    return res;
  }
  res.index = (nghttp2_ssize)(context->next_seq - 1 - ent->seq + 61);
  res.name_value_match = exact_match;
  return res;
}

c_fn static void hd_context_shrink_table_size(nghttp2_hd_context * context, nghttp2_hd_map * map) {
  nghttp2_mem * mem;
  mem = context->mem;
  while (context->hd_table_bufsize > context->hd_table_bufsize_max && context->hd_table.len > 0) {
    size_t idx = context->hd_table.len - 1;
    nghttp2_hd_entry * ent = hd_ringbuf_get(&context->hd_table, idx);
    context->hd_table_bufsize -= entry_room(ent->nv.name->len, ent->nv.value->len);
    hd_ringbuf_pop_back(&context->hd_table);
    if (map) {
      hd_map_remove(map, ent);
    }
    nghttp2_hd_entry_free(ent);
    nghttp2_mem_free(mem, ent);
  }
}

c_fn int nghttp2_hd_deflate_change_table_size(nghttp2_hd_deflater * deflater, size_t settings_max_dynamic_table_size) {
  size_t next_bufsize = nghttp2_min_size(settings_max_dynamic_table_size, deflater->deflate_hd_table_bufsize_max);
  deflater->ctx.hd_table_bufsize_max = next_bufsize;
  deflater->min_hd_table_bufsize_max = nghttp2_min_size(deflater->min_hd_table_bufsize_max, next_bufsize);
  deflater->notify_table_size_change = 1;
  hd_context_shrink_table_size(&deflater->ctx, &deflater->map);
  return 0;
}

c_fn int nghttp2_hd_inflate_change_table_size(nghttp2_hd_inflater * inflater, size_t settings_max_dynamic_table_size) {
  switch (inflater->state) {
  case NGHTTP2_HD_STATE_EXPECT_TABLE_SIZE:
  case NGHTTP2_HD_STATE_INFLATE_START:
    break;
  default:
    return NGHTTP2_ERR_INVALID_STATE;
  }
  inflater->settings_hd_table_bufsize_max = settings_max_dynamic_table_size;
  if (inflater->ctx.hd_table_bufsize_max > settings_max_dynamic_table_size) {
    inflater->state = NGHTTP2_HD_STATE_EXPECT_TABLE_SIZE;
    inflater->min_hd_table_bufsize_max = settings_max_dynamic_table_size;
    inflater->ctx.hd_table_bufsize_max = settings_max_dynamic_table_size;
    hd_context_shrink_table_size(&inflater->ctx, ((void *)0));
  }
  return 0;
}

c_fn static size_t get_max_index(nghttp2_hd_context * context) {
  return context->hd_table.len + 61;
}

c_fn nghttp2_hd_nv nghttp2_hd_table_get(nghttp2_hd_context * context, size_t idx) {
  ((void)(sizeof(((((idx) < (context)->hd_table.len + 61)) ? 1 : 0))), __c_stmt_expr({ if (((idx) < (context)->hd_table.len + 61)) { } else __assert_fail("INDEX_RANGE_VALID(context, idx)", __FILE__, 1331, __PRETTY_FUNCTION__); }));
  if (idx >= 61) {
    return hd_ringbuf_get(&context->hd_table, idx - 61)->nv;
  } else {
    const nghttp2_hd_static_entry * ent = &static_table[idx];
    return (nghttp2_hd_nv){ (nghttp2_rcbuf *)&ent->name, (nghttp2_rcbuf *)&ent->value, ent->token, NGHTTP2_NV_FLAG_NONE };
  }
}

c_fn static const nghttp2_nv * nghttp2_hd_table_get2(nghttp2_hd_context * context, size_t idx) {
  ((void)(sizeof(((((idx) < (context)->hd_table.len + 61)) ? 1 : 0))), __c_stmt_expr({ if (((idx) < (context)->hd_table.len + 61)) { } else __assert_fail("INDEX_RANGE_VALID(context, idx)", __FILE__, 1348, __PRETTY_FUNCTION__); }));
  if (idx >= 61) {
    return &hd_ringbuf_get(&context->hd_table, idx - 61)->cnv;
  }
  return &static_table[idx].cnv;
}

c_fn static int hd_deflate_decide_indexing(nghttp2_hd_deflater * deflater, const nghttp2_nv * nv, int32_t token) {
  size_t max_entry_room = (deflater->ctx.hd_table_bufsize_max / 4) * 3 + ((deflater->ctx.hd_table_bufsize_max % 4) * 3) / 4;
  if (token == NGHTTP2_TOKEN__PATH || token == NGHTTP2_TOKEN_AGE || token == NGHTTP2_TOKEN_CONTENT_LENGTH || token == NGHTTP2_TOKEN_ETAG || token == NGHTTP2_TOKEN_IF_MODIFIED_SINCE || token == NGHTTP2_TOKEN_IF_NONE_MATCH || token == NGHTTP2_TOKEN_LOCATION || token == NGHTTP2_TOKEN_SET_COOKIE || max_entry_room < 32 || nv->namelen > max_entry_room - 32 || nv->valuelen > max_entry_room - 32 - nv->namelen) {
    return NGHTTP2_HD_WITHOUT_INDEXING;
  }
  return NGHTTP2_HD_WITH_INDEXING;
}

c_fn static int deflate_nv(nghttp2_hd_deflater * deflater, nghttp2_bufs * bufs, const nghttp2_nv * nv) {
  int rv;
  search_result res;
  nghttp2_ssize idx;
  int indexing_mode;
  int32_t token;
  nghttp2_mem * mem;
  uint32_t hash = 0;
  do {
  } while (0);
  mem = deflater->ctx.mem;
  token = lookup_token(nv->name, nv->namelen);
  if (token == -1) {
    hash = name_hash(nv);
  } else
    if (token <= NGHTTP2_TOKEN_WWW_AUTHENTICATE) {
      hash = static_table[token].hash;
    }
  indexing_mode = token == NGHTTP2_TOKEN_AUTHORIZATION || (token == NGHTTP2_TOKEN_COOKIE && nv->valuelen < 20) || (nv->flags & NGHTTP2_NV_FLAG_NO_INDEX) ? NGHTTP2_HD_NEVER_INDEXING : hd_deflate_decide_indexing(deflater, nv, token);
  res = search_hd_table(&deflater->ctx, nv, token, indexing_mode, &deflater->map, hash);
  idx = res.index;
  if (res.name_value_match) {
    do {
    } while (0);
    rv = emit_indexed_block(bufs, (size_t)idx);
    if (rv != 0) {
      return rv;
    }
    return 0;
  }
  if (res.index != -1) {
    do {
    } while (0);
  }
  if (indexing_mode == NGHTTP2_HD_WITH_INDEXING) {
    nghttp2_hd_nv hd_nv;
    if (idx != -1) {
      hd_nv.name = nghttp2_hd_table_get(&deflater->ctx, (size_t)idx).name;
      nghttp2_rcbuf_incref(hd_nv.name);
    } else {
      rv = nghttp2_rcbuf_new2(&hd_nv.name, nv->name, nv->namelen, mem);
      if (rv != 0) {
        return rv;
      }
    }
    rv = nghttp2_rcbuf_new2(&hd_nv.value, nv->value, nv->valuelen, mem);
    if (rv != 0) {
      nghttp2_rcbuf_decref(hd_nv.name);
      return rv;
    }
    hd_nv.token = token;
    hd_nv.flags = NGHTTP2_NV_FLAG_NONE;
    rv = add_hd_table_incremental(&deflater->ctx, &hd_nv, &deflater->map, hash);
    nghttp2_rcbuf_decref(hd_nv.value);
    nghttp2_rcbuf_decref(hd_nv.name);
    if (rv != 0) {
      return NGHTTP2_ERR_HEADER_COMP;
    }
  }
  if (idx == -1) {
    rv = emit_newname_block(bufs, nv, indexing_mode);
  } else {
    rv = emit_indname_block(bufs, (size_t)idx, nv, indexing_mode);
  }
  if (rv != 0) {
    return rv;
  }
  return 0;
}

c_fn int nghttp2_hd_deflate_hd_bufs(nghttp2_hd_deflater * deflater, nghttp2_bufs * bufs, const nghttp2_nv * nv, size_t nvlen) {
  size_t i;
  int rv = 0;
  if (deflater->ctx.bad) {
    return NGHTTP2_ERR_HEADER_COMP;
  }
  if (deflater->notify_table_size_change) {
    size_t min_hd_table_bufsize_max;
    min_hd_table_bufsize_max = deflater->min_hd_table_bufsize_max;
    deflater->notify_table_size_change = 0;
    deflater->min_hd_table_bufsize_max = (4294967295U);
    if (deflater->ctx.hd_table_bufsize_max > min_hd_table_bufsize_max) {
      rv = emit_table_size(bufs, min_hd_table_bufsize_max);
      if (rv != 0) {
        goto fail;
      }
    }
    rv = emit_table_size(bufs, deflater->ctx.hd_table_bufsize_max);
    if (rv != 0) {
      goto fail;
    }
  }
  for (i = 0; i < nvlen; ++i) {
    rv = deflate_nv(deflater, bufs, &nv[i]);
    if (rv != 0) {
      goto fail;
    }
  }
  do {
  } while (0);
  return 0;
  fail:
  do {
  } while (0);
  deflater->ctx.bad = 1;
  return rv;
}

c_fn ssize_t nghttp2_hd_deflate_hd(nghttp2_hd_deflater * deflater, uint8_t * buf, size_t buflen, const nghttp2_nv * nv, size_t nvlen) {
  return (ssize_t)nghttp2_hd_deflate_hd2(deflater, buf, buflen, nv, nvlen);
}

c_fn nghttp2_ssize nghttp2_hd_deflate_hd2(nghttp2_hd_deflater * deflater, uint8_t * buf, size_t buflen, const nghttp2_nv * nv, size_t nvlen) {
  nghttp2_bufs bufs;
  int rv;
  nghttp2_mem * mem;
  mem = deflater->ctx.mem;
  rv = nghttp2_bufs_wrap_init(&bufs, buf, buflen, mem);
  if (rv != 0) {
    return rv;
  }
  rv = nghttp2_hd_deflate_hd_bufs(deflater, &bufs, nv, nvlen);
  buflen = nghttp2_bufs_len(&bufs);
  nghttp2_bufs_wrap_free(&bufs);
  if (rv == NGHTTP2_ERR_BUFFER_ERROR) {
    return NGHTTP2_ERR_INSUFF_BUFSIZE;
  }
  if (rv != 0) {
    return rv;
  }
  return (nghttp2_ssize)buflen;
}

c_fn ssize_t nghttp2_hd_deflate_hd_vec(nghttp2_hd_deflater * deflater, const nghttp2_vec * vec, size_t veclen, const nghttp2_nv * nv, size_t nvlen) {
  return (ssize_t)nghttp2_hd_deflate_hd_vec2(deflater, vec, veclen, nv, nvlen);
}

c_fn nghttp2_ssize nghttp2_hd_deflate_hd_vec2(nghttp2_hd_deflater * deflater, const nghttp2_vec * vec, size_t veclen, const nghttp2_nv * nv, size_t nvlen) {
  nghttp2_bufs bufs;
  int rv;
  nghttp2_mem * mem;
  size_t buflen;
  mem = deflater->ctx.mem;
  rv = nghttp2_bufs_wrap_init2(&bufs, vec, veclen, mem);
  if (rv != 0) {
    return rv;
  }
  rv = nghttp2_hd_deflate_hd_bufs(deflater, &bufs, nv, nvlen);
  buflen = nghttp2_bufs_len(&bufs);
  nghttp2_bufs_wrap_free(&bufs);
  if (rv == NGHTTP2_ERR_BUFFER_ERROR) {
    return NGHTTP2_ERR_INSUFF_BUFSIZE;
  }
  if (rv != 0) {
    return rv;
  }
  return (nghttp2_ssize)buflen;
}

c_fn size_t nghttp2_hd_deflate_bound(nghttp2_hd_deflater * deflater, const nghttp2_nv * nva, size_t nvlen) {
  size_t n = 0;
  size_t i;
  (void)deflater;
  n += 12;
  if (nvlen > ((18446744073709551615UL) - n) / (6 * 2)) {
    return (18446744073709551615UL);
  }
  n += 6 * 2 * nvlen;
  for (i = 0; i < nvlen; ++i) {
    if (nva[i].namelen > (18446744073709551615UL) - n) {
      return (18446744073709551615UL);
    }
    n += nva[i].namelen;
    if (nva[i].valuelen > (18446744073709551615UL) - n) {
      return (18446744073709551615UL);
    }
    n += nva[i].valuelen;
  }
  return n;
}

c_fn int nghttp2_hd_deflate_new(nghttp2_hd_deflater * * deflater_ptr, size_t deflate_hd_table_bufsize_max) {
  return nghttp2_hd_deflate_new2(deflater_ptr, deflate_hd_table_bufsize_max, ((void *)0));
}

c_typedef struct {
  nghttp2_hd_deflater deflater;
  nghttp2_mem mem;
} hd_deflater_with_mem;

c_fn int nghttp2_hd_deflate_new2(nghttp2_hd_deflater * * deflater_ptr, size_t deflate_hd_table_bufsize_max, nghttp2_mem * mem) {
  int rv;
  hd_deflater_with_mem * p;
  if (mem == ((void *)0)) {
    mem = nghttp2_mem_default();
  }
  p = nghttp2_mem_malloc(mem, (sizeof(hd_deflater_with_mem)));
  if (p == ((void *)0)) {
    return NGHTTP2_ERR_NOMEM;
  }
  p->mem = *mem;
  rv = nghttp2_hd_deflate_init2(&p->deflater, deflate_hd_table_bufsize_max, &p->mem);
  if (rv != 0) {
    nghttp2_mem_free(mem, p);
    return rv;
  }
  *deflater_ptr = &p->deflater;
  return 0;
}

c_fn void nghttp2_hd_deflate_del(nghttp2_hd_deflater * deflater) {
  nghttp2_mem mem;
  mem = *deflater->ctx.mem;
  nghttp2_hd_deflate_free(deflater);
  nghttp2_mem_free(&mem, deflater);
}

c_fn static void hd_inflate_set_huffman_encoded(nghttp2_hd_inflater * inflater, const uint8_t * in) {
  inflater->huffman_encoded = (*in & (1 << 7)) != 0;
}

c_fn static nghttp2_ssize hd_inflate_read_len(nghttp2_hd_inflater * inflater, int * rfin, const uint8_t * in, const uint8_t * last, size_t prefix, size_t maxlen) {
  nghttp2_ssize rv;
  uint32_t out;
  *rfin = 0;
  rv = decode_length(&out, &inflater->shift, rfin, (uint32_t)inflater->left, inflater->shift, in, last, prefix);
  if (rv == -1) {
    do {
    } while (0);
    return NGHTTP2_ERR_HEADER_COMP;
  }
  if (out > maxlen) {
    do {
    } while (0);
    return NGHTTP2_ERR_HEADER_COMP;
  }
  inflater->left = out;
  do {
  } while (0);
  return rv;
}

c_fn static nghttp2_ssize hd_inflate_read_huff(nghttp2_hd_inflater * inflater, nghttp2_buf * buf, const uint8_t * in, const uint8_t * last) {
  nghttp2_ssize readlen;
  int fin = 0;
  if ((size_t)(last - in) >= inflater->left) {
    last = in + inflater->left;
    fin = 1;
  }
  readlen = nghttp2_hd_huff_decode(&inflater->huff_decode_ctx, buf, in, (size_t)(last - in), fin);
  if (readlen < 0) {
    do {
    } while (0);
    return readlen;
  }
  if (nghttp2_hd_huff_decode_failure_state(&inflater->huff_decode_ctx)) {
    do {
    } while (0);
    return NGHTTP2_ERR_HEADER_COMP;
  }
  inflater->left -= (size_t)readlen;
  return readlen;
}

c_fn static nghttp2_ssize hd_inflate_read(nghttp2_hd_inflater * inflater, nghttp2_buf * buf, const uint8_t * in, const uint8_t * last) {
  size_t len = nghttp2_min_size((size_t)(last - in), inflater->left);
  buf->last = nghttp2_cpymem(buf->last, in, len);
  inflater->left -= len;
  return (nghttp2_ssize)len;
}

c_fn static void hd_inflate_commit_indexed(nghttp2_hd_inflater * inflater, nghttp2_hd_nv * nv_out) {
  nghttp2_hd_nv nv = nghttp2_hd_table_get(&inflater->ctx, inflater->index);
  emit_header(nv_out, &nv);
}

c_fn static int hd_inflate_commit_newname(nghttp2_hd_inflater * inflater, nghttp2_hd_nv * nv_out) {
  nghttp2_hd_nv nv;
  int rv;
  if (inflater->no_index) {
    nv.flags = NGHTTP2_NV_FLAG_NO_INDEX;
  } else {
    nv.flags = NGHTTP2_NV_FLAG_NONE;
  }
  nv.name = inflater->namercbuf;
  nv.value = inflater->valuercbuf;
  nv.token = lookup_token(inflater->namercbuf->base, inflater->namercbuf->len);
  if (inflater->index_required) {
    rv = add_hd_table_incremental(&inflater->ctx, &nv, ((void *)0), 0);
    if (rv != 0) {
      return rv;
    }
  }
  emit_header(nv_out, &nv);
  inflater->nv_name_keep = nv.name;
  inflater->nv_value_keep = nv.value;
  inflater->namercbuf = ((void *)0);
  inflater->valuercbuf = ((void *)0);
  return 0;
}

c_fn static int hd_inflate_commit_indname(nghttp2_hd_inflater * inflater, nghttp2_hd_nv * nv_out) {
  nghttp2_hd_nv nv;
  int rv;
  nv = nghttp2_hd_table_get(&inflater->ctx, inflater->index);
  if (inflater->no_index) {
    nv.flags = NGHTTP2_NV_FLAG_NO_INDEX;
  } else {
    nv.flags = NGHTTP2_NV_FLAG_NONE;
  }
  nghttp2_rcbuf_incref(nv.name);
  nv.value = inflater->valuercbuf;
  if (inflater->index_required) {
    rv = add_hd_table_incremental(&inflater->ctx, &nv, ((void *)0), 0);
    if (rv != 0) {
      nghttp2_rcbuf_decref(nv.name);
      return NGHTTP2_ERR_NOMEM;
    }
  }
  emit_header(nv_out, &nv);
  inflater->nv_name_keep = nv.name;
  inflater->nv_value_keep = nv.value;
  inflater->valuercbuf = ((void *)0);
  return 0;
}

c_fn ssize_t nghttp2_hd_inflate_hd(nghttp2_hd_inflater * inflater, nghttp2_nv * nv_out, int * inflate_flags, uint8_t * in, size_t inlen, int in_final) {
  return nghttp2_hd_inflate_hd2(inflater, nv_out, inflate_flags, in, inlen, in_final);
}

c_fn ssize_t nghttp2_hd_inflate_hd2(nghttp2_hd_inflater * inflater, nghttp2_nv * nv_out, int * inflate_flags, const uint8_t * in, size_t inlen, int in_final) {
  return (nghttp2_ssize)nghttp2_hd_inflate_hd3(inflater, nv_out, inflate_flags, in, inlen, in_final);
}

c_fn nghttp2_ssize nghttp2_hd_inflate_hd3(nghttp2_hd_inflater * inflater, nghttp2_nv * nv_out, int * inflate_flags, const uint8_t * in, size_t inlen, int in_final) {
  nghttp2_ssize rv;
  nghttp2_hd_nv hd_nv;
  rv = nghttp2_hd_inflate_hd_nv(inflater, &hd_nv, inflate_flags, in, inlen, in_final);
  if (rv < 0) {
    return rv;
  }
  if (*inflate_flags & NGHTTP2_HD_INFLATE_EMIT) {
    *nv_out = (nghttp2_nv){ hd_nv.name->base, hd_nv.value->base, hd_nv.name->len, hd_nv.value->len, hd_nv.flags };
  }
  return rv;
}

c_fn nghttp2_ssize nghttp2_hd_inflate_hd_nv(nghttp2_hd_inflater * inflater, nghttp2_hd_nv * nv_out, int * inflate_flags, const uint8_t * in, size_t inlen, int in_final) {
  nghttp2_ssize rv = 0;
  const uint8_t * first = in;
  const uint8_t * last = in + inlen;
  int rfin = 0;
  int busy = 0;
  nghttp2_mem * mem;
  mem = inflater->ctx.mem;
  if (inflater->ctx.bad) {
    return NGHTTP2_ERR_HEADER_COMP;
  }
  do {
  } while (0);
  hd_inflate_keep_free(inflater);
  *inflate_flags = NGHTTP2_HD_INFLATE_NONE;
  for (; in != last || busy; ) {
    busy = 0;
    switch (inflater->state) {
    case NGHTTP2_HD_STATE_EXPECT_TABLE_SIZE:
      if ((*in & 224U) != 32U) {
        do {
        } while (0);
        rv = NGHTTP2_ERR_HEADER_COMP;
        goto fail;
      }
    case NGHTTP2_HD_STATE_INFLATE_START:
    case NGHTTP2_HD_STATE_OPCODE:
      if ((*in & 224U) == 32U) {
        do {
        } while (0);
        if (inflater->state == NGHTTP2_HD_STATE_OPCODE) {
          do {
          } while (0);
          rv = NGHTTP2_ERR_HEADER_COMP;
          goto fail;
        }
        inflater->opcode = NGHTTP2_HD_OPCODE_INDEXED;
        inflater->state = NGHTTP2_HD_STATE_READ_TABLE_SIZE;
      } else
        if (*in & 128U) {
          do {
          } while (0);
          inflater->opcode = NGHTTP2_HD_OPCODE_INDEXED;
          inflater->state = NGHTTP2_HD_STATE_READ_INDEX;
        } else {
          if (*in == 64U || *in == 0 || *in == 16U) {
            do {
            } while (0);
            inflater->opcode = NGHTTP2_HD_OPCODE_NEWNAME;
            inflater->state = NGHTTP2_HD_STATE_NEWNAME_CHECK_NAMELEN;
          } else {
            do {
            } while (0);
            inflater->opcode = NGHTTP2_HD_OPCODE_INDNAME;
            inflater->state = NGHTTP2_HD_STATE_READ_INDEX;
          }
          inflater->index_required = (*in & 64) != 0;
          inflater->no_index = (*in & 240U) == 16U;
          do {
          } while (0);
          if (inflater->opcode == NGHTTP2_HD_OPCODE_NEWNAME) {
            ++in;
          }
        }
    inflater->left = 0;
    inflater->shift = 0;
    break;
    case NGHTTP2_HD_STATE_READ_TABLE_SIZE:
      rfin = 0;
    rv = hd_inflate_read_len(inflater, &rfin, in, last, 5, nghttp2_min_size(inflater->min_hd_table_bufsize_max, inflater->settings_hd_table_bufsize_max));
    if (rv < 0) {
      goto fail;
    }
    in += rv;
    if (!rfin) {
      goto almost_ok;
    }
    do {
    } while (0);
    inflater->min_hd_table_bufsize_max = (4294967295U);
    inflater->ctx.hd_table_bufsize_max = inflater->left;
    hd_context_shrink_table_size(&inflater->ctx, ((void *)0));
    inflater->state = NGHTTP2_HD_STATE_INFLATE_START;
    break;
    case NGHTTP2_HD_STATE_READ_INDEX:
      {
        size_t prefixlen;
        if (inflater->opcode == NGHTTP2_HD_OPCODE_INDEXED) {
          prefixlen = 7;
        } else
          if (inflater->index_required) {
            prefixlen = 6;
          } else {
            prefixlen = 4;
          }
        rfin = 0;
        rv = hd_inflate_read_len(inflater, &rfin, in, last, prefixlen, get_max_index(&inflater->ctx));
        if (rv < 0) {
          goto fail;
        }
        in += rv;
        if (!rfin) {
          goto almost_ok;
        }
        if (inflater->left == 0) {
          rv = NGHTTP2_ERR_HEADER_COMP;
          goto fail;
        }
        do {
        } while (0);
        if (inflater->opcode == NGHTTP2_HD_OPCODE_INDEXED) {
          inflater->index = inflater->left;
          .-inflater->index;
          hd_inflate_commit_indexed(inflater, nv_out);
          inflater->state = NGHTTP2_HD_STATE_OPCODE;
          *inflate_flags |= NGHTTP2_HD_INFLATE_EMIT;
          return (nghttp2_ssize)(in - first);
        } else {
          inflater->index = inflater->left;
          .-inflater->index;
          inflater->state = NGHTTP2_HD_STATE_CHECK_VALUELEN;
        }
        break;
      }
    case NGHTTP2_HD_STATE_NEWNAME_CHECK_NAMELEN:
      hd_inflate_set_huffman_encoded(inflater, in);
    inflater->state = NGHTTP2_HD_STATE_NEWNAME_READ_NAMELEN;
    inflater->left = 0;
    inflater->shift = 0;
    do {
    } while (0);
    case NGHTTP2_HD_STATE_NEWNAME_READ_NAMELEN:
      rfin = 0;
    rv = hd_inflate_read_len(inflater, &rfin, in, last, 7, 65536);
    if (rv < 0) {
      goto fail;
    }
    in += rv;
    if (!rfin) {
      do {
      } while (0);
      goto almost_ok;
    }
    if (inflater->huffman_encoded) {
      nghttp2_hd_huff_decode_context_init(&inflater->huff_decode_ctx);
      inflater->state = NGHTTP2_HD_STATE_NEWNAME_READ_NAMEHUFF;
      rv = nghttp2_rcbuf_new(&inflater->namercbuf, nghttp2_huff_estimate_decode_length(inflater->left) + 1, mem);
    } else {
      inflater->state = NGHTTP2_HD_STATE_NEWNAME_READ_NAME;
      rv = nghttp2_rcbuf_new(&inflater->namercbuf, inflater->left + 1, mem);
    }
    if (rv != 0) {
      goto fail;
    }
    nghttp2_buf_wrap_init(&inflater->namebuf, inflater->namercbuf->base, inflater->namercbuf->len);
    break;
    case NGHTTP2_HD_STATE_NEWNAME_READ_NAMEHUFF:
      rv = hd_inflate_read_huff(inflater, &inflater->namebuf, in, last);
    if (rv < 0) {
      goto fail;
    }
    in += rv;
    do {
    } while (0);
    if (inflater->left) {
      do {
      } while (0);
      goto almost_ok;
    }
    *inflater->namebuf.last = '\x00';
    inflater->namercbuf->len = ((size_t)((&inflater->namebuf)->last - (&inflater->namebuf)->pos));
    inflater->state = NGHTTP2_HD_STATE_CHECK_VALUELEN;
    break;
    case NGHTTP2_HD_STATE_NEWNAME_READ_NAME:
      rv = hd_inflate_read(inflater, &inflater->namebuf, in, last);
    if (rv < 0) {
      goto fail;
    }
    in += rv;
    do {
    } while (0);
    if (inflater->left) {
      do {
      } while (0);
      goto almost_ok;
    }
    *inflater->namebuf.last = '\x00';
    inflater->namercbuf->len = ((size_t)((&inflater->namebuf)->last - (&inflater->namebuf)->pos));
    inflater->state = NGHTTP2_HD_STATE_CHECK_VALUELEN;
    break;
    case NGHTTP2_HD_STATE_CHECK_VALUELEN:
      hd_inflate_set_huffman_encoded(inflater, in);
    inflater->state = NGHTTP2_HD_STATE_READ_VALUELEN;
    inflater->left = 0;
    inflater->shift = 0;
    do {
    } while (0);
    case NGHTTP2_HD_STATE_READ_VALUELEN:
      rfin = 0;
    rv = hd_inflate_read_len(inflater, &rfin, in, last, 7, 65536);
    if (rv < 0) {
      goto fail;
    }
    in += rv;
    if (!rfin) {
      goto almost_ok;
    }
    do {
    } while (0);
    if (inflater->huffman_encoded) {
      nghttp2_hd_huff_decode_context_init(&inflater->huff_decode_ctx);
      inflater->state = NGHTTP2_HD_STATE_READ_VALUEHUFF;
      rv = nghttp2_rcbuf_new(&inflater->valuercbuf, nghttp2_huff_estimate_decode_length(inflater->left) + 1, mem);
    } else {
      inflater->state = NGHTTP2_HD_STATE_READ_VALUE;
      rv = nghttp2_rcbuf_new(&inflater->valuercbuf, inflater->left + 1, mem);
    }
    if (rv != 0) {
      goto fail;
    }
    nghttp2_buf_wrap_init(&inflater->valuebuf, inflater->valuercbuf->base, inflater->valuercbuf->len);
    busy = 1;
    break;
    case NGHTTP2_HD_STATE_READ_VALUEHUFF:
      rv = hd_inflate_read_huff(inflater, &inflater->valuebuf, in, last);
    if (rv < 0) {
      goto fail;
    }
    in += rv;
    do {
    } while (0);
    if (inflater->left) {
      do {
      } while (0);
      goto almost_ok;
    }
    *inflater->valuebuf.last = '\x00';
    inflater->valuercbuf->len = ((size_t)((&inflater->valuebuf)->last - (&inflater->valuebuf)->pos));
    if (inflater->opcode == NGHTTP2_HD_OPCODE_NEWNAME) {
      rv = hd_inflate_commit_newname(inflater, nv_out);
    } else {
      rv = hd_inflate_commit_indname(inflater, nv_out);
    }
    if (rv != 0) {
      goto fail;
    }
    inflater->state = NGHTTP2_HD_STATE_OPCODE;
    *inflate_flags |= NGHTTP2_HD_INFLATE_EMIT;
    return (nghttp2_ssize)(in - first);
    case NGHTTP2_HD_STATE_READ_VALUE:
      rv = hd_inflate_read(inflater, &inflater->valuebuf, in, last);
    if (rv < 0) {
      do {
      } while (0);
      goto fail;
    }
    in += rv;
    do {
    } while (0);
    if (inflater->left) {
      do {
      } while (0);
      goto almost_ok;
    }
    *inflater->valuebuf.last = '\x00';
    inflater->valuercbuf->len = ((size_t)((&inflater->valuebuf)->last - (&inflater->valuebuf)->pos));
    if (inflater->opcode == NGHTTP2_HD_OPCODE_NEWNAME) {
      rv = hd_inflate_commit_newname(inflater, nv_out);
    } else {
      rv = hd_inflate_commit_indname(inflater, nv_out);
    }
    if (rv != 0) {
      goto fail;
    }
    inflater->state = NGHTTP2_HD_STATE_OPCODE;
    *inflate_flags |= NGHTTP2_HD_INFLATE_EMIT;
    return (nghttp2_ssize)(in - first);
    }
  }
  ((void)(sizeof(((in == last) ? 1 : 0))), __c_stmt_expr({ if (in == last) { } else __assert_fail("in == last", __FILE__, 2286, __PRETTY_FUNCTION__); }));
  do {
  } while (0);
  if (in_final) {
    do {
    } while (0);
    if (inflater->state != NGHTTP2_HD_STATE_OPCODE && inflater->state != NGHTTP2_HD_STATE_INFLATE_START) {
      do {
      } while (0);
      rv = NGHTTP2_ERR_HEADER_COMP;
      goto fail;
    }
    *inflate_flags |= NGHTTP2_HD_INFLATE_FINAL;
  }
  return (nghttp2_ssize)(in - first);
  almost_ok:
  if (in_final) {
    do {
    } while (0);
    rv = NGHTTP2_ERR_HEADER_COMP;
    goto fail;
  }
  return (nghttp2_ssize)(in - first);
  fail:
  do {
  } while (0);
  inflater->ctx.bad = 1;
  return rv;
}

c_fn int nghttp2_hd_inflate_end_headers(nghttp2_hd_inflater * inflater) {
  hd_inflate_keep_free(inflater);
  nghttp2_rcbuf_decref(inflater->valuercbuf);
  nghttp2_rcbuf_decref(inflater->namercbuf);
  inflater->valuercbuf = ((void *)0);
  inflater->namercbuf = ((void *)0);
  inflater->state = NGHTTP2_HD_STATE_INFLATE_START;
  return 0;
}

c_fn int nghttp2_hd_inflate_new(nghttp2_hd_inflater * * inflater_ptr) {
  return nghttp2_hd_inflate_new2(inflater_ptr, ((void *)0));
}

c_typedef struct {
  nghttp2_hd_inflater inflater;
  nghttp2_mem mem;
} hd_inflater_with_mem;

c_fn int nghttp2_hd_inflate_new2(nghttp2_hd_inflater * * inflater_ptr, nghttp2_mem * mem) {
  int rv;
  hd_inflater_with_mem * p;
  if (mem == ((void *)0)) {
    mem = nghttp2_mem_default();
  }
  p = nghttp2_mem_malloc(mem, (sizeof(hd_inflater_with_mem)));
  if (p == ((void *)0)) {
    return NGHTTP2_ERR_NOMEM;
  }
  p->mem = *mem;
  rv = nghttp2_hd_inflate_init(&p->inflater, &p->mem);
  if (rv != 0) {
    nghttp2_mem_free(mem, p);
    return rv;
  }
  *inflater_ptr = &p->inflater;
  return 0;
}

c_fn void nghttp2_hd_inflate_del(nghttp2_hd_inflater * inflater) {
  nghttp2_mem mem;
  mem = *inflater->ctx.mem;
  nghttp2_hd_inflate_free(inflater);
  nghttp2_mem_free(&mem, inflater);
}

c_fn int nghttp2_hd_emit_indname_block(nghttp2_bufs * bufs, size_t idx, const nghttp2_nv * nv, int indexing_mode) {
  return emit_indname_block(bufs, idx, nv, indexing_mode);
}

c_fn int nghttp2_hd_emit_newname_block(nghttp2_bufs * bufs, const nghttp2_nv * nv, int indexing_mode) {
  return emit_newname_block(bufs, nv, indexing_mode);
}

c_fn int nghttp2_hd_emit_table_size(nghttp2_bufs * bufs, size_t table_size) {
  return emit_table_size(bufs, table_size);
}

c_fn nghttp2_ssize nghttp2_hd_decode_length(uint32_t * res, size_t * shift_ptr, int * fin, uint32_t initial, size_t shift, uint8_t * in, uint8_t * last, size_t prefix) {
  return decode_length(res, shift_ptr, fin, initial, shift, in, last, prefix);
}

c_fn static const nghttp2_nv * hd_get_table_entry(nghttp2_hd_context * context, size_t idx) {
  if (idx == 0) {
    return ((void *)0);
  }
  .-idx;
  if (!((idx) < (context)->hd_table.len + 61)) {
    return ((void *)0);
  }
  return nghttp2_hd_table_get2(context, idx);
}

c_fn size_t nghttp2_hd_deflate_get_num_table_entries(nghttp2_hd_deflater * deflater) {
  return get_max_index(&deflater->ctx);
}

c_fn const nghttp2_nv * nghttp2_hd_deflate_get_table_entry(nghttp2_hd_deflater * deflater, size_t idx) {
  return hd_get_table_entry(&deflater->ctx, idx);
}

c_fn size_t nghttp2_hd_deflate_get_dynamic_table_size(nghttp2_hd_deflater * deflater) {
  return deflater->ctx.hd_table_bufsize;
}

c_fn size_t nghttp2_hd_deflate_get_max_dynamic_table_size(nghttp2_hd_deflater * deflater) {
  return deflater->ctx.hd_table_bufsize_max;
}

c_fn size_t nghttp2_hd_inflate_get_num_table_entries(nghttp2_hd_inflater * inflater) {
  return get_max_index(&inflater->ctx);
}

c_fn const nghttp2_nv * nghttp2_hd_inflate_get_table_entry(nghttp2_hd_inflater * inflater, size_t idx) {
  return hd_get_table_entry(&inflater->ctx, idx);
}

c_fn size_t nghttp2_hd_inflate_get_dynamic_table_size(nghttp2_hd_inflater * inflater) {
  return inflater->ctx.hd_table_bufsize;
}

c_fn size_t nghttp2_hd_inflate_get_max_dynamic_table_size(nghttp2_hd_inflater * inflater) {
  return inflater->ctx.hd_table_bufsize_max;
}

c_tu_end hdTU

end Nghttp2.Lib.Hd
