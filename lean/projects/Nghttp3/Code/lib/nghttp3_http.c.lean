import C99.DSL
import Nghttp3.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp3.Lib.Http

open C99

c_spec_lib C99.Spec
c_spec_pred readable_or_empty [m] := Nghttp3.Spec.ReadableOrEmpty
c_spec_pred check_hd_name_post [m] := Nghttp3.Spec.CheckHdNamePost
c_spec_pred check_hd_val_post [m] := Nghttp3.Spec.CheckHdValPost

c_tu_begin httpTU "lib/nghttp3_http.c"


c_typedef unsigned long size_t;

c_typedef signed char __int8_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int8_t int8_t;

c_typedef __int32_t int32_t;

c_typedef __int64_t int64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef long ptrdiff_t;

c_typedef ptrdiff_t nghttp3_ssize;

c_typedef void * (*nghttp3_malloc)(size_t, void *);

c_typedef void (*nghttp3_free)(void *, void *);

c_typedef void * (*nghttp3_calloc)(size_t, size_t, void *);

c_typedef void * (*nghttp3_realloc)(void *, size_t, void *);

c_struct nghttp3_mem {
  void * user_data;
  nghttp3_malloc malloc;
  nghttp3_free free;
  nghttp3_calloc calloc;
  nghttp3_realloc realloc;
};

c_typedef struct nghttp3_mem nghttp3_mem;

c_struct nghttp3_vec {
  uint8_t * base;
  size_t len;
};

c_typedef struct nghttp3_vec nghttp3_vec;

c_fwd struct nghttp3_rcbuf;

c_typedef struct nghttp3_rcbuf nghttp3_rcbuf;

c_struct nghttp3_buf {
  uint8_t * begin;
  uint8_t * end;
  uint8_t * pos;
  uint8_t * last;
};

c_typedef struct nghttp3_buf nghttp3_buf;

c_struct nghttp3_nv {
  const uint8_t * name;
  const uint8_t * value;
  size_t namelen;
  size_t valuelen;
  uint8_t flags;
};

c_typedef struct nghttp3_nv nghttp3_nv;

c_enum nghttp3_qpack_token {
  NGHTTP3_QPACK_TOKEN__AUTHORITY = 0,
  NGHTTP3_QPACK_TOKEN__PATH = 8,
  NGHTTP3_QPACK_TOKEN_AGE = 43,
  NGHTTP3_QPACK_TOKEN_CONTENT_DISPOSITION = 52,
  NGHTTP3_QPACK_TOKEN_CONTENT_LENGTH = 55,
  NGHTTP3_QPACK_TOKEN_COOKIE = 68,
  NGHTTP3_QPACK_TOKEN_DATE = 69,
  NGHTTP3_QPACK_TOKEN_ETAG = 71,
  NGHTTP3_QPACK_TOKEN_IF_MODIFIED_SINCE = 74,
  NGHTTP3_QPACK_TOKEN_IF_NONE_MATCH = 75,
  NGHTTP3_QPACK_TOKEN_LAST_MODIFIED = 77,
  NGHTTP3_QPACK_TOKEN_LINK = 78,
  NGHTTP3_QPACK_TOKEN_LOCATION = 79,
  NGHTTP3_QPACK_TOKEN_REFERER = 83,
  NGHTTP3_QPACK_TOKEN_SET_COOKIE = 85,
  NGHTTP3_QPACK_TOKEN__METHOD = 1,
  NGHTTP3_QPACK_TOKEN__SCHEME = 9,
  NGHTTP3_QPACK_TOKEN__STATUS = 11,
  NGHTTP3_QPACK_TOKEN_ACCEPT = 25,
  NGHTTP3_QPACK_TOKEN_ACCEPT_ENCODING = 27,
  NGHTTP3_QPACK_TOKEN_ACCEPT_RANGES = 29,
  NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_ALLOW_HEADERS = 32,
  NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_ALLOW_ORIGIN = 38,
  NGHTTP3_QPACK_TOKEN_CACHE_CONTROL = 46,
  NGHTTP3_QPACK_TOKEN_CONTENT_ENCODING = 53,
  NGHTTP3_QPACK_TOKEN_CONTENT_TYPE = 57,
  NGHTTP3_QPACK_TOKEN_RANGE = 82,
  NGHTTP3_QPACK_TOKEN_STRICT_TRANSPORT_SECURITY = 86,
  NGHTTP3_QPACK_TOKEN_VARY = 92,
  NGHTTP3_QPACK_TOKEN_X_CONTENT_TYPE_OPTIONS = 94,
  NGHTTP3_QPACK_TOKEN_X_XSS_PROTECTION = 98,
  NGHTTP3_QPACK_TOKEN_ACCEPT_LANGUAGE = 28,
  NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_ALLOW_CREDENTIALS = 30,
  NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_ALLOW_METHODS = 35,
  NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_EXPOSE_HEADERS = 39,
  NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_REQUEST_HEADERS = 40,
  NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_REQUEST_METHOD = 41,
  NGHTTP3_QPACK_TOKEN_ALT_SVC = 44,
  NGHTTP3_QPACK_TOKEN_AUTHORIZATION = 45,
  NGHTTP3_QPACK_TOKEN_CONTENT_SECURITY_POLICY = 56,
  NGHTTP3_QPACK_TOKEN_EARLY_DATA = 70,
  NGHTTP3_QPACK_TOKEN_EXPECT_CT = 72,
  NGHTTP3_QPACK_TOKEN_FORWARDED = 73,
  NGHTTP3_QPACK_TOKEN_IF_RANGE = 76,
  NGHTTP3_QPACK_TOKEN_ORIGIN = 80,
  NGHTTP3_QPACK_TOKEN_PURPOSE = 81,
  NGHTTP3_QPACK_TOKEN_SERVER = 84,
  NGHTTP3_QPACK_TOKEN_TIMING_ALLOW_ORIGIN = 89,
  NGHTTP3_QPACK_TOKEN_UPGRADE_INSECURE_REQUESTS = 90,
  NGHTTP3_QPACK_TOKEN_USER_AGENT = 91,
  NGHTTP3_QPACK_TOKEN_X_FORWARDED_FOR = 95,
  NGHTTP3_QPACK_TOKEN_X_FRAME_OPTIONS = 96,
  NGHTTP3_QPACK_TOKEN_HOST = 1000,
  NGHTTP3_QPACK_TOKEN_CONNECTION,
  NGHTTP3_QPACK_TOKEN_KEEP_ALIVE,
  NGHTTP3_QPACK_TOKEN_PROXY_CONNECTION,
  NGHTTP3_QPACK_TOKEN_TRANSFER_ENCODING,
  NGHTTP3_QPACK_TOKEN_UPGRADE,
  NGHTTP3_QPACK_TOKEN_TE,
  NGHTTP3_QPACK_TOKEN__PROTOCOL,
  NGHTTP3_QPACK_TOKEN_PRIORITY
};

c_struct nghttp3_qpack_nv {
  nghttp3_rcbuf * name;
  nghttp3_rcbuf * value;
  int32_t token;
  uint8_t flags;
};

c_typedef struct nghttp3_qpack_nv nghttp3_qpack_nv;

c_enum nghttp3_qpack_indexing_strat { NGHTTP3_QPACK_INDEXING_STRAT_NONE, NGHTTP3_QPACK_INDEXING_STRAT_EAGER };

c_typedef enum nghttp3_qpack_indexing_strat nghttp3_qpack_indexing_strat;

c_fwd struct nghttp3_qpack_stream_context;

c_typedef struct nghttp3_qpack_stream_context nghttp3_qpack_stream_context;

c_fwd struct nghttp3_conn;

c_typedef struct nghttp3_conn nghttp3_conn;

c_struct nghttp3_settings {
  uint64_t max_field_section_size;
  size_t qpack_max_dtable_capacity;
  size_t qpack_encoder_max_dtable_capacity;
  size_t qpack_blocked_streams;
  uint8_t enable_connect_protocol;
  uint8_t h3_datagram;
  const nghttp3_vec * origin_list;
  uint64_t glitch_ratelim_burst;
  uint64_t glitch_ratelim_rate;
  nghttp3_qpack_indexing_strat qpack_indexing_strat;
};

c_typedef struct nghttp3_settings nghttp3_settings;

c_typedef nghttp3_ssize (*nghttp3_read_data_callback)(nghttp3_conn *, int64_t, nghttp3_vec *, size_t, uint32_t *, void *, void *);

c_struct nghttp3_data_reader {
  nghttp3_read_data_callback read_data;
};

c_typedef struct nghttp3_data_reader nghttp3_data_reader;

c_struct nghttp3_pri {
  uint32_t urgency;
  uint8_t inc;
} c_aligned(8);

c_typedef struct nghttp3_pri nghttp3_pri;

c_proto int nghttp3_check_header_name(const uint8_t * name, size_t len);

c_proto int nghttp3_check_header_value(const uint8_t * value, size_t len);

c_proto int nghttp3_pri_parse_priority_versioned(int pri_version, nghttp3_pri * dest, const uint8_t * value, size_t len);

c_fwd struct nghttp3_stream;

c_typedef struct nghttp3_stream nghttp3_stream;

c_fwd struct nghttp3_http_state;

c_typedef struct nghttp3_http_state nghttp3_http_state;

c_proto int nghttp3_http_on_header(nghttp3_http_state * http, const nghttp3_qpack_nv * nv, int request, int trailers, int connect_protocol);

c_proto int nghttp3_http_on_request_headers(nghttp3_http_state * http);

c_proto int nghttp3_http_on_response_headers(nghttp3_http_state * http);

c_proto int nghttp3_http_on_remote_end_stream(const nghttp3_stream * stream);

c_proto int nghttp3_http_on_data_chunk(nghttp3_stream * stream, size_t n);

c_proto void nghttp3_http_record_request_method(nghttp3_stream * stream, const nghttp3_nv * nva, size_t nvlen);

c_proto int nghttp3_http_parse_priority(nghttp3_pri * dest, const uint8_t * value, size_t len);

c_proto int nghttp3_pri_eq(const nghttp3_pri * a, const nghttp3_pri * b);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_struct nghttp3_pq_entry {
  size_t index;
};

c_typedef struct nghttp3_pq_entry nghttp3_pq_entry;

c_struct nghttp3_tnode {
  nghttp3_pq_entry pe;
  int64_t id;
  uint64_t cycle;
  nghttp3_pri pri;
};

c_typedef struct nghttp3_tnode nghttp3_tnode;

c_struct nghttp3_ringbuf {
  uint8_t * buf;
  const nghttp3_mem * mem;
  size_t nmemb;
  size_t size;
  size_t first;
  size_t len;
};

c_typedef struct nghttp3_ringbuf nghttp3_ringbuf;

c_fn static inline size_t nghttp3_ringbuf_len(const nghttp3_ringbuf * rb) {
  return rb->len;
}

c_struct nghttp3_frame_hd {
  uint64_t type;
};

c_typedef struct nghttp3_frame_hd nghttp3_frame_hd;

c_struct nghttp3_frame_data {
  uint64_t type;
  nghttp3_data_reader dr;
};

c_typedef struct nghttp3_frame_data nghttp3_frame_data;

c_struct nghttp3_frame_headers {
  uint64_t type;
  nghttp3_nv * nva;
  size_t nvlen;
};

c_typedef struct nghttp3_frame_headers nghttp3_frame_headers;

c_struct nghttp3_settings_entry {
  uint64_t id;
  uint64_t value;
};

c_typedef struct nghttp3_settings_entry nghttp3_settings_entry;

c_struct nghttp3_frame_settings {
  uint64_t type;
  size_t niv;
  nghttp3_settings_entry * iv;
  const nghttp3_settings * local_settings;
};

c_typedef struct nghttp3_frame_settings nghttp3_frame_settings;

c_struct nghttp3_frame_goaway {
  uint64_t type;
  int64_t id;
};

c_typedef struct nghttp3_frame_goaway nghttp3_frame_goaway;

c_struct nghttp3_frame_priority_update {
  uint64_t type;
  int64_t pri_elem_id;
  union {
    struct {
      uint8_t * data;
      size_t datalen;
    } ;
    nghttp3_pri pri;
  } ;
};

c_typedef struct nghttp3_frame_priority_update nghttp3_frame_priority_update;

c_struct nghttp3_frame_origin {
  uint64_t type;
  nghttp3_vec origin_list;
};

c_typedef struct nghttp3_frame_origin nghttp3_frame_origin;

c_union nghttp3_frame {
  nghttp3_frame_hd hd;
  nghttp3_frame_data data;
  nghttp3_frame_headers headers;
  nghttp3_frame_settings settings;
  nghttp3_frame_goaway goaway;
  nghttp3_frame_priority_update priority_update;
  nghttp3_frame_origin origin;
};

c_typedef union nghttp3_frame nghttp3_frame;

c_struct nghttp3_rcbuf {
  const nghttp3_mem * mem;
  uint8_t * base;
  size_t len;
  int32_t ref;
};

c_fwd struct nghttp3_memblock_hd;

c_typedef struct nghttp3_memblock_hd nghttp3_memblock_hd;

c_struct nghttp3_memblock_hd {
  union {
    nghttp3_memblock_hd * next;
    uint64_t pad;
  } ;
};

c_struct nghttp3_balloc {
  const nghttp3_mem * mem;
  size_t blklen;
  nghttp3_memblock_hd * head;
  nghttp3_buf buf;
};

c_typedef struct nghttp3_balloc nghttp3_balloc;

c_fwd struct nghttp3_opl_entry;

c_typedef struct nghttp3_opl_entry nghttp3_opl_entry;

c_struct nghttp3_opl_entry {
  nghttp3_opl_entry * next;
};

c_struct nghttp3_opl {
  nghttp3_opl_entry * head;
};

c_typedef struct nghttp3_opl nghttp3_opl;

c_proto void nghttp3_opl_push(nghttp3_opl * opl, nghttp3_opl_entry * ent);

c_fn static inline long long nghttp3_max_long_long_int(long long a, long long b) {
  return a < b ? b : a;
}

c_fn static inline long nghttp3_max_long_int(long a, long b) {
  return a < b ? b : a;
}

c_fn static inline int nghttp3_max_int(int a, int b) {
  return a < b ? b : a;
}

c_fn static inline short nghttp3_max_short_int(short a, short b) {
  return a < b ? b : a;
}

c_fn static inline signed char nghttp3_max_signed_char(signed char a, signed char b) {
  return a < b ? b : a;
}

c_fn static inline char nghttp3_max_char(char a, char b) {
  return a < b ? b : a;
}

c_fn static inline unsigned long long nghttp3_max_unsigned_long_long_int(unsigned long long a, unsigned long long b) {
  return a < b ? b : a;
}

c_fn static inline unsigned long nghttp3_max_unsigned_long_int(unsigned long a, unsigned long b) {
  return a < b ? b : a;
}

c_fn static inline unsigned int nghttp3_max_unsigned_int(unsigned int a, unsigned int b) {
  return a < b ? b : a;
}

c_fn static inline unsigned short nghttp3_max_unsigned_short_int(unsigned short a, unsigned short b) {
  return a < b ? b : a;
}

c_fn static inline unsigned char nghttp3_max_unsigned_char(unsigned char a, unsigned char b) {
  return a < b ? b : a;
}

c_fn static inline long long nghttp3_min_long_long_int(long long a, long long b) {
  return a < b ? a : b;
}

c_fn static inline long nghttp3_min_long_int(long a, long b) {
  return a < b ? a : b;
}

c_fn static inline int nghttp3_min_int(int a, int b) {
  return a < b ? a : b;
}

c_fn static inline short nghttp3_min_short_int(short a, short b) {
  return a < b ? a : b;
}

c_fn static inline signed char nghttp3_min_signed_char(signed char a, signed char b) {
  return a < b ? a : b;
}

c_fn static inline char nghttp3_min_char(char a, char b) {
  return a < b ? a : b;
}

c_fn static inline unsigned long long nghttp3_min_unsigned_long_long_int(unsigned long long a, unsigned long long b) {
  return a < b ? a : b;
}

c_fn static inline unsigned long nghttp3_min_unsigned_long_int(unsigned long a, unsigned long b) {
  return a < b ? a : b;
}

c_fn static inline unsigned int nghttp3_min_unsigned_int(unsigned int a, unsigned int b) {
  return a < b ? a : b;
}

c_fn static inline unsigned short nghttp3_min_unsigned_short_int(unsigned short a, unsigned short b) {
  return a < b ? a : b;
}

c_fn static inline unsigned char nghttp3_min_unsigned_char(unsigned char a, unsigned char b) {
  return a < b ? a : b;
}

c_struct nghttp3_objalloc {
  nghttp3_balloc balloc;
  nghttp3_opl opl;
};

c_typedef struct nghttp3_objalloc nghttp3_objalloc;

c_proto void nghttp3_objalloc_init(nghttp3_objalloc * objalloc, size_t blklen, const nghttp3_mem * mem);

c_struct nghttp3_range {
  uint64_t begin;
  uint64_t end;
};

c_typedef struct nghttp3_range nghttp3_range;

c_typedef void nghttp3_ksl_key;

c_fwd struct nghttp3_ksl_node;

c_typedef struct nghttp3_ksl_node nghttp3_ksl_node;

c_fwd struct nghttp3_ksl_blk;

c_typedef struct nghttp3_ksl_blk nghttp3_ksl_blk;

c_struct nghttp3_ksl_node {
  union {
    nghttp3_ksl_blk * blk;
    void * data;
  } ;
};

c_struct nghttp3_ksl_blk {
  union {
    struct {
      nghttp3_ksl_blk * next;
      nghttp3_ksl_blk * prev;
      nghttp3_ksl_node nodes[32];
      uint8_t * keys;
      uint32_t n;
      uint16_t aligned_keylen;
      uint8_t leaf;
    } ;
    nghttp3_opl_entry oplent;
  } ;
};

c_fn static inline void nghttp3_objalloc_ksl_blk_init(nghttp3_objalloc * objalloc, size_t nmemb, const nghttp3_mem * mem) {
  nghttp3_objalloc_init(objalloc, (((sizeof(nghttp3_ksl_blk)) + 15U) & ~(size_t)15U) * nmemb, mem);
}

c_fn static inline void nghttp3_objalloc_ksl_blk_release(nghttp3_objalloc * objalloc, nghttp3_ksl_blk * obj) {
  nghttp3_opl_push(&objalloc->opl, &obj->oplent);
}

c_fwd struct nghttp3_ksl_it;

c_typedef struct nghttp3_ksl_it nghttp3_ksl_it;

c_struct nghttp3_ksl_it {
  nghttp3_ksl_blk * blk;
  size_t i;
};

c_fn static inline const nghttp3_ksl_key * nghttp3_ksl_blk_nth_key(const nghttp3_ksl_blk * blk, size_t n) {
  return blk->keys + n * blk->aligned_keylen;
}

c_fn static inline void * nghttp3_ksl_it_get(const nghttp3_ksl_it * it) {
  return it->blk->nodes[it->i].data;
}

c_fn static inline void nghttp3_ksl_it_next(nghttp3_ksl_it * it) {
  if (++it->i == it->blk->n && it->blk->next) {
    it->blk = it->blk->next;
    it->i = 0;
  }
}

c_fn static inline int nghttp3_ksl_it_end(const nghttp3_ksl_it * it) {
  return it->blk->n == it->i && it->blk->next == ((void *)0);
}

c_fn static inline const nghttp3_ksl_key * nghttp3_ksl_it_key(const nghttp3_ksl_it * it) {
  return nghttp3_ksl_blk_nth_key(it->blk, it->i);
}

c_fn static inline int nghttp3_ksl_range_compar(const nghttp3_ksl_key * lhs, const nghttp3_ksl_key * rhs) {
  const nghttp3_range * a = (const nghttp3_range *)lhs;
  const nghttp3_range * b = (const nghttp3_range *)rhs;
  return a->begin < b->begin;
}

c_fn static inline int nghttp3_ksl_range_exclusive_compar(const nghttp3_ksl_key * lhs, const nghttp3_ksl_key * rhs) {
  const nghttp3_range * a = (const nghttp3_range *)lhs;
  const nghttp3_range * b = (const nghttp3_range *)rhs;
  return a->begin < b->begin && !(nghttp3_max_unsigned_long_int((a->begin), (b->begin)) < nghttp3_min_unsigned_long_int((a->end), (b->end)));
}

c_fn static inline int nghttp3_ksl_uint64_less(const nghttp3_ksl_key * lhs, const nghttp3_ksl_key * rhs) {
  return *(const uint64_t *)lhs < *(const uint64_t *)rhs;
}

c_fn static inline int nghttp3_ksl_int64_greater(const nghttp3_ksl_key * lhs, const nghttp3_ksl_key * rhs) {
  return *(const int64_t *)lhs > *(const int64_t *)rhs;
}

c_struct nghttp3_qpack_huffman_decode_context {
  uint16_t fstate;
  uint8_t flags;
};

c_typedef struct nghttp3_qpack_huffman_decode_context nghttp3_qpack_huffman_decode_context;

c_fn static inline size_t nghttp3_qpack_huffman_estimate_decode_length(size_t len) {
  return len * 8 / 5;
}

c_struct nghttp3_qpack_read_state {
  nghttp3_qpack_huffman_decode_context huffman_ctx;
  nghttp3_buf namebuf;
  nghttp3_buf valuebuf;
  nghttp3_rcbuf * name;
  nghttp3_rcbuf * value;
  uint64_t left;
  size_t prefix;
  size_t shift;
  uint64_t absidx;
  int never;
  int dynamic;
  int huffman_encoded;
};

c_typedef struct nghttp3_qpack_read_state nghttp3_qpack_read_state;

c_enum nghttp3_qpack_request_stream_state {
  NGHTTP3_QPACK_RS_STATE_RICNT,
  NGHTTP3_QPACK_RS_STATE_DBASE_SIGN,
  NGHTTP3_QPACK_RS_STATE_DBASE,
  NGHTTP3_QPACK_RS_STATE_OPCODE,
  NGHTTP3_QPACK_RS_STATE_READ_INDEX,
  NGHTTP3_QPACK_RS_STATE_CHECK_NAME_HUFFMAN,
  NGHTTP3_QPACK_RS_STATE_READ_NAMELEN,
  NGHTTP3_QPACK_RS_STATE_READ_NAME_HUFFMAN,
  NGHTTP3_QPACK_RS_STATE_READ_NAME,
  NGHTTP3_QPACK_RS_STATE_CHECK_VALUE_HUFFMAN,
  NGHTTP3_QPACK_RS_STATE_READ_VALUELEN,
  NGHTTP3_QPACK_RS_STATE_READ_VALUE_HUFFMAN,
  NGHTTP3_QPACK_RS_STATE_READ_VALUE,
  NGHTTP3_QPACK_RS_STATE_BLOCKED
};

c_typedef enum nghttp3_qpack_request_stream_state nghttp3_qpack_request_stream_state;

c_enum nghttp3_qpack_request_stream_opcode {
  NGHTTP3_QPACK_RS_OPCODE_INDEXED,
  NGHTTP3_QPACK_RS_OPCODE_INDEXED_PB,
  NGHTTP3_QPACK_RS_OPCODE_INDEXED_NAME,
  NGHTTP3_QPACK_RS_OPCODE_INDEXED_NAME_PB,
  NGHTTP3_QPACK_RS_OPCODE_LITERAL
};

c_typedef enum nghttp3_qpack_request_stream_opcode nghttp3_qpack_request_stream_opcode;

c_struct nghttp3_qpack_stream_context {
  nghttp3_qpack_read_state rstate;
  const nghttp3_mem * mem;
  int64_t stream_id;
  uint64_t ricnt;
  uint64_t base;
  nghttp3_qpack_request_stream_state state;
  nghttp3_qpack_request_stream_opcode opcode;
  int dbase_sign;
};

c_typedef uint64_t nghttp3_stream_type;

c_struct nghttp3_varint_read_state {
  uint64_t acc;
  size_t left;
};

c_typedef struct nghttp3_varint_read_state nghttp3_varint_read_state;

c_struct nghttp3_stream_read_state {
  nghttp3_varint_read_state rvint;
  nghttp3_settings_entry iv;
  nghttp3_frame fr;
  uint64_t left;
  int state;
};

c_typedef struct nghttp3_stream_read_state nghttp3_stream_read_state;

c_enum nghttp3_stream_http_state {
  NGHTTP3_HTTP_STATE_NONE,
  NGHTTP3_HTTP_STATE_REQ_INITIAL,
  NGHTTP3_HTTP_STATE_REQ_HEADERS_BEGIN,
  NGHTTP3_HTTP_STATE_REQ_HEADERS_END,
  NGHTTP3_HTTP_STATE_REQ_DATA_BEGIN,
  NGHTTP3_HTTP_STATE_REQ_DATA_END,
  NGHTTP3_HTTP_STATE_REQ_TRAILERS_BEGIN,
  NGHTTP3_HTTP_STATE_REQ_TRAILERS_END,
  NGHTTP3_HTTP_STATE_REQ_END,
  NGHTTP3_HTTP_STATE_RESP_INITIAL,
  NGHTTP3_HTTP_STATE_RESP_HEADERS_BEGIN,
  NGHTTP3_HTTP_STATE_RESP_HEADERS_END,
  NGHTTP3_HTTP_STATE_RESP_DATA_BEGIN,
  NGHTTP3_HTTP_STATE_RESP_DATA_END,
  NGHTTP3_HTTP_STATE_RESP_TRAILERS_BEGIN,
  NGHTTP3_HTTP_STATE_RESP_TRAILERS_END,
  NGHTTP3_HTTP_STATE_RESP_END
};

c_typedef enum nghttp3_stream_http_state nghttp3_stream_http_state;

c_typedef struct nghttp3_stream nghttp3_stream;

c_typedef int (*nghttp3_stream_acked_data)(nghttp3_stream *, int64_t, uint64_t, void *);

c_struct nghttp3_stream_callbacks {
  nghttp3_stream_acked_data acked_data;
};

c_typedef struct nghttp3_stream_callbacks nghttp3_stream_callbacks;

c_struct nghttp3_http_state {
  int64_t content_length;
  int64_t recv_content_length;
  nghttp3_pri pri;
  int32_t status_code;
  uint32_t flags;
};

c_struct nghttp3_stream {
  union {
    struct {
      const nghttp3_mem * mem;
      nghttp3_objalloc * out_chunk_objalloc;
      nghttp3_objalloc * stream_objalloc;
      nghttp3_tnode node;
      nghttp3_pq_entry qpack_blocked_pe;
      nghttp3_stream_callbacks callbacks;
      nghttp3_ringbuf frq;
      nghttp3_ringbuf chunks;
      nghttp3_ringbuf outq;
      nghttp3_ringbuf inq;
      nghttp3_qpack_stream_context qpack_sctx;
      size_t field_blocklen;
      nghttp3_conn * conn;
      void * user_data;
      uint64_t unsent_bytes;
      size_t outq_idx;
      uint64_t ack_base;
      uint64_t ack_offset;
      uint64_t unscheduled_nwrite;
      nghttp3_stream_type type;
      nghttp3_stream_read_state rstate;
      struct {
        uint64_t offset;
      } tx;
      struct {
        nghttp3_stream_http_state hstate;
        nghttp3_http_state http;
      } rx;
      uint64_t close_rx_app_error_code;
      uint64_t close_tx_app_error_code;
      uint32_t close_flags;
      uint16_t flags;
    } ;
    nghttp3_opl_entry oplent;
  } ;
};

c_fn static inline void nghttp3_objalloc_stream_init(nghttp3_objalloc * objalloc, size_t nmemb, const nghttp3_mem * mem) {
  nghttp3_objalloc_init(objalloc, (((sizeof(nghttp3_stream)) + 15U) & ~(size_t)15U) * nmemb, mem);
}

c_fn static inline void nghttp3_objalloc_stream_release(nghttp3_objalloc * objalloc, nghttp3_stream * obj) {
  nghttp3_opl_push(&objalloc->opl, &obj->oplent);
}

c_global extern const uint8_t nghttp3_downcase_tbl[];

c_fn static inline uint8_t nghttp3_downcase_byte(uint8_t c) {
  return nghttp3_downcase_tbl[c];
}

c_enum sfparse_type {
  SFPARSE_TYPE_BOOLEAN,
  SFPARSE_TYPE_INTEGER,
  SFPARSE_TYPE_DECIMAL,
  SFPARSE_TYPE_STRING,
  SFPARSE_TYPE_TOKEN,
  SFPARSE_TYPE_BYTESEQ,
  SFPARSE_TYPE_INNER_LIST,
  SFPARSE_TYPE_DATE,
  SFPARSE_TYPE_DISPSTRING
};

c_typedef enum sfparse_type sfparse_type;

c_struct sfparse_vec {
  uint8_t * base;
  size_t len;
};

c_typedef struct sfparse_vec sfparse_vec;

c_struct sfparse_decimal {
  int64_t numer;
  int64_t denom;
};

c_typedef struct sfparse_decimal sfparse_decimal;

c_struct sfparse_value {
  sfparse_type type;
  uint32_t flags;
  union {
    int boolean;
    int64_t integer;
    sfparse_decimal decimal;
    sfparse_vec vec;
  } ;
};

c_typedef struct sfparse_value sfparse_value;

c_struct sfparse_parser {
  const uint8_t * pos;
  const uint8_t * end;
  uint32_t state;
};

c_typedef struct sfparse_parser sfparse_parser;

c_proto void sfparse_parser_init(sfparse_parser * sfp, const uint8_t * data, size_t datalen);

c_proto int sfparse_parser_dict(sfparse_parser * sfp, sfparse_vec * dest_key, sfparse_value * dest_value);

c_fn static int memieq(const void * a, const void * b, size_t n) {
  size_t i;
  const uint8_t * aa = a;
  const uint8_t * bb = b;
  for (i = 0; i < n; ++i) {
    if (aa[i] != nghttp3_downcase_byte(bb[i])) {
      return 0;
    }
  }
  return 1;
}

c_fn static int32_t parse_status_code(const uint8_t * s, size_t len) {
  if (len != 3 || '1' > s[0] || s[0] > '9' || '0' > s[1] || s[1] > '9' || '0' > s[2] || s[2] > '9') {
    return -1;
  }
  return (s[0] - '0') * 100 + (s[1] - '0') * 10 + (s[2] - '0');
}

c_fn static int64_t parse_uint(const uint8_t * s, size_t len) {
  uint64_t n = 0;
  uint32_t c;
  size_t i;
  if (len == 0) {
    return -1;
  }
  for (i = 0; i < len; ++i) {
    if ('0' > s[i] || s[i] > '9') {
      return -1;
    }
    c = s[i] - '0';
    if (n > (((1ULL << 62) - 1) - c) / 10) {
      return -1;
    }
    n = n * 10 + c;
  }
  return (int64_t)n;
}

c_fn static int check_pseudo_header(nghttp3_http_state * http, const nghttp3_qpack_nv * nv, uint32_t flag) {
  if ((http->flags & flag) || nv->value->len == 0) {
    return 0;
  }
  http->flags |= flag;
  return 1;
}

c_fn static int expect_response_body(const nghttp3_http_state * http) {
  return (http->flags & 256U) == 0 && http->status_code / 100 != 1 && http->status_code != 304 && http->status_code != 204;
}

c_fn static int check_path_flags(const nghttp3_http_state * http) {
  return (http->flags & 4096U) == 0 || ((http->flags & 1024U) || ((http->flags & 512U) && (http->flags & 2048U)));
}

c_fn static int is_ws(uint8_t c) {
  switch (c) {
  case ' ':
  case '\x09':
    return 1;
  default:
    return 0;
  }
}

c_fn int nghttp3_http_parse_priority(nghttp3_pri * dest, const uint8_t * value, size_t valuelen) {
  nghttp3_pri pri = *dest;
  sfparse_parser sfp;
  sfparse_vec key;
  sfparse_value val;
  int rv;
  sfparse_parser_init(&sfp, value, valuelen);
  for (; ; ) {
    rv = sfparse_parser_dict(&sfp, &key, &val);
    if (rv != 0) {
      if (rv == -2) {
        break;
      }
      return -101;
    }
    if (key.len != 1) {
      continue;
    }
    switch (key.base[0]) {
    case 'i':
      if (val.type != SFPARSE_TYPE_BOOLEAN) {
        return -101;
      }
    pri.inc = (uint8_t)val.boolean;
    break;
    case 'u':
      if (val.type != SFPARSE_TYPE_INTEGER || val.integer < 0 || 7 < val.integer) {
        return -101;
      }
    pri.urgency = (uint32_t)val.integer;
    break;
    }
  }
  *dest = pri;
  return 0;
}

c_fn int nghttp3_pri_parse_priority_versioned(int pri_version, nghttp3_pri * dest, const uint8_t * value, size_t valuelen) {
  (void)pri_version;
  return nghttp3_http_parse_priority(dest, value, valuelen);
}

c_global static const int8_t VALID_AUTHORITY_CHARS[256] = {
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 1, 0, 0, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 0,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 0, 1, 0, 0,
  0, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 0, 1, 0, 1,
  0, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 0, 0, 0, 1
};

c_fn static int check_authority(const uint8_t * value, size_t len) {
  const uint8_t * last;
  for (last = value + len; value != last; ++value) {
    if (!VALID_AUTHORITY_CHARS[*value]) {
      return 0;
    }
  }
  return 1;
}

c_fn static int check_scheme(const uint8_t * value, size_t len) {
  const uint8_t * last;
  if (len == 0) {
    return 0;
  }
  if (!(('A' <= *value && *value <= 'Z') || ('a' <= *value && *value <= 'z'))) {
    return 0;
  }
  last = value + len;
  ++value;
  for (; value != last; ++value) {
    if (!(('A' <= *value && *value <= 'Z') || ('a' <= *value && *value <= 'z') || ('0' <= *value && *value <= '9') || *value == '+' || *value == '-' || *value == '.')) {
      return 0;
    }
  }
  return 1;
}

c_global static const int8_t VALID_TOKEN_CHARS[256] = {
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 1, 0, 1, 1, 1, 1, 1,
  0, 0, 1, 1, 0, 1, 1, 0,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 0, 0, 0, 0, 0, 0,
  0, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 0, 0, 0, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 0, 1, 0, 1
};

c_fn static int check_token(const uint8_t * value, size_t len) {
  const uint8_t * last;
  if (len == 0) {
    return 0;
  }
  for (last = value + len; value != last; ++value) {
    if (!VALID_TOKEN_CHARS[*value]) {
      return 0;
    }
  }
  return 1;
}

c_global static const int8_t VALID_PATH_CHARS[256] = {
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 0,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1
};

c_fn static int check_path(const uint8_t * value, size_t len) {
  const uint8_t * last;
  for (last = value + len; value != last; ++value) {
    if (!VALID_PATH_CHARS[*value]) {
      return 0;
    }
  }
  return 1;
}

c_fn static int http_request_on_header(nghttp3_http_state * http, const nghttp3_qpack_nv * nv, int trailers, int connect_protocol) {
  nghttp3_pri pri;
  switch (nv->token) {
  case NGHTTP3_QPACK_TOKEN__AUTHORITY:
    if (!check_authority(nv->value->base, nv->value->len) || !check_pseudo_header(http, nv, 1U)) {
      return -105;
    }
  break;
  case NGHTTP3_QPACK_TOKEN__METHOD:
    if (!check_token(nv->value->base, nv->value->len) || !check_pseudo_header(http, nv, 4U)) {
      return -105;
    }
  switch (nv->value->len) {
  case 4:
    if ((((sizeof((("HEAD")))) - 1) == (nv->value->len) && memcmp(("HEAD"), (nv->value->base), (nv->value->len)) == 0)) {
      http->flags |= 256U;
    }
  break;
  case 7:
    switch (nv->value->base[6]) {
    case 'T':
      if ((((sizeof((("CONNECT")))) - 1) == (nv->value->len) && memcmp(("CONNECT"), (nv->value->base), (nv->value->len)) == 0)) {
        http->flags |= 128U;
      }
    break;
    case 'S':
      if ((((sizeof((("OPTIONS")))) - 1) == (nv->value->len) && memcmp(("OPTIONS"), (nv->value->base), (nv->value->len)) == 0)) {
        http->flags |= 512U;
      }
    break;
    }
  break;
  }
  break;
  case NGHTTP3_QPACK_TOKEN__PATH:
    if (!check_path(nv->value->base, nv->value->len) || !check_pseudo_header(http, nv, 2U)) {
      return -105;
    }
  if (nv->value->base[0] == '/') {
    http->flags |= 1024U;
  } else
    if (nv->value->len == 1 && nv->value->base[0] == '*') {
      http->flags |= 2048U;
    }
  break;
  case NGHTTP3_QPACK_TOKEN__SCHEME:
    if (!check_scheme(nv->value->base, nv->value->len) || !check_pseudo_header(http, nv, 8U)) {
      return -105;
    }
  if ((((sizeof((("http")))) - 1) == (nv->value->len) && memieq(("http"), (nv->value->base), (nv->value->len))) || (((sizeof((("https")))) - 1) == (nv->value->len) && memieq(("https"), (nv->value->base), (nv->value->len)))) {
    http->flags |= 4096U;
  }
  break;
  case NGHTTP3_QPACK_TOKEN__PROTOCOL:
    if (!connect_protocol || !check_token(nv->value->base, nv->value->len) || !check_pseudo_header(http, nv, 16384U)) {
      return -105;
    }
  break;
  case NGHTTP3_QPACK_TOKEN_HOST:
    if (!check_authority(nv->value->base, nv->value->len)) {
      return -106;
    }
  if (!check_pseudo_header(http, nv, 16U)) {
    return -105;
  }
  break;
  case NGHTTP3_QPACK_TOKEN_CONTENT_LENGTH:
    {
      if (trailers || (http->flags & 128U)) {
        return -106;
      }
      if (http->content_length != -1) {
        return -105;
      }
      http->content_length = parse_uint(nv->value->base, nv->value->len);
      if (http->content_length == -1) {
        return -105;
      }
      break;
    }
  case NGHTTP3_QPACK_TOKEN_CONNECTION:
  case NGHTTP3_QPACK_TOKEN_KEEP_ALIVE:
  case NGHTTP3_QPACK_TOKEN_PROXY_CONNECTION:
  case NGHTTP3_QPACK_TOKEN_TRANSFER_ENCODING:
  case NGHTTP3_QPACK_TOKEN_UPGRADE:
    return -105;
  case NGHTTP3_QPACK_TOKEN_TE:
    if (!(((sizeof((("trailers")))) - 1) == (nv->value->len) && memieq(("trailers"), (nv->value->base), (nv->value->len)))) {
      return -105;
    }
  break;
  case NGHTTP3_QPACK_TOKEN_PRIORITY:
    if (!nghttp3_check_header_value(nv->value->base, nv->value->len)) {
      http->flags &= ~32768U;
      http->flags |= 65536U;
      return -106;
    }
  if (trailers || (http->flags & 65536U)) {
    break;
  }
  pri = http->pri;
  if (nv->value->len <= 8 && nghttp3_http_parse_priority(&pri, nv->value->base, nv->value->len) == 0) {
    http->pri = pri;
    http->flags |= 32768U;
    break;
  }
  http->flags &= ~32768U;
  http->flags |= 65536U;
  break;
  default:
    if (nv->name->base[0] == ':') {
      return -105;
    }
  if (!nghttp3_check_header_value(nv->value->base, nv->value->len)) {
    return -106;
  }
  }
  return 0;
}

c_fn static int http_response_on_header(nghttp3_http_state * http, const nghttp3_qpack_nv * nv, int trailers) {
  switch (nv->token) {
  case NGHTTP3_QPACK_TOKEN__STATUS:
    {
      if (!check_pseudo_header(http, nv, 32U)) {
        return -105;
      }
      http->status_code = parse_status_code(nv->value->base, nv->value->len);
      if (http->status_code == -1 || http->status_code == 101) {
        return -105;
      }
      break;
    }
  case NGHTTP3_QPACK_TOKEN_CONTENT_LENGTH:
    {
      if (trailers) {
        return -106;
      }
      if (http->status_code == 204) {
        if (http->content_length != -1 || !(((sizeof((("0")))) - 1) == (nv->value->len) && memieq(("0"), (nv->value->base), (nv->value->len)))) {
          return -105;
        }
        http->content_length = 0;
        return -106;
      }
      if (http->status_code / 100 == 1 || (http->status_code / 100 == 2 && (http->flags & 128U))) {
        return -106;
      }
      if (http->content_length != -1) {
        return -105;
      }
      http->content_length = parse_uint(nv->value->base, nv->value->len);
      if (http->content_length == -1) {
        return -105;
      }
      break;
    }
  case NGHTTP3_QPACK_TOKEN_CONNECTION:
  case NGHTTP3_QPACK_TOKEN_KEEP_ALIVE:
  case NGHTTP3_QPACK_TOKEN_PROXY_CONNECTION:
  case NGHTTP3_QPACK_TOKEN_TRANSFER_ENCODING:
  case NGHTTP3_QPACK_TOKEN_UPGRADE:
    return -105;
  case NGHTTP3_QPACK_TOKEN_TE:
    if (!(((sizeof((("trailers")))) - 1) == (nv->value->len) && memieq(("trailers"), (nv->value->base), (nv->value->len)))) {
      return -105;
    }
  break;
  default:
    if (nv->name->base[0] == ':') {
      return -105;
    }
  if (!nghttp3_check_header_value(nv->value->base, nv->value->len)) {
    return -106;
  }
  }
  return 0;
}

c_proto static int http_check_nonempty_header_name(const uint8_t * name, size_t len);

c_fn int nghttp3_http_on_header(nghttp3_http_state * http, const nghttp3_qpack_nv * nv, int request, int trailers, int connect_protocol) {
  if (nv->name->len == 0) {
    http->flags |= 64U;
    return -106;
  }
  if (nv->name->base[0] == ':') {
    if (nv->token == -1 || trailers || (http->flags & 64U)) {
      return -105;
    }
  } else {
    http->flags |= 64U;
    switch (http_check_nonempty_header_name(nv->name->base, nv->name->len)) {
    case 0:
      return -106;
    case -1:
      return -105;
    }
  }
  ((void)(sizeof(((nv->name->len > 0) ? 1 : 0))), __c_stmt_expr({ if (nv->name->len > 0) { } else __assert_fail("nv->name->len > 0", __FILE__, 576, __PRETTY_FUNCTION__); }));
  if (request) {
    return http_request_on_header(http, nv, trailers, connect_protocol);
  }
  return http_response_on_header(http, nv, trailers);
}

c_fn int nghttp3_http_on_request_headers(nghttp3_http_state * http) {
  if (!(http->flags & 16384U) && (http->flags & 128U)) {
    if ((http->flags & (8U | 2U)) || (http->flags & 1U) == 0) {
      return -105;
    }
  } else {
    if ((http->flags & (4U | 2U | 8U)) != (4U | 2U | 8U) || (http->flags & (1U | 16U)) == 0) {
      return -105;
    }
    if ((http->flags & 16384U) && ((http->flags & 128U) == 0 || (http->flags & 1U) == 0)) {
      return -105;
    }
    if (!check_path_flags(http)) {
      return -105;
    }
  }
  return 0;
}

c_fn int nghttp3_http_on_response_headers(nghttp3_http_state * http) {
  if ((http->flags & 32U) == 0) {
    return -105;
  }
  if (http->status_code / 100 == 1) {
    http->flags = (http->flags & (128U | 256U | 512U)) | 8192U;
    http->content_length = -1;
    http->status_code = -1;
    return 0;
  }
  http->flags &= ~8192U;
  if (!expect_response_body(http)) {
    http->content_length = 0;
  }
  return 0;
}

c_fn int nghttp3_http_on_remote_end_stream(const nghttp3_stream * stream) {
  if ((stream->rx.http.flags & 8192U) || (stream->rx.http.content_length != -1 && stream->rx.http.content_length != stream->rx.http.recv_content_length)) {
    return -107;
  }
  return 0;
}

c_fn int nghttp3_http_on_data_chunk(nghttp3_stream * stream, size_t n) {
  if (stream->rx.http.flags & 8192U) {
    return -107;
  }
  if (stream->rx.http.content_length != -1) {
    if ((uint64_t)n > (uint64_t)(stream->rx.http.content_length - stream->rx.http.recv_content_length)) {
      return -107;
    }
    stream->rx.http.recv_content_length += (int64_t)n;
  }
  return 0;
}

c_fn void nghttp3_http_record_request_method(nghttp3_stream * stream, const nghttp3_nv * nva, size_t nvlen) {
  size_t i;
  const nghttp3_nv * nv;
  for (i = 0; i < nvlen; ++i) {
    nv = &nva[i];
    if (!(nv->namelen == 7 && nv->name[6] == 'd' && memcmp(":metho", nv->name, nv->namelen - 1) == 0)) {
      continue;
    }
    if ((((sizeof((("CONNECT")))) - 1) == (nv->valuelen) && memcmp(("CONNECT"), (nv->value), (nv->valuelen)) == 0)) {
      stream->rx.http.flags |= 128U;
      return;
    }
    if ((((sizeof((("HEAD")))) - 1) == (nv->valuelen) && memcmp(("HEAD"), (nv->value), (nv->valuelen)) == 0)) {
      stream->rx.http.flags |= 256U;
      return;
    }
    return;
  }
}

c_global static const int8_t VALID_HD_NAME_CHARS[256] = {
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 1, 0, 1, 1, 1, 1, 1,
  0, 0, 1, 1, 0, 1, 1, 0,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 0, 0, 0, 0, 0, 0,
  0, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, -1, -1, -1, -1, -1,
  -1, -1, -1, 0, 0, 0, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 0, 1, 0, 1
};

c_fn int nghttp3_check_header_name(const uint8_t * name, size_t len)
  requires readable_or_empty(name, len);
  ensures check_hd_name_post(name, len, ret);
{
  const uint8_t * last;
  if (len == 0) {
    return 0;
  }
  if (*name == ':') {
    if (len == 1) {
      return 0;
    }
    ++name;
    .-len;
  }
  for (last = name + len; name != last; ++name) {
    if (VALID_HD_NAME_CHARS[*name] != 1) {
      return 0;
    }
  }
  return 1;
}

c_fn static int http_check_nonempty_header_name(const uint8_t * name, size_t len) {
  const uint8_t * last;
  int rv = 1;
  for (last = name + len; name != last; ++name) {
    switch (VALID_HD_NAME_CHARS[*name]) {
    case -1:
      return -1;
    case 0:
      rv = 0;
    break;
    }
  }
  return rv;
}

c_global static const int8_t VALID_HD_VALUE_CHARS[256] = {
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 1, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 0,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1,
  1, 1, 1, 1, 1, 1, 1, 1
};

c_fn int nghttp3_check_header_value(const uint8_t * value, size_t len)
  requires readable_or_empty(value, len);
  ensures check_hd_val_post(value, len, ret);
{
  const uint8_t * last;
  switch (len) {
  case 0:
    return 1;
  case 1:
    if (is_ws(*value)) {
      return 0;
    }
  break;
  default:
    if (is_ws(*value) || is_ws(*(value + len - 1))) {
      return 0;
    }
  }
  last = value + len;
  for (; value != last; ++value) {
    if (!VALID_HD_VALUE_CHARS[*value]) {
      return 0;
    }
  }
  return 1;
}

c_fn int nghttp3_pri_eq(const nghttp3_pri * a, const nghttp3_pri * b)
  requires initialized(a->urgency) && initialized(a->inc) && initialized(b->urgency) && initialized(b->inc);
  ensures ret == ((a->urgency == b->urgency && a->inc == b->inc) ? 1 : 0);
{
  return a->urgency == b->urgency && a->inc == b->inc;
}

c_tu_end httpTU

end Nghttp3.Lib.Http
