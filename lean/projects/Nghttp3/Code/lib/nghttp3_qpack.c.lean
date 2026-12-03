import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp3.Lib.Qpack

open C99

c_tu_begin qpackTU "lib/nghttp3_qpack.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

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

c_fwd struct nghttp3_rcbuf;

c_typedef struct nghttp3_rcbuf nghttp3_rcbuf;

c_proto void nghttp3_rcbuf_incref(nghttp3_rcbuf * rcbuf);

c_proto void nghttp3_rcbuf_decref(nghttp3_rcbuf * rcbuf);

c_struct nghttp3_buf {
  uint8_t * begin;
  uint8_t * end;
  uint8_t * pos;
  uint8_t * last;
};

c_typedef struct nghttp3_buf nghttp3_buf;

c_proto void nghttp3_buf_init(nghttp3_buf * buf);

c_proto void nghttp3_buf_free(nghttp3_buf * buf, const nghttp3_mem * mem);

c_proto size_t nghttp3_buf_left(const nghttp3_buf * buf);

c_proto size_t nghttp3_buf_len(const nghttp3_buf * buf);

c_proto void nghttp3_buf_reset(nghttp3_buf * buf);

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

c_fwd struct nghttp3_qpack_encoder;

c_typedef struct nghttp3_qpack_encoder nghttp3_qpack_encoder;

c_proto int nghttp3_qpack_encoder_new(nghttp3_qpack_encoder * * pencoder, size_t hard_max_dtable_capacity, const nghttp3_mem * mem);

c_proto int nghttp3_qpack_encoder_new2(nghttp3_qpack_encoder * * pencoder, size_t hard_max_dtable_capacity, uint64_t seed, const nghttp3_mem * mem);

c_proto void nghttp3_qpack_encoder_del(nghttp3_qpack_encoder * encoder);

c_proto int nghttp3_qpack_encoder_encode(nghttp3_qpack_encoder * encoder, nghttp3_buf * pbuf, nghttp3_buf * rbuf, nghttp3_buf * ebuf, int64_t stream_id, const nghttp3_nv * nva, size_t nvlen);

c_proto nghttp3_ssize nghttp3_qpack_encoder_read_decoder(nghttp3_qpack_encoder * encoder, const uint8_t * src, size_t srclen);

c_proto void nghttp3_qpack_encoder_set_max_dtable_capacity(nghttp3_qpack_encoder * encoder, size_t max_dtable_capacity);

c_proto void nghttp3_qpack_encoder_set_max_blocked_streams(nghttp3_qpack_encoder * encoder, size_t max_blocked_streams);

c_proto void nghttp3_qpack_encoder_set_indexing_strat(nghttp3_qpack_encoder * encoder, nghttp3_qpack_indexing_strat strat);

c_proto void nghttp3_qpack_encoder_ack_everything(nghttp3_qpack_encoder * encoder);

c_proto size_t nghttp3_qpack_encoder_get_num_blocked_streams(nghttp3_qpack_encoder * encoder);

c_proto size_t nghttp3_qpack_encoder_get_num_blocked_streams2(const nghttp3_qpack_encoder * encoder);

c_proto void nghttp3_qpack_encoder_set_max_concurrent_streams(nghttp3_qpack_encoder * encoder, size_t max_concurrent_streams);

c_fwd struct nghttp3_qpack_stream_context;

c_typedef struct nghttp3_qpack_stream_context nghttp3_qpack_stream_context;

c_proto int nghttp3_qpack_stream_context_new(nghttp3_qpack_stream_context * * psctx, int64_t stream_id, const nghttp3_mem * mem);

c_proto void nghttp3_qpack_stream_context_del(nghttp3_qpack_stream_context * sctx);

c_proto uint64_t nghttp3_qpack_stream_context_get_ricnt(nghttp3_qpack_stream_context * sctx);

c_proto uint64_t nghttp3_qpack_stream_context_get_ricnt2(const nghttp3_qpack_stream_context * sctx);

c_proto void nghttp3_qpack_stream_context_reset(nghttp3_qpack_stream_context * sctx);

c_fwd struct nghttp3_qpack_decoder;

c_typedef struct nghttp3_qpack_decoder nghttp3_qpack_decoder;

c_proto int nghttp3_qpack_decoder_new(nghttp3_qpack_decoder * * pdecoder, size_t hard_max_dtable_capacity, size_t max_blocked_streams, const nghttp3_mem * mem);

c_proto void nghttp3_qpack_decoder_del(nghttp3_qpack_decoder * decoder);

c_proto nghttp3_ssize nghttp3_qpack_decoder_read_encoder(nghttp3_qpack_decoder * decoder, const uint8_t * src, size_t srclen);

c_proto uint64_t nghttp3_qpack_decoder_get_icnt(const nghttp3_qpack_decoder * decoder);

c_proto nghttp3_ssize nghttp3_qpack_decoder_read_request(nghttp3_qpack_decoder * decoder, nghttp3_qpack_stream_context * sctx, nghttp3_qpack_nv * nv, uint8_t * pflags, const uint8_t * src, size_t srclen, int fin);

c_proto void nghttp3_qpack_decoder_write_decoder(nghttp3_qpack_decoder * decoder, nghttp3_buf * dbuf);

c_proto size_t nghttp3_qpack_decoder_get_decoder_streamlen(nghttp3_qpack_decoder * decoder);

c_proto size_t nghttp3_qpack_decoder_get_decoder_streamlen2(const nghttp3_qpack_decoder * decoder);

c_proto int nghttp3_qpack_decoder_cancel_stream(nghttp3_qpack_decoder * decoder, int64_t stream_id);

c_proto int nghttp3_qpack_decoder_set_max_dtable_capacity(nghttp3_qpack_decoder * decoder, size_t max_dtable_capacity);

c_proto void nghttp3_qpack_decoder_set_max_concurrent_streams(nghttp3_qpack_decoder * decoder, size_t max_concurrent_streams);

c_struct nghttp3_rcbuf {
  const nghttp3_mem * mem;
  uint8_t * base;
  size_t len;
  int32_t ref;
};

c_proto int nghttp3_rcbuf_new(nghttp3_rcbuf * * rcbuf_ptr, size_t size, const nghttp3_mem * mem);

c_proto int nghttp3_rcbuf_new2(nghttp3_rcbuf * * rcbuf_ptr, const uint8_t * src, size_t srclen, const nghttp3_mem * mem);

c_proto void * nghttp3_mem_malloc(const nghttp3_mem * mem, size_t size);

c_proto void nghttp3_mem_free(const nghttp3_mem * mem, void * ptr);

c_typedef uint64_t nghttp3_map_key_type;

c_struct nghttp3_map {
  nghttp3_map_key_type * keys;
  size_t * psl;
  void * * data;
  const nghttp3_mem * mem;
  uint64_t seed;
  size_t size;
  size_t hashbits;
};

c_typedef struct nghttp3_map nghttp3_map;

c_proto void nghttp3_map_init(nghttp3_map * map, uint64_t seed, const nghttp3_mem * mem);

c_proto void nghttp3_map_free(nghttp3_map * map);

c_proto int nghttp3_map_insert(nghttp3_map * map, nghttp3_map_key_type key, void * data);

c_proto void * nghttp3_map_find(const nghttp3_map * map, nghttp3_map_key_type key);

c_proto int nghttp3_map_remove(nghttp3_map * map, nghttp3_map_key_type key);

c_proto void nghttp3_map_clear(nghttp3_map * map);

c_proto size_t nghttp3_map_size(const nghttp3_map * map);

c_proto int nghttp3_map_each(const nghttp3_map * map, int (*func)(void *, void *), void * ptr);

c_struct nghttp3_pq_entry {
  size_t index;
};

c_typedef struct nghttp3_pq_entry nghttp3_pq_entry;

c_typedef int (*nghttp3_pq_less)(const nghttp3_pq_entry *, const nghttp3_pq_entry *);

c_struct nghttp3_pq {
  nghttp3_pq_entry * * q;
  const nghttp3_mem * mem;
  size_t length;
  size_t capacity;
  nghttp3_pq_less less;
};

c_typedef struct nghttp3_pq nghttp3_pq;

c_proto void nghttp3_pq_init(nghttp3_pq * pq, nghttp3_pq_less less, const nghttp3_mem * mem);

c_proto void nghttp3_pq_free(nghttp3_pq * pq);

c_proto int nghttp3_pq_push(nghttp3_pq * pq, nghttp3_pq_entry * item);

c_proto nghttp3_pq_entry * nghttp3_pq_top(const nghttp3_pq * pq);

c_proto int nghttp3_pq_empty(const nghttp3_pq * pq);

c_proto void nghttp3_pq_remove(nghttp3_pq * pq, nghttp3_pq_entry * item);

c_proto void nghttp3_pq_clear(nghttp3_pq * pq);

c_struct nghttp3_ringbuf {
  uint8_t * buf;
  const nghttp3_mem * mem;
  size_t nmemb;
  size_t size;
  size_t first;
  size_t len;
};

c_typedef struct nghttp3_ringbuf nghttp3_ringbuf;

c_proto int nghttp3_ringbuf_init(nghttp3_ringbuf * rb, size_t nmemb, size_t size, const nghttp3_mem * mem);

c_proto void nghttp3_ringbuf_free(nghttp3_ringbuf * rb);

c_proto void * nghttp3_ringbuf_push_front(nghttp3_ringbuf * rb);

c_proto void * nghttp3_ringbuf_push_back(nghttp3_ringbuf * rb);

c_proto void nghttp3_ringbuf_pop_front(nghttp3_ringbuf * rb);

c_proto void nghttp3_ringbuf_pop_back(nghttp3_ringbuf * rb);

c_proto void * nghttp3_ringbuf_get(nghttp3_ringbuf * rb, size_t offset);

c_fn static inline size_t nghttp3_ringbuf_len(const nghttp3_ringbuf * rb) {
  return rb->len;
}

c_proto int nghttp3_ringbuf_full(const nghttp3_ringbuf * rb);

c_proto int nghttp3_ringbuf_reserve(nghttp3_ringbuf * rb, size_t nmemb);

c_proto void nghttp3_buf_wrap_init(nghttp3_buf * buf, uint8_t * src, size_t len);

c_proto size_t nghttp3_buf_cap(const nghttp3_buf * buf);

c_proto int nghttp3_buf_reserve(nghttp3_buf * buf, size_t size, const nghttp3_mem * mem);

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

c_typedef int (*nghttp3_ksl_compar)(const nghttp3_ksl_key *, const nghttp3_ksl_key *);

c_fwd struct nghttp3_ksl;

c_typedef struct nghttp3_ksl nghttp3_ksl;

c_typedef size_t (*nghttp3_ksl_search)(const nghttp3_ksl *, nghttp3_ksl_blk *, const nghttp3_ksl_key *);

c_fwd struct nghttp3_ksl_it;

c_typedef struct nghttp3_ksl_it nghttp3_ksl_it;

c_struct nghttp3_ksl_it {
  nghttp3_ksl_blk * blk;
  size_t i;
};

c_struct nghttp3_ksl {
  nghttp3_objalloc blkalloc;
  nghttp3_ksl_blk * root;
  nghttp3_ksl_blk * front;
  nghttp3_ksl_blk * back;
  nghttp3_ksl_compar compar;
  nghttp3_ksl_search search;
  size_t n;
  size_t keylen;
  size_t aligned_keylen;
};

c_proto void nghttp3_ksl_init(nghttp3_ksl * ksl, nghttp3_ksl_compar compar, nghttp3_ksl_search search, size_t keylen, const nghttp3_mem * mem);

c_proto void nghttp3_ksl_free(nghttp3_ksl * ksl);

c_proto int nghttp3_ksl_insert(nghttp3_ksl * ksl, nghttp3_ksl_it * it, const nghttp3_ksl_key * key, void * data);

c_proto int nghttp3_ksl_remove_hint(nghttp3_ksl * ksl, nghttp3_ksl_it * it, const nghttp3_ksl_it * hint, const nghttp3_ksl_key * key);

c_proto nghttp3_ksl_it nghttp3_ksl_lower_bound(const nghttp3_ksl * ksl, const nghttp3_ksl_key * key);

c_proto size_t nghttp3_ksl_len(const nghttp3_ksl * ksl);

c_proto void nghttp3_ksl_clear(nghttp3_ksl * ksl);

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

c_proto size_t nghttp3_qpack_huffman_encode_count(const uint8_t * src, size_t len);

c_proto uint8_t * nghttp3_qpack_huffman_encode(uint8_t * dest, const uint8_t * src, size_t srclen);

c_struct nghttp3_qpack_huffman_decode_context {
  uint16_t fstate;
  uint8_t flags;
};

c_typedef struct nghttp3_qpack_huffman_decode_context nghttp3_qpack_huffman_decode_context;

c_proto void nghttp3_qpack_huffman_decode_context_init(nghttp3_qpack_huffman_decode_context * ctx);

c_proto nghttp3_ssize nghttp3_qpack_huffman_decode(nghttp3_qpack_huffman_decode_context * ctx, uint8_t * dest, const uint8_t * src, size_t srclen, int fin);

c_proto int nghttp3_qpack_huffman_decode_failure_state(const nghttp3_qpack_huffman_decode_context * ctx);

c_fn static inline size_t nghttp3_qpack_huffman_estimate_decode_length(size_t len) {
  return len * 8 / 5;
}

c_enum nghttp3_qpack_indexing_mode { NGHTTP3_QPACK_INDEXING_MODE_LITERAL, NGHTTP3_QPACK_INDEXING_MODE_STORE, NGHTTP3_QPACK_INDEXING_MODE_NEVER };

c_typedef enum nghttp3_qpack_indexing_mode nghttp3_qpack_indexing_mode;

c_fwd struct nghttp3_qpack_entry;

c_typedef struct nghttp3_qpack_entry nghttp3_qpack_entry;

c_struct nghttp3_qpack_entry {
  nghttp3_qpack_nv nv;
  nghttp3_qpack_entry * map_next;
  size_t sum;
  uint64_t absidx;
  uint32_t hash;
};

c_struct nghttp3_qpack_static_entry {
  uint64_t absidx;
  int32_t token;
  uint32_t hash;
};

c_typedef struct nghttp3_qpack_static_entry nghttp3_qpack_static_entry;

c_struct nghttp3_qpack_static_header {
  nghttp3_rcbuf name;
  nghttp3_rcbuf value;
  int32_t token;
};

c_typedef struct nghttp3_qpack_static_header nghttp3_qpack_static_header;

c_struct nghttp3_qpack_header_block_ref {
  nghttp3_pq_entry max_cnts_pe;
  nghttp3_pq_entry min_cnts_pe;
  uint64_t max_cnt;
  uint64_t min_cnt;
};

c_typedef struct nghttp3_qpack_header_block_ref nghttp3_qpack_header_block_ref;

c_proto int nghttp3_qpack_header_block_ref_new(nghttp3_qpack_header_block_ref * * pref, uint64_t max_cnt, uint64_t min_cnt, const nghttp3_mem * mem);

c_proto void nghttp3_qpack_header_block_ref_del(nghttp3_qpack_header_block_ref * ref, const nghttp3_mem * mem);

c_struct nghttp3_qpack_stream {
  int64_t stream_id;
  nghttp3_ringbuf refs;
  nghttp3_pq max_cnts;
};

c_typedef struct nghttp3_qpack_stream nghttp3_qpack_stream;

c_proto int nghttp3_qpack_stream_new(nghttp3_qpack_stream * * pstream, int64_t stream_id, const nghttp3_mem * mem);

c_proto void nghttp3_qpack_stream_del(nghttp3_qpack_stream * stream, const nghttp3_mem * mem);

c_proto uint64_t nghttp3_qpack_stream_get_max_cnt(const nghttp3_qpack_stream * stream);

c_proto int nghttp3_qpack_stream_add_ref(nghttp3_qpack_stream * stream, nghttp3_qpack_header_block_ref * ref);

c_proto void nghttp3_qpack_stream_pop_ref(nghttp3_qpack_stream * stream);

c_struct nghttp3_qpack_context {
  nghttp3_ringbuf dtable;
  const nghttp3_mem * mem;
  size_t dtable_size;
  size_t dtable_sum;
  size_t hard_max_dtable_capacity;
  size_t max_dtable_capacity;
  size_t max_blocked_streams;
  size_t max_concurrent_streams;
  uint64_t next_absidx;
  uint8_t bad;
};

c_typedef struct nghttp3_qpack_context nghttp3_qpack_context;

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

c_proto void nghttp3_qpack_read_state_free(nghttp3_qpack_read_state * rstate);

c_proto void nghttp3_qpack_read_state_reset(nghttp3_qpack_read_state * rstate);

c_struct nghttp3_qpack_map {
  nghttp3_qpack_entry * table[64];
};

c_typedef struct nghttp3_qpack_map nghttp3_qpack_map;

c_enum nghttp3_qpack_decoder_stream_state { NGHTTP3_QPACK_DS_STATE_OPCODE, NGHTTP3_QPACK_DS_STATE_READ_NUMBER };

c_typedef enum nghttp3_qpack_decoder_stream_state nghttp3_qpack_decoder_stream_state;

c_enum nghttp3_qpack_decoder_stream_opcode { NGHTTP3_QPACK_DS_OPCODE_ICNT_INCREMENT, NGHTTP3_QPACK_DS_OPCODE_SECTION_ACK, NGHTTP3_QPACK_DS_OPCODE_STREAM_CANCEL };

c_typedef enum nghttp3_qpack_decoder_stream_opcode nghttp3_qpack_decoder_stream_opcode;

c_struct nghttp3_qpack_encoder {
  nghttp3_qpack_context ctx;
  nghttp3_qpack_map dtable_map;
  nghttp3_map streams;
  nghttp3_ksl blocked_streams;
  nghttp3_pq min_cnts;
  uint64_t krcnt;
  nghttp3_qpack_decoder_stream_state state;
  nghttp3_qpack_decoder_stream_opcode opcode;
  nghttp3_qpack_read_state rstate;
  size_t min_dtable_update;
  size_t last_max_dtable_update;
  size_t decoder_max_dtable_capacity;
  size_t uninterrupted_decoderlen;
  nghttp3_qpack_indexing_strat indexing_strat;
  uint8_t flags;
};

c_proto void nghttp3_qpack_encoder_init(nghttp3_qpack_encoder * encoder, size_t hard_max_dtable_capacity, uint64_t seed, const nghttp3_mem * mem);

c_proto void nghttp3_qpack_encoder_free(nghttp3_qpack_encoder * encoder);

c_proto void nghttp3_qpack_encoder_set_no_insert(nghttp3_qpack_encoder * encoder, int no_insert);

c_proto int nghttp3_qpack_encoder_encode_nv(nghttp3_qpack_encoder * encoder, uint64_t * pmax_cnt, uint64_t * pmin_cnt, nghttp3_buf * rbuf, nghttp3_buf * ebuf, const nghttp3_nv * nv, uint64_t base, int allow_blocking);

c_struct nghttp3_qpack_lookup_result {
  int64_t index;
  int name_value_match;
  int64_t pb_index;
};

c_typedef struct nghttp3_qpack_lookup_result nghttp3_qpack_lookup_result;

c_proto nghttp3_qpack_lookup_result nghttp3_qpack_lookup_stable(const nghttp3_nv * nv, int32_t token, nghttp3_qpack_indexing_mode indexing_mode);

c_proto nghttp3_qpack_lookup_result nghttp3_qpack_encoder_lookup_dtable(nghttp3_qpack_encoder * encoder, const nghttp3_nv * nv, int32_t token, uint32_t hash, nghttp3_qpack_indexing_mode indexing_mode, uint64_t krcnt, int allow_blocking);

c_proto int nghttp3_qpack_encoder_write_field_section_prefix(const nghttp3_qpack_encoder * encoder, nghttp3_buf * pbuf, uint64_t ricnt, uint64_t base);

c_proto int nghttp3_qpack_encoder_write_static_indexed(const nghttp3_qpack_encoder * encoder, nghttp3_buf * rbuf, uint64_t absidx);

c_proto int nghttp3_qpack_encoder_write_dynamic_indexed(const nghttp3_qpack_encoder * encoder, nghttp3_buf * rbuf, uint64_t absidx, uint64_t base);

c_proto int nghttp3_qpack_encoder_write_static_indexed_name(const nghttp3_qpack_encoder * encoder, nghttp3_buf * rbuf, uint64_t absidx, const nghttp3_nv * nv, nghttp3_qpack_indexing_mode indexing_mode);

c_proto int nghttp3_qpack_encoder_write_dynamic_indexed_name(const nghttp3_qpack_encoder * encoder, nghttp3_buf * rbuf, uint64_t absidx, uint64_t base, const nghttp3_nv * nv, nghttp3_qpack_indexing_mode indexing_mode);

c_proto int nghttp3_qpack_encoder_write_literal(const nghttp3_qpack_encoder * encoder, nghttp3_buf * rbuf, const nghttp3_nv * nv, nghttp3_qpack_indexing_mode indexing_mode);

c_proto int nghttp3_qpack_encoder_write_static_insert(const nghttp3_qpack_encoder * encoder, nghttp3_buf * ebuf, uint64_t absidx, const nghttp3_nv * nv);

c_proto int nghttp3_qpack_encoder_write_dynamic_insert(const nghttp3_qpack_encoder * encoder, nghttp3_buf * ebuf, uint64_t absidx, const nghttp3_nv * nv);

c_proto int nghttp3_qpack_encoder_write_duplicate_insert(const nghttp3_qpack_encoder * encoder, nghttp3_buf * ebuf, uint64_t absidx);

c_proto int nghttp3_qpack_encoder_write_literal_insert(const nghttp3_qpack_encoder * encoder, nghttp3_buf * ebuf, const nghttp3_nv * nv);

c_proto int nghttp3_qpack_encoder_stream_is_blocked(const nghttp3_qpack_encoder * encoder, const nghttp3_qpack_stream * stream);

c_proto int nghttp3_qpack_encoder_block_stream(nghttp3_qpack_encoder * encoder, nghttp3_qpack_stream * stream);

c_proto void nghttp3_qpack_encoder_unblock_stream(nghttp3_qpack_encoder * encoder, nghttp3_qpack_stream * stream);

c_proto void nghttp3_qpack_encoder_unblock(nghttp3_qpack_encoder * encoder, uint64_t max_cnt);

c_proto nghttp3_qpack_stream * nghttp3_qpack_encoder_find_stream(const nghttp3_qpack_encoder * encoder, int64_t stream_id);

c_proto uint64_t nghttp3_qpack_encoder_get_min_cnt(const nghttp3_qpack_encoder * encoder);

c_proto void nghttp3_qpack_encoder_shrink_dtable(nghttp3_qpack_encoder * encoder);

c_proto int nghttp3_qpack_encoder_process_dtable_update(nghttp3_qpack_encoder * encoder, nghttp3_buf * ebuf);

c_proto int nghttp3_qpack_encoder_write_set_dtable_cap(nghttp3_qpack_encoder * encoder, nghttp3_buf * ebuf, size_t cap);

c_proto int nghttp3_qpack_context_dtable_add(nghttp3_qpack_context * ctx, nghttp3_qpack_nv * qnv, nghttp3_qpack_map * dtable_map, uint32_t hash);

c_proto int nghttp3_qpack_encoder_dtable_static_add(nghttp3_qpack_encoder * encoder, uint64_t absidx, const nghttp3_nv * nv, uint32_t hash);

c_proto int nghttp3_qpack_encoder_dtable_dynamic_add(nghttp3_qpack_encoder * encoder, uint64_t absidx, const nghttp3_nv * nv, uint32_t hash);

c_proto int nghttp3_qpack_encoder_dtable_duplicate_add(nghttp3_qpack_encoder * encoder, uint64_t absidx);

c_proto int nghttp3_qpack_encoder_dtable_literal_add(nghttp3_qpack_encoder * encoder, const nghttp3_nv * nv, int32_t token, uint32_t hash);

c_proto int nghttp3_qpack_encoder_ack_header(nghttp3_qpack_encoder * encoder, int64_t stream_id);

c_proto int nghttp3_qpack_encoder_add_icnt(nghttp3_qpack_encoder * encoder, uint64_t n);

c_proto void nghttp3_qpack_encoder_cancel_stream(nghttp3_qpack_encoder * encoder, int64_t stream_id);

c_proto nghttp3_qpack_entry * nghttp3_qpack_context_dtable_get(nghttp3_qpack_context * ctx, uint64_t absidx);

c_proto nghttp3_qpack_entry * nghttp3_qpack_context_dtable_top(nghttp3_qpack_context * ctx);

c_proto void nghttp3_qpack_entry_init(nghttp3_qpack_entry * ent, nghttp3_qpack_nv * qnv, size_t sum, uint64_t absidx, uint32_t hash);

c_proto void nghttp3_qpack_entry_free(nghttp3_qpack_entry * ent);

c_proto size_t nghttp3_qpack_put_varint_len(uint64_t n, size_t prefix);

c_proto uint8_t * nghttp3_qpack_put_varint(uint8_t * buf, uint64_t n, size_t prefix);

c_enum nghttp3_qpack_encoder_stream_state {
  NGHTTP3_QPACK_ES_STATE_OPCODE,
  NGHTTP3_QPACK_ES_STATE_READ_INDEX,
  NGHTTP3_QPACK_ES_STATE_CHECK_NAME_HUFFMAN,
  NGHTTP3_QPACK_ES_STATE_READ_NAMELEN,
  NGHTTP3_QPACK_ES_STATE_READ_NAME_HUFFMAN,
  NGHTTP3_QPACK_ES_STATE_READ_NAME,
  NGHTTP3_QPACK_ES_STATE_CHECK_VALUE_HUFFMAN,
  NGHTTP3_QPACK_ES_STATE_READ_VALUELEN,
  NGHTTP3_QPACK_ES_STATE_READ_VALUE_HUFFMAN,
  NGHTTP3_QPACK_ES_STATE_READ_VALUE
};

c_typedef enum nghttp3_qpack_encoder_stream_state nghttp3_qpack_encoder_stream_state;

c_enum nghttp3_qpack_encoder_stream_opcode { NGHTTP3_QPACK_ES_OPCODE_INSERT_INDEXED, NGHTTP3_QPACK_ES_OPCODE_INSERT, NGHTTP3_QPACK_ES_OPCODE_DUPLICATE, NGHTTP3_QPACK_ES_OPCODE_SET_DTABLE_CAP };

c_typedef enum nghttp3_qpack_encoder_stream_opcode nghttp3_qpack_encoder_stream_opcode;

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

c_struct nghttp3_qpack_decoder {
  nghttp3_qpack_context ctx;
  nghttp3_qpack_encoder_stream_state state;
  nghttp3_qpack_encoder_stream_opcode opcode;
  nghttp3_qpack_read_state rstate;
  nghttp3_buf dbuf;
  uint64_t written_icnt;
  size_t uninterrupted_encoderlen;
};

c_proto void nghttp3_qpack_decoder_init(nghttp3_qpack_decoder * decoder, size_t hard_max_dtable_capacity, size_t max_blocked_streams, const nghttp3_mem * mem);

c_proto void nghttp3_qpack_decoder_free(nghttp3_qpack_decoder * decoder);

c_proto int nghttp3_qpack_decoder_dtable_indexed_add(nghttp3_qpack_decoder * decoder);

c_proto int nghttp3_qpack_decoder_dtable_static_add(nghttp3_qpack_decoder * decoder);

c_proto int nghttp3_qpack_decoder_dtable_dynamic_add(nghttp3_qpack_decoder * decoder);

c_proto int nghttp3_qpack_decoder_dtable_duplicate_add(nghttp3_qpack_decoder * decoder);

c_proto int nghttp3_qpack_decoder_dtable_literal_add(nghttp3_qpack_decoder * decoder);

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

c_proto void nghttp3_qpack_stream_context_init(nghttp3_qpack_stream_context * sctx, int64_t stream_id, const nghttp3_mem * mem);

c_proto void nghttp3_qpack_stream_context_free(nghttp3_qpack_stream_context * sctx);

c_proto int nghttp3_qpack_decoder_reconstruct_ricnt(const nghttp3_qpack_decoder * decoder, uint64_t * dest, uint64_t encricnt);

c_proto int nghttp3_qpack_decoder_rel2abs(const nghttp3_qpack_decoder * decoder, nghttp3_qpack_read_state * rstate);

c_proto int nghttp3_qpack_decoder_brel2abs(const nghttp3_qpack_decoder * decoder, nghttp3_qpack_stream_context * sctx);

c_proto int nghttp3_qpack_decoder_pbrel2abs(const nghttp3_qpack_decoder * decoder, nghttp3_qpack_stream_context * sctx);

c_proto void nghttp3_qpack_decoder_emit_indexed(nghttp3_qpack_decoder * decoder, const nghttp3_qpack_stream_context * sctx, nghttp3_qpack_nv * nv);

c_proto int nghttp3_qpack_decoder_emit_indexed_name(nghttp3_qpack_decoder * decoder, nghttp3_qpack_stream_context * sctx, nghttp3_qpack_nv * nv);

c_proto void nghttp3_qpack_decoder_emit_literal(const nghttp3_qpack_decoder * decoder, nghttp3_qpack_stream_context * sctx, nghttp3_qpack_nv * nv);

c_proto int nghttp3_qpack_decoder_write_section_ack(nghttp3_qpack_decoder * decoder, const nghttp3_qpack_stream_context * sctx);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_proto uint8_t * nghttp3_cpymem(uint8_t * dest, const uint8_t * src, size_t n);

c_global extern const uint8_t nghttp3_downcase_tbl[];

c_fn static inline uint8_t nghttp3_downcase_byte(uint8_t c) {
  return nghttp3_downcase_tbl[c];
}

c_pp "void nghttp3_unreachable_fail(const char *, int, const char *) __attribute__((noreturn));"
c_proto void nghttp3_unreachable_fail(const char * file, int line, const char * func);

c_global static nghttp3_qpack_static_entry token_stable[99] = {
  { 0, NGHTTP3_QPACK_TOKEN__AUTHORITY, 3153725150U }, { 15, NGHTTP3_QPACK_TOKEN__METHOD, 695666056U }, { 16, NGHTTP3_QPACK_TOKEN__METHOD, 695666056U }, { 17, NGHTTP3_QPACK_TOKEN__METHOD, 695666056U }, { 18, NGHTTP3_QPACK_TOKEN__METHOD, 695666056U }, { 19, NGHTTP3_QPACK_TOKEN__METHOD, 695666056U }, { 20, NGHTTP3_QPACK_TOKEN__METHOD, 695666056U }, { 21, NGHTTP3_QPACK_TOKEN__METHOD, 695666056U },
  { 1, NGHTTP3_QPACK_TOKEN__PATH, 3292848686U }, { 22, NGHTTP3_QPACK_TOKEN__SCHEME, 2510477674U }, { 23, NGHTTP3_QPACK_TOKEN__SCHEME, 2510477674U }, { 24, NGHTTP3_QPACK_TOKEN__STATUS, 4000288983U }, { 25, NGHTTP3_QPACK_TOKEN__STATUS, 4000288983U }, { 26, NGHTTP3_QPACK_TOKEN__STATUS, 4000288983U }, { 27, NGHTTP3_QPACK_TOKEN__STATUS, 4000288983U }, { 28, NGHTTP3_QPACK_TOKEN__STATUS, 4000288983U },
  { 63, NGHTTP3_QPACK_TOKEN__STATUS, 4000288983U }, { 64, NGHTTP3_QPACK_TOKEN__STATUS, 4000288983U }, { 65, NGHTTP3_QPACK_TOKEN__STATUS, 4000288983U }, { 66, NGHTTP3_QPACK_TOKEN__STATUS, 4000288983U }, { 67, NGHTTP3_QPACK_TOKEN__STATUS, 4000288983U }, { 68, NGHTTP3_QPACK_TOKEN__STATUS, 4000288983U }, { 69, NGHTTP3_QPACK_TOKEN__STATUS, 4000288983U }, { 70, NGHTTP3_QPACK_TOKEN__STATUS, 4000288983U },
  { 71, NGHTTP3_QPACK_TOKEN__STATUS, 4000288983U }, { 29, NGHTTP3_QPACK_TOKEN_ACCEPT, 136609321U }, { 30, NGHTTP3_QPACK_TOKEN_ACCEPT, 136609321U }, { 31, NGHTTP3_QPACK_TOKEN_ACCEPT_ENCODING, 3379649177U }, { 72, NGHTTP3_QPACK_TOKEN_ACCEPT_LANGUAGE, 1979086614U }, { 32, NGHTTP3_QPACK_TOKEN_ACCEPT_RANGES, 1713753958U }, { 73, NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_ALLOW_CREDENTIALS, 901040780U }, { 74, NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_ALLOW_CREDENTIALS, 901040780U },
  { 33, NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_ALLOW_HEADERS, 1524311232U }, { 34, NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_ALLOW_HEADERS, 1524311232U }, { 75, NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_ALLOW_HEADERS, 1524311232U }, { 76, NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_ALLOW_METHODS, 2175229868U }, { 77, NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_ALLOW_METHODS, 2175229868U }, { 78, NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_ALLOW_METHODS, 2175229868U }, { 35, NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_ALLOW_ORIGIN, 2710797292U }, { 79, NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_EXPOSE_HEADERS, 2449824425U },
  { 80, NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_REQUEST_HEADERS, 3599549072U }, { 81, NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_REQUEST_METHOD, 2417078055U }, { 82, NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_REQUEST_METHOD, 2417078055U }, { 2, NGHTTP3_QPACK_TOKEN_AGE, 742476188U }, { 83, NGHTTP3_QPACK_TOKEN_ALT_SVC, 2148877059U }, { 84, NGHTTP3_QPACK_TOKEN_AUTHORIZATION, 2436257726U }, { 36, NGHTTP3_QPACK_TOKEN_CACHE_CONTROL, 1355326669U }, { 37, NGHTTP3_QPACK_TOKEN_CACHE_CONTROL, 1355326669U },
  { 38, NGHTTP3_QPACK_TOKEN_CACHE_CONTROL, 1355326669U }, { 39, NGHTTP3_QPACK_TOKEN_CACHE_CONTROL, 1355326669U }, { 40, NGHTTP3_QPACK_TOKEN_CACHE_CONTROL, 1355326669U }, { 41, NGHTTP3_QPACK_TOKEN_CACHE_CONTROL, 1355326669U }, { 3, NGHTTP3_QPACK_TOKEN_CONTENT_DISPOSITION, 3889184348U }, { 42, NGHTTP3_QPACK_TOKEN_CONTENT_ENCODING, 65203592U }, { 43, NGHTTP3_QPACK_TOKEN_CONTENT_ENCODING, 65203592U }, { 4, NGHTTP3_QPACK_TOKEN_CONTENT_LENGTH, 1308181789U },
  { 85, NGHTTP3_QPACK_TOKEN_CONTENT_SECURITY_POLICY, 1569039836U }, { 44, NGHTTP3_QPACK_TOKEN_CONTENT_TYPE, 4244048277U }, { 45, NGHTTP3_QPACK_TOKEN_CONTENT_TYPE, 4244048277U }, { 46, NGHTTP3_QPACK_TOKEN_CONTENT_TYPE, 4244048277U }, { 47, NGHTTP3_QPACK_TOKEN_CONTENT_TYPE, 4244048277U }, { 48, NGHTTP3_QPACK_TOKEN_CONTENT_TYPE, 4244048277U }, { 49, NGHTTP3_QPACK_TOKEN_CONTENT_TYPE, 4244048277U }, { 50, NGHTTP3_QPACK_TOKEN_CONTENT_TYPE, 4244048277U },
  { 51, NGHTTP3_QPACK_TOKEN_CONTENT_TYPE, 4244048277U }, { 52, NGHTTP3_QPACK_TOKEN_CONTENT_TYPE, 4244048277U }, { 53, NGHTTP3_QPACK_TOKEN_CONTENT_TYPE, 4244048277U }, { 54, NGHTTP3_QPACK_TOKEN_CONTENT_TYPE, 4244048277U }, { 5, NGHTTP3_QPACK_TOKEN_COOKIE, 2007449791U }, { 6, NGHTTP3_QPACK_TOKEN_DATE, 3564297305U }, { 86, NGHTTP3_QPACK_TOKEN_EARLY_DATA, 4080895051U }, { 7, NGHTTP3_QPACK_TOKEN_ETAG, 113792960U },
  { 87, NGHTTP3_QPACK_TOKEN_EXPECT_CT, 1183214960U }, { 88, NGHTTP3_QPACK_TOKEN_FORWARDED, 1485178027U }, { 8, NGHTTP3_QPACK_TOKEN_IF_MODIFIED_SINCE, 2213050793U }, { 9, NGHTTP3_QPACK_TOKEN_IF_NONE_MATCH, 2536202615U }, { 89, NGHTTP3_QPACK_TOKEN_IF_RANGE, 2340978238U }, { 10, NGHTTP3_QPACK_TOKEN_LAST_MODIFIED, 3226950251U }, { 11, NGHTTP3_QPACK_TOKEN_LINK, 232457833U }, { 12, NGHTTP3_QPACK_TOKEN_LOCATION, 200649126U },
  { 90, NGHTTP3_QPACK_TOKEN_ORIGIN, 3649018447U }, { 91, NGHTTP3_QPACK_TOKEN_PURPOSE, 4212263681U }, { 55, NGHTTP3_QPACK_TOKEN_RANGE, 4208725202U }, { 13, NGHTTP3_QPACK_TOKEN_REFERER, 3969579366U }, { 92, NGHTTP3_QPACK_TOKEN_SERVER, 1085029842U }, { 14, NGHTTP3_QPACK_TOKEN_SET_COOKIE, 1848371000U }, { 56, NGHTTP3_QPACK_TOKEN_STRICT_TRANSPORT_SECURITY, 4138147361U }, { 57, NGHTTP3_QPACK_TOKEN_STRICT_TRANSPORT_SECURITY, 4138147361U },
  { 58, NGHTTP3_QPACK_TOKEN_STRICT_TRANSPORT_SECURITY, 4138147361U }, { 93, NGHTTP3_QPACK_TOKEN_TIMING_ALLOW_ORIGIN, 2432297564U }, { 94, NGHTTP3_QPACK_TOKEN_UPGRADE_INSECURE_REQUESTS, 2479169413U }, { 95, NGHTTP3_QPACK_TOKEN_USER_AGENT, 606444526U }, { 59, NGHTTP3_QPACK_TOKEN_VARY, 1085005381U }, { 60, NGHTTP3_QPACK_TOKEN_VARY, 1085005381U }, { 61, NGHTTP3_QPACK_TOKEN_X_CONTENT_TYPE_OPTIONS, 3644557769U }, { 96, NGHTTP3_QPACK_TOKEN_X_FORWARDED_FOR, 2914187656U },
  { 97, NGHTTP3_QPACK_TOKEN_X_FRAME_OPTIONS, 3993834824U }, { 98, NGHTTP3_QPACK_TOKEN_X_FRAME_OPTIONS, 3993834824U }, { 62, NGHTTP3_QPACK_TOKEN_X_XSS_PROTECTION, 2501058888U }
};

c_global static nghttp3_qpack_static_header stable[99] = {
  { { 0, (uint8_t *)(":authority"), ((sizeof(((":authority")))) - 1), -1 }, { 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN__AUTHORITY }, { { 0, (uint8_t *)(":path"), ((sizeof(((":path")))) - 1), -1 }, { 0, (uint8_t *)("/"), ((sizeof((("/")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN__PATH }, { { 0, (uint8_t *)("age"), ((sizeof((("age")))) - 1), -1 }, { 0, (uint8_t *)("0"), ((sizeof((("0")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_AGE }, { { 0, (uint8_t *)("content-disposition"), ((sizeof((("content-disposition")))) - 1), -1 }, { 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_CONTENT_DISPOSITION }, { { 0, (uint8_t *)("content-length"), ((sizeof((("content-length")))) - 1), -1 }, { 0, (uint8_t *)("0"), ((sizeof((("0")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_CONTENT_LENGTH }, { { 0, (uint8_t *)("cookie"), ((sizeof((("cookie")))) - 1), -1 }, { 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_COOKIE }, { { 0, (uint8_t *)("date"), ((sizeof((("date")))) - 1), -1 }, { 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_DATE }, { { 0, (uint8_t *)("etag"), ((sizeof((("etag")))) - 1), -1 }, { 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_ETAG },
  { { 0, (uint8_t *)("if-modified-since"), ((sizeof((("if-modified-since")))) - 1), -1 }, { 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_IF_MODIFIED_SINCE }, { { 0, (uint8_t *)("if-none-match"), ((sizeof((("if-none-match")))) - 1), -1 }, { 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_IF_NONE_MATCH }, { { 0, (uint8_t *)("last-modified"), ((sizeof((("last-modified")))) - 1), -1 }, { 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_LAST_MODIFIED }, { { 0, (uint8_t *)("link"), ((sizeof((("link")))) - 1), -1 }, { 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_LINK }, { { 0, (uint8_t *)("location"), ((sizeof((("location")))) - 1), -1 }, { 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_LOCATION }, { { 0, (uint8_t *)("referer"), ((sizeof((("referer")))) - 1), -1 }, { 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_REFERER }, { { 0, (uint8_t *)("set-cookie"), ((sizeof((("set-cookie")))) - 1), -1 }, { 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_SET_COOKIE }, { { 0, (uint8_t *)(":method"), ((sizeof(((":method")))) - 1), -1 }, { 0, (uint8_t *)("CONNECT"), ((sizeof((("CONNECT")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN__METHOD },
  { { 0, (uint8_t *)(":method"), ((sizeof(((":method")))) - 1), -1 }, { 0, (uint8_t *)("DELETE"), ((sizeof((("DELETE")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN__METHOD }, { { 0, (uint8_t *)(":method"), ((sizeof(((":method")))) - 1), -1 }, { 0, (uint8_t *)("GET"), ((sizeof((("GET")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN__METHOD }, { { 0, (uint8_t *)(":method"), ((sizeof(((":method")))) - 1), -1 }, { 0, (uint8_t *)("HEAD"), ((sizeof((("HEAD")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN__METHOD }, { { 0, (uint8_t *)(":method"), ((sizeof(((":method")))) - 1), -1 }, { 0, (uint8_t *)("OPTIONS"), ((sizeof((("OPTIONS")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN__METHOD }, { { 0, (uint8_t *)(":method"), ((sizeof(((":method")))) - 1), -1 }, { 0, (uint8_t *)("POST"), ((sizeof((("POST")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN__METHOD }, { { 0, (uint8_t *)(":method"), ((sizeof(((":method")))) - 1), -1 }, { 0, (uint8_t *)("PUT"), ((sizeof((("PUT")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN__METHOD }, { { 0, (uint8_t *)(":scheme"), ((sizeof(((":scheme")))) - 1), -1 }, { 0, (uint8_t *)("http"), ((sizeof((("http")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN__SCHEME }, { { 0, (uint8_t *)(":scheme"), ((sizeof(((":scheme")))) - 1), -1 }, { 0, (uint8_t *)("https"), ((sizeof((("https")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN__SCHEME },
  { { 0, (uint8_t *)(":status"), ((sizeof(((":status")))) - 1), -1 }, { 0, (uint8_t *)("103"), ((sizeof((("103")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN__STATUS }, { { 0, (uint8_t *)(":status"), ((sizeof(((":status")))) - 1), -1 }, { 0, (uint8_t *)("200"), ((sizeof((("200")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN__STATUS }, { { 0, (uint8_t *)(":status"), ((sizeof(((":status")))) - 1), -1 }, { 0, (uint8_t *)("304"), ((sizeof((("304")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN__STATUS }, { { 0, (uint8_t *)(":status"), ((sizeof(((":status")))) - 1), -1 }, { 0, (uint8_t *)("404"), ((sizeof((("404")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN__STATUS }, { { 0, (uint8_t *)(":status"), ((sizeof(((":status")))) - 1), -1 }, { 0, (uint8_t *)("503"), ((sizeof((("503")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN__STATUS }, { { 0, (uint8_t *)("accept"), ((sizeof((("accept")))) - 1), -1 }, { 0, (uint8_t *)("*/*"), ((sizeof((("*/*")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_ACCEPT }, { { 0, (uint8_t *)("accept"), ((sizeof((("accept")))) - 1), -1 }, { 0, (uint8_t *)("application/dns-message"), ((sizeof((("application/dns-message")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_ACCEPT }, { { 0, (uint8_t *)("accept-encoding"), ((sizeof((("accept-encoding")))) - 1), -1 }, { 0, (uint8_t *)("gzip, deflate, br"), ((sizeof((("gzip, deflate, br")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_ACCEPT_ENCODING },
  { { 0, (uint8_t *)("accept-ranges"), ((sizeof((("accept-ranges")))) - 1), -1 }, { 0, (uint8_t *)("bytes"), ((sizeof((("bytes")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_ACCEPT_RANGES }, { { 0, (uint8_t *)("access-control-allow-headers"), ((sizeof((("access-control-allow-headers")))) - 1), -1 }, { 0, (uint8_t *)("cache-control"), ((sizeof((("cache-control")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_ALLOW_HEADERS }, { { 0, (uint8_t *)("access-control-allow-headers"), ((sizeof((("access-control-allow-headers")))) - 1), -1 }, { 0, (uint8_t *)("content-type"), ((sizeof((("content-type")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_ALLOW_HEADERS }, { { 0, (uint8_t *)("access-control-allow-origin"), ((sizeof((("access-control-allow-origin")))) - 1), -1 }, { 0, (uint8_t *)("*"), ((sizeof((("*")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_ALLOW_ORIGIN }, { { 0, (uint8_t *)("cache-control"), ((sizeof((("cache-control")))) - 1), -1 }, { 0, (uint8_t *)("max-age=0"), ((sizeof((("max-age=0")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_CACHE_CONTROL }, { { 0, (uint8_t *)("cache-control"), ((sizeof((("cache-control")))) - 1), -1 }, { 0, (uint8_t *)("max-age=2592000"), ((sizeof((("max-age=2592000")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_CACHE_CONTROL }, { { 0, (uint8_t *)("cache-control"), ((sizeof((("cache-control")))) - 1), -1 }, { 0, (uint8_t *)("max-age=604800"), ((sizeof((("max-age=604800")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_CACHE_CONTROL }, { { 0, (uint8_t *)("cache-control"), ((sizeof((("cache-control")))) - 1), -1 }, { 0, (uint8_t *)("no-cache"), ((sizeof((("no-cache")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_CACHE_CONTROL },
  { { 0, (uint8_t *)("cache-control"), ((sizeof((("cache-control")))) - 1), -1 }, { 0, (uint8_t *)("no-store"), ((sizeof((("no-store")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_CACHE_CONTROL }, { { 0, (uint8_t *)("cache-control"), ((sizeof((("cache-control")))) - 1), -1 }, { 0, (uint8_t *)("public, max-age=31536000"), ((sizeof((("public, max-age=31536000")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_CACHE_CONTROL }, { { 0, (uint8_t *)("content-encoding"), ((sizeof((("content-encoding")))) - 1), -1 }, { 0, (uint8_t *)("br"), ((sizeof((("br")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_CONTENT_ENCODING }, { { 0, (uint8_t *)("content-encoding"), ((sizeof((("content-encoding")))) - 1), -1 }, { 0, (uint8_t *)("gzip"), ((sizeof((("gzip")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_CONTENT_ENCODING }, { { 0, (uint8_t *)("content-type"), ((sizeof((("content-type")))) - 1), -1 }, { 0, (uint8_t *)("application/dns-message"), ((sizeof((("application/dns-message")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_CONTENT_TYPE }, { { 0, (uint8_t *)("content-type"), ((sizeof((("content-type")))) - 1), -1 }, { 0, (uint8_t *)("application/javascript"), ((sizeof((("application/javascript")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_CONTENT_TYPE }, { { 0, (uint8_t *)("content-type"), ((sizeof((("content-type")))) - 1), -1 }, { 0, (uint8_t *)("application/json"), ((sizeof((("application/json")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_CONTENT_TYPE }, { { 0, (uint8_t *)("content-type"), ((sizeof((("content-type")))) - 1), -1 }, { 0, (uint8_t *)("application/x-www-form-urlencoded"), ((sizeof((("application/x-www-form-urlencoded")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_CONTENT_TYPE },
  { { 0, (uint8_t *)("content-type"), ((sizeof((("content-type")))) - 1), -1 }, { 0, (uint8_t *)("image/gif"), ((sizeof((("image/gif")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_CONTENT_TYPE }, { { 0, (uint8_t *)("content-type"), ((sizeof((("content-type")))) - 1), -1 }, { 0, (uint8_t *)("image/jpeg"), ((sizeof((("image/jpeg")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_CONTENT_TYPE }, { { 0, (uint8_t *)("content-type"), ((sizeof((("content-type")))) - 1), -1 }, { 0, (uint8_t *)("image/png"), ((sizeof((("image/png")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_CONTENT_TYPE }, { { 0, (uint8_t *)("content-type"), ((sizeof((("content-type")))) - 1), -1 }, { 0, (uint8_t *)("text/css"), ((sizeof((("text/css")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_CONTENT_TYPE }, { { 0, (uint8_t *)("content-type"), ((sizeof((("content-type")))) - 1), -1 }, { 0, (uint8_t *)("text/html; charset=utf-8"), ((sizeof((("text/html; charset=utf-8")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_CONTENT_TYPE }, { { 0, (uint8_t *)("content-type"), ((sizeof((("content-type")))) - 1), -1 }, { 0, (uint8_t *)("text/plain"), ((sizeof((("text/plain")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_CONTENT_TYPE }, { { 0, (uint8_t *)("content-type"), ((sizeof((("content-type")))) - 1), -1 }, { 0, (uint8_t *)("text/plain;charset=utf-8"), ((sizeof((("text/plain;charset=utf-8")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_CONTENT_TYPE }, { { 0, (uint8_t *)("range"), ((sizeof((("range")))) - 1), -1 }, { 0, (uint8_t *)("bytes=0-"), ((sizeof((("bytes=0-")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_RANGE },
  { { 0, (uint8_t *)("strict-transport-security"), ((sizeof((("strict-transport-security")))) - 1), -1 }, { 0, (uint8_t *)("max-age=31536000"), ((sizeof((("max-age=31536000")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_STRICT_TRANSPORT_SECURITY }, { { 0, (uint8_t *)("strict-transport-security"), ((sizeof((("strict-transport-security")))) - 1), -1 }, { 0, (uint8_t *)("max-age=31536000; includesubdomains"), ((sizeof((("max-age=31536000; includesubdomains")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_STRICT_TRANSPORT_SECURITY }, { { 0, (uint8_t *)("strict-transport-security"), ((sizeof((("strict-transport-security")))) - 1), -1 }, { 0, (uint8_t *)("max-age=31536000; includesubdomains; preload"), ((sizeof((("max-age=31536000; includesubdomains; preload")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_STRICT_TRANSPORT_SECURITY }, { { 0, (uint8_t *)("vary"), ((sizeof((("vary")))) - 1), -1 }, { 0, (uint8_t *)("accept-encoding"), ((sizeof((("accept-encoding")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_VARY }, { { 0, (uint8_t *)("vary"), ((sizeof((("vary")))) - 1), -1 }, { 0, (uint8_t *)("origin"), ((sizeof((("origin")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_VARY }, { { 0, (uint8_t *)("x-content-type-options"), ((sizeof((("x-content-type-options")))) - 1), -1 }, { 0, (uint8_t *)("nosniff"), ((sizeof((("nosniff")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_X_CONTENT_TYPE_OPTIONS }, { { 0, (uint8_t *)("x-xss-protection"), ((sizeof((("x-xss-protection")))) - 1), -1 }, { 0, (uint8_t *)("1; mode=block"), ((sizeof((("1; mode=block")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_X_XSS_PROTECTION }, { { 0, (uint8_t *)(":status"), ((sizeof(((":status")))) - 1), -1 }, { 0, (uint8_t *)("100"), ((sizeof((("100")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN__STATUS },
  { { 0, (uint8_t *)(":status"), ((sizeof(((":status")))) - 1), -1 }, { 0, (uint8_t *)("204"), ((sizeof((("204")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN__STATUS }, { { 0, (uint8_t *)(":status"), ((sizeof(((":status")))) - 1), -1 }, { 0, (uint8_t *)("206"), ((sizeof((("206")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN__STATUS }, { { 0, (uint8_t *)(":status"), ((sizeof(((":status")))) - 1), -1 }, { 0, (uint8_t *)("302"), ((sizeof((("302")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN__STATUS }, { { 0, (uint8_t *)(":status"), ((sizeof(((":status")))) - 1), -1 }, { 0, (uint8_t *)("400"), ((sizeof((("400")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN__STATUS }, { { 0, (uint8_t *)(":status"), ((sizeof(((":status")))) - 1), -1 }, { 0, (uint8_t *)("403"), ((sizeof((("403")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN__STATUS }, { { 0, (uint8_t *)(":status"), ((sizeof(((":status")))) - 1), -1 }, { 0, (uint8_t *)("421"), ((sizeof((("421")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN__STATUS }, { { 0, (uint8_t *)(":status"), ((sizeof(((":status")))) - 1), -1 }, { 0, (uint8_t *)("425"), ((sizeof((("425")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN__STATUS }, { { 0, (uint8_t *)(":status"), ((sizeof(((":status")))) - 1), -1 }, { 0, (uint8_t *)("500"), ((sizeof((("500")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN__STATUS },
  { { 0, (uint8_t *)("accept-language"), ((sizeof((("accept-language")))) - 1), -1 }, { 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_ACCEPT_LANGUAGE }, { { 0, (uint8_t *)("access-control-allow-credentials"), ((sizeof((("access-control-allow-credentials")))) - 1), -1 }, { 0, (uint8_t *)("FALSE"), ((sizeof((("FALSE")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_ALLOW_CREDENTIALS }, { { 0, (uint8_t *)("access-control-allow-credentials"), ((sizeof((("access-control-allow-credentials")))) - 1), -1 }, { 0, (uint8_t *)("TRUE"), ((sizeof((("TRUE")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_ALLOW_CREDENTIALS }, { { 0, (uint8_t *)("access-control-allow-headers"), ((sizeof((("access-control-allow-headers")))) - 1), -1 }, { 0, (uint8_t *)("*"), ((sizeof((("*")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_ALLOW_HEADERS }, { { 0, (uint8_t *)("access-control-allow-methods"), ((sizeof((("access-control-allow-methods")))) - 1), -1 }, { 0, (uint8_t *)("get"), ((sizeof((("get")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_ALLOW_METHODS }, { { 0, (uint8_t *)("access-control-allow-methods"), ((sizeof((("access-control-allow-methods")))) - 1), -1 }, { 0, (uint8_t *)("get, post, options"), ((sizeof((("get, post, options")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_ALLOW_METHODS }, { { 0, (uint8_t *)("access-control-allow-methods"), ((sizeof((("access-control-allow-methods")))) - 1), -1 }, { 0, (uint8_t *)("options"), ((sizeof((("options")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_ALLOW_METHODS }, { { 0, (uint8_t *)("access-control-expose-headers"), ((sizeof((("access-control-expose-headers")))) - 1), -1 }, { 0, (uint8_t *)("content-length"), ((sizeof((("content-length")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_EXPOSE_HEADERS },
  { { 0, (uint8_t *)("access-control-request-headers"), ((sizeof((("access-control-request-headers")))) - 1), -1 }, { 0, (uint8_t *)("content-type"), ((sizeof((("content-type")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_REQUEST_HEADERS }, { { 0, (uint8_t *)("access-control-request-method"), ((sizeof((("access-control-request-method")))) - 1), -1 }, { 0, (uint8_t *)("get"), ((sizeof((("get")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_REQUEST_METHOD }, { { 0, (uint8_t *)("access-control-request-method"), ((sizeof((("access-control-request-method")))) - 1), -1 }, { 0, (uint8_t *)("post"), ((sizeof((("post")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_REQUEST_METHOD }, { { 0, (uint8_t *)("alt-svc"), ((sizeof((("alt-svc")))) - 1), -1 }, { 0, (uint8_t *)("clear"), ((sizeof((("clear")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_ALT_SVC }, { { 0, (uint8_t *)("authorization"), ((sizeof((("authorization")))) - 1), -1 }, { 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_AUTHORIZATION }, { { 0, (uint8_t *)("content-security-policy"), ((sizeof((("content-security-policy")))) - 1), -1 }, { 0, (uint8_t *)("script-src 'none'; object-src 'none'; base-uri 'none'"), ((sizeof((("script-src 'none'; object-src 'none'; base-uri 'none'")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_CONTENT_SECURITY_POLICY }, { { 0, (uint8_t *)("early-data"), ((sizeof((("early-data")))) - 1), -1 }, { 0, (uint8_t *)("1"), ((sizeof((("1")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_EARLY_DATA }, { { 0, (uint8_t *)("expect-ct"), ((sizeof((("expect-ct")))) - 1), -1 }, { 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_EXPECT_CT },
  { { 0, (uint8_t *)("forwarded"), ((sizeof((("forwarded")))) - 1), -1 }, { 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_FORWARDED }, { { 0, (uint8_t *)("if-range"), ((sizeof((("if-range")))) - 1), -1 }, { 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_IF_RANGE }, { { 0, (uint8_t *)("origin"), ((sizeof((("origin")))) - 1), -1 }, { 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_ORIGIN }, { { 0, (uint8_t *)("purpose"), ((sizeof((("purpose")))) - 1), -1 }, { 0, (uint8_t *)("prefetch"), ((sizeof((("prefetch")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_PURPOSE }, { { 0, (uint8_t *)("server"), ((sizeof((("server")))) - 1), -1 }, { 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_SERVER }, { { 0, (uint8_t *)("timing-allow-origin"), ((sizeof((("timing-allow-origin")))) - 1), -1 }, { 0, (uint8_t *)("*"), ((sizeof((("*")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_TIMING_ALLOW_ORIGIN }, { { 0, (uint8_t *)("upgrade-insecure-requests"), ((sizeof((("upgrade-insecure-requests")))) - 1), -1 }, { 0, (uint8_t *)("1"), ((sizeof((("1")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_UPGRADE_INSECURE_REQUESTS }, { { 0, (uint8_t *)("user-agent"), ((sizeof((("user-agent")))) - 1), -1 }, { 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_USER_AGENT },
  { { 0, (uint8_t *)("x-forwarded-for"), ((sizeof((("x-forwarded-for")))) - 1), -1 }, { 0, (uint8_t *)(""), ((sizeof((("")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_X_FORWARDED_FOR }, { { 0, (uint8_t *)("x-frame-options"), ((sizeof((("x-frame-options")))) - 1), -1 }, { 0, (uint8_t *)("deny"), ((sizeof((("deny")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_X_FRAME_OPTIONS }, { { 0, (uint8_t *)("x-frame-options"), ((sizeof((("x-frame-options")))) - 1), -1 }, { 0, (uint8_t *)("sameorigin"), ((sizeof((("sameorigin")))) - 1), -1 }, NGHTTP3_QPACK_TOKEN_X_FRAME_OPTIONS }
};

c_fn static int memeq(const void * s1, const void * s2, size_t n) {
  return n == 0 || memcmp(s1, s2, n) == 0;
}

c_fn static int32_t qpack_lookup_token(const uint8_t * name, size_t namelen) {
  switch (namelen) {
  case 2:
    switch (name[1]) {
    case 'e':
      if (memeq("t", name, 1)) {
        return NGHTTP3_QPACK_TOKEN_TE;
      }
    break;
    }
  break;
  case 3:
    switch (name[2]) {
    case 'e':
      if (memeq("ag", name, 2)) {
        return NGHTTP3_QPACK_TOKEN_AGE;
      }
    break;
    }
  break;
  case 4:
    switch (name[3]) {
    case 'e':
      if (memeq("dat", name, 3)) {
        return NGHTTP3_QPACK_TOKEN_DATE;
      }
    break;
    case 'g':
      if (memeq("eta", name, 3)) {
        return NGHTTP3_QPACK_TOKEN_ETAG;
      }
    break;
    case 'k':
      if (memeq("lin", name, 3)) {
        return NGHTTP3_QPACK_TOKEN_LINK;
      }
    break;
    case 't':
      if (memeq("hos", name, 3)) {
        return NGHTTP3_QPACK_TOKEN_HOST;
      }
    break;
    case 'y':
      if (memeq("var", name, 3)) {
        return NGHTTP3_QPACK_TOKEN_VARY;
      }
    break;
    }
  break;
  case 5:
    switch (name[4]) {
    case 'e':
      if (memeq("rang", name, 4)) {
        return NGHTTP3_QPACK_TOKEN_RANGE;
      }
    break;
    case 'h':
      if (memeq(":pat", name, 4)) {
        return NGHTTP3_QPACK_TOKEN__PATH;
      }
    break;
    }
  break;
  case 6:
    switch (name[5]) {
    case 'e':
      if (memeq("cooki", name, 5)) {
        return NGHTTP3_QPACK_TOKEN_COOKIE;
      }
    break;
    case 'n':
      if (memeq("origi", name, 5)) {
        return NGHTTP3_QPACK_TOKEN_ORIGIN;
      }
    break;
    case 'r':
      if (memeq("serve", name, 5)) {
        return NGHTTP3_QPACK_TOKEN_SERVER;
      }
    break;
    case 't':
      if (memeq("accep", name, 5)) {
        return NGHTTP3_QPACK_TOKEN_ACCEPT;
      }
    break;
    }
  break;
  case 7:
    switch (name[6]) {
    case 'c':
      if (memeq("alt-sv", name, 6)) {
        return NGHTTP3_QPACK_TOKEN_ALT_SVC;
      }
    break;
    case 'd':
      if (memeq(":metho", name, 6)) {
        return NGHTTP3_QPACK_TOKEN__METHOD;
      }
    break;
    case 'e':
      if (memeq(":schem", name, 6)) {
        return NGHTTP3_QPACK_TOKEN__SCHEME;
      }
    if (memeq("purpos", name, 6)) {
      return NGHTTP3_QPACK_TOKEN_PURPOSE;
    }
    if (memeq("upgrad", name, 6)) {
      return NGHTTP3_QPACK_TOKEN_UPGRADE;
    }
    break;
    case 'r':
      if (memeq("refere", name, 6)) {
        return NGHTTP3_QPACK_TOKEN_REFERER;
      }
    break;
    case 's':
      if (memeq(":statu", name, 6)) {
        return NGHTTP3_QPACK_TOKEN__STATUS;
      }
    break;
    }
  break;
  case 8:
    switch (name[7]) {
    case 'e':
      if (memeq("if-rang", name, 7)) {
        return NGHTTP3_QPACK_TOKEN_IF_RANGE;
      }
    break;
    case 'n':
      if (memeq("locatio", name, 7)) {
        return NGHTTP3_QPACK_TOKEN_LOCATION;
      }
    break;
    case 'y':
      if (memeq("priorit", name, 7)) {
        return NGHTTP3_QPACK_TOKEN_PRIORITY;
      }
    break;
    }
  break;
  case 9:
    switch (name[8]) {
    case 'd':
      if (memeq("forwarde", name, 8)) {
        return NGHTTP3_QPACK_TOKEN_FORWARDED;
      }
    break;
    case 'l':
      if (memeq(":protoco", name, 8)) {
        return NGHTTP3_QPACK_TOKEN__PROTOCOL;
      }
    break;
    case 't':
      if (memeq("expect-c", name, 8)) {
        return NGHTTP3_QPACK_TOKEN_EXPECT_CT;
      }
    break;
    }
  break;
  case 10:
    switch (name[9]) {
    case 'a':
      if (memeq("early-dat", name, 9)) {
        return NGHTTP3_QPACK_TOKEN_EARLY_DATA;
      }
    break;
    case 'e':
      if (memeq("keep-aliv", name, 9)) {
        return NGHTTP3_QPACK_TOKEN_KEEP_ALIVE;
      }
    if (memeq("set-cooki", name, 9)) {
      return NGHTTP3_QPACK_TOKEN_SET_COOKIE;
    }
    break;
    case 'n':
      if (memeq("connectio", name, 9)) {
        return NGHTTP3_QPACK_TOKEN_CONNECTION;
      }
    break;
    case 't':
      if (memeq("user-agen", name, 9)) {
        return NGHTTP3_QPACK_TOKEN_USER_AGENT;
      }
    break;
    case 'y':
      if (memeq(":authorit", name, 9)) {
        return NGHTTP3_QPACK_TOKEN__AUTHORITY;
      }
    break;
    }
  break;
  case 12:
    switch (name[11]) {
    case 'e':
      if (memeq("content-typ", name, 11)) {
        return NGHTTP3_QPACK_TOKEN_CONTENT_TYPE;
      }
    break;
    }
  break;
  case 13:
    switch (name[12]) {
    case 'd':
      if (memeq("last-modifie", name, 12)) {
        return NGHTTP3_QPACK_TOKEN_LAST_MODIFIED;
      }
    break;
    case 'h':
      if (memeq("if-none-matc", name, 12)) {
        return NGHTTP3_QPACK_TOKEN_IF_NONE_MATCH;
      }
    break;
    case 'l':
      if (memeq("cache-contro", name, 12)) {
        return NGHTTP3_QPACK_TOKEN_CACHE_CONTROL;
      }
    break;
    case 'n':
      if (memeq("authorizatio", name, 12)) {
        return NGHTTP3_QPACK_TOKEN_AUTHORIZATION;
      }
    break;
    case 's':
      if (memeq("accept-range", name, 12)) {
        return NGHTTP3_QPACK_TOKEN_ACCEPT_RANGES;
      }
    break;
    }
  break;
  case 14:
    switch (name[13]) {
    case 'h':
      if (memeq("content-lengt", name, 13)) {
        return NGHTTP3_QPACK_TOKEN_CONTENT_LENGTH;
      }
    break;
    }
  break;
  case 15:
    switch (name[14]) {
    case 'e':
      if (memeq("accept-languag", name, 14)) {
        return NGHTTP3_QPACK_TOKEN_ACCEPT_LANGUAGE;
      }
    break;
    case 'g':
      if (memeq("accept-encodin", name, 14)) {
        return NGHTTP3_QPACK_TOKEN_ACCEPT_ENCODING;
      }
    break;
    case 'r':
      if (memeq("x-forwarded-fo", name, 14)) {
        return NGHTTP3_QPACK_TOKEN_X_FORWARDED_FOR;
      }
    break;
    case 's':
      if (memeq("x-frame-option", name, 14)) {
        return NGHTTP3_QPACK_TOKEN_X_FRAME_OPTIONS;
      }
    break;
    }
  break;
  case 16:
    switch (name[15]) {
    case 'g':
      if (memeq("content-encodin", name, 15)) {
        return NGHTTP3_QPACK_TOKEN_CONTENT_ENCODING;
      }
    break;
    case 'n':
      if (memeq("proxy-connectio", name, 15)) {
        return NGHTTP3_QPACK_TOKEN_PROXY_CONNECTION;
      }
    if (memeq("x-xss-protectio", name, 15)) {
      return NGHTTP3_QPACK_TOKEN_X_XSS_PROTECTION;
    }
    break;
    }
  break;
  case 17:
    switch (name[16]) {
    case 'e':
      if (memeq("if-modified-sinc", name, 16)) {
        return NGHTTP3_QPACK_TOKEN_IF_MODIFIED_SINCE;
      }
    break;
    case 'g':
      if (memeq("transfer-encodin", name, 16)) {
        return NGHTTP3_QPACK_TOKEN_TRANSFER_ENCODING;
      }
    break;
    }
  break;
  case 19:
    switch (name[18]) {
    case 'n':
      if (memeq("content-dispositio", name, 18)) {
        return NGHTTP3_QPACK_TOKEN_CONTENT_DISPOSITION;
      }
    if (memeq("timing-allow-origi", name, 18)) {
      return NGHTTP3_QPACK_TOKEN_TIMING_ALLOW_ORIGIN;
    }
    break;
    }
  break;
  case 22:
    switch (name[21]) {
    case 's':
      if (memeq("x-content-type-option", name, 21)) {
        return NGHTTP3_QPACK_TOKEN_X_CONTENT_TYPE_OPTIONS;
      }
    break;
    }
  break;
  case 23:
    switch (name[22]) {
    case 'y':
      if (memeq("content-security-polic", name, 22)) {
        return NGHTTP3_QPACK_TOKEN_CONTENT_SECURITY_POLICY;
      }
    break;
    }
  break;
  case 25:
    switch (name[24]) {
    case 's':
      if (memeq("upgrade-insecure-request", name, 24)) {
        return NGHTTP3_QPACK_TOKEN_UPGRADE_INSECURE_REQUESTS;
      }
    break;
    case 'y':
      if (memeq("strict-transport-securit", name, 24)) {
        return NGHTTP3_QPACK_TOKEN_STRICT_TRANSPORT_SECURITY;
      }
    break;
    }
  break;
  case 27:
    switch (name[26]) {
    case 'n':
      if (memeq("access-control-allow-origi", name, 26)) {
        return NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_ALLOW_ORIGIN;
      }
    break;
    }
  break;
  case 28:
    switch (name[27]) {
    case 's':
      if (memeq("access-control-allow-header", name, 27)) {
        return NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_ALLOW_HEADERS;
      }
    if (memeq("access-control-allow-method", name, 27)) {
      return NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_ALLOW_METHODS;
    }
    break;
    }
  break;
  case 29:
    switch (name[28]) {
    case 'd':
      if (memeq("access-control-request-metho", name, 28)) {
        return NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_REQUEST_METHOD;
      }
    break;
    case 's':
      if (memeq("access-control-expose-header", name, 28)) {
        return NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_EXPOSE_HEADERS;
      }
    break;
    }
  break;
  case 30:
    switch (name[29]) {
    case 's':
      if (memeq("access-control-request-header", name, 29)) {
        return NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_REQUEST_HEADERS;
      }
    break;
    }
  break;
  case 32:
    switch (name[31]) {
    case 's':
      if (memeq("access-control-allow-credential", name, 31)) {
        return NGHTTP3_QPACK_TOKEN_ACCESS_CONTROL_ALLOW_CREDENTIALS;
      }
    break;
    }
  break;
  }
  return -1;
}

c_fn static size_t table_space(size_t namelen, size_t valuelen) {
  return 32 + namelen + valuelen;
}

c_fn static int qpack_nv_name_eq(const nghttp3_qpack_nv * a, const nghttp3_nv * b) {
  return a->name->len == b->namelen && memeq(a->name->base, b->name, b->namelen);
}

c_fn static int qpack_nv_value_eq(const nghttp3_qpack_nv * a, const nghttp3_nv * b) {
  return a->value->len == b->valuelen && memeq(a->value->base, b->value, b->valuelen);
}

c_fn static void qpack_map_init(nghttp3_qpack_map * map) {
  *map = (nghttp3_qpack_map){ { 0 } };
}

c_fn static void qpack_map_insert(nghttp3_qpack_map * map, nghttp3_qpack_entry * ent) {
  nghttp3_qpack_entry * * bucket;
  bucket = &map->table[ent->hash & (64 - 1)];
  if (*bucket == ((void *)0)) {
    *bucket = ent;
    return;
  }
  ent->map_next = *bucket;
  *bucket = ent;
}

c_fn static void qpack_map_remove(nghttp3_qpack_map * map, nghttp3_qpack_entry * ent) {
  nghttp3_qpack_entry * * dst;
  dst = &map->table[ent->hash & (64 - 1)];
  for (; *dst; dst = &(*dst)->map_next) {
    if (*dst != ent) {
      continue;
    }
    *dst = ent->map_next;
    ent->map_next = ((void *)0);
    return;
  }
}

c_fn static void qpack_context_set_max_concurrent_streams(nghttp3_qpack_context * ctx, size_t max_concurrent_streams) {
  ctx->max_concurrent_streams = max_concurrent_streams;
}

c_fn static int qpack_context_can_reference(nghttp3_qpack_context * ctx, uint64_t absidx) {
  nghttp3_qpack_entry * ent = nghttp3_qpack_context_dtable_get(ctx, absidx);
  return ctx->dtable_sum - ent->sum <= ctx->max_dtable_capacity;
}

c_fn static void encoder_qpack_map_find(nghttp3_qpack_encoder * encoder, int * exact_match, nghttp3_qpack_entry * * pmatch, nghttp3_qpack_entry * * ppb_match, const nghttp3_nv * nv, int32_t token, uint32_t hash, uint64_t krcnt, int allow_blocking, int name_only) {
  nghttp3_qpack_entry * p;
  *exact_match = 0;
  *pmatch = ((void *)0);
  *ppb_match = ((void *)0);
  for (p = encoder->dtable_map.table[hash & (64 - 1)]; p; p = p->map_next) {
    if (token != p->nv.token || (token == -1 && (hash != p->hash || !qpack_nv_name_eq(&p->nv, nv))) || !qpack_context_can_reference(&encoder->ctx, p->absidx)) {
      continue;
    }
    if (allow_blocking || p->absidx + 1 <= krcnt) {
      if (!*pmatch) {
        *pmatch = p;
        if (name_only) {
          return;
        }
      }
      if (qpack_nv_value_eq(&p->nv, nv)) {
        *pmatch = p;
        *exact_match = 1;
        return;
      }
    } else
      if (!*ppb_match && qpack_nv_value_eq(&p->nv, nv)) {
        *ppb_match = p;
      }
  }
}

c_fn static void qpack_context_init(nghttp3_qpack_context * ctx, size_t hard_max_dtable_capacity, size_t max_blocked_streams, size_t max_concurrent_streams, const nghttp3_mem * mem) {
  nghttp3_ringbuf_init(&ctx->dtable, 0, (sizeof(nghttp3_qpack_entry *)), mem);
  ctx->mem = mem;
  ctx->dtable_size = 0;
  ctx->dtable_sum = 0;
  ctx->hard_max_dtable_capacity = hard_max_dtable_capacity;
  ctx->max_dtable_capacity = 0;
  ctx->max_blocked_streams = max_blocked_streams;
  ctx->max_concurrent_streams = max_concurrent_streams;
  ctx->next_absidx = 0;
  ctx->bad = 0;
}

c_fn static void qpack_context_free(nghttp3_qpack_context * ctx) {
  nghttp3_qpack_entry * ent;
  size_t i;
  size_t len = nghttp3_ringbuf_len(&ctx->dtable);
  for (i = 0; i < len; ++i) {
    ent = *(nghttp3_qpack_entry * *)nghttp3_ringbuf_get(&ctx->dtable, i);
    nghttp3_qpack_entry_free(ent);
    nghttp3_mem_free(ctx->mem, ent);
  }
  nghttp3_ringbuf_free(&ctx->dtable);
}

c_fn static int ref_min_cnt_less(const nghttp3_pq_entry * lhsx, const nghttp3_pq_entry * rhsx) {
  nghttp3_qpack_header_block_ref * lhs = ((nghttp3_qpack_header_block_ref *)(void *)((char *)(lhsx) - __builtin_offsetof(nghttp3_qpack_header_block_ref, min_cnts_pe)));
  nghttp3_qpack_header_block_ref * rhs = ((nghttp3_qpack_header_block_ref *)(void *)((char *)(rhsx) - __builtin_offsetof(nghttp3_qpack_header_block_ref, min_cnts_pe)));
  return lhs->min_cnt < rhs->min_cnt;
}

c_struct nghttp3_blocked_streams_key {
  uint64_t max_cnt;
  uint64_t id;
};

c_typedef struct nghttp3_blocked_streams_key nghttp3_blocked_streams_key;

c_fn static int max_cnt_greater(const nghttp3_ksl_key * lhs, const nghttp3_ksl_key * rhs) {
  const nghttp3_blocked_streams_key * a = lhs;
  const nghttp3_blocked_streams_key * b = rhs;
  return a->max_cnt > b->max_cnt || (a->max_cnt == b->max_cnt && a->id < b->id);
}

c_fn static size_t ksl_max_cnt_greater_search(const nghttp3_ksl * ksl, nghttp3_ksl_blk * blk, const nghttp3_ksl_key * key) {
  size_t i;
  uint8_t * node_key;
  for (i = 0, node_key = blk->keys; i < blk->n && max_cnt_greater(node_key, key); ++i, node_key += ksl->aligned_keylen)
    ;
  return i;
}

c_fn void nghttp3_qpack_encoder_init(nghttp3_qpack_encoder * encoder, size_t hard_max_dtable_capacity, uint64_t seed, const nghttp3_mem * mem) {
  qpack_context_init(&encoder->ctx, hard_max_dtable_capacity, 0, 2000, mem);
  nghttp3_map_init(&encoder->streams, seed, mem);
  nghttp3_ksl_init(&encoder->blocked_streams, max_cnt_greater, ksl_max_cnt_greater_search, (sizeof(nghttp3_blocked_streams_key)), mem);
  qpack_map_init(&encoder->dtable_map);
  nghttp3_pq_init(&encoder->min_cnts, ref_min_cnt_less, mem);
  encoder->krcnt = 0;
  encoder->state = NGHTTP3_QPACK_DS_STATE_OPCODE;
  encoder->opcode = 0;
  encoder->min_dtable_update = (18446744073709551615UL);
  encoder->last_max_dtable_update = 0;
  encoder->decoder_max_dtable_capacity = 0;
  encoder->uninterrupted_decoderlen = 0;
  encoder->indexing_strat = NGHTTP3_QPACK_INDEXING_STRAT_NONE;
  encoder->flags = 0U;
  nghttp3_qpack_read_state_reset(&encoder->rstate);
}

c_fn static int map_stream_free(void * data, void * ptr) {
  const nghttp3_mem * mem = ptr;
  nghttp3_qpack_stream * stream = data;
  nghttp3_qpack_stream_del(stream, mem);
  return 0;
}

c_fn void nghttp3_qpack_encoder_free(nghttp3_qpack_encoder * encoder) {
  nghttp3_pq_free(&encoder->min_cnts);
  nghttp3_ksl_free(&encoder->blocked_streams);
  nghttp3_map_each(&encoder->streams, map_stream_free, (void *)encoder->ctx.mem);
  nghttp3_map_free(&encoder->streams);
  qpack_context_free(&encoder->ctx);
}

c_fn void nghttp3_qpack_encoder_set_max_dtable_capacity(nghttp3_qpack_encoder * encoder, size_t max_dtable_capacity) {
  encoder->decoder_max_dtable_capacity = max_dtable_capacity;
  max_dtable_capacity = nghttp3_min_unsigned_long_int((max_dtable_capacity), (encoder->ctx.hard_max_dtable_capacity));
  if (encoder->last_max_dtable_update == max_dtable_capacity) {
    return;
  }
  encoder->flags |= 1U;
  if (encoder->min_dtable_update > max_dtable_capacity) {
    encoder->min_dtable_update = max_dtable_capacity;
    encoder->ctx.max_dtable_capacity = max_dtable_capacity;
  }
  encoder->last_max_dtable_update = max_dtable_capacity;
}

c_fn void nghttp3_qpack_encoder_set_max_blocked_streams(nghttp3_qpack_encoder * encoder, size_t max_blocked_streams) {
  encoder->ctx.max_blocked_streams = max_blocked_streams;
}

c_fn void nghttp3_qpack_encoder_set_indexing_strat(nghttp3_qpack_encoder * encoder, nghttp3_qpack_indexing_strat strat) {
  encoder->indexing_strat = strat;
}

c_fn void nghttp3_qpack_encoder_set_no_insert(nghttp3_qpack_encoder * encoder, int no_insert) {
  if (no_insert) {
    encoder->flags |= 2U;
  } else {
    encoder->flags &= (uint8_t)~2U;
  }
}

c_fn uint64_t nghttp3_qpack_encoder_get_min_cnt(const nghttp3_qpack_encoder * encoder) {
  ((void)(sizeof(((!nghttp3_pq_empty(&encoder->min_cnts)) ? 1 : 0))), __c_stmt_expr({ if (!nghttp3_pq_empty(&encoder->min_cnts)) { } else __assert_fail("!nghttp3_pq_empty(&encoder->min_cnts)", __FILE__, 991, __PRETTY_FUNCTION__); }));
  return ((nghttp3_qpack_header_block_ref *)(void *)((char *)(nghttp3_pq_top(&encoder->min_cnts)) - __builtin_offsetof(nghttp3_qpack_header_block_ref, min_cnts_pe)))->min_cnt;
}

c_fn void nghttp3_qpack_encoder_shrink_dtable(nghttp3_qpack_encoder * encoder) {
  nghttp3_ringbuf * dtable = &encoder->ctx.dtable;
  const nghttp3_mem * mem = encoder->ctx.mem;
  uint64_t min_cnt = (18446744073709551615UL);
  size_t len;
  nghttp3_qpack_entry * ent;
  if (encoder->ctx.dtable_size <= encoder->ctx.max_dtable_capacity) {
    return;
  }
  if (!nghttp3_pq_empty(&encoder->min_cnts)) {
    min_cnt = nghttp3_qpack_encoder_get_min_cnt(encoder);
  }
  if (encoder->krcnt < encoder->ctx.next_absidx) {
    min_cnt = nghttp3_min_unsigned_long_int((min_cnt), (encoder->krcnt + 1));
  }
  for (; encoder->ctx.dtable_size > encoder->ctx.max_dtable_capacity; ) {
    len = nghttp3_ringbuf_len(dtable);
    ent = *(nghttp3_qpack_entry * *)nghttp3_ringbuf_get(dtable, len - 1);
    if (ent->absidx + 1 == min_cnt) {
      return;
    }
    encoder->ctx.dtable_size -= table_space(ent->nv.name->len, ent->nv.value->len);
    nghttp3_ringbuf_pop_back(dtable);
    qpack_map_remove(&encoder->dtable_map, ent);
    nghttp3_qpack_entry_free(ent);
    nghttp3_mem_free(mem, ent);
  }
}

c_fn static int qpack_encoder_add_stream_ref(nghttp3_qpack_encoder * encoder, int64_t stream_id, nghttp3_qpack_stream * stream, uint64_t max_cnt, uint64_t min_cnt) {
  nghttp3_qpack_header_block_ref * ref;
  const nghttp3_mem * mem = encoder->ctx.mem;
  uint64_t prev_max_cnt = 0;
  int rv;
  if (stream == ((void *)0)) {
    rv = nghttp3_qpack_stream_new(&stream, stream_id, mem);
    if (rv != 0) {
      ((void)(sizeof(((rv == -901) ? 1 : 0))), __c_stmt_expr({ if (rv == -901) { } else __assert_fail("rv == NGHTTP3_ERR_NOMEM", __FILE__, 1062, __PRETTY_FUNCTION__); }));
      return rv;
    }
    rv = nghttp3_map_insert(&encoder->streams, (nghttp3_map_key_type)stream->stream_id, stream);
    if (rv != 0) {
      ((void)(sizeof(((rv == -901) ? 1 : 0))), __c_stmt_expr({ if (rv == -901) { } else __assert_fail("rv == NGHTTP3_ERR_NOMEM", __FILE__, 1068, __PRETTY_FUNCTION__); }));
      nghttp3_qpack_stream_del(stream, mem);
      return rv;
    }
  } else {
    prev_max_cnt = nghttp3_qpack_stream_get_max_cnt(stream);
    if (nghttp3_qpack_encoder_stream_is_blocked(encoder, stream) && max_cnt > prev_max_cnt) {
      nghttp3_qpack_encoder_unblock_stream(encoder, stream);
    }
  }
  rv = nghttp3_qpack_header_block_ref_new(&ref, max_cnt, min_cnt, mem);
  if (rv != 0) {
    return rv;
  }
  rv = nghttp3_qpack_stream_add_ref(stream, ref);
  if (rv != 0) {
    nghttp3_qpack_header_block_ref_del(ref, mem);
    return rv;
  }
  if (max_cnt > prev_max_cnt && nghttp3_qpack_encoder_stream_is_blocked(encoder, stream)) {
    rv = nghttp3_qpack_encoder_block_stream(encoder, stream);
    if (rv != 0) {
      return rv;
    }
  }
  return nghttp3_pq_push(&encoder->min_cnts, &ref->min_cnts_pe);
}

c_fn static void qpack_encoder_remove_stream(nghttp3_qpack_encoder * encoder, nghttp3_qpack_stream * stream) {
  size_t i;
  size_t len;
  nghttp3_qpack_header_block_ref * ref;
  nghttp3_map_remove(&encoder->streams, (nghttp3_map_key_type)stream->stream_id);
  len = nghttp3_ringbuf_len(&stream->refs);
  for (i = 0; i < len; ++i) {
    ref = *(nghttp3_qpack_header_block_ref * *)nghttp3_ringbuf_get(&stream->refs, i);
    ((void)(sizeof(((ref->min_cnts_pe.index != (18446744073709551615UL)) ? 1 : 0))), __c_stmt_expr({ if (ref->min_cnts_pe.index != (18446744073709551615UL)) { } else __assert_fail("ref->min_cnts_pe.index != NGHTTP3_PQ_BAD_INDEX", __FILE__, 1115, __PRETTY_FUNCTION__); }));
    nghttp3_pq_remove(&encoder->min_cnts, &ref->min_cnts_pe);
  }
}

c_fn static int reserve_buf(nghttp3_buf * buf, size_t extra_size, const nghttp3_mem * mem) {
  size_t left = nghttp3_buf_left(buf);
  size_t n = 32;
  if (left >= extra_size) {
    return 0;
  }
  n = nghttp3_max_unsigned_long_int((n), (nghttp3_buf_cap(buf) + extra_size - left));
  if (n > (1U << 31)) {
    return -901;
  }
  n = 1U << (32 - __builtin_clz((uint32_t)n - 1));
  return nghttp3_buf_reserve(buf, n, mem);
}

c_fn int nghttp3_qpack_encoder_encode(nghttp3_qpack_encoder * encoder, nghttp3_buf * pbuf, nghttp3_buf * rbuf, nghttp3_buf * ebuf, int64_t stream_id, const nghttp3_nv * nva, size_t nvlen) {
  size_t i;
  uint64_t max_cnt = 0;
  uint64_t min_cnt = (18446744073709551615UL);
  uint64_t base;
  int rv = 0;
  int allow_blocking;
  int blocked_stream;
  nghttp3_qpack_stream * stream;
  ((void)(sizeof(((stream_id >= 0) ? 1 : 0))), __c_stmt_expr({ if (stream_id >= 0) { } else __assert_fail("stream_id >= 0", __FILE__, 1177, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((stream_id <= (int64_t)((1ULL << 62) - 1)) ? 1 : 0))), __c_stmt_expr({ if (stream_id <= (int64_t)((1ULL << 62) - 1)) { } else __assert_fail("stream_id <= (int64_t)NGHTTP3_MAX_VARINT", __FILE__, 1178, __PRETTY_FUNCTION__); }));
  if (encoder->ctx.bad) {
    return -108;
  }
  rv = nghttp3_qpack_encoder_process_dtable_update(encoder, ebuf);
  if (rv != 0) {
    goto fail;
  }
  base = encoder->ctx.next_absidx;
  stream = nghttp3_qpack_encoder_find_stream(encoder, stream_id);
  blocked_stream = stream && nghttp3_qpack_encoder_stream_is_blocked(encoder, stream);
  allow_blocking = blocked_stream || encoder->ctx.max_blocked_streams > nghttp3_ksl_len(&encoder->blocked_streams);
  do {
  } while (0);
  for (i = 0; i < nvlen; ++i) {
    rv = nghttp3_qpack_encoder_encode_nv(encoder, &max_cnt, &min_cnt, rbuf, ebuf, &nva[i], base, allow_blocking);
    if (rv != 0) {
      goto fail;
    }
  }
  rv = nghttp3_qpack_encoder_write_field_section_prefix(encoder, pbuf, max_cnt, base);
  if (rv != 0) {
    goto fail;
  }
  encoder->uninterrupted_decoderlen = 0;
  if (!max_cnt) {
    return 0;
  }
  rv = qpack_encoder_add_stream_ref(encoder, stream_id, stream, max_cnt, min_cnt);
  if (rv != 0) {
    goto fail;
  }
  return 0;
  fail:
  encoder->ctx.bad = 1;
  return rv;
}

c_fn static int qpack_write_number(nghttp3_buf * rbuf, uint8_t fb, uint64_t num, size_t prefix, const nghttp3_mem * mem) {
  int rv;
  size_t len = nghttp3_qpack_put_varint_len(num, prefix);
  uint8_t * p;
  rv = reserve_buf(rbuf, len, mem);
  if (rv != 0) {
    return rv;
  }
  p = rbuf->last;
  *p = fb;
  p = nghttp3_qpack_put_varint(p, num, prefix);
  ((void)(sizeof((((size_t)(p - rbuf->last) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - rbuf->last) == len) { } else __assert_fail("(size_t)(p - rbuf->last) == len", __FILE__, 1262, __PRETTY_FUNCTION__); }));
  rbuf->last = p;
  return 0;
}

c_fn int nghttp3_qpack_encoder_process_dtable_update(nghttp3_qpack_encoder * encoder, nghttp3_buf * ebuf) {
  int rv;
  nghttp3_qpack_encoder_shrink_dtable(encoder);
  if (encoder->ctx.max_dtable_capacity < encoder->ctx.dtable_size || !(encoder->flags & 1U)) {
    return 0;
  }
  if (encoder->min_dtable_update < encoder->last_max_dtable_update) {
    rv = nghttp3_qpack_encoder_write_set_dtable_cap(encoder, ebuf, encoder->min_dtable_update);
    if (rv != 0) {
      return rv;
    }
  }
  rv = nghttp3_qpack_encoder_write_set_dtable_cap(encoder, ebuf, encoder->last_max_dtable_update);
  if (rv != 0) {
    return rv;
  }
  encoder->flags &= (uint8_t)~1U;
  encoder->min_dtable_update = (18446744073709551615UL);
  encoder->ctx.max_dtable_capacity = encoder->last_max_dtable_update;
  return 0;
}

c_fn int nghttp3_qpack_encoder_write_set_dtable_cap(nghttp3_qpack_encoder * encoder, nghttp3_buf * ebuf, size_t cap) {
  do {
  } while (0);
  return qpack_write_number(ebuf, 32U, cap, 5, encoder->ctx.mem);
}

c_fn nghttp3_qpack_stream * nghttp3_qpack_encoder_find_stream(const nghttp3_qpack_encoder * encoder, int64_t stream_id) {
  return nghttp3_map_find(&encoder->streams, (nghttp3_map_key_type)stream_id);
}

c_fn int nghttp3_qpack_encoder_stream_is_blocked(const nghttp3_qpack_encoder * encoder, const nghttp3_qpack_stream * stream) {
  return stream && encoder->krcnt < nghttp3_qpack_stream_get_max_cnt(stream);
}

c_fn static uint32_t qpack_hash_name(const nghttp3_nv * nv) {
  uint32_t h = 2166136261U;
  size_t i;
  for (i = 0; i < nv->namelen; ++i) {
    h ^= nv->name[i];
    h += (h << 1) + (h << 4) + (h << 7) + (h << 8) + (h << 24);
  }
  return h;
}

c_fn static nghttp3_qpack_indexing_mode qpack_encoder_decide_indexing_mode(const nghttp3_qpack_encoder * encoder, const nghttp3_nv * nv, int32_t token) {
  if (nv->flags & 1U) {
    return NGHTTP3_QPACK_INDEXING_MODE_NEVER;
  }
  switch (token) {
  case NGHTTP3_QPACK_TOKEN_AUTHORIZATION:
    return NGHTTP3_QPACK_INDEXING_MODE_NEVER;
  case NGHTTP3_QPACK_TOKEN_COOKIE:
    if (nv->valuelen < 20) {
      return NGHTTP3_QPACK_INDEXING_MODE_NEVER;
    }
  break;
  case -1:
    switch (encoder->indexing_strat) {
    case NGHTTP3_QPACK_INDEXING_STRAT_EAGER:
      break;
    case NGHTTP3_QPACK_INDEXING_STRAT_NONE:
      if (nv->flags & 8U) {
        break;
      }
    return NGHTTP3_QPACK_INDEXING_MODE_LITERAL;
    default:
      nghttp3_unreachable_fail("nghttp3_qpack.c", 1362, __func__);
    }
  break;
  case NGHTTP3_QPACK_TOKEN__PATH:
  case NGHTTP3_QPACK_TOKEN_AGE:
  case NGHTTP3_QPACK_TOKEN_CONTENT_LENGTH:
  case NGHTTP3_QPACK_TOKEN_ETAG:
  case NGHTTP3_QPACK_TOKEN_IF_MODIFIED_SINCE:
  case NGHTTP3_QPACK_TOKEN_IF_NONE_MATCH:
  case NGHTTP3_QPACK_TOKEN_LOCATION:
  case NGHTTP3_QPACK_TOKEN_SET_COOKIE:
    if (nv->flags & 8U) {
      break;
    }
  return NGHTTP3_QPACK_INDEXING_MODE_LITERAL;
  case NGHTTP3_QPACK_TOKEN_HOST:
  case NGHTTP3_QPACK_TOKEN_TE:
  case NGHTTP3_QPACK_TOKEN__PROTOCOL:
  case NGHTTP3_QPACK_TOKEN_PRIORITY:
    break;
  default:
    if (nv->flags & 8U) {
      break;
    }
  if (token >= 1000) {
    return NGHTTP3_QPACK_INDEXING_MODE_LITERAL;
  }
  }
  if (table_space(nv->namelen, nv->valuelen) > encoder->ctx.max_dtable_capacity * 3 / 4) {
    return NGHTTP3_QPACK_INDEXING_MODE_LITERAL;
  }
  return NGHTTP3_QPACK_INDEXING_MODE_STORE;
}

c_fn static int qpack_encoder_can_index(nghttp3_qpack_encoder * encoder, size_t need, uint64_t min_cnt) {
  size_t avail = 0;
  size_t len;
  uint64_t gmin_cnt;
  nghttp3_qpack_entry * min_ent;
  nghttp3_qpack_entry * last_ent;
  nghttp3_ringbuf * dtable = &encoder->ctx.dtable;
  if (encoder->flags & 2U) {
    return 0;
  }
  if (encoder->ctx.max_dtable_capacity > encoder->ctx.dtable_size) {
    avail = encoder->ctx.max_dtable_capacity - encoder->ctx.dtable_size;
    if (need <= avail) {
      return 1;
    }
  }
  if (!nghttp3_pq_empty(&encoder->min_cnts)) {
    gmin_cnt = nghttp3_qpack_encoder_get_min_cnt(encoder);
    min_cnt = nghttp3_min_unsigned_long_int((min_cnt), (gmin_cnt));
  }
  if (encoder->krcnt < encoder->ctx.next_absidx) {
    min_cnt = nghttp3_min_unsigned_long_int((min_cnt), (encoder->krcnt + 1));
  }
  if (min_cnt == (18446744073709551615UL)) {
    return encoder->ctx.max_dtable_capacity >= need;
  }
  min_ent = nghttp3_qpack_context_dtable_get(&encoder->ctx, min_cnt - 1);
  len = nghttp3_ringbuf_len(&encoder->ctx.dtable);
  ((void)(sizeof(((len) ? 1 : 0))), __c_stmt_expr({ if (len) { } else __assert_fail("len", __FILE__, 1444, __PRETTY_FUNCTION__); }));
  last_ent = *(nghttp3_qpack_entry * *)nghttp3_ringbuf_get(dtable, len - 1);
  if (min_ent == last_ent) {
    return 0;
  }
  return avail + min_ent->sum - last_ent->sum >= need;
}

c_fn static int qpack_encoder_can_index_nv(nghttp3_qpack_encoder * encoder, const nghttp3_nv * nv, uint64_t min_cnt) {
  return qpack_encoder_can_index(encoder, table_space(nv->namelen, nv->valuelen), min_cnt);
}

c_fn static int qpack_encoder_can_index_duplicate(nghttp3_qpack_encoder * encoder, uint64_t absidx, uint64_t min_cnt) {
  nghttp3_qpack_entry * ent = nghttp3_qpack_context_dtable_get(&encoder->ctx, absidx);
  return qpack_encoder_can_index(encoder, table_space(ent->nv.name->len, ent->nv.value->len), min_cnt);
}

c_fn static int qpack_context_check_draining(nghttp3_qpack_context * ctx, uint64_t absidx) {
  const size_t safe = ctx->max_dtable_capacity - nghttp3_min_unsigned_long_int((512), (ctx->max_dtable_capacity * 1 / 8));
  nghttp3_qpack_entry * ent = nghttp3_qpack_context_dtable_get(ctx, absidx);
  return ctx->dtable_sum - ent->sum > safe;
}

c_fn int nghttp3_qpack_encoder_encode_nv(nghttp3_qpack_encoder * encoder, uint64_t * pmax_cnt, uint64_t * pmin_cnt, nghttp3_buf * rbuf, nghttp3_buf * ebuf, const nghttp3_nv * nv, uint64_t base, int allow_blocking) {
  uint32_t hash = 0;
  int32_t token;
  nghttp3_qpack_indexing_mode indexing_mode;
  nghttp3_qpack_lookup_result sres = { -1, 0, -1 };
  nghttp3_qpack_lookup_result dres = { -1, 0, -1 };
  nghttp3_qpack_entry * new_ent = ((void *)0);
  int static_entry;
  int just_index = 0;
  int rv;
  token = qpack_lookup_token(nv->name, nv->namelen);
  static_entry = token != -1 && (size_t)token < ((sizeof((token_stable))) / (sizeof((*(token_stable)))));
  indexing_mode = qpack_encoder_decide_indexing_mode(encoder, nv, token);
  if (static_entry) {
    sres = nghttp3_qpack_lookup_stable(nv, token, indexing_mode);
    if (sres.index != -1 && sres.name_value_match) {
      return nghttp3_qpack_encoder_write_static_indexed(encoder, rbuf, (uint64_t)sres.index);
    }
  }
  if (static_entry) {
    hash = token_stable[token].hash;
  } else {
    switch (token) {
    case NGHTTP3_QPACK_TOKEN_HOST:
      hash = 2952701295U;
    break;
    case NGHTTP3_QPACK_TOKEN_TE:
      hash = 1011170994U;
    break;
    case NGHTTP3_QPACK_TOKEN__PROTOCOL:
      hash = 1128642621U;
    break;
    case NGHTTP3_QPACK_TOKEN_PRIORITY:
      hash = 2498028297U;
    break;
    default:
      hash = qpack_hash_name(nv);
    }
  }
  if (nghttp3_map_size(&encoder->streams) < encoder->ctx.max_concurrent_streams) {
    dres = nghttp3_qpack_encoder_lookup_dtable(encoder, nv, token, hash, indexing_mode, encoder->krcnt, allow_blocking);
    just_index = indexing_mode == NGHTTP3_QPACK_INDEXING_MODE_STORE && dres.pb_index == -1;
  }
  if (dres.index != -1 && dres.name_value_match) {
    if (allow_blocking && qpack_context_check_draining(&encoder->ctx, (uint64_t)dres.index) && qpack_encoder_can_index_duplicate(encoder, (uint64_t)dres.index, *pmin_cnt)) {
      rv = nghttp3_qpack_encoder_write_duplicate_insert(encoder, ebuf, (uint64_t)dres.index);
      if (rv != 0) {
        return rv;
      }
      rv = nghttp3_qpack_encoder_dtable_duplicate_add(encoder, (uint64_t)dres.index);
      if (rv != 0) {
        return rv;
      }
      new_ent = nghttp3_qpack_context_dtable_top(&encoder->ctx);
      dres.index = (int64_t)new_ent->absidx;
    }
    *pmax_cnt = nghttp3_max_unsigned_long_int((*pmax_cnt), ((uint64_t)(dres.index + 1)));
    *pmin_cnt = nghttp3_min_unsigned_long_int((*pmin_cnt), ((uint64_t)(dres.index + 1)));
    return nghttp3_qpack_encoder_write_dynamic_indexed(encoder, rbuf, (uint64_t)dres.index, base);
  }
  if (sres.index != -1) {
    if (just_index && qpack_encoder_can_index_nv(encoder, nv, *pmin_cnt)) {
      rv = nghttp3_qpack_encoder_write_static_insert(encoder, ebuf, (uint64_t)sres.index, nv);
      if (rv != 0) {
        return rv;
      }
      rv = nghttp3_qpack_encoder_dtable_static_add(encoder, (uint64_t)sres.index, nv, hash);
      if (rv != 0) {
        return rv;
      }
      if (allow_blocking) {
        new_ent = nghttp3_qpack_context_dtable_top(&encoder->ctx);
        *pmax_cnt = nghttp3_max_unsigned_long_int((*pmax_cnt), (new_ent->absidx + 1));
        *pmin_cnt = nghttp3_min_unsigned_long_int((*pmin_cnt), (new_ent->absidx + 1));
        return nghttp3_qpack_encoder_write_dynamic_indexed(encoder, rbuf, new_ent->absidx, base);
      }
    }
    return nghttp3_qpack_encoder_write_static_indexed_name(encoder, rbuf, (uint64_t)sres.index, nv, indexing_mode);
  }
  if (dres.index != -1) {
    if (just_index && qpack_encoder_can_index_nv(encoder, nv, allow_blocking ? *pmin_cnt : nghttp3_min_unsigned_long_int(((uint64_t)dres.index + 1), (*pmin_cnt)))) {
      rv = nghttp3_qpack_encoder_write_dynamic_insert(encoder, ebuf, (uint64_t)dres.index, nv);
      if (rv != 0) {
        return rv;
      }
      if (!allow_blocking) {
        *pmin_cnt = nghttp3_min_unsigned_long_int((*pmin_cnt), ((uint64_t)dres.index + 1));
      }
      rv = nghttp3_qpack_encoder_dtable_dynamic_add(encoder, (uint64_t)dres.index, nv, hash);
      if (rv != 0) {
        return rv;
      }
      if (allow_blocking) {
        new_ent = nghttp3_qpack_context_dtable_top(&encoder->ctx);
        *pmax_cnt = nghttp3_max_unsigned_long_int((*pmax_cnt), (new_ent->absidx + 1));
        *pmin_cnt = nghttp3_min_unsigned_long_int((*pmin_cnt), (new_ent->absidx + 1));
        return nghttp3_qpack_encoder_write_dynamic_indexed(encoder, rbuf, new_ent->absidx, base);
      }
    }
    *pmax_cnt = nghttp3_max_unsigned_long_int((*pmax_cnt), ((uint64_t)(dres.index + 1)));
    *pmin_cnt = nghttp3_min_unsigned_long_int((*pmin_cnt), ((uint64_t)(dres.index + 1)));
    return nghttp3_qpack_encoder_write_dynamic_indexed_name(encoder, rbuf, (uint64_t)dres.index, base, nv, indexing_mode);
  }
  if (just_index && qpack_encoder_can_index_nv(encoder, nv, *pmin_cnt)) {
    rv = nghttp3_qpack_encoder_dtable_literal_add(encoder, nv, token, hash);
    if (rv != 0) {
      return rv;
    }
    rv = nghttp3_qpack_encoder_write_literal_insert(encoder, ebuf, nv);
    if (rv != 0) {
      return rv;
    }
    if (allow_blocking) {
      new_ent = nghttp3_qpack_context_dtable_top(&encoder->ctx);
      *pmax_cnt = nghttp3_max_unsigned_long_int((*pmax_cnt), (new_ent->absidx + 1));
      *pmin_cnt = nghttp3_min_unsigned_long_int((*pmin_cnt), (new_ent->absidx + 1));
      return nghttp3_qpack_encoder_write_dynamic_indexed(encoder, rbuf, new_ent->absidx, base);
    }
  }
  return nghttp3_qpack_encoder_write_literal(encoder, rbuf, nv, indexing_mode);
}

c_fn nghttp3_qpack_lookup_result nghttp3_qpack_lookup_stable(const nghttp3_nv * nv, int32_t token, nghttp3_qpack_indexing_mode indexing_mode) {
  nghttp3_qpack_lookup_result res = { (int64_t)token_stable[token].absidx, 0, -1 };
  nghttp3_qpack_static_entry * ent;
  nghttp3_qpack_static_header * hdr;
  size_t i;
  ((void)(sizeof(((token >= 0) ? 1 : 0))), __c_stmt_expr({ if (token >= 0) { } else __assert_fail("token >= 0", __FILE__, 1681, __PRETTY_FUNCTION__); }));
  if (indexing_mode == NGHTTP3_QPACK_INDEXING_MODE_NEVER) {
    return res;
  }
  for (i = (size_t)token; i < ((sizeof((token_stable))) / (sizeof((*(token_stable))))) && token_stable[i].token == token; ++i) {
    ent = &token_stable[i];
    hdr = &stable[ent->absidx];
    if (hdr->value.len == nv->valuelen && memeq(hdr->value.base, nv->value, nv->valuelen)) {
      res.index = (int64_t)ent->absidx;
      res.name_value_match = 1;
      return res;
    }
  }
  return res;
}

c_fn nghttp3_qpack_lookup_result nghttp3_qpack_encoder_lookup_dtable(nghttp3_qpack_encoder * encoder, const nghttp3_nv * nv, int32_t token, uint32_t hash, nghttp3_qpack_indexing_mode indexing_mode, uint64_t krcnt, int allow_blocking) {
  nghttp3_qpack_lookup_result res = { -1, 0, -1 };
  int exact_match = 0;
  nghttp3_qpack_entry * match;
  nghttp3_qpack_entry * pb_match;
  encoder_qpack_map_find(encoder, &exact_match, &match, &pb_match, nv, token, hash, krcnt, allow_blocking, indexing_mode == NGHTTP3_QPACK_INDEXING_MODE_NEVER);
  if (match) {
    res.index = (int64_t)match->absidx;
    res.name_value_match = exact_match;
  }
  if (pb_match) {
    res.pb_index = (int64_t)pb_match->absidx;
  }
  return res;
}

c_fn int nghttp3_qpack_header_block_ref_new(nghttp3_qpack_header_block_ref * * pref, uint64_t max_cnt, uint64_t min_cnt, const nghttp3_mem * mem) {
  nghttp3_qpack_header_block_ref * ref = nghttp3_mem_malloc(mem, (sizeof(nghttp3_qpack_header_block_ref)));
  if (ref == ((void *)0)) {
    return -901;
  }
  ref->max_cnts_pe.index = (18446744073709551615UL);
  ref->min_cnts_pe.index = (18446744073709551615UL);
  ref->max_cnt = max_cnt;
  ref->min_cnt = min_cnt;
  *pref = ref;
  return 0;
}

c_fn void nghttp3_qpack_header_block_ref_del(nghttp3_qpack_header_block_ref * ref, const nghttp3_mem * mem) {
  nghttp3_mem_free(mem, ref);
}

c_fn static int ref_max_cnt_greater(const nghttp3_pq_entry * lhsx, const nghttp3_pq_entry * rhsx) {
  const nghttp3_qpack_header_block_ref * lhs = ((nghttp3_qpack_header_block_ref *)(void *)((char *)(lhsx) - __builtin_offsetof(nghttp3_qpack_header_block_ref, max_cnts_pe)));
  const nghttp3_qpack_header_block_ref * rhs = ((nghttp3_qpack_header_block_ref *)(void *)((char *)(rhsx) - __builtin_offsetof(nghttp3_qpack_header_block_ref, max_cnts_pe)));
  return lhs->max_cnt > rhs->max_cnt;
}

c_fn int nghttp3_qpack_stream_new(nghttp3_qpack_stream * * pstream, int64_t stream_id, const nghttp3_mem * mem) {
  nghttp3_qpack_stream * stream;
  stream = nghttp3_mem_malloc(mem, (sizeof(nghttp3_qpack_stream)));
  if (stream == ((void *)0)) {
    return -901;
  }
  nghttp3_ringbuf_init(&stream->refs, 0, (sizeof(nghttp3_qpack_header_block_ref *)), mem);
  nghttp3_pq_init(&stream->max_cnts, ref_max_cnt_greater, mem);
  stream->stream_id = stream_id;
  *pstream = stream;
  return 0;
}

c_fn void nghttp3_qpack_stream_del(nghttp3_qpack_stream * stream, const nghttp3_mem * mem) {
  nghttp3_qpack_header_block_ref * ref;
  size_t i;
  size_t len;
  if (stream == ((void *)0)) {
    return;
  }
  nghttp3_pq_free(&stream->max_cnts);
  len = nghttp3_ringbuf_len(&stream->refs);
  for (i = 0; i < len; ++i) {
    ref = *(nghttp3_qpack_header_block_ref * *)nghttp3_ringbuf_get(&stream->refs, i);
    nghttp3_qpack_header_block_ref_del(ref, mem);
  }
  nghttp3_ringbuf_free(&stream->refs);
  nghttp3_mem_free(mem, stream);
}

c_fn uint64_t nghttp3_qpack_stream_get_max_cnt(const nghttp3_qpack_stream * stream) {
  nghttp3_qpack_header_block_ref * ref;
  if (nghttp3_pq_empty(&stream->max_cnts)) {
    return 0;
  }
  ref = ((nghttp3_qpack_header_block_ref *)(void *)((char *)(nghttp3_pq_top(&stream->max_cnts)) - __builtin_offsetof(nghttp3_qpack_header_block_ref, max_cnts_pe)));
  return ref->max_cnt;
}

c_fn int nghttp3_qpack_stream_add_ref(nghttp3_qpack_stream * stream, nghttp3_qpack_header_block_ref * ref) {
  nghttp3_qpack_header_block_ref * * dest;
  int rv;
  if (nghttp3_ringbuf_full(&stream->refs)) {
    rv = nghttp3_ringbuf_reserve(&stream->refs, nghttp3_max_unsigned_long_int((4), (nghttp3_ringbuf_len(&stream->refs) * 2)));
    if (rv != 0) {
      return rv;
    }
  }
  rv = nghttp3_pq_push(&stream->max_cnts, &ref->max_cnts_pe);
  if (rv != 0) {
    return rv;
  }
  dest = nghttp3_ringbuf_push_back(&stream->refs);
  *dest = ref;
  return 0;
}

c_fn void nghttp3_qpack_stream_pop_ref(nghttp3_qpack_stream * stream) {
  nghttp3_qpack_header_block_ref * ref;
  ((void)(sizeof(((nghttp3_ringbuf_len(&stream->refs)) ? 1 : 0))), __c_stmt_expr({ if (nghttp3_ringbuf_len(&stream->refs)) { } else __assert_fail("nghttp3_ringbuf_len(&stream->refs)", __FILE__, 1845, __PRETTY_FUNCTION__); }));
  ref = *(nghttp3_qpack_header_block_ref * *)nghttp3_ringbuf_get(&stream->refs, 0);
  ((void)(sizeof(((ref->max_cnts_pe.index != (18446744073709551615UL)) ? 1 : 0))), __c_stmt_expr({ if (ref->max_cnts_pe.index != (18446744073709551615UL)) { } else __assert_fail("ref->max_cnts_pe.index != NGHTTP3_PQ_BAD_INDEX", __FILE__, 1850, __PRETTY_FUNCTION__); }));
  nghttp3_pq_remove(&stream->max_cnts, &ref->max_cnts_pe);
  nghttp3_ringbuf_pop_front(&stream->refs);
}

c_fn int nghttp3_qpack_encoder_write_static_indexed(const nghttp3_qpack_encoder * encoder, nghttp3_buf * rbuf, uint64_t absidx) {
  do {
  } while (0);
  return qpack_write_number(rbuf, 192U, absidx, 6, encoder->ctx.mem);
}

c_fn int nghttp3_qpack_encoder_write_dynamic_indexed(const nghttp3_qpack_encoder * encoder, nghttp3_buf * rbuf, uint64_t absidx, uint64_t base) {
  do {
  } while (0);
  if (absidx < base) {
    return qpack_write_number(rbuf, 128U, base - absidx - 1, 6, encoder->ctx.mem);
  }
  return qpack_write_number(rbuf, 16U, absidx - base, 4, encoder->ctx.mem);
}

c_fn static int qpack_encoder_write_indexed_name(const nghttp3_qpack_encoder * encoder, nghttp3_buf * buf, uint8_t fb, uint64_t nameidx, size_t prefix, const nghttp3_nv * nv) {
  int rv;
  size_t len = nghttp3_qpack_put_varint_len(nameidx, prefix);
  uint8_t * p;
  size_t hlen;
  int h = 0;
  hlen = nghttp3_qpack_huffman_encode_count(nv->value, nv->valuelen);
  if (hlen < nv->valuelen) {
    h = 1;
    len += nghttp3_qpack_put_varint_len(hlen, 7) + hlen;
  } else {
    len += nghttp3_qpack_put_varint_len(nv->valuelen, 7) + nv->valuelen;
  }
  rv = reserve_buf(buf, len, encoder->ctx.mem);
  if (rv != 0) {
    return rv;
  }
  p = buf->last;
  *p = fb;
  p = nghttp3_qpack_put_varint(p, nameidx, prefix);
  if (h) {
    *p = 128U;
    p = nghttp3_qpack_put_varint(p, hlen, 7);
    p = nghttp3_qpack_huffman_encode(p, nv->value, nv->valuelen);
  } else {
    *p = 0;
    p = nghttp3_qpack_put_varint(p, nv->valuelen, 7);
    if (nv->valuelen) {
      p = nghttp3_cpymem(p, nv->value, nv->valuelen);
    }
  }
  ((void)(sizeof((((size_t)(p - buf->last) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - buf->last) == len) { } else __assert_fail("(size_t)(p - buf->last) == len", __FILE__, 1931, __PRETTY_FUNCTION__); }));
  buf->last = p;
  return 0;
}

c_fn int nghttp3_qpack_encoder_write_static_indexed_name(const nghttp3_qpack_encoder * encoder, nghttp3_buf * rbuf, uint64_t absidx, const nghttp3_nv * nv, nghttp3_qpack_indexing_mode indexing_mode) {
  int never = indexing_mode == NGHTTP3_QPACK_INDEXING_MODE_NEVER;
  uint8_t fb = (uint8_t)(80U | (never ? 32U : 0U));
  do {
  } while (0);
  return qpack_encoder_write_indexed_name(encoder, rbuf, fb, absidx, 4, nv);
}

c_fn int nghttp3_qpack_encoder_write_dynamic_indexed_name(const nghttp3_qpack_encoder * encoder, nghttp3_buf * rbuf, uint64_t absidx, uint64_t base, const nghttp3_nv * nv, nghttp3_qpack_indexing_mode indexing_mode) {
  int never = indexing_mode == NGHTTP3_QPACK_INDEXING_MODE_NEVER;
  uint8_t fb;
  do {
  } while (0);
  if (absidx < base) {
    fb = (uint8_t)(64U | (never ? 32U : 0U));
    return qpack_encoder_write_indexed_name(encoder, rbuf, fb, base - absidx - 1, 4, nv);
  }
  fb = never ? 8U : 0U;
  return qpack_encoder_write_indexed_name(encoder, rbuf, fb, absidx - base, 3, nv);
}

c_fn static int qpack_encoder_write_literal(const nghttp3_qpack_encoder * encoder, nghttp3_buf * buf, uint8_t fb, size_t prefix, const nghttp3_nv * nv) {
  int rv;
  size_t len;
  uint8_t * p;
  size_t nhlen;
  size_t vhlen;
  int nh = 0;
  int vh = 0;
  nhlen = nghttp3_qpack_huffman_encode_count(nv->name, nv->namelen);
  if (nhlen < nv->namelen) {
    nh = 1;
    len = nghttp3_qpack_put_varint_len(nhlen, prefix) + nhlen;
  } else {
    len = nghttp3_qpack_put_varint_len(nv->namelen, prefix) + nv->namelen;
  }
  vhlen = nghttp3_qpack_huffman_encode_count(nv->value, nv->valuelen);
  if (vhlen < nv->valuelen) {
    vh = 1;
    len += nghttp3_qpack_put_varint_len(vhlen, 7) + vhlen;
  } else {
    len += nghttp3_qpack_put_varint_len(nv->valuelen, 7) + nv->valuelen;
  }
  rv = reserve_buf(buf, len, encoder->ctx.mem);
  if (rv != 0) {
    return rv;
  }
  p = buf->last;
  *p = fb;
  if (nh) {
    *p |= (uint8_t)(1 << prefix);
    p = nghttp3_qpack_put_varint(p, nhlen, prefix);
    p = nghttp3_qpack_huffman_encode(p, nv->name, nv->namelen);
  } else {
    p = nghttp3_qpack_put_varint(p, nv->namelen, prefix);
    if (nv->namelen) {
      p = nghttp3_cpymem(p, nv->name, nv->namelen);
    }
  }
  *p = 0;
  if (vh) {
    *p |= 128U;
    p = nghttp3_qpack_put_varint(p, vhlen, 7);
    p = nghttp3_qpack_huffman_encode(p, nv->value, nv->valuelen);
  } else {
    p = nghttp3_qpack_put_varint(p, nv->valuelen, 7);
    if (nv->valuelen) {
      p = nghttp3_cpymem(p, nv->value, nv->valuelen);
    }
  }
  ((void)(sizeof((((size_t)(p - buf->last) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - buf->last) == len) { } else __assert_fail("(size_t)(p - buf->last) == len", __FILE__, 2041, __PRETTY_FUNCTION__); }));
  buf->last = p;
  return 0;
}

c_fn int nghttp3_qpack_encoder_write_literal(const nghttp3_qpack_encoder * encoder, nghttp3_buf * rbuf, const nghttp3_nv * nv, nghttp3_qpack_indexing_mode indexing_mode) {
  int never = indexing_mode == NGHTTP3_QPACK_INDEXING_MODE_NEVER;
  uint8_t fb = (uint8_t)(32U | (never ? 16U : 0U));
  do {
  } while (0);
  return qpack_encoder_write_literal(encoder, rbuf, fb, 3, nv);
}

c_fn int nghttp3_qpack_encoder_write_static_insert(const nghttp3_qpack_encoder * encoder, nghttp3_buf * ebuf, uint64_t absidx, const nghttp3_nv * nv) {
  do {
  } while (0);
  return qpack_encoder_write_indexed_name(encoder, ebuf, 192U, absidx, 6, nv);
}

c_fn int nghttp3_qpack_encoder_write_dynamic_insert(const nghttp3_qpack_encoder * encoder, nghttp3_buf * ebuf, uint64_t absidx, const nghttp3_nv * nv) {
  do {
  } while (0);
  return qpack_encoder_write_indexed_name(encoder, ebuf, 128U, encoder->ctx.next_absidx - absidx - 1, 6, nv);
}

c_fn int nghttp3_qpack_encoder_write_duplicate_insert(const nghttp3_qpack_encoder * encoder, nghttp3_buf * ebuf, uint64_t absidx) {
  uint64_t idx = encoder->ctx.next_absidx - absidx - 1;
  size_t len = nghttp3_qpack_put_varint_len(idx, 5);
  uint8_t * p;
  int rv;
  do {
  } while (0);
  rv = reserve_buf(ebuf, len, encoder->ctx.mem);
  if (rv != 0) {
    return rv;
  }
  p = ebuf->last;
  *p = 0;
  p = nghttp3_qpack_put_varint(p, idx, 5);
  ((void)(sizeof((((size_t)(p - ebuf->last) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - ebuf->last) == len) { } else __assert_fail("(size_t)(p - ebuf->last) == len", __FILE__, 2097, __PRETTY_FUNCTION__); }));
  ebuf->last = p;
  return 0;
}

c_fn int nghttp3_qpack_encoder_write_literal_insert(const nghttp3_qpack_encoder * encoder, nghttp3_buf * ebuf, const nghttp3_nv * nv) {
  do {
  } while (0);
  return qpack_encoder_write_literal(encoder, ebuf, 64U, 5, nv);
}

c_fn int nghttp3_qpack_context_dtable_add(nghttp3_qpack_context * ctx, nghttp3_qpack_nv * qnv, nghttp3_qpack_map * dtable_map, uint32_t hash) {
  nghttp3_qpack_entry * new_ent;
  nghttp3_qpack_entry * * p;
  nghttp3_qpack_entry * ent;
  const nghttp3_mem * mem = ctx->mem;
  size_t space;
  size_t i;
  int rv;
  space = table_space(qnv->name->len, qnv->value->len);
  ((void)(sizeof(((space <= ctx->max_dtable_capacity) ? 1 : 0))), __c_stmt_expr({ if (space <= ctx->max_dtable_capacity) { } else __assert_fail("space <= ctx->max_dtable_capacity", __FILE__, 2123, __PRETTY_FUNCTION__); }));
  while (ctx->dtable_size + space > ctx->max_dtable_capacity) {
    i = nghttp3_ringbuf_len(&ctx->dtable);
    ((void)(sizeof(((i) ? 1 : 0))), __c_stmt_expr({ if (i) { } else __assert_fail("i", __FILE__, 2127, __PRETTY_FUNCTION__); }));
    ent = *(nghttp3_qpack_entry * *)nghttp3_ringbuf_get(&ctx->dtable, i - 1);
    ctx->dtable_size -= table_space(ent->nv.name->len, ent->nv.value->len);
    nghttp3_ringbuf_pop_back(&ctx->dtable);
    if (dtable_map) {
      qpack_map_remove(dtable_map, ent);
    }
    nghttp3_qpack_entry_free(ent);
    nghttp3_mem_free(mem, ent);
  }
  new_ent = nghttp3_mem_malloc(mem, (sizeof(nghttp3_qpack_entry)));
  if (new_ent == ((void *)0)) {
    return -901;
  }
  nghttp3_qpack_entry_init(new_ent, qnv, ctx->dtable_sum, ctx->next_absidx++, hash);
  if (nghttp3_ringbuf_full(&ctx->dtable)) {
    rv = nghttp3_ringbuf_reserve(&ctx->dtable, nghttp3_max_unsigned_long_int((128), (nghttp3_ringbuf_len(&ctx->dtable) * 2)));
    if (rv != 0) {
      goto fail;
    }
  }
  p = nghttp3_ringbuf_push_front(&ctx->dtable);
  *p = new_ent;
  if (dtable_map) {
    qpack_map_insert(dtable_map, new_ent);
  }
  ctx->dtable_size += space;
  ctx->dtable_sum += space;
  return 0;
  fail:
  nghttp3_qpack_entry_free(new_ent);
  nghttp3_mem_free(mem, new_ent);
  return rv;
}

c_fn int nghttp3_qpack_encoder_dtable_static_add(nghttp3_qpack_encoder * encoder, uint64_t absidx, const nghttp3_nv * nv, uint32_t hash) {
  const nghttp3_qpack_static_header * shd;
  nghttp3_qpack_nv qnv;
  const nghttp3_mem * mem = encoder->ctx.mem;
  int rv;
  rv = nghttp3_rcbuf_new2(&qnv.value, nv->value, nv->valuelen, mem);
  if (rv != 0) {
    return rv;
  }
  ((void)(sizeof(((((sizeof((stable))) / (sizeof((*(stable))))) > absidx) ? 1 : 0))), __c_stmt_expr({ if (((sizeof((stable))) / (sizeof((*(stable))))) > absidx) { } else __assert_fail("nghttp3_arraylen(stable) > absidx", __FILE__, 2190, __PRETTY_FUNCTION__); }));
  shd = &stable[absidx];
  qnv.name = (nghttp3_rcbuf *)&shd->name;
  qnv.token = shd->token;
  qnv.flags = 0U;
  rv = nghttp3_qpack_context_dtable_add(&encoder->ctx, &qnv, &encoder->dtable_map, hash);
  nghttp3_rcbuf_decref(qnv.value);
  return rv;
}

c_fn int nghttp3_qpack_encoder_dtable_dynamic_add(nghttp3_qpack_encoder * encoder, uint64_t absidx, const nghttp3_nv * nv, uint32_t hash) {
  nghttp3_qpack_nv qnv;
  nghttp3_qpack_entry * ent;
  const nghttp3_mem * mem = encoder->ctx.mem;
  int rv;
  rv = nghttp3_rcbuf_new2(&qnv.value, nv->value, nv->valuelen, mem);
  if (rv != 0) {
    return rv;
  }
  ent = nghttp3_qpack_context_dtable_get(&encoder->ctx, absidx);
  qnv.name = ent->nv.name;
  qnv.token = ent->nv.token;
  qnv.flags = 0U;
  nghttp3_rcbuf_incref(qnv.name);
  rv = nghttp3_qpack_context_dtable_add(&encoder->ctx, &qnv, &encoder->dtable_map, hash);
  nghttp3_rcbuf_decref(qnv.value);
  nghttp3_rcbuf_decref(qnv.name);
  return rv;
}

c_fn int nghttp3_qpack_encoder_dtable_duplicate_add(nghttp3_qpack_encoder * encoder, uint64_t absidx) {
  nghttp3_qpack_nv qnv;
  nghttp3_qpack_entry * ent;
  int rv;
  ent = nghttp3_qpack_context_dtable_get(&encoder->ctx, absidx);
  qnv = ent->nv;
  nghttp3_rcbuf_incref(qnv.name);
  nghttp3_rcbuf_incref(qnv.value);
  rv = nghttp3_qpack_context_dtable_add(&encoder->ctx, &qnv, &encoder->dtable_map, ent->hash);
  nghttp3_rcbuf_decref(qnv.name);
  nghttp3_rcbuf_decref(qnv.value);
  return rv;
}

c_fn int nghttp3_qpack_encoder_dtable_literal_add(nghttp3_qpack_encoder * encoder, const nghttp3_nv * nv, int32_t token, uint32_t hash) {
  nghttp3_qpack_nv qnv;
  const nghttp3_mem * mem = encoder->ctx.mem;
  int rv;
  rv = nghttp3_rcbuf_new2(&qnv.name, nv->name, nv->namelen, mem);
  if (rv != 0) {
    return rv;
  }
  rv = nghttp3_rcbuf_new2(&qnv.value, nv->value, nv->valuelen, mem);
  if (rv != 0) {
    nghttp3_rcbuf_decref(qnv.name);
    return rv;
  }
  qnv.token = token;
  qnv.flags = 0U;
  rv = nghttp3_qpack_context_dtable_add(&encoder->ctx, &qnv, &encoder->dtable_map, hash);
  nghttp3_rcbuf_decref(qnv.value);
  nghttp3_rcbuf_decref(qnv.name);
  return rv;
}

c_fn nghttp3_qpack_entry * nghttp3_qpack_context_dtable_get(nghttp3_qpack_context * ctx, uint64_t absidx) {
  size_t relidx;
  ((void)(sizeof(((ctx->next_absidx > absidx) ? 1 : 0))), __c_stmt_expr({ if (ctx->next_absidx > absidx) { } else __assert_fail("ctx->next_absidx > absidx", __FILE__, 2292, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((ctx->next_absidx - absidx - 1 < nghttp3_ringbuf_len(&ctx->dtable)) ? 1 : 0))), __c_stmt_expr({ if (ctx->next_absidx - absidx - 1 < nghttp3_ringbuf_len(&ctx->dtable)) { } else __assert_fail("ctx->next_absidx - absidx - 1 < nghttp3_ringbuf_len(&ctx->dtable)", __FILE__, 2293, __PRETTY_FUNCTION__); }));
  relidx = (size_t)(ctx->next_absidx - absidx - 1);
  return *(nghttp3_qpack_entry * *)nghttp3_ringbuf_get(&ctx->dtable, relidx);
}

c_fn nghttp3_qpack_entry * nghttp3_qpack_context_dtable_top(nghttp3_qpack_context * ctx) {
  ((void)(sizeof(((nghttp3_ringbuf_len(&ctx->dtable)) ? 1 : 0))), __c_stmt_expr({ if (nghttp3_ringbuf_len(&ctx->dtable)) { } else __assert_fail("nghttp3_ringbuf_len(&ctx->dtable)", __FILE__, 2302, __PRETTY_FUNCTION__); }));
  return *(nghttp3_qpack_entry * *)nghttp3_ringbuf_get(&ctx->dtable, 0);
}

c_fn void nghttp3_qpack_entry_init(nghttp3_qpack_entry * ent, nghttp3_qpack_nv * qnv, size_t sum, uint64_t absidx, uint32_t hash) {
  ent->nv = *qnv;
  ent->map_next = ((void *)0);
  ent->sum = sum;
  ent->absidx = absidx;
  ent->hash = hash;
  nghttp3_rcbuf_incref(ent->nv.name);
  nghttp3_rcbuf_incref(ent->nv.value);
}

c_fn void nghttp3_qpack_entry_free(nghttp3_qpack_entry * ent) {
  nghttp3_rcbuf_decref(ent->nv.value);
  nghttp3_rcbuf_decref(ent->nv.name);
}

c_fn int nghttp3_qpack_encoder_block_stream(nghttp3_qpack_encoder * encoder, nghttp3_qpack_stream * stream) {
  nghttp3_blocked_streams_key bsk = { ((nghttp3_qpack_header_block_ref *)(void *)((char *)(nghttp3_pq_top(&stream->max_cnts)) - __builtin_offsetof(nghttp3_qpack_header_block_ref, max_cnts_pe)))->max_cnt, (uint64_t)stream->stream_id };
  return nghttp3_ksl_insert(&encoder->blocked_streams, ((void *)0), &bsk, stream);
}

c_fn void nghttp3_qpack_encoder_unblock_stream(nghttp3_qpack_encoder * encoder, nghttp3_qpack_stream * stream) {
  nghttp3_blocked_streams_key bsk = { ((nghttp3_qpack_header_block_ref *)(void *)((char *)(nghttp3_pq_top(&stream->max_cnts)) - __builtin_offsetof(nghttp3_qpack_header_block_ref, max_cnts_pe)))->max_cnt, (uint64_t)stream->stream_id };
  nghttp3_ksl_it it;
  it = nghttp3_ksl_lower_bound(&encoder->blocked_streams, &bsk);
  ((void)(sizeof(((!nghttp3_ksl_it_end(&it)) ? 1 : 0))), __c_stmt_expr({ if (!nghttp3_ksl_it_end(&it)) { } else __assert_fail("!nghttp3_ksl_it_end(&it)", __FILE__, 2348, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((nghttp3_ksl_it_get(&it) == stream) ? 1 : 0))), __c_stmt_expr({ if (nghttp3_ksl_it_get(&it) == stream) { } else __assert_fail("nghttp3_ksl_it_get(&it) == stream", __FILE__, 2349, __PRETTY_FUNCTION__); }));
  nghttp3_ksl_remove_hint(&encoder->blocked_streams, ((void *)0), &it, &bsk);
}

c_fn void nghttp3_qpack_encoder_unblock(nghttp3_qpack_encoder * encoder, uint64_t max_cnt) {
  nghttp3_blocked_streams_key bsk = { max_cnt, 0 };
  nghttp3_ksl_it it;
  it = nghttp3_ksl_lower_bound(&encoder->blocked_streams, &bsk);
  for (; !nghttp3_ksl_it_end(&it); ) {
    bsk = *(nghttp3_blocked_streams_key *)nghttp3_ksl_it_key(&it);
    nghttp3_ksl_remove_hint(&encoder->blocked_streams, &it, &it, &bsk);
  }
}

c_fn int nghttp3_qpack_encoder_ack_header(nghttp3_qpack_encoder * encoder, int64_t stream_id) {
  nghttp3_qpack_stream * stream = nghttp3_qpack_encoder_find_stream(encoder, stream_id);
  const nghttp3_mem * mem = encoder->ctx.mem;
  nghttp3_qpack_header_block_ref * ref;
  if (stream == ((void *)0)) {
    return -403;
  }
  ((void)(sizeof(((nghttp3_ringbuf_len(&stream->refs)) ? 1 : 0))), __c_stmt_expr({ if (nghttp3_ringbuf_len(&stream->refs)) { } else __assert_fail("nghttp3_ringbuf_len(&stream->refs)", __FILE__, 2380, __PRETTY_FUNCTION__); }));
  ref = *(nghttp3_qpack_header_block_ref * *)nghttp3_ringbuf_get(&stream->refs, 0);
  do {
  } while (0);
  if (encoder->krcnt < ref->max_cnt) {
    encoder->krcnt = ref->max_cnt;
    nghttp3_qpack_encoder_unblock(encoder, ref->max_cnt);
  }
  nghttp3_qpack_stream_pop_ref(stream);
  ((void)(sizeof(((ref->min_cnts_pe.index != (18446744073709551615UL)) ? 1 : 0))), __c_stmt_expr({ if (ref->min_cnts_pe.index != (18446744073709551615UL)) { } else __assert_fail("ref->min_cnts_pe.index != NGHTTP3_PQ_BAD_INDEX", __FILE__, 2397, __PRETTY_FUNCTION__); }));
  nghttp3_pq_remove(&encoder->min_cnts, &ref->min_cnts_pe);
  nghttp3_qpack_header_block_ref_del(ref, mem);
  if (nghttp3_ringbuf_len(&stream->refs)) {
    return 0;
  }
  qpack_encoder_remove_stream(encoder, stream);
  nghttp3_qpack_stream_del(stream, mem);
  return 0;
}

c_fn int nghttp3_qpack_encoder_add_icnt(nghttp3_qpack_encoder * encoder, uint64_t n) {
  if (n == 0 || encoder->ctx.next_absidx - encoder->krcnt < n) {
    return -403;
  }
  encoder->krcnt += n;
  nghttp3_qpack_encoder_unblock(encoder, encoder->krcnt);
  return 0;
}

c_fn void nghttp3_qpack_encoder_ack_everything(nghttp3_qpack_encoder * encoder) {
  encoder->krcnt = encoder->ctx.next_absidx;
  nghttp3_ksl_clear(&encoder->blocked_streams);
  nghttp3_pq_clear(&encoder->min_cnts);
  nghttp3_map_each(&encoder->streams, map_stream_free, (void *)encoder->ctx.mem);
  nghttp3_map_clear(&encoder->streams);
}

c_fn void nghttp3_qpack_encoder_cancel_stream(nghttp3_qpack_encoder * encoder, int64_t stream_id) {
  nghttp3_qpack_stream * stream = nghttp3_qpack_encoder_find_stream(encoder, stream_id);
  const nghttp3_mem * mem = encoder->ctx.mem;
  if (stream == ((void *)0)) {
    return;
  }
  if (nghttp3_qpack_encoder_stream_is_blocked(encoder, stream)) {
    nghttp3_qpack_encoder_unblock_stream(encoder, stream);
  }
  qpack_encoder_remove_stream(encoder, stream);
  nghttp3_qpack_stream_del(stream, mem);
}

c_fn size_t nghttp3_qpack_encoder_get_num_blocked_streams(nghttp3_qpack_encoder * encoder) {
  return nghttp3_qpack_encoder_get_num_blocked_streams2(encoder);
}

c_fn void nghttp3_qpack_encoder_set_max_concurrent_streams(nghttp3_qpack_encoder * encoder, size_t max_concurrent_streams) {
  qpack_context_set_max_concurrent_streams(&encoder->ctx, max_concurrent_streams);
}

c_fn size_t nghttp3_qpack_encoder_get_num_blocked_streams2(const nghttp3_qpack_encoder * encoder) {
  return nghttp3_ksl_len(&encoder->blocked_streams);
}

c_fn int nghttp3_qpack_encoder_write_field_section_prefix(const nghttp3_qpack_encoder * encoder, nghttp3_buf * pbuf, uint64_t ricnt, uint64_t base) {
  size_t max_ents = encoder->decoder_max_dtable_capacity / 32;
  uint64_t encricnt = ricnt == 0 ? 0 : (ricnt % (2 * max_ents)) + 1;
  int sign = base < ricnt;
  uint64_t delta_base = sign ? ricnt - base - 1 : base - ricnt;
  size_t len = nghttp3_qpack_put_varint_len(encricnt, 8) + nghttp3_qpack_put_varint_len(delta_base, 7);
  uint8_t * p;
  int rv;
  do {
  } while (0);
  rv = reserve_buf(pbuf, len, encoder->ctx.mem);
  if (rv != 0) {
    return rv;
  }
  p = pbuf->last;
  p = nghttp3_qpack_put_varint(p, encricnt, 8);
  if (sign) {
    *p = 128U;
  } else {
    *p = 0;
  }
  p = nghttp3_qpack_put_varint(p, delta_base, 7);
  ((void)(sizeof((((size_t)(p - pbuf->last) == len) ? 1 : 0))), __c_stmt_expr({ if ((size_t)(p - pbuf->last) == len) { } else __assert_fail("(size_t)(p - pbuf->last) == len", __FILE__, 2501, __PRETTY_FUNCTION__); }));
  pbuf->last = p;
  return 0;
}

c_fn static nghttp3_ssize qpack_read_varint(int * fin, nghttp3_qpack_read_state * rstate, const uint8_t * begin, const uint8_t * end) {
  uint64_t k = (uint8_t)((1 << rstate->prefix) - 1);
  uint64_t n = rstate->left;
  uint64_t add;
  const uint8_t * p = begin;
  size_t shift = rstate->shift;
  rstate->shift = 0;
  *fin = 0;
  if (n == 0) {
    if (((*p) & k) != k) {
      rstate->left = (*p) & k;
      *fin = 1;
      return 1;
    }
    n = k;
    if (++p == end) {
      rstate->left = n;
      return (nghttp3_ssize)(p - begin);
    }
  }
  for (; p != end; ++p, shift += 7) {
    add = (*p) & 127U;
    if (shift > 62) {
      return -108;
    }
    if ((((1ULL << 62) - 1) >> shift) < add) {
      return -108;
    }
    add <<= shift;
    if (((1ULL << 62) - 1) - add < n) {
      return -108;
    }
    n += add;
    if (((*p) & (1 << 7)) == 0) {
      break;
    }
  }
  rstate->shift = shift;
  if (p == end) {
    rstate->left = n;
    return (nghttp3_ssize)(p - begin);
  }
  rstate->left = n;
  *fin = 1;
  return (nghttp3_ssize)(p + 1 - begin);
}

c_fn nghttp3_ssize nghttp3_qpack_encoder_read_decoder(nghttp3_qpack_encoder * encoder, const uint8_t * src, size_t srclen) {
  const uint8_t * p = src;
  const uint8_t * end;
  int rv;
  nghttp3_ssize nread;
  int rfin;
  if (encoder->ctx.bad) {
    return -108;
  }
  if (srclen == 0) {
    return 0;
  }
  encoder->uninterrupted_decoderlen += srclen;
  if (encoder->uninterrupted_decoderlen > (4 * 1024)) {
    return -403;
  }
  end = src + srclen;
  for (; p != end; ) {
    switch (encoder->state) {
    case NGHTTP3_QPACK_DS_STATE_OPCODE:
      switch ((*p) >> 6) {
      case 0U:
        do {
        } while (0);
      encoder->opcode = NGHTTP3_QPACK_DS_OPCODE_ICNT_INCREMENT;
      encoder->rstate.prefix = 6;
      break;
      case 1U:
        do {
        } while (0);
      encoder->opcode = NGHTTP3_QPACK_DS_OPCODE_STREAM_CANCEL;
      encoder->rstate.prefix = 6;
      break;
      default:
        do {
        } while (0);
      encoder->opcode = NGHTTP3_QPACK_DS_OPCODE_SECTION_ACK;
      encoder->rstate.prefix = 7;
      }
    encoder->state = NGHTTP3_QPACK_DS_STATE_READ_NUMBER;
    case NGHTTP3_QPACK_DS_STATE_READ_NUMBER:
      nread = qpack_read_varint(&rfin, &encoder->rstate, p, end);
    if (nread < 0) {
      ((void)(sizeof(((nread == -108) ? 1 : 0))), __c_stmt_expr({ if (nread == -108) { } else __assert_fail("nread == NGHTTP3_ERR_QPACK_FATAL", __FILE__, 2640, __PRETTY_FUNCTION__); }));
      rv = -403;
      goto fail;
    }
    p += nread;
    if (!rfin) {
      return p - src;
    }
    switch (encoder->opcode) {
    case NGHTTP3_QPACK_DS_OPCODE_ICNT_INCREMENT:
      rv = nghttp3_qpack_encoder_add_icnt(encoder, encoder->rstate.left);
    if (rv != 0) {
      goto fail;
    }
    break;
    case NGHTTP3_QPACK_DS_OPCODE_SECTION_ACK:
      rv = nghttp3_qpack_encoder_ack_header(encoder, (int64_t)encoder->rstate.left);
    if (rv != 0) {
      goto fail;
    }
    break;
    case NGHTTP3_QPACK_DS_OPCODE_STREAM_CANCEL:
      nghttp3_qpack_encoder_cancel_stream(encoder, (int64_t)encoder->rstate.left);
    break;
    default:
      nghttp3_unreachable_fail("nghttp3_qpack.c", 2670, __func__);
    }
    encoder->state = NGHTTP3_QPACK_DS_STATE_OPCODE;
    nghttp3_qpack_read_state_reset(&encoder->rstate);
    break;
    default:
      nghttp3_unreachable_fail("nghttp3_qpack.c", 2677, __func__);
    }
  }
  return p - src;
  fail:
  encoder->ctx.bad = 1;
  return rv;
}

c_fn size_t nghttp3_qpack_put_varint_len(uint64_t n, size_t prefix) {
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

c_fn uint8_t * nghttp3_qpack_put_varint(uint8_t * buf, uint64_t n, size_t prefix) {
  size_t k = (size_t)((1 << prefix) - 1);
  *buf = (uint8_t)(*buf & ~k);
  if (n < k) {
    *buf = (uint8_t)(*buf | n);
    return buf + 1;
  }
  *buf = (uint8_t)(*buf | k);
  ++buf;
  n -= k;
  for (; n >= 128; n >>= 7) {
    *buf++ = (uint8_t)(128U | (n & 127U));
  }
  *buf++ = (uint8_t)n;
  return buf;
}

c_fn void nghttp3_qpack_read_state_free(nghttp3_qpack_read_state * rstate) {
  nghttp3_rcbuf_decref(rstate->value);
  nghttp3_rcbuf_decref(rstate->name);
}

c_fn void nghttp3_qpack_read_state_reset(nghttp3_qpack_read_state * rstate) {
  rstate->name = ((void *)0);
  rstate->value = ((void *)0);
  nghttp3_buf_init(&rstate->namebuf);
  nghttp3_buf_init(&rstate->valuebuf);
  rstate->left = 0;
  rstate->prefix = 0;
  rstate->shift = 0;
  rstate->absidx = 0;
  rstate->never = 0;
  rstate->dynamic = 0;
  rstate->huffman_encoded = 0;
}

c_fn void nghttp3_qpack_decoder_init(nghttp3_qpack_decoder * decoder, size_t hard_max_dtable_capacity, size_t max_blocked_streams, const nghttp3_mem * mem) {
  qpack_context_init(&decoder->ctx, hard_max_dtable_capacity, max_blocked_streams, 0, mem);
  decoder->state = NGHTTP3_QPACK_ES_STATE_OPCODE;
  decoder->opcode = 0;
  decoder->written_icnt = 0;
  decoder->uninterrupted_encoderlen = 0;
  nghttp3_qpack_read_state_reset(&decoder->rstate);
  nghttp3_buf_init(&decoder->dbuf);
}

c_fn void nghttp3_qpack_decoder_free(nghttp3_qpack_decoder * decoder) {
  nghttp3_buf_free(&decoder->dbuf, decoder->ctx.mem);
  nghttp3_qpack_read_state_free(&decoder->rstate);
  qpack_context_free(&decoder->ctx);
}

c_fn static nghttp3_ssize qpack_read_huffman_string(nghttp3_qpack_read_state * rstate, nghttp3_buf * dest, const uint8_t * begin, const uint8_t * end) {
  nghttp3_ssize nwrite;
  size_t len = (size_t)(end - begin);
  int fin = 0;
  if (len >= rstate->left) {
    len = (size_t)rstate->left;
    fin = 1;
  }
  nwrite = nghttp3_qpack_huffman_decode(&rstate->huffman_ctx, dest->last, begin, len, fin);
  if (nwrite < 0) {
    return nwrite;
  }
  if (nghttp3_qpack_huffman_decode_failure_state(&rstate->huffman_ctx)) {
    return -108;
  }
  dest->last += nwrite;
  rstate->left -= len;
  return (nghttp3_ssize)len;
}

c_fn static nghttp3_ssize qpack_read_string(nghttp3_qpack_read_state * rstate, nghttp3_buf * dest, const uint8_t * begin, const uint8_t * end) {
  size_t len = (size_t)(end - begin);
  size_t n = (size_t)nghttp3_min_unsigned_long_int(((uint64_t)len), (rstate->left));
  dest->last = nghttp3_cpymem(dest->last, begin, n);
  rstate->left -= n;
  return (nghttp3_ssize)n;
}

c_fn static int qpack_decoder_validate_index(const nghttp3_qpack_decoder * decoder, const nghttp3_qpack_read_state * rstate) {
  if (rstate->dynamic) {
    return rstate->absidx < decoder->ctx.next_absidx && decoder->ctx.next_absidx - rstate->absidx - 1 < nghttp3_ringbuf_len(&decoder->ctx.dtable) ? 0 : -108;
  }
  return rstate->absidx < ((sizeof((stable))) / (sizeof((*(stable))))) ? 0 : -108;
}

c_fn static void qpack_read_state_check_huffman(nghttp3_qpack_read_state * rstate, const uint8_t b) {
  rstate->huffman_encoded = (b & (1 << rstate->prefix)) != 0;
}

c_fn static void qpack_read_state_terminate_name(nghttp3_qpack_read_state * rstate) {
  *rstate->namebuf.last = '\x00';
  rstate->name->len = nghttp3_buf_len(&rstate->namebuf);
}

c_fn static void qpack_read_state_terminate_value(nghttp3_qpack_read_state * rstate) {
  *rstate->valuebuf.last = '\x00';
  rstate->value->len = nghttp3_buf_len(&rstate->valuebuf);
}

c_fn nghttp3_ssize nghttp3_qpack_decoder_read_encoder(nghttp3_qpack_decoder * decoder, const uint8_t * src, size_t srclen) {
  const uint8_t * p = src;
  const uint8_t * end;
  int rv;
  int busy = 0;
  const nghttp3_mem * mem = decoder->ctx.mem;
  nghttp3_ssize nread;
  size_t huff_declen;
  int rfin;
  if (decoder->ctx.bad) {
    return -108;
  }
  if (srclen == 0) {
    return 0;
  }
  decoder->uninterrupted_encoderlen += srclen;
  if (decoder->uninterrupted_encoderlen > (128 * 1024)) {
    return -402;
  }
  end = src + srclen;
  for (; p != end || busy; ) {
    busy = 0;
    switch (decoder->state) {
    case NGHTTP3_QPACK_ES_STATE_OPCODE:
      switch ((*p) >> 5) {
      case 0U:
        do {
        } while (0);
      decoder->opcode = NGHTTP3_QPACK_ES_OPCODE_DUPLICATE;
      decoder->rstate.dynamic = 1;
      decoder->rstate.prefix = 5;
      decoder->state = NGHTTP3_QPACK_ES_STATE_READ_INDEX;
      break;
      case 1U:
        do {
        } while (0);
      decoder->opcode = NGHTTP3_QPACK_ES_OPCODE_SET_DTABLE_CAP;
      decoder->rstate.prefix = 5;
      decoder->state = NGHTTP3_QPACK_ES_STATE_READ_INDEX;
      break;
      case 2U:
      case 3U:
        do {
        } while (0);
      decoder->opcode = NGHTTP3_QPACK_ES_OPCODE_INSERT;
      decoder->rstate.dynamic = 0;
      decoder->rstate.prefix = 5;
      decoder->state = NGHTTP3_QPACK_ES_STATE_CHECK_NAME_HUFFMAN;
      break;
      default:
        do {
        } while (0);
      decoder->opcode = NGHTTP3_QPACK_ES_OPCODE_INSERT_INDEXED;
      decoder->rstate.dynamic = !((*p) & 64U);
      decoder->rstate.prefix = 6;
      decoder->state = NGHTTP3_QPACK_ES_STATE_READ_INDEX;
      }
    break;
    case NGHTTP3_QPACK_ES_STATE_READ_INDEX:
      nread = qpack_read_varint(&rfin, &decoder->rstate, p, end);
    if (nread < 0) {
      ((void)(sizeof(((-108 == nread) ? 1 : 0))), __c_stmt_expr({ if (-108 == nread) { } else __assert_fail("NGHTTP3_ERR_QPACK_FATAL == nread", __FILE__, 2925, __PRETTY_FUNCTION__); }));
      rv = -402;
      goto fail;
    }
    p += nread;
    if (!rfin) {
      return p - src;
    }
    if (decoder->opcode == NGHTTP3_QPACK_ES_OPCODE_SET_DTABLE_CAP) {
      do {
      } while (0);
      rv = nghttp3_qpack_decoder_set_max_dtable_capacity(decoder, (size_t)decoder->rstate.left);
      if (rv != 0) {
        rv = -402;
        goto fail;
      }
      decoder->state = NGHTTP3_QPACK_ES_STATE_OPCODE;
      nghttp3_qpack_read_state_reset(&decoder->rstate);
      break;
    }
    rv = nghttp3_qpack_decoder_rel2abs(decoder, &decoder->rstate);
    if (rv < 0) {
      goto fail;
    }
    switch (decoder->opcode) {
    case NGHTTP3_QPACK_ES_OPCODE_DUPLICATE:
      rv = nghttp3_qpack_decoder_dtable_duplicate_add(decoder);
    if (rv != 0) {
      goto fail;
    }
    decoder->state = NGHTTP3_QPACK_ES_STATE_OPCODE;
    nghttp3_qpack_read_state_reset(&decoder->rstate);
    break;
    case NGHTTP3_QPACK_ES_OPCODE_INSERT_INDEXED:
      decoder->rstate.prefix = 7;
    decoder->state = NGHTTP3_QPACK_ES_STATE_CHECK_VALUE_HUFFMAN;
    break;
    default:
      nghttp3_unreachable_fail("nghttp3_qpack.c", 2979, __func__);
    }
    break;
    case NGHTTP3_QPACK_ES_STATE_CHECK_NAME_HUFFMAN:
      qpack_read_state_check_huffman(&decoder->rstate, *p);
    decoder->state = NGHTTP3_QPACK_ES_STATE_READ_NAMELEN;
    decoder->rstate.left = 0;
    decoder->rstate.shift = 0;
    case NGHTTP3_QPACK_ES_STATE_READ_NAMELEN:
      nread = qpack_read_varint(&rfin, &decoder->rstate, p, end);
    if (nread < 0) {
      ((void)(sizeof(((-108 == nread) ? 1 : 0))), __c_stmt_expr({ if (-108 == nread) { } else __assert_fail("NGHTTP3_ERR_QPACK_FATAL == nread", __FILE__, 2992, __PRETTY_FUNCTION__); }));
      rv = -402;
      goto fail;
    }
    p += nread;
    if (!rfin) {
      return p - src;
    }
    if (decoder->rstate.left > 256) {
      rv = -109;
      goto fail;
    }
    if (decoder->rstate.huffman_encoded) {
      huff_declen = nghttp3_qpack_huffman_estimate_decode_length((size_t)decoder->rstate.left);
      if (huff_declen > 256) {
        rv = -109;
        goto fail;
      }
      decoder->state = NGHTTP3_QPACK_ES_STATE_READ_NAME_HUFFMAN;
      nghttp3_qpack_huffman_decode_context_init(&decoder->rstate.huffman_ctx);
      rv = nghttp3_rcbuf_new(&decoder->rstate.name, huff_declen + 1, mem);
    } else {
      decoder->state = NGHTTP3_QPACK_ES_STATE_READ_NAME;
      rv = nghttp3_rcbuf_new(&decoder->rstate.name, (size_t)decoder->rstate.left + 1, mem);
    }
    if (rv != 0) {
      goto fail;
    }
    nghttp3_buf_wrap_init(&decoder->rstate.namebuf, decoder->rstate.name->base, decoder->rstate.name->len);
    break;
    case NGHTTP3_QPACK_ES_STATE_READ_NAME_HUFFMAN:
      nread = qpack_read_huffman_string(&decoder->rstate, &decoder->rstate.namebuf, p, end);
    if (nread < 0) {
      ((void)(sizeof(((-108 == nread) ? 1 : 0))), __c_stmt_expr({ if (-108 == nread) { } else __assert_fail("NGHTTP3_ERR_QPACK_FATAL == nread", __FILE__, 3036, __PRETTY_FUNCTION__); }));
      rv = -402;
      goto fail;
    }
    p += nread;
    if (decoder->rstate.left) {
      return p - src;
    }
    qpack_read_state_terminate_name(&decoder->rstate);
    decoder->state = NGHTTP3_QPACK_ES_STATE_CHECK_VALUE_HUFFMAN;
    decoder->rstate.prefix = 7;
    break;
    case NGHTTP3_QPACK_ES_STATE_READ_NAME:
      nread = qpack_read_string(&decoder->rstate, &decoder->rstate.namebuf, p, end);
    if (nread < 0) {
      rv = (int)nread;
      goto fail;
    }
    p += nread;
    if (decoder->rstate.left) {
      return p - src;
    }
    qpack_read_state_terminate_name(&decoder->rstate);
    decoder->state = NGHTTP3_QPACK_ES_STATE_CHECK_VALUE_HUFFMAN;
    decoder->rstate.prefix = 7;
    break;
    case NGHTTP3_QPACK_ES_STATE_CHECK_VALUE_HUFFMAN:
      qpack_read_state_check_huffman(&decoder->rstate, *p);
    decoder->state = NGHTTP3_QPACK_ES_STATE_READ_VALUELEN;
    decoder->rstate.left = 0;
    decoder->rstate.shift = 0;
    case NGHTTP3_QPACK_ES_STATE_READ_VALUELEN:
      nread = qpack_read_varint(&rfin, &decoder->rstate, p, end);
    if (nread < 0) {
      ((void)(sizeof(((-108 == nread) ? 1 : 0))), __c_stmt_expr({ if (-108 == nread) { } else __assert_fail("NGHTTP3_ERR_QPACK_FATAL == nread", __FILE__, 3080, __PRETTY_FUNCTION__); }));
      rv = -402;
      goto fail;
    }
    p += nread;
    if (!rfin) {
      return p - src;
    }
    if (decoder->rstate.left > 65536) {
      rv = -109;
      goto fail;
    }
    if (decoder->rstate.huffman_encoded) {
      huff_declen = nghttp3_qpack_huffman_estimate_decode_length((size_t)decoder->rstate.left);
      if (huff_declen > 65536) {
        rv = -109;
        goto fail;
      }
      decoder->state = NGHTTP3_QPACK_ES_STATE_READ_VALUE_HUFFMAN;
      nghttp3_qpack_huffman_decode_context_init(&decoder->rstate.huffman_ctx);
      rv = nghttp3_rcbuf_new(&decoder->rstate.value, huff_declen + 1, mem);
    } else {
      decoder->state = NGHTTP3_QPACK_ES_STATE_READ_VALUE;
      rv = nghttp3_rcbuf_new(&decoder->rstate.value, (size_t)decoder->rstate.left + 1, mem);
    }
    if (rv != 0) {
      goto fail;
    }
    nghttp3_buf_wrap_init(&decoder->rstate.valuebuf, decoder->rstate.value->base, decoder->rstate.value->len);
    busy = 1;
    break;
    case NGHTTP3_QPACK_ES_STATE_READ_VALUE_HUFFMAN:
      nread = qpack_read_huffman_string(&decoder->rstate, &decoder->rstate.valuebuf, p, end);
    if (nread < 0) {
      ((void)(sizeof(((-108 == nread) ? 1 : 0))), __c_stmt_expr({ if (-108 == nread) { } else __assert_fail("NGHTTP3_ERR_QPACK_FATAL == nread", __FILE__, 3127, __PRETTY_FUNCTION__); }));
      rv = -402;
      goto fail;
    }
    p += nread;
    if (decoder->rstate.left) {
      return p - src;
    }
    qpack_read_state_terminate_value(&decoder->rstate);
    switch (decoder->opcode) {
    case NGHTTP3_QPACK_ES_OPCODE_INSERT_INDEXED:
      rv = nghttp3_qpack_decoder_dtable_indexed_add(decoder);
    break;
    case NGHTTP3_QPACK_ES_OPCODE_INSERT:
      rv = nghttp3_qpack_decoder_dtable_literal_add(decoder);
    break;
    default:
      nghttp3_unreachable_fail("nghttp3_qpack.c", 3148, __func__);
    }
    if (rv != 0) {
      goto fail;
    }
    decoder->state = NGHTTP3_QPACK_ES_STATE_OPCODE;
    nghttp3_qpack_read_state_reset(&decoder->rstate);
    break;
    case NGHTTP3_QPACK_ES_STATE_READ_VALUE:
      nread = qpack_read_string(&decoder->rstate, &decoder->rstate.valuebuf, p, end);
    if (nread < 0) {
      rv = (int)nread;
      goto fail;
    }
    p += nread;
    if (decoder->rstate.left) {
      return p - src;
    }
    qpack_read_state_terminate_value(&decoder->rstate);
    switch (decoder->opcode) {
    case NGHTTP3_QPACK_ES_OPCODE_INSERT_INDEXED:
      rv = nghttp3_qpack_decoder_dtable_indexed_add(decoder);
    break;
    case NGHTTP3_QPACK_ES_OPCODE_INSERT:
      rv = nghttp3_qpack_decoder_dtable_literal_add(decoder);
    break;
    default:
      nghttp3_unreachable_fail("nghttp3_qpack.c", 3181, __func__);
    }
    if (rv != 0) {
      goto fail;
    }
    decoder->state = NGHTTP3_QPACK_ES_STATE_OPCODE;
    nghttp3_qpack_read_state_reset(&decoder->rstate);
    break;
    }
  }
  return p - src;
  fail:
  decoder->ctx.bad = 1;
  return rv;
}

c_fn int nghttp3_qpack_decoder_set_max_dtable_capacity(nghttp3_qpack_decoder * decoder, size_t max_dtable_capacity) {
  nghttp3_qpack_entry * ent;
  size_t i;
  nghttp3_qpack_context * ctx = &decoder->ctx;
  const nghttp3_mem * mem = ctx->mem;
  if (max_dtable_capacity > decoder->ctx.hard_max_dtable_capacity) {
    return -101;
  }
  ctx->max_dtable_capacity = max_dtable_capacity;
  while (ctx->dtable_size > max_dtable_capacity) {
    i = nghttp3_ringbuf_len(&ctx->dtable);
    ((void)(sizeof(((i) ? 1 : 0))), __c_stmt_expr({ if (i) { } else __assert_fail("i", __FILE__, 3215, __PRETTY_FUNCTION__); }));
    ent = *(nghttp3_qpack_entry * *)nghttp3_ringbuf_get(&ctx->dtable, i - 1);
    ctx->dtable_size -= table_space(ent->nv.name->len, ent->nv.value->len);
    nghttp3_ringbuf_pop_back(&ctx->dtable);
    nghttp3_qpack_entry_free(ent);
    nghttp3_mem_free(mem, ent);
  }
  return 0;
}

c_fn int nghttp3_qpack_decoder_dtable_indexed_add(nghttp3_qpack_decoder * decoder) {
  do {
  } while (0);
  if (decoder->rstate.dynamic) {
    return nghttp3_qpack_decoder_dtable_dynamic_add(decoder);
  }
  return nghttp3_qpack_decoder_dtable_static_add(decoder);
}

c_fn int nghttp3_qpack_decoder_dtable_static_add(nghttp3_qpack_decoder * decoder) {
  nghttp3_qpack_nv qnv;
  int rv;
  const nghttp3_qpack_static_header * shd;
  shd = &stable[decoder->rstate.absidx];
  if (table_space(shd->name.len, decoder->rstate.value->len) > decoder->ctx.max_dtable_capacity) {
    return -402;
  }
  qnv.name = (nghttp3_rcbuf *)&shd->name;
  qnv.value = decoder->rstate.value;
  qnv.token = shd->token;
  qnv.flags = 0U;
  rv = nghttp3_qpack_context_dtable_add(&decoder->ctx, &qnv, ((void *)0), 0);
  nghttp3_rcbuf_decref(qnv.value);
  decoder->rstate.value = ((void *)0);
  return rv;
}

c_fn int nghttp3_qpack_decoder_dtable_dynamic_add(nghttp3_qpack_decoder * decoder) {
  nghttp3_qpack_nv qnv;
  int rv;
  nghttp3_qpack_entry * ent;
  if (qpack_decoder_validate_index(decoder, &decoder->rstate) != 0) {
    return -402;
  }
  ent = nghttp3_qpack_context_dtable_get(&decoder->ctx, decoder->rstate.absidx);
  if (table_space(ent->nv.name->len, decoder->rstate.value->len) > decoder->ctx.max_dtable_capacity) {
    return -402;
  }
  qnv.name = ent->nv.name;
  qnv.value = decoder->rstate.value;
  qnv.token = ent->nv.token;
  qnv.flags = 0U;
  nghttp3_rcbuf_incref(qnv.name);
  rv = nghttp3_qpack_context_dtable_add(&decoder->ctx, &qnv, ((void *)0), 0);
  nghttp3_rcbuf_decref(qnv.value);
  decoder->rstate.value = ((void *)0);
  nghttp3_rcbuf_decref(qnv.name);
  return rv;
}

c_fn int nghttp3_qpack_decoder_dtable_duplicate_add(nghttp3_qpack_decoder * decoder) {
  int rv;
  nghttp3_qpack_entry * ent;
  nghttp3_qpack_nv qnv;
  do {
  } while (0);
  ent = nghttp3_qpack_context_dtable_get(&decoder->ctx, decoder->rstate.absidx);
  if (table_space(ent->nv.name->len, ent->nv.value->len) > decoder->ctx.max_dtable_capacity) {
    return -402;
  }
  qnv = ent->nv;
  nghttp3_rcbuf_incref(qnv.name);
  nghttp3_rcbuf_incref(qnv.value);
  rv = nghttp3_qpack_context_dtable_add(&decoder->ctx, &qnv, ((void *)0), 0);
  nghttp3_rcbuf_decref(qnv.value);
  nghttp3_rcbuf_decref(qnv.name);
  return rv;
}

c_fn int nghttp3_qpack_decoder_dtable_literal_add(nghttp3_qpack_decoder * decoder) {
  nghttp3_qpack_nv qnv;
  int rv;
  do {
  } while (0);
  if (table_space(decoder->rstate.name->len, decoder->rstate.value->len) > decoder->ctx.max_dtable_capacity) {
    return -402;
  }
  qnv.name = decoder->rstate.name;
  qnv.value = decoder->rstate.value;
  qnv.token = qpack_lookup_token(qnv.name->base, qnv.name->len);
  qnv.flags = 0U;
  rv = nghttp3_qpack_context_dtable_add(&decoder->ctx, &qnv, ((void *)0), 0);
  nghttp3_rcbuf_decref(qnv.value);
  decoder->rstate.value = ((void *)0);
  nghttp3_rcbuf_decref(qnv.name);
  decoder->rstate.name = ((void *)0);
  return rv;
}

c_fn void nghttp3_qpack_decoder_set_max_concurrent_streams(nghttp3_qpack_decoder * decoder, size_t max_concurrent_streams) {
  qpack_context_set_max_concurrent_streams(&decoder->ctx, max_concurrent_streams);
}

c_fn void nghttp3_qpack_stream_context_init(nghttp3_qpack_stream_context * sctx, int64_t stream_id, const nghttp3_mem * mem) {
  nghttp3_qpack_read_state_reset(&sctx->rstate);
  sctx->mem = mem;
  sctx->rstate.prefix = 8;
  sctx->state = NGHTTP3_QPACK_RS_STATE_RICNT;
  sctx->opcode = 0;
  sctx->stream_id = stream_id;
  sctx->ricnt = 0;
  sctx->dbase_sign = 0;
  sctx->base = 0;
}

c_fn void nghttp3_qpack_stream_context_free(nghttp3_qpack_stream_context * sctx) {
  nghttp3_qpack_read_state_free(&sctx->rstate);
}

c_fn void nghttp3_qpack_stream_context_reset(nghttp3_qpack_stream_context * sctx) {
  nghttp3_qpack_stream_context_free(sctx);
  nghttp3_qpack_stream_context_init(sctx, sctx->stream_id, sctx->mem);
}

c_fn uint64_t nghttp3_qpack_stream_context_get_ricnt(nghttp3_qpack_stream_context * sctx) {
  return nghttp3_qpack_stream_context_get_ricnt2(sctx);
}

c_fn uint64_t nghttp3_qpack_stream_context_get_ricnt2(const nghttp3_qpack_stream_context * sctx) {
  return sctx->ricnt;
}

c_fn nghttp3_ssize nghttp3_qpack_decoder_read_request(nghttp3_qpack_decoder * decoder, nghttp3_qpack_stream_context * sctx, nghttp3_qpack_nv * nv, uint8_t * pflags, const uint8_t * src, size_t srclen, int fin) {
  const uint8_t * p;
  const uint8_t * end;
  int rv;
  int busy;
  nghttp3_ssize nread;
  int rfin;
  const nghttp3_mem * mem = decoder->ctx.mem;
  size_t huff_declen;
  if (decoder->ctx.bad) {
    return -108;
  }
  if (srclen == 0) {
    src = (const uint8_t *)"";
  }
  p = src;
  end = src + srclen;
  *pflags = 0U;
  busy = sctx->state == NGHTTP3_QPACK_RS_STATE_BLOCKED;
  for (; p != end || busy; ) {
    busy = 0;
    switch (sctx->state) {
    case NGHTTP3_QPACK_RS_STATE_RICNT:
      nread = qpack_read_varint(&rfin, &sctx->rstate, p, end);
    if (nread < 0) {
      ((void)(sizeof(((-108 == nread) ? 1 : 0))), __c_stmt_expr({ if (-108 == nread) { } else __assert_fail("NGHTTP3_ERR_QPACK_FATAL == nread", __FILE__, 3430, __PRETTY_FUNCTION__); }));
      rv = -401;
      goto fail;
    }
    p += nread;
    if (!rfin) {
      goto almost_ok;
    }
    rv = nghttp3_qpack_decoder_reconstruct_ricnt(decoder, &sctx->ricnt, sctx->rstate.left);
    if (rv != 0) {
      goto fail;
    }
    sctx->state = NGHTTP3_QPACK_RS_STATE_DBASE_SIGN;
    break;
    case NGHTTP3_QPACK_RS_STATE_DBASE_SIGN:
      if ((*p) & 128U) {
        sctx->dbase_sign = 1;
      }
    sctx->state = NGHTTP3_QPACK_RS_STATE_DBASE;
    sctx->rstate.left = 0;
    sctx->rstate.prefix = 7;
    sctx->rstate.shift = 0;
    case NGHTTP3_QPACK_RS_STATE_DBASE:
      nread = qpack_read_varint(&rfin, &sctx->rstate, p, end);
    if (nread < 0) {
      ((void)(sizeof(((-108 == nread) ? 1 : 0))), __c_stmt_expr({ if (-108 == nread) { } else __assert_fail("NGHTTP3_ERR_QPACK_FATAL == nread", __FILE__, 3461, __PRETTY_FUNCTION__); }));
      rv = -401;
      goto fail;
    }
    p += nread;
    if (!rfin) {
      goto almost_ok;
    }
    if (sctx->dbase_sign) {
      if (sctx->ricnt <= sctx->rstate.left) {
        rv = -401;
        goto fail;
      }
      sctx->base = sctx->ricnt - sctx->rstate.left - 1;
    } else {
      sctx->base = sctx->ricnt + sctx->rstate.left;
    }
    do {
    } while (0);
    if (sctx->ricnt > decoder->ctx.next_absidx) {
      do {
      } while (0);
      sctx->state = NGHTTP3_QPACK_RS_STATE_BLOCKED;
      *pflags |= 4U;
      return p - src;
    }
    sctx->state = NGHTTP3_QPACK_RS_STATE_OPCODE;
    sctx->rstate.left = 0;
    sctx->rstate.shift = 0;
    break;
    case NGHTTP3_QPACK_RS_STATE_OPCODE:
      ((void)(sizeof(((sctx->rstate.left == 0) ? 1 : 0))), __c_stmt_expr({ if (sctx->rstate.left == 0) { } else __assert_fail("sctx->rstate.left == 0", __FILE__, 3498, __PRETTY_FUNCTION__); }));
    ((void)(sizeof(((sctx->rstate.shift == 0) ? 1 : 0))), __c_stmt_expr({ if (sctx->rstate.shift == 0) { } else __assert_fail("sctx->rstate.shift == 0", __FILE__, 3499, __PRETTY_FUNCTION__); }));
    switch ((*p) >> 4) {
    case 0U:
      do {
      } while (0);
    sctx->opcode = NGHTTP3_QPACK_RS_OPCODE_INDEXED_NAME_PB;
    sctx->rstate.never = (*p) & 8U;
    sctx->rstate.dynamic = 1;
    sctx->rstate.prefix = 3;
    sctx->state = NGHTTP3_QPACK_RS_STATE_READ_INDEX;
    break;
    case 1U:
      do {
      } while (0);
    sctx->opcode = NGHTTP3_QPACK_RS_OPCODE_INDEXED_PB;
    sctx->rstate.dynamic = 1;
    sctx->rstate.prefix = 4;
    sctx->state = NGHTTP3_QPACK_RS_STATE_READ_INDEX;
    break;
    case 2U:
    case 3U:
      do {
      } while (0);
    sctx->opcode = NGHTTP3_QPACK_RS_OPCODE_LITERAL;
    sctx->rstate.never = (*p) & 16U;
    sctx->rstate.dynamic = 0;
    sctx->rstate.prefix = 3;
    sctx->state = NGHTTP3_QPACK_RS_STATE_CHECK_NAME_HUFFMAN;
    break;
    case 4U:
    case 5U:
    case 6U:
    case 7U:
      do {
      } while (0);
    sctx->opcode = NGHTTP3_QPACK_RS_OPCODE_INDEXED_NAME;
    sctx->rstate.never = (*p) & 32U;
    sctx->rstate.dynamic = !((*p) & 16U);
    sctx->rstate.prefix = 4;
    sctx->state = NGHTTP3_QPACK_RS_STATE_READ_INDEX;
    break;
    default:
      do {
      } while (0);
    sctx->opcode = NGHTTP3_QPACK_RS_OPCODE_INDEXED;
    sctx->rstate.dynamic = !((*p) & 64U);
    sctx->rstate.prefix = 6;
    sctx->state = NGHTTP3_QPACK_RS_STATE_READ_INDEX;
    }
    break;
    case NGHTTP3_QPACK_RS_STATE_READ_INDEX:
      nread = qpack_read_varint(&rfin, &sctx->rstate, p, end);
    if (nread < 0) {
      ((void)(sizeof(((-108 == nread) ? 1 : 0))), __c_stmt_expr({ if (-108 == nread) { } else __assert_fail("NGHTTP3_ERR_QPACK_FATAL == nread", __FILE__, 3551, __PRETTY_FUNCTION__); }));
      rv = -401;
      goto fail;
    }
    p += nread;
    if (!rfin) {
      goto almost_ok;
    }
    switch (sctx->opcode) {
    case NGHTTP3_QPACK_RS_OPCODE_INDEXED:
      rv = nghttp3_qpack_decoder_brel2abs(decoder, sctx);
    if (rv != 0) {
      goto fail;
    }
    nghttp3_qpack_decoder_emit_indexed(decoder, sctx, nv);
    *pflags |= 1U;
    sctx->state = NGHTTP3_QPACK_RS_STATE_OPCODE;
    nghttp3_qpack_read_state_reset(&sctx->rstate);
    return p - src;
    case NGHTTP3_QPACK_RS_OPCODE_INDEXED_PB:
      rv = nghttp3_qpack_decoder_pbrel2abs(decoder, sctx);
    if (rv != 0) {
      goto fail;
    }
    nghttp3_qpack_decoder_emit_indexed(decoder, sctx, nv);
    *pflags |= 1U;
    sctx->state = NGHTTP3_QPACK_RS_STATE_OPCODE;
    nghttp3_qpack_read_state_reset(&sctx->rstate);
    return p - src;
    case NGHTTP3_QPACK_RS_OPCODE_INDEXED_NAME:
      rv = nghttp3_qpack_decoder_brel2abs(decoder, sctx);
    if (rv != 0) {
      goto fail;
    }
    sctx->rstate.prefix = 7;
    sctx->state = NGHTTP3_QPACK_RS_STATE_CHECK_VALUE_HUFFMAN;
    break;
    case NGHTTP3_QPACK_RS_OPCODE_INDEXED_NAME_PB:
      rv = nghttp3_qpack_decoder_pbrel2abs(decoder, sctx);
    if (rv != 0) {
      goto fail;
    }
    sctx->rstate.prefix = 7;
    sctx->state = NGHTTP3_QPACK_RS_STATE_CHECK_VALUE_HUFFMAN;
    break;
    default:
      nghttp3_unreachable_fail("nghttp3_qpack.c", 3604, __func__);
    }
    break;
    case NGHTTP3_QPACK_RS_STATE_CHECK_NAME_HUFFMAN:
      qpack_read_state_check_huffman(&sctx->rstate, *p);
    sctx->state = NGHTTP3_QPACK_RS_STATE_READ_NAMELEN;
    sctx->rstate.left = 0;
    sctx->rstate.shift = 0;
    case NGHTTP3_QPACK_RS_STATE_READ_NAMELEN:
      nread = qpack_read_varint(&rfin, &sctx->rstate, p, end);
    if (nread < 0) {
      ((void)(sizeof(((-108 == nread) ? 1 : 0))), __c_stmt_expr({ if (-108 == nread) { } else __assert_fail("NGHTTP3_ERR_QPACK_FATAL == nread", __FILE__, 3616, __PRETTY_FUNCTION__); }));
      rv = -401;
      goto fail;
    }
    p += nread;
    if (!rfin) {
      goto almost_ok;
    }
    if (sctx->rstate.left > 256) {
      rv = -109;
      goto fail;
    }
    if (sctx->rstate.huffman_encoded) {
      huff_declen = nghttp3_qpack_huffman_estimate_decode_length((size_t)sctx->rstate.left);
      if (huff_declen > 256) {
        rv = -109;
        goto fail;
      }
      sctx->state = NGHTTP3_QPACK_RS_STATE_READ_NAME_HUFFMAN;
      nghttp3_qpack_huffman_decode_context_init(&sctx->rstate.huffman_ctx);
      rv = nghttp3_rcbuf_new(&sctx->rstate.name, huff_declen + 1, mem);
    } else {
      sctx->state = NGHTTP3_QPACK_RS_STATE_READ_NAME;
      rv = nghttp3_rcbuf_new(&sctx->rstate.name, (size_t)sctx->rstate.left + 1, mem);
    }
    if (rv != 0) {
      goto fail;
    }
    nghttp3_buf_wrap_init(&sctx->rstate.namebuf, sctx->rstate.name->base, sctx->rstate.name->len);
    break;
    case NGHTTP3_QPACK_RS_STATE_READ_NAME_HUFFMAN:
      nread = qpack_read_huffman_string(&sctx->rstate, &sctx->rstate.namebuf, p, end);
    if (nread < 0) {
      ((void)(sizeof(((-108 == nread) ? 1 : 0))), __c_stmt_expr({ if (-108 == nread) { } else __assert_fail("NGHTTP3_ERR_QPACK_FATAL == nread", __FILE__, 3659, __PRETTY_FUNCTION__); }));
      rv = -401;
      goto fail;
    }
    p += nread;
    if (sctx->rstate.left) {
      goto almost_ok;
    }
    qpack_read_state_terminate_name(&sctx->rstate);
    sctx->state = NGHTTP3_QPACK_RS_STATE_CHECK_VALUE_HUFFMAN;
    sctx->rstate.prefix = 7;
    break;
    case NGHTTP3_QPACK_RS_STATE_READ_NAME:
      nread = qpack_read_string(&sctx->rstate, &sctx->rstate.namebuf, p, end);
    if (nread < 0) {
      rv = (int)nread;
      goto fail;
    }
    p += nread;
    if (sctx->rstate.left) {
      goto almost_ok;
    }
    qpack_read_state_terminate_name(&sctx->rstate);
    sctx->state = NGHTTP3_QPACK_RS_STATE_CHECK_VALUE_HUFFMAN;
    sctx->rstate.prefix = 7;
    break;
    case NGHTTP3_QPACK_RS_STATE_CHECK_VALUE_HUFFMAN:
      qpack_read_state_check_huffman(&sctx->rstate, *p);
    sctx->state = NGHTTP3_QPACK_RS_STATE_READ_VALUELEN;
    sctx->rstate.left = 0;
    sctx->rstate.shift = 0;
    case NGHTTP3_QPACK_RS_STATE_READ_VALUELEN:
      nread = qpack_read_varint(&rfin, &sctx->rstate, p, end);
    if (nread < 0) {
      ((void)(sizeof(((-108 == nread) ? 1 : 0))), __c_stmt_expr({ if (-108 == nread) { } else __assert_fail("NGHTTP3_ERR_QPACK_FATAL == nread", __FILE__, 3702, __PRETTY_FUNCTION__); }));
      rv = -401;
      goto fail;
    }
    p += nread;
    if (!rfin) {
      goto almost_ok;
    }
    if (sctx->rstate.left > 65536) {
      rv = -109;
      goto fail;
    }
    if (sctx->rstate.huffman_encoded) {
      huff_declen = nghttp3_qpack_huffman_estimate_decode_length((size_t)sctx->rstate.left);
      if (huff_declen > 65536) {
        rv = -109;
        goto fail;
      }
      sctx->state = NGHTTP3_QPACK_RS_STATE_READ_VALUE_HUFFMAN;
      nghttp3_qpack_huffman_decode_context_init(&sctx->rstate.huffman_ctx);
      rv = nghttp3_rcbuf_new(&sctx->rstate.value, huff_declen + 1, mem);
    } else {
      sctx->state = NGHTTP3_QPACK_RS_STATE_READ_VALUE;
      rv = nghttp3_rcbuf_new(&sctx->rstate.value, (size_t)sctx->rstate.left + 1, mem);
    }
    if (rv != 0) {
      goto fail;
    }
    nghttp3_buf_wrap_init(&sctx->rstate.valuebuf, sctx->rstate.value->base, sctx->rstate.value->len);
    busy = 1;
    break;
    case NGHTTP3_QPACK_RS_STATE_READ_VALUE_HUFFMAN:
      nread = qpack_read_huffman_string(&sctx->rstate, &sctx->rstate.valuebuf, p, end);
    if (nread < 0) {
      ((void)(sizeof(((-108 == nread) ? 1 : 0))), __c_stmt_expr({ if (-108 == nread) { } else __assert_fail("NGHTTP3_ERR_QPACK_FATAL == nread", __FILE__, 3748, __PRETTY_FUNCTION__); }));
      rv = -401;
      goto fail;
    }
    p += nread;
    if (sctx->rstate.left) {
      goto almost_ok;
    }
    qpack_read_state_terminate_value(&sctx->rstate);
    switch (sctx->opcode) {
    case NGHTTP3_QPACK_RS_OPCODE_INDEXED_NAME:
    case NGHTTP3_QPACK_RS_OPCODE_INDEXED_NAME_PB:
      rv = nghttp3_qpack_decoder_emit_indexed_name(decoder, sctx, nv);
    if (rv != 0) {
      goto fail;
    }
    break;
    case NGHTTP3_QPACK_RS_OPCODE_LITERAL:
      nghttp3_qpack_decoder_emit_literal(decoder, sctx, nv);
    break;
    default:
      nghttp3_unreachable_fail("nghttp3_qpack.c", 3774, __func__);
    }
    *pflags |= 1U;
    sctx->state = NGHTTP3_QPACK_RS_STATE_OPCODE;
    nghttp3_qpack_read_state_reset(&sctx->rstate);
    return p - src;
    case NGHTTP3_QPACK_RS_STATE_READ_VALUE:
      nread = qpack_read_string(&sctx->rstate, &sctx->rstate.valuebuf, p, end);
    if (nread < 0) {
      rv = (int)nread;
      goto fail;
    }
    p += nread;
    if (sctx->rstate.left) {
      goto almost_ok;
    }
    qpack_read_state_terminate_value(&sctx->rstate);
    switch (sctx->opcode) {
    case NGHTTP3_QPACK_RS_OPCODE_INDEXED_NAME:
    case NGHTTP3_QPACK_RS_OPCODE_INDEXED_NAME_PB:
      rv = nghttp3_qpack_decoder_emit_indexed_name(decoder, sctx, nv);
    if (rv != 0) {
      goto fail;
    }
    break;
    case NGHTTP3_QPACK_RS_OPCODE_LITERAL:
      nghttp3_qpack_decoder_emit_literal(decoder, sctx, nv);
    break;
    default:
      nghttp3_unreachable_fail("nghttp3_qpack.c", 3811, __func__);
    }
    *pflags |= 1U;
    sctx->state = NGHTTP3_QPACK_RS_STATE_OPCODE;
    nghttp3_qpack_read_state_reset(&sctx->rstate);
    return p - src;
    case NGHTTP3_QPACK_RS_STATE_BLOCKED:
      if (sctx->ricnt > decoder->ctx.next_absidx) {
        do {
        } while (0);
        *pflags |= 4U;
        return p - src;
      }
    sctx->state = NGHTTP3_QPACK_RS_STATE_OPCODE;
    nghttp3_qpack_read_state_reset(&sctx->rstate);
    break;
    }
  }
  almost_ok:
  if (fin) {
    if (sctx->state != NGHTTP3_QPACK_RS_STATE_OPCODE) {
      rv = -401;
      goto fail;
    }
    *pflags |= 2U;
    if (sctx->ricnt) {
      rv = nghttp3_qpack_decoder_write_section_ack(decoder, sctx);
      if (rv != 0) {
        goto fail;
      }
    }
    decoder->uninterrupted_encoderlen = 0;
  }
  return p - src;
  fail:
  decoder->ctx.bad = 1;
  return rv;
}

c_fn static int qpack_decoder_dbuf_overflow(const nghttp3_qpack_decoder * decoder) {
  size_t limit = nghttp3_max_unsigned_long_int((decoder->ctx.max_concurrent_streams), (100));
  return nghttp3_buf_len(&decoder->dbuf) > limit * 2 * 10;
}

c_fn int nghttp3_qpack_decoder_write_section_ack(nghttp3_qpack_decoder * decoder, const nghttp3_qpack_stream_context * sctx) {
  nghttp3_buf * dbuf = &decoder->dbuf;
  uint8_t * p;
  int rv;
  if (qpack_decoder_dbuf_overflow(decoder)) {
    return -108;
  }
  rv = reserve_buf(dbuf, nghttp3_qpack_put_varint_len((uint64_t)sctx->stream_id, 7), decoder->ctx.mem);
  if (rv != 0) {
    return rv;
  }
  p = dbuf->last;
  *p = 128U;
  dbuf->last = nghttp3_qpack_put_varint(p, (uint64_t)sctx->stream_id, 7);
  if (decoder->written_icnt < sctx->ricnt) {
    decoder->written_icnt = sctx->ricnt;
  }
  return 0;
}

c_fn size_t nghttp3_qpack_decoder_get_decoder_streamlen(nghttp3_qpack_decoder * decoder) {
  return nghttp3_qpack_decoder_get_decoder_streamlen2(decoder);
}

c_fn size_t nghttp3_qpack_decoder_get_decoder_streamlen2(const nghttp3_qpack_decoder * decoder) {
  uint64_t n;
  size_t len = 0;
  if (decoder->written_icnt < decoder->ctx.next_absidx) {
    n = decoder->ctx.next_absidx - decoder->written_icnt;
    len = nghttp3_qpack_put_varint_len(n, 6);
  }
  return nghttp3_buf_len(&decoder->dbuf) + len;
}

c_fn void nghttp3_qpack_decoder_write_decoder(nghttp3_qpack_decoder * decoder, nghttp3_buf * dbuf) {
  uint8_t * p;
  uint64_t n = 0;
  size_t len = 0;
  (void)len;
  if (decoder->written_icnt < decoder->ctx.next_absidx) {
    n = decoder->ctx.next_absidx - decoder->written_icnt;
    len = nghttp3_qpack_put_varint_len(n, 6);
  }
  ((void)(sizeof(((nghttp3_buf_left(dbuf) >= nghttp3_buf_len(&decoder->dbuf) + len) ? 1 : 0))), __c_stmt_expr({ if (nghttp3_buf_left(dbuf) >= nghttp3_buf_len(&decoder->dbuf) + len) { } else __assert_fail("nghttp3_buf_left(dbuf) >= nghttp3_buf_len(&decoder->dbuf) + len", __FILE__, 3922, __PRETTY_FUNCTION__); }));
  if (nghttp3_buf_len(&decoder->dbuf)) {
    dbuf->last = nghttp3_cpymem(dbuf->last, decoder->dbuf.pos, nghttp3_buf_len(&decoder->dbuf));
  }
  if (n) {
    p = dbuf->last;
    *p = 0;
    dbuf->last = nghttp3_qpack_put_varint(p, n, 6);
    decoder->written_icnt = decoder->ctx.next_absidx;
  }
  nghttp3_buf_reset(&decoder->dbuf);
}

c_fn int nghttp3_qpack_decoder_cancel_stream(nghttp3_qpack_decoder * decoder, int64_t stream_id) {
  uint8_t * p;
  int rv;
  ((void)(sizeof(((stream_id >= 0) ? 1 : 0))), __c_stmt_expr({ if (stream_id >= 0) { } else __assert_fail("stream_id >= 0", __FILE__, 3945, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((stream_id <= (int64_t)((1ULL << 62) - 1)) ? 1 : 0))), __c_stmt_expr({ if (stream_id <= (int64_t)((1ULL << 62) - 1)) { } else __assert_fail("stream_id <= (int64_t)NGHTTP3_MAX_VARINT", __FILE__, 3946, __PRETTY_FUNCTION__); }));
  if (qpack_decoder_dbuf_overflow(decoder)) {
    return -108;
  }
  rv = reserve_buf(&decoder->dbuf, nghttp3_qpack_put_varint_len((uint64_t)stream_id, 6), decoder->ctx.mem);
  if (rv != 0) {
    return rv;
  }
  p = decoder->dbuf.last;
  *p = 64U;
  decoder->dbuf.last = nghttp3_qpack_put_varint(p, (uint64_t)stream_id, 6);
  return 0;
}

c_fn int nghttp3_qpack_decoder_reconstruct_ricnt(const nghttp3_qpack_decoder * decoder, uint64_t * dest, uint64_t encricnt) {
  uint64_t max_ents;
  uint64_t full;
  uint64_t max;
  uint64_t max_wrapped;
  uint64_t ricnt;
  if (encricnt == 0) {
    *dest = 0;
    return 0;
  }
  max_ents = decoder->ctx.hard_max_dtable_capacity / 32;
  full = 2 * max_ents;
  if (encricnt > full) {
    return -401;
  }
  max = decoder->ctx.next_absidx + max_ents;
  max_wrapped = max / full * full;
  ricnt = max_wrapped + encricnt - 1;
  if (ricnt > max) {
    if (ricnt <= full) {
      return -401;
    }
    ricnt -= full;
  }
  if (ricnt == 0) {
    return -401;
  }
  *dest = ricnt;
  return 0;
}

c_fn int nghttp3_qpack_decoder_rel2abs(const nghttp3_qpack_decoder * decoder, nghttp3_qpack_read_state * rstate) {
  do {
  } while (0);
  if (rstate->dynamic) {
    if (decoder->ctx.next_absidx < rstate->left + 1) {
      return -402;
    }
    rstate->absidx = decoder->ctx.next_absidx - rstate->left - 1;
  } else {
    rstate->absidx = rstate->left;
  }
  if (qpack_decoder_validate_index(decoder, rstate) != 0) {
    return -402;
  }
  return 0;
}

c_fn int nghttp3_qpack_decoder_brel2abs(const nghttp3_qpack_decoder * decoder, nghttp3_qpack_stream_context * sctx) {
  nghttp3_qpack_read_state * rstate = &sctx->rstate;
  do {
  } while (0);
  if (rstate->dynamic) {
    if (sctx->base < rstate->left + 1) {
      return -401;
    }
    rstate->absidx = sctx->base - rstate->left - 1;
    if (rstate->absidx >= sctx->ricnt) {
      return -401;
    }
  } else {
    rstate->absidx = rstate->left;
  }
  if (qpack_decoder_validate_index(decoder, rstate) != 0) {
    return -401;
  }
  return 0;
}

c_fn int nghttp3_qpack_decoder_pbrel2abs(const nghttp3_qpack_decoder * decoder, nghttp3_qpack_stream_context * sctx) {
  nghttp3_qpack_read_state * rstate = &sctx->rstate;
  do {
  } while (0);
  ((void)(sizeof(((rstate->dynamic) ? 1 : 0))), __c_stmt_expr({ if (rstate->dynamic) { } else __assert_fail("rstate->dynamic", __FILE__, 4056, __PRETTY_FUNCTION__); }));
  rstate->absidx = rstate->left + sctx->base;
  if (rstate->absidx >= sctx->ricnt) {
    return -401;
  }
  if (qpack_decoder_validate_index(decoder, rstate) != 0) {
    return -401;
  }
  return 0;
}

c_fn static void qpack_decoder_emit_static_indexed(const nghttp3_qpack_decoder * decoder, const nghttp3_qpack_stream_context * sctx, nghttp3_qpack_nv * nv) {
  const nghttp3_qpack_static_header * shd = &stable[sctx->rstate.absidx];
  (void)decoder;
  nv->name = (nghttp3_rcbuf *)&shd->name;
  nv->value = (nghttp3_rcbuf *)&shd->value;
  nv->token = shd->token;
  nv->flags = 0U;
}

c_fn static void qpack_decoder_emit_dynamic_indexed(nghttp3_qpack_decoder * decoder, const nghttp3_qpack_stream_context * sctx, nghttp3_qpack_nv * nv) {
  nghttp3_qpack_entry * ent = nghttp3_qpack_context_dtable_get(&decoder->ctx, sctx->rstate.absidx);
  *nv = ent->nv;
  nghttp3_rcbuf_incref(nv->name);
  nghttp3_rcbuf_incref(nv->value);
}

c_fn void nghttp3_qpack_decoder_emit_indexed(nghttp3_qpack_decoder * decoder, const nghttp3_qpack_stream_context * sctx, nghttp3_qpack_nv * nv) {
  do {
  } while (0);
  if (sctx->rstate.dynamic) {
    qpack_decoder_emit_dynamic_indexed(decoder, sctx, nv);
  } else {
    qpack_decoder_emit_static_indexed(decoder, sctx, nv);
  }
}

c_fn static void qpack_decoder_emit_static_indexed_name(const nghttp3_qpack_decoder * decoder, nghttp3_qpack_stream_context * sctx, nghttp3_qpack_nv * nv) {
  const nghttp3_qpack_static_header * shd = &stable[sctx->rstate.absidx];
  (void)decoder;
  nv->name = (nghttp3_rcbuf *)&shd->name;
  nv->value = sctx->rstate.value;
  nv->token = shd->token;
  nv->flags = sctx->rstate.never ? 1U : 0U;
  sctx->rstate.value = ((void *)0);
}

c_fn static int qpack_decoder_emit_dynamic_indexed_name(nghttp3_qpack_decoder * decoder, nghttp3_qpack_stream_context * sctx, nghttp3_qpack_nv * nv) {
  nghttp3_qpack_entry * ent;
  if (qpack_decoder_validate_index(decoder, &sctx->rstate) != 0) {
    return -401;
  }
  ent = nghttp3_qpack_context_dtable_get(&decoder->ctx, sctx->rstate.absidx);
  nv->name = ent->nv.name;
  nv->value = sctx->rstate.value;
  nv->token = ent->nv.token;
  nv->flags = sctx->rstate.never ? 1U : 0U;
  nghttp3_rcbuf_incref(nv->name);
  sctx->rstate.value = ((void *)0);
  return 0;
}

c_fn int nghttp3_qpack_decoder_emit_indexed_name(nghttp3_qpack_decoder * decoder, nghttp3_qpack_stream_context * sctx, nghttp3_qpack_nv * nv) {
  (void)decoder;
  do {
  } while (0);
  if (sctx->rstate.dynamic) {
    return qpack_decoder_emit_dynamic_indexed_name(decoder, sctx, nv);
  }
  qpack_decoder_emit_static_indexed_name(decoder, sctx, nv);
  return 0;
}

c_fn void nghttp3_qpack_decoder_emit_literal(const nghttp3_qpack_decoder * decoder, nghttp3_qpack_stream_context * sctx, nghttp3_qpack_nv * nv) {
  (void)decoder;
  do {
  } while (0);
  nv->name = sctx->rstate.name;
  nv->value = sctx->rstate.value;
  nv->token = qpack_lookup_token(nv->name->base, nv->name->len);
  nv->flags = sctx->rstate.never ? 1U : 0U;
  sctx->rstate.name = ((void *)0);
  sctx->rstate.value = ((void *)0);
}

c_fn int nghttp3_qpack_encoder_new2(nghttp3_qpack_encoder * * pencoder, size_t hard_max_dtable_capacity, uint64_t seed, const nghttp3_mem * mem) {
  nghttp3_qpack_encoder * p;
  p = nghttp3_mem_malloc(mem, (sizeof(nghttp3_qpack_encoder)));
  if (p == ((void *)0)) {
    return -901;
  }
  nghttp3_qpack_encoder_init(p, hard_max_dtable_capacity, seed, mem);
  *pencoder = p;
  return 0;
}

c_fn int nghttp3_qpack_encoder_new(nghttp3_qpack_encoder * * pencoder, size_t hard_max_dtable_capacity, const nghttp3_mem * mem) {
  return nghttp3_qpack_encoder_new2(pencoder, hard_max_dtable_capacity, 0, mem);
}

c_fn void nghttp3_qpack_encoder_del(nghttp3_qpack_encoder * encoder) {
  const nghttp3_mem * mem;
  if (encoder == ((void *)0)) {
    return;
  }
  mem = encoder->ctx.mem;
  nghttp3_qpack_encoder_free(encoder);
  nghttp3_mem_free(mem, encoder);
}

c_fn int nghttp3_qpack_stream_context_new(nghttp3_qpack_stream_context * * psctx, int64_t stream_id, const nghttp3_mem * mem) {
  nghttp3_qpack_stream_context * p;
  ((void)(sizeof(((stream_id >= 0) ? 1 : 0))), __c_stmt_expr({ if (stream_id >= 0) { } else __assert_fail("stream_id >= 0", __FILE__, 4230, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((stream_id <= (int64_t)((1ULL << 62) - 1)) ? 1 : 0))), __c_stmt_expr({ if (stream_id <= (int64_t)((1ULL << 62) - 1)) { } else __assert_fail("stream_id <= (int64_t)NGHTTP3_MAX_VARINT", __FILE__, 4231, __PRETTY_FUNCTION__); }));
  p = nghttp3_mem_malloc(mem, (sizeof(nghttp3_qpack_stream_context)));
  if (p == ((void *)0)) {
    return -901;
  }
  nghttp3_qpack_stream_context_init(p, stream_id, mem);
  *psctx = p;
  return 0;
}

c_fn void nghttp3_qpack_stream_context_del(nghttp3_qpack_stream_context * sctx) {
  const nghttp3_mem * mem;
  if (sctx == ((void *)0)) {
    return;
  }
  mem = sctx->mem;
  nghttp3_qpack_stream_context_free(sctx);
  nghttp3_mem_free(mem, sctx);
}

c_fn int nghttp3_qpack_decoder_new(nghttp3_qpack_decoder * * pdecoder, size_t hard_max_dtable_capacity, size_t max_blocked_streams, const nghttp3_mem * mem) {
  nghttp3_qpack_decoder * p;
  p = nghttp3_mem_malloc(mem, (sizeof(nghttp3_qpack_decoder)));
  if (p == ((void *)0)) {
    return -901;
  }
  nghttp3_qpack_decoder_init(p, hard_max_dtable_capacity, max_blocked_streams, mem);
  *pdecoder = p;
  return 0;
}

c_fn void nghttp3_qpack_decoder_del(nghttp3_qpack_decoder * decoder) {
  const nghttp3_mem * mem;
  if (decoder == ((void *)0)) {
    return;
  }
  mem = decoder->ctx.mem;
  nghttp3_qpack_decoder_free(decoder);
  nghttp3_mem_free(mem, decoder);
}

c_fn uint64_t nghttp3_qpack_decoder_get_icnt(const nghttp3_qpack_decoder * decoder) {
  return decoder->ctx.next_absidx;
}

c_tu_end qpackTU

end Nghttp3.Lib.Qpack
