import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp3.Lib.Stream

open C99

c_tu_begin streamTU "lib/nghttp3_stream.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int32_t int32_t;

c_typedef __int64_t int64_t;

c_fn static inline __uint64_t __bswap_64(__uint64_t __bsx) {
  return ((((__bsx) & 18374686479671623680ULL) >> 56) | (((__bsx) & 71776119061217280ULL) >> 40) | (((__bsx) & 280375465082880ULL) >> 24) | (((__bsx) & 1095216660480ULL) >> 8) | (((__bsx) & 4278190080ULL) << 8) | (((__bsx) & 16711680ULL) << 24) | (((__bsx) & 65280ULL) << 40) | (((__bsx) & 255ULL) << 56));
}

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef long ptrdiff_t;

c_typedef ptrdiff_t nghttp3_ssize;

c_typedef uint64_t nghttp3_tstamp;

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

c_proto int nghttp3_qpack_encoder_encode(nghttp3_qpack_encoder * encoder, nghttp3_buf * pbuf, nghttp3_buf * rbuf, nghttp3_buf * ebuf, int64_t stream_id, const nghttp3_nv * nva, size_t nvlen);

c_fwd struct nghttp3_qpack_stream_context;

c_typedef struct nghttp3_qpack_stream_context nghttp3_qpack_stream_context;

c_fwd struct nghttp3_qpack_decoder;

c_typedef struct nghttp3_qpack_decoder nghttp3_qpack_decoder;

c_proto void nghttp3_qpack_decoder_write_decoder(nghttp3_qpack_decoder * decoder, nghttp3_buf * dbuf);

c_proto size_t nghttp3_qpack_decoder_get_decoder_streamlen2(const nghttp3_qpack_decoder * decoder);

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

c_struct nghttp3_proto_settings {
  uint64_t max_field_section_size;
  size_t qpack_max_dtable_capacity;
  size_t qpack_blocked_streams;
  uint8_t enable_connect_protocol;
  uint8_t h3_datagram;
};

c_typedef struct nghttp3_proto_settings nghttp3_proto_settings;

c_typedef int (*nghttp3_acked_stream_data)(nghttp3_conn *, int64_t, uint64_t, void *, void *);

c_typedef int (*nghttp3_stream_close)(nghttp3_conn *, int64_t, uint64_t, void *, void *);

c_typedef int (*nghttp3_recv_data)(nghttp3_conn *, int64_t, const uint8_t *, size_t, void *, void *);

c_typedef int (*nghttp3_deferred_consume)(nghttp3_conn *, int64_t, size_t, void *, void *);

c_typedef int (*nghttp3_begin_headers)(nghttp3_conn *, int64_t, void *, void *);

c_typedef int (*nghttp3_recv_header)(nghttp3_conn *, int64_t, int32_t, nghttp3_rcbuf *, nghttp3_rcbuf *, uint8_t, void *, void *);

c_typedef int (*nghttp3_end_headers)(nghttp3_conn *, int64_t, int, void *, void *);

c_typedef int (*nghttp3_end_stream)(nghttp3_conn *, int64_t, void *, void *);

c_typedef int (*nghttp3_stop_sending)(nghttp3_conn *, int64_t, uint64_t, void *, void *);

c_typedef int (*nghttp3_reset_stream)(nghttp3_conn *, int64_t, uint64_t, void *, void *);

c_typedef int (*nghttp3_shutdown)(nghttp3_conn *, int64_t, void *);

c_typedef int (*nghttp3_recv_settings)(nghttp3_conn *, const nghttp3_settings *, void *);

c_typedef int (*nghttp3_recv_origin)(nghttp3_conn *, const uint8_t *, size_t, void *);

c_typedef int (*nghttp3_end_origin)(nghttp3_conn *, void *);

c_typedef void (*nghttp3_rand)(uint8_t *, size_t);

c_typedef int (*nghttp3_recv_settings2)(nghttp3_conn *, const nghttp3_proto_settings *, void *);

c_typedef int (*nghttp3_stream_close2)(nghttp3_conn *, uint32_t, int64_t, uint64_t, uint64_t, void *, void *);

c_struct nghttp3_callbacks {
  nghttp3_acked_stream_data acked_stream_data;
  nghttp3_stream_close stream_close;
  nghttp3_recv_data recv_data;
  nghttp3_deferred_consume deferred_consume;
  nghttp3_begin_headers begin_headers;
  nghttp3_recv_header recv_header;
  nghttp3_end_headers end_headers;
  nghttp3_begin_headers begin_trailers;
  nghttp3_recv_header recv_trailer;
  nghttp3_end_headers end_trailers;
  nghttp3_stop_sending stop_sending;
  nghttp3_end_stream end_stream;
  nghttp3_reset_stream reset_stream;
  nghttp3_shutdown shutdown;
  nghttp3_recv_settings recv_settings;
  nghttp3_recv_origin recv_origin;
  nghttp3_end_origin end_origin;
  nghttp3_rand rand;
  nghttp3_recv_settings2 recv_settings2;
  nghttp3_stream_close2 stream_close2;
};

c_typedef struct nghttp3_callbacks nghttp3_callbacks;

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

c_proto const uint8_t * nghttp3_get_uvarint(uint64_t * dest, const uint8_t * p);

c_proto size_t nghttp3_get_uvarintlen(const uint8_t * p);

c_proto uint8_t * nghttp3_put_uvarint(uint8_t * p, uint64_t n);

c_proto size_t nghttp3_put_uvarintlen(uint64_t n);

c_proto void * nghttp3_mem_malloc(const nghttp3_mem * mem, size_t size);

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

c_struct nghttp3_tnode {
  nghttp3_pq_entry pe;
  int64_t id;
  uint64_t cycle;
  nghttp3_pri pri;
};

c_typedef struct nghttp3_tnode nghttp3_tnode;

c_proto void nghttp3_tnode_init(nghttp3_tnode * tnode, int64_t id);

c_proto void nghttp3_tnode_free(nghttp3_tnode * tnode);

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

c_proto void * nghttp3_ringbuf_push_back(nghttp3_ringbuf * rb);

c_proto void nghttp3_ringbuf_pop_front(nghttp3_ringbuf * rb);

c_proto void * nghttp3_ringbuf_get(nghttp3_ringbuf * rb, size_t offset);

c_fn static inline size_t nghttp3_ringbuf_len(const nghttp3_ringbuf * rb) {
  return rb->len;
}

c_proto int nghttp3_ringbuf_full(const nghttp3_ringbuf * rb);

c_proto int nghttp3_ringbuf_reserve(nghttp3_ringbuf * rb, size_t nmemb);

c_proto void nghttp3_buf_wrap_init(nghttp3_buf * buf, uint8_t * src, size_t len);

c_proto size_t nghttp3_buf_cap(const nghttp3_buf * buf);

c_enum nghttp3_buf_type { NGHTTP3_BUF_TYPE_PRIVATE, NGHTTP3_BUF_TYPE_SHARED, NGHTTP3_BUF_TYPE_ALIEN, NGHTTP3_BUF_TYPE_ALIEN_NO_ACK };

c_typedef enum nghttp3_buf_type nghttp3_buf_type;

c_struct nghttp3_typed_buf {
  nghttp3_buf buf;
  nghttp3_buf_type type;
};

c_typedef struct nghttp3_typed_buf nghttp3_typed_buf;

c_proto void nghttp3_typed_buf_init(nghttp3_typed_buf * tbuf, const nghttp3_buf * buf, nghttp3_buf_type type);

c_proto void nghttp3_typed_buf_shared_init(nghttp3_typed_buf * tbuf, const nghttp3_buf * chunk);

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

c_proto uint8_t * nghttp3_frame_write_hd(uint8_t * dest, uint64_t type, uint64_t payloadlen);

c_proto size_t nghttp3_frame_write_hd_len(uint64_t type, uint64_t payloadlen);

c_proto uint8_t * nghttp3_frame_write_settings(uint8_t * dest, const nghttp3_frame_settings * fr, uint64_t payloadlen);

c_proto size_t nghttp3_frame_write_settings_len(uint64_t * pppayloadlen, const nghttp3_frame_settings * fr);

c_proto uint8_t * nghttp3_frame_write_goaway(uint8_t * dest, const nghttp3_frame_goaway * fr, uint64_t payloadlen);

c_proto size_t nghttp3_frame_write_goaway_len(uint64_t * ppayloadlen, const nghttp3_frame_goaway * fr);

c_proto uint8_t * nghttp3_frame_write_priority_update(uint8_t * dest, const nghttp3_frame_priority_update * fr, uint64_t payloadlen);

c_proto size_t nghttp3_frame_write_priority_update_len(uint64_t * ppayloadlen, const nghttp3_frame_priority_update * fr);

c_proto void nghttp3_frame_headers_free(nghttp3_frame_headers * fr, const nghttp3_mem * mem);

c_proto void nghttp3_frame_priority_update_free(nghttp3_frame_priority_update * fr, const nghttp3_mem * mem);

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

c_proto int nghttp3_balloc_get(nghttp3_balloc * balloc, void * * pbuf, size_t n);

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

c_proto nghttp3_opl_entry * nghttp3_opl_pop(nghttp3_opl * opl);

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

c_fwd struct nghttp3_qpack_entry;

c_typedef struct nghttp3_qpack_entry nghttp3_qpack_entry;

c_struct nghttp3_qpack_entry {
  nghttp3_qpack_nv nv;
  nghttp3_qpack_entry * map_next;
  size_t sum;
  uint64_t absidx;
  uint32_t hash;
};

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

c_proto void nghttp3_qpack_encoder_set_no_insert(nghttp3_qpack_encoder * encoder, int no_insert);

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

c_enum nghttp3_stream_http_event {
  NGHTTP3_HTTP_EVENT_DATA_BEGIN,
  NGHTTP3_HTTP_EVENT_DATA_END,
  NGHTTP3_HTTP_EVENT_HEADERS_BEGIN,
  NGHTTP3_HTTP_EVENT_HEADERS_END,
  NGHTTP3_HTTP_EVENT_MSG_END
};

c_typedef enum nghttp3_stream_http_event nghttp3_stream_http_event;

c_fwd struct nghttp3_stream;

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

c_typedef struct nghttp3_http_state nghttp3_http_state;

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

c_proto nghttp3_stream * nghttp3_objalloc_stream_get(nghttp3_objalloc * objalloc);

c_proto nghttp3_stream * nghttp3_objalloc_stream_len_get(nghttp3_objalloc * objalloc, size_t len);

c_fn static inline void nghttp3_objalloc_stream_release(nghttp3_objalloc * objalloc, nghttp3_stream * obj) {
  nghttp3_opl_push(&objalloc->opl, &obj->oplent);
}

c_proto int nghttp3_stream_new(nghttp3_stream * * pstream, int64_t stream_id, const nghttp3_stream_callbacks * callbacks, nghttp3_objalloc * out_chunk_objalloc, nghttp3_objalloc * stream_objalloc, const nghttp3_mem * mem);

c_proto void nghttp3_stream_del(nghttp3_stream * stream);

c_proto void nghttp3_varint_read_state_reset(nghttp3_varint_read_state * rvint);

c_proto void nghttp3_stream_read_state_reset(nghttp3_stream_read_state * rstate);

c_proto nghttp3_ssize nghttp3_read_varint(nghttp3_varint_read_state * rvint, const uint8_t * begin, const uint8_t * end, int fin);

c_proto int nghttp3_stream_frq_emplace(nghttp3_stream * stream, nghttp3_frame * * pfr);

c_proto int nghttp3_stream_fill_outq(nghttp3_stream * stream);

c_proto int nghttp3_stream_write_stream_type(nghttp3_stream * stream);

c_proto size_t nghttp3_stream_writev(nghttp3_stream * stream, int * pfin, nghttp3_vec * vec, size_t veccnt);

c_proto int nghttp3_stream_write_qpack_decoder_stream(nghttp3_stream * stream);

c_proto int nghttp3_stream_outq_add(nghttp3_stream * stream, const nghttp3_typed_buf * tbuf);

c_proto int nghttp3_stream_write_headers(nghttp3_stream * stream, const nghttp3_frame_headers * fr);

c_proto int nghttp3_stream_write_header_block(nghttp3_stream * stream, nghttp3_qpack_encoder * qenc, nghttp3_stream * qenc_stream, nghttp3_buf * rbuf, nghttp3_buf * ebuf, uint64_t frame_type, const nghttp3_nv * nva, size_t nvlen);

c_proto int nghttp3_stream_write_data(nghttp3_stream * stream, int * peof, const nghttp3_frame_data * fr);

c_proto int nghttp3_stream_write_settings(nghttp3_stream * stream, const nghttp3_frame_settings * fr);

c_proto int nghttp3_stream_write_goaway(nghttp3_stream * stream, const nghttp3_frame_goaway * fr);

c_proto int nghttp3_stream_write_priority_update(nghttp3_stream * stream, const nghttp3_frame_priority_update * fr);

c_proto int nghttp3_stream_write_origin(nghttp3_stream * stream, const nghttp3_frame_origin * fr);

c_proto int nghttp3_stream_ensure_chunk(nghttp3_stream * stream, size_t need);

c_proto nghttp3_buf * nghttp3_stream_get_chunk(nghttp3_stream * stream);

c_proto int nghttp3_stream_is_blocked(const nghttp3_stream * stream);

c_proto void nghttp3_stream_add_outq_offset(nghttp3_stream * stream, size_t n);

c_proto int nghttp3_stream_outq_write_done(const nghttp3_stream * stream);

c_proto int nghttp3_stream_update_ack_offset(nghttp3_stream * stream, uint64_t offset);

c_proto int nghttp3_stream_require_schedule(const nghttp3_stream * stream);

c_proto int nghttp3_stream_buffer_data(nghttp3_stream * stream, const uint8_t * src, size_t srclen);

c_proto size_t nghttp3_stream_get_buffered_datalen(nghttp3_stream * stream);

c_proto int nghttp3_stream_transit_rx_http_state(nghttp3_stream * stream, nghttp3_stream_http_event event);

c_proto int nghttp3_stream_empty_headers_allowed(const nghttp3_stream * stream);

c_proto int nghttp3_stream_uni(int64_t stream_id);

c_proto int nghttp3_client_stream_bidi(int64_t stream_id);

c_proto int nghttp3_client_stream_uni(int64_t stream_id);

c_proto int nghttp3_server_stream_uni(int64_t stream_id);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_struct nghttp3_gaptr {
  nghttp3_ksl gap;
  const nghttp3_mem * mem;
};

c_typedef struct nghttp3_gaptr nghttp3_gaptr;

c_struct nghttp3_idtr {
  nghttp3_gaptr gap;
};

c_typedef struct nghttp3_idtr nghttp3_idtr;

c_struct nghttp3_ratelim {
  uint64_t burst;
  uint64_t rate;
  uint64_t tokens;
  uint64_t carry;
  nghttp3_tstamp ts;
};

c_typedef struct nghttp3_ratelim nghttp3_ratelim;

c_struct nghttp3_chunk {
  nghttp3_opl_entry oplent;
};

c_typedef struct nghttp3_chunk nghttp3_chunk;

c_fn static inline void nghttp3_objalloc_chunk_init(nghttp3_objalloc * objalloc, size_t nmemb, const nghttp3_mem * mem) {
  nghttp3_objalloc_init(objalloc, (((sizeof(nghttp3_chunk)) + 15U) & ~(size_t)15U) * nmemb, mem);
}

c_proto nghttp3_chunk * nghttp3_objalloc_chunk_len_get(nghttp3_objalloc * objalloc, size_t len);

c_fn static inline void nghttp3_objalloc_chunk_release(nghttp3_objalloc * objalloc, nghttp3_chunk * obj) {
  nghttp3_opl_push(&objalloc->opl, &obj->oplent);
}

c_struct nghttp3_conn {
  nghttp3_objalloc out_chunk_objalloc;
  nghttp3_objalloc stream_objalloc;
  nghttp3_callbacks callbacks;
  nghttp3_map streams;
  nghttp3_qpack_decoder qdec;
  nghttp3_qpack_encoder qenc;
  nghttp3_pq qpack_blocked_streams;
  size_t qpack_blocked_streams_cancelled;
  nghttp3_ratelim glitch_rlim;
  struct {
    nghttp3_pq spq;
  } sched[8];
  const nghttp3_mem * mem;
  void * user_data;
  int server;
  uint16_t flags;
  struct {
    nghttp3_vec origin_list;
    nghttp3_settings settings;
    struct {
      uint64_t max_pushes;
    } uni;
  } local;
  struct {
    struct {
      nghttp3_idtr idtr;
      uint64_t max_client_streams;
      size_t num_streams;
      size_t max_concurrent_streams;
    } bidi;
    nghttp3_proto_settings settings;
  } remote;
  struct {
    int64_t goaway_id;
    int64_t max_stream_id_bidi;
    union {
      struct {
        uint8_t pri_fieldbuf[8];
        size_t pri_fieldbuflen;
      } ;
      struct {
        size_t originlen_offset;
        uint16_t originlen;
      } ;
    } ;
    uint8_t * originbuf;
    size_t originbuflen;
  } rx;
  struct {
    struct {
      nghttp3_buf rbuf;
      nghttp3_buf ebuf;
    } qpack;
    nghttp3_stream * ctrl;
    nghttp3_stream * qenc;
    nghttp3_stream * qdec;
    int64_t goaway_id;
  } tx;
};

c_proto uint8_t * nghttp3_cpymem(uint8_t * dest, const uint8_t * src, size_t n);

c_global extern const uint8_t nghttp3_downcase_tbl[];

c_fn static inline uint8_t nghttp3_downcase_byte(uint8_t c) {
  return nghttp3_downcase_tbl[c];
}

c_proto int nghttp3_http_on_remote_end_stream(const nghttp3_stream * stream);

c_proto int nghttp3_vec_len_uvarint(uint64_t * dest, const nghttp3_vec * vec, size_t n);

c_pp "void nghttp3_unreachable_fail(const char *, int, const char *) __attribute__((noreturn));"
c_proto void nghttp3_unreachable_fail(const char * file, int line, const char * func);

c_fn nghttp3_stream * nghttp3_objalloc_stream_get(nghttp3_objalloc * objalloc) {
  nghttp3_opl_entry * oplent = nghttp3_opl_pop(&objalloc->opl);
  nghttp3_stream * obj;
  int rv;
  if (!oplent) {
    rv = nghttp3_balloc_get(&objalloc->balloc, (void * *)&obj, (sizeof(nghttp3_stream)));
    if (rv != 0) {
      return ((void *)0);
    }
    return obj;
  }
  return ((nghttp3_stream *)(void *)((char *)(oplent) - __builtin_offsetof(nghttp3_stream, oplent)));
}

c_fn nghttp3_stream * nghttp3_objalloc_stream_len_get(nghttp3_objalloc * objalloc, size_t len) {
  nghttp3_opl_entry * oplent = nghttp3_opl_pop(&objalloc->opl);
  nghttp3_stream * obj;
  int rv;
  if (!oplent) {
    rv = nghttp3_balloc_get(&objalloc->balloc, (void * *)&obj, len);
    if (rv != 0) {
      return ((void *)0);
    }
    return obj;
  }
  return ((nghttp3_stream *)(void *)((char *)(oplent) - __builtin_offsetof(nghttp3_stream, oplent)));
}

c_fn int nghttp3_stream_new(nghttp3_stream * * pstream, int64_t stream_id, const nghttp3_stream_callbacks * callbacks, nghttp3_objalloc * out_chunk_objalloc, nghttp3_objalloc * stream_objalloc, const nghttp3_mem * mem) {
  nghttp3_stream * stream = nghttp3_objalloc_stream_get(stream_objalloc);
  if (stream == ((void *)0)) {
    return -901;
  }
  *stream = (nghttp3_stream){ { {
      mem, out_chunk_objalloc, stream_objalloc, { 0 }, { (18446744073709551615UL) }, { 0 }, { 0 }, { 0 },
      { 0 }, { 0 }, { 0 }, 0, 0, 0, 0, 0,
      0, 0, 0, (18446744073709551615UL), { 0 }, { 0 }, { 0, { -1, 0, { 3, 0 }, -1, 0 } }, 0,
      0, 0, 0
    } } };
  nghttp3_tnode_init(&stream->node, stream_id);
  nghttp3_ringbuf_init(&stream->frq, 0, (sizeof(nghttp3_frame)), mem);
  nghttp3_ringbuf_init(&stream->chunks, 0, (sizeof(nghttp3_buf)), mem);
  nghttp3_ringbuf_init(&stream->outq, 0, (sizeof(nghttp3_typed_buf)), mem);
  nghttp3_ringbuf_init(&stream->inq, 0, (sizeof(nghttp3_buf)), mem);
  nghttp3_qpack_stream_context_init(&stream->qpack_sctx, stream_id, mem);
  if (callbacks) {
    stream->callbacks = *callbacks;
  }
  *pstream = stream;
  return 0;
}

c_fn static void delete_outq(nghttp3_ringbuf * outq, const nghttp3_mem * mem) {
  nghttp3_typed_buf * tbuf;
  size_t i;
  size_t len = nghttp3_ringbuf_len(outq);
  for (i = 0; i < len; ++i) {
    tbuf = nghttp3_ringbuf_get(outq, i);
    if (tbuf->type == NGHTTP3_BUF_TYPE_PRIVATE) {
      nghttp3_buf_free(&tbuf->buf, mem);
    }
  }
  nghttp3_ringbuf_free(outq);
}

c_fn static void delete_chunks(nghttp3_ringbuf * chunks, const nghttp3_mem * mem) {
  nghttp3_buf * buf;
  size_t i;
  size_t len = nghttp3_ringbuf_len(chunks);
  for (i = 0; i < len; ++i) {
    buf = nghttp3_ringbuf_get(chunks, i);
    nghttp3_buf_free(buf, mem);
  }
  nghttp3_ringbuf_free(chunks);
}

c_fn static void delete_out_chunks(nghttp3_ringbuf * chunks, nghttp3_objalloc * out_chunk_objalloc, const nghttp3_mem * mem) {
  nghttp3_buf * buf;
  size_t i;
  size_t len = nghttp3_ringbuf_len(chunks);
  for (i = 0; i < len; ++i) {
    buf = nghttp3_ringbuf_get(chunks, i);
    if (nghttp3_buf_cap(buf) == 256) {
      nghttp3_objalloc_chunk_release(out_chunk_objalloc, (void *)buf->begin);
      continue;
    }
    nghttp3_buf_free(buf, mem);
  }
  nghttp3_ringbuf_free(chunks);
}

c_fn static void delete_frq(nghttp3_ringbuf * frq, const nghttp3_mem * mem) {
  nghttp3_frame * fr;
  size_t i;
  size_t len = nghttp3_ringbuf_len(frq);
  for (i = 0; i < len; ++i) {
    fr = nghttp3_ringbuf_get(frq, i);
    switch (fr->hd.type) {
    case 1U:
      nghttp3_frame_headers_free(&fr->headers, mem);
    break;
    case 984832U:
      nghttp3_frame_priority_update_free(&fr->priority_update, mem);
    break;
    default:
      break;
    }
  }
  nghttp3_ringbuf_free(frq);
}

c_fn void nghttp3_stream_del(nghttp3_stream * stream) {
  if (stream == ((void *)0)) {
    return;
  }
  nghttp3_qpack_stream_context_free(&stream->qpack_sctx);
  delete_chunks(&stream->inq, stream->mem);
  delete_outq(&stream->outq, stream->mem);
  delete_out_chunks(&stream->chunks, stream->out_chunk_objalloc, stream->mem);
  delete_frq(&stream->frq, stream->mem);
  nghttp3_tnode_free(&stream->node);
  nghttp3_objalloc_stream_release(stream->stream_objalloc, stream);
}

c_fn void nghttp3_varint_read_state_reset(nghttp3_varint_read_state * rvint) {
  *rvint = (nghttp3_varint_read_state){ 0, 0 };
}

c_fn void nghttp3_stream_read_state_reset(nghttp3_stream_read_state * rstate) {
  *rstate = (nghttp3_stream_read_state){ { 0, 0 }, { 0 }, { 0 }, 0, 0 };
}

c_fn nghttp3_ssize nghttp3_read_varint(nghttp3_varint_read_state * rvint, const uint8_t * begin, const uint8_t * end, int fin) {
  size_t len;
  size_t vlen;
  uint8_t * p;
  ((void)(sizeof(((begin != end) ? 1 : 0))), __c_stmt_expr({ if (begin != end) { } else __assert_fail("begin != end", __FILE__, 188, __PRETTY_FUNCTION__); }));
  if (rvint->left == 0) {
    ((void)(sizeof(((rvint->acc == 0) ? 1 : 0))), __c_stmt_expr({ if (rvint->acc == 0) { } else __assert_fail("rvint->acc == 0", __FILE__, 191, __PRETTY_FUNCTION__); }));
    vlen = nghttp3_get_uvarintlen(begin);
    len = nghttp3_min_unsigned_long_int((vlen), ((size_t)(end - begin)));
    if (vlen <= len) {
      nghttp3_get_uvarint(&rvint->acc, begin);
      return (nghttp3_ssize)vlen;
    }
    if (fin) {
      return -101;
    }
    p = (uint8_t *)&rvint->acc + ((sizeof((rvint->acc))) - vlen);
    memcpy(p, begin, len);
    *p &= 63U;
    rvint->left = vlen - len;
    return (nghttp3_ssize)len;
  }
  len = nghttp3_min_unsigned_long_int((rvint->left), ((size_t)(end - begin)));
  p = (uint8_t *)&rvint->acc + ((sizeof((rvint->acc))) - rvint->left);
  memcpy(p, begin, len);
  rvint->left -= len;
  if (rvint->left == 0) {
    rvint->acc = __bswap_64(rvint->acc);
  } else
    if (fin) {
      return -101;
    }
  return (nghttp3_ssize)len;
}

c_fn int nghttp3_stream_frq_emplace(nghttp3_stream * stream, nghttp3_frame * * pfr) {
  nghttp3_ringbuf * frq = &stream->frq;
  int rv;
  if (nghttp3_ringbuf_full(frq)) {
    size_t nlen = nghttp3_max_unsigned_long_int((4), (nghttp3_ringbuf_len(frq) * 2));
    rv = nghttp3_ringbuf_reserve(frq, nlen);
    if (rv != 0) {
      return rv;
    }
  }
  *pfr = nghttp3_ringbuf_push_back(frq);
  return 0;
}

c_fn int nghttp3_stream_fill_outq(nghttp3_stream * stream) {
  nghttp3_ringbuf * frq = &stream->frq;
  nghttp3_frame * fr;
  int data_eof;
  int rv;
  for (; nghttp3_ringbuf_len(frq) && stream->unsent_bytes < 16382; ) {
    fr = nghttp3_ringbuf_get(frq, 0);
    switch (fr->hd.type) {
    case 4U:
      rv = nghttp3_stream_write_settings(stream, &fr->settings);
    if (rv != 0) {
      return rv;
    }
    break;
    case 1U:
      rv = nghttp3_stream_write_headers(stream, &fr->headers);
    if (rv != 0) {
      return rv;
    }
    nghttp3_frame_headers_free(&fr->headers, stream->mem);
    break;
    case 0U:
      rv = nghttp3_stream_write_data(stream, &data_eof, &fr->data);
    if (rv != 0) {
      return rv;
    }
    if (stream->flags & 4U) {
      return 0;
    }
    if (!data_eof) {
      return 0;
    }
    break;
    case 7U:
      rv = nghttp3_stream_write_goaway(stream, &fr->goaway);
    if (rv != 0) {
      return rv;
    }
    break;
    case 984832U:
      rv = nghttp3_stream_write_priority_update(stream, &fr->priority_update);
    if (rv != 0) {
      return rv;
    }
    nghttp3_frame_priority_update_free(&fr->priority_update, stream->mem);
    break;
    case 12U:
      rv = nghttp3_stream_write_origin(stream, &fr->origin);
    if (rv != 0) {
      return rv;
    }
    break;
    default:
      break;
    }
    nghttp3_ringbuf_pop_front(frq);
  }
  return 0;
}

c_fn int nghttp3_stream_write_stream_type(nghttp3_stream * stream) {
  size_t len = nghttp3_put_uvarintlen(stream->type);
  nghttp3_buf * chunk;
  nghttp3_typed_buf tbuf;
  int rv;
  rv = nghttp3_stream_ensure_chunk(stream, len);
  if (rv != 0) {
    return rv;
  }
  chunk = nghttp3_stream_get_chunk(stream);
  nghttp3_typed_buf_shared_init(&tbuf, chunk);
  chunk->last = nghttp3_put_uvarint(chunk->last, stream->type);
  tbuf.buf.last = chunk->last;
  return nghttp3_stream_outq_add(stream, &tbuf);
}

c_fn int nghttp3_stream_write_settings(nghttp3_stream * stream, const nghttp3_frame_settings * infr) {
  size_t len;
  int rv;
  nghttp3_buf * chunk;
  nghttp3_typed_buf tbuf;
  nghttp3_settings_entry ents[16];
  nghttp3_frame_settings fr = { 4U, 3, ents, 0 };
  const nghttp3_settings * local_settings = infr->local_settings;
  uint64_t payloadlen;
  ents[0] = (nghttp3_settings_entry){ 6U, local_settings->max_field_section_size };
  ents[1] = (nghttp3_settings_entry){ 1U, local_settings->qpack_max_dtable_capacity };
  ents[2] = (nghttp3_settings_entry){ 7U, local_settings->qpack_blocked_streams };
  if (local_settings->h3_datagram) {
    ents[fr.niv] = (nghttp3_settings_entry){ 51U, 1 };
    ++fr.niv;
  }
  if (local_settings->enable_connect_protocol) {
    ents[fr.niv] = (nghttp3_settings_entry){ 8U, 1 };
    ++fr.niv;
  }
  len = nghttp3_frame_write_settings_len(&payloadlen, &fr);
  rv = nghttp3_stream_ensure_chunk(stream, len);
  if (rv != 0) {
    return rv;
  }
  chunk = nghttp3_stream_get_chunk(stream);
  nghttp3_typed_buf_shared_init(&tbuf, chunk);
  chunk->last = nghttp3_frame_write_settings(chunk->last, &fr, payloadlen);
  tbuf.buf.last = chunk->last;
  return nghttp3_stream_outq_add(stream, &tbuf);
}

c_fn int nghttp3_stream_write_goaway(nghttp3_stream * stream, const nghttp3_frame_goaway * fr) {
  size_t len;
  int rv;
  nghttp3_buf * chunk;
  nghttp3_typed_buf tbuf;
  uint64_t payloadlen;
  len = nghttp3_frame_write_goaway_len(&payloadlen, fr);
  rv = nghttp3_stream_ensure_chunk(stream, len);
  if (rv != 0) {
    return rv;
  }
  chunk = nghttp3_stream_get_chunk(stream);
  nghttp3_typed_buf_shared_init(&tbuf, chunk);
  chunk->last = nghttp3_frame_write_goaway(chunk->last, fr, payloadlen);
  tbuf.buf.last = chunk->last;
  return nghttp3_stream_outq_add(stream, &tbuf);
}

c_fn int nghttp3_stream_write_priority_update(nghttp3_stream * stream, const nghttp3_frame_priority_update * fr) {
  size_t len;
  int rv;
  nghttp3_buf * chunk;
  nghttp3_typed_buf tbuf;
  uint64_t payloadlen;
  len = nghttp3_frame_write_priority_update_len(&payloadlen, fr);
  rv = nghttp3_stream_ensure_chunk(stream, len);
  if (rv != 0) {
    return rv;
  }
  chunk = nghttp3_stream_get_chunk(stream);
  nghttp3_typed_buf_shared_init(&tbuf, chunk);
  chunk->last = nghttp3_frame_write_priority_update(chunk->last, fr, payloadlen);
  tbuf.buf.last = chunk->last;
  return nghttp3_stream_outq_add(stream, &tbuf);
}

c_fn int nghttp3_stream_write_origin(nghttp3_stream * stream, const nghttp3_frame_origin * fr) {
  nghttp3_buf * chunk;
  nghttp3_buf buf;
  nghttp3_typed_buf tbuf;
  int rv;
  rv = nghttp3_stream_ensure_chunk(stream, nghttp3_frame_write_hd_len(fr->type, fr->origin_list.len));
  if (rv != 0) {
    return rv;
  }
  chunk = nghttp3_stream_get_chunk(stream);
  nghttp3_typed_buf_shared_init(&tbuf, chunk);
  chunk->last = nghttp3_frame_write_hd(chunk->last, fr->type, fr->origin_list.len);
  tbuf.buf.last = chunk->last;
  rv = nghttp3_stream_outq_add(stream, &tbuf);
  if (rv != 0) {
    return rv;
  }
  if (fr->origin_list.len == 0) {
    return 0;
  }
  nghttp3_buf_wrap_init(&buf, (uint8_t *)fr->origin_list.base, fr->origin_list.len);
  buf.last = buf.end;
  nghttp3_typed_buf_init(&tbuf, &buf, NGHTTP3_BUF_TYPE_ALIEN_NO_ACK);
  return nghttp3_stream_outq_add(stream, &tbuf);
}

c_fn int nghttp3_stream_write_headers(nghttp3_stream * stream, const nghttp3_frame_headers * fr) {
  nghttp3_conn * conn = stream->conn;
  ((void)(sizeof(((conn) ? 1 : 0))), __c_stmt_expr({ if (conn) { } else __assert_fail("conn", __FILE__, 486, __PRETTY_FUNCTION__); }));
  return nghttp3_stream_write_header_block(stream, &conn->qenc, conn->tx.qenc, &conn->tx.qpack.rbuf, &conn->tx.qpack.ebuf, 1U, fr->nva, fr->nvlen);
}

c_fn int nghttp3_stream_write_header_block(nghttp3_stream * stream, nghttp3_qpack_encoder * qenc, nghttp3_stream * qenc_stream, nghttp3_buf * rbuf, nghttp3_buf * ebuf, uint64_t frame_type, const nghttp3_nv * nva, size_t nvlen) {
  nghttp3_buf pbuf;
  int rv;
  size_t len;
  nghttp3_buf * chunk;
  nghttp3_typed_buf tbuf;
  uint8_t raw_pbuf[16];
  size_t pbuflen;
  size_t rbuflen;
  size_t ebuflen;
  uint64_t payloadlen;
  nghttp3_buf_wrap_init(&pbuf, raw_pbuf, (sizeof((raw_pbuf))));
  nghttp3_qpack_encoder_set_no_insert(qenc, qenc_stream && qenc_stream->tx.offset - qenc_stream->ack_offset >= 16384);
  rv = nghttp3_qpack_encoder_encode(qenc, &pbuf, rbuf, ebuf, stream->node.id, nva, nvlen);
  if (rv != 0) {
    return rv;
  }
  pbuflen = nghttp3_buf_len(&pbuf);
  rbuflen = nghttp3_buf_len(rbuf);
  ebuflen = nghttp3_buf_len(ebuf);
  payloadlen = pbuflen + rbuflen;
  len = nghttp3_frame_write_hd_len(frame_type, payloadlen) + pbuflen;
  if (rbuflen <= 128) {
    len += rbuflen;
  }
  rv = nghttp3_stream_ensure_chunk(stream, len);
  if (rv != 0) {
    return rv;
  }
  chunk = nghttp3_stream_get_chunk(stream);
  nghttp3_typed_buf_shared_init(&tbuf, chunk);
  chunk->last = nghttp3_frame_write_hd(chunk->last, frame_type, payloadlen);
  chunk->last = nghttp3_cpymem(chunk->last, pbuf.pos, pbuflen);
  nghttp3_buf_init(&pbuf);
  if (rbuflen > 128) {
    tbuf.buf.last = chunk->last;
    rv = nghttp3_stream_outq_add(stream, &tbuf);
    if (rv != 0) {
      return rv;
    }
    nghttp3_typed_buf_init(&tbuf, rbuf, NGHTTP3_BUF_TYPE_PRIVATE);
    rv = nghttp3_stream_outq_add(stream, &tbuf);
    if (rv != 0) {
      return rv;
    }
    nghttp3_buf_init(rbuf);
  } else {
    if (rbuflen) {
      chunk->last = nghttp3_cpymem(chunk->last, rbuf->pos, rbuflen);
    }
    tbuf.buf.last = chunk->last;
    rv = nghttp3_stream_outq_add(stream, &tbuf);
    if (rv != 0) {
      return rv;
    }
    nghttp3_buf_reset(rbuf);
  }
  if (ebuflen > 128) {
    ((void)(sizeof(((qenc_stream) ? 1 : 0))), __c_stmt_expr({ if (qenc_stream) { } else __assert_fail("qenc_stream", __FILE__, 577, __PRETTY_FUNCTION__); }));
    nghttp3_typed_buf_init(&tbuf, ebuf, NGHTTP3_BUF_TYPE_PRIVATE);
    rv = nghttp3_stream_outq_add(qenc_stream, &tbuf);
    if (rv != 0) {
      return rv;
    }
    nghttp3_buf_init(ebuf);
  } else
    if (ebuflen) {
      ((void)(sizeof(((qenc_stream) ? 1 : 0))), __c_stmt_expr({ if (qenc_stream) { } else __assert_fail("qenc_stream", __FILE__, 586, __PRETTY_FUNCTION__); }));
      rv = nghttp3_stream_ensure_chunk(qenc_stream, ebuflen);
      if (rv != 0) {
        return rv;
      }
      chunk = nghttp3_stream_get_chunk(qenc_stream);
      nghttp3_typed_buf_shared_init(&tbuf, chunk);
      chunk->last = nghttp3_cpymem(chunk->last, ebuf->pos, ebuflen);
      tbuf.buf.last = chunk->last;
      rv = nghttp3_stream_outq_add(qenc_stream, &tbuf);
      if (rv != 0) {
        return rv;
      }
      nghttp3_buf_reset(ebuf);
    }
  ((void)(sizeof(((0 == nghttp3_buf_len(&pbuf)) ? 1 : 0))), __c_stmt_expr({ if (0 == nghttp3_buf_len(&pbuf)) { } else __assert_fail("0 == nghttp3_buf_len(&pbuf)", __FILE__, 606, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((0 == nghttp3_buf_len(rbuf)) ? 1 : 0))), __c_stmt_expr({ if (0 == nghttp3_buf_len(rbuf)) { } else __assert_fail("0 == nghttp3_buf_len(rbuf)", __FILE__, 607, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((0 == nghttp3_buf_len(ebuf)) ? 1 : 0))), __c_stmt_expr({ if (0 == nghttp3_buf_len(ebuf)) { } else __assert_fail("0 == nghttp3_buf_len(ebuf)", __FILE__, 608, __PRETTY_FUNCTION__); }));
  return 0;
}

c_fn int nghttp3_stream_write_data(nghttp3_stream * stream, int * peof, const nghttp3_frame_data * fr) {
  int rv;
  size_t len;
  nghttp3_typed_buf tbuf;
  nghttp3_buf buf;
  nghttp3_buf * chunk;
  nghttp3_read_data_callback read_data = fr->dr.read_data;
  nghttp3_conn * conn = stream->conn;
  uint64_t datalen;
  uint32_t flags = 0;
  nghttp3_vec vec[8];
  nghttp3_vec * v;
  nghttp3_ssize sveccnt;
  size_t i;
  ((void)(sizeof(((!(stream->flags & 4U)) ? 1 : 0))), __c_stmt_expr({ if (!(stream->flags & 4U)) { } else __assert_fail("!(stream->flags & NGHTTP3_STREAM_FLAG_READ_DATA_BLOCKED)", __FILE__, 629, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((read_data) ? 1 : 0))), __c_stmt_expr({ if (read_data) { } else __assert_fail("read_data", __FILE__, 630, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((conn) ? 1 : 0))), __c_stmt_expr({ if (conn) { } else __assert_fail("conn", __FILE__, 631, __PRETTY_FUNCTION__); }));
  *peof = 0;
  sveccnt = read_data(conn, stream->node.id, vec, ((sizeof((vec))) / (sizeof((*(vec))))), &flags, conn->user_data, stream->user_data);
  if (sveccnt < 0) {
    if (sveccnt == -103) {
      stream->flags |= 4U;
      return 0;
    }
    return -902;
  }
  rv = nghttp3_vec_len_uvarint(&datalen, vec, (size_t)sveccnt);
  if (rv == -1) {
    return -112;
  }
  ((void)(sizeof(((datalen || flags & 1U) ? 1 : 0))), __c_stmt_expr({ if (datalen || flags & 1U) { } else __assert_fail("datalen || flags & NGHTTP3_DATA_FLAG_EOF", __FILE__, 650, __PRETTY_FUNCTION__); }));
  if (flags & 1U) {
    *peof = 1;
    if (!(flags & 2U)) {
      stream->flags |= 8U;
      if (datalen == 0) {
        if (nghttp3_stream_outq_write_done(stream)) {
          nghttp3_buf_init(&buf);
          nghttp3_typed_buf_init(&tbuf, &buf, NGHTTP3_BUF_TYPE_PRIVATE);
          return nghttp3_stream_outq_add(stream, &tbuf);
        }
        return 0;
      }
    }
    if (datalen == 0) {
      return 0;
    }
  }
  len = nghttp3_frame_write_hd_len(0U, datalen);
  rv = nghttp3_stream_ensure_chunk(stream, len);
  if (rv != 0) {
    return rv;
  }
  chunk = nghttp3_stream_get_chunk(stream);
  nghttp3_typed_buf_shared_init(&tbuf, chunk);
  chunk->last = nghttp3_frame_write_hd(chunk->last, 0U, datalen);
  tbuf.buf.last = chunk->last;
  rv = nghttp3_stream_outq_add(stream, &tbuf);
  if (rv != 0) {
    return rv;
  }
  ((void)(sizeof(((datalen) ? 1 : 0))), __c_stmt_expr({ if (datalen) { } else __assert_fail("datalen", __FILE__, 697, __PRETTY_FUNCTION__); }));
  for (i = 0; i < (size_t)sveccnt; ++i) {
    v = &vec[i];
    if (v->len == 0) {
      continue;
    }
    nghttp3_buf_wrap_init(&buf, v->base, v->len);
    buf.last = buf.end;
    nghttp3_typed_buf_init(&tbuf, &buf, NGHTTP3_BUF_TYPE_ALIEN);
    rv = nghttp3_stream_outq_add(stream, &tbuf);
    if (rv != 0) {
      return rv;
    }
  }
  return 0;
}

c_fn int nghttp3_stream_write_qpack_decoder_stream(nghttp3_stream * stream) {
  nghttp3_qpack_decoder * qdec;
  nghttp3_buf * chunk;
  int rv;
  nghttp3_typed_buf tbuf;
  size_t len;
  ((void)(sizeof(((stream->conn) ? 1 : 0))), __c_stmt_expr({ if (stream->conn) { } else __assert_fail("stream->conn", __FILE__, 723, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((stream->conn->tx.qdec == stream) ? 1 : 0))), __c_stmt_expr({ if (stream->conn->tx.qdec == stream) { } else __assert_fail("stream->conn->tx.qdec == stream", __FILE__, 724, __PRETTY_FUNCTION__); }));
  qdec = &stream->conn->qdec;
  ((void)(sizeof(((qdec) ? 1 : 0))), __c_stmt_expr({ if (qdec) { } else __assert_fail("qdec", __FILE__, 728, __PRETTY_FUNCTION__); }));
  if (stream->tx.offset - stream->ack_offset >= (16 * 1024)) {
    return 0;
  }
  len = nghttp3_qpack_decoder_get_decoder_streamlen2(qdec);
  if (len == 0) {
    return 0;
  }
  rv = nghttp3_stream_ensure_chunk(stream, len);
  if (rv != 0) {
    return rv;
  }
  chunk = nghttp3_stream_get_chunk(stream);
  nghttp3_typed_buf_shared_init(&tbuf, chunk);
  nghttp3_qpack_decoder_write_decoder(qdec, chunk);
  tbuf.buf.last = chunk->last;
  return nghttp3_stream_outq_add(stream, &tbuf);
}

c_fn int nghttp3_stream_outq_add(nghttp3_stream * stream, const nghttp3_typed_buf * tbuf) {
  nghttp3_ringbuf * outq = &stream->outq;
  int rv;
  nghttp3_typed_buf * dest;
  size_t len = nghttp3_ringbuf_len(outq);
  size_t buflen = nghttp3_buf_len(&tbuf->buf);
  if (buflen > ((1ULL << 62) - 1) - stream->tx.offset) {
    return -112;
  }
  stream->tx.offset += buflen;
  stream->unsent_bytes += buflen;
  if (len) {
    dest = nghttp3_ringbuf_get(outq, len - 1);
    if (dest->type == tbuf->type && dest->type == NGHTTP3_BUF_TYPE_SHARED && dest->buf.end == tbuf->buf.end && dest->buf.last == tbuf->buf.pos) {
      if (len == stream->outq_idx) {
        .-stream->outq_idx;
      }
      dest->buf.last = tbuf->buf.last;
      ((void)(sizeof(((dest->buf.end == tbuf->buf.end) ? 1 : 0))), __c_stmt_expr({ if (dest->buf.end == tbuf->buf.end) { } else __assert_fail("dest->buf.end == tbuf->buf.end", __FILE__, 782, __PRETTY_FUNCTION__); }));
      return 0;
    }
  }
  if (nghttp3_ringbuf_full(outq)) {
    size_t nlen = nghttp3_max_unsigned_long_int((4), (len * 2));
    rv = nghttp3_ringbuf_reserve(outq, nlen);
    if (rv != 0) {
      return rv;
    }
  }
  dest = nghttp3_ringbuf_push_back(outq);
  *dest = *tbuf;
  return 0;
}

c_fn int nghttp3_stream_ensure_chunk(nghttp3_stream * stream, size_t need) {
  nghttp3_ringbuf * chunks = &stream->chunks;
  nghttp3_buf * chunk;
  size_t len = nghttp3_ringbuf_len(chunks);
  uint8_t * p;
  int rv;
  size_t n = 256;
  if (len) {
    chunk = nghttp3_ringbuf_get(chunks, len - 1);
    if (nghttp3_buf_left(chunk) >= need) {
      return 0;
    }
  }
  for (; n < need; n *= 2)
    ;
  if (nghttp3_ringbuf_full(chunks)) {
    size_t nlen = nghttp3_max_unsigned_long_int((4), (len * 2));
    rv = nghttp3_ringbuf_reserve(chunks, nlen);
    if (rv != 0) {
      return rv;
    }
  }
  if (n == 256) {
    p = (uint8_t *)nghttp3_objalloc_chunk_len_get(stream->out_chunk_objalloc, n);
  } else {
    p = nghttp3_mem_malloc(stream->mem, n);
  }
  if (p == ((void *)0)) {
    return -901;
  }
  chunk = nghttp3_ringbuf_push_back(chunks);
  nghttp3_buf_wrap_init(chunk, p, n);
  return 0;
}

c_fn nghttp3_buf * nghttp3_stream_get_chunk(nghttp3_stream * stream) {
  nghttp3_ringbuf * chunks = &stream->chunks;
  size_t len = nghttp3_ringbuf_len(chunks);
  ((void)(sizeof(((len) ? 1 : 0))), __c_stmt_expr({ if (len) { } else __assert_fail("len", __FILE__, 848, __PRETTY_FUNCTION__); }));
  return nghttp3_ringbuf_get(chunks, len - 1);
}

c_fn int nghttp3_stream_is_blocked(const nghttp3_stream * stream) {
  return (stream->flags & 2U) || (stream->flags & 256U) || (stream->flags & 4U);
}

c_fn int nghttp3_stream_require_schedule(const nghttp3_stream * stream) {
  if (stream->flags & 64U) {
    return 0;
  }
  return (!nghttp3_stream_outq_write_done(stream) && !(stream->flags & 2U) && !(stream->flags & 256U)) || (nghttp3_ringbuf_len(&stream->frq) && !(stream->flags & 4U));
}

c_fn size_t nghttp3_stream_writev(nghttp3_stream * stream, int * pfin, nghttp3_vec * vec, size_t veccnt) {
  nghttp3_ringbuf * outq = &stream->outq;
  size_t len = nghttp3_ringbuf_len(outq);
  size_t i = stream->outq_idx;
  size_t buflen;
  nghttp3_vec * vbegin = vec;
  nghttp3_vec * vend = vec + veccnt;
  nghttp3_typed_buf * tbuf;
  ((void)(sizeof(((veccnt > 0) ? 1 : 0))), __c_stmt_expr({ if (veccnt > 0) { } else __assert_fail("veccnt > 0", __FILE__, 880, __PRETTY_FUNCTION__); }));
  for (; i < len && vec != vend; ++i) {
    tbuf = nghttp3_ringbuf_get(outq, i);
    buflen = nghttp3_buf_len(&tbuf->buf);
    if (buflen == 0) {
      continue;
    }
    vec->base = tbuf->buf.pos;
    vec->len = buflen;
    ++vec;
  }
  *pfin = nghttp3_ringbuf_len(&stream->frq) == 0 && i == len && (stream->flags & 8U);
  return (size_t)(vec - vbegin);
}

c_fn void nghttp3_stream_add_outq_offset(nghttp3_stream * stream, size_t n) {
  nghttp3_ringbuf * outq = &stream->outq;
  size_t i;
  size_t len = nghttp3_ringbuf_len(outq);
  size_t buflen;
  nghttp3_typed_buf * tbuf;
  stream->unsent_bytes -= n;
  for (i = stream->outq_idx; i < len; ++i) {
    tbuf = nghttp3_ringbuf_get(outq, i);
    buflen = nghttp3_buf_len(&tbuf->buf);
    if (n < buflen) {
      tbuf->buf.pos += n;
      break;
    }
    tbuf->buf.pos = tbuf->buf.last;
    n -= buflen;
  }
  ((void)(sizeof(((i < len || n == 0) ? 1 : 0))), __c_stmt_expr({ if (i < len || n == 0) { } else __assert_fail("i < len || n == 0", __FILE__, 926, __PRETTY_FUNCTION__); }));
  stream->outq_idx = i;
}

c_fn int nghttp3_stream_outq_write_done(const nghttp3_stream * stream) {
  const nghttp3_ringbuf * outq = &stream->outq;
  size_t len = nghttp3_ringbuf_len(outq);
  return len == 0 || stream->outq_idx >= len;
}

c_fn static void stream_pop_outq_entry(nghttp3_stream * stream, nghttp3_typed_buf * tbuf) {
  nghttp3_ringbuf * chunks = &stream->chunks;
  nghttp3_buf * chunk;
  switch (tbuf->type) {
  case NGHTTP3_BUF_TYPE_PRIVATE:
    nghttp3_buf_free(&tbuf->buf, stream->mem);
  break;
  case NGHTTP3_BUF_TYPE_ALIEN:
  case NGHTTP3_BUF_TYPE_ALIEN_NO_ACK:
    break;
  case NGHTTP3_BUF_TYPE_SHARED:
    ((void)(sizeof(((nghttp3_ringbuf_len(chunks)) ? 1 : 0))), __c_stmt_expr({ if (nghttp3_ringbuf_len(chunks)) { } else __assert_fail("nghttp3_ringbuf_len(chunks)", __FILE__, 951, __PRETTY_FUNCTION__); }));
  chunk = nghttp3_ringbuf_get(chunks, 0);
  ((void)(sizeof(((chunk->end == tbuf->buf.end) ? 1 : 0))), __c_stmt_expr({ if (chunk->end == tbuf->buf.end) { } else __assert_fail("chunk->end == tbuf->buf.end", __FILE__, 955, __PRETTY_FUNCTION__); }));
  if (chunk->last == tbuf->buf.last) {
    if (nghttp3_buf_cap(chunk) == 256) {
      nghttp3_objalloc_chunk_release(stream->out_chunk_objalloc, (void *)chunk->begin);
    } else {
      nghttp3_buf_free(chunk, stream->mem);
    }
    nghttp3_ringbuf_pop_front(chunks);
  }
  break;
  default:
    nghttp3_unreachable_fail("nghttp3_stream.c", 968, __func__);
  }
  nghttp3_ringbuf_pop_front(&stream->outq);
}

c_fn int nghttp3_stream_update_ack_offset(nghttp3_stream * stream, uint64_t offset) {
  nghttp3_ringbuf * outq = &stream->outq;
  size_t buflen;
  uint64_t nack;
  nghttp3_typed_buf * tbuf;
  int rv;
  for (; nghttp3_ringbuf_len(outq); ) {
    tbuf = nghttp3_ringbuf_get(outq, 0);
    buflen = (size_t)(tbuf->buf.last - tbuf->buf.begin);
    if (tbuf->type == NGHTTP3_BUF_TYPE_ALIEN && stream->ack_offset < offset && stream->callbacks.acked_data) {
      nack = nghttp3_min_unsigned_long_int((offset), (stream->ack_base + buflen)) - stream->ack_offset;
      rv = stream->callbacks.acked_data(stream, stream->node.id, nack, stream->user_data);
      if (rv != 0) {
        return -902;
      }
    }
    if (stream->outq_idx > 0 && offset >= stream->ack_base + buflen) {
      stream_pop_outq_entry(stream, tbuf);
      stream->ack_base += buflen;
      stream->ack_offset = stream->ack_base;
      .-stream->outq_idx;
      continue;
    }
    break;
  }
  stream->ack_offset = offset;
  return 0;
}

c_fn int nghttp3_stream_buffer_data(nghttp3_stream * stream, const uint8_t * data, size_t datalen) {
  nghttp3_ringbuf * inq = &stream->inq;
  size_t len = nghttp3_ringbuf_len(inq);
  nghttp3_buf * buf;
  size_t nwrite;
  uint8_t * rawbuf;
  size_t rawbuflen = 256;
  size_t bufleft;
  int rv;
  if (len) {
    buf = nghttp3_ringbuf_get(inq, len - 1);
    bufleft = nghttp3_buf_left(buf);
    nwrite = nghttp3_min_unsigned_long_int((datalen), (bufleft));
    buf->last = nghttp3_cpymem(buf->last, data, nwrite);
    data += nwrite;
    datalen -= nwrite;
    rawbuflen = nghttp3_min_unsigned_long_int((nghttp3_buf_cap(buf) * 2), (16384));
  }
  for (; datalen; ) {
    if (nghttp3_ringbuf_full(inq)) {
      size_t nlen = nghttp3_max_unsigned_long_int((4), (nghttp3_ringbuf_len(inq) * 2));
      rv = nghttp3_ringbuf_reserve(inq, nlen);
      if (rv != 0) {
        return rv;
      }
    }
    if (datalen >= 16384) {
      rawbuflen = datalen;
    } else {
      for (; rawbuflen < datalen && rawbuflen < 16384; rawbuflen *= 2)
        ;
    }
    rawbuf = nghttp3_mem_malloc(stream->mem, rawbuflen);
    if (rawbuf == ((void *)0)) {
      return -901;
    }
    buf = nghttp3_ringbuf_push_back(inq);
    nghttp3_buf_wrap_init(buf, rawbuf, rawbuflen);
    bufleft = nghttp3_buf_left(buf);
    nwrite = nghttp3_min_unsigned_long_int((datalen), (bufleft));
    buf->last = nghttp3_cpymem(buf->last, data, nwrite);
    data += nwrite;
    datalen -= nwrite;
  }
  return 0;
}

c_fn size_t nghttp3_stream_get_buffered_datalen(nghttp3_stream * stream) {
  nghttp3_ringbuf * inq = &stream->inq;
  size_t len = nghttp3_ringbuf_len(inq);
  size_t i;
  size_t n = 0;
  nghttp3_buf * buf;
  for (i = 0; i < len; ++i) {
    buf = nghttp3_ringbuf_get(inq, i);
    n += nghttp3_buf_len(buf);
  }
  return n;
}

c_fn int nghttp3_stream_transit_rx_http_state(nghttp3_stream * stream, nghttp3_stream_http_event event) {
  int rv;
  switch (stream->rx.hstate) {
  case NGHTTP3_HTTP_STATE_NONE:
    nghttp3_unreachable_fail("nghttp3_stream.c", 1101, __func__);
  case NGHTTP3_HTTP_STATE_REQ_INITIAL:
    if (event != NGHTTP3_HTTP_EVENT_HEADERS_BEGIN) {
      return -601;
    }
  stream->rx.hstate = NGHTTP3_HTTP_STATE_REQ_HEADERS_BEGIN;
  return 0;
  case NGHTTP3_HTTP_STATE_REQ_HEADERS_BEGIN:
    ((void)(sizeof(((NGHTTP3_HTTP_EVENT_HEADERS_END == event) ? 1 : 0))), __c_stmt_expr({ if (NGHTTP3_HTTP_EVENT_HEADERS_END == event) { } else __assert_fail("NGHTTP3_HTTP_EVENT_HEADERS_END == event", __FILE__, 1111, __PRETTY_FUNCTION__); }));
  stream->rx.hstate = NGHTTP3_HTTP_STATE_REQ_HEADERS_END;
  return 0;
  case NGHTTP3_HTTP_STATE_REQ_HEADERS_END:
    switch (event) {
    case NGHTTP3_HTTP_EVENT_HEADERS_BEGIN:
      if (stream->rx.http.flags & 128U) {
        return -601;
      }
    stream->rx.hstate = NGHTTP3_HTTP_STATE_REQ_TRAILERS_BEGIN;
    return 0;
    case NGHTTP3_HTTP_EVENT_DATA_BEGIN:
      stream->rx.hstate = NGHTTP3_HTTP_STATE_REQ_DATA_BEGIN;
    return 0;
    case NGHTTP3_HTTP_EVENT_MSG_END:
      rv = nghttp3_http_on_remote_end_stream(stream);
    if (rv != 0) {
      return rv;
    }
    stream->rx.hstate = NGHTTP3_HTTP_STATE_REQ_END;
    return 0;
    default:
      nghttp3_unreachable_fail("nghttp3_stream.c", 1134, __func__);
    }
  case NGHTTP3_HTTP_STATE_REQ_DATA_BEGIN:
    ((void)(sizeof(((NGHTTP3_HTTP_EVENT_DATA_END == event) ? 1 : 0))), __c_stmt_expr({ if (NGHTTP3_HTTP_EVENT_DATA_END == event) { } else __assert_fail("NGHTTP3_HTTP_EVENT_DATA_END == event", __FILE__, 1137, __PRETTY_FUNCTION__); }));
  stream->rx.hstate = NGHTTP3_HTTP_STATE_REQ_DATA_END;
  return 0;
  case NGHTTP3_HTTP_STATE_REQ_DATA_END:
    switch (event) {
    case NGHTTP3_HTTP_EVENT_DATA_BEGIN:
      stream->rx.hstate = NGHTTP3_HTTP_STATE_REQ_DATA_BEGIN;
    return 0;
    case NGHTTP3_HTTP_EVENT_HEADERS_BEGIN:
      if (stream->rx.http.flags & 128U) {
        return -601;
      }
    stream->rx.hstate = NGHTTP3_HTTP_STATE_REQ_TRAILERS_BEGIN;
    return 0;
    case NGHTTP3_HTTP_EVENT_MSG_END:
      rv = nghttp3_http_on_remote_end_stream(stream);
    if (rv != 0) {
      return rv;
    }
    stream->rx.hstate = NGHTTP3_HTTP_STATE_REQ_END;
    return 0;
    default:
      nghttp3_unreachable_fail("nghttp3_stream.c", 1160, __func__);
    }
  case NGHTTP3_HTTP_STATE_REQ_TRAILERS_BEGIN:
    ((void)(sizeof(((NGHTTP3_HTTP_EVENT_HEADERS_END == event) ? 1 : 0))), __c_stmt_expr({ if (NGHTTP3_HTTP_EVENT_HEADERS_END == event) { } else __assert_fail("NGHTTP3_HTTP_EVENT_HEADERS_END == event", __FILE__, 1163, __PRETTY_FUNCTION__); }));
  stream->rx.hstate = NGHTTP3_HTTP_STATE_REQ_TRAILERS_END;
  return 0;
  case NGHTTP3_HTTP_STATE_REQ_TRAILERS_END:
    if (event != NGHTTP3_HTTP_EVENT_MSG_END) {
      return -601;
    }
  rv = nghttp3_http_on_remote_end_stream(stream);
  if (rv != 0) {
    return rv;
  }
  stream->rx.hstate = NGHTTP3_HTTP_STATE_REQ_END;
  return 0;
  case NGHTTP3_HTTP_STATE_REQ_END:
    return -601;
  case NGHTTP3_HTTP_STATE_RESP_INITIAL:
    if (event != NGHTTP3_HTTP_EVENT_HEADERS_BEGIN) {
      return -601;
    }
  stream->rx.hstate = NGHTTP3_HTTP_STATE_RESP_HEADERS_BEGIN;
  return 0;
  case NGHTTP3_HTTP_STATE_RESP_HEADERS_BEGIN:
    ((void)(sizeof(((NGHTTP3_HTTP_EVENT_HEADERS_END == event) ? 1 : 0))), __c_stmt_expr({ if (NGHTTP3_HTTP_EVENT_HEADERS_END == event) { } else __assert_fail("NGHTTP3_HTTP_EVENT_HEADERS_END == event", __FILE__, 1187, __PRETTY_FUNCTION__); }));
  stream->rx.hstate = NGHTTP3_HTTP_STATE_RESP_HEADERS_END;
  return 0;
  case NGHTTP3_HTTP_STATE_RESP_HEADERS_END:
    switch (event) {
    case NGHTTP3_HTTP_EVENT_HEADERS_BEGIN:
      if (stream->rx.http.status_code == -1) {
        stream->rx.hstate = NGHTTP3_HTTP_STATE_RESP_HEADERS_BEGIN;
        return 0;
      }
    if ((stream->rx.http.flags & 128U) && stream->rx.http.status_code / 100 == 2) {
      return -601;
    }
    stream->rx.hstate = NGHTTP3_HTTP_STATE_RESP_TRAILERS_BEGIN;
    return 0;
    case NGHTTP3_HTTP_EVENT_DATA_BEGIN:
      if (stream->rx.http.flags & 8192U) {
        return -601;
      }
    stream->rx.hstate = NGHTTP3_HTTP_STATE_RESP_DATA_BEGIN;
    return 0;
    case NGHTTP3_HTTP_EVENT_MSG_END:
      rv = nghttp3_http_on_remote_end_stream(stream);
    if (rv != 0) {
      return rv;
    }
    stream->rx.hstate = NGHTTP3_HTTP_STATE_RESP_END;
    return 0;
    default:
      nghttp3_unreachable_fail("nghttp3_stream.c", 1217, __func__);
    }
  case NGHTTP3_HTTP_STATE_RESP_DATA_BEGIN:
    ((void)(sizeof(((NGHTTP3_HTTP_EVENT_DATA_END == event) ? 1 : 0))), __c_stmt_expr({ if (NGHTTP3_HTTP_EVENT_DATA_END == event) { } else __assert_fail("NGHTTP3_HTTP_EVENT_DATA_END == event", __FILE__, 1220, __PRETTY_FUNCTION__); }));
  stream->rx.hstate = NGHTTP3_HTTP_STATE_RESP_DATA_END;
  return 0;
  case NGHTTP3_HTTP_STATE_RESP_DATA_END:
    switch (event) {
    case NGHTTP3_HTTP_EVENT_DATA_BEGIN:
      stream->rx.hstate = NGHTTP3_HTTP_STATE_RESP_DATA_BEGIN;
    return 0;
    case NGHTTP3_HTTP_EVENT_HEADERS_BEGIN:
      if ((stream->rx.http.flags & 128U) && stream->rx.http.status_code / 100 == 2) {
        return -601;
      }
    stream->rx.hstate = NGHTTP3_HTTP_STATE_RESP_TRAILERS_BEGIN;
    return 0;
    case NGHTTP3_HTTP_EVENT_MSG_END:
      rv = nghttp3_http_on_remote_end_stream(stream);
    if (rv != 0) {
      return rv;
    }
    stream->rx.hstate = NGHTTP3_HTTP_STATE_RESP_END;
    return 0;
    default:
      nghttp3_unreachable_fail("nghttp3_stream.c", 1243, __func__);
    }
  case NGHTTP3_HTTP_STATE_RESP_TRAILERS_BEGIN:
    ((void)(sizeof(((NGHTTP3_HTTP_EVENT_HEADERS_END == event) ? 1 : 0))), __c_stmt_expr({ if (NGHTTP3_HTTP_EVENT_HEADERS_END == event) { } else __assert_fail("NGHTTP3_HTTP_EVENT_HEADERS_END == event", __FILE__, 1246, __PRETTY_FUNCTION__); }));
  stream->rx.hstate = NGHTTP3_HTTP_STATE_RESP_TRAILERS_END;
  return 0;
  case NGHTTP3_HTTP_STATE_RESP_TRAILERS_END:
    if (event != NGHTTP3_HTTP_EVENT_MSG_END) {
      return -601;
    }
  rv = nghttp3_http_on_remote_end_stream(stream);
  if (rv != 0) {
    return rv;
  }
  stream->rx.hstate = NGHTTP3_HTTP_STATE_RESP_END;
  return 0;
  case NGHTTP3_HTTP_STATE_RESP_END:
    return -601;
  default:
    nghttp3_unreachable_fail("nghttp3_stream.c", 1262, __func__);
  }
}

c_fn int nghttp3_stream_empty_headers_allowed(const nghttp3_stream * stream) {
  switch (stream->rx.hstate) {
  case NGHTTP3_HTTP_STATE_REQ_TRAILERS_BEGIN:
  case NGHTTP3_HTTP_STATE_RESP_TRAILERS_BEGIN:
    return 0;
  default:
    return -107;
  }
}

c_fn int nghttp3_stream_uni(int64_t stream_id) {
  return (stream_id & 2) != 0;
}

c_fn int nghttp3_client_stream_bidi(int64_t stream_id) {
  return (stream_id & 3) == 0;
}

c_fn int nghttp3_client_stream_uni(int64_t stream_id) {
  return (stream_id & 3) == 2;
}

c_fn int nghttp3_server_stream_uni(int64_t stream_id) {
  return (stream_id & 3) == 3;
}

c_tu_end streamTU

end Nghttp3.Lib.Stream
