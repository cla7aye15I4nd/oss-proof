import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp3.Lib.Tnode

open C99

c_tu_begin tnodeTU "lib/nghttp3_tnode.c"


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

c_fwd struct nghttp3_qpack_stream_context;

c_typedef struct nghttp3_qpack_stream_context nghttp3_qpack_stream_context;

c_fwd struct nghttp3_qpack_decoder;

c_typedef struct nghttp3_qpack_decoder nghttp3_qpack_decoder;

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

c_proto int nghttp3_pq_push(nghttp3_pq * pq, nghttp3_pq_entry * item);

c_proto nghttp3_pq_entry * nghttp3_pq_top(const nghttp3_pq * pq);

c_proto int nghttp3_pq_empty(const nghttp3_pq * pq);

c_proto size_t nghttp3_pq_size(const nghttp3_pq * pq);

c_proto void nghttp3_pq_remove(nghttp3_pq * pq, nghttp3_pq_entry * item);

c_struct nghttp3_tnode {
  nghttp3_pq_entry pe;
  int64_t id;
  uint64_t cycle;
  nghttp3_pri pri;
};

c_typedef struct nghttp3_tnode nghttp3_tnode;

c_proto void nghttp3_tnode_init(nghttp3_tnode * tnode, int64_t id);

c_proto void nghttp3_tnode_free(nghttp3_tnode * tnode);

c_proto void nghttp3_tnode_unschedule(nghttp3_tnode * tnode, nghttp3_pq * pq);

c_proto int nghttp3_tnode_schedule(nghttp3_tnode * tnode, nghttp3_pq * pq, uint64_t nwrite);

c_proto int nghttp3_tnode_is_scheduled(const nghttp3_tnode * tnode);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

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
  size_t uninterrupted_decoderlen;
  nghttp3_qpack_indexing_strat indexing_strat;
  uint8_t flags;
};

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
  size_t max_concurrent_streams;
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

c_fn void nghttp3_tnode_init(nghttp3_tnode * tnode, int64_t id) {
  *tnode = (nghttp3_tnode){ { (18446744073709551615UL) }, id, 0, { 3, 0 } };
}

c_fn void nghttp3_tnode_free(nghttp3_tnode * tnode) {
  (void)tnode;
}

c_fn static void tnode_unschedule(nghttp3_tnode * tnode, nghttp3_pq * pq) {
  ((void)(sizeof(((tnode->pe.index != (18446744073709551615UL)) ? 1 : 0))), __c_stmt_expr({ if (tnode->pe.index != (18446744073709551615UL)) { } else __assert_fail("tnode->pe.index != NGHTTP3_PQ_BAD_INDEX", __FILE__, 45, __PRETTY_FUNCTION__); }));
  nghttp3_pq_remove(pq, &tnode->pe);
  tnode->pe.index = (18446744073709551615UL);
}

c_fn void nghttp3_tnode_unschedule(nghttp3_tnode * tnode, nghttp3_pq * pq) {
  if (tnode->pe.index == (18446744073709551615UL)) {
    return;
  }
  tnode_unschedule(tnode, pq);
}

c_fn static uint64_t pq_get_first_cycle(const nghttp3_pq * pq) {
  nghttp3_tnode * top;
  if (nghttp3_pq_empty(pq)) {
    return 0;
  }
  top = ((nghttp3_tnode *)(void *)((char *)(nghttp3_pq_top(pq)) - __builtin_offsetof(nghttp3_tnode, pe)));
  return top->cycle;
}

c_fn int nghttp3_tnode_schedule(nghttp3_tnode * tnode, nghttp3_pq * pq, uint64_t nwrite) {
  uint64_t penalty = nwrite / 800;
  if (tnode->pe.index == (18446744073709551615UL)) {
    tnode->cycle = pq_get_first_cycle(pq) + ((nwrite == 0 || !tnode->pri.inc) ? 0 : nghttp3_max_unsigned_long_int((1), (penalty)));
  } else
    if (nwrite > 0) {
      if (!tnode->pri.inc || nghttp3_pq_size(pq) == 1) {
        return 0;
      }
      nghttp3_pq_remove(pq, &tnode->pe);
      tnode->pe.index = (18446744073709551615UL);
      tnode->cycle += nghttp3_max_unsigned_long_int((1), (penalty));
    } else {
      return 0;
    }
  return nghttp3_pq_push(pq, &tnode->pe);
}

c_fn int nghttp3_tnode_is_scheduled(const nghttp3_tnode * tnode) {
  return tnode->pe.index != (18446744073709551615UL);
}

c_tu_end tnodeTU

end Nghttp3.Lib.Tnode
