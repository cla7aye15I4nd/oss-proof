import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp3.Lib.Conn

open C99

c_tu_begin connTU "lib/nghttp3_conn.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef long __time_t;

c_typedef int __clockid_t;

c_typedef long __syscall_slong_t;

c_typedef __clockid_t clockid_t;

c_typedef __time_t time_t;

c_typedef __int32_t int32_t;

c_typedef __int64_t int64_t;

c_struct timespec {
  __time_t tv_sec;
  __syscall_slong_t tv_nsec;
};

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

c_proto const nghttp3_mem * nghttp3_mem_default(void);

c_struct nghttp3_vec {
  uint8_t * base;
  size_t len;
};

c_typedef struct nghttp3_vec nghttp3_vec;

c_fwd struct nghttp3_rcbuf;

c_typedef struct nghttp3_rcbuf nghttp3_rcbuf;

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

c_proto size_t nghttp3_buf_len(const nghttp3_buf * buf);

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

c_proto nghttp3_ssize nghttp3_qpack_encoder_read_decoder(nghttp3_qpack_encoder * encoder, const uint8_t * src, size_t srclen);

c_proto void nghttp3_qpack_encoder_set_max_dtable_capacity(nghttp3_qpack_encoder * encoder, size_t max_dtable_capacity);

c_proto void nghttp3_qpack_encoder_set_max_blocked_streams(nghttp3_qpack_encoder * encoder, size_t max_blocked_streams);

c_proto void nghttp3_qpack_encoder_set_indexing_strat(nghttp3_qpack_encoder * encoder, nghttp3_qpack_indexing_strat strat);

c_fwd struct nghttp3_qpack_stream_context;

c_typedef struct nghttp3_qpack_stream_context nghttp3_qpack_stream_context;

c_proto uint64_t nghttp3_qpack_stream_context_get_ricnt2(const nghttp3_qpack_stream_context * sctx);

c_proto void nghttp3_qpack_stream_context_reset(nghttp3_qpack_stream_context * sctx);

c_fwd struct nghttp3_qpack_decoder;

c_typedef struct nghttp3_qpack_decoder nghttp3_qpack_decoder;

c_proto nghttp3_ssize nghttp3_qpack_decoder_read_encoder(nghttp3_qpack_decoder * decoder, const uint8_t * src, size_t srclen);

c_proto uint64_t nghttp3_qpack_decoder_get_icnt(const nghttp3_qpack_decoder * decoder);

c_proto nghttp3_ssize nghttp3_qpack_decoder_read_request(nghttp3_qpack_decoder * decoder, nghttp3_qpack_stream_context * sctx, nghttp3_qpack_nv * nv, uint8_t * pflags, const uint8_t * src, size_t srclen, int fin);

c_proto int nghttp3_qpack_decoder_cancel_stream(nghttp3_qpack_decoder * decoder, int64_t stream_id);

c_proto void nghttp3_qpack_decoder_set_max_concurrent_streams(nghttp3_qpack_decoder * decoder, size_t max_concurrent_streams);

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

c_proto int nghttp3_conn_client_new_versioned(nghttp3_conn * * pconn, int callbacks_version, const nghttp3_callbacks * callbacks, int settings_version, const nghttp3_settings * settings, const nghttp3_mem * mem, void * conn_user_data);

c_proto int nghttp3_conn_server_new_versioned(nghttp3_conn * * pconn, int callbacks_version, const nghttp3_callbacks * callbacks, int settings_version, const nghttp3_settings * settings, const nghttp3_mem * mem, void * conn_user_data);

c_proto void nghttp3_conn_del(nghttp3_conn * conn);

c_proto int nghttp3_conn_bind_control_stream(nghttp3_conn * conn, int64_t stream_id);

c_proto int nghttp3_conn_bind_qpack_streams(nghttp3_conn * conn, int64_t qenc_stream_id, int64_t qdec_stream_id);

c_proto nghttp3_ssize nghttp3_conn_read_stream(nghttp3_conn * conn, int64_t stream_id, const uint8_t * src, size_t srclen, int fin);

c_proto nghttp3_ssize nghttp3_conn_read_stream2(nghttp3_conn * conn, int64_t stream_id, const uint8_t * src, size_t srclen, int fin, nghttp3_tstamp ts);

c_proto nghttp3_ssize nghttp3_conn_writev_stream(nghttp3_conn * conn, int64_t * pstream_id, int * pfin, nghttp3_vec * vec, size_t veccnt);

c_proto int nghttp3_conn_add_write_offset(nghttp3_conn * conn, int64_t stream_id, size_t n);

c_proto int nghttp3_conn_is_stream_flushed(const nghttp3_conn * conn, int64_t stream_id);

c_proto int nghttp3_conn_add_ack_offset(nghttp3_conn * conn, int64_t stream_id, uint64_t n);

c_proto int nghttp3_conn_update_ack_offset(nghttp3_conn * conn, int64_t stream_id, uint64_t offset);

c_proto void nghttp3_conn_block_stream(nghttp3_conn * conn, int64_t stream_id);

c_proto int nghttp3_conn_unblock_stream(nghttp3_conn * conn, int64_t stream_id);

c_proto int nghttp3_conn_is_stream_writable(nghttp3_conn * conn, int64_t stream_id);

c_proto int nghttp3_conn_is_stream_writable2(const nghttp3_conn * conn, int64_t stream_id);

c_proto void nghttp3_conn_shutdown_stream_write(nghttp3_conn * conn, int64_t stream_id);

c_proto int nghttp3_conn_shutdown_stream_read(nghttp3_conn * conn, int64_t stream_id);

c_proto int nghttp3_conn_resume_stream(nghttp3_conn * conn, int64_t stream_id);

c_proto int nghttp3_conn_close_stream(nghttp3_conn * conn, int64_t stream_id, uint64_t app_error_code);

c_proto int nghttp3_conn_close_stream2(nghttp3_conn * conn, uint32_t flags, int64_t stream_id, uint64_t rx_app_error_code, uint64_t tx_app_error_code);

c_proto void nghttp3_conn_set_max_client_streams_bidi(nghttp3_conn * conn, uint64_t max_streams);

c_proto void nghttp3_conn_set_max_concurrent_streams(nghttp3_conn * conn, size_t max_concurrent_streams);

c_typedef nghttp3_ssize (*nghttp3_read_data_callback)(nghttp3_conn *, int64_t, nghttp3_vec *, size_t, uint32_t *, void *, void *);

c_struct nghttp3_data_reader {
  nghttp3_read_data_callback read_data;
};

c_typedef struct nghttp3_data_reader nghttp3_data_reader;

c_proto int nghttp3_conn_submit_request(nghttp3_conn * conn, int64_t stream_id, const nghttp3_nv * nva, size_t nvlen, const nghttp3_data_reader * dr, void * stream_user_data);

c_proto int nghttp3_conn_submit_info(nghttp3_conn * conn, int64_t stream_id, const nghttp3_nv * nva, size_t nvlen);

c_proto int nghttp3_conn_submit_response(nghttp3_conn * conn, int64_t stream_id, const nghttp3_nv * nva, size_t nvlen, const nghttp3_data_reader * dr);

c_proto int nghttp3_conn_submit_trailers(nghttp3_conn * conn, int64_t stream_id, const nghttp3_nv * nva, size_t nvlen);

c_proto int nghttp3_conn_submit_shutdown_notice(nghttp3_conn * conn);

c_proto int nghttp3_conn_shutdown(nghttp3_conn * conn);

c_proto int nghttp3_conn_set_stream_user_data(nghttp3_conn * conn, int64_t stream_id, void * stream_user_data);

c_proto void * nghttp3_conn_get_stream_user_data(const nghttp3_conn * conn, int64_t stream_id);

c_proto uint64_t nghttp3_conn_get_frame_payload_left(nghttp3_conn * conn, int64_t stream_id);

c_proto uint64_t nghttp3_conn_get_frame_payload_left2(const nghttp3_conn * conn, int64_t stream_id);

c_struct nghttp3_pri {
  uint32_t urgency;
  uint8_t inc;
} c_aligned(8);

c_typedef struct nghttp3_pri nghttp3_pri;

c_proto int nghttp3_conn_get_stream_priority_versioned(nghttp3_conn * conn, int pri_version, nghttp3_pri * dest, int64_t stream_id);

c_proto int nghttp3_conn_get_stream_priority2_versioned(const nghttp3_conn * conn, int pri_version, nghttp3_pri * dest, int64_t stream_id);

c_proto int nghttp3_conn_set_client_stream_priority(nghttp3_conn * conn, int64_t stream_id, const uint8_t * data, size_t datalen);

c_proto int nghttp3_conn_set_server_stream_priority_versioned(nghttp3_conn * conn, int64_t stream_id, int pri_version, const nghttp3_pri * pri);

c_proto int nghttp3_conn_is_drained(nghttp3_conn * conn);

c_proto int nghttp3_conn_is_drained2(const nghttp3_conn * conn);

c_proto int nghttp3_err_is_fatal(int liberr);

c_proto void * nghttp3_mem_malloc(const nghttp3_mem * mem, size_t size);

c_proto void nghttp3_mem_free(const nghttp3_mem * mem, void * ptr);

c_proto void * nghttp3_mem_calloc(const nghttp3_mem * mem, size_t nmemb, size_t size);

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

c_proto void nghttp3_pq_pop(nghttp3_pq * pq);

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

c_proto void nghttp3_tnode_unschedule(nghttp3_tnode * tnode, nghttp3_pq * pq);

c_proto int nghttp3_tnode_schedule(nghttp3_tnode * tnode, nghttp3_pq * pq, uint64_t nwrite);

c_proto int nghttp3_tnode_is_scheduled(const nghttp3_tnode * tnode);

c_struct nghttp3_ringbuf {
  uint8_t * buf;
  const nghttp3_mem * mem;
  size_t nmemb;
  size_t size;
  size_t first;
  size_t len;
};

c_typedef struct nghttp3_ringbuf nghttp3_ringbuf;

c_proto void nghttp3_ringbuf_pop_front(nghttp3_ringbuf * rb);

c_proto void * nghttp3_ringbuf_get(nghttp3_ringbuf * rb, size_t offset);

c_fn static inline size_t nghttp3_ringbuf_len(const nghttp3_ringbuf * rb) {
  return rb->len;
}

c_proto void nghttp3_buf_wrap_init(nghttp3_buf * buf, uint8_t * src, size_t len);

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

c_proto int nghttp3_nva_copy(nghttp3_nv * * pnva, const nghttp3_nv * nva, size_t nvlen, const nghttp3_mem * mem);

c_proto void nghttp3_nva_del(nghttp3_nv * nva, const nghttp3_mem * mem);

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

c_proto void nghttp3_objalloc_free(nghttp3_objalloc * objalloc);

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

c_proto size_t nghttp3_ksl_len(const nghttp3_ksl * ksl);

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

c_proto void nghttp3_qpack_encoder_init(nghttp3_qpack_encoder * encoder, size_t hard_max_dtable_capacity, uint64_t seed, const nghttp3_mem * mem);

c_proto void nghttp3_qpack_encoder_free(nghttp3_qpack_encoder * encoder);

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

c_enum nghttp3_ctrl_stream_state {
  NGHTTP3_CTRL_STREAM_STATE_FRAME_TYPE,
  NGHTTP3_CTRL_STREAM_STATE_FRAME_LENGTH,
  NGHTTP3_CTRL_STREAM_STATE_SETTINGS,
  NGHTTP3_CTRL_STREAM_STATE_GOAWAY,
  NGHTTP3_CTRL_STREAM_STATE_MAX_PUSH_ID,
  NGHTTP3_CTRL_STREAM_STATE_IGN_FRAME,
  NGHTTP3_CTRL_STREAM_STATE_SETTINGS_ID,
  NGHTTP3_CTRL_STREAM_STATE_SETTINGS_VALUE,
  NGHTTP3_CTRL_STREAM_STATE_PRIORITY_UPDATE_PRI_ELEM_ID,
  NGHTTP3_CTRL_STREAM_STATE_PRIORITY_UPDATE,
  NGHTTP3_CTRL_STREAM_STATE_ORIGIN_ORIGIN_LEN,
  NGHTTP3_CTRL_STREAM_STATE_ORIGIN_ASCII_ORIGIN
};

c_enum nghttp3_req_stream_state {
  NGHTTP3_REQ_STREAM_STATE_FRAME_TYPE,
  NGHTTP3_REQ_STREAM_STATE_FRAME_LENGTH,
  NGHTTP3_REQ_STREAM_STATE_DATA,
  NGHTTP3_REQ_STREAM_STATE_HEADERS,
  NGHTTP3_REQ_STREAM_STATE_IGN_FRAME,
  NGHTTP3_REQ_STREAM_STATE_IGN_REST
};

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

c_struct nghttp3_gaptr {
  nghttp3_ksl gap;
  const nghttp3_mem * mem;
};

c_typedef struct nghttp3_gaptr nghttp3_gaptr;

c_proto void nghttp3_gaptr_drop_first_gap(nghttp3_gaptr * gaptr);

c_struct nghttp3_idtr {
  nghttp3_gaptr gap;
};

c_typedef struct nghttp3_idtr nghttp3_idtr;

c_proto void nghttp3_idtr_init(nghttp3_idtr * idtr, const nghttp3_mem * mem);

c_proto void nghttp3_idtr_free(nghttp3_idtr * idtr);

c_proto int nghttp3_idtr_open(nghttp3_idtr * idtr, int64_t stream_id);

c_struct nghttp3_ratelim {
  uint64_t burst;
  uint64_t rate;
  uint64_t tokens;
  uint64_t carry;
  nghttp3_tstamp ts;
};

c_typedef struct nghttp3_ratelim nghttp3_ratelim;

c_proto void nghttp3_ratelim_init(nghttp3_ratelim * rlim, uint64_t burst, uint64_t rate, nghttp3_tstamp ts);

c_proto int nghttp3_ratelim_drain(nghttp3_ratelim * rlim, uint64_t n, nghttp3_tstamp ts);

c_struct nghttp3_chunk {
  nghttp3_opl_entry oplent;
};

c_typedef struct nghttp3_chunk nghttp3_chunk;

c_fn static inline void nghttp3_objalloc_chunk_init(nghttp3_objalloc * objalloc, size_t nmemb, const nghttp3_mem * mem) {
  nghttp3_objalloc_init(objalloc, (((sizeof(nghttp3_chunk)) + 15U) & ~(size_t)15U) * nmemb, mem);
}

c_proto nghttp3_chunk * nghttp3_objalloc_chunk_get(nghttp3_objalloc * objalloc);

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

c_proto nghttp3_stream * nghttp3_conn_find_stream(const nghttp3_conn * conn, int64_t stream_id);

c_proto int nghttp3_conn_create_stream(nghttp3_conn * conn, nghttp3_stream * * pstream, int64_t stream_id);

c_proto nghttp3_ssize nghttp3_conn_read_bidi(nghttp3_conn * conn, size_t * pnproc, nghttp3_stream * stream, const uint8_t * src, size_t srclen, int fin, nghttp3_tstamp ts);

c_proto nghttp3_ssize nghttp3_conn_read_uni(nghttp3_conn * conn, nghttp3_stream * stream, const uint8_t * src, size_t srclen, int fin, nghttp3_tstamp ts);

c_proto nghttp3_ssize nghttp3_conn_read_control(nghttp3_conn * conn, nghttp3_stream * stream, const uint8_t * src, size_t srclen, nghttp3_tstamp ts);

c_proto nghttp3_ssize nghttp3_conn_read_qpack_encoder(nghttp3_conn * conn, const uint8_t * src, size_t srclen, nghttp3_tstamp ts);

c_proto nghttp3_ssize nghttp3_conn_read_qpack_decoder(nghttp3_conn * conn, const uint8_t * src, size_t srclen);

c_proto int nghttp3_conn_on_data(nghttp3_conn * conn, nghttp3_stream * stream, const uint8_t * data, size_t datalen);

c_proto int nghttp3_conn_on_priority_update(nghttp3_conn * conn, const nghttp3_frame_priority_update * fr);

c_proto nghttp3_ssize nghttp3_conn_on_headers(nghttp3_conn * conn, nghttp3_stream * stream, const uint8_t * data, size_t datalen, int fin, nghttp3_tstamp ts);

c_proto int nghttp3_conn_on_settings_entry_received(nghttp3_conn * conn, const nghttp3_frame_settings * fr);

c_proto int nghttp3_conn_qpack_blocked_streams_push(nghttp3_conn * conn, nghttp3_stream * stream);

c_proto void nghttp3_conn_qpack_blocked_streams_pop(nghttp3_conn * conn);

c_proto void nghttp3_conn_qpack_blocked_streams_remove(nghttp3_conn * conn, nghttp3_stream * stream);

c_proto int nghttp3_conn_schedule_stream(nghttp3_conn * conn, nghttp3_stream * stream);

c_proto int nghttp3_conn_ensure_stream_scheduled(nghttp3_conn * conn, nghttp3_stream * stream);

c_proto void nghttp3_conn_unschedule_stream(nghttp3_conn * conn, nghttp3_stream * stream);

c_proto int nghttp3_conn_reject_stream(nghttp3_conn * conn, nghttp3_stream * stream);

c_proto nghttp3_stream * nghttp3_conn_get_next_tx_stream(nghttp3_conn * conn);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, cold, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

c_pp "extern int clock_gettime(clockid_t, struct timespec *) __attribute__((nothrow, nonnull(2)));"
c_proto extern int clock_gettime(clockid_t __clock_id, struct timespec * __tp);

c_proto uint64_t nghttp3_ord_stream_id(int64_t stream_id);

c_proto int nghttp3_http_on_header(nghttp3_http_state * http, const nghttp3_qpack_nv * nv, int request, int trailers, int connect_protocol);

c_proto int nghttp3_http_on_request_headers(nghttp3_http_state * http);

c_proto int nghttp3_http_on_response_headers(nghttp3_http_state * http);

c_proto int nghttp3_http_on_data_chunk(nghttp3_stream * stream, size_t n);

c_proto void nghttp3_http_record_request_method(nghttp3_stream * stream, const nghttp3_nv * nva, size_t nvlen);

c_proto int nghttp3_http_parse_priority(nghttp3_pri * dest, const uint8_t * value, size_t len);

c_proto int nghttp3_pri_eq(const nghttp3_pri * a, const nghttp3_pri * b);

c_pp "void nghttp3_unreachable_fail(const char *, int, const char *) __attribute__((noreturn));"
c_proto void nghttp3_unreachable_fail(const char * file, int line, const char * func);

c_proto const nghttp3_settings * nghttp3_settings_convert_to_latest(nghttp3_settings * dest, int settings_version, const nghttp3_settings * src);

c_proto const nghttp3_callbacks * nghttp3_callbacks_convert_to_latest(nghttp3_callbacks * dest, int callbacks_version, const nghttp3_callbacks * src);

c_fn nghttp3_chunk * nghttp3_objalloc_chunk_get(nghttp3_objalloc * objalloc) {
  nghttp3_opl_entry * oplent = nghttp3_opl_pop(&objalloc->opl);
  nghttp3_chunk * obj;
  int rv;
  if (!oplent) {
    rv = nghttp3_balloc_get(&objalloc->balloc, (void * *)&obj, (sizeof(nghttp3_chunk)));
    if (rv != 0) {
      return ((void *)0);
    }
    return obj;
  }
  return ((nghttp3_chunk *)(void *)((char *)(oplent) - __builtin_offsetof(nghttp3_chunk, oplent)));
}

c_fn nghttp3_chunk * nghttp3_objalloc_chunk_len_get(nghttp3_objalloc * objalloc, size_t len) {
  nghttp3_opl_entry * oplent = nghttp3_opl_pop(&objalloc->opl);
  nghttp3_chunk * obj;
  int rv;
  if (!oplent) {
    rv = nghttp3_balloc_get(&objalloc->balloc, (void * *)&obj, len);
    if (rv != 0) {
      return ((void *)0);
    }
    return obj;
  }
  return ((nghttp3_chunk *)(void *)((char *)(oplent) - __builtin_offsetof(nghttp3_chunk, oplent)));
}

c_fn static int conn_remote_stream_uni(const nghttp3_conn * conn, int64_t stream_id) {
  if (conn->server) {
    return (stream_id & 3) == 2;
  }
  return (stream_id & 3) == 3;
}

c_fn static int conn_call_begin_headers(nghttp3_conn * conn, nghttp3_stream * stream) {
  int rv;
  if (!conn->callbacks.begin_headers) {
    return 0;
  }
  rv = conn->callbacks.begin_headers(conn, stream->node.id, conn->user_data, stream->user_data);
  if (rv != 0) {
    return -902;
  }
  return 0;
}

c_fn static int conn_call_end_headers(nghttp3_conn * conn, nghttp3_stream * stream, int fin) {
  int rv;
  if (!conn->callbacks.end_headers) {
    return 0;
  }
  rv = conn->callbacks.end_headers(conn, stream->node.id, fin, conn->user_data, stream->user_data);
  if (rv != 0) {
    return -902;
  }
  return 0;
}

c_fn static int conn_call_begin_trailers(nghttp3_conn * conn, nghttp3_stream * stream) {
  int rv;
  if (!conn->callbacks.begin_trailers) {
    return 0;
  }
  rv = conn->callbacks.begin_trailers(conn, stream->node.id, conn->user_data, stream->user_data);
  if (rv != 0) {
    return -902;
  }
  return 0;
}

c_fn static int conn_call_end_trailers(nghttp3_conn * conn, nghttp3_stream * stream, int fin) {
  int rv;
  if (!conn->callbacks.end_trailers) {
    return 0;
  }
  rv = conn->callbacks.end_trailers(conn, stream->node.id, fin, conn->user_data, stream->user_data);
  if (rv != 0) {
    return -902;
  }
  return 0;
}

c_fn static int conn_call_end_stream(nghttp3_conn * conn, nghttp3_stream * stream) {
  int rv;
  if (!conn->callbacks.end_stream) {
    return 0;
  }
  rv = conn->callbacks.end_stream(conn, stream->node.id, conn->user_data, stream->user_data);
  if (rv != 0) {
    return -902;
  }
  return 0;
}

c_fn static int conn_call_stop_sending(nghttp3_conn * conn, nghttp3_stream * stream, uint64_t app_error_code) {
  int rv;
  if (!conn->callbacks.stop_sending) {
    return 0;
  }
  rv = conn->callbacks.stop_sending(conn, stream->node.id, app_error_code, conn->user_data, stream->user_data);
  if (rv != 0) {
    return -902;
  }
  return 0;
}

c_fn static int conn_call_reset_stream(nghttp3_conn * conn, nghttp3_stream * stream, uint64_t app_error_code) {
  int rv;
  if (!conn->callbacks.reset_stream) {
    return 0;
  }
  rv = conn->callbacks.reset_stream(conn, stream->node.id, app_error_code, conn->user_data, stream->user_data);
  if (rv != 0) {
    return -902;
  }
  return 0;
}

c_fn static int conn_call_deferred_consume(nghttp3_conn * conn, nghttp3_stream * stream, size_t nconsumed) {
  int rv;
  if (nconsumed == 0 || !conn->callbacks.deferred_consume) {
    return 0;
  }
  rv = conn->callbacks.deferred_consume(conn, stream->node.id, nconsumed, conn->user_data, stream->user_data);
  if (rv != 0) {
    return -902;
  }
  return 0;
}

c_fn static int conn_call_recv_settings(nghttp3_conn * conn) {
  int rv;
  if (!conn->callbacks.recv_settings2) {
    if (!conn->callbacks.recv_settings) {
      return 0;
    }
    rv = conn->callbacks.recv_settings(conn, &(nghttp3_settings){
  conn->remote.settings.max_field_section_size, conn->remote.settings.qpack_max_dtable_capacity, 0, conn->remote.settings.qpack_blocked_streams, conn->remote.settings.enable_connect_protocol, conn->remote.settings.h3_datagram, 0, 0,
  0, 0
}, conn->user_data);
    if (rv != 0) {
      return -902;
    }
    return 0;
  }
  rv = conn->callbacks.recv_settings2(conn, &conn->remote.settings, conn->user_data);
  if (rv != 0) {
    return -902;
  }
  return 0;
}

c_fn static int conn_call_recv_origin(nghttp3_conn * conn, const uint8_t * origin, size_t originlen) {
  if (!conn->callbacks.recv_origin) {
    return 0;
  }
  if (conn->callbacks.recv_origin(conn, origin, originlen, conn->user_data) != 0) {
    return -902;
  }
  return 0;
}

c_fn static int conn_call_end_origin(nghttp3_conn * conn) {
  if (!conn->callbacks.end_origin) {
    return 0;
  }
  if (conn->callbacks.end_origin(conn, conn->user_data) != 0) {
    return -902;
  }
  return 0;
}

c_fn static int conn_glitch_ratelim_drain(nghttp3_conn * conn, uint64_t n, nghttp3_tstamp ts) {
  if (ts == (18446744073709551615UL)) {
    return 0;
  }
  return nghttp3_ratelim_drain(&conn->glitch_rlim, n, ts);
}

c_fn static int ricnt_less(const nghttp3_pq_entry * lhsx, const nghttp3_pq_entry * rhsx) {
  nghttp3_stream * lhs = ((nghttp3_stream *)(void *)((char *)(lhsx) - __builtin_offsetof(nghttp3_stream, qpack_blocked_pe)));
  nghttp3_stream * rhs = ((nghttp3_stream *)(void *)((char *)(rhsx) - __builtin_offsetof(nghttp3_stream, qpack_blocked_pe)));
  return lhs->qpack_sctx.ricnt < rhs->qpack_sctx.ricnt;
}

c_fn static int cycle_less(const nghttp3_pq_entry * lhsx, const nghttp3_pq_entry * rhsx) {
  const nghttp3_tnode * lhs = ((nghttp3_tnode *)(void *)((char *)(lhsx) - __builtin_offsetof(nghttp3_tnode, pe)));
  const nghttp3_tnode * rhs = ((nghttp3_tnode *)(void *)((char *)(rhsx) - __builtin_offsetof(nghttp3_tnode, pe)));
  if (lhs->cycle == rhs->cycle) {
    return lhs->id < rhs->id;
  }
  return rhs->cycle - lhs->cycle <= (1ULL << 24);
}

c_fn static uint64_t internal_seed_fallback(void) {
  time_t t;
  t = time(((void *)0));
  if (t == -1) {
    return 0;
  }
  return (uint64_t)t * 1000000000;
}

c_fn static uint64_t internal_seed(void) {
  struct timespec tp;
  int rv;
  rv = clock_gettime(1, &tp);
  if (rv == -1) {
    return internal_seed_fallback();
  }
  return (uint64_t)tp.tv_sec * 1000000000 + (uint64_t)tp.tv_nsec;
}

c_fn static int conn_new(nghttp3_conn * * pconn, int server, int callbacks_version, const nghttp3_callbacks * callbacks, int settings_version, const nghttp3_settings * settings, const nghttp3_mem * mem, void * user_data) {
  nghttp3_conn * conn;
  nghttp3_settings settings_latest;
  nghttp3_callbacks callbacks_latest;
  uint64_t map_seed;
  size_t i;
  (void)callbacks_version;
  settings = nghttp3_settings_convert_to_latest(&settings_latest, settings_version, settings);
  callbacks = nghttp3_callbacks_convert_to_latest(&callbacks_latest, callbacks_version, callbacks);
  ((void)(sizeof(((settings->max_field_section_size <= ((1ULL << 62) - 1)) ? 1 : 0))), __c_stmt_expr({ if (settings->max_field_section_size <= ((1ULL << 62) - 1)) { } else __assert_fail("settings->max_field_section_size <= NGHTTP3_VARINT_MAX", __FILE__, 345, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((settings->qpack_max_dtable_capacity <= ((1ULL << 62) - 1)) ? 1 : 0))), __c_stmt_expr({ if (settings->qpack_max_dtable_capacity <= ((1ULL << 62) - 1)) { } else __assert_fail("settings->qpack_max_dtable_capacity <= NGHTTP3_VARINT_MAX", __FILE__, 346, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((settings->qpack_encoder_max_dtable_capacity <= ((1ULL << 62) - 1)) ? 1 : 0))), __c_stmt_expr({ if (settings->qpack_encoder_max_dtable_capacity <= ((1ULL << 62) - 1)) { } else __assert_fail("settings->qpack_encoder_max_dtable_capacity <= NGHTTP3_VARINT_MAX", __FILE__, 347, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((settings->qpack_blocked_streams <= ((1ULL << 62) - 1)) ? 1 : 0))), __c_stmt_expr({ if (settings->qpack_blocked_streams <= ((1ULL << 62) - 1)) { } else __assert_fail("settings->qpack_blocked_streams <= NGHTTP3_VARINT_MAX", __FILE__, 348, __PRETTY_FUNCTION__); }));
  if (mem == ((void *)0)) {
    mem = nghttp3_mem_default();
  }
  conn = nghttp3_mem_calloc(mem, 1, (sizeof(nghttp3_conn)));
  if (conn == ((void *)0)) {
    return -901;
  }
  nghttp3_objalloc_init(&conn->out_chunk_objalloc, 256 * 16, mem);
  nghttp3_objalloc_stream_init(&conn->stream_objalloc, 8, mem);
  if (callbacks->rand) {
    callbacks->rand((uint8_t *)&map_seed, (sizeof((map_seed))));
  } else {
    map_seed = internal_seed();
  }
  nghttp3_map_init(&conn->streams, map_seed, mem);
  nghttp3_qpack_decoder_init(&conn->qdec, settings->qpack_max_dtable_capacity, settings->qpack_blocked_streams, mem);
  nghttp3_qpack_encoder_init(&conn->qenc, settings->qpack_encoder_max_dtable_capacity, ++map_seed, mem);
  nghttp3_qpack_encoder_set_indexing_strat(&conn->qenc, settings->qpack_indexing_strat);
  nghttp3_pq_init(&conn->qpack_blocked_streams, ricnt_less, mem);
  for (i = 0; i < (7 + 1); ++i) {
    nghttp3_pq_init(&conn->sched[i].spq, cycle_less, mem);
  }
  nghttp3_idtr_init(&conn->remote.bidi.idtr, mem);
  nghttp3_ratelim_init(&conn->glitch_rlim, settings->glitch_ratelim_burst, settings->glitch_ratelim_rate, 0);
  conn->callbacks = *callbacks;
  conn->local.settings = *settings;
  if (server) {
    if (settings->origin_list) {
      conn->local.settings.origin_list = &conn->local.origin_list;
      conn->local.origin_list = *settings->origin_list;
    }
  } else {
    conn->local.settings.enable_connect_protocol = 0;
    conn->local.settings.origin_list = ((void *)0);
  }
  conn->remote.settings.max_field_section_size = ((1ULL << 62) - 1);
  conn->remote.bidi.max_concurrent_streams = (18446744073709551615UL);
  conn->mem = mem;
  conn->user_data = user_data;
  conn->server = server;
  conn->rx.goaway_id = ((1ULL << 62) - 1) + 1;
  conn->tx.goaway_id = ((1ULL << 62) - 1) + 1;
  conn->rx.max_stream_id_bidi = -4;
  nghttp3_buf_init(&conn->tx.qpack.rbuf);
  nghttp3_buf_init(&conn->tx.qpack.ebuf);
  *pconn = conn;
  return 0;
}

c_fn int nghttp3_conn_client_new_versioned(nghttp3_conn * * pconn, int callbacks_version, const nghttp3_callbacks * callbacks, int settings_version, const nghttp3_settings * settings, const nghttp3_mem * mem, void * user_data) {
  int rv;
  rv = conn_new(pconn, 0, callbacks_version, callbacks, settings_version, settings, mem, user_data);
  if (rv != 0) {
    return rv;
  }
  return 0;
}

c_fn int nghttp3_conn_server_new_versioned(nghttp3_conn * * pconn, int callbacks_version, const nghttp3_callbacks * callbacks, int settings_version, const nghttp3_settings * settings, const nghttp3_mem * mem, void * user_data) {
  int rv;
  rv = conn_new(pconn, 1, callbacks_version, callbacks, settings_version, settings, mem, user_data);
  if (rv != 0) {
    return rv;
  }
  return 0;
}

c_fn static int free_stream(void * data, void * ptr) {
  nghttp3_stream * stream = data;
  (void)ptr;
  nghttp3_stream_del(stream);
  return 0;
}

c_fn void nghttp3_conn_del(nghttp3_conn * conn) {
  size_t i;
  if (conn == ((void *)0)) {
    return;
  }
  nghttp3_buf_free(&conn->tx.qpack.ebuf, conn->mem);
  nghttp3_buf_free(&conn->tx.qpack.rbuf, conn->mem);
  nghttp3_idtr_free(&conn->remote.bidi.idtr);
  for (i = 0; i < (7 + 1); ++i) {
    nghttp3_pq_free(&conn->sched[i].spq);
  }
  nghttp3_pq_free(&conn->qpack_blocked_streams);
  nghttp3_qpack_encoder_free(&conn->qenc);
  nghttp3_qpack_decoder_free(&conn->qdec);
  nghttp3_map_each(&conn->streams, free_stream, ((void *)0));
  nghttp3_map_free(&conn->streams);
  nghttp3_objalloc_free(&conn->stream_objalloc);
  nghttp3_objalloc_free(&conn->out_chunk_objalloc);
  nghttp3_mem_free(conn->mem, conn->rx.originbuf);
  nghttp3_mem_free(conn->mem, conn);
}

c_fn static int conn_bidi_idtr_open(nghttp3_conn * conn, int64_t stream_id) {
  int rv;
  rv = nghttp3_idtr_open(&conn->remote.bidi.idtr, stream_id);
  if (rv != 0) {
    return rv;
  }
  if (nghttp3_ksl_len(&conn->remote.bidi.idtr.gap.gap) > 32) {
    nghttp3_gaptr_drop_first_gap(&conn->remote.bidi.idtr.gap);
  }
  return 0;
}

c_fn nghttp3_ssize nghttp3_conn_read_stream(nghttp3_conn * conn, int64_t stream_id, const uint8_t * src, size_t srclen, int fin) {
  return nghttp3_conn_read_stream2(conn, stream_id, src, srclen, fin, (18446744073709551615UL));
}

c_fn nghttp3_ssize nghttp3_conn_read_stream2(nghttp3_conn * conn, int64_t stream_id, const uint8_t * src, size_t srclen, int fin, nghttp3_tstamp ts) {
  nghttp3_stream * stream;
  size_t bidi_nproc;
  int rv;
  ((void)(sizeof(((stream_id >= 0) ? 1 : 0))), __c_stmt_expr({ if (stream_id >= 0) { } else __assert_fail("stream_id >= 0", __FILE__, 522, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((stream_id <= (int64_t)((1ULL << 62) - 1)) ? 1 : 0))), __c_stmt_expr({ if (stream_id <= (int64_t)((1ULL << 62) - 1)) { } else __assert_fail("stream_id <= (int64_t)NGHTTP3_MAX_VARINT", __FILE__, 523, __PRETTY_FUNCTION__); }));
  stream = nghttp3_conn_find_stream(conn, stream_id);
  if (stream == ((void *)0)) {
    if (conn->server) {
      if (nghttp3_client_stream_bidi(stream_id)) {
        rv = conn_bidi_idtr_open(conn, stream_id);
        if (rv != 0) {
          if (nghttp3_err_is_fatal(rv)) {
            return rv;
          }
        }
        conn->rx.max_stream_id_bidi = nghttp3_max_long_int((conn->rx.max_stream_id_bidi), (stream_id));
        rv = nghttp3_conn_create_stream(conn, &stream, stream_id);
        if (rv != 0) {
          return rv;
        }
        if ((conn->flags & 64U) && conn->tx.goaway_id <= stream_id) {
          if (conn_glitch_ratelim_drain(conn, 1, ts) != 0) {
            return -610;
          }
          stream->rstate.state = NGHTTP3_REQ_STREAM_STATE_IGN_REST;
          rv = nghttp3_conn_reject_stream(conn, stream);
          if (rv != 0) {
            return rv;
          }
        }
      } else
        if (!nghttp3_client_stream_uni(stream_id)) {
          return -609;
        } else {
          if (srclen == 0 && fin) {
            if (conn_glitch_ratelim_drain(conn, 1, ts) != 0) {
              return -610;
            }
            return 0;
          }
          rv = nghttp3_conn_create_stream(conn, &stream, stream_id);
          if (rv != 0) {
            return rv;
          }
        }
      stream->rx.hstate = NGHTTP3_HTTP_STATE_REQ_INITIAL;
    } else
      if (nghttp3_server_stream_uni(stream_id)) {
        if (srclen == 0 && fin) {
          if (conn_glitch_ratelim_drain(conn, 1, ts) != 0) {
            return -610;
          }
          return 0;
        }
        rv = nghttp3_conn_create_stream(conn, &stream, stream_id);
        if (rv != 0) {
          return rv;
        }
        stream->rx.hstate = NGHTTP3_HTTP_STATE_RESP_INITIAL;
      } else {
        return -609;
      }
  } else
    if (conn->server) {
      ((void)(sizeof(((nghttp3_client_stream_bidi(stream_id) || nghttp3_client_stream_uni(stream_id)) ? 1 : 0))), __c_stmt_expr({ if (nghttp3_client_stream_bidi(stream_id) || nghttp3_client_stream_uni(stream_id)) { } else __assert_fail("nghttp3_client_stream_bidi(stream_id) || nghttp3_client_stream_uni(stream_id)", __FILE__, 614, __PRETTY_FUNCTION__); }));
    } else {
      ((void)(sizeof(((nghttp3_client_stream_bidi(stream_id) || nghttp3_server_stream_uni(stream_id)) ? 1 : 0))), __c_stmt_expr({ if (nghttp3_client_stream_bidi(stream_id) || nghttp3_server_stream_uni(stream_id)) { } else __assert_fail("nghttp3_client_stream_bidi(stream_id) || nghttp3_server_stream_uni(stream_id)", __FILE__, 617, __PRETTY_FUNCTION__); }));
    }
  if (srclen == 0 && !fin) {
    return 0;
  }
  if (fin) {
    stream->flags |= 32U;
  }
  if (nghttp3_stream_uni(stream_id)) {
    return nghttp3_conn_read_uni(conn, stream, src, srclen, fin, ts);
  }
  return nghttp3_conn_read_bidi(conn, &bidi_nproc, stream, src, srclen, fin, ts);
}

c_fn static nghttp3_ssize conn_read_type(nghttp3_conn * conn, nghttp3_stream * stream, const uint8_t * src, size_t srclen, int fin) {
  nghttp3_stream_read_state * rstate = &stream->rstate;
  nghttp3_varint_read_state * rvint = &rstate->rvint;
  nghttp3_ssize nread;
  uint64_t stream_type;
  ((void)(sizeof(((srclen) ? 1 : 0))), __c_stmt_expr({ if (srclen) { } else __assert_fail("srclen", __FILE__, 644, __PRETTY_FUNCTION__); }));
  nread = nghttp3_read_varint(rvint, src, src + srclen, fin);
  if (nread < 0) {
    return -606;
  }
  if (rvint->left) {
    return nread;
  }
  stream_type = rvint->acc;
  nghttp3_varint_read_state_reset(rvint);
  switch (stream_type) {
  case 0U:
    if (conn->flags & 2U) {
      return -609;
    }
  conn->flags |= 2U;
  stream->type = 0U;
  rstate->state = NGHTTP3_CTRL_STREAM_STATE_FRAME_TYPE;
  break;
  case 1U:
    return -609;
  case 2U:
    if (conn->flags & 4U) {
      return -609;
    }
  conn->flags |= 4U;
  stream->type = 2U;
  break;
  case 3U:
    if (conn->flags & 8U) {
      return -609;
    }
  conn->flags |= 8U;
  stream->type = 3U;
  break;
  default:
    stream->type = (18446744073709551615UL);
  break;
  }
  stream->flags |= 1U;
  return nread;
}

c_proto static int conn_delete_stream(nghttp3_conn * conn, nghttp3_stream * stream, uint32_t flags, uint64_t rx_app_error_code, uint64_t tx_app_error_code);

c_fn nghttp3_ssize nghttp3_conn_read_uni(nghttp3_conn * conn, nghttp3_stream * stream, const uint8_t * src, size_t srclen, int fin, nghttp3_tstamp ts) {
  nghttp3_ssize nread = 0;
  nghttp3_ssize nconsumed = 0;
  int rv;
  ((void)(sizeof(((srclen || fin) ? 1 : 0))), __c_stmt_expr({ if (srclen || fin) { } else __assert_fail("srclen || fin", __FILE__, 704, __PRETTY_FUNCTION__); }));
  if (!(stream->flags & 1U)) {
    if (srclen == 0 && fin) {
      if (stream->rstate.rvint.left) {
        return -606;
      }
      if (conn_glitch_ratelim_drain(conn, 1, ts) != 0) {
        return -610;
      }
      return conn_delete_stream(conn, stream, 0U, 0, 0);
    }
    nread = conn_read_type(conn, stream, src, srclen, fin);
    if (nread < 0) {
      return (int)nread;
    }
    if (!(stream->flags & 1U)) {
      ((void)(sizeof((((size_t)nread == srclen) ? 1 : 0))), __c_stmt_expr({ if ((size_t)nread == srclen) { } else __assert_fail("(size_t)nread == srclen", __FILE__, 729, __PRETTY_FUNCTION__); }));
      return (nghttp3_ssize)srclen;
    }
    src += nread;
    srclen -= (size_t)nread;
    if (stream->type == (18446744073709551615UL)) {
      if (conn_glitch_ratelim_drain(conn, 1, ts) != 0) {
        return -610;
      }
      if (!fin) {
        rv = conn_call_stop_sending(conn, stream, 259);
        if (rv != 0) {
          return rv;
        }
      }
    }
    if (srclen == 0) {
      return nread;
    }
  }
  switch (stream->type) {
  case 0U:
    if (fin) {
      return -605;
    }
  nconsumed = nghttp3_conn_read_control(conn, stream, src, srclen, ts);
  break;
  case 2U:
    if (fin) {
      return -605;
    }
  nconsumed = nghttp3_conn_read_qpack_encoder(conn, src, srclen, ts);
  break;
  case 3U:
    if (fin) {
      return -605;
    }
  nconsumed = nghttp3_conn_read_qpack_decoder(conn, src, srclen);
  break;
  case (18446744073709551615UL):
    nconsumed = (nghttp3_ssize)srclen;
  break;
  default:
    nghttp3_unreachable_fail("nghttp3_conn.c", 779, __func__);
  }
  if (nconsumed < 0) {
    return nconsumed;
  }
  return nread + nconsumed;
}

c_fn static void conn_reset_rx_originlen(nghttp3_conn * conn) {
  conn->rx.originlen_offset = 0;
  conn->rx.originlen = 0;
}

c_fn static int frame_fin(const nghttp3_stream_read_state * rstate, size_t len) {
  return len >= rstate->left;
}

c_fn nghttp3_ssize nghttp3_conn_read_control(nghttp3_conn * conn, nghttp3_stream * stream, const uint8_t * src, size_t srclen, nghttp3_tstamp ts) {
  const uint8_t * p = src;
  const uint8_t * end = src + srclen;
  int rv;
  nghttp3_stream_read_state * rstate = &stream->rstate;
  nghttp3_varint_read_state * rvint = &rstate->rvint;
  nghttp3_ssize nread;
  size_t nconsumed = 0;
  int busy = 0;
  size_t len;
  const uint8_t * pri_field_value = ((void *)0);
  size_t pri_field_valuelen = 0;
  ((void)(sizeof(((srclen) ? 1 : 0))), __c_stmt_expr({ if (srclen) { } else __assert_fail("srclen", __FILE__, 813, __PRETTY_FUNCTION__); }));
  for (; p != end || busy; ) {
    busy = 0;
    switch (rstate->state) {
    case NGHTTP3_CTRL_STREAM_STATE_FRAME_TYPE:
      ((void)(sizeof(((end - p > 0) ? 1 : 0))), __c_stmt_expr({ if (end - p > 0) { } else __assert_fail("end - p > 0", __FILE__, 819, __PRETTY_FUNCTION__); }));
    nread = nghttp3_read_varint(rvint, p, end, 0);
    if (nread < 0) {
      return -606;
    }
    p += nread;
    nconsumed += (size_t)nread;
    if (rvint->left) {
      return (nghttp3_ssize)nconsumed;
    }
    rstate->fr.hd.type = rvint->acc;
    nghttp3_varint_read_state_reset(rvint);
    rstate->state = NGHTTP3_CTRL_STREAM_STATE_FRAME_LENGTH;
    if (p == end) {
      return (nghttp3_ssize)nconsumed;
    }
    case NGHTTP3_CTRL_STREAM_STATE_FRAME_LENGTH:
      ((void)(sizeof(((end - p > 0) ? 1 : 0))), __c_stmt_expr({ if (end - p > 0) { } else __assert_fail("end - p > 0", __FILE__, 839, __PRETTY_FUNCTION__); }));
    nread = nghttp3_read_varint(rvint, p, end, 0);
    if (nread < 0) {
      return -602;
    }
    p += nread;
    nconsumed += (size_t)nread;
    if (rvint->left) {
      return (nghttp3_ssize)nconsumed;
    }
    rstate->left = rvint->acc;
    nghttp3_varint_read_state_reset(rvint);
    if (!(conn->flags & 1U)) {
      if (rstate->fr.hd.type != 4U) {
        return -603;
      }
      conn->flags |= 1U;
    } else
      if (rstate->fr.hd.type == 4U) {
        return -601;
      }
    switch (rstate->fr.hd.type) {
    case 4U:
      if (rstate->left == 0) {
        rv = conn_call_recv_settings(conn);
        if (rv != 0) {
          return rv;
        }
        nghttp3_stream_read_state_reset(rstate);
        break;
      }
    rstate->fr.settings.iv = &rstate->iv;
    rstate->state = NGHTTP3_CTRL_STREAM_STATE_SETTINGS;
    break;
    case 7U:
      if (rstate->left == 0) {
        return -602;
      }
    rstate->state = NGHTTP3_CTRL_STREAM_STATE_GOAWAY;
    break;
    case 13U:
      if (!conn->server) {
        return -601;
      }
    if (rstate->left == 0) {
      return -602;
    }
    rstate->state = NGHTTP3_CTRL_STREAM_STATE_MAX_PUSH_ID;
    break;
    case 984832U:
      if (!conn->server) {
        return -601;
      }
    if (rstate->left == 0) {
      return -602;
    }
    if (conn_glitch_ratelim_drain(conn, 1, ts) != 0) {
      return -610;
    }
    rstate->state = NGHTTP3_CTRL_STREAM_STATE_PRIORITY_UPDATE_PRI_ELEM_ID;
    break;
    case 984833U:
      return -607;
    case 12U:
      if (conn_glitch_ratelim_drain(conn, 1, ts) != 0) {
        return -610;
      }
    if (conn->server || (!conn->callbacks.recv_origin && !conn->callbacks.end_origin)) {
      busy = 1;
      rstate->state = NGHTTP3_CTRL_STREAM_STATE_IGN_FRAME;
      break;
    }
    if (rstate->left == 0) {
      rv = conn_call_end_origin(conn);
      if (rv != 0) {
        return rv;
      }
      nghttp3_stream_read_state_reset(rstate);
      break;
    }
    conn_reset_rx_originlen(conn);
    rstate->state = NGHTTP3_CTRL_STREAM_STATE_ORIGIN_ORIGIN_LEN;
    break;
    case 3U:
    case 0U:
    case 1U:
    case 5U:
    case 2U:
    case 6U:
    case 8U:
    case 9U:
      return -601;
    default:
      if (conn_glitch_ratelim_drain(conn, 1, ts) != 0) {
        return -610;
      }
    busy = 1;
    rstate->state = NGHTTP3_CTRL_STREAM_STATE_IGN_FRAME;
    break;
    }
    break;
    case NGHTTP3_CTRL_STREAM_STATE_SETTINGS:
      for (; ; ) {
        if (rstate->left == 0) {
          rv = conn_call_recv_settings(conn);
          if (rv != 0) {
            return rv;
          }
          nghttp3_stream_read_state_reset(rstate);
          break;
        }
        if (p == end) {
          return (nghttp3_ssize)nconsumed;
        }
        len = (size_t)nghttp3_min_unsigned_long_int((rstate->left), ((uint64_t)(end - p)));
        ((void)(sizeof(((len > 0) ? 1 : 0))), __c_stmt_expr({ if (len > 0) { } else __assert_fail("len > 0", __FILE__, 980, __PRETTY_FUNCTION__); }));
        nread = nghttp3_read_varint(rvint, p, p + len, frame_fin(rstate, len));
        if (nread < 0) {
          return -602;
        }
        p += nread;
        nconsumed += (size_t)nread;
        rstate->left -= (uint64_t)nread;
        if (rvint->left) {
          rstate->state = NGHTTP3_CTRL_STREAM_STATE_SETTINGS_ID;
          return (nghttp3_ssize)nconsumed;
        }
        rstate->fr.settings.iv[0].id = rvint->acc;
        nghttp3_varint_read_state_reset(rvint);
        if (rstate->left == 0) {
          return -602;
        }
        len -= (size_t)nread;
        if (len == 0) {
          rstate->state = NGHTTP3_CTRL_STREAM_STATE_SETTINGS_VALUE;
          break;
        }
        nread = nghttp3_read_varint(rvint, p, p + len, frame_fin(rstate, len));
        if (nread < 0) {
          return -602;
        }
        p += nread;
        nconsumed += (size_t)nread;
        rstate->left -= (uint64_t)nread;
        if (rvint->left) {
          rstate->state = NGHTTP3_CTRL_STREAM_STATE_SETTINGS_VALUE;
          return (nghttp3_ssize)nconsumed;
        }
        rstate->fr.settings.iv[0].value = rvint->acc;
        nghttp3_varint_read_state_reset(rvint);
        rv = nghttp3_conn_on_settings_entry_received(conn, &rstate->fr.settings);
        if (rv != 0) {
          return rv;
        }
      }
    break;
    case NGHTTP3_CTRL_STREAM_STATE_SETTINGS_ID:
      len = (size_t)nghttp3_min_unsigned_long_int((rstate->left), ((uint64_t)(end - p)));
    ((void)(sizeof(((len > 0) ? 1 : 0))), __c_stmt_expr({ if (len > 0) { } else __assert_fail("len > 0", __FILE__, 1031, __PRETTY_FUNCTION__); }));
    nread = nghttp3_read_varint(rvint, p, p + len, frame_fin(rstate, len));
    if (nread < 0) {
      return -602;
    }
    p += nread;
    nconsumed += (size_t)nread;
    rstate->left -= (uint64_t)nread;
    if (rvint->left) {
      return (nghttp3_ssize)nconsumed;
    }
    rstate->fr.settings.iv[0].id = rvint->acc;
    nghttp3_varint_read_state_reset(rvint);
    if (rstate->left == 0) {
      return -602;
    }
    rstate->state = NGHTTP3_CTRL_STREAM_STATE_SETTINGS_VALUE;
    if (p == end) {
      return (nghttp3_ssize)nconsumed;
    }
    case NGHTTP3_CTRL_STREAM_STATE_SETTINGS_VALUE:
      len = (size_t)nghttp3_min_unsigned_long_int((rstate->left), ((uint64_t)(end - p)));
    ((void)(sizeof(((len > 0) ? 1 : 0))), __c_stmt_expr({ if (len > 0) { } else __assert_fail("len > 0", __FILE__, 1058, __PRETTY_FUNCTION__); }));
    nread = nghttp3_read_varint(rvint, p, p + len, frame_fin(rstate, len));
    if (nread < 0) {
      return -602;
    }
    p += nread;
    nconsumed += (size_t)nread;
    rstate->left -= (uint64_t)nread;
    if (rvint->left) {
      return (nghttp3_ssize)nconsumed;
    }
    rstate->fr.settings.iv[0].value = rvint->acc;
    nghttp3_varint_read_state_reset(rvint);
    rv = nghttp3_conn_on_settings_entry_received(conn, &rstate->fr.settings);
    if (rv != 0) {
      return rv;
    }
    if (rstate->left) {
      rstate->state = NGHTTP3_CTRL_STREAM_STATE_SETTINGS;
      break;
    }
    rv = conn_call_recv_settings(conn);
    if (rv != 0) {
      return rv;
    }
    nghttp3_stream_read_state_reset(rstate);
    break;
    case NGHTTP3_CTRL_STREAM_STATE_GOAWAY:
      len = (size_t)nghttp3_min_unsigned_long_int((rstate->left), ((uint64_t)(end - p)));
    ((void)(sizeof(((len > 0) ? 1 : 0))), __c_stmt_expr({ if (len > 0) { } else __assert_fail("len > 0", __FILE__, 1092, __PRETTY_FUNCTION__); }));
    nread = nghttp3_read_varint(rvint, p, p + len, frame_fin(rstate, len));
    if (nread < 0) {
      return -602;
    }
    p += nread;
    nconsumed += (size_t)nread;
    rstate->left -= (uint64_t)nread;
    if (rvint->left) {
      return (nghttp3_ssize)nconsumed;
    }
    if (!conn->server && !nghttp3_client_stream_bidi((int64_t)rvint->acc)) {
      return -607;
    }
    if (conn->rx.goaway_id < (int64_t)rvint->acc) {
      return -607;
    }
    if ((conn->flags & 32U) && conn_glitch_ratelim_drain(conn, 1, ts) != 0) {
      return -610;
    }
    conn->flags |= 32U;
    conn->rx.goaway_id = (int64_t)rvint->acc;
    nghttp3_varint_read_state_reset(rvint);
    if (conn->callbacks.shutdown) {
      rv = conn->callbacks.shutdown(conn, conn->rx.goaway_id, conn->user_data);
      if (rv != 0) {
        return -902;
      }
    }
    nghttp3_stream_read_state_reset(rstate);
    break;
    case NGHTTP3_CTRL_STREAM_STATE_MAX_PUSH_ID:
      len = (size_t)nghttp3_min_unsigned_long_int((rstate->left), ((uint64_t)(end - p)));
    ((void)(sizeof(((len > 0) ? 1 : 0))), __c_stmt_expr({ if (len > 0) { } else __assert_fail("len > 0", __FILE__, 1137, __PRETTY_FUNCTION__); }));
    nread = nghttp3_read_varint(rvint, p, p + len, frame_fin(rstate, len));
    if (nread < 0) {
      return -602;
    }
    p += nread;
    nconsumed += (size_t)nread;
    rstate->left -= (uint64_t)nread;
    if (rvint->left) {
      return (nghttp3_ssize)nconsumed;
    }
    if (conn->local.uni.max_pushes > rvint->acc + 1) {
      return -602;
    }
    if (conn->local.uni.max_pushes && conn_glitch_ratelim_drain(conn, 1, ts) != 0) {
      return -610;
    }
    conn->local.uni.max_pushes = rvint->acc + 1;
    nghttp3_varint_read_state_reset(rvint);
    nghttp3_stream_read_state_reset(rstate);
    break;
    case NGHTTP3_CTRL_STREAM_STATE_PRIORITY_UPDATE_PRI_ELEM_ID:
      len = (size_t)nghttp3_min_unsigned_long_int((rstate->left), ((uint64_t)(end - p)));
    ((void)(sizeof(((len > 0) ? 1 : 0))), __c_stmt_expr({ if (len > 0) { } else __assert_fail("len > 0", __FILE__, 1171, __PRETTY_FUNCTION__); }));
    nread = nghttp3_read_varint(rvint, p, p + len, frame_fin(rstate, len));
    if (nread < 0) {
      return -602;
    }
    p += nread;
    nconsumed += (size_t)nread;
    rstate->left -= (uint64_t)nread;
    if (rvint->left) {
      return (nghttp3_ssize)nconsumed;
    }
    rstate->fr.priority_update.pri_elem_id = (int64_t)rvint->acc;
    nghttp3_varint_read_state_reset(rvint);
    if (rstate->left == 0) {
      rstate->fr.priority_update.pri = (nghttp3_pri){ 3, 0 };
      rv = nghttp3_conn_on_priority_update(conn, &rstate->fr.priority_update);
      if (rv != 0) {
        return rv;
      }
      nghttp3_stream_read_state_reset(rstate);
      break;
    }
    if (rstate->left > (sizeof((conn->rx.pri_fieldbuf)))) {
      rstate->state = NGHTTP3_CTRL_STREAM_STATE_IGN_FRAME;
      break;
    }
    conn->rx.pri_fieldbuflen = 0;
    rstate->state = NGHTTP3_CTRL_STREAM_STATE_PRIORITY_UPDATE;
    if (p == end) {
      return (nghttp3_ssize)nconsumed;
    }
    case NGHTTP3_CTRL_STREAM_STATE_PRIORITY_UPDATE:
      len = (size_t)nghttp3_min_unsigned_long_int((rstate->left), ((uint64_t)(end - p)));
    ((void)(sizeof(((len > 0) ? 1 : 0))), __c_stmt_expr({ if (len > 0) { } else __assert_fail("len > 0", __FILE__, 1221, __PRETTY_FUNCTION__); }));
    if (conn->rx.pri_fieldbuflen == 0 && rstate->left == len) {
      pri_field_value = p;
      pri_field_valuelen = len;
    } else {
      ((void)(sizeof(((len + conn->rx.pri_fieldbuflen <= (sizeof((conn->rx.pri_fieldbuf)))) ? 1 : 0))), __c_stmt_expr({ if (len + conn->rx.pri_fieldbuflen <= (sizeof((conn->rx.pri_fieldbuf)))) { } else __assert_fail("len + conn->rx.pri_fieldbuflen <= sizeof(conn->rx.pri_fieldbuf)", __FILE__, 1227, __PRETTY_FUNCTION__); }));
      memcpy(conn->rx.pri_fieldbuf + conn->rx.pri_fieldbuflen, p, len);
      conn->rx.pri_fieldbuflen += len;
      if (rstate->left == len) {
        pri_field_value = conn->rx.pri_fieldbuf;
        pri_field_valuelen = conn->rx.pri_fieldbuflen;
      }
    }
    p += len;
    nconsumed += len;
    rstate->left -= len;
    if (rstate->left) {
      return (nghttp3_ssize)nconsumed;
    }
    rstate->fr.priority_update.pri = (nghttp3_pri){ 3, 0 };
    if (nghttp3_http_parse_priority(&rstate->fr.priority_update.pri, pri_field_value, pri_field_valuelen) != 0) {
      return -606;
    }
    rv = nghttp3_conn_on_priority_update(conn, &rstate->fr.priority_update);
    if (rv != 0) {
      return rv;
    }
    nghttp3_stream_read_state_reset(rstate);
    break;
    case NGHTTP3_CTRL_STREAM_STATE_ORIGIN_ORIGIN_LEN:
      len = (size_t)nghttp3_min_unsigned_long_int((rstate->left), ((uint64_t)(end - p)));
    ((void)(sizeof(((len > 0) ? 1 : 0))), __c_stmt_expr({ if (len > 0) { } else __assert_fail("len > 0", __FILE__, 1267, __PRETTY_FUNCTION__); }));
    for (; ; ) {
      nread = 0;
      for (; conn->rx.originlen_offset < (sizeof((conn->rx.originlen))) && (size_t)nread < len; ++conn->rx.originlen_offset, ++nread) {
        conn->rx.originlen *= 256;
        conn->rx.originlen += *p++;
      }
      nconsumed += (size_t)nread;
      rstate->left -= (uint64_t)nread;
      len -= (size_t)nread;
      if (conn->rx.originlen_offset < (sizeof((conn->rx.originlen)))) {
        if (rstate->left == 0) {
          return -602;
        }
        return (nghttp3_ssize)nconsumed;
      }
      if (conn->rx.originlen == 0 || rstate->left < conn->rx.originlen) {
        return -602;
      }
      if (conn_glitch_ratelim_drain(conn, 1, ts) != 0) {
        return -610;
      }
      if (len < conn->rx.originlen) {
        if (conn->rx.originbuf == ((void *)0)) {
          conn->rx.originbuf = nghttp3_mem_malloc(conn->mem, (65535));
          if (conn->rx.originbuf == ((void *)0)) {
            return -901;
          }
        }
        memcpy(conn->rx.originbuf, p, len);
        nconsumed += len;
        rstate->left -= len;
        conn->rx.originbuflen = len;
        rstate->state = NGHTTP3_CTRL_STREAM_STATE_ORIGIN_ASCII_ORIGIN;
        return (nghttp3_ssize)nconsumed;
      }
      rv = conn_call_recv_origin(conn, p, conn->rx.originlen);
      if (rv != 0) {
        return rv;
      }
      p += conn->rx.originlen;
      nconsumed += conn->rx.originlen;
      rstate->left -= conn->rx.originlen;
      if (rstate->left == 0) {
        rv = conn_call_end_origin(conn);
        if (rv != 0) {
          return rv;
        }
        nghttp3_stream_read_state_reset(rstate);
        break;
      }
      len -= conn->rx.originlen;
      conn_reset_rx_originlen(conn);
      if (p == end) {
        return (nghttp3_ssize)nconsumed;
      }
    }
    break;
    case NGHTTP3_CTRL_STREAM_STATE_ORIGIN_ASCII_ORIGIN:
      len = nghttp3_min_unsigned_long_int((conn->rx.originlen - conn->rx.originbuflen), ((size_t)(end - p)));
    ((void)(sizeof(((len > 0) ? 1 : 0))), __c_stmt_expr({ if (len > 0) { } else __assert_fail("len > 0", __FILE__, 1362, __PRETTY_FUNCTION__); }));
    memcpy(conn->rx.originbuf + conn->rx.originbuflen, p, len);
    conn->rx.originbuflen += len;
    p += len;
    nconsumed += len;
    rstate->left -= len;
    if (conn->rx.originbuflen < conn->rx.originlen) {
      return (nghttp3_ssize)nconsumed;
    }
    rv = conn_call_recv_origin(conn, conn->rx.originbuf, conn->rx.originlen);
    if (rv != 0) {
      return rv;
    }
    if (rstate->left) {
      conn_reset_rx_originlen(conn);
      rstate->state = NGHTTP3_CTRL_STREAM_STATE_ORIGIN_ORIGIN_LEN;
      break;
    }
    rv = conn_call_end_origin(conn);
    if (rv != 0) {
      return rv;
    }
    nghttp3_stream_read_state_reset(rstate);
    break;
    case NGHTTP3_CTRL_STREAM_STATE_IGN_FRAME:
      len = (size_t)nghttp3_min_unsigned_long_int((rstate->left), ((uint64_t)(end - p)));
    p += len;
    nconsumed += len;
    rstate->left -= len;
    if (rstate->left) {
      return (nghttp3_ssize)nconsumed;
    }
    nghttp3_stream_read_state_reset(rstate);
    break;
    default:
      nghttp3_unreachable_fail("nghttp3_conn.c", 1409, __func__);
    }
  }
  return (nghttp3_ssize)nconsumed;
}

c_fn static int conn_delete_stream(nghttp3_conn * conn, nghttp3_stream * stream, uint32_t flags, uint64_t rx_app_error_code, uint64_t tx_app_error_code) {
  int rv;
  uint64_t app_error_code;
  rv = conn_call_deferred_consume(conn, stream, nghttp3_stream_get_buffered_datalen(stream));
  if (rv != 0) {
    return rv;
  }
  if (stream->qpack_blocked_pe.index != (18446744073709551615UL)) {
    nghttp3_conn_qpack_blocked_streams_remove(conn, stream);
    if (stream->flags & 512U) {
      ((void)(sizeof(((conn->qpack_blocked_streams_cancelled > 0) ? 1 : 0))), __c_stmt_expr({ if (conn->qpack_blocked_streams_cancelled > 0) { } else __assert_fail("conn->qpack_blocked_streams_cancelled > 0", __FILE__, 1432, __PRETTY_FUNCTION__); }));
      .-conn->qpack_blocked_streams_cancelled;
    }
    rv = nghttp3_qpack_decoder_cancel_stream(&conn->qdec, stream->node.id);
    if (rv != 0) {
      return rv;
    }
  }
  if (conn->callbacks.stream_close2) {
    rv = conn->callbacks.stream_close2(conn, flags, stream->node.id, rx_app_error_code, tx_app_error_code, conn->user_data, stream->user_data);
    if (rv != 0) {
      return -902;
    }
  } else
    if (conn->callbacks.stream_close) {
      app_error_code = 256;
      if (flags & 1U) {
        app_error_code = rx_app_error_code;
      }
      if (app_error_code == 256 && (flags & 2U)) {
        app_error_code = tx_app_error_code;
      }
      rv = conn->callbacks.stream_close(conn, stream->node.id, app_error_code, conn->user_data, stream->user_data);
      if (rv != 0) {
        return -902;
      }
    }
  nghttp3_conn_unschedule_stream(conn, stream);
  if (conn->server && nghttp3_client_stream_bidi(stream->node.id)) {
    ((void)(sizeof(((conn->remote.bidi.num_streams > 0) ? 1 : 0))), __c_stmt_expr({ if (conn->remote.bidi.num_streams > 0) { } else __assert_fail("conn->remote.bidi.num_streams > 0", __FILE__, 1476, __PRETTY_FUNCTION__); }));
    .-conn->remote.bidi.num_streams;
  }
  rv = nghttp3_map_remove(&conn->streams, (nghttp3_map_key_type)stream->node.id);
  ((void)(sizeof(((0 == rv) ? 1 : 0))), __c_stmt_expr({ if (0 == rv) { } else __assert_fail("0 == rv", __FILE__, 1484, __PRETTY_FUNCTION__); }));
  nghttp3_stream_del(stream);
  return 0;
}

c_fn static int conn_process_blocked_stream_data(nghttp3_conn * conn, nghttp3_stream * stream, nghttp3_tstamp ts) {
  nghttp3_buf * buf;
  size_t nproc;
  nghttp3_ssize nconsumed;
  int rv;
  size_t len;
  ((void)(sizeof(((nghttp3_client_stream_bidi(stream->node.id)) ? 1 : 0))), __c_stmt_expr({ if (nghttp3_client_stream_bidi(stream->node.id)) { } else __assert_fail("nghttp3_client_stream_bidi(stream->node.id)", __FILE__, 1500, __PRETTY_FUNCTION__); }));
  if (nghttp3_ringbuf_len(&stream->inq) == 0) {
    nconsumed = nghttp3_conn_read_bidi(conn, &nproc, stream, ((void *)0), 0, (stream->flags & 32U) != 0, ts);
    if (nconsumed < 0) {
      return (int)nconsumed;
    }
    ((void)(sizeof(((0 == nconsumed) ? 1 : 0))), __c_stmt_expr({ if (0 == nconsumed) { } else __assert_fail("0 == nconsumed", __FILE__, 1514, __PRETTY_FUNCTION__); }));
  } else {
    for (; ; ) {
      len = nghttp3_ringbuf_len(&stream->inq);
      if (len == 0) {
        break;
      }
      buf = nghttp3_ringbuf_get(&stream->inq, 0);
      nconsumed = nghttp3_conn_read_bidi(conn, &nproc, stream, buf->pos, nghttp3_buf_len(buf), len == 1 && (stream->flags & 32U), ts);
      if (nconsumed < 0) {
        return (int)nconsumed;
      }
      buf->pos += nproc;
      rv = conn_call_deferred_consume(conn, stream, (size_t)nconsumed);
      if (rv != 0) {
        return rv;
      }
      if (nghttp3_buf_len(buf) == 0) {
        nghttp3_buf_free(buf, stream->mem);
        nghttp3_ringbuf_pop_front(&stream->inq);
      }
      if (stream->flags & 16U) {
        break;
      }
    }
  }
  if (!(stream->flags & 16U) && (stream->flags & 64U)) {
    ((void)(sizeof(((stream->qpack_blocked_pe.index == (18446744073709551615UL)) ? 1 : 0))), __c_stmt_expr({ if (stream->qpack_blocked_pe.index == (18446744073709551615UL)) { } else __assert_fail("stream->qpack_blocked_pe.index == NGHTTP3_PQ_BAD_INDEX", __FILE__, 1551, __PRETTY_FUNCTION__); }));
    return conn_delete_stream(conn, stream, stream->close_flags, stream->close_rx_app_error_code, stream->close_tx_app_error_code);
  }
  return 0;
}

c_fn nghttp3_ssize nghttp3_conn_read_qpack_encoder(nghttp3_conn * conn, const uint8_t * src, size_t srclen, nghttp3_tstamp ts) {
  nghttp3_ssize nconsumed = nghttp3_qpack_decoder_read_encoder(&conn->qdec, src, srclen);
  nghttp3_stream * stream;
  int rv;
  if (nconsumed < 0) {
    return nconsumed;
  }
  for (; !nghttp3_pq_empty(&conn->qpack_blocked_streams); ) {
    stream = ((nghttp3_stream *)(void *)((char *)(nghttp3_pq_top(&conn->qpack_blocked_streams)) - __builtin_offsetof(nghttp3_stream, qpack_blocked_pe)));
    if (nghttp3_qpack_stream_context_get_ricnt2(&stream->qpack_sctx) > nghttp3_qpack_decoder_get_icnt(&conn->qdec)) {
      break;
    }
    nghttp3_conn_qpack_blocked_streams_pop(conn);
    stream->qpack_blocked_pe.index = (18446744073709551615UL);
    stream->flags &= (uint16_t)~16U;
    if (stream->flags & 512U) {
      ((void)(sizeof(((conn->qpack_blocked_streams_cancelled > 0) ? 1 : 0))), __c_stmt_expr({ if (conn->qpack_blocked_streams_cancelled > 0) { } else __assert_fail("conn->qpack_blocked_streams_cancelled > 0", __FILE__, 1586, __PRETTY_FUNCTION__); }));
      .-conn->qpack_blocked_streams_cancelled;
    }
    rv = conn_process_blocked_stream_data(conn, stream, ts);
    if (rv != 0) {
      return rv;
    }
  }
  return nconsumed;
}

c_fn nghttp3_ssize nghttp3_conn_read_qpack_decoder(nghttp3_conn * conn, const uint8_t * src, size_t srclen) {
  return nghttp3_qpack_encoder_read_decoder(&conn->qenc, src, srclen);
}

c_fn static nghttp3_tnode * stream_get_sched_node(nghttp3_stream * stream) {
  return &stream->node;
}

c_fn static int conn_update_stream_priority(nghttp3_conn * conn, nghttp3_stream * stream, const nghttp3_pri * pri) {
  ((void)(sizeof(((nghttp3_client_stream_bidi(stream->node.id)) ? 1 : 0))), __c_stmt_expr({ if (nghttp3_client_stream_bidi(stream->node.id)) { } else __assert_fail("nghttp3_client_stream_bidi(stream->node.id)", __FILE__, 1613, __PRETTY_FUNCTION__); }));
  if (nghttp3_pri_eq(&stream->node.pri, pri)) {
    return 0;
  }
  nghttp3_conn_unschedule_stream(conn, stream);
  stream->node.pri = *pri;
  if (nghttp3_stream_require_schedule(stream)) {
    return nghttp3_conn_schedule_stream(conn, stream);
  }
  return 0;
}

c_fn nghttp3_ssize nghttp3_conn_read_bidi(nghttp3_conn * conn, size_t * pnproc, nghttp3_stream * stream, const uint8_t * src, size_t srclen, int fin, nghttp3_tstamp ts) {
  const uint8_t * p;
  const uint8_t * end;
  int rv;
  nghttp3_stream_read_state * rstate = &stream->rstate;
  nghttp3_varint_read_state * rvint = &rstate->rvint;
  nghttp3_ssize nread;
  size_t nconsumed = 0;
  int busy;
  size_t len;
  if (srclen) {
    p = src;
    end = p + srclen;
  } else {
    src = (const uint8_t *)"";
    p = src;
    end = p;
  }
  if (stream->flags & 512U) {
    *pnproc = srclen;
    return (nghttp3_ssize)srclen;
  }
  if (stream->flags & 16U) {
    *pnproc = 0;
    if (srclen == 0) {
      return 0;
    }
    rv = nghttp3_stream_buffer_data(stream, p, (size_t)(end - p));
    if (rv != 0) {
      return rv;
    }
    return 0;
  }
  busy = rstate->state == NGHTTP3_REQ_STREAM_STATE_HEADERS && rstate->left == 0;
  for (; p != end || busy; ) {
    busy = 0;
    switch (rstate->state) {
    case NGHTTP3_REQ_STREAM_STATE_FRAME_TYPE:
      ((void)(sizeof(((end - p > 0) ? 1 : 0))), __c_stmt_expr({ if (end - p > 0) { } else __assert_fail("end - p > 0", __FILE__, 1682, __PRETTY_FUNCTION__); }));
    nread = nghttp3_read_varint(rvint, p, end, fin);
    if (nread < 0) {
      return -606;
    }
    p += nread;
    nconsumed += (size_t)nread;
    if (rvint->left) {
      goto almost_done;
    }
    rstate->fr.hd.type = rvint->acc;
    nghttp3_varint_read_state_reset(rvint);
    rstate->state = NGHTTP3_REQ_STREAM_STATE_FRAME_LENGTH;
    if (p == end) {
      goto almost_done;
    }
    case NGHTTP3_REQ_STREAM_STATE_FRAME_LENGTH:
      ((void)(sizeof(((end - p > 0) ? 1 : 0))), __c_stmt_expr({ if (end - p > 0) { } else __assert_fail("end - p > 0", __FILE__, 1702, __PRETTY_FUNCTION__); }));
    nread = nghttp3_read_varint(rvint, p, end, fin);
    if (nread < 0) {
      return -602;
    }
    p += nread;
    nconsumed += (size_t)nread;
    if (rvint->left) {
      goto almost_done;
    }
    rstate->left = rvint->acc;
    nghttp3_varint_read_state_reset(rvint);
    switch (rstate->fr.hd.type) {
    case 0U:
      rv = nghttp3_stream_transit_rx_http_state(stream, NGHTTP3_HTTP_EVENT_DATA_BEGIN);
    if (rv != 0) {
      return rv;
    }
    if (rstate->left == 0) {
      rv = nghttp3_stream_transit_rx_http_state(stream, NGHTTP3_HTTP_EVENT_DATA_END);
      ((void)(sizeof(((0 == rv) ? 1 : 0))), __c_stmt_expr({ if (0 == rv) { } else __assert_fail("0 == rv", __FILE__, 1728, __PRETTY_FUNCTION__); }));
      nghttp3_stream_read_state_reset(rstate);
      break;
    }
    rstate->state = NGHTTP3_REQ_STREAM_STATE_DATA;
    break;
    case 1U:
      rv = nghttp3_stream_transit_rx_http_state(stream, NGHTTP3_HTTP_EVENT_HEADERS_BEGIN);
    if (rv != 0) {
      return rv;
    }
    if (rstate->left == 0) {
      rv = nghttp3_stream_empty_headers_allowed(stream);
      if (rv != 0) {
        return rv;
      }
      rv = nghttp3_stream_transit_rx_http_state(stream, NGHTTP3_HTTP_EVENT_HEADERS_END);
      ((void)(sizeof(((0 == rv) ? 1 : 0))), __c_stmt_expr({ if (0 == rv) { } else __assert_fail("0 == rv", __FILE__, 1749, __PRETTY_FUNCTION__); }));
      nghttp3_stream_read_state_reset(rstate);
      break;
    }
    switch (stream->rx.hstate) {
    case NGHTTP3_HTTP_STATE_REQ_HEADERS_BEGIN:
    case NGHTTP3_HTTP_STATE_RESP_HEADERS_BEGIN:
      rv = conn_call_begin_headers(conn, stream);
    break;
    case NGHTTP3_HTTP_STATE_REQ_TRAILERS_BEGIN:
    case NGHTTP3_HTTP_STATE_RESP_TRAILERS_BEGIN:
      rv = conn_call_begin_trailers(conn, stream);
    break;
    default:
      nghttp3_unreachable_fail("nghttp3_conn.c", 1765, __func__);
    }
    if (rv != 0) {
      return rv;
    }
    rstate->state = NGHTTP3_REQ_STREAM_STATE_HEADERS;
    break;
    case 5U:
    case 3U:
    case 4U:
    case 7U:
    case 13U:
    case 984832U:
    case 984833U:
    case 2U:
    case 6U:
    case 8U:
    case 9U:
      return -601;
    default:
      if (conn_glitch_ratelim_drain(conn, 1, ts) != 0) {
        return -610;
      }
    busy = 1;
    rstate->state = NGHTTP3_REQ_STREAM_STATE_IGN_FRAME;
    break;
    }
    break;
    case NGHTTP3_REQ_STREAM_STATE_DATA:
      len = (size_t)nghttp3_min_unsigned_long_int((rstate->left), ((uint64_t)(end - p)));
    rv = nghttp3_conn_on_data(conn, stream, p, len);
    if (rv != 0) {
      return rv;
    }
    p += len;
    rstate->left -= len;
    if (rstate->left) {
      goto almost_done;
    }
    rv = nghttp3_stream_transit_rx_http_state(stream, NGHTTP3_HTTP_EVENT_DATA_END);
    ((void)(sizeof(((0 == rv) ? 1 : 0))), __c_stmt_expr({ if (0 == rv) { } else __assert_fail("0 == rv", __FILE__, 1813, __PRETTY_FUNCTION__); }));
    nghttp3_stream_read_state_reset(rstate);
    break;
    case NGHTTP3_REQ_STREAM_STATE_HEADERS:
      len = (size_t)nghttp3_min_unsigned_long_int((rstate->left), ((uint64_t)(end - p)));
    nread = nghttp3_conn_on_headers(conn, stream, p, len, len == rstate->left, ts);
    if (nread < 0) {
      if (nread == -113) {
        if (conn_glitch_ratelim_drain(conn, 1, ts) != 0) {
          return -610;
        }
        rstate->state = NGHTTP3_REQ_STREAM_STATE_IGN_REST;
        busy = 1;
        break;
      }
      return nread;
    }
    p += nread;
    nconsumed += (size_t)nread;
    rstate->left -= (uint64_t)nread;
    if (stream->flags & 16U) {
      if (p != end && nghttp3_stream_get_buffered_datalen(stream) == 0) {
        rv = nghttp3_stream_buffer_data(stream, p, (size_t)(end - p));
        if (rv != 0) {
          return rv;
        }
      }
      *pnproc = (size_t)(p - src);
      return (nghttp3_ssize)nconsumed;
    }
    if (rstate->left) {
      goto almost_done;
    }
    switch (stream->rx.hstate) {
    case NGHTTP3_HTTP_STATE_REQ_HEADERS_BEGIN:
      rv = nghttp3_http_on_request_headers(&stream->rx.http);
    break;
    case NGHTTP3_HTTP_STATE_RESP_HEADERS_BEGIN:
      rv = nghttp3_http_on_response_headers(&stream->rx.http);
    break;
    case NGHTTP3_HTTP_STATE_REQ_TRAILERS_BEGIN:
    case NGHTTP3_HTTP_STATE_RESP_TRAILERS_BEGIN:
      rv = 0;
    break;
    default:
      nghttp3_unreachable_fail("nghttp3_conn.c", 1868, __func__);
    }
    if (rv != 0) {
      return rv;
    }
    switch (stream->rx.hstate) {
    case NGHTTP3_HTTP_STATE_REQ_HEADERS_BEGIN:
      if (conn->server && (stream->rx.http.flags & 32768U) && !(stream->flags & 2048U) && !(stream->flags & 1024U)) {
        rv = conn_update_stream_priority(conn, stream, &stream->rx.http.pri);
        if (rv != 0) {
          return rv;
        }
      }
    case NGHTTP3_HTTP_STATE_RESP_HEADERS_BEGIN:
      rv = conn_call_end_headers(conn, stream, p == end && fin);
    break;
    case NGHTTP3_HTTP_STATE_REQ_TRAILERS_BEGIN:
    case NGHTTP3_HTTP_STATE_RESP_TRAILERS_BEGIN:
      rv = conn_call_end_trailers(conn, stream, p == end && fin);
    break;
    default:
      nghttp3_unreachable_fail("nghttp3_conn.c", 1897, __func__);
    }
    if (rv != 0) {
      return rv;
    }
    rv = nghttp3_stream_transit_rx_http_state(stream, NGHTTP3_HTTP_EVENT_HEADERS_END);
    ((void)(sizeof(((0 == rv) ? 1 : 0))), __c_stmt_expr({ if (0 == rv) { } else __assert_fail("0 == rv", __FILE__, 1906, __PRETTY_FUNCTION__); }));
    nghttp3_stream_read_state_reset(rstate);
    break;
    case NGHTTP3_REQ_STREAM_STATE_IGN_FRAME:
      len = (size_t)nghttp3_min_unsigned_long_int((rstate->left), ((uint64_t)(end - p)));
    p += len;
    nconsumed += len;
    rstate->left -= len;
    if (rstate->left) {
      goto almost_done;
    }
    nghttp3_stream_read_state_reset(rstate);
    break;
    case NGHTTP3_REQ_STREAM_STATE_IGN_REST:
      nconsumed += (size_t)(end - p);
    *pnproc = (size_t)(end - src);
    return (nghttp3_ssize)nconsumed;
    }
  }
  almost_done:
  if (fin) {
    switch (rstate->state) {
    case NGHTTP3_REQ_STREAM_STATE_FRAME_TYPE:
      if (rvint->left) {
        return -606;
      }
    rv = nghttp3_stream_transit_rx_http_state(stream, NGHTTP3_HTTP_EVENT_MSG_END);
    if (rv != 0) {
      return rv;
    }
    rv = conn_call_end_stream(conn, stream);
    if (rv != 0) {
      return rv;
    }
    break;
    case NGHTTP3_REQ_STREAM_STATE_IGN_REST:
      break;
    default:
      return -602;
    }
  }
  *pnproc = (size_t)(p - src);
  return (nghttp3_ssize)nconsumed;
}

c_fn int nghttp3_conn_on_data(nghttp3_conn * conn, nghttp3_stream * stream, const uint8_t * data, size_t datalen) {
  int rv;
  rv = nghttp3_http_on_data_chunk(stream, datalen);
  if (rv != 0) {
    return rv;
  }
  if (!conn->callbacks.recv_data) {
    return 0;
  }
  rv = conn->callbacks.recv_data(conn, stream->node.id, data, datalen, conn->user_data, stream->user_data);
  if (rv != 0) {
    return -902;
  }
  return 0;
}

c_fn static size_t conn_qpack_blocked_streams(const nghttp3_conn * conn) {
  return nghttp3_pq_size(&conn->qpack_blocked_streams) - conn->qpack_blocked_streams_cancelled;
}

c_fn static nghttp3_pq * conn_get_sched_pq(nghttp3_conn * conn, nghttp3_tnode * tnode) {
  ((void)(sizeof(((tnode->pri.urgency < (7 + 1)) ? 1 : 0))), __c_stmt_expr({ if (tnode->pri.urgency < (7 + 1)) { } else __assert_fail("tnode->pri.urgency < NGHTTP3_URGENCY_LEVELS", __FILE__, 1990, __PRETTY_FUNCTION__); }));
  return &conn->sched[tnode->pri.urgency].spq;
}

c_fn static nghttp3_ssize conn_decode_headers(nghttp3_conn * conn, nghttp3_stream * stream, const uint8_t * src, size_t srclen, int fin, nghttp3_tstamp ts) {
  nghttp3_ssize nread;
  int rv;
  nghttp3_qpack_decoder * qdec = &conn->qdec;
  nghttp3_qpack_nv nv;
  uint8_t flags;
  nghttp3_buf buf;
  nghttp3_recv_header recv_header = ((void *)0);
  nghttp3_http_state * http;
  size_t fieldlen;
  int request = 0;
  int trailers = 0;
  switch (stream->rx.hstate) {
  case NGHTTP3_HTTP_STATE_REQ_HEADERS_BEGIN:
    request = 1;
  case NGHTTP3_HTTP_STATE_RESP_HEADERS_BEGIN:
    recv_header = conn->callbacks.recv_header;
  break;
  case NGHTTP3_HTTP_STATE_REQ_TRAILERS_BEGIN:
    request = 1;
  case NGHTTP3_HTTP_STATE_RESP_TRAILERS_BEGIN:
    trailers = 1;
  recv_header = conn->callbacks.recv_trailer;
  break;
  default:
    nghttp3_unreachable_fail("nghttp3_conn.c", 2026, __func__);
  }
  http = &stream->rx.http;
  if (srclen == 0) {
    src = (const uint8_t *)"";
  }
  nghttp3_buf_wrap_init(&buf, (uint8_t *)src, srclen);
  buf.last = buf.end;
  for (; ; ) {
    nread = nghttp3_qpack_decoder_read_request(qdec, &stream->qpack_sctx, &nv, &flags, buf.pos, nghttp3_buf_len(&buf), fin);
    if (nread < 0) {
      return (int)nread;
    }
    buf.pos += nread;
    if (flags & 4U) {
      if (conn->local.settings.qpack_blocked_streams <= conn_qpack_blocked_streams(conn)) {
        return -401;
      }
      stream->flags |= 16U;
      rv = nghttp3_conn_qpack_blocked_streams_push(conn, stream);
      if (rv != 0) {
        return rv;
      }
      if (stream->flags & 512U) {
        ++conn->qpack_blocked_streams_cancelled;
      }
      break;
    }
    if (flags & 2U) {
      nghttp3_qpack_stream_context_reset(&stream->qpack_sctx);
      stream->field_blocklen = 0;
      break;
    }
    if (nread == 0) {
      break;
    }
    if (flags & 1U) {
      fieldlen = nv.name->len + nv.value->len + 32;
      if (fieldlen > conn->local.settings.max_field_section_size || stream->field_blocklen > conn->local.settings.max_field_section_size - fieldlen) {
        nghttp3_rcbuf_decref(nv.name);
        nghttp3_rcbuf_decref(nv.value);
        rv = conn_call_stop_sending(conn, stream, 263);
        if (rv != 0) {
          return rv;
        }
        rv = conn_call_reset_stream(conn, stream, 263);
        if (rv != 0) {
          return rv;
        }
        return -113;
      }
      stream->field_blocklen += fieldlen;
      rv = nghttp3_http_on_header(http, &nv, request, trailers, conn->server && conn->local.settings.enable_connect_protocol);
      switch (rv) {
      case -105:
        break;
      case -106:
        if (conn_glitch_ratelim_drain(conn, 1, ts) != 0) {
          rv = -610;
          break;
        }
      rv = 0;
      break;
      case 0:
        if (recv_header) {
          rv = recv_header(conn, stream->node.id, nv.token, nv.name, nv.value, nv.flags, conn->user_data, stream->user_data);
          if (rv != 0) {
            rv = -902;
          }
        }
      break;
      default:
        nghttp3_unreachable_fail("nghttp3_conn.c", 2132, __func__);
      }
      nghttp3_rcbuf_decref(nv.name);
      nghttp3_rcbuf_decref(nv.value);
      if (rv != 0) {
        return rv;
      }
    }
  }
  return buf.pos - src;
}

c_fn nghttp3_ssize nghttp3_conn_on_headers(nghttp3_conn * conn, nghttp3_stream * stream, const uint8_t * src, size_t srclen, int fin, nghttp3_tstamp ts) {
  if (srclen == 0 && !fin) {
    return 0;
  }
  return conn_decode_headers(conn, stream, src, srclen, fin, ts);
}

c_fn int nghttp3_conn_on_settings_entry_received(nghttp3_conn * conn, const nghttp3_frame_settings * fr) {
  const nghttp3_settings_entry * ent = &fr->iv[0];
  nghttp3_proto_settings * dest = &conn->remote.settings;
  switch (ent->id) {
  case 6U:
    dest->max_field_section_size = ent->value;
  break;
  case 1U:
    if (dest->qpack_max_dtable_capacity != 0) {
      return -608;
    }
  if (ent->value == 0) {
    break;
  }
  dest->qpack_max_dtable_capacity = (size_t)ent->value;
  nghttp3_qpack_encoder_set_max_dtable_capacity(&conn->qenc, (size_t)ent->value);
  break;
  case 7U:
    if (dest->qpack_blocked_streams != 0) {
      return -608;
    }
  if (ent->value == 0) {
    break;
  }
  dest->qpack_blocked_streams = (size_t)ent->value;
  nghttp3_qpack_encoder_set_max_blocked_streams(&conn->qenc, (size_t)nghttp3_min_unsigned_long_int((100), (ent->value)));
  break;
  case 8U:
    if (conn->server) {
      break;
    }
  switch (ent->value) {
  case 0:
    if (dest->enable_connect_protocol) {
      return -608;
    }
  break;
  case 1:
    break;
  default:
    return -608;
  }
  dest->enable_connect_protocol = (uint8_t)ent->value;
  break;
  case 51U:
    switch (ent->value) {
    case 0:
    case 1:
      break;
    default:
      return -608;
    }
  dest->h3_datagram = (uint8_t)ent->value;
  break;
  case 2U:
  case 3U:
  case 4U:
  case 5U:
    return -608;
  default:
    break;
  }
  return 0;
}

c_fn static int conn_on_priority_update_stream(nghttp3_conn * conn, const nghttp3_frame_priority_update * fr) {
  int64_t stream_id = fr->pri_elem_id;
  nghttp3_stream * stream;
  int rv;
  if (!nghttp3_client_stream_bidi(stream_id) || nghttp3_ord_stream_id(stream_id) > conn->remote.bidi.max_client_streams) {
    return -607;
  }
  stream = nghttp3_conn_find_stream(conn, stream_id);
  if (stream == ((void *)0)) {
    if ((conn->flags & 64U) && conn->tx.goaway_id <= stream_id) {
      return 0;
    }
    if (conn->remote.bidi.num_streams >= conn->remote.bidi.max_concurrent_streams) {
      return 0;
    }
    rv = conn_bidi_idtr_open(conn, stream_id);
    if (rv != 0) {
      if (nghttp3_err_is_fatal(rv)) {
        return rv;
      }
      ((void)(sizeof(((rv == -104) ? 1 : 0))), __c_stmt_expr({ if (rv == -104) { } else __assert_fail("rv == NGHTTP3_ERR_STREAM_IN_USE", __FILE__, 2285, __PRETTY_FUNCTION__); }));
      return 0;
    }
    conn->rx.max_stream_id_bidi = nghttp3_max_long_int((conn->rx.max_stream_id_bidi), (stream_id));
    rv = nghttp3_conn_create_stream(conn, &stream, stream_id);
    if (rv != 0) {
      return rv;
    }
    stream->node.pri = fr->pri;
    stream->flags |= 2048U;
    stream->rx.hstate = NGHTTP3_HTTP_STATE_REQ_INITIAL;
    return 0;
  }
  if (stream->flags & 1024U) {
    return 0;
  }
  stream->flags |= 2048U;
  return conn_update_stream_priority(conn, stream, &fr->pri);
}

c_fn int nghttp3_conn_on_priority_update(nghttp3_conn * conn, const nghttp3_frame_priority_update * fr) {
  ((void)(sizeof(((conn->server) ? 1 : 0))), __c_stmt_expr({ if (conn->server) { } else __assert_fail("conn->server", __FILE__, 2316, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((fr->type == 984832U) ? 1 : 0))), __c_stmt_expr({ if (fr->type == 984832U) { } else __assert_fail("fr->type == NGHTTP3_FRAME_PRIORITY_UPDATE", __FILE__, 2317, __PRETTY_FUNCTION__); }));
  return conn_on_priority_update_stream(conn, fr);
}

c_fn static int conn_stream_acked_data(nghttp3_stream * stream, int64_t stream_id, uint64_t datalen, void * user_data) {
  nghttp3_conn * conn = stream->conn;
  int rv;
  if (!conn->callbacks.acked_stream_data) {
    return 0;
  }
  rv = conn->callbacks.acked_stream_data(conn, stream_id, datalen, conn->user_data, user_data);
  if (rv != 0) {
    return -902;
  }
  return 0;
}

c_fn int nghttp3_conn_create_stream(nghttp3_conn * conn, nghttp3_stream * * pstream, int64_t stream_id) {
  nghttp3_stream * stream;
  int rv;
  static const nghttp3_stream_callbacks callbacks = { conn_stream_acked_data };
  rv = nghttp3_stream_new(&stream, stream_id, &callbacks, &conn->out_chunk_objalloc, &conn->stream_objalloc, conn->mem);
  if (rv != 0) {
    return rv;
  }
  stream->conn = conn;
  rv = nghttp3_map_insert(&conn->streams, (nghttp3_map_key_type)stream->node.id, stream);
  if (rv != 0) {
    nghttp3_stream_del(stream);
    return rv;
  }
  if (conn->server && nghttp3_client_stream_bidi(stream_id)) {
    ++conn->remote.bidi.num_streams;
  }
  *pstream = stream;
  return 0;
}

c_fn nghttp3_stream * nghttp3_conn_find_stream(const nghttp3_conn * conn, int64_t stream_id) {
  return nghttp3_map_find(&conn->streams, (nghttp3_map_key_type)stream_id);
}

c_fn int nghttp3_conn_bind_control_stream(nghttp3_conn * conn, int64_t stream_id) {
  nghttp3_stream * stream;
  nghttp3_frame * fr;
  int rv;
  ((void)(sizeof(((stream_id >= 0) ? 1 : 0))), __c_stmt_expr({ if (stream_id >= 0) { } else __assert_fail("stream_id >= 0", __FILE__, 2383, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((stream_id <= (int64_t)((1ULL << 62) - 1)) ? 1 : 0))), __c_stmt_expr({ if (stream_id <= (int64_t)((1ULL << 62) - 1)) { } else __assert_fail("stream_id <= (int64_t)NGHTTP3_MAX_VARINT", __FILE__, 2384, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((!conn->server || nghttp3_server_stream_uni(stream_id)) ? 1 : 0))), __c_stmt_expr({ if (!conn->server || nghttp3_server_stream_uni(stream_id)) { } else __assert_fail("!conn->server || nghttp3_server_stream_uni(stream_id)", __FILE__, 2385, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((conn->server || nghttp3_client_stream_uni(stream_id)) ? 1 : 0))), __c_stmt_expr({ if (conn->server || nghttp3_client_stream_uni(stream_id)) { } else __assert_fail("conn->server || nghttp3_client_stream_uni(stream_id)", __FILE__, 2386, __PRETTY_FUNCTION__); }));
  if (conn->tx.ctrl) {
    return -102;
  }
  rv = nghttp3_conn_create_stream(conn, &stream, stream_id);
  if (rv != 0) {
    return rv;
  }
  stream->type = 0U;
  conn->tx.ctrl = stream;
  rv = nghttp3_stream_write_stream_type(stream);
  if (rv != 0) {
    return rv;
  }
  rv = nghttp3_stream_frq_emplace(stream, &fr);
  if (rv != 0) {
    return rv;
  }
  fr->settings = (nghttp3_frame_settings){ 4U, 0, 0, &conn->local.settings };
  if (conn->local.settings.origin_list) {
    ((void)(sizeof(((conn->server) ? 1 : 0))), __c_stmt_expr({ if (conn->server) { } else __assert_fail("conn->server", __FILE__, 2417, __PRETTY_FUNCTION__); }));
    rv = nghttp3_stream_frq_emplace(stream, &fr);
    if (rv != 0) {
      return rv;
    }
    fr->origin = (nghttp3_frame_origin){ 12U, *conn->local.settings.origin_list };
  }
  return 0;
}

c_fn int nghttp3_conn_bind_qpack_streams(nghttp3_conn * conn, int64_t qenc_stream_id, int64_t qdec_stream_id) {
  nghttp3_stream * stream;
  int rv;
  ((void)(sizeof(((qenc_stream_id >= 0) ? 1 : 0))), __c_stmt_expr({ if (qenc_stream_id >= 0) { } else __assert_fail("qenc_stream_id >= 0", __FILE__, 2438, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((qenc_stream_id <= (int64_t)((1ULL << 62) - 1)) ? 1 : 0))), __c_stmt_expr({ if (qenc_stream_id <= (int64_t)((1ULL << 62) - 1)) { } else __assert_fail("qenc_stream_id <= (int64_t)NGHTTP3_MAX_VARINT", __FILE__, 2439, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((qdec_stream_id >= 0) ? 1 : 0))), __c_stmt_expr({ if (qdec_stream_id >= 0) { } else __assert_fail("qdec_stream_id >= 0", __FILE__, 2440, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((qdec_stream_id <= (int64_t)((1ULL << 62) - 1)) ? 1 : 0))), __c_stmt_expr({ if (qdec_stream_id <= (int64_t)((1ULL << 62) - 1)) { } else __assert_fail("qdec_stream_id <= (int64_t)NGHTTP3_MAX_VARINT", __FILE__, 2441, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((!conn->server || nghttp3_server_stream_uni(qenc_stream_id)) ? 1 : 0))), __c_stmt_expr({ if (!conn->server || nghttp3_server_stream_uni(qenc_stream_id)) { } else __assert_fail("!conn->server || nghttp3_server_stream_uni(qenc_stream_id)", __FILE__, 2442, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((!conn->server || nghttp3_server_stream_uni(qdec_stream_id)) ? 1 : 0))), __c_stmt_expr({ if (!conn->server || nghttp3_server_stream_uni(qdec_stream_id)) { } else __assert_fail("!conn->server || nghttp3_server_stream_uni(qdec_stream_id)", __FILE__, 2443, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((conn->server || nghttp3_client_stream_uni(qenc_stream_id)) ? 1 : 0))), __c_stmt_expr({ if (conn->server || nghttp3_client_stream_uni(qenc_stream_id)) { } else __assert_fail("conn->server || nghttp3_client_stream_uni(qenc_stream_id)", __FILE__, 2444, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((conn->server || nghttp3_client_stream_uni(qdec_stream_id)) ? 1 : 0))), __c_stmt_expr({ if (conn->server || nghttp3_client_stream_uni(qdec_stream_id)) { } else __assert_fail("conn->server || nghttp3_client_stream_uni(qdec_stream_id)", __FILE__, 2445, __PRETTY_FUNCTION__); }));
  if (conn->tx.qenc || conn->tx.qdec) {
    return -102;
  }
  rv = nghttp3_conn_create_stream(conn, &stream, qenc_stream_id);
  if (rv != 0) {
    return rv;
  }
  stream->type = 2U;
  conn->tx.qenc = stream;
  rv = nghttp3_stream_write_stream_type(stream);
  if (rv != 0) {
    return rv;
  }
  rv = nghttp3_conn_create_stream(conn, &stream, qdec_stream_id);
  if (rv != 0) {
    return rv;
  }
  stream->type = 3U;
  conn->tx.qdec = stream;
  return nghttp3_stream_write_stream_type(stream);
}

c_fn static nghttp3_ssize conn_writev_stream(nghttp3_conn * conn, int64_t * pstream_id, int * pfin, nghttp3_vec * vec, size_t veccnt, nghttp3_stream * stream) {
  int rv;
  size_t n;
  ((void)(sizeof(((veccnt > 0) ? 1 : 0))), __c_stmt_expr({ if (veccnt > 0) { } else __assert_fail("veccnt > 0", __FILE__, 2483, __PRETTY_FUNCTION__); }));
  if (!(stream->flags & 4U)) {
    rv = nghttp3_stream_fill_outq(stream);
    if (rv != 0) {
      return rv;
    }
  }
  if (!nghttp3_stream_uni(stream->node.id) && conn->tx.qenc && !nghttp3_stream_is_blocked(conn->tx.qenc)) {
    n = nghttp3_stream_writev(conn->tx.qenc, pfin, vec, veccnt);
    if (n) {
      *pstream_id = conn->tx.qenc->node.id;
      return (nghttp3_ssize)n;
    }
  }
  n = nghttp3_stream_writev(stream, pfin, vec, veccnt);
  if (n == 0 && *pfin == 0) {
    return 0;
  }
  *pstream_id = stream->node.id;
  return (nghttp3_ssize)n;
}

c_fn nghttp3_ssize nghttp3_conn_writev_stream(nghttp3_conn * conn, int64_t * pstream_id, int * pfin, nghttp3_vec * vec, size_t veccnt) {
  nghttp3_ssize ncnt;
  nghttp3_stream * stream;
  int rv;
  *pstream_id = -1;
  *pfin = 0;
  if (veccnt == 0) {
    return 0;
  }
  if (conn->tx.ctrl && !nghttp3_stream_is_blocked(conn->tx.ctrl)) {
    ncnt = conn_writev_stream(conn, pstream_id, pfin, vec, veccnt, conn->tx.ctrl);
    if (ncnt) {
      return ncnt;
    }
  }
  if (conn->tx.qdec && !nghttp3_stream_is_blocked(conn->tx.qdec)) {
    rv = nghttp3_stream_write_qpack_decoder_stream(conn->tx.qdec);
    if (rv != 0) {
      return rv;
    }
    ncnt = conn_writev_stream(conn, pstream_id, pfin, vec, veccnt, conn->tx.qdec);
    if (ncnt) {
      return ncnt;
    }
  }
  if (conn->tx.qenc && !nghttp3_stream_is_blocked(conn->tx.qenc)) {
    ncnt = conn_writev_stream(conn, pstream_id, pfin, vec, veccnt, conn->tx.qenc);
    if (ncnt) {
      return ncnt;
    }
  }
  stream = nghttp3_conn_get_next_tx_stream(conn);
  if (stream == ((void *)0)) {
    return 0;
  }
  ncnt = conn_writev_stream(conn, pstream_id, pfin, vec, veccnt, stream);
  if (ncnt < 0) {
    return ncnt;
  }
  if (nghttp3_client_stream_bidi(stream->node.id) && !nghttp3_stream_require_schedule(stream)) {
    nghttp3_conn_unschedule_stream(conn, stream);
  }
  return ncnt;
}

c_fn nghttp3_stream * nghttp3_conn_get_next_tx_stream(nghttp3_conn * conn) {
  size_t i;
  nghttp3_tnode * tnode;
  nghttp3_pq * pq;
  for (i = 0; i < (7 + 1); ++i) {
    pq = &conn->sched[i].spq;
    if (nghttp3_pq_empty(pq)) {
      continue;
    }
    tnode = ((nghttp3_tnode *)(void *)((char *)(nghttp3_pq_top(pq)) - __builtin_offsetof(nghttp3_tnode, pe)));
    return ((nghttp3_stream *)(void *)((char *)(tnode) - __builtin_offsetof(nghttp3_stream, node)));
  }
  return ((void *)0);
}

c_fn int nghttp3_conn_add_write_offset(nghttp3_conn * conn, int64_t stream_id, size_t n) {
  nghttp3_stream * stream = nghttp3_conn_find_stream(conn, stream_id);
  if (stream == ((void *)0)) {
    return 0;
  }
  nghttp3_stream_add_outq_offset(stream, n);
  stream->unscheduled_nwrite += n;
  if (!nghttp3_client_stream_bidi(stream->node.id)) {
    return 0;
  }
  if (!nghttp3_stream_require_schedule(stream)) {
    nghttp3_conn_unschedule_stream(conn, stream);
    return 0;
  }
  if (stream->unscheduled_nwrite < 800) {
    return 0;
  }
  return nghttp3_conn_schedule_stream(conn, stream);
}

c_fn int nghttp3_conn_add_ack_offset(nghttp3_conn * conn, int64_t stream_id, uint64_t n) {
  nghttp3_stream * stream = nghttp3_conn_find_stream(conn, stream_id);
  if (stream == ((void *)0)) {
    return 0;
  }
  return nghttp3_stream_update_ack_offset(stream, stream->ack_offset + n);
}

c_fn int nghttp3_conn_update_ack_offset(nghttp3_conn * conn, int64_t stream_id, uint64_t offset) {
  nghttp3_stream * stream = nghttp3_conn_find_stream(conn, stream_id);
  if (stream == ((void *)0)) {
    return 0;
  }
  if (stream->ack_offset > offset) {
    return -101;
  }
  return nghttp3_stream_update_ack_offset(stream, offset);
}

c_fn static int conn_submit_headers_data(nghttp3_conn * conn, nghttp3_stream * stream, const nghttp3_nv * nva, size_t nvlen, const nghttp3_data_reader * dr) {
  int rv;
  nghttp3_nv * nnva;
  nghttp3_frame * fr;
  rv = nghttp3_nva_copy(&nnva, nva, nvlen, conn->mem);
  if (rv != 0) {
    return rv;
  }
  rv = nghttp3_stream_frq_emplace(stream, &fr);
  if (rv != 0) {
    nghttp3_nva_del(nnva, conn->mem);
    return rv;
  }
  fr->headers = (nghttp3_frame_headers){ 1U, nnva, nvlen };
  if (dr) {
    rv = nghttp3_stream_frq_emplace(stream, &fr);
    if (rv != 0) {
      return rv;
    }
    fr->data = (nghttp3_frame_data){ 0U, *dr };
  }
  if (nghttp3_stream_require_schedule(stream)) {
    return nghttp3_conn_schedule_stream(conn, stream);
  }
  return 0;
}

c_fn int nghttp3_conn_schedule_stream(nghttp3_conn * conn, nghttp3_stream * stream) {
  nghttp3_tnode * node = stream_get_sched_node(stream);
  int rv;
  rv = nghttp3_tnode_schedule(node, conn_get_sched_pq(conn, node), stream->unscheduled_nwrite);
  if (rv != 0) {
    return rv;
  }
  stream->unscheduled_nwrite = 0;
  return 0;
}

c_fn int nghttp3_conn_ensure_stream_scheduled(nghttp3_conn * conn, nghttp3_stream * stream) {
  if (nghttp3_tnode_is_scheduled(stream_get_sched_node(stream))) {
    return 0;
  }
  return nghttp3_conn_schedule_stream(conn, stream);
}

c_fn void nghttp3_conn_unschedule_stream(nghttp3_conn * conn, nghttp3_stream * stream) {
  nghttp3_tnode * node = stream_get_sched_node(stream);
  nghttp3_tnode_unschedule(node, conn_get_sched_pq(conn, node));
}

c_fn int nghttp3_conn_submit_request(nghttp3_conn * conn, int64_t stream_id, const nghttp3_nv * nva, size_t nvlen, const nghttp3_data_reader * dr, void * stream_user_data) {
  nghttp3_stream * stream;
  int rv;
  ((void)(sizeof(((!conn->server) ? 1 : 0))), __c_stmt_expr({ if (!conn->server) { } else __assert_fail("!conn->server", __FILE__, 2731, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((conn->tx.qenc) ? 1 : 0))), __c_stmt_expr({ if (conn->tx.qenc) { } else __assert_fail("conn->tx.qenc", __FILE__, 2732, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((stream_id >= 0) ? 1 : 0))), __c_stmt_expr({ if (stream_id >= 0) { } else __assert_fail("stream_id >= 0", __FILE__, 2733, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((stream_id <= (int64_t)((1ULL << 62) - 1)) ? 1 : 0))), __c_stmt_expr({ if (stream_id <= (int64_t)((1ULL << 62) - 1)) { } else __assert_fail("stream_id <= (int64_t)NGHTTP3_MAX_VARINT", __FILE__, 2734, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((nghttp3_client_stream_bidi(stream_id)) ? 1 : 0))), __c_stmt_expr({ if (nghttp3_client_stream_bidi(stream_id)) { } else __assert_fail("nghttp3_client_stream_bidi(stream_id)", __FILE__, 2735, __PRETTY_FUNCTION__); }));
  if (nvlen == 0) {
    return -101;
  }
  if (conn->flags & 32U) {
    return -111;
  }
  stream = nghttp3_conn_find_stream(conn, stream_id);
  if (stream != ((void *)0)) {
    return -104;
  }
  rv = nghttp3_conn_create_stream(conn, &stream, stream_id);
  if (rv != 0) {
    return rv;
  }
  stream->rx.hstate = NGHTTP3_HTTP_STATE_RESP_INITIAL;
  stream->user_data = stream_user_data;
  stream->node.pri.inc = 1;
  nghttp3_http_record_request_method(stream, nva, nvlen);
  if (dr == ((void *)0)) {
    stream->flags |= 8U;
  }
  return conn_submit_headers_data(conn, stream, nva, nvlen, dr);
}

c_fn int nghttp3_conn_submit_info(nghttp3_conn * conn, int64_t stream_id, const nghttp3_nv * nva, size_t nvlen) {
  nghttp3_stream * stream;
  ((void)(sizeof(((conn->server) ? 1 : 0))), __c_stmt_expr({ if (conn->server) { } else __assert_fail("conn->server", __FILE__, 2775, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((conn->tx.qenc) ? 1 : 0))), __c_stmt_expr({ if (conn->tx.qenc) { } else __assert_fail("conn->tx.qenc", __FILE__, 2776, __PRETTY_FUNCTION__); }));
  stream = nghttp3_conn_find_stream(conn, stream_id);
  if (stream == ((void *)0)) {
    return -110;
  }
  return conn_submit_headers_data(conn, stream, nva, nvlen, ((void *)0));
}

c_fn int nghttp3_conn_submit_response(nghttp3_conn * conn, int64_t stream_id, const nghttp3_nv * nva, size_t nvlen, const nghttp3_data_reader * dr) {
  nghttp3_stream * stream;
  ((void)(sizeof(((conn->server) ? 1 : 0))), __c_stmt_expr({ if (conn->server) { } else __assert_fail("conn->server", __FILE__, 2792, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((conn->tx.qenc) ? 1 : 0))), __c_stmt_expr({ if (conn->tx.qenc) { } else __assert_fail("conn->tx.qenc", __FILE__, 2793, __PRETTY_FUNCTION__); }));
  if (nvlen == 0) {
    return -101;
  }
  stream = nghttp3_conn_find_stream(conn, stream_id);
  if (stream == ((void *)0)) {
    return -110;
  }
  if (dr == ((void *)0)) {
    stream->flags |= 8U;
  }
  return conn_submit_headers_data(conn, stream, nva, nvlen, dr);
}

c_fn int nghttp3_conn_submit_trailers(nghttp3_conn * conn, int64_t stream_id, const nghttp3_nv * nva, size_t nvlen) {
  nghttp3_stream * stream;
  ((void)(sizeof(((conn->tx.qenc) ? 1 : 0))), __c_stmt_expr({ if (conn->tx.qenc) { } else __assert_fail("conn->tx.qenc", __FILE__, 2816, __PRETTY_FUNCTION__); }));
  stream = nghttp3_conn_find_stream(conn, stream_id);
  if (stream == ((void *)0)) {
    return -110;
  }
  if (stream->flags & 8U) {
    return -102;
  }
  stream->flags |= 8U;
  return conn_submit_headers_data(conn, stream, nva, nvlen, ((void *)0));
}

c_fn int nghttp3_conn_submit_shutdown_notice(nghttp3_conn * conn) {
  nghttp3_frame * fr;
  int rv;
  ((void)(sizeof(((conn->tx.ctrl) ? 1 : 0))), __c_stmt_expr({ if (conn->tx.ctrl) { } else __assert_fail("conn->tx.ctrl", __FILE__, 2836, __PRETTY_FUNCTION__); }));
  if (conn->flags & 16U) {
    return 0;
  }
  rv = nghttp3_stream_frq_emplace(conn->tx.ctrl, &fr);
  if (rv != 0) {
    return rv;
  }
  fr->goaway = (nghttp3_frame_goaway){ 7U, conn->server ? ((1ULL << 62) - 4) : ((1ULL << 62) - 1) };
  ((void)(sizeof(((fr->goaway.id <= conn->tx.goaway_id) ? 1 : 0))), __c_stmt_expr({ if (fr->goaway.id <= conn->tx.goaway_id) { } else __assert_fail("fr->goaway.id <= conn->tx.goaway_id", __FILE__, 2853, __PRETTY_FUNCTION__); }));
  conn->tx.goaway_id = fr->goaway.id;
  conn->flags |= 64U;
  return 0;
}

c_fn int nghttp3_conn_shutdown(nghttp3_conn * conn) {
  nghttp3_frame * fr;
  int rv;
  ((void)(sizeof(((conn->tx.ctrl) ? 1 : 0))), __c_stmt_expr({ if (conn->tx.ctrl) { } else __assert_fail("conn->tx.ctrl", __FILE__, 2865, __PRETTY_FUNCTION__); }));
  if (conn->flags & 16U) {
    return 0;
  }
  rv = nghttp3_stream_frq_emplace(conn->tx.ctrl, &fr);
  if (rv != 0) {
    return rv;
  }
  fr->goaway = (nghttp3_frame_goaway){ 7U, conn->server ? nghttp3_min_long_long_int(((1LL << 62) - 4), (conn->rx.max_stream_id_bidi + 4)) : 0 };
  ((void)(sizeof(((fr->goaway.id <= conn->tx.goaway_id) ? 1 : 0))), __c_stmt_expr({ if (fr->goaway.id <= conn->tx.goaway_id) { } else __assert_fail("fr->goaway.id <= conn->tx.goaway_id", __FILE__, 2883, __PRETTY_FUNCTION__); }));
  conn->tx.goaway_id = fr->goaway.id;
  conn->flags |= 64U | 16U;
  return 0;
}

c_fn int nghttp3_conn_reject_stream(nghttp3_conn * conn, nghttp3_stream * stream) {
  int rv;
  rv = conn_call_stop_sending(conn, stream, 267);
  if (rv != 0) {
    return rv;
  }
  return conn_call_reset_stream(conn, stream, 267);
}

c_fn void nghttp3_conn_block_stream(nghttp3_conn * conn, int64_t stream_id) {
  nghttp3_stream * stream = nghttp3_conn_find_stream(conn, stream_id);
  if (stream == ((void *)0)) {
    return;
  }
  stream->flags |= 2U;
  stream->unscheduled_nwrite = 0;
  if (nghttp3_client_stream_bidi(stream->node.id)) {
    nghttp3_conn_unschedule_stream(conn, stream);
  }
}

c_fn void nghttp3_conn_shutdown_stream_write(nghttp3_conn * conn, int64_t stream_id) {
  nghttp3_stream * stream = nghttp3_conn_find_stream(conn, stream_id);
  if (stream == ((void *)0)) {
    return;
  }
  stream->flags |= 256U;
  stream->unscheduled_nwrite = 0;
  if (nghttp3_client_stream_bidi(stream->node.id)) {
    nghttp3_conn_unschedule_stream(conn, stream);
  }
}

c_fn int nghttp3_conn_unblock_stream(nghttp3_conn * conn, int64_t stream_id) {
  nghttp3_stream * stream = nghttp3_conn_find_stream(conn, stream_id);
  if (stream == ((void *)0)) {
    return 0;
  }
  stream->flags &= (uint16_t)~2U;
  if (nghttp3_client_stream_bidi(stream->node.id) && nghttp3_stream_require_schedule(stream)) {
    return nghttp3_conn_ensure_stream_scheduled(conn, stream);
  }
  return 0;
}

c_fn int nghttp3_conn_is_stream_writable(nghttp3_conn * conn, int64_t stream_id) {
  return nghttp3_conn_is_stream_writable2(conn, stream_id);
}

c_fn int nghttp3_conn_is_stream_writable2(const nghttp3_conn * conn, int64_t stream_id) {
  const nghttp3_stream * stream = nghttp3_conn_find_stream(conn, stream_id);
  if (stream == ((void *)0)) {
    return 0;
  }
  return (stream->flags & (2U | 4U | 256U | 64U)) == 0;
}

c_fn int nghttp3_conn_resume_stream(nghttp3_conn * conn, int64_t stream_id) {
  nghttp3_stream * stream = nghttp3_conn_find_stream(conn, stream_id);
  if (stream == ((void *)0)) {
    return 0;
  }
  stream->flags &= (uint16_t)~4U;
  if (nghttp3_client_stream_bidi(stream->node.id) && nghttp3_stream_require_schedule(stream)) {
    return nghttp3_conn_ensure_stream_scheduled(conn, stream);
  }
  return 0;
}

c_fn int nghttp3_conn_close_stream(nghttp3_conn * conn, int64_t stream_id, uint64_t app_error_code) {
  return nghttp3_conn_close_stream2(conn, 1U | 2U, stream_id, app_error_code, app_error_code);
}

c_fn int nghttp3_conn_close_stream2(nghttp3_conn * conn, uint32_t flags, int64_t stream_id, uint64_t rx_app_error_code, uint64_t tx_app_error_code) {
  nghttp3_stream * stream = nghttp3_conn_find_stream(conn, stream_id);
  int rv;
  if (stream == ((void *)0)) {
    if (conn->server && nghttp3_client_stream_bidi(stream_id)) {
      rv = conn_bidi_idtr_open(conn, stream_id);
      if (nghttp3_err_is_fatal(rv)) {
        return rv;
      }
    }
    return -110;
  }
  if (nghttp3_stream_uni(stream_id) && stream->type != (18446744073709551615UL)) {
    return -605;
  }
  if (!conn->server && stream->qpack_blocked_pe.index != (18446744073709551615UL) && (stream->flags & 32U) && !(stream->flags & 512U)) {
    stream->flags |= 64U;
    stream->close_flags = flags;
    stream->close_rx_app_error_code = rx_app_error_code;
    stream->close_tx_app_error_code = tx_app_error_code;
    nghttp3_conn_unschedule_stream(conn, stream);
    return 0;
  }
  return conn_delete_stream(conn, stream, flags, rx_app_error_code, tx_app_error_code);
}

c_fn int nghttp3_conn_shutdown_stream_read(nghttp3_conn * conn, int64_t stream_id) {
  nghttp3_stream * stream;
  ((void)(sizeof(((stream_id >= 0) ? 1 : 0))), __c_stmt_expr({ if (stream_id >= 0) { } else __assert_fail("stream_id >= 0", __FILE__, 3046, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((stream_id <= (int64_t)((1ULL << 62) - 1)) ? 1 : 0))), __c_stmt_expr({ if (stream_id <= (int64_t)((1ULL << 62) - 1)) { } else __assert_fail("stream_id <= (int64_t)NGHTTP3_MAX_VARINT", __FILE__, 3047, __PRETTY_FUNCTION__); }));
  if (!nghttp3_client_stream_bidi(stream_id)) {
    return 0;
  }
  stream = nghttp3_conn_find_stream(conn, stream_id);
  if (stream) {
    if (stream->flags & 512U) {
      return 0;
    }
    stream->flags |= 512U;
    if (stream->qpack_blocked_pe.index != (18446744073709551615UL)) {
      ++conn->qpack_blocked_streams_cancelled;
    }
  }
  return nghttp3_qpack_decoder_cancel_stream(&conn->qdec, stream_id);
}

c_fn int nghttp3_conn_qpack_blocked_streams_push(nghttp3_conn * conn, nghttp3_stream * stream) {
  ((void)(sizeof(((stream->qpack_blocked_pe.index == (18446744073709551615UL)) ? 1 : 0))), __c_stmt_expr({ if (stream->qpack_blocked_pe.index == (18446744073709551615UL)) { } else __assert_fail("stream->qpack_blocked_pe.index == NGHTTP3_PQ_BAD_INDEX", __FILE__, 3075, __PRETTY_FUNCTION__); }));
  return nghttp3_pq_push(&conn->qpack_blocked_streams, &stream->qpack_blocked_pe);
}

c_fn void nghttp3_conn_qpack_blocked_streams_pop(nghttp3_conn * conn) {
  ((void)(sizeof(((!nghttp3_pq_empty(&conn->qpack_blocked_streams)) ? 1 : 0))), __c_stmt_expr({ if (!nghttp3_pq_empty(&conn->qpack_blocked_streams)) { } else __assert_fail("!nghttp3_pq_empty(&conn->qpack_blocked_streams)", __FILE__, 3082, __PRETTY_FUNCTION__); }));
  nghttp3_pq_pop(&conn->qpack_blocked_streams);
}

c_fn void nghttp3_conn_qpack_blocked_streams_remove(nghttp3_conn * conn, nghttp3_stream * stream) {
  ((void)(sizeof(((!nghttp3_pq_empty(&conn->qpack_blocked_streams)) ? 1 : 0))), __c_stmt_expr({ if (!nghttp3_pq_empty(&conn->qpack_blocked_streams)) { } else __assert_fail("!nghttp3_pq_empty(&conn->qpack_blocked_streams)", __FILE__, 3088, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((stream->qpack_blocked_pe.index != (18446744073709551615UL)) ? 1 : 0))), __c_stmt_expr({ if (stream->qpack_blocked_pe.index != (18446744073709551615UL)) { } else __assert_fail("stream->qpack_blocked_pe.index != NGHTTP3_PQ_BAD_INDEX", __FILE__, 3089, __PRETTY_FUNCTION__); }));
  nghttp3_pq_remove(&conn->qpack_blocked_streams, &stream->qpack_blocked_pe);
}

c_fn void nghttp3_conn_set_max_client_streams_bidi(nghttp3_conn * conn, uint64_t max_streams) {
  ((void)(sizeof(((conn->server) ? 1 : 0))), __c_stmt_expr({ if (conn->server) { } else __assert_fail("conn->server", __FILE__, 3096, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((conn->remote.bidi.max_client_streams <= max_streams) ? 1 : 0))), __c_stmt_expr({ if (conn->remote.bidi.max_client_streams <= max_streams) { } else __assert_fail("conn->remote.bidi.max_client_streams <= max_streams", __FILE__, 3097, __PRETTY_FUNCTION__); }));
  conn->remote.bidi.max_client_streams = max_streams;
}

c_fn void nghttp3_conn_set_max_concurrent_streams(nghttp3_conn * conn, size_t max_concurrent_streams) {
  conn->remote.bidi.max_concurrent_streams = max_concurrent_streams;
  nghttp3_qpack_decoder_set_max_concurrent_streams(&conn->qdec, max_concurrent_streams);
}

c_fn int nghttp3_conn_set_stream_user_data(nghttp3_conn * conn, int64_t stream_id, void * stream_user_data) {
  nghttp3_stream * stream = nghttp3_conn_find_stream(conn, stream_id);
  if (stream == ((void *)0)) {
    return -110;
  }
  stream->user_data = stream_user_data;
  return 0;
}

c_fn void * nghttp3_conn_get_stream_user_data(const nghttp3_conn * conn, int64_t stream_id) {
  nghttp3_stream * stream;
  ((void)(sizeof(((stream_id >= 0) ? 1 : 0))), __c_stmt_expr({ if (stream_id >= 0) { } else __assert_fail("stream_id >= 0", __FILE__, 3127, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((stream_id <= (int64_t)((1ULL << 62) - 1)) ? 1 : 0))), __c_stmt_expr({ if (stream_id <= (int64_t)((1ULL << 62) - 1)) { } else __assert_fail("stream_id <= (int64_t)NGHTTP3_MAX_VARINT", __FILE__, 3128, __PRETTY_FUNCTION__); }));
  stream = nghttp3_conn_find_stream(conn, stream_id);
  if (stream == ((void *)0)) {
    return ((void *)0);
  }
  return stream->user_data;
}

c_fn uint64_t nghttp3_conn_get_frame_payload_left(nghttp3_conn * conn, int64_t stream_id) {
  return nghttp3_conn_get_frame_payload_left2(conn, stream_id);
}

c_fn uint64_t nghttp3_conn_get_frame_payload_left2(const nghttp3_conn * conn, int64_t stream_id) {
  const nghttp3_stream * stream;
  int uni = 0;
  ((void)(sizeof(((stream_id >= 0) ? 1 : 0))), __c_stmt_expr({ if (stream_id >= 0) { } else __assert_fail("stream_id >= 0", __FILE__, 3148, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((stream_id <= (int64_t)((1ULL << 62) - 1)) ? 1 : 0))), __c_stmt_expr({ if (stream_id <= (int64_t)((1ULL << 62) - 1)) { } else __assert_fail("stream_id <= (int64_t)NGHTTP3_MAX_VARINT", __FILE__, 3149, __PRETTY_FUNCTION__); }));
  if (!nghttp3_client_stream_bidi(stream_id)) {
    uni = conn_remote_stream_uni(conn, stream_id);
    if (!uni) {
      return 0;
    }
  }
  stream = nghttp3_conn_find_stream(conn, stream_id);
  if (stream == ((void *)0)) {
    return 0;
  }
  if (uni && stream->type != 0U) {
    return 0;
  }
  return stream->rstate.left;
}

c_fn int nghttp3_conn_get_stream_priority_versioned(nghttp3_conn * conn, int pri_version, nghttp3_pri * dest, int64_t stream_id) {
  return nghttp3_conn_get_stream_priority2_versioned(conn, pri_version, dest, stream_id);
}

c_fn int nghttp3_conn_get_stream_priority2_versioned(const nghttp3_conn * conn, int pri_version, nghttp3_pri * dest, int64_t stream_id) {
  const nghttp3_stream * stream;
  (void)pri_version;
  ((void)(sizeof(((conn->server) ? 1 : 0))), __c_stmt_expr({ if (conn->server) { } else __assert_fail("conn->server", __FILE__, 3185, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((stream_id >= 0) ? 1 : 0))), __c_stmt_expr({ if (stream_id >= 0) { } else __assert_fail("stream_id >= 0", __FILE__, 3186, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((stream_id <= (int64_t)((1ULL << 62) - 1)) ? 1 : 0))), __c_stmt_expr({ if (stream_id <= (int64_t)((1ULL << 62) - 1)) { } else __assert_fail("stream_id <= (int64_t)NGHTTP3_MAX_VARINT", __FILE__, 3187, __PRETTY_FUNCTION__); }));
  if (!nghttp3_client_stream_bidi(stream_id)) {
    return -101;
  }
  stream = nghttp3_conn_find_stream(conn, stream_id);
  if (stream == ((void *)0)) {
    return -110;
  }
  *dest = stream->node.pri;
  return 0;
}

c_fn int nghttp3_conn_set_client_stream_priority(nghttp3_conn * conn, int64_t stream_id, const uint8_t * data, size_t datalen) {
  nghttp3_stream * stream;
  nghttp3_frame * fr;
  int rv;
  uint8_t * buf = ((void *)0);
  ((void)(sizeof(((!conn->server) ? 1 : 0))), __c_stmt_expr({ if (!conn->server) { } else __assert_fail("!conn->server", __FILE__, 3212, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((stream_id >= 0) ? 1 : 0))), __c_stmt_expr({ if (stream_id >= 0) { } else __assert_fail("stream_id >= 0", __FILE__, 3213, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((stream_id <= (int64_t)((1ULL << 62) - 1)) ? 1 : 0))), __c_stmt_expr({ if (stream_id <= (int64_t)((1ULL << 62) - 1)) { } else __assert_fail("stream_id <= (int64_t)NGHTTP3_MAX_VARINT", __FILE__, 3214, __PRETTY_FUNCTION__); }));
  if (!nghttp3_client_stream_bidi(stream_id)) {
    return -101;
  }
  stream = nghttp3_conn_find_stream(conn, stream_id);
  if (stream == ((void *)0)) {
    return -110;
  }
  if (datalen) {
    buf = nghttp3_mem_malloc(conn->mem, datalen);
    if (buf == ((void *)0)) {
      return -901;
    }
    memcpy(buf, data, datalen);
  }
  ((void)(sizeof(((conn->tx.ctrl) ? 1 : 0))), __c_stmt_expr({ if (conn->tx.ctrl) { } else __assert_fail("conn->tx.ctrl", __FILE__, 3234, __PRETTY_FUNCTION__); }));
  rv = nghttp3_stream_frq_emplace(conn->tx.ctrl, &fr);
  if (rv != 0) {
    nghttp3_mem_free(conn->mem, buf);
    return rv;
  }
  fr->priority_update = (nghttp3_frame_priority_update){ 984832U, stream_id, { { buf, datalen } } };
  return 0;
}

c_fn int nghttp3_conn_set_server_stream_priority_versioned(nghttp3_conn * conn, int64_t stream_id, int pri_version, const nghttp3_pri * pri) {
  nghttp3_stream * stream;
  (void)pri_version;
  ((void)(sizeof(((conn->server) ? 1 : 0))), __c_stmt_expr({ if (conn->server) { } else __assert_fail("conn->server", __FILE__, 3259, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((pri->urgency < (7 + 1)) ? 1 : 0))), __c_stmt_expr({ if (pri->urgency < (7 + 1)) { } else __assert_fail("pri->urgency < NGHTTP3_URGENCY_LEVELS", __FILE__, 3260, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((pri->inc == 0 || pri->inc == 1) ? 1 : 0))), __c_stmt_expr({ if (pri->inc == 0 || pri->inc == 1) { } else __assert_fail("pri->inc == 0 || pri->inc == 1", __FILE__, 3261, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((stream_id >= 0) ? 1 : 0))), __c_stmt_expr({ if (stream_id >= 0) { } else __assert_fail("stream_id >= 0", __FILE__, 3262, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((stream_id <= (int64_t)((1ULL << 62) - 1)) ? 1 : 0))), __c_stmt_expr({ if (stream_id <= (int64_t)((1ULL << 62) - 1)) { } else __assert_fail("stream_id <= (int64_t)NGHTTP3_MAX_VARINT", __FILE__, 3263, __PRETTY_FUNCTION__); }));
  if (!nghttp3_client_stream_bidi(stream_id)) {
    return -101;
  }
  stream = nghttp3_conn_find_stream(conn, stream_id);
  if (stream == ((void *)0)) {
    return -110;
  }
  stream->flags |= 1024U;
  return conn_update_stream_priority(conn, stream, pri);
}

c_fn int nghttp3_conn_is_drained(nghttp3_conn * conn) {
  return nghttp3_conn_is_drained2(conn);
}

c_fn int nghttp3_conn_is_drained2(const nghttp3_conn * conn) {
  ((void)(sizeof(((conn->server) ? 1 : 0))), __c_stmt_expr({ if (conn->server) { } else __assert_fail("conn->server", __FILE__, 3284, __PRETTY_FUNCTION__); }));
  return (conn->flags & 16U) && conn->remote.bidi.num_streams == 0 && nghttp3_stream_outq_write_done(conn->tx.ctrl) && nghttp3_ringbuf_len(&conn->tx.ctrl->frq) == 0;
}

c_fn int nghttp3_conn_is_stream_flushed(const nghttp3_conn * conn, int64_t stream_id) {
  nghttp3_stream * stream = nghttp3_conn_find_stream(conn, stream_id);
  const nghttp3_frame * fr;
  if (!stream) {
    return 1;
  }
  if (!nghttp3_stream_outq_write_done(stream)) {
    return 0;
  }
  if (nghttp3_ringbuf_len(&stream->frq) == 0) {
    return 1;
  }
  fr = nghttp3_ringbuf_get(&stream->frq, 0);
  return fr->hd.type == 0U;
}

c_tu_end connTU

end Nghttp3.Lib.Conn
