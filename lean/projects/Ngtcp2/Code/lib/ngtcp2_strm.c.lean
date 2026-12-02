import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Strm

open C99

c_tu_begin sourceTU "lib/ngtcp2_strm.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef __int64_t int64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint16_t uint16_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef long ptrdiff_t;

c_typedef ptrdiff_t ngtcp2_ssize;

c_typedef void * (*ngtcp2_malloc)(size_t, void *);

c_typedef void (*ngtcp2_free)(void *, void *);

c_typedef void * (*ngtcp2_calloc)(size_t, size_t, void *);

c_typedef void * (*ngtcp2_realloc)(void *, size_t, void *);

c_struct ngtcp2_mem {
  void * user_data;
  ngtcp2_malloc malloc;
  ngtcp2_free free;
  ngtcp2_calloc calloc;
  ngtcp2_realloc realloc;
};

c_typedef struct ngtcp2_mem ngtcp2_mem;

c_typedef uint64_t ngtcp2_tstamp;

c_typedef uint64_t ngtcp2_duration;

c_struct ngtcp2_cid {
  size_t datalen;
  uint8_t data[20];
};

c_typedef struct ngtcp2_cid ngtcp2_cid;

c_struct ngtcp2_vec {
  uint8_t * base;
  size_t len;
};

c_typedef struct ngtcp2_vec ngtcp2_vec;

c_struct ngtcp2_stateless_reset_token {
  uint8_t data[16];
};

c_typedef struct ngtcp2_stateless_reset_token ngtcp2_stateless_reset_token;

c_struct ngtcp2_path_challenge_data {
  uint8_t data[8];
};

c_typedef struct ngtcp2_path_challenge_data ngtcp2_path_challenge_data;

c_proto int ngtcp2_err_is_fatal(int liberr);

c_proto void * ngtcp2_mem_malloc(const ngtcp2_mem * mem, size_t size);

c_proto void ngtcp2_mem_free(const ngtcp2_mem * mem, void * ptr);

c_struct ngtcp2_range {
  uint64_t begin;
  uint64_t end;
};

c_typedef struct ngtcp2_range ngtcp2_range;

c_struct ngtcp2_buf {
  uint8_t * begin;
  uint8_t * end;
  uint8_t * pos;
  uint8_t * last;
};

c_typedef struct ngtcp2_buf ngtcp2_buf;

c_fn static inline size_t ngtcp2_buf_left(const ngtcp2_buf * buf) {
  return (size_t)(buf->end - buf->last);
}

c_fwd struct ngtcp2_memblock_hd;

c_typedef struct ngtcp2_memblock_hd ngtcp2_memblock_hd;

c_struct ngtcp2_memblock_hd {
  union {
    ngtcp2_memblock_hd * next;
    uint64_t pad;
  } ;
};

c_struct ngtcp2_balloc {
  const ngtcp2_mem * mem;
  size_t blklen;
  ngtcp2_memblock_hd * head;
  ngtcp2_buf buf;
};

c_typedef struct ngtcp2_balloc ngtcp2_balloc;

c_fwd struct ngtcp2_opl_entry;

c_typedef struct ngtcp2_opl_entry ngtcp2_opl_entry;

c_struct ngtcp2_opl_entry {
  ngtcp2_opl_entry * next;
};

c_struct ngtcp2_opl {
  ngtcp2_opl_entry * head;
};

c_typedef struct ngtcp2_opl ngtcp2_opl;

c_proto void ngtcp2_opl_push(ngtcp2_opl * opl, ngtcp2_opl_entry * ent);

c_fn static inline long long ngtcp2_max_long_long_int(long long a, long long b) {
  return a < b ? b : a;
}

c_fn static inline long ngtcp2_max_long_int(long a, long b) {
  return a < b ? b : a;
}

c_fn static inline int ngtcp2_max_int(int a, int b) {
  return a < b ? b : a;
}

c_fn static inline short ngtcp2_max_short_int(short a, short b) {
  return a < b ? b : a;
}

c_fn static inline signed char ngtcp2_max_signed_char(signed char a, signed char b) {
  return a < b ? b : a;
}

c_fn static inline char ngtcp2_max_char(char a, char b) {
  return a < b ? b : a;
}

c_fn static inline unsigned long long ngtcp2_max_unsigned_long_long_int(unsigned long long a, unsigned long long b) {
  return a < b ? b : a;
}

c_fn static inline unsigned long ngtcp2_max_unsigned_long_int(unsigned long a, unsigned long b) {
  return a < b ? b : a;
}

c_fn static inline unsigned int ngtcp2_max_unsigned_int(unsigned int a, unsigned int b) {
  return a < b ? b : a;
}

c_fn static inline unsigned short ngtcp2_max_unsigned_short_int(unsigned short a, unsigned short b) {
  return a < b ? b : a;
}

c_fn static inline unsigned char ngtcp2_max_unsigned_char(unsigned char a, unsigned char b) {
  return a < b ? b : a;
}

c_fn static inline long long ngtcp2_min_long_long_int(long long a, long long b) {
  return a < b ? a : b;
}

c_fn static inline long ngtcp2_min_long_int(long a, long b) {
  return a < b ? a : b;
}

c_fn static inline int ngtcp2_min_int(int a, int b) {
  return a < b ? a : b;
}

c_fn static inline short ngtcp2_min_short_int(short a, short b) {
  return a < b ? a : b;
}

c_fn static inline signed char ngtcp2_min_signed_char(signed char a, signed char b) {
  return a < b ? a : b;
}

c_fn static inline char ngtcp2_min_char(char a, char b) {
  return a < b ? a : b;
}

c_fn static inline unsigned long long ngtcp2_min_unsigned_long_long_int(unsigned long long a, unsigned long long b) {
  return a < b ? a : b;
}

c_fn static inline unsigned long ngtcp2_min_unsigned_long_int(unsigned long a, unsigned long b) {
  return a < b ? a : b;
}

c_fn static inline unsigned int ngtcp2_min_unsigned_int(unsigned int a, unsigned int b) {
  return a < b ? a : b;
}

c_fn static inline unsigned short ngtcp2_min_unsigned_short_int(unsigned short a, unsigned short b) {
  return a < b ? a : b;
}

c_fn static inline unsigned char ngtcp2_min_unsigned_char(unsigned char a, unsigned char b) {
  return a < b ? a : b;
}

c_struct ngtcp2_objalloc {
  ngtcp2_balloc balloc;
  ngtcp2_opl opl;
};

c_typedef struct ngtcp2_objalloc ngtcp2_objalloc;

c_proto void ngtcp2_objalloc_init(ngtcp2_objalloc * objalloc, size_t blklen, const ngtcp2_mem * mem);

c_typedef void ngtcp2_ksl_key;

c_fwd struct ngtcp2_ksl_node;

c_typedef struct ngtcp2_ksl_node ngtcp2_ksl_node;

c_fwd struct ngtcp2_ksl_blk;

c_typedef struct ngtcp2_ksl_blk ngtcp2_ksl_blk;

c_struct ngtcp2_ksl_node {
  union {
    ngtcp2_ksl_blk * blk;
    void * data;
  } ;
};

c_struct ngtcp2_ksl_blk {
  union {
    struct {
      ngtcp2_ksl_blk * next;
      ngtcp2_ksl_blk * prev;
      ngtcp2_ksl_node nodes[32];
      uint8_t * keys;
      uint32_t n;
      uint16_t aligned_keylen;
      uint8_t leaf;
    } ;
    ngtcp2_opl_entry oplent;
  } ;
};

c_fn static inline void ngtcp2_objalloc_ksl_blk_init(ngtcp2_objalloc * objalloc, size_t nmemb, const ngtcp2_mem * mem) {
  ngtcp2_objalloc_init(objalloc, (((sizeof(ngtcp2_ksl_blk)) + 15U) & ~(size_t)15U) * nmemb, mem);
}

c_fn static inline void ngtcp2_objalloc_ksl_blk_release(ngtcp2_objalloc * objalloc, ngtcp2_ksl_blk * obj) {
  ngtcp2_opl_push(&objalloc->opl, &obj->oplent);
}

c_typedef int (*ngtcp2_ksl_compar)(const ngtcp2_ksl_key *, const ngtcp2_ksl_key *);

c_fwd struct ngtcp2_ksl;

c_typedef struct ngtcp2_ksl ngtcp2_ksl;

c_typedef size_t (*ngtcp2_ksl_search)(const ngtcp2_ksl *, ngtcp2_ksl_blk *, const ngtcp2_ksl_key *);

c_fwd struct ngtcp2_ksl_it;

c_typedef struct ngtcp2_ksl_it ngtcp2_ksl_it;

c_struct ngtcp2_ksl_it {
  ngtcp2_ksl_blk * blk;
  size_t i;
};

c_struct ngtcp2_ksl {
  ngtcp2_objalloc blkalloc;
  ngtcp2_ksl_blk * root;
  ngtcp2_ksl_blk * front;
  ngtcp2_ksl_blk * back;
  ngtcp2_ksl_compar compar;
  ngtcp2_ksl_search search;
  size_t n;
  size_t keylen;
  size_t aligned_keylen;
};

c_proto void ngtcp2_ksl_init(ngtcp2_ksl * ksl, ngtcp2_ksl_compar compar, ngtcp2_ksl_search search, size_t keylen, const ngtcp2_mem * mem);

c_proto void ngtcp2_ksl_free(ngtcp2_ksl * ksl);

c_proto int ngtcp2_ksl_insert(ngtcp2_ksl * ksl, ngtcp2_ksl_it * it, const ngtcp2_ksl_key * key, void * data);

c_proto int ngtcp2_ksl_remove_hint(ngtcp2_ksl * ksl, ngtcp2_ksl_it * it, const ngtcp2_ksl_it * hint, const ngtcp2_ksl_key * key);

c_proto ngtcp2_ksl_it ngtcp2_ksl_begin(const ngtcp2_ksl * ksl);

c_proto size_t ngtcp2_ksl_len(const ngtcp2_ksl * ksl);

c_proto void ngtcp2_ksl_clear(ngtcp2_ksl * ksl);

c_fn static inline const ngtcp2_ksl_key * ngtcp2_ksl_blk_nth_key(const ngtcp2_ksl_blk * blk, size_t n) {
  return blk->keys + n * blk->aligned_keylen;
}

c_fn static inline void * ngtcp2_ksl_it_get(const ngtcp2_ksl_it * it) {
  return it->blk->nodes[it->i].data;
}

c_fn static inline void ngtcp2_ksl_it_next(ngtcp2_ksl_it * it) {
  if (++it->i == it->blk->n && it->blk->next) {
    it->blk = it->blk->next;
    it->i = 0;
  }
}

c_fn static inline int ngtcp2_ksl_it_end(const ngtcp2_ksl_it * it) {
  return it->blk->n == it->i && it->blk->next == ((void *)0);
}

c_fn static inline const ngtcp2_ksl_key * ngtcp2_ksl_it_key(const ngtcp2_ksl_it * it) {
  return ngtcp2_ksl_blk_nth_key(it->blk, it->i);
}

c_fn static inline int ngtcp2_ksl_range_compar(const ngtcp2_ksl_key * lhs, const ngtcp2_ksl_key * rhs) {
  const ngtcp2_range * a = (const ngtcp2_range *)lhs;
  const ngtcp2_range * b = (const ngtcp2_range *)rhs;
  return a->begin < b->begin;
}

c_fn static inline int ngtcp2_ksl_range_exclusive_compar(const ngtcp2_ksl_key * lhs, const ngtcp2_ksl_key * rhs) {
  const ngtcp2_range * a = (const ngtcp2_range *)lhs;
  const ngtcp2_range * b = (const ngtcp2_range *)rhs;
  return a->begin < b->begin && !(ngtcp2_max_unsigned_long_int((a->begin), (b->begin)) < ngtcp2_min_unsigned_long_int((a->end), (b->end)));
}

c_fn static inline int ngtcp2_ksl_uint64_less(const ngtcp2_ksl_key * lhs, const ngtcp2_ksl_key * rhs) {
  return *(const uint64_t *)lhs < *(const uint64_t *)rhs;
}

c_proto size_t ngtcp2_ksl_uint64_less_search(const ngtcp2_ksl * ksl, ngtcp2_ksl_blk * blk, const ngtcp2_ksl_key * key);

c_fn static inline int ngtcp2_ksl_int64_greater(const ngtcp2_ksl_key * lhs, const ngtcp2_ksl_key * rhs) {
  return *(const int64_t *)lhs > *(const int64_t *)rhs;
}

c_struct ngtcp2_rob {
  ngtcp2_ksl gapksl;
  ngtcp2_ksl dataksl;
  const ngtcp2_mem * mem;
  size_t chunk;
};

c_typedef struct ngtcp2_rob ngtcp2_rob;

c_proto int ngtcp2_rob_init(ngtcp2_rob * rob, size_t chunk, const ngtcp2_mem * mem);

c_proto void ngtcp2_rob_free(ngtcp2_rob * rob);

c_proto ngtcp2_ssize ngtcp2_rob_push(ngtcp2_rob * rob, uint64_t offset, const uint8_t * data, size_t datalen);

c_proto void ngtcp2_rob_remove_prefix(ngtcp2_rob * rob, uint64_t offset);

c_proto size_t ngtcp2_rob_data_at(const ngtcp2_rob * rob, const uint8_t * * pdest, uint64_t offset);

c_proto void ngtcp2_rob_pop(ngtcp2_rob * rob, uint64_t offset, size_t len);

c_proto uint64_t ngtcp2_rob_first_gap_offset(const ngtcp2_rob * rob);

c_struct ngtcp2_gaptr {
  ngtcp2_ksl gap;
  const ngtcp2_mem * mem;
};

c_typedef struct ngtcp2_gaptr ngtcp2_gaptr;

c_proto void ngtcp2_gaptr_init(ngtcp2_gaptr * gaptr, const ngtcp2_mem * mem);

c_proto void ngtcp2_gaptr_free(ngtcp2_gaptr * gaptr);

c_proto int ngtcp2_gaptr_push(ngtcp2_gaptr * gaptr, uint64_t offset, uint64_t datalen);

c_proto uint64_t ngtcp2_gaptr_first_gap_offset(const ngtcp2_gaptr * gaptr);

c_proto ngtcp2_range ngtcp2_gaptr_get_first_gap_after(const ngtcp2_gaptr * gaptr, uint64_t offset);

c_struct ngtcp2_pq_entry {
  size_t index;
};

c_typedef struct ngtcp2_pq_entry ngtcp2_pq_entry;

c_struct ngtcp2_frame_hd {
  uint64_t type;
};

c_typedef struct ngtcp2_frame_hd ngtcp2_frame_hd;

c_struct ngtcp2_stream {
  uint64_t type;
  uint8_t flags;
  int fin;
  int64_t stream_id;
  uint64_t offset;
  size_t datacnt;
  ngtcp2_vec * data;
};

c_typedef struct ngtcp2_stream ngtcp2_stream;

c_struct ngtcp2_ack_range {
  uint64_t gap;
  uint64_t len;
};

c_typedef struct ngtcp2_ack_range ngtcp2_ack_range;

c_struct ngtcp2_ack {
  uint64_t type;
  int64_t largest_ack;
  uint64_t ack_delay;
  ngtcp2_duration ack_delay_unscaled;
  struct {
    uint64_t ect0;
    uint64_t ect1;
    uint64_t ce;
  } ecn;
  uint64_t first_ack_range;
  size_t rangecnt;
  ngtcp2_ack_range * ranges;
};

c_typedef struct ngtcp2_ack ngtcp2_ack;

c_struct ngtcp2_padding {
  uint64_t type;
  size_t len;
};

c_typedef struct ngtcp2_padding ngtcp2_padding;

c_struct ngtcp2_reset_stream {
  uint64_t type;
  int64_t stream_id;
  uint64_t app_error_code;
  uint64_t final_size;
};

c_typedef struct ngtcp2_reset_stream ngtcp2_reset_stream;

c_struct ngtcp2_connection_close {
  uint64_t type;
  uint64_t error_code;
  uint64_t frame_type;
  size_t reasonlen;
  uint8_t * reason;
};

c_typedef struct ngtcp2_connection_close ngtcp2_connection_close;

c_struct ngtcp2_max_data {
  uint64_t type;
  uint64_t max_data;
};

c_typedef struct ngtcp2_max_data ngtcp2_max_data;

c_struct ngtcp2_max_stream_data {
  uint64_t type;
  int64_t stream_id;
  uint64_t max_stream_data;
};

c_typedef struct ngtcp2_max_stream_data ngtcp2_max_stream_data;

c_struct ngtcp2_max_streams {
  uint64_t type;
  uint64_t max_streams;
};

c_typedef struct ngtcp2_max_streams ngtcp2_max_streams;

c_struct ngtcp2_ping {
  uint64_t type;
};

c_typedef struct ngtcp2_ping ngtcp2_ping;

c_struct ngtcp2_data_blocked {
  uint64_t type;
  uint64_t max_data;
};

c_typedef struct ngtcp2_data_blocked ngtcp2_data_blocked;

c_struct ngtcp2_stream_data_blocked {
  uint64_t type;
  int64_t stream_id;
  uint64_t max_stream_data;
};

c_typedef struct ngtcp2_stream_data_blocked ngtcp2_stream_data_blocked;

c_struct ngtcp2_streams_blocked {
  uint64_t type;
  uint64_t max_streams;
};

c_typedef struct ngtcp2_streams_blocked ngtcp2_streams_blocked;

c_struct ngtcp2_new_connection_id {
  uint64_t type;
  uint64_t seq;
  uint64_t retire_prior_to;
  ngtcp2_cid cid;
  ngtcp2_stateless_reset_token token;
};

c_typedef struct ngtcp2_new_connection_id ngtcp2_new_connection_id;

c_struct ngtcp2_stop_sending {
  uint64_t type;
  int64_t stream_id;
  uint64_t app_error_code;
};

c_typedef struct ngtcp2_stop_sending ngtcp2_stop_sending;

c_struct ngtcp2_path_challenge {
  uint64_t type;
  ngtcp2_path_challenge_data data;
};

c_typedef struct ngtcp2_path_challenge ngtcp2_path_challenge;

c_struct ngtcp2_path_response {
  uint64_t type;
  ngtcp2_path_challenge_data data;
};

c_typedef struct ngtcp2_path_response ngtcp2_path_response;

c_struct ngtcp2_new_token {
  uint64_t type;
  uint64_t seq;
  uint8_t * token;
  size_t tokenlen;
};

c_typedef struct ngtcp2_new_token ngtcp2_new_token;

c_struct ngtcp2_retire_connection_id {
  uint64_t type;
  uint64_t seq;
};

c_typedef struct ngtcp2_retire_connection_id ngtcp2_retire_connection_id;

c_struct ngtcp2_handshake_done {
  uint64_t type;
};

c_typedef struct ngtcp2_handshake_done ngtcp2_handshake_done;

c_struct ngtcp2_datagram {
  uint64_t type;
  uint64_t dgram_id;
  size_t datacnt;
  ngtcp2_vec * data;
};

c_typedef struct ngtcp2_datagram ngtcp2_datagram;

c_union ngtcp2_frame {
  ngtcp2_frame_hd hd;
  ngtcp2_stream stream;
  ngtcp2_ack ack;
  ngtcp2_padding padding;
  ngtcp2_reset_stream reset_stream;
  ngtcp2_connection_close connection_close;
  ngtcp2_max_data max_data;
  ngtcp2_max_stream_data max_stream_data;
  ngtcp2_max_streams max_streams;
  ngtcp2_ping ping;
  ngtcp2_data_blocked data_blocked;
  ngtcp2_stream_data_blocked stream_data_blocked;
  ngtcp2_streams_blocked streams_blocked;
  ngtcp2_new_connection_id new_connection_id;
  ngtcp2_stop_sending stop_sending;
  ngtcp2_path_challenge path_challenge;
  ngtcp2_path_response path_response;
  ngtcp2_new_token new_token;
  ngtcp2_retire_connection_id retire_connection_id;
  ngtcp2_handshake_done handshake_done;
  ngtcp2_datagram datagram;
};

c_typedef union ngtcp2_frame ngtcp2_frame;

c_fwd struct ngtcp2_frame_chain;

c_typedef struct ngtcp2_frame_chain ngtcp2_frame_chain;

c_fwd struct ngtcp2_strm;

c_typedef struct ngtcp2_strm ngtcp2_strm;

c_struct ngtcp2_strm {
  union {
    struct {
      ngtcp2_pq_entry pe;
      uint64_t cycle;
      ngtcp2_objalloc * frc_objalloc;
      struct {
        ngtcp2_gaptr * acked_offset;
        uint64_t cont_acked_offset;
        ngtcp2_ksl * streamfrq;
        uint64_t offset;
        uint64_t max_offset;
        uint64_t last_blocked_offset;
        ngtcp2_tstamp last_max_stream_data_ts;
        size_t loss_count;
        int64_t last_lost_pkt_num;
        uint64_t stop_sending_app_error_code;
        uint64_t reset_stream_app_error_code;
      } tx;
      struct {
        ngtcp2_rob * rob;
        uint64_t cont_offset;
        uint64_t last_offset;
        uint64_t max_offset;
        uint64_t unsent_max_offset;
        uint64_t window;
        uint64_t app_error_code;
      } rx;
      const ngtcp2_mem * mem;
      int64_t stream_id;
      void * stream_user_data;
      uint64_t app_error_code;
      uint32_t flags;
    } ;
    ngtcp2_opl_entry oplent;
  } ;
};

c_proto void ngtcp2_strm_init(ngtcp2_strm * strm, int64_t stream_id, uint32_t flags, uint64_t max_rx_offset, uint64_t max_tx_offset, void * stream_user_data, ngtcp2_objalloc * frc_objalloc, const ngtcp2_mem * mem);

c_proto void ngtcp2_strm_free(ngtcp2_strm * strm);

c_proto uint64_t ngtcp2_strm_rx_offset(const ngtcp2_strm * strm);

c_proto ngtcp2_ssize ngtcp2_strm_recv_reordering(ngtcp2_strm * strm, const uint8_t * data, size_t datalen, uint64_t offset);

c_proto int ngtcp2_strm_update_rx_offset(ngtcp2_strm * strm, uint64_t offset);

c_proto void ngtcp2_strm_shutdown(ngtcp2_strm * strm, uint32_t flags);

c_proto int ngtcp2_strm_streamfrq_push(ngtcp2_strm * strm, ngtcp2_frame_chain * frc);

c_proto int ngtcp2_strm_streamfrq_pop(ngtcp2_strm * strm, ngtcp2_frame_chain * * pfrc, size_t left);

c_proto uint64_t ngtcp2_strm_streamfrq_unacked_offset(const ngtcp2_strm * strm);

c_proto ngtcp2_frame_chain * ngtcp2_strm_streamfrq_top(const ngtcp2_strm * strm);

c_proto int ngtcp2_strm_streamfrq_empty(const ngtcp2_strm * strm);

c_proto void ngtcp2_strm_streamfrq_clear(ngtcp2_strm * strm);

c_proto int ngtcp2_strm_is_tx_queued(const ngtcp2_strm * strm);

c_proto int ngtcp2_strm_is_all_tx_data_acked(const ngtcp2_strm * strm);

c_proto int ngtcp2_strm_is_all_tx_data_fin_acked(const ngtcp2_strm * strm);

c_proto ngtcp2_range ngtcp2_strm_get_unacked_range_after(const ngtcp2_strm * strm, uint64_t offset);

c_proto uint64_t ngtcp2_strm_get_acked_offset(const ngtcp2_strm * strm);

c_proto int ngtcp2_strm_ack_data(ngtcp2_strm * strm, uint64_t offset, uint64_t len);

c_proto void ngtcp2_strm_set_app_error_code(ngtcp2_strm * strm, uint64_t app_error_code);

c_proto int ngtcp2_strm_require_retransmit_reset_stream(const ngtcp2_strm * strm);

c_proto int ngtcp2_strm_require_retransmit_stop_sending(const ngtcp2_strm * strm);

c_proto int ngtcp2_strm_require_retransmit_max_stream_data(const ngtcp2_strm * strm, const ngtcp2_max_stream_data * fr);

c_proto int ngtcp2_strm_require_retransmit_stream_data_blocked(const ngtcp2_strm * strm, const ngtcp2_stream_data_blocked * fr);

c_proto size_t ngtcp2_strm_discard_ordered_data(ngtcp2_strm * strm, uint64_t rx_offset);

c_proto void ngtcp2_strm_discard_rx_data(ngtcp2_strm * strm);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_fwd struct ngtcp2_rtb_entry;

c_typedef struct ngtcp2_rtb_entry ngtcp2_rtb_entry;

c_struct ngtcp2_rtb_entry {
  union {
    struct {
      ngtcp2_rtb_entry * next;
      struct {
        int64_t pkt_num;
        uint8_t type;
        uint8_t flags;
      } hd;
      ngtcp2_frame_chain * frc;
      ngtcp2_tstamp ts;
      ngtcp2_tstamp lost_ts;
      uint64_t loss_recovery_id;
      size_t pktlen;
      struct {
        uint64_t delivered;
        ngtcp2_tstamp delivered_ts;
        ngtcp2_tstamp first_sent_ts;
        uint64_t tx_in_flight;
        uint64_t lost;
        int64_t pkt_id;
        int is_app_limited;
      } rst;
      uint16_t flags;
    } ;
    ngtcp2_opl_entry oplent;
  } ;
};

c_fn static inline void ngtcp2_objalloc_rtb_entry_init(ngtcp2_objalloc * objalloc, size_t nmemb, const ngtcp2_mem * mem) {
  ngtcp2_objalloc_init(objalloc, (((sizeof(ngtcp2_rtb_entry)) + 15U) & ~(size_t)15U) * nmemb, mem);
}

c_fn static inline void ngtcp2_objalloc_rtb_entry_release(ngtcp2_objalloc * objalloc, ngtcp2_rtb_entry * obj) {
  ngtcp2_opl_push(&objalloc->opl, &obj->oplent);
}

c_proto uint64_t ngtcp2_vec_len(const ngtcp2_vec * vec, size_t n);

c_proto ngtcp2_ssize ngtcp2_vec_split(ngtcp2_vec * dst, size_t * pdstcnt, ngtcp2_vec * src, size_t * psrccnt, int * psrc_tail_split, size_t left, size_t maxcnt);

c_proto size_t ngtcp2_vec_merge(ngtcp2_vec * dst, size_t * pdstcnt, int * pdst_tail_split, ngtcp2_vec * src, size_t * psrccnt, size_t left, size_t maxcnt);

c_proto void ngtcp2_vec_copy(ngtcp2_vec * dst, const ngtcp2_vec * src, size_t cnt);

c_fn static inline uint8_t * ngtcp2_vec_end(const ngtcp2_vec * v) {
  return v->base + v->len;
}

c_fn static inline void ngtcp2_vec_drop(ngtcp2_vec * v, size_t n) {
  v->base += n;
  v->len -= n;
}

c_struct ngtcp2_frame_chain_binder {
  size_t refcount;
  uint32_t flags;
};

c_typedef struct ngtcp2_frame_chain_binder ngtcp2_frame_chain_binder;

c_struct ngtcp2_frame_chain {
  union {
    struct {
      ngtcp2_frame_chain * next;
      ngtcp2_frame_chain_binder * binder;
      uint32_t flags;
      ngtcp2_frame fr;
      uint8_t buf[64];
    } ;
    ngtcp2_opl_entry oplent;
  } ;
};

c_fn static inline void ngtcp2_objalloc_frame_chain_init(ngtcp2_objalloc * objalloc, size_t nmemb, const ngtcp2_mem * mem) {
  ngtcp2_objalloc_init(objalloc, (((sizeof(ngtcp2_frame_chain)) + 15U) & ~(size_t)15U) * nmemb, mem);
}

c_fn static inline void ngtcp2_objalloc_frame_chain_release(ngtcp2_objalloc * objalloc, ngtcp2_frame_chain * obj) {
  ngtcp2_opl_push(&objalloc->opl, &obj->oplent);
}

c_proto int ngtcp2_frame_chain_stream_datacnt_objalloc_new(ngtcp2_frame_chain * * pfrc, size_t datacnt, ngtcp2_objalloc * objalloc, const ngtcp2_mem * mem);

c_proto void ngtcp2_frame_chain_objalloc_del(ngtcp2_frame_chain * frc, ngtcp2_objalloc * objalloc, const ngtcp2_mem * mem);

c_fn void ngtcp2_strm_init(ngtcp2_strm * strm, int64_t stream_id, uint32_t flags, uint64_t max_rx_offset, uint64_t max_tx_offset, void * stream_user_data, ngtcp2_objalloc * frc_objalloc, const ngtcp2_mem * mem) {
  *strm = (ngtcp2_strm){ { {
      { (18446744073709551615UL) }, 0, frc_objalloc, {
        0, 0, 0, 0, max_tx_offset, (18446744073709551615UL), (18446744073709551615UL), 0,
        -1, 0, 0
      }, { 0, 0, 0, max_rx_offset, max_rx_offset, max_rx_offset, 0 }, mem, stream_id, stream_user_data,
      0, flags
    } } };
}

c_fn void ngtcp2_strm_free(ngtcp2_strm * strm) {
  ngtcp2_ksl_it it;
  if (strm == ((void *)0)) {
    return;
  }
  if (strm->tx.streamfrq) {
    for (it = ngtcp2_ksl_begin(strm->tx.streamfrq); !ngtcp2_ksl_it_end(&it); ngtcp2_ksl_it_next(&it)) {
      ngtcp2_frame_chain_objalloc_del(ngtcp2_ksl_it_get(&it), strm->frc_objalloc, strm->mem);
    }
    ngtcp2_ksl_free(strm->tx.streamfrq);
    ngtcp2_mem_free(strm->mem, strm->tx.streamfrq);
  }
  if (strm->rx.rob) {
    ngtcp2_rob_free(strm->rx.rob);
    ngtcp2_mem_free(strm->mem, strm->rx.rob);
  }
  if (strm->tx.acked_offset) {
    ngtcp2_gaptr_free(strm->tx.acked_offset);
    ngtcp2_mem_free(strm->mem, strm->tx.acked_offset);
  }
}

c_fn static int strm_rob_init(ngtcp2_strm * strm) {
  int rv;
  ngtcp2_rob * rob = ngtcp2_mem_malloc(strm->mem, (sizeof((*rob))));
  if (rob == ((void *)0)) {
    return -501;
  }
  rv = ngtcp2_rob_init(rob, 8 * 1024, strm->mem);
  if (rv != 0) {
    ngtcp2_mem_free(strm->mem, rob);
    return rv;
  }
  strm->rx.rob = rob;
  return 0;
}

c_fn uint64_t ngtcp2_strm_rx_offset(const ngtcp2_strm * strm) {
  if (strm->rx.rob == ((void *)0)) {
    return strm->rx.cont_offset;
  }
  return ngtcp2_rob_first_gap_offset(strm->rx.rob);
}

c_fn static int strm_rob_heavily_fragmented(const ngtcp2_strm * strm) {
  size_t ngap = ngtcp2_ksl_len(&strm->rx.rob->gapksl);
  uint64_t rx_offset;
  uint64_t span;
  if (ngap <= 128) {
    return 0;
  }
  rx_offset = ngtcp2_rob_first_gap_offset(strm->rx.rob);
  ((void)(sizeof(((strm->rx.last_offset >= rx_offset) ? 1 : 0))), __c_stmt_expr({ if (strm->rx.last_offset >= rx_offset) { } else __assert_fail("strm->rx.last_offset >= rx_offset", __FILE__, 134, __PRETTY_FUNCTION__); }));
  span = strm->rx.last_offset - rx_offset;
  return ngap >= 4000 || ngap > 128 + span / 256;
}

c_fn ngtcp2_ssize ngtcp2_strm_recv_reordering(ngtcp2_strm * strm, const uint8_t * data, size_t datalen, uint64_t offset) {
  int rv;
  ngtcp2_ssize nwrite;
  if (strm->rx.rob == ((void *)0)) {
    rv = strm_rob_init(strm);
    if (rv != 0) {
      return rv;
    }
    if (strm->rx.cont_offset) {
      ngtcp2_rob_remove_prefix(strm->rx.rob, strm->rx.cont_offset);
    }
  }
  nwrite = ngtcp2_rob_push(strm->rx.rob, offset, data, datalen);
  if (nwrite < 0) {
    return nwrite;
  }
  if (strm_rob_heavily_fragmented(strm)) {
    return -503;
  }
  return nwrite;
}

c_fn int ngtcp2_strm_update_rx_offset(ngtcp2_strm * strm, uint64_t offset) {
  if (strm->rx.rob == ((void *)0)) {
    strm->rx.cont_offset = offset;
    return 0;
  }
  ngtcp2_rob_remove_prefix(strm->rx.rob, offset);
  if (strm_rob_heavily_fragmented(strm)) {
    return -503;
  }
  return 0;
}

c_fn void ngtcp2_strm_shutdown(ngtcp2_strm * strm, uint32_t flags) {
  strm->flags |= flags & (1U | 2U);
}

c_fn static int strm_streamfrq_init(ngtcp2_strm * strm) {
  ngtcp2_ksl * streamfrq = ngtcp2_mem_malloc(strm->mem, (sizeof((*streamfrq))));
  if (streamfrq == ((void *)0)) {
    return -501;
  }
  ngtcp2_ksl_init(streamfrq, ngtcp2_ksl_uint64_less, ngtcp2_ksl_uint64_less_search, (sizeof(uint64_t)), strm->mem);
  strm->tx.streamfrq = streamfrq;
  return 0;
}

c_fn int ngtcp2_strm_streamfrq_push(ngtcp2_strm * strm, ngtcp2_frame_chain * frc) {
  int rv;
  ((void)(sizeof(((frc->fr.hd.type == 8U || frc->fr.hd.type == 6U) ? 1 : 0))), __c_stmt_expr({ if (frc->fr.hd.type == 8U || frc->fr.hd.type == 6U) { } else __assert_fail("frc->fr.hd.type == NGTCP2_FRAME_STREAM || frc->fr.hd.type == NGTCP2_FRAME_CRYPTO", __FILE__, 208, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((frc->next == ((void *)0)) ? 1 : 0))), __c_stmt_expr({ if (frc->next == ((void *)0)) { } else __assert_fail("frc->next == NULL", __FILE__, 209, __PRETTY_FUNCTION__); }));
  if (strm->tx.streamfrq == ((void *)0)) {
    rv = strm_streamfrq_init(strm);
    if (rv != 0) {
      return rv;
    }
  } else
    if (ngtcp2_ksl_len(strm->tx.streamfrq) >= 8000) {
      return -503;
    }
  return ngtcp2_ksl_insert(strm->tx.streamfrq, ((void *)0), &frc->fr.stream.offset, frc);
}

c_fn static int strm_streamfrq_unacked_pop(ngtcp2_strm * strm, ngtcp2_frame_chain * * pfrc) {
  ngtcp2_frame_chain * frc;
  ngtcp2_frame_chain * nfrc;
  ngtcp2_stream * fr;
  ngtcp2_stream * nfr;
  uint64_t offset;
  uint64_t end_offset;
  size_t idx;
  size_t end_idx;
  uint64_t base_offset;
  uint64_t end_base_offset;
  ngtcp2_range gap;
  ngtcp2_vec * v;
  int rv;
  ngtcp2_ksl_it it;
  *pfrc = ((void *)0);
  ((void)(sizeof(((strm->tx.streamfrq) ? 1 : 0))), __c_stmt_expr({ if (strm->tx.streamfrq) { } else __assert_fail("strm->tx.streamfrq", __FILE__, 238, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((ngtcp2_ksl_len(strm->tx.streamfrq)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_ksl_len(strm->tx.streamfrq)) { } else __assert_fail("ngtcp2_ksl_len(strm->tx.streamfrq)", __FILE__, 239, __PRETTY_FUNCTION__); }));
  for (it = ngtcp2_ksl_begin(strm->tx.streamfrq); !ngtcp2_ksl_it_end(&it); ) {
    frc = ngtcp2_ksl_it_get(&it);
    fr = &frc->fr.stream;
    ngtcp2_ksl_remove_hint(strm->tx.streamfrq, &it, &it, &fr->offset);
    idx = 0;
    offset = fr->offset;
    base_offset = 0;
    gap = ngtcp2_strm_get_unacked_range_after(strm, offset);
    if (gap.begin < offset) {
      gap.begin = offset;
    }
    for (; idx < fr->datacnt && offset < gap.begin; ++idx) {
      v = &fr->data[idx];
      if (offset + v->len > gap.begin) {
        base_offset = gap.begin - offset;
        break;
      }
      offset += v->len;
    }
    if (idx == fr->datacnt) {
      if (fr->fin) {
        if (strm->flags & 64U) {
          ngtcp2_frame_chain_objalloc_del(frc, strm->frc_objalloc, strm->mem);
          ((void)(sizeof(((ngtcp2_ksl_len(strm->tx.streamfrq) == 0) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_ksl_len(strm->tx.streamfrq) == 0) { } else __assert_fail("ngtcp2_ksl_len(strm->tx.streamfrq) == 0", __FILE__, 270, __PRETTY_FUNCTION__); }));
          return 0;
        }
        fr->offset += ngtcp2_vec_len(fr->data, fr->datacnt);
        fr->datacnt = 0;
        *pfrc = frc;
        return 0;
      }
      if (fr->offset == 0 && fr->datacnt == 0 && strm->tx.offset == 0 && !(strm->flags & 128U)) {
        *pfrc = frc;
        return 0;
      }
      ngtcp2_frame_chain_objalloc_del(frc, strm->frc_objalloc, strm->mem);
      continue;
    }
    ((void)(sizeof(((gap.begin == offset + base_offset) ? 1 : 0))), __c_stmt_expr({ if (gap.begin == offset + base_offset) { } else __assert_fail("gap.begin == offset + base_offset", __FILE__, 294, __PRETTY_FUNCTION__); }));
    end_idx = idx;
    end_offset = offset;
    end_base_offset = 0;
    for (; end_idx < fr->datacnt; ++end_idx) {
      v = &fr->data[end_idx];
      if (end_offset + v->len > gap.end) {
        end_base_offset = gap.end - end_offset;
        break;
      }
      end_offset += v->len;
    }
    if (fr->offset == offset && base_offset == 0 && fr->datacnt == end_idx) {
      *pfrc = frc;
      return 0;
    }
    if (fr->datacnt == end_idx) {
      memmove(fr->data, fr->data + idx, (sizeof((fr->data[0]))) * (end_idx - idx));
      ((void)(sizeof(((fr->data[0].len > base_offset) ? 1 : 0))), __c_stmt_expr({ if (fr->data[0].len > base_offset) { } else __assert_fail("fr->data[0].len > base_offset", __FILE__, 318, __PRETTY_FUNCTION__); }));
      fr->offset = offset + base_offset;
      fr->datacnt = end_idx - idx;
      ngtcp2_vec_drop(&fr->data[0], (size_t)base_offset);
      *pfrc = frc;
      return 0;
    }
    rv = ngtcp2_frame_chain_stream_datacnt_objalloc_new(&nfrc, fr->datacnt - end_idx, strm->frc_objalloc, strm->mem);
    if (rv != 0) {
      ngtcp2_frame_chain_objalloc_del(frc, strm->frc_objalloc, strm->mem);
      return rv;
    }
    nfrc->flags |= frc->flags & 2U;
    nfr = &nfrc->fr.stream;
    memcpy(nfr->data, fr->data + end_idx, (sizeof((nfr->data[0]))) * (fr->datacnt - end_idx));
    ((void)(sizeof(((nfr->data[0].len > end_base_offset) ? 1 : 0))), __c_stmt_expr({ if (nfr->data[0].len > end_base_offset) { } else __assert_fail("nfr->data[0].len > end_base_offset", __FILE__, 341, __PRETTY_FUNCTION__); }));
    nfr->type = fr->type;
    nfr->flags = 0;
    nfr->fin = fr->fin;
    nfr->stream_id = fr->stream_id;
    nfr->offset = end_offset + end_base_offset;
    nfr->datacnt = fr->datacnt - end_idx;
    ngtcp2_vec_drop(&nfr->data[0], (size_t)end_base_offset);
    rv = ngtcp2_ksl_insert(strm->tx.streamfrq, ((void *)0), &nfr->offset, nfrc);
    if (rv != 0) {
      ((void)(sizeof(((ngtcp2_err_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal(rv)) { } else __assert_fail("ngtcp2_err_is_fatal(rv)", __FILE__, 353, __PRETTY_FUNCTION__); }));
      ngtcp2_frame_chain_objalloc_del(nfrc, strm->frc_objalloc, strm->mem);
      ngtcp2_frame_chain_objalloc_del(frc, strm->frc_objalloc, strm->mem);
      return rv;
    }
    if (end_base_offset) {
      ++end_idx;
      frc->flags |= 2U;
    } else {
      frc->flags &= ~2U;
    }
    memmove(fr->data, fr->data + idx, (sizeof((fr->data[0]))) * (end_idx - idx));
    ((void)(sizeof(((fr->data[0].len > base_offset) ? 1 : 0))), __c_stmt_expr({ if (fr->data[0].len > base_offset) { } else __assert_fail("fr->data[0].len > base_offset", __FILE__, 369, __PRETTY_FUNCTION__); }));
    fr->fin = 0;
    fr->offset = offset + base_offset;
    fr->datacnt = end_idx - idx;
    if (end_base_offset) {
      ((void)(sizeof(((fr->data[fr->datacnt - 1].len > end_base_offset) ? 1 : 0))), __c_stmt_expr({ if (fr->data[fr->datacnt - 1].len > end_base_offset) { } else __assert_fail("fr->data[fr->datacnt - 1].len > end_base_offset", __FILE__, 376, __PRETTY_FUNCTION__); }));
      fr->data[fr->datacnt - 1].len = (size_t)end_base_offset;
    }
    ngtcp2_vec_drop(&fr->data[0], (size_t)base_offset);
    *pfrc = frc;
    return 0;
  }
  return 0;
}

c_fn int ngtcp2_strm_streamfrq_pop(ngtcp2_strm * strm, ngtcp2_frame_chain * * pfrc, size_t left) {
  ngtcp2_stream * fr;
  ngtcp2_stream * nfr;
  ngtcp2_frame_chain * frc;
  ngtcp2_frame_chain * nfrc;
  int rv;
  size_t nmerged;
  uint64_t datalen;
  ngtcp2_vec data[256];
  size_t datacnt;
  uint64_t unacked_offset;
  int tail_split;
  if (strm->tx.streamfrq == ((void *)0) || ngtcp2_ksl_len(strm->tx.streamfrq) == 0) {
    *pfrc = ((void *)0);
    return 0;
  }
  rv = strm_streamfrq_unacked_pop(strm, &frc);
  if (rv != 0) {
    return rv;
  }
  if (frc == ((void *)0)) {
    *pfrc = ((void *)0);
    return 0;
  }
  fr = &frc->fr.stream;
  datalen = ngtcp2_vec_len(fr->data, fr->datacnt);
  if ((fr->type == 8U && (left < datalen && left < 256)) || (left == 0 && datalen)) {
    rv = ngtcp2_ksl_insert(strm->tx.streamfrq, ((void *)0), &fr->offset, frc);
    if (rv != 0) {
      ((void)(sizeof(((ngtcp2_err_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal(rv)) { } else __assert_fail("ngtcp2_err_is_fatal(rv)", __FILE__, 428, __PRETTY_FUNCTION__); }));
      ngtcp2_frame_chain_objalloc_del(frc, strm->frc_objalloc, strm->mem);
      return rv;
    }
    *pfrc = ((void *)0);
    return 0;
  }
  if (datalen > left) {
    datacnt = 0;
    tail_split = 0;
    ngtcp2_vec_split(data, &datacnt, fr->data, &fr->datacnt, &tail_split, left, 256);
    ((void)(sizeof(((fr->datacnt > 0) ? 1 : 0))), __c_stmt_expr({ if (fr->datacnt > 0) { } else __assert_fail("fr->datacnt > 0", __FILE__, 444, __PRETTY_FUNCTION__); }));
    ((void)(sizeof(((datacnt > 0) ? 1 : 0))), __c_stmt_expr({ if (datacnt > 0) { } else __assert_fail("datacnt > 0", __FILE__, 445, __PRETTY_FUNCTION__); }));
    rv = ngtcp2_frame_chain_stream_datacnt_objalloc_new(&nfrc, datacnt, strm->frc_objalloc, strm->mem);
    if (rv != 0) {
      ((void)(sizeof(((ngtcp2_err_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal(rv)) { } else __assert_fail("ngtcp2_err_is_fatal(rv)", __FILE__, 450, __PRETTY_FUNCTION__); }));
      ngtcp2_frame_chain_objalloc_del(frc, strm->frc_objalloc, strm->mem);
      return rv;
    }
    nfrc->flags |= frc->flags & 2U;
    nfr = &nfrc->fr.stream;
    nfr->type = fr->type;
    nfr->flags = 0;
    nfr->fin = fr->fin;
    nfr->stream_id = fr->stream_id;
    nfr->offset = fr->offset + left;
    nfr->datacnt = datacnt;
    ngtcp2_vec_copy(nfr->data, data, datacnt);
    rv = ngtcp2_ksl_insert(strm->tx.streamfrq, ((void *)0), &nfr->offset, nfrc);
    if (rv != 0) {
      ((void)(sizeof(((ngtcp2_err_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal(rv)) { } else __assert_fail("ngtcp2_err_is_fatal(rv)", __FILE__, 467, __PRETTY_FUNCTION__); }));
      ngtcp2_frame_chain_objalloc_del(nfrc, strm->frc_objalloc, strm->mem);
      ngtcp2_frame_chain_objalloc_del(frc, strm->frc_objalloc, strm->mem);
      return rv;
    }
    if (tail_split) {
      frc->flags |= 2U;
    } else {
      frc->flags &= ~2U;
    }
    fr->fin = 0;
    *pfrc = frc;
    return 0;
  }
  left -= (size_t)datalen;
  ngtcp2_vec_copy(data, fr->data, fr->datacnt);
  datacnt = fr->datacnt;
  for (; left && ngtcp2_ksl_len(strm->tx.streamfrq); ) {
    unacked_offset = ngtcp2_strm_streamfrq_unacked_offset(strm);
    if (unacked_offset != fr->offset + datalen) {
      ((void)(sizeof(((fr->offset + datalen < unacked_offset) ? 1 : 0))), __c_stmt_expr({ if (fr->offset + datalen < unacked_offset) { } else __assert_fail("fr->offset + datalen < unacked_offset", __FILE__, 495, __PRETTY_FUNCTION__); }));
      break;
    }
    rv = strm_streamfrq_unacked_pop(strm, &nfrc);
    if (rv != 0) {
      ((void)(sizeof(((ngtcp2_err_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal(rv)) { } else __assert_fail("ngtcp2_err_is_fatal(rv)", __FILE__, 501, __PRETTY_FUNCTION__); }));
      ngtcp2_frame_chain_objalloc_del(frc, strm->frc_objalloc, strm->mem);
      return rv;
    }
    if (nfrc == ((void *)0)) {
      break;
    }
    nfr = &nfrc->fr.stream;
    if (nfr->fin && nfr->datacnt == 0) {
      fr->fin = 1;
      ngtcp2_frame_chain_objalloc_del(nfrc, strm->frc_objalloc, strm->mem);
      break;
    }
    tail_split = (frc->flags & 2U);
    nmerged = ngtcp2_vec_merge(data, &datacnt, &tail_split, nfr->data, &nfr->datacnt, left, 256);
    if (tail_split || (nfr->datacnt == 0 && (nfrc->flags & 2U))) {
      frc->flags |= 2U;
    } else {
      frc->flags &= ~2U;
    }
    if (nmerged == 0) {
      rv = ngtcp2_ksl_insert(strm->tx.streamfrq, ((void *)0), &nfr->offset, nfrc);
      if (rv != 0) {
        ((void)(sizeof(((ngtcp2_err_is_fatal(rv)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_err_is_fatal(rv)) { } else __assert_fail("ngtcp2_err_is_fatal(rv)", __FILE__, 532, __PRETTY_FUNCTION__); }));
        ngtcp2_frame_chain_objalloc_del(nfrc, strm->frc_objalloc, strm->mem);
        ngtcp2_frame_chain_objalloc_del(frc, strm->frc_objalloc, strm->mem);
        return rv;
      }
      break;
    }
    datalen += nmerged;
    left -= nmerged;
    if (nfr->datacnt == 0) {
      fr->fin = nfr->fin;
      ngtcp2_frame_chain_objalloc_del(nfrc, strm->frc_objalloc, strm->mem);
      continue;
    }
    nfr->offset += nmerged;
    rv = ngtcp2_ksl_insert(strm->tx.streamfrq, ((void *)0), &nfr->offset, nfrc);
    if (rv != 0) {
      ngtcp2_frame_chain_objalloc_del(nfrc, strm->frc_objalloc, strm->mem);
      ngtcp2_frame_chain_objalloc_del(frc, strm->frc_objalloc, strm->mem);
      return rv;
    }
    break;
  }
  if (datacnt == fr->datacnt) {
    if (datacnt > 0) {
      fr->data[datacnt - 1] = data[datacnt - 1];
    }
    *pfrc = frc;
    return 0;
  }
  ((void)(sizeof(((datacnt > fr->datacnt) ? 1 : 0))), __c_stmt_expr({ if (datacnt > fr->datacnt) { } else __assert_fail("datacnt > fr->datacnt", __FILE__, 573, __PRETTY_FUNCTION__); }));
  rv = ngtcp2_frame_chain_stream_datacnt_objalloc_new(&nfrc, datacnt, strm->frc_objalloc, strm->mem);
  if (rv != 0) {
    ngtcp2_frame_chain_objalloc_del(frc, strm->frc_objalloc, strm->mem);
    return rv;
  }
  nfrc->flags |= frc->flags & 2U;
  nfr = &nfrc->fr.stream;
  nfr->type = fr->type;
  nfr->flags = fr->flags;
  nfr->fin = fr->fin;
  nfr->stream_id = fr->stream_id;
  nfr->offset = fr->offset;
  nfr->datacnt = datacnt;
  ngtcp2_vec_copy(nfr->data, data, datacnt);
  ngtcp2_frame_chain_objalloc_del(frc, strm->frc_objalloc, strm->mem);
  *pfrc = nfrc;
  return 0;
}

c_fn uint64_t ngtcp2_strm_streamfrq_unacked_offset(const ngtcp2_strm * strm) {
  ngtcp2_frame_chain * frc;
  ngtcp2_stream * fr;
  ngtcp2_range gap;
  ngtcp2_ksl_it it;
  uint64_t datalen;
  ((void)(sizeof(((strm->tx.streamfrq) ? 1 : 0))), __c_stmt_expr({ if (strm->tx.streamfrq) { } else __assert_fail("strm->tx.streamfrq", __FILE__, 606, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((ngtcp2_ksl_len(strm->tx.streamfrq)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_ksl_len(strm->tx.streamfrq)) { } else __assert_fail("ngtcp2_ksl_len(strm->tx.streamfrq)", __FILE__, 607, __PRETTY_FUNCTION__); }));
  for (it = ngtcp2_ksl_begin(strm->tx.streamfrq); !ngtcp2_ksl_it_end(&it); ngtcp2_ksl_it_next(&it)) {
    frc = ngtcp2_ksl_it_get(&it);
    fr = &frc->fr.stream;
    if (fr->datacnt == 0) {
      if (fr->fin) {
        if (!(strm->flags & 64U)) {
          return fr->offset;
        }
      } else
        if (fr->offset == 0 && strm->tx.offset == 0 && !(strm->flags & 128U)) {
          return fr->offset;
        }
      continue;
    }
    gap = ngtcp2_strm_get_unacked_range_after(strm, fr->offset);
    datalen = ngtcp2_vec_len(fr->data, fr->datacnt);
    if (gap.begin <= fr->offset) {
      return fr->offset;
    }
    if (gap.begin < fr->offset + datalen) {
      return gap.begin;
    }
    if (fr->offset + datalen == gap.begin && fr->fin && !(strm->flags & 64U)) {
      return fr->offset + datalen;
    }
  }
  return (uint64_t)-1;
}

c_fn ngtcp2_frame_chain * ngtcp2_strm_streamfrq_top(const ngtcp2_strm * strm) {
  ngtcp2_ksl_it it;
  ((void)(sizeof(((strm->tx.streamfrq) ? 1 : 0))), __c_stmt_expr({ if (strm->tx.streamfrq) { } else __assert_fail("strm->tx.streamfrq", __FILE__, 655, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((ngtcp2_ksl_len(strm->tx.streamfrq)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_ksl_len(strm->tx.streamfrq)) { } else __assert_fail("ngtcp2_ksl_len(strm->tx.streamfrq)", __FILE__, 656, __PRETTY_FUNCTION__); }));
  it = ngtcp2_ksl_begin(strm->tx.streamfrq);
  return ngtcp2_ksl_it_get(&it);
}

c_fn int ngtcp2_strm_streamfrq_empty(const ngtcp2_strm * strm) {
  return strm->tx.streamfrq == ((void *)0) || ngtcp2_ksl_len(strm->tx.streamfrq) == 0;
}

c_fn void ngtcp2_strm_streamfrq_clear(ngtcp2_strm * strm) {
  ngtcp2_frame_chain * frc;
  ngtcp2_ksl_it it;
  if (strm->tx.streamfrq == ((void *)0)) {
    return;
  }
  for (it = ngtcp2_ksl_begin(strm->tx.streamfrq); !ngtcp2_ksl_it_end(&it); ngtcp2_ksl_it_next(&it)) {
    frc = ngtcp2_ksl_it_get(&it);
    ngtcp2_frame_chain_objalloc_del(frc, strm->frc_objalloc, strm->mem);
  }
  ngtcp2_ksl_clear(strm->tx.streamfrq);
}

c_fn int ngtcp2_strm_is_tx_queued(const ngtcp2_strm * strm) {
  return strm->pe.index != (18446744073709551615UL);
}

c_fn int ngtcp2_strm_is_all_tx_data_acked(const ngtcp2_strm * strm) {
  if (strm->tx.acked_offset == ((void *)0)) {
    return strm->tx.cont_acked_offset == strm->tx.offset;
  }
  return ngtcp2_gaptr_first_gap_offset(strm->tx.acked_offset) == strm->tx.offset;
}

c_fn int ngtcp2_strm_is_all_tx_data_fin_acked(const ngtcp2_strm * strm) {
  return (strm->flags & 64U) && ngtcp2_strm_is_all_tx_data_acked(strm);
}

c_fn ngtcp2_range ngtcp2_strm_get_unacked_range_after(const ngtcp2_strm * strm, uint64_t offset) {
  if (strm->tx.acked_offset == ((void *)0)) {
    return (ngtcp2_range){ strm->tx.cont_acked_offset, (18446744073709551615UL) };
  }
  return ngtcp2_gaptr_get_first_gap_after(strm->tx.acked_offset, offset);
}

c_fn uint64_t ngtcp2_strm_get_acked_offset(const ngtcp2_strm * strm) {
  if (strm->tx.acked_offset == ((void *)0)) {
    return strm->tx.cont_acked_offset;
  }
  return ngtcp2_gaptr_first_gap_offset(strm->tx.acked_offset);
}

c_fn static int strm_acked_offset_init(ngtcp2_strm * strm) {
  ngtcp2_gaptr * acked_offset = ngtcp2_mem_malloc(strm->mem, (sizeof((*acked_offset))));
  if (acked_offset == ((void *)0)) {
    return -501;
  }
  ngtcp2_gaptr_init(acked_offset, strm->mem);
  strm->tx.acked_offset = acked_offset;
  return 0;
}

c_fn int ngtcp2_strm_ack_data(ngtcp2_strm * strm, uint64_t offset, uint64_t len) {
  int rv;
  if (strm->tx.acked_offset == ((void *)0)) {
    if (strm->tx.cont_acked_offset == offset) {
      strm->tx.cont_acked_offset += len;
      return 0;
    }
    rv = strm_acked_offset_init(strm);
    if (rv != 0) {
      return rv;
    }
    rv = ngtcp2_gaptr_push(strm->tx.acked_offset, 0, strm->tx.cont_acked_offset);
    if (rv != 0) {
      return rv;
    }
  }
  rv = ngtcp2_gaptr_push(strm->tx.acked_offset, offset, len);
  if (rv != 0) {
    return rv;
  }
  if (ngtcp2_ksl_len(&strm->tx.acked_offset->gap) >= 4000) {
    return -503;
  }
  return 0;
}

c_fn void ngtcp2_strm_set_app_error_code(ngtcp2_strm * strm, uint64_t app_error_code) {
  if (strm->flags & 256U) {
    return;
  }
  ((void)(sizeof(((0 == strm->app_error_code) ? 1 : 0))), __c_stmt_expr({ if (0 == strm->app_error_code) { } else __assert_fail("0 == strm->app_error_code", __FILE__, 776, __PRETTY_FUNCTION__); }));
  strm->flags |= 256U;
  strm->app_error_code = app_error_code;
}

c_fn int ngtcp2_strm_require_retransmit_reset_stream(const ngtcp2_strm * strm) {
  return !ngtcp2_strm_is_all_tx_data_fin_acked(strm);
}

c_fn int ngtcp2_strm_require_retransmit_stop_sending(const ngtcp2_strm * strm) {
  return !(strm->flags & 1U) || ngtcp2_strm_rx_offset(strm) != strm->rx.last_offset;
}

c_fn int ngtcp2_strm_require_retransmit_max_stream_data(const ngtcp2_strm * strm, const ngtcp2_max_stream_data * fr) {
  return fr->max_stream_data == strm->rx.max_offset && !(strm->flags & (1U | 16U));
}

c_fn int ngtcp2_strm_require_retransmit_stream_data_blocked(const ngtcp2_strm * strm, const ngtcp2_stream_data_blocked * fr) {
  return fr->max_stream_data == strm->tx.max_offset && !(strm->flags & 2U);
}

c_fn size_t ngtcp2_strm_discard_ordered_data(ngtcp2_strm * strm, uint64_t rx_offset) {
  size_t datalen;
  const uint8_t * data;
  uint64_t orig_rx_offset = rx_offset;
  if (!strm->rx.rob) {
    return 0;
  }
  for (; ; ) {
    datalen = ngtcp2_rob_data_at(strm->rx.rob, &data, rx_offset);
    if (datalen == 0) {
      break;
    }
    ngtcp2_rob_pop(strm->rx.rob, rx_offset, datalen);
    rx_offset += datalen;
  }
  return (size_t)(rx_offset - orig_rx_offset);
}

c_fn void ngtcp2_strm_discard_rx_data(ngtcp2_strm * strm) {
  if (!strm->rx.rob) {
    return;
  }
  strm->rx.cont_offset = ngtcp2_strm_rx_offset(strm);
  ngtcp2_rob_free(strm->rx.rob);
  ngtcp2_mem_free(strm->mem, strm->rx.rob);
  strm->rx.rob = ((void *)0);
}

c_tu_end sourceTU

end Ngtcp2.Strm
