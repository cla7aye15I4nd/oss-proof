import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Acktr

open C99

c_tu_begin sourceTU "lib/ngtcp2_acktr.c"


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

c_struct ngtcp2_pkt_info {
  uint8_t ecn;
} c_aligned(8);

c_typedef struct ngtcp2_pkt_info ngtcp2_pkt_info;

c_enum ngtcp2_pkt_type {
  NGTCP2_PKT_VERSION_NEGOTIATION = 128,
  NGTCP2_PKT_STATELESS_RESET = 129,
  NGTCP2_PKT_INITIAL = 16,
  NGTCP2_PKT_0RTT = 17,
  NGTCP2_PKT_HANDSHAKE = 18,
  NGTCP2_PKT_RETRY = 19,
  NGTCP2_PKT_1RTT = 64
};

c_typedef uint64_t ngtcp2_tstamp;

c_typedef uint64_t ngtcp2_duration;

c_struct ngtcp2_ringbuf {
  uint8_t * buf;
  const ngtcp2_mem * mem;
  size_t mask;
  size_t size;
  size_t first;
  size_t len;
};

c_typedef struct ngtcp2_ringbuf ngtcp2_ringbuf;

c_proto void ngtcp2_ringbuf_buf_init(ngtcp2_ringbuf * rb, size_t nmemb, size_t size, uint8_t * buf, const ngtcp2_mem * mem);

c_proto void * ngtcp2_ringbuf_push_front(ngtcp2_ringbuf * rb);

c_proto void ngtcp2_ringbuf_resize(ngtcp2_ringbuf * rb, size_t len);

c_proto void * ngtcp2_ringbuf_get(const ngtcp2_ringbuf * rb, size_t offset);

c_fn static inline size_t ngtcp2_ringbuf_len(const ngtcp2_ringbuf * rb) {
  return rb->len;
}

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

c_struct ngtcp2_range {
  uint64_t begin;
  uint64_t end;
};

c_typedef struct ngtcp2_range ngtcp2_range;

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

c_proto ngtcp2_ksl_it ngtcp2_ksl_lower_bound(const ngtcp2_ksl * ksl, const ngtcp2_ksl_key * key);

c_proto void ngtcp2_ksl_update_key(ngtcp2_ksl * ksl, const ngtcp2_ksl_key * old_key, const ngtcp2_ksl_key * new_key);

c_proto ngtcp2_ksl_it ngtcp2_ksl_begin(const ngtcp2_ksl * ksl);

c_proto ngtcp2_ksl_it ngtcp2_ksl_end(const ngtcp2_ksl * ksl);

c_proto size_t ngtcp2_ksl_len(const ngtcp2_ksl * ksl);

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

c_proto void ngtcp2_ksl_it_prev(ngtcp2_ksl_it * it);

c_fn static inline int ngtcp2_ksl_it_end(const ngtcp2_ksl_it * it) {
  return it->blk->n == it->i && it->blk->next == ((void *)0);
}

c_proto int ngtcp2_ksl_it_begin(const ngtcp2_ksl_it * it);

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

c_fn static inline int ngtcp2_ksl_int64_greater(const ngtcp2_ksl_key * lhs, const ngtcp2_ksl_key * rhs) {
  return *(const int64_t *)lhs > *(const int64_t *)rhs;
}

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

c_fwd struct ngtcp2_log;

c_typedef struct ngtcp2_log ngtcp2_log;

c_struct ngtcp2_pkt_range {
  int64_t pkt_num;
  size_t len;
};

c_typedef struct ngtcp2_pkt_range ngtcp2_pkt_range;

c_struct ngtcp2_acktr_ack_entry {
  int64_t largest_ack;
  int64_t pkt_num;
};

c_typedef struct ngtcp2_acktr_ack_entry ngtcp2_acktr_ack_entry;

c_struct ngtcp2_static_ringbuf_acks {
  ngtcp2_ringbuf rb;
  uint8_t buf[512];
};

c_typedef struct ngtcp2_static_ringbuf_acks ngtcp2_static_ringbuf_acks;

c_fn static inline void ngtcp2_static_ringbuf_acks_init(ngtcp2_static_ringbuf_acks * srb) {
  ngtcp2_ringbuf_buf_init(&srb->rb, (32), ((sizeof(ngtcp2_acktr_ack_entry))), srb->buf, ((void *)0));
}

c_struct ngtcp2_acktr {
  ngtcp2_static_ringbuf_acks acks;
  ngtcp2_ksl ents;
  ngtcp2_log * log;
  ngtcp2_tstamp first_unacked_ts;
  size_t rx_npkt;
  int64_t max_pkt_num;
  ngtcp2_tstamp max_pkt_ts;
  struct {
    size_t ect0;
    size_t ect1;
    size_t ce;
    struct {
      uint64_t ect0;
      uint64_t ect1;
      uint64_t ce;
    } ack;
  } ecn;
  uint16_t flags;
};

c_typedef struct ngtcp2_acktr ngtcp2_acktr;

c_proto void ngtcp2_acktr_init(ngtcp2_acktr * acktr, ngtcp2_log * log, const ngtcp2_mem * mem);

c_proto void ngtcp2_acktr_free(ngtcp2_acktr * acktr);

c_proto int ngtcp2_acktr_add(ngtcp2_acktr * acktr, int64_t pkt_num, int active_ack, ngtcp2_tstamp ts);

c_proto void ngtcp2_acktr_forget(ngtcp2_acktr * acktr, int64_t pkt_num);

c_proto ngtcp2_ksl_it ngtcp2_acktr_get(const ngtcp2_acktr * acktr);

c_proto int ngtcp2_acktr_empty(const ngtcp2_acktr * acktr);

c_proto ngtcp2_acktr_ack_entry * ngtcp2_acktr_add_ack(ngtcp2_acktr * acktr, int64_t pkt_num, int64_t largest_ack);

c_proto void ngtcp2_acktr_recv_ack(ngtcp2_acktr * acktr, const ngtcp2_ack * fr);

c_proto void ngtcp2_acktr_commit_ack(ngtcp2_acktr * acktr);

c_proto int ngtcp2_acktr_require_active_ack(const ngtcp2_acktr * acktr, ngtcp2_duration max_ack_delay, ngtcp2_tstamp ts);

c_proto void ngtcp2_acktr_immediate_ack(ngtcp2_acktr * acktr);

c_proto int ngtcp2_acktr_create_ack_frame(ngtcp2_acktr * acktr, ngtcp2_ack * ack, uint8_t type, ngtcp2_tstamp ts, ngtcp2_duration ack_delay, uint64_t ack_delay_exponent);

c_proto void ngtcp2_acktr_increase_ecn_counts(ngtcp2_acktr * acktr, const ngtcp2_pkt_info * pi);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_fn static inline int ngtcp2_tstamp_elapsed(ngtcp2_tstamp base, ngtcp2_duration d, ngtcp2_tstamp ts) {
  return base != (18446744073709551615UL) && base < (18446744073709551615UL) - d && base + d <= ts;
}

c_fn static inline int ngtcp2_tstamp_not_elapsed(ngtcp2_tstamp base, ngtcp2_duration d, ngtcp2_tstamp ts) {
  return base != (18446744073709551615UL) && (base >= (18446744073709551615UL) - d || base + d > ts);
}

c_fn static int pkt_range_greater(const ngtcp2_ksl_key * lhs, const ngtcp2_ksl_key * rhs) {
  const ngtcp2_pkt_range * a = lhs;
  const ngtcp2_pkt_range * b = rhs;
  return a->pkt_num > b->pkt_num;
}

c_fn static size_t ksl_pkt_range_greater_search(const ngtcp2_ksl * ksl, ngtcp2_ksl_blk * blk, const ngtcp2_ksl_key * key) {
  size_t i;
  uint8_t * node_key;
  for (i = 0, node_key = blk->keys; i < blk->n && pkt_range_greater(node_key, key); ++i, node_key += ksl->aligned_keylen)
    ;
  return i;
}

c_fn void ngtcp2_acktr_init(ngtcp2_acktr * acktr, ngtcp2_log * log, const ngtcp2_mem * mem) {
  ngtcp2_static_ringbuf_acks_init(&acktr->acks);
  ngtcp2_ksl_init(&acktr->ents, pkt_range_greater, ksl_pkt_range_greater_search, (sizeof(ngtcp2_pkt_range)), mem);
  acktr->log = log;
  acktr->flags = 0U;
  acktr->first_unacked_ts = (18446744073709551615UL);
  acktr->rx_npkt = 0;
  acktr->max_pkt_num = -1;
  acktr->max_pkt_ts = (18446744073709551615UL);
  memset(&acktr->ecn, 0, (sizeof((acktr->ecn))));
}

c_fn void ngtcp2_acktr_free(ngtcp2_acktr * acktr) {
  if (acktr == ((void *)0)) {
    return;
  }
  ngtcp2_ksl_free(&acktr->ents);
}

c_fn int ngtcp2_acktr_add(ngtcp2_acktr * acktr, int64_t pkt_num, int active_ack, ngtcp2_tstamp ts) {
  ngtcp2_ksl_it it;
  ngtcp2_ksl_it prev_it;
  ngtcp2_pkt_range * ent;
  ngtcp2_pkt_range * prev_ent;
  ngtcp2_pkt_range key = { pkt_num, 1 };
  ngtcp2_pkt_range old_key;
  int rv;
  int added = 0;
  if (ngtcp2_ksl_len(&acktr->ents)) {
    it = ngtcp2_ksl_lower_bound(&acktr->ents, &key);
    if (ngtcp2_ksl_it_end(&it)) {
      ngtcp2_ksl_it_prev(&it);
      ent = (ngtcp2_pkt_range *)ngtcp2_ksl_it_key(&it);
      ((void)(sizeof(((ent->pkt_num >= pkt_num + (int64_t)ent->len) ? 1 : 0))), __c_stmt_expr({ if (ent->pkt_num >= pkt_num + (int64_t)ent->len) { } else __assert_fail("ent->pkt_num >= pkt_num + (int64_t)ent->len", __FILE__, 85, __PRETTY_FUNCTION__); }));
      if (ent->pkt_num == pkt_num + (int64_t)ent->len) {
        ++ent->len;
        added = 1;
      }
    } else {
      ent = (ngtcp2_pkt_range *)ngtcp2_ksl_it_key(&it);
      ((void)(sizeof(((ent->pkt_num != pkt_num) ? 1 : 0))), __c_stmt_expr({ if (ent->pkt_num != pkt_num) { } else __assert_fail("ent->pkt_num != pkt_num", __FILE__, 94, __PRETTY_FUNCTION__); }));
      if (ngtcp2_ksl_it_begin(&it)) {
        if (ent->pkt_num + 1 == pkt_num) {
          old_key = *ent;
          key.len = ent->len + 1;
          ngtcp2_ksl_update_key(&acktr->ents, &old_key, &key);
          added = 1;
        }
      } else {
        prev_it = it;
        ngtcp2_ksl_it_prev(&prev_it);
        prev_ent = (ngtcp2_pkt_range *)ngtcp2_ksl_it_key(&prev_it);
        ((void)(sizeof(((prev_ent->pkt_num >= pkt_num + (int64_t)prev_ent->len) ? 1 : 0))), __c_stmt_expr({ if (prev_ent->pkt_num >= pkt_num + (int64_t)prev_ent->len) { } else __assert_fail("prev_ent->pkt_num >= pkt_num + (int64_t)prev_ent->len", __FILE__, 109, __PRETTY_FUNCTION__); }));
        if (ent->pkt_num + 1 == pkt_num) {
          if (prev_ent->pkt_num == pkt_num + (int64_t)prev_ent->len) {
            prev_ent->len += ent->len + 1;
            old_key = *ent;
            ngtcp2_ksl_remove_hint(&acktr->ents, ((void *)0), &it, &old_key);
            added = 1;
          } else {
            old_key = *ent;
            key.len = ent->len + 1;
            ngtcp2_ksl_update_key(&acktr->ents, &old_key, &key);
            added = 1;
          }
        } else
          if (prev_ent->pkt_num == pkt_num + (int64_t)prev_ent->len) {
            ++prev_ent->len;
            added = 1;
          }
      }
    }
  }
  if (!added) {
    rv = ngtcp2_ksl_insert(&acktr->ents, ((void *)0), &key, ((void *)0));
    if (rv != 0) {
      return rv;
    }
  }
  if (active_ack) {
    acktr->flags |= 2U;
    if (acktr->first_unacked_ts == (18446744073709551615UL)) {
      acktr->first_unacked_ts = ts;
    }
  }
  if (ngtcp2_ksl_len(&acktr->ents) > (32 + 1)) {
    it = ngtcp2_ksl_end(&acktr->ents);
    ngtcp2_ksl_it_prev(&it);
    old_key = *(const ngtcp2_pkt_range *)ngtcp2_ksl_it_key(&it);
    ngtcp2_ksl_remove_hint(&acktr->ents, ((void *)0), &it, &old_key);
  }
  if (acktr->max_pkt_num < pkt_num) {
    acktr->max_pkt_num = pkt_num;
    acktr->max_pkt_ts = ts;
  }
  return 0;
}

c_fn void ngtcp2_acktr_forget(ngtcp2_acktr * acktr, int64_t pkt_num) {
  ngtcp2_ksl_it it;
  ngtcp2_pkt_range key = { pkt_num, 0 };
  it = ngtcp2_ksl_lower_bound(&acktr->ents, &key);
  ((void)(sizeof(((pkt_num == ((const ngtcp2_pkt_range *)ngtcp2_ksl_it_key(&it))->pkt_num) ? 1 : 0))), __c_stmt_expr({ if (pkt_num == ((const ngtcp2_pkt_range *)ngtcp2_ksl_it_key(&it))->pkt_num) { } else __assert_fail("pkt_num == ((const ngtcp2_pkt_range *)ngtcp2_ksl_it_key(&it))->pkt_num", __FILE__, 170, __PRETTY_FUNCTION__); }));
  for (; !ngtcp2_ksl_it_end(&it); ) {
    key = *(const ngtcp2_pkt_range *)ngtcp2_ksl_it_key(&it);
    ngtcp2_ksl_remove_hint(&acktr->ents, &it, &it, &key);
  }
}

c_fn ngtcp2_ksl_it ngtcp2_acktr_get(const ngtcp2_acktr * acktr) {
  return ngtcp2_ksl_begin(&acktr->ents);
}

c_fn int ngtcp2_acktr_empty(const ngtcp2_acktr * acktr) {
  ngtcp2_ksl_it it = ngtcp2_ksl_begin(&acktr->ents);
  return ngtcp2_ksl_it_end(&it);
}

c_fn ngtcp2_acktr_ack_entry * ngtcp2_acktr_add_ack(ngtcp2_acktr * acktr, int64_t pkt_num, int64_t largest_ack) {
  ngtcp2_acktr_ack_entry * ent = ngtcp2_ringbuf_push_front(&acktr->acks.rb);
  *ent = (ngtcp2_acktr_ack_entry){ largest_ack, pkt_num };
  return ent;
}

c_fn static void acktr_on_ack(ngtcp2_acktr * acktr, ngtcp2_ringbuf * rb, size_t ack_ent_offset) {
  ngtcp2_acktr_ack_entry * ack_ent;
  ngtcp2_pkt_range * ent;
  ngtcp2_ksl_it it;
  ngtcp2_pkt_range key;
  ((void)(sizeof(((ngtcp2_ringbuf_len(rb)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_ringbuf_len(rb)) { } else __assert_fail("ngtcp2_ringbuf_len(rb)", __FILE__, 207, __PRETTY_FUNCTION__); }));
  ack_ent = ngtcp2_ringbuf_get(rb, ack_ent_offset);
  key = (ngtcp2_pkt_range){ ack_ent->largest_ack, 0 };
  it = ngtcp2_ksl_lower_bound(&acktr->ents, &key);
  for (; !ngtcp2_ksl_it_end(&it); ) {
    key = *(const ngtcp2_pkt_range *)ngtcp2_ksl_it_key(&it);
    ngtcp2_ksl_remove_hint(&acktr->ents, &it, &it, &key);
  }
  if (ngtcp2_ksl_len(&acktr->ents)) {
    ((void)(sizeof(((ngtcp2_ksl_it_end(&it)) ? 1 : 0))), __c_stmt_expr({ if (ngtcp2_ksl_it_end(&it)) { } else __assert_fail("ngtcp2_ksl_it_end(&it)", __FILE__, 223, __PRETTY_FUNCTION__); }));
    ngtcp2_ksl_it_prev(&it);
    ent = (ngtcp2_pkt_range *)ngtcp2_ksl_it_key(&it);
    ((void)(sizeof(((ent->pkt_num > ack_ent->largest_ack) ? 1 : 0))), __c_stmt_expr({ if (ent->pkt_num > ack_ent->largest_ack) { } else __assert_fail("ent->pkt_num > ack_ent->largest_ack", __FILE__, 228, __PRETTY_FUNCTION__); }));
    if (ack_ent->largest_ack + (int64_t)ent->len > ent->pkt_num) {
      ent->len = (size_t)(ent->pkt_num - ack_ent->largest_ack);
    }
  }
  ngtcp2_ringbuf_resize(rb, ack_ent_offset);
}

c_fn void ngtcp2_acktr_recv_ack(ngtcp2_acktr * acktr, const ngtcp2_ack * fr) {
  ngtcp2_acktr_ack_entry * ent;
  int64_t largest_ack = fr->largest_ack;
  int64_t min_ack;
  size_t i;
  size_t j;
  ngtcp2_ringbuf * rb = &acktr->acks.rb;
  size_t nacks = ngtcp2_ringbuf_len(rb);
  for (j = 0; j < nacks; ++j) {
    ent = ngtcp2_ringbuf_get(rb, j);
    if (largest_ack >= ent->pkt_num) {
      break;
    }
  }
  if (j == nacks) {
    return;
  }
  min_ack = largest_ack - (int64_t)fr->first_ack_range;
  if (min_ack <= ent->pkt_num) {
    acktr_on_ack(acktr, rb, j);
    return;
  }
  for (i = 0; i < fr->rangecnt && j < nacks; ++i) {
    largest_ack = min_ack - (int64_t)fr->ranges[i].gap - 2;
    min_ack = largest_ack - (int64_t)fr->ranges[i].len;
    for (; ; ) {
      if (ent->pkt_num > largest_ack) {
        if (++j == nacks) {
          return;
        }
        ent = ngtcp2_ringbuf_get(rb, j);
        continue;
      }
      if (ent->pkt_num < min_ack) {
        break;
      }
      acktr_on_ack(acktr, rb, j);
      return;
    }
  }
}

c_fn void ngtcp2_acktr_commit_ack(ngtcp2_acktr * acktr) {
  acktr->flags &= (uint16_t)~(2U | 1U | 256U);
  acktr->first_unacked_ts = (18446744073709551615UL);
  acktr->rx_npkt = 0;
}

c_fn int ngtcp2_acktr_require_active_ack(const ngtcp2_acktr * acktr, ngtcp2_duration max_ack_delay, ngtcp2_tstamp ts) {
  return ngtcp2_tstamp_elapsed(acktr->first_unacked_ts, max_ack_delay, ts);
}

c_fn void ngtcp2_acktr_immediate_ack(ngtcp2_acktr * acktr) {
  acktr->flags |= 1U;
}

c_fn int ngtcp2_acktr_create_ack_frame(ngtcp2_acktr * acktr, ngtcp2_ack * ack, uint8_t type, ngtcp2_tstamp ts, ngtcp2_duration ack_delay, uint64_t ack_delay_exponent) {
  int64_t last_pkt_num;
  ngtcp2_ack_range * range;
  ngtcp2_ksl_it it;
  const ngtcp2_pkt_range * rpkt;
  size_t num_acks;
  if (acktr->flags & 1U) {
    ack_delay = 0;
  }
  if (!ngtcp2_acktr_require_active_ack(acktr, ack_delay, ts)) {
    return -1;
  }
  it = ngtcp2_acktr_get(acktr);
  if (ngtcp2_ksl_it_end(&it)) {
    ngtcp2_acktr_commit_ack(acktr);
    return -1;
  }
  num_acks = ngtcp2_ksl_len(&acktr->ents);
  if (acktr->ecn.ect0 || acktr->ecn.ect1 || acktr->ecn.ce) {
    ack->type = 3U;
    ack->ecn.ect0 = acktr->ecn.ect0;
    ack->ecn.ect1 = acktr->ecn.ect1;
    ack->ecn.ce = acktr->ecn.ce;
  } else {
    ack->type = 2U;
  }
  ack->rangecnt = 0;
  rpkt = ngtcp2_ksl_it_key(&it);
  if (rpkt->pkt_num == acktr->max_pkt_num) {
    last_pkt_num = rpkt->pkt_num - (int64_t)(rpkt->len - 1);
    ack->largest_ack = rpkt->pkt_num;
    ack->first_ack_range = rpkt->len - 1;
    ngtcp2_ksl_it_next(&it);
    .-num_acks;
  } else
    if (rpkt->pkt_num + 1 == acktr->max_pkt_num) {
      last_pkt_num = rpkt->pkt_num - (int64_t)(rpkt->len - 1);
      ack->largest_ack = acktr->max_pkt_num;
      ack->first_ack_range = rpkt->len;
      ngtcp2_ksl_it_next(&it);
      .-num_acks;
    } else {
      ((void)(sizeof(((rpkt->pkt_num < acktr->max_pkt_num) ? 1 : 0))), __c_stmt_expr({ if (rpkt->pkt_num < acktr->max_pkt_num) { } else __assert_fail("rpkt->pkt_num < acktr->max_pkt_num", __FILE__, 355, __PRETTY_FUNCTION__); }));
      last_pkt_num = acktr->max_pkt_num;
      ack->largest_ack = acktr->max_pkt_num;
      ack->first_ack_range = 0;
    }
  if (type == NGTCP2_PKT_1RTT) {
    ack->ack_delay_unscaled = ts - acktr->max_pkt_ts;
    ack->ack_delay = ack->ack_delay_unscaled / ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))) / (1ULL << (ack_delay_exponent > 20 ? 20 : ack_delay_exponent));
  } else {
    ack->ack_delay_unscaled = 0;
    ack->ack_delay = 0;
  }
  num_acks = ngtcp2_min_unsigned_long_int((num_acks), (32));
  for (; ack->rangecnt < num_acks; ngtcp2_ksl_it_next(&it)) {
    rpkt = ngtcp2_ksl_it_key(&it);
    range = &ack->ranges[ack->rangecnt++];
    range->gap = (uint64_t)(last_pkt_num - rpkt->pkt_num - 2);
    range->len = rpkt->len - 1;
    last_pkt_num = rpkt->pkt_num - (int64_t)(rpkt->len - 1);
  }
  return 0;
}

c_fn void ngtcp2_acktr_increase_ecn_counts(ngtcp2_acktr * acktr, const ngtcp2_pkt_info * pi) {
  switch (pi->ecn & 3) {
  case 2:
    ++acktr->ecn.ect0;
  break;
  case 1:
    ++acktr->ecn.ect1;
  break;
  case 3:
    ++acktr->ecn.ce;
  break;
  }
}

c_tu_end sourceTU

end Ngtcp2.Acktr
