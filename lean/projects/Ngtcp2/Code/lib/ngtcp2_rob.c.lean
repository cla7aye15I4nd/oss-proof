import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Rob

open C99

c_tu_begin sourceTU "lib/ngtcp2_rob.c"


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

c_proto void * ngtcp2_mem_malloc(const ngtcp2_mem * mem, size_t size);

c_proto void ngtcp2_mem_free(const ngtcp2_mem * mem, void * ptr);

c_struct ngtcp2_range {
  uint64_t begin;
  uint64_t end;
};

c_typedef struct ngtcp2_range ngtcp2_range;

c_proto ngtcp2_range ngtcp2_range_intersect(const ngtcp2_range * a, const ngtcp2_range * b);

c_proto uint64_t ngtcp2_range_len(const ngtcp2_range * r);

c_proto int ngtcp2_range_eq(const ngtcp2_range * a, const ngtcp2_range * b);

c_proto void ngtcp2_range_cut(ngtcp2_range * left, ngtcp2_range * right, const ngtcp2_range * a, const ngtcp2_range * b);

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

c_proto ngtcp2_ksl_it ngtcp2_ksl_lower_bound_search(const ngtcp2_ksl * ksl, const ngtcp2_ksl_key * key, ngtcp2_ksl_search search);

c_proto void ngtcp2_ksl_update_key(ngtcp2_ksl * ksl, const ngtcp2_ksl_key * old_key, const ngtcp2_ksl_key * new_key);

c_proto ngtcp2_ksl_it ngtcp2_ksl_begin(const ngtcp2_ksl * ksl);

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

c_proto size_t ngtcp2_ksl_range_search(const ngtcp2_ksl * ksl, ngtcp2_ksl_blk * blk, const ngtcp2_ksl_key * key);

c_fn static inline int ngtcp2_ksl_range_exclusive_compar(const ngtcp2_ksl_key * lhs, const ngtcp2_ksl_key * rhs) {
  const ngtcp2_range * a = (const ngtcp2_range *)lhs;
  const ngtcp2_range * b = (const ngtcp2_range *)rhs;
  return a->begin < b->begin && !(ngtcp2_max_unsigned_long_int((a->begin), (b->begin)) < ngtcp2_min_unsigned_long_int((a->end), (b->end)));
}

c_proto size_t ngtcp2_ksl_range_exclusive_search(const ngtcp2_ksl * ksl, ngtcp2_ksl_blk * blk, const ngtcp2_ksl_key * key);

c_fn static inline int ngtcp2_ksl_uint64_less(const ngtcp2_ksl_key * lhs, const ngtcp2_ksl_key * rhs) {
  return *(const uint64_t *)lhs < *(const uint64_t *)rhs;
}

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

c_proto int ngtcp2_rob_data_buffered(const ngtcp2_rob * rob);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_fn static int rob_data_new(uint8_t * * pd, size_t chunk, const ngtcp2_mem * mem) {
  *pd = ngtcp2_mem_malloc(mem, chunk);
  if (*pd == ((void *)0)) {
    return -501;
  }
  return 0;
}

c_fn static void rob_data_del(uint8_t * d, const ngtcp2_mem * mem) {
  ngtcp2_mem_free(mem, d);
}

c_fn int ngtcp2_rob_init(ngtcp2_rob * rob, size_t chunk, const ngtcp2_mem * mem) {
  int rv;
  static const ngtcp2_range g = { 0, (18446744073709551615UL) };
  ngtcp2_ksl_init(&rob->gapksl, ngtcp2_ksl_range_compar, ngtcp2_ksl_range_search, (sizeof(ngtcp2_range)), mem);
  rv = ngtcp2_ksl_insert(&rob->gapksl, ((void *)0), &g, ((void *)0));
  if (rv != 0) {
    ngtcp2_ksl_free(&rob->gapksl);
    return rv;
  }
  ngtcp2_ksl_init(&rob->dataksl, ngtcp2_ksl_range_compar, ngtcp2_ksl_range_search, (sizeof(ngtcp2_range)), mem);
  rob->chunk = chunk;
  rob->mem = mem;
  return 0;
}

c_fn void ngtcp2_rob_free(ngtcp2_rob * rob) {
  ngtcp2_ksl_it it;
  if (rob == ((void *)0)) {
    return;
  }
  for (it = ngtcp2_ksl_begin(&rob->dataksl); !ngtcp2_ksl_it_end(&it); ngtcp2_ksl_it_next(&it)) {
    rob_data_del(ngtcp2_ksl_it_get(&it), rob->mem);
  }
  ngtcp2_ksl_free(&rob->dataksl);
  ngtcp2_ksl_free(&rob->gapksl);
}

c_fn static int rob_write_data(ngtcp2_rob * rob, uint64_t offset, const uint8_t * data, size_t len) {
  size_t n;
  int rv;
  uint8_t * d;
  ngtcp2_range range = { offset, offset + len };
  ngtcp2_ksl_it it;
  const ngtcp2_range * r;
  uint64_t chunk_offset;
  for (it = ngtcp2_ksl_lower_bound_search(&rob->dataksl, &range, ngtcp2_ksl_range_exclusive_search); len; ngtcp2_ksl_it_next(&it)) {
    if (ngtcp2_ksl_it_end(&it)) {
      d = ((void *)0);
    } else {
      r = ngtcp2_ksl_it_key(&it);
      d = ngtcp2_ksl_it_get(&it);
    }
    if (d == ((void *)0) || offset < r->begin) {
      rv = rob_data_new(&d, rob->chunk, rob->mem);
      if (rv != 0) {
        return rv;
      }
      chunk_offset = (offset / rob->chunk) * rob->chunk;
      rv = ngtcp2_ksl_insert(&rob->dataksl, &it, &(ngtcp2_range){ chunk_offset, chunk_offset + rob->chunk }, d);
      if (rv != 0) {
        rob_data_del(d, rob->mem);
        return rv;
      }
      r = ngtcp2_ksl_it_key(&it);
    }
    n = (size_t)ngtcp2_min_unsigned_long_int(((uint64_t)len), (r->end - offset));
    memcpy(d + (offset - r->begin), data, n);
    offset += n;
    data += n;
    len -= n;
  }
  return 0;
}

c_fn ngtcp2_ssize ngtcp2_rob_push(ngtcp2_rob * rob, uint64_t offset, const uint8_t * data, size_t datalen) {
  int rv;
  ngtcp2_range g;
  ngtcp2_range m;
  ngtcp2_range l;
  ngtcp2_range r;
  ngtcp2_range q = { offset, offset + datalen };
  ngtcp2_ksl_it it;
  ngtcp2_ssize nwrite = 0;
  size_t mlen;
  it = ngtcp2_ksl_lower_bound_search(&rob->gapksl, &q, ngtcp2_ksl_range_exclusive_search);
  for (; !ngtcp2_ksl_it_end(&it); ) {
    g = *(const ngtcp2_range *)ngtcp2_ksl_it_key(&it);
    m = ngtcp2_range_intersect(&q, &g);
    mlen = (size_t)ngtcp2_range_len(&m);
    if (mlen == 0) {
      break;
    }
    if (ngtcp2_range_eq(&g, &m)) {
      ngtcp2_ksl_remove_hint(&rob->gapksl, &it, &it, &g);
      rv = rob_write_data(rob, m.begin, data + (m.begin - offset), mlen);
      if (rv != 0) {
        return rv;
      }
      nwrite += (ngtcp2_ssize)mlen;
      continue;
    }
    ngtcp2_range_cut(&l, &r, &g, &m);
    if (ngtcp2_range_len(&l)) {
      ngtcp2_ksl_update_key(&rob->gapksl, &g, &l);
      if (ngtcp2_range_len(&r)) {
        rv = ngtcp2_ksl_insert(&rob->gapksl, &it, &r, ((void *)0));
        if (rv != 0) {
          return rv;
        }
      }
    } else
      if (ngtcp2_range_len(&r)) {
        ngtcp2_ksl_update_key(&rob->gapksl, &g, &r);
      }
    rv = rob_write_data(rob, m.begin, data + (m.begin - offset), mlen);
    if (rv != 0) {
      return rv;
    }
    nwrite += (ngtcp2_ssize)mlen;
    ngtcp2_ksl_it_next(&it);
  }
  return nwrite;
}

c_fn void ngtcp2_rob_remove_prefix(ngtcp2_rob * rob, uint64_t offset) {
  ngtcp2_range g;
  ngtcp2_range r;
  uint8_t * d;
  ngtcp2_ksl_it it;
  it = ngtcp2_ksl_begin(&rob->gapksl);
  for (; !ngtcp2_ksl_it_end(&it); ) {
    g = *(const ngtcp2_range *)ngtcp2_ksl_it_key(&it);
    if (offset <= g.begin) {
      break;
    }
    if (offset < g.end) {
      ngtcp2_ksl_update_key(&rob->gapksl, &g, &(ngtcp2_range){ offset, g.end });
      break;
    }
    ngtcp2_ksl_remove_hint(&rob->gapksl, &it, &it, &g);
  }
  it = ngtcp2_ksl_begin(&rob->dataksl);
  for (; !ngtcp2_ksl_it_end(&it); ) {
    r = *(const ngtcp2_range *)ngtcp2_ksl_it_key(&it);
    if (offset < r.end) {
      return;
    }
    d = ngtcp2_ksl_it_get(&it);
    ngtcp2_ksl_remove_hint(&rob->dataksl, &it, &it, &r);
    rob_data_del(d, rob->mem);
  }
}

c_fn size_t ngtcp2_rob_data_at(const ngtcp2_rob * rob, const uint8_t * * pdest, uint64_t offset) {
  const ngtcp2_range * g;
  const ngtcp2_range * r;
  uint8_t * d;
  ngtcp2_ksl_it it;
  it = ngtcp2_ksl_begin(&rob->gapksl);
  if (ngtcp2_ksl_it_end(&it)) {
    return 0;
  }
  g = ngtcp2_ksl_it_key(&it);
  if (g->begin <= offset) {
    return 0;
  }
  it = ngtcp2_ksl_begin(&rob->dataksl);
  r = ngtcp2_ksl_it_key(&it);
  d = ngtcp2_ksl_it_get(&it);
  ((void)(sizeof(((d) ? 1 : 0))), __c_stmt_expr({ if (d) { } else __assert_fail("d", __FILE__, 270, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((r->begin <= offset) ? 1 : 0))), __c_stmt_expr({ if (r->begin <= offset) { } else __assert_fail("r->begin <= offset", __FILE__, 271, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((offset < r->end) ? 1 : 0))), __c_stmt_expr({ if (offset < r->end) { } else __assert_fail("offset < r->end", __FILE__, 272, __PRETTY_FUNCTION__); }));
  *pdest = d + (offset - r->begin);
  return (size_t)(ngtcp2_min_unsigned_long_int((g->begin), (r->end)) - offset);
}

c_fn void ngtcp2_rob_pop(ngtcp2_rob * rob, uint64_t offset, size_t len) {
  ngtcp2_ksl_it it;
  ngtcp2_range r;
  uint8_t * d;
  it = ngtcp2_ksl_begin(&rob->dataksl);
  r = *(const ngtcp2_range *)ngtcp2_ksl_it_key(&it);
  d = ngtcp2_ksl_it_get(&it);
  ((void)(sizeof(((d) ? 1 : 0))), __c_stmt_expr({ if (d) { } else __assert_fail("d", __FILE__, 288, __PRETTY_FUNCTION__); }));
  if (offset + len < r.end) {
    return;
  }
  ngtcp2_ksl_remove_hint(&rob->dataksl, ((void *)0), &it, &r);
  rob_data_del(d, rob->mem);
}

c_fn uint64_t ngtcp2_rob_first_gap_offset(const ngtcp2_rob * rob) {
  ngtcp2_ksl_it it = ngtcp2_ksl_begin(&rob->gapksl);
  const ngtcp2_range * g;
  if (ngtcp2_ksl_it_end(&it)) {
    return (18446744073709551615UL);
  }
  g = ngtcp2_ksl_it_key(&it);
  return g->begin;
}

c_fn int ngtcp2_rob_data_buffered(const ngtcp2_rob * rob) {
  return ngtcp2_ksl_len(&rob->dataksl) != 0;
}

c_tu_end sourceTU

end Ngtcp2.Rob
