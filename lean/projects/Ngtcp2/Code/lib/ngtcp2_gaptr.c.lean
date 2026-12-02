import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Gaptr

open C99

c_tu_begin sourceTU "lib/ngtcp2_gaptr.c"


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

c_proto ngtcp2_range ngtcp2_range_intersect(const ngtcp2_range * a, const ngtcp2_range * b);

c_proto uint64_t ngtcp2_range_len(const ngtcp2_range * r);

c_proto int ngtcp2_range_eq(const ngtcp2_range * a, const ngtcp2_range * b);

c_proto void ngtcp2_range_cut(ngtcp2_range * left, ngtcp2_range * right, const ngtcp2_range * a, const ngtcp2_range * b);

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

c_proto int ngtcp2_gaptr_is_pushed(const ngtcp2_gaptr * gaptr, uint64_t offset, uint64_t datalen);

c_proto void ngtcp2_gaptr_drop_first_gap(ngtcp2_gaptr * gaptr);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_fn void ngtcp2_gaptr_init(ngtcp2_gaptr * gaptr, const ngtcp2_mem * mem) {
  ngtcp2_ksl_init(&gaptr->gap, ngtcp2_ksl_range_compar, ngtcp2_ksl_range_search, (sizeof(ngtcp2_range)), mem);
  gaptr->mem = mem;
}

c_fn static int gaptr_gap_init(ngtcp2_gaptr * gaptr) {
  static const ngtcp2_range end = { 0, (18446744073709551615UL) };
  return ngtcp2_ksl_insert(&gaptr->gap, ((void *)0), &end, ((void *)0));
}

c_fn void ngtcp2_gaptr_free(ngtcp2_gaptr * gaptr) {
  if (gaptr == ((void *)0)) {
    return;
  }
  ngtcp2_ksl_free(&gaptr->gap);
}

c_fn int ngtcp2_gaptr_push(ngtcp2_gaptr * gaptr, uint64_t offset, uint64_t datalen) {
  int rv;
  ngtcp2_range k;
  ngtcp2_range m;
  ngtcp2_range l;
  ngtcp2_range r;
  ngtcp2_range q = { offset, offset + datalen };
  ngtcp2_ksl_it it;
  if (ngtcp2_ksl_len(&gaptr->gap) == 0) {
    rv = gaptr_gap_init(gaptr);
    if (rv != 0) {
      return rv;
    }
  }
  it = ngtcp2_ksl_lower_bound_search(&gaptr->gap, &q, ngtcp2_ksl_range_exclusive_search);
  for (; !ngtcp2_ksl_it_end(&it); ) {
    k = *(ngtcp2_range *)ngtcp2_ksl_it_key(&it);
    m = ngtcp2_range_intersect(&q, &k);
    if (!ngtcp2_range_len(&m)) {
      break;
    }
    if (ngtcp2_range_eq(&k, &m)) {
      ngtcp2_ksl_remove_hint(&gaptr->gap, &it, &it, &k);
      continue;
    }
    ngtcp2_range_cut(&l, &r, &k, &m);
    if (ngtcp2_range_len(&l)) {
      ngtcp2_ksl_update_key(&gaptr->gap, &k, &l);
      if (ngtcp2_range_len(&r)) {
        rv = ngtcp2_ksl_insert(&gaptr->gap, &it, &r, ((void *)0));
        if (rv != 0) {
          return rv;
        }
      }
    } else
      if (ngtcp2_range_len(&r)) {
        ngtcp2_ksl_update_key(&gaptr->gap, &k, &r);
      }
    ngtcp2_ksl_it_next(&it);
  }
  return 0;
}

c_fn uint64_t ngtcp2_gaptr_first_gap_offset(const ngtcp2_gaptr * gaptr) {
  ngtcp2_ksl_it it;
  if (ngtcp2_ksl_len(&gaptr->gap) == 0) {
    return 0;
  }
  it = ngtcp2_ksl_begin(&gaptr->gap);
  return ((ngtcp2_range *)ngtcp2_ksl_it_key(&it))->begin;
}

c_fn ngtcp2_range ngtcp2_gaptr_get_first_gap_after(const ngtcp2_gaptr * gaptr, uint64_t offset) {
  ngtcp2_ksl_it it;
  if (ngtcp2_ksl_len(&gaptr->gap) == 0) {
    ngtcp2_range r = { 0, (18446744073709551615UL) };
    return r;
  }
  it = ngtcp2_ksl_lower_bound_search(&gaptr->gap, &(ngtcp2_range){ offset, offset + 1 }, ngtcp2_ksl_range_exclusive_search);
  ((void)(sizeof(((!ngtcp2_ksl_it_end(&it)) ? 1 : 0))), __c_stmt_expr({ if (!ngtcp2_ksl_it_end(&it)) { } else __assert_fail("!ngtcp2_ksl_it_end(&it)", __FILE__, 135, __PRETTY_FUNCTION__); }));
  return *(ngtcp2_range *)ngtcp2_ksl_it_key(&it);
}

c_fn int ngtcp2_gaptr_is_pushed(const ngtcp2_gaptr * gaptr, uint64_t offset, uint64_t datalen) {
  ngtcp2_range q = { offset, offset + datalen };
  ngtcp2_ksl_it it;
  ngtcp2_range m;
  if (ngtcp2_ksl_len(&gaptr->gap) == 0) {
    return 0;
  }
  it = ngtcp2_ksl_lower_bound_search(&gaptr->gap, &q, ngtcp2_ksl_range_exclusive_search);
  ((void)(sizeof(((!ngtcp2_ksl_it_end(&it)) ? 1 : 0))), __c_stmt_expr({ if (!ngtcp2_ksl_it_end(&it)) { } else __assert_fail("!ngtcp2_ksl_it_end(&it)", __FILE__, 156, __PRETTY_FUNCTION__); }));
  m = ngtcp2_range_intersect(&q, (ngtcp2_range *)ngtcp2_ksl_it_key(&it));
  return ngtcp2_range_len(&m) == 0;
}

c_fn void ngtcp2_gaptr_drop_first_gap(ngtcp2_gaptr * gaptr) {
  ngtcp2_ksl_it it;
  ngtcp2_range r;
  if (ngtcp2_ksl_len(&gaptr->gap) == 0) {
    return;
  }
  it = ngtcp2_ksl_begin(&gaptr->gap);
  ((void)(sizeof(((!ngtcp2_ksl_it_end(&it)) ? 1 : 0))), __c_stmt_expr({ if (!ngtcp2_ksl_it_end(&it)) { } else __assert_fail("!ngtcp2_ksl_it_end(&it)", __FILE__, 173, __PRETTY_FUNCTION__); }));
  r = *(ngtcp2_range *)ngtcp2_ksl_it_key(&it);
  ngtcp2_ksl_remove_hint(&gaptr->gap, ((void *)0), &it, &r);
}

c_tu_end sourceTU

end Ngtcp2.Gaptr
