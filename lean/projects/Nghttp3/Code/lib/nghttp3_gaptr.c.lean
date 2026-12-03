import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp3.Lib.Gaptr

open C99

c_tu_begin gaptrTU "lib/nghttp3_gaptr.c"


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

c_struct nghttp3_buf {
  uint8_t * begin;
  uint8_t * end;
  uint8_t * pos;
  uint8_t * last;
};

c_typedef struct nghttp3_buf nghttp3_buf;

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

c_proto nghttp3_range nghttp3_range_intersect(const nghttp3_range * a, const nghttp3_range * b);

c_proto uint64_t nghttp3_range_len(const nghttp3_range * r);

c_proto int nghttp3_range_eq(const nghttp3_range * a, const nghttp3_range * b);

c_proto void nghttp3_range_cut(nghttp3_range * left, nghttp3_range * right, const nghttp3_range * a, const nghttp3_range * b);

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

c_proto nghttp3_ksl_it nghttp3_ksl_lower_bound_search(const nghttp3_ksl * ksl, const nghttp3_ksl_key * key, nghttp3_ksl_search search);

c_proto void nghttp3_ksl_update_key(nghttp3_ksl * ksl, const nghttp3_ksl_key * old_key, const nghttp3_ksl_key * new_key);

c_proto nghttp3_ksl_it nghttp3_ksl_begin(const nghttp3_ksl * ksl);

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

c_proto size_t nghttp3_ksl_range_search(const nghttp3_ksl * ksl, nghttp3_ksl_blk * blk, const nghttp3_ksl_key * key);

c_fn static inline int nghttp3_ksl_range_exclusive_compar(const nghttp3_ksl_key * lhs, const nghttp3_ksl_key * rhs) {
  const nghttp3_range * a = (const nghttp3_range *)lhs;
  const nghttp3_range * b = (const nghttp3_range *)rhs;
  return a->begin < b->begin && !(nghttp3_max_unsigned_long_int((a->begin), (b->begin)) < nghttp3_min_unsigned_long_int((a->end), (b->end)));
}

c_proto size_t nghttp3_ksl_range_exclusive_search(const nghttp3_ksl * ksl, nghttp3_ksl_blk * blk, const nghttp3_ksl_key * key);

c_fn static inline int nghttp3_ksl_uint64_less(const nghttp3_ksl_key * lhs, const nghttp3_ksl_key * rhs) {
  return *(const uint64_t *)lhs < *(const uint64_t *)rhs;
}

c_fn static inline int nghttp3_ksl_int64_greater(const nghttp3_ksl_key * lhs, const nghttp3_ksl_key * rhs) {
  return *(const int64_t *)lhs > *(const int64_t *)rhs;
}

c_struct nghttp3_gaptr {
  nghttp3_ksl gap;
  const nghttp3_mem * mem;
};

c_typedef struct nghttp3_gaptr nghttp3_gaptr;

c_proto void nghttp3_gaptr_init(nghttp3_gaptr * gaptr, const nghttp3_mem * mem);

c_proto void nghttp3_gaptr_free(nghttp3_gaptr * gaptr);

c_proto int nghttp3_gaptr_push(nghttp3_gaptr * gaptr, uint64_t offset, uint64_t datalen);

c_proto uint64_t nghttp3_gaptr_first_gap_offset(const nghttp3_gaptr * gaptr);

c_proto nghttp3_range nghttp3_gaptr_get_first_gap_after(const nghttp3_gaptr * gaptr, uint64_t offset);

c_proto int nghttp3_gaptr_is_pushed(const nghttp3_gaptr * gaptr, uint64_t offset, uint64_t datalen);

c_proto void nghttp3_gaptr_drop_first_gap(nghttp3_gaptr * gaptr);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_fn void nghttp3_gaptr_init(nghttp3_gaptr * gaptr, const nghttp3_mem * mem) {
  nghttp3_ksl_init(&gaptr->gap, nghttp3_ksl_range_compar, nghttp3_ksl_range_search, (sizeof(nghttp3_range)), mem);
  gaptr->mem = mem;
}

c_fn static int gaptr_gap_init(nghttp3_gaptr * gaptr) {
  static const nghttp3_range end = { 0, (18446744073709551615UL) };
  return nghttp3_ksl_insert(&gaptr->gap, ((void *)0), &end, ((void *)0));
}

c_fn void nghttp3_gaptr_free(nghttp3_gaptr * gaptr) {
  if (gaptr == ((void *)0)) {
    return;
  }
  nghttp3_ksl_free(&gaptr->gap);
}

c_fn int nghttp3_gaptr_push(nghttp3_gaptr * gaptr, uint64_t offset, uint64_t datalen) {
  int rv;
  nghttp3_range k;
  nghttp3_range m;
  nghttp3_range l;
  nghttp3_range r;
  nghttp3_range q = { offset, offset + datalen };
  nghttp3_ksl_it it;
  if (nghttp3_ksl_len(&gaptr->gap) == 0) {
    rv = gaptr_gap_init(gaptr);
    if (rv != 0) {
      return rv;
    }
  }
  it = nghttp3_ksl_lower_bound_search(&gaptr->gap, &q, nghttp3_ksl_range_exclusive_search);
  for (; !nghttp3_ksl_it_end(&it); ) {
    k = *(nghttp3_range *)nghttp3_ksl_it_key(&it);
    m = nghttp3_range_intersect(&q, &k);
    if (!nghttp3_range_len(&m)) {
      break;
    }
    if (nghttp3_range_eq(&k, &m)) {
      nghttp3_ksl_remove_hint(&gaptr->gap, &it, &it, &k);
      continue;
    }
    nghttp3_range_cut(&l, &r, &k, &m);
    if (nghttp3_range_len(&l)) {
      nghttp3_ksl_update_key(&gaptr->gap, &k, &l);
      if (nghttp3_range_len(&r)) {
        rv = nghttp3_ksl_insert(&gaptr->gap, &it, &r, ((void *)0));
        if (rv != 0) {
          nghttp3_ksl_update_key(&gaptr->gap, &l, &k);
          return rv;
        }
      }
    } else
      if (nghttp3_range_len(&r)) {
        nghttp3_ksl_update_key(&gaptr->gap, &k, &r);
      }
    nghttp3_ksl_it_next(&it);
  }
  return 0;
}

c_fn uint64_t nghttp3_gaptr_first_gap_offset(const nghttp3_gaptr * gaptr) {
  nghttp3_ksl_it it;
  if (nghttp3_ksl_len(&gaptr->gap) == 0) {
    return 0;
  }
  it = nghttp3_ksl_begin(&gaptr->gap);
  return ((nghttp3_range *)nghttp3_ksl_it_key(&it))->begin;
}

c_fn nghttp3_range nghttp3_gaptr_get_first_gap_after(const nghttp3_gaptr * gaptr, uint64_t offset) {
  nghttp3_ksl_it it;
  if (nghttp3_ksl_len(&gaptr->gap) == 0) {
    nghttp3_range r = { 0, (18446744073709551615UL) };
    return r;
  }
  if (offset == (18446744073709551615UL)) {
    nghttp3_range r = { (18446744073709551615UL), (18446744073709551615UL) };
    return r;
  }
  it = nghttp3_ksl_lower_bound_search(&gaptr->gap, &(nghttp3_range){ offset, offset + 1 }, nghttp3_ksl_range_exclusive_search);
  if (nghttp3_ksl_it_end(&it)) {
    nghttp3_range r = { (18446744073709551615UL), (18446744073709551615UL) };
    return r;
  }
  return *(nghttp3_range *)nghttp3_ksl_it_key(&it);
}

c_fn int nghttp3_gaptr_is_pushed(const nghttp3_gaptr * gaptr, uint64_t offset, uint64_t datalen) {
  nghttp3_range q;
  nghttp3_ksl_it it;
  nghttp3_range m;
  if (datalen == 0) {
    return 1;
  }
  if (datalen > (18446744073709551615UL) - offset) {
    return 0;
  }
  if (nghttp3_ksl_len(&gaptr->gap) == 0) {
    return 0;
  }
  q.begin = offset;
  q.end = offset + datalen;
  it = nghttp3_ksl_lower_bound_search(&gaptr->gap, &q, nghttp3_ksl_range_exclusive_search);
  if (nghttp3_ksl_it_end(&it)) {
    return 1;
  }
  m = nghttp3_range_intersect(&q, (nghttp3_range *)nghttp3_ksl_it_key(&it));
  return nghttp3_range_len(&m) == 0;
}

c_fn void nghttp3_gaptr_drop_first_gap(nghttp3_gaptr * gaptr) {
  nghttp3_ksl_it it;
  nghttp3_range r;
  if (nghttp3_ksl_len(&gaptr->gap) == 0) {
    return;
  }
  it = nghttp3_ksl_begin(&gaptr->gap);
  ((void)(sizeof(((!nghttp3_ksl_it_end(&it)) ? 1 : 0))), __c_stmt_expr({ if (!nghttp3_ksl_it_end(&it)) { } else __assert_fail("!nghttp3_ksl_it_end(&it)", __FILE__, 200, __PRETTY_FUNCTION__); }));
  r = *(nghttp3_range *)nghttp3_ksl_it_key(&it);
  nghttp3_ksl_remove_hint(&gaptr->gap, ((void *)0), &it, &r);
}

c_tu_end gaptrTU

end Nghttp3.Lib.Gaptr
