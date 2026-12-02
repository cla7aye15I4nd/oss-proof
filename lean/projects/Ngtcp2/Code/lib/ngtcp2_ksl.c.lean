import C99.DSL
import Ngtcp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Ksl

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred struct_valid [tags, m] := Ngtcp2.Spec.StructValid
c_spec_pred struct_valid_out [tags, m'] := Ngtcp2.Spec.StructValid
c_spec_pred struct_writable [tags, owned, m] := Ngtcp2.Spec.StructWritable
c_spec_pred struct_mut_valid [tags, owned, m] := Ngtcp2.Spec.StructMutValid

c_tu_begin sourceTU "lib/ngtcp2_ksl.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_typedef unsigned short __uint16_t;

c_typedef unsigned int __uint32_t;

c_typedef long __int64_t;

c_typedef unsigned long __uint64_t;

c_typedef long __off_t;

c_typedef long __off64_t;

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

c_proto int ngtcp2_balloc_get(ngtcp2_balloc * balloc, void * * pbuf, size_t n);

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

c_proto ngtcp2_opl_entry * ngtcp2_opl_pop(ngtcp2_opl * opl);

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

c_proto void ngtcp2_objalloc_free(ngtcp2_objalloc * objalloc);

c_proto void ngtcp2_objalloc_clear(ngtcp2_objalloc * objalloc);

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

c_proto ngtcp2_ksl_blk * ngtcp2_objalloc_ksl_blk_get(ngtcp2_objalloc * objalloc);

c_proto ngtcp2_ksl_blk * ngtcp2_objalloc_ksl_blk_len_get(ngtcp2_objalloc * objalloc, size_t len);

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

c_proto int ngtcp2_ksl_remove(ngtcp2_ksl * ksl, ngtcp2_ksl_it * it, const ngtcp2_ksl_key * key);

c_proto int ngtcp2_ksl_remove_hint(ngtcp2_ksl * ksl, ngtcp2_ksl_it * it, const ngtcp2_ksl_it * hint, const ngtcp2_ksl_key * key);

c_proto ngtcp2_ksl_it ngtcp2_ksl_lower_bound(const ngtcp2_ksl * ksl, const ngtcp2_ksl_key * key);

c_proto ngtcp2_ksl_it ngtcp2_ksl_lower_bound_search(const ngtcp2_ksl * ksl, const ngtcp2_ksl_key * key, ngtcp2_ksl_search search);

c_proto void ngtcp2_ksl_update_key(ngtcp2_ksl * ksl, const ngtcp2_ksl_key * old_key, const ngtcp2_ksl_key * new_key);

c_proto ngtcp2_ksl_it ngtcp2_ksl_begin(const ngtcp2_ksl * ksl);

c_proto ngtcp2_ksl_it ngtcp2_ksl_end(const ngtcp2_ksl * ksl);

c_proto size_t ngtcp2_ksl_len(const ngtcp2_ksl * ksl);

c_proto void ngtcp2_ksl_clear(ngtcp2_ksl * ksl);

c_fn static inline const ngtcp2_ksl_key * ngtcp2_ksl_blk_nth_key(const ngtcp2_ksl_blk * blk, size_t n) {
  return blk->keys + n * blk->aligned_keylen;
}

c_proto void ngtcp2_ksl_print(const ngtcp2_ksl * ksl);

c_proto void ngtcp2_ksl_it_init(ngtcp2_ksl_it * it, ngtcp2_ksl_blk * blk, size_t i);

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

c_proto size_t ngtcp2_ksl_uint64_less_search(const ngtcp2_ksl * ksl, ngtcp2_ksl_blk * blk, const ngtcp2_ksl_key * key);

c_fn static inline int ngtcp2_ksl_int64_greater(const ngtcp2_ksl_key * lhs, const ngtcp2_ksl_key * rhs) {
  return *(const int64_t *)lhs > *(const int64_t *)rhs;
}

c_proto size_t ngtcp2_ksl_int64_greater_search(const ngtcp2_ksl * ksl, ngtcp2_ksl_blk * blk, const ngtcp2_ksl_key * key);

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_fwd struct _IO_FILE;

c_fwd struct _IO_FILE;

c_typedef struct _IO_FILE FILE;

c_fwd struct _IO_FILE;

c_fwd struct _IO_marker;

c_fwd struct _IO_codecvt;

c_fwd struct _IO_wide_data;

c_typedef void _IO_lock_t;

c_struct _IO_FILE {
  int _flags;
  char * _IO_read_ptr;
  char * _IO_read_end;
  char * _IO_read_base;
  char * _IO_write_base;
  char * _IO_write_ptr;
  char * _IO_write_end;
  char * _IO_buf_base;
  char * _IO_buf_end;
  char * _IO_save_base;
  char * _IO_backup_base;
  char * _IO_save_end;
  struct _IO_marker * _markers;
  struct _IO_FILE * _chain;
  int _fileno;
  int _flags2;
  __off_t _old_offset;
  unsigned short _cur_column;
  signed char _vtable_offset;
  char _shortbuf[1];
  _IO_lock_t * _lock;
  __off64_t _offset;
  struct _IO_codecvt * _codecvt;
  struct _IO_wide_data * _wide_data;
  struct _IO_FILE * _freeres_list;
  void * _freeres_buf;
  size_t __pad5;
  int _mode;
  char _unused2[20];
};

c_global extern FILE * stderr;

c_pp "extern int fprintf(FILE *restrict, const char *restrict, ...) __attribute__((nonnull(1)));"
c_proto extern int fprintf(FILE * __stream, const char * __format, ...);

c_global static ngtcp2_ksl_blk null_blk;

c_fn ngtcp2_ksl_blk * ngtcp2_objalloc_ksl_blk_get(ngtcp2_objalloc * objalloc) {
  ngtcp2_opl_entry * oplent = ngtcp2_opl_pop(&objalloc->opl);
  ngtcp2_ksl_blk * obj;
  int rv;
  if (!oplent) {
    rv = ngtcp2_balloc_get(&objalloc->balloc, (void * *)&obj, (sizeof(ngtcp2_ksl_blk)));
    if (rv != 0) {
      return ((void *)0);
    }
    return obj;
  }
  return ((ngtcp2_ksl_blk *)(void *)((char *)(oplent) - __builtin_offsetof(ngtcp2_ksl_blk, oplent)));
}

c_fn ngtcp2_ksl_blk * ngtcp2_objalloc_ksl_blk_len_get(ngtcp2_objalloc * objalloc, size_t len) {
  ngtcp2_opl_entry * oplent = ngtcp2_opl_pop(&objalloc->opl);
  ngtcp2_ksl_blk * obj;
  int rv;
  if (!oplent) {
    rv = ngtcp2_balloc_get(&objalloc->balloc, (void * *)&obj, len);
    if (rv != 0) {
      return ((void *)0);
    }
    return obj;
  }
  return ((ngtcp2_ksl_blk *)(void *)((char *)(oplent) - __builtin_offsetof(ngtcp2_ksl_blk, oplent)));
}

c_fn static size_t ksl_blklen(size_t aligned_keylen) {
  return (((sizeof(ngtcp2_ksl_blk)) + 7U) & ~(size_t)7U) + (2 * 16) * aligned_keylen;
}

c_fn static void ksl_set_nth_key(const ngtcp2_ksl * ksl, ngtcp2_ksl_blk * blk, size_t n, const ngtcp2_ksl_key * key) {
  memcpy(blk->keys + n * ksl->aligned_keylen, key, ksl->keylen);
}

c_fn void ngtcp2_ksl_init(ngtcp2_ksl * ksl, ngtcp2_ksl_compar compar, ngtcp2_ksl_search search, size_t keylen, const ngtcp2_mem * mem) {
  size_t aligned_keylen;
  ((void)(sizeof(((keylen >= (sizeof(uint64_t))) ? 1 : 0))), __c_stmt_expr({ if (keylen >= (sizeof(uint64_t))) { } else __assert_fail("keylen >= sizeof(uint64_t)", __FILE__, 59, __PRETTY_FUNCTION__); }));
  aligned_keylen = (keylen + 7U) & ~(size_t)7U;
  ((void)(sizeof(((aligned_keylen <= (65535)) ? 1 : 0))), __c_stmt_expr({ if (aligned_keylen <= (65535)) { } else __assert_fail("aligned_keylen <= UINT16_MAX", __FILE__, 63, __PRETTY_FUNCTION__); }));
  ngtcp2_objalloc_init(&ksl->blkalloc, (ksl_blklen(aligned_keylen) + 15U) & ~(size_t)15U, mem);
  ksl->root = ((void *)0);
  ksl->front = ksl->back = ((void *)0);
  ksl->compar = compar;
  ksl->search = search;
  ksl->n = 0;
  ksl->keylen = keylen;
  ksl->aligned_keylen = aligned_keylen;
}

c_fn static ngtcp2_ksl_blk * ksl_blk_objalloc_new(ngtcp2_ksl * ksl) {
  ngtcp2_ksl_blk * blk = ngtcp2_objalloc_ksl_blk_len_get(&ksl->blkalloc, ksl_blklen(ksl->aligned_keylen));
  if (!blk) {
    return ((void *)0);
  }
  blk->keys = (uint8_t *)blk + (((sizeof(ngtcp2_ksl_blk)) + 7U) & ~(size_t)7U);
  blk->aligned_keylen = (uint16_t)ksl->aligned_keylen;
  return blk;
}

c_fn static void ksl_blk_objalloc_del(ngtcp2_ksl * ksl, ngtcp2_ksl_blk * blk) {
  ngtcp2_objalloc_ksl_blk_release(&ksl->blkalloc, blk);
}

c_fn static int ksl_root_init(ngtcp2_ksl * ksl) {
  ngtcp2_ksl_blk * root = ksl_blk_objalloc_new(ksl);
  if (!root) {
    return -501;
  }
  root->next = root->prev = ((void *)0);
  root->n = 0;
  root->leaf = 1;
  ksl->root = root;
  ksl->front = ksl->back = root;
  return 0;
}

c_fn void ngtcp2_ksl_free(ngtcp2_ksl * ksl) {
  if (!ksl || !ksl->root) {
    return;
  }
  ngtcp2_objalloc_free(&ksl->blkalloc);
}

c_fn static ngtcp2_ksl_blk * ksl_split_blk(ngtcp2_ksl * ksl, ngtcp2_ksl_blk * blk) {
  ngtcp2_ksl_blk * rblk;
  rblk = ksl_blk_objalloc_new(ksl);
  if (rblk == ((void *)0)) {
    return ((void *)0);
  }
  rblk->next = blk->next;
  blk->next = rblk;
  if (rblk->next) {
    rblk->next->prev = rblk;
  } else
    if (ksl->back == blk) {
      ksl->back = rblk;
    }
  rblk->prev = blk;
  rblk->leaf = blk->leaf;
  rblk->n = blk->n / 2;
  blk->n -= rblk->n;
  memcpy(rblk->nodes, blk->nodes + blk->n, rblk->n * (sizeof(ngtcp2_ksl_node)));
  memcpy(rblk->keys, blk->keys + blk->n * ksl->aligned_keylen, rblk->n * ksl->aligned_keylen);
  ((void)(sizeof(((blk->n >= 16) ? 1 : 0))), __c_stmt_expr({ if (blk->n >= 16) { } else __assert_fail("blk->n >= NGTCP2_KSL_MIN_NBLK", __FILE__, 177, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((rblk->n >= 16) ? 1 : 0))), __c_stmt_expr({ if (rblk->n >= 16) { } else __assert_fail("rblk->n >= NGTCP2_KSL_MIN_NBLK", __FILE__, 178, __PRETTY_FUNCTION__); }));
  return rblk;
}

c_fn static int ksl_split_node(ngtcp2_ksl * ksl, ngtcp2_ksl_blk * blk, size_t i) {
  ngtcp2_ksl_blk * lblk = blk->nodes[i].blk;
  ngtcp2_ksl_blk * rblk;
  rblk = ksl_split_blk(ksl, lblk);
  if (rblk == ((void *)0)) {
    return -501;
  }
  memmove(blk->nodes + (i + 2), blk->nodes + (i + 1), (blk->n - (i + 1)) * (sizeof(ngtcp2_ksl_node)));
  memmove(blk->keys + (i + 1) * ksl->aligned_keylen, blk->keys + i * ksl->aligned_keylen, (blk->n - i) * ksl->aligned_keylen);
  blk->nodes[i + 1].blk = rblk;
  ++blk->n;
  ksl_set_nth_key(ksl, blk, i, ngtcp2_ksl_blk_nth_key(lblk, lblk->n - 1));
  return 0;
}

c_fn static int ksl_split_root(ngtcp2_ksl * ksl) {
  ngtcp2_ksl_blk * rblk;
  ngtcp2_ksl_blk * lblk;
  ngtcp2_ksl_blk * nroot;
  nroot = ksl_blk_objalloc_new(ksl);
  if (nroot == ((void *)0)) {
    return -501;
  }
  rblk = ksl_split_blk(ksl, ksl->root);
  if (rblk == ((void *)0)) {
    ksl_blk_objalloc_del(ksl, nroot);
    return -501;
  }
  lblk = ksl->root;
  nroot->next = nroot->prev = ((void *)0);
  nroot->n = 2;
  nroot->leaf = 0;
  ksl_set_nth_key(ksl, nroot, 0, ngtcp2_ksl_blk_nth_key(lblk, lblk->n - 1));
  nroot->nodes[0].blk = lblk;
  ksl_set_nth_key(ksl, nroot, 1, ngtcp2_ksl_blk_nth_key(rblk, rblk->n - 1));
  nroot->nodes[1].blk = rblk;
  ksl->root = nroot;
  return 0;
}

c_fn static void ksl_insert_node(ngtcp2_ksl * ksl, ngtcp2_ksl_blk * blk, size_t i, const ngtcp2_ksl_key * key, void * data) {
  ((void)(sizeof(((blk->n < (2 * 16)) ? 1 : 0))), __c_stmt_expr({ if (blk->n < (2 * 16)) { } else __assert_fail("blk->n < NGTCP2_KSL_MAX_NBLK", __FILE__, 266, __PRETTY_FUNCTION__); }));
  memmove(blk->nodes + (i + 1), blk->nodes + i, (blk->n - i) * (sizeof(ngtcp2_ksl_node)));
  memmove(blk->keys + (i + 1) * ksl->aligned_keylen, blk->keys + i * ksl->aligned_keylen, (blk->n - i) * ksl->aligned_keylen);
  ksl_set_nth_key(ksl, blk, i, key);
  blk->nodes[i].data = data;
  ++blk->n;
}

c_fn int ngtcp2_ksl_insert(ngtcp2_ksl * ksl, ngtcp2_ksl_it * it, const ngtcp2_ksl_key * key, void * data) {
  ngtcp2_ksl_blk * blk;
  ngtcp2_ksl_node * node;
  size_t i;
  int rv;
  if (!ksl->root) {
    rv = ksl_root_init(ksl);
    if (rv != 0) {
      return rv;
    }
  }
  if (ksl->root->n == (2 * 16)) {
    rv = ksl_split_root(ksl);
    if (rv != 0) {
      return rv;
    }
  }
  blk = ksl->root;
  for (; ; ) {
    i = ksl->search(ksl, blk, key);
    if (blk->leaf) {
      if (i < blk->n && !ksl->compar(key, ngtcp2_ksl_blk_nth_key(blk, i))) {
        if (it) {
          *it = ngtcp2_ksl_end(ksl);
        }
        return -201;
      }
      ksl_insert_node(ksl, blk, i, key, data);
      ++ksl->n;
      if (it) {
        ngtcp2_ksl_it_init(it, blk, i);
      }
      return 0;
    }
    if (i == blk->n) {
      for (; !blk->leaf; ) {
        node = &blk->nodes[blk->n - 1];
        if (node->blk->n == (2 * 16)) {
          rv = ksl_split_node(ksl, blk, blk->n - 1);
          if (rv != 0) {
            return rv;
          }
          node = &blk->nodes[blk->n - 1];
        }
        ksl_set_nth_key(ksl, blk, blk->n - 1, key);
        blk = node->blk;
      }
      ksl_insert_node(ksl, blk, blk->n, key, data);
      ++ksl->n;
      if (it) {
        ngtcp2_ksl_it_init(it, blk, blk->n - 1);
      }
      return 0;
    }
    node = &blk->nodes[i];
    if (node->blk->n == (2 * 16)) {
      rv = ksl_split_node(ksl, blk, i);
      if (rv != 0) {
        return rv;
      }
      if (ksl->compar(ngtcp2_ksl_blk_nth_key(blk, i), key)) {
        node = &blk->nodes[i + 1];
      }
    }
    blk = node->blk;
  }
}

c_fn static void ksl_remove_node(ngtcp2_ksl * ksl, ngtcp2_ksl_blk * blk, size_t i) {
  memmove(blk->nodes + i, blk->nodes + (i + 1), (blk->n - (i + 1)) * (sizeof(ngtcp2_ksl_node)));
  memmove(blk->keys + i * ksl->aligned_keylen, blk->keys + (i + 1) * ksl->aligned_keylen, (blk->n - (i + 1)) * ksl->aligned_keylen);
  .-blk->n;
}

c_fn static ngtcp2_ksl_blk * ksl_merge_node(ngtcp2_ksl * ksl, ngtcp2_ksl_blk * blk, size_t i) {
  ngtcp2_ksl_node * lnode;
  ngtcp2_ksl_blk * lblk;
  ngtcp2_ksl_blk * rblk;
  ((void)(sizeof(((i + 1 < blk->n) ? 1 : 0))), __c_stmt_expr({ if (i + 1 < blk->n) { } else __assert_fail("i + 1 < blk->n", __FILE__, 400, __PRETTY_FUNCTION__); }));
  lnode = &blk->nodes[i];
  lblk = lnode->blk;
  rblk = blk->nodes[i + 1].blk;
  ((void)(sizeof(((lblk->n + rblk->n <= (2 * 16)) ? 1 : 0))), __c_stmt_expr({ if (lblk->n + rblk->n <= (2 * 16)) { } else __assert_fail("lblk->n + rblk->n <= NGTCP2_KSL_MAX_NBLK", __FILE__, 407, __PRETTY_FUNCTION__); }));
  memcpy(lblk->nodes + lblk->n, rblk->nodes, rblk->n * (sizeof(ngtcp2_ksl_node)));
  memcpy(lblk->keys + lblk->n * ksl->aligned_keylen, rblk->keys, rblk->n * ksl->aligned_keylen);
  lblk->n += rblk->n;
  lblk->next = rblk->next;
  if (lblk->next) {
    lblk->next->prev = lblk;
  } else
    if (ksl->back == rblk) {
      ksl->back = lblk;
    }
  ksl_blk_objalloc_del(ksl, rblk);
  if (ksl->root == blk && blk->n == 2) {
    ksl_blk_objalloc_del(ksl, ksl->root);
    ksl->root = lblk;
  } else {
    ksl_remove_node(ksl, blk, i + 1);
    ksl_set_nth_key(ksl, blk, i, ngtcp2_ksl_blk_nth_key(lblk, lblk->n - 1));
  }
  return lblk;
}

c_fn static void ksl_shift_left(ngtcp2_ksl * ksl, ngtcp2_ksl_blk * blk, size_t i) {
  ngtcp2_ksl_node * lnode;
  ngtcp2_ksl_node * rnode;
  ngtcp2_ksl_blk * lblk;
  ngtcp2_ksl_blk * rblk;
  size_t n;
  ((void)(sizeof(((i > 0) ? 1 : 0))), __c_stmt_expr({ if (i > 0) { } else __assert_fail("i > 0", __FILE__, 446, __PRETTY_FUNCTION__); }));
  lnode = &blk->nodes[i - 1];
  rnode = &blk->nodes[i];
  lblk = lnode->blk;
  rblk = rnode->blk;
  ((void)(sizeof(((lblk->n < (2 * 16)) ? 1 : 0))), __c_stmt_expr({ if (lblk->n < (2 * 16)) { } else __assert_fail("lblk->n < NGTCP2_KSL_MAX_NBLK", __FILE__, 454, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((rblk->n > 16) ? 1 : 0))), __c_stmt_expr({ if (rblk->n > 16) { } else __assert_fail("rblk->n > NGTCP2_KSL_MIN_NBLK", __FILE__, 455, __PRETTY_FUNCTION__); }));
  n = (lblk->n + rblk->n + 1) / 2 - lblk->n;
  ((void)(sizeof(((n > 0) ? 1 : 0))), __c_stmt_expr({ if (n > 0) { } else __assert_fail("n > 0", __FILE__, 459, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((lblk->n <= (2 * 16) - n) ? 1 : 0))), __c_stmt_expr({ if (lblk->n <= (2 * 16) - n) { } else __assert_fail("lblk->n <= NGTCP2_KSL_MAX_NBLK - n", __FILE__, 460, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((rblk->n >= 16 + n) ? 1 : 0))), __c_stmt_expr({ if (rblk->n >= 16 + n) { } else __assert_fail("rblk->n >= NGTCP2_KSL_MIN_NBLK + n", __FILE__, 461, __PRETTY_FUNCTION__); }));
  memcpy(lblk->nodes + lblk->n, rblk->nodes, n * (sizeof(ngtcp2_ksl_node)));
  memcpy(lblk->keys + lblk->n * ksl->aligned_keylen, rblk->keys, n * ksl->aligned_keylen);
  lblk->n += (uint32_t)n;
  rblk->n -= (uint32_t)n;
  ksl_set_nth_key(ksl, blk, i - 1, ngtcp2_ksl_blk_nth_key(lblk, lblk->n - 1));
  memmove(rblk->nodes, rblk->nodes + n, rblk->n * (sizeof(ngtcp2_ksl_node)));
  memmove(rblk->keys, rblk->keys + n * ksl->aligned_keylen, rblk->n * ksl->aligned_keylen);
}

c_fn static void ksl_shift_right(ngtcp2_ksl * ksl, ngtcp2_ksl_blk * blk, size_t i) {
  ngtcp2_ksl_node * lnode;
  ngtcp2_ksl_node * rnode;
  ngtcp2_ksl_blk * lblk;
  ngtcp2_ksl_blk * rblk;
  size_t n;
  ((void)(sizeof(((i < blk->n - 1) ? 1 : 0))), __c_stmt_expr({ if (i < blk->n - 1) { } else __assert_fail("i < blk->n - 1", __FILE__, 489, __PRETTY_FUNCTION__); }));
  lnode = &blk->nodes[i];
  rnode = &blk->nodes[i + 1];
  lblk = lnode->blk;
  rblk = rnode->blk;
  ((void)(sizeof(((lblk->n > 16) ? 1 : 0))), __c_stmt_expr({ if (lblk->n > 16) { } else __assert_fail("lblk->n > NGTCP2_KSL_MIN_NBLK", __FILE__, 497, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((rblk->n < (2 * 16)) ? 1 : 0))), __c_stmt_expr({ if (rblk->n < (2 * 16)) { } else __assert_fail("rblk->n < NGTCP2_KSL_MAX_NBLK", __FILE__, 498, __PRETTY_FUNCTION__); }));
  n = (lblk->n + rblk->n + 1) / 2 - rblk->n;
  ((void)(sizeof(((n > 0) ? 1 : 0))), __c_stmt_expr({ if (n > 0) { } else __assert_fail("n > 0", __FILE__, 502, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((lblk->n >= 16 + n) ? 1 : 0))), __c_stmt_expr({ if (lblk->n >= 16 + n) { } else __assert_fail("lblk->n >= NGTCP2_KSL_MIN_NBLK + n", __FILE__, 503, __PRETTY_FUNCTION__); }));
  ((void)(sizeof(((rblk->n <= (2 * 16) - n) ? 1 : 0))), __c_stmt_expr({ if (rblk->n <= (2 * 16) - n) { } else __assert_fail("rblk->n <= NGTCP2_KSL_MAX_NBLK - n", __FILE__, 504, __PRETTY_FUNCTION__); }));
  memmove(rblk->nodes + n, rblk->nodes, rblk->n * (sizeof(ngtcp2_ksl_node)));
  memmove(rblk->keys + n * ksl->aligned_keylen, rblk->keys, rblk->n * ksl->aligned_keylen);
  rblk->n += (uint32_t)n;
  lblk->n -= (uint32_t)n;
  memcpy(rblk->nodes, lblk->nodes + lblk->n, n * (sizeof(ngtcp2_ksl_node)));
  memcpy(rblk->keys, lblk->keys + lblk->n * ksl->aligned_keylen, n * ksl->aligned_keylen);
  ksl_set_nth_key(ksl, blk, i, ngtcp2_ksl_blk_nth_key(lblk, lblk->n - 1));
}

c_fn static int key_equal(ngtcp2_ksl_compar compar, const ngtcp2_ksl_key * lhs, const ngtcp2_ksl_key * rhs) {
  return !compar(lhs, rhs) && !compar(rhs, lhs);
}

c_fn int ngtcp2_ksl_remove_hint(ngtcp2_ksl * ksl, ngtcp2_ksl_it * it, const ngtcp2_ksl_it * hint, const ngtcp2_ksl_key * key) {
  ngtcp2_ksl_blk * blk = hint->blk;
  ((void)(sizeof(((ksl->root) ? 1 : 0))), __c_stmt_expr({ if (ksl->root) { } else __assert_fail("ksl->root", __FILE__, 536, __PRETTY_FUNCTION__); }));
  if (blk != ksl->root && blk->n == 16) {
    return ngtcp2_ksl_remove(ksl, it, key);
  }
  ksl_remove_node(ksl, blk, hint->i);
  .-ksl->n;
  if (it) {
    if (hint->i == blk->n && blk->next) {
      ngtcp2_ksl_it_init(it, blk->next, 0);
    } else {
      ngtcp2_ksl_it_init(it, blk, hint->i);
    }
  }
  return 0;
}

c_fn int ngtcp2_ksl_remove(ngtcp2_ksl * ksl, ngtcp2_ksl_it * it, const ngtcp2_ksl_key * key) {
  ngtcp2_ksl_blk * blk = ksl->root;
  ngtcp2_ksl_node * node;
  size_t i;
  if (!blk) {
    return -201;
  }
  if (!blk->leaf && blk->n == 2 && blk->nodes[0].blk->n == 16 && blk->nodes[1].blk->n == 16) {
    blk = ksl_merge_node(ksl, blk, 0);
  }
  for (; ; ) {
    i = ksl->search(ksl, blk, key);
    if (i == blk->n) {
      if (it) {
        *it = ngtcp2_ksl_end(ksl);
      }
      return -201;
    }
    if (blk->leaf) {
      if (ksl->compar(key, ngtcp2_ksl_blk_nth_key(blk, i))) {
        if (it) {
          *it = ngtcp2_ksl_end(ksl);
        }
        return -201;
      }
      ksl_remove_node(ksl, blk, i);
      .-ksl->n;
      if (it) {
        if (blk->n == i && blk->next) {
          ngtcp2_ksl_it_init(it, blk->next, 0);
        } else {
          ngtcp2_ksl_it_init(it, blk, i);
        }
      }
      return 0;
    }
    node = &blk->nodes[i];
    if (node->blk->n > 16) {
      blk = node->blk;
      continue;
    }
    ((void)(sizeof(((node->blk->n == 16) ? 1 : 0))), __c_stmt_expr({ if (node->blk->n == 16) { } else __assert_fail("node->blk->n == NGTCP2_KSL_MIN_NBLK", __FILE__, 614, __PRETTY_FUNCTION__); }));
    if (i + 1 < blk->n && blk->nodes[i + 1].blk->n > 16) {
      ksl_shift_left(ksl, blk, i + 1);
      blk = node->blk;
      continue;
    }
    if (i > 0 && blk->nodes[i - 1].blk->n > 16) {
      ksl_shift_right(ksl, blk, i - 1);
      blk = node->blk;
      continue;
    }
    if (i + 1 < blk->n) {
      blk = ksl_merge_node(ksl, blk, i);
      continue;
    }
    ((void)(sizeof(((i > 0) ? 1 : 0))), __c_stmt_expr({ if (i > 0) { } else __assert_fail("i > 0", __FILE__, 635, __PRETTY_FUNCTION__); }));
    blk = ksl_merge_node(ksl, blk, i - 1);
  }
}

c_fn ngtcp2_ksl_it ngtcp2_ksl_lower_bound(const ngtcp2_ksl * ksl, const ngtcp2_ksl_key * key) {
  return ngtcp2_ksl_lower_bound_search(ksl, key, ksl->search);
}

c_fn ngtcp2_ksl_it ngtcp2_ksl_lower_bound_search(const ngtcp2_ksl * ksl, const ngtcp2_ksl_key * key, ngtcp2_ksl_search search) {
  ngtcp2_ksl_blk * blk = ksl->root;
  ngtcp2_ksl_it it;
  size_t i;
  if (!blk) {
    ngtcp2_ksl_it_init(&it, &null_blk, 0);
    return it;
  }
  for (; ; ) {
    i = search(ksl, blk, key);
    if (blk->leaf) {
      if (i == blk->n && blk->next) {
        blk = blk->next;
        i = 0;
      }
      ngtcp2_ksl_it_init(&it, blk, i);
      return it;
    }
    if (i == blk->n) {
      for (; !blk->leaf; blk = blk->nodes[blk->n - 1].blk)
        ;
      if (blk->next) {
        blk = blk->next;
        i = 0;
      } else {
        i = blk->n;
      }
      ngtcp2_ksl_it_init(&it, blk, i);
      return it;
    }
    blk = blk->nodes[i].blk;
  }
}

c_fn void ngtcp2_ksl_update_key(ngtcp2_ksl * ksl, const ngtcp2_ksl_key * old_key, const ngtcp2_ksl_key * new_key) {
  ngtcp2_ksl_blk * blk = ksl->root;
  ngtcp2_ksl_node * node;
  const ngtcp2_ksl_key * node_key;
  size_t i;
  ((void)(sizeof(((ksl->root) ? 1 : 0))), __c_stmt_expr({ if (ksl->root) { } else __assert_fail("ksl->root", __FILE__, 701, __PRETTY_FUNCTION__); }));
  for (; ; ) {
    i = ksl->search(ksl, blk, old_key);
    ((void)(sizeof(((i < blk->n) ? 1 : 0))), __c_stmt_expr({ if (i < blk->n) { } else __assert_fail("i < blk->n", __FILE__, 706, __PRETTY_FUNCTION__); }));
    node = &blk->nodes[i];
    node_key = ngtcp2_ksl_blk_nth_key(blk, i);
    if (blk->leaf) {
      ((void)(sizeof(((key_equal(ksl->compar, node_key, old_key)) ? 1 : 0))), __c_stmt_expr({ if (key_equal(ksl->compar, node_key, old_key)) { } else __assert_fail("key_equal(ksl->compar, node_key, old_key)", __FILE__, 711, __PRETTY_FUNCTION__); }));
      ksl_set_nth_key(ksl, blk, i, new_key);
      return;
    }
    if (key_equal(ksl->compar, node_key, old_key) || ksl->compar(node_key, new_key)) {
      ksl_set_nth_key(ksl, blk, i, new_key);
    }
    blk = node->blk;
  }
}

c_fn size_t ngtcp2_ksl_len(const ngtcp2_ksl * ksl)
  requires struct_valid(ksl, lean("ngtcp2_ksl"));
  ensures true;
{
  return ksl->n;
}

c_fn void ngtcp2_ksl_clear(ngtcp2_ksl * ksl) {
  if (!ksl->root) {
    return;
  }
  ksl->front = ksl->back = ksl->root = ((void *)0);
  ksl->n = 0;
  ngtcp2_objalloc_clear(&ksl->blkalloc);
}

c_fn static void ksl_print(const ngtcp2_ksl * ksl, ngtcp2_ksl_blk * blk, size_t level) {
  size_t i;
  fprintf(stderr, "LV=%zu n=%u\x0a", level, blk->n);
  if (blk->leaf) {
    for (i = 0; i < blk->n; ++i) {
      fprintf(stderr, " %ld", *(int64_t *)ngtcp2_ksl_blk_nth_key(blk, i));
    }
    fprintf(stderr, "\x0a");
    return;
  }
  for (i = 0; i < blk->n; ++i) {
    ksl_print(ksl, blk->nodes[i].blk, level + 1);
  }
}

c_fn void ngtcp2_ksl_print(const ngtcp2_ksl * ksl) {
  if (!ksl->root) {
    return;
  }
  ksl_print(ksl, ksl->root, 0);
}

c_fn ngtcp2_ksl_it ngtcp2_ksl_begin(const ngtcp2_ksl * ksl) {
  ngtcp2_ksl_it it;
  if (ksl->root) {
    ngtcp2_ksl_it_init(&it, ksl->front, 0);
  } else {
    ngtcp2_ksl_it_init(&it, &null_blk, 0);
  }
  return it;
}

c_fn ngtcp2_ksl_it ngtcp2_ksl_end(const ngtcp2_ksl * ksl) {
  ngtcp2_ksl_it it;
  if (ksl->root) {
    ngtcp2_ksl_it_init(&it, ksl->back, ksl->back->n);
  } else {
    ngtcp2_ksl_it_init(&it, &null_blk, 0);
  }
  return it;
}

c_fn void ngtcp2_ksl_it_init(ngtcp2_ksl_it * it, ngtcp2_ksl_blk * blk, size_t i) {
  it->blk = blk;
  it->i = i;
}

c_fn void ngtcp2_ksl_it_prev(ngtcp2_ksl_it * it) {
  ((void)(sizeof(((!ngtcp2_ksl_it_begin(it)) ? 1 : 0))), __c_stmt_expr({ if (!ngtcp2_ksl_it_begin(it)) { } else __assert_fail("!ngtcp2_ksl_it_begin(it)", __FILE__, 804, __PRETTY_FUNCTION__); }));
  if (it->i == 0) {
    it->blk = it->blk->prev;
    it->i = it->blk->n - 1;
  } else {
    .-it->i;
  }
}

c_fn int ngtcp2_ksl_it_begin(const ngtcp2_ksl_it * it) {
  return it->i == 0 && it->blk->prev == ((void *)0);
}

c_fn static size_t ksl_range_search(const ngtcp2_ksl * ksl, ngtcp2_ksl_blk * blk, const ngtcp2_ksl_key * key) {
  size_t i;
  uint8_t * node_key;
  for (i = 0, node_key = blk->keys; i < blk->n && ngtcp2_ksl_range_compar(node_key, key); ++i, node_key += ksl->aligned_keylen)
    ;
  return i;
}

c_fn size_t ngtcp2_ksl_range_search(const ngtcp2_ksl * ksl, ngtcp2_ksl_blk * blk, const ngtcp2_ksl_key * key) {
  return ksl_range_search(ksl, blk, key);
}

c_fn static size_t ksl_range_exclusive_search(const ngtcp2_ksl * ksl, ngtcp2_ksl_blk * blk, const ngtcp2_ksl_key * key) {
  size_t i;
  uint8_t * node_key;
  for (i = 0, node_key = blk->keys; i < blk->n && ngtcp2_ksl_range_exclusive_compar(node_key, key); ++i, node_key += ksl->aligned_keylen)
    ;
  return i;
}

c_fn size_t ngtcp2_ksl_range_exclusive_search(const ngtcp2_ksl * ksl, ngtcp2_ksl_blk * blk, const ngtcp2_ksl_key * key) {
  return ksl_range_exclusive_search(ksl, blk, key);
}

c_fn static size_t ksl_uint64_less_search(const ngtcp2_ksl * ksl, ngtcp2_ksl_blk * blk, const ngtcp2_ksl_key * key) {
  size_t i;
  uint8_t * node_key;
  for (i = 0, node_key = blk->keys; i < blk->n && ngtcp2_ksl_uint64_less(node_key, key); ++i, node_key += ksl->aligned_keylen)
    ;
  return i;
}

c_fn size_t ngtcp2_ksl_uint64_less_search(const ngtcp2_ksl * ksl, ngtcp2_ksl_blk * blk, const ngtcp2_ksl_key * key) {
  return ksl_uint64_less_search(ksl, blk, key);
}

c_fn static size_t ksl_int64_greater_search(const ngtcp2_ksl * ksl, ngtcp2_ksl_blk * blk, const ngtcp2_ksl_key * key) {
  size_t i;
  uint8_t * node_key;
  for (i = 0, node_key = blk->keys; i < blk->n && ngtcp2_ksl_int64_greater(node_key, key); ++i, node_key += ksl->aligned_keylen)
    ;
  return i;
}

c_fn size_t ngtcp2_ksl_int64_greater_search(const ngtcp2_ksl * ksl, ngtcp2_ksl_blk * blk, const ngtcp2_ksl_key * key) {
  return ksl_int64_greater_search(ksl, blk, key);
}

c_tu_end sourceTU

end Ngtcp2.Ksl
