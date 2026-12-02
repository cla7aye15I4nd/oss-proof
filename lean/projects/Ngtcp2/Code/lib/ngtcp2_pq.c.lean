import C99.DSL
import Ngtcp2.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Pq

open C99 Machine

c_spec_lib C99.Spec
c_spec_pred struct_valid [tags, m] := Ngtcp2.Spec.StructValid
c_spec_pred struct_valid_out [tags, m'] := Ngtcp2.Spec.StructValid
c_spec_pred struct_writable [tags, owned, m] := Ngtcp2.Spec.StructWritable
c_spec_pred struct_mut_valid [tags, owned, m] := Ngtcp2.Spec.StructMutValid

c_tu_begin sourceTU "lib/ngtcp2_pq.c"


c_typedef unsigned long size_t;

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

c_proto void ngtcp2_mem_free(const ngtcp2_mem * mem, void * ptr);

c_proto void * ngtcp2_mem_realloc(const ngtcp2_mem * mem, void * ptr, size_t size);

c_struct ngtcp2_pq_entry {
  size_t index;
};

c_typedef struct ngtcp2_pq_entry ngtcp2_pq_entry;

c_typedef int (*ngtcp2_pq_less)(const ngtcp2_pq_entry *, const ngtcp2_pq_entry *);

c_struct ngtcp2_pq {
  ngtcp2_pq_entry * * q;
  const ngtcp2_mem * mem;
  size_t length;
  size_t capacity;
  ngtcp2_pq_less less;
};

c_typedef struct ngtcp2_pq ngtcp2_pq;

c_proto void ngtcp2_pq_init(ngtcp2_pq * pq, ngtcp2_pq_less less, const ngtcp2_mem * mem);

c_proto void ngtcp2_pq_free(ngtcp2_pq * pq);

c_proto int ngtcp2_pq_push(ngtcp2_pq * pq, ngtcp2_pq_entry * item);

c_proto ngtcp2_pq_entry * ngtcp2_pq_top(const ngtcp2_pq * pq);

c_proto void ngtcp2_pq_pop(ngtcp2_pq * pq);

c_proto int ngtcp2_pq_empty(const ngtcp2_pq * pq);

c_proto size_t ngtcp2_pq_size(const ngtcp2_pq * pq);

c_proto void ngtcp2_pq_remove(ngtcp2_pq * pq, ngtcp2_pq_entry * item);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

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

c_fn void ngtcp2_pq_init(ngtcp2_pq * pq, ngtcp2_pq_less less, const ngtcp2_mem * mem) {
  *pq = (ngtcp2_pq){ 0, mem, 0, 0, less };
}

c_fn void ngtcp2_pq_free(ngtcp2_pq * pq) {
  if (!pq) {
    return;
  }
  ngtcp2_mem_free(pq->mem, pq->q);
}

c_fn static void swap(ngtcp2_pq * pq, size_t i, size_t j) {
  ngtcp2_pq_entry * a = pq->q[i];
  ngtcp2_pq_entry * b = pq->q[j];
  pq->q[i] = b;
  b->index = i;
  pq->q[j] = a;
  a->index = j;
}

c_fn static void bubble_up(ngtcp2_pq * pq, size_t index) {
  size_t parent;
  while (index) {
    parent = (index - 1) / 2;
    if (!pq->less(pq->q[index], pq->q[parent])) {
      return;
    }
    swap(pq, parent, index);
    index = parent;
  }
}

c_fn int ngtcp2_pq_push(ngtcp2_pq * pq, ngtcp2_pq_entry * item) {
  if (pq->capacity <= pq->length) {
    void * nq;
    size_t ncapacity;
    ncapacity = ngtcp2_max_unsigned_long_int((4), (pq->capacity * 2));
    nq = ngtcp2_mem_realloc(pq->mem, pq->q, ncapacity * (sizeof(ngtcp2_pq_entry *)));
    if (nq == ((void *)0)) {
      return -501;
    }
    pq->capacity = ncapacity;
    pq->q = nq;
  }
  pq->q[pq->length] = item;
  item->index = pq->length;
  ++pq->length;
  bubble_up(pq, item->index);
  return 0;
}

c_fn ngtcp2_pq_entry * ngtcp2_pq_top(const ngtcp2_pq * pq) {
  ((void)(sizeof(((pq->length) ? 1 : 0))), __c_stmt_expr({ if (pq->length) { } else __assert_fail("pq->length", __FILE__, 97, __PRETTY_FUNCTION__); }));
  return pq->q[0];
}

c_fn static void bubble_down(ngtcp2_pq * pq, size_t index) {
  size_t i;
  size_t j;
  size_t minindex;
  for (; ; ) {
    j = index * 2 + 1;
    minindex = index;
    for (i = 0; i < 2; ++i, ++j) {
      if (j >= pq->length) {
        break;
      }
      if (pq->less(pq->q[j], pq->q[minindex])) {
        minindex = j;
      }
    }
    if (minindex == index) {
      return;
    }
    swap(pq, index, minindex);
    index = minindex;
  }
}

c_fn void ngtcp2_pq_pop(ngtcp2_pq * pq) {
  ((void)(sizeof(((pq->length) ? 1 : 0))), __c_stmt_expr({ if (pq->length) { } else __assert_fail("pq->length", __FILE__, 128, __PRETTY_FUNCTION__); }));
  pq->q[0] = pq->q[pq->length - 1];
  pq->q[0]->index = 0;
  .-pq->length;
  bubble_down(pq, 0);
}

c_fn void ngtcp2_pq_remove(ngtcp2_pq * pq, ngtcp2_pq_entry * item) {
  ((void)(sizeof(((pq->q[item->index] == item) ? 1 : 0))), __c_stmt_expr({ if (pq->q[item->index] == item) { } else __assert_fail("pq->q[item->index] == item", __FILE__, 137, __PRETTY_FUNCTION__); }));
  if (item->index == 0) {
    ngtcp2_pq_pop(pq);
    return;
  }
  if (item->index == pq->length - 1) {
    .-pq->length;
    return;
  }
  pq->q[item->index] = pq->q[pq->length - 1];
  pq->q[item->index]->index = item->index;
  .-pq->length;
  if (pq->less(item, pq->q[item->index])) {
    bubble_down(pq, item->index);
  } else {
    bubble_up(pq, item->index);
  }
}

c_fn int ngtcp2_pq_empty(const ngtcp2_pq * pq)
  requires struct_valid(pq, lean("ngtcp2_pq"));
  ensures true;
{
  return pq->length == 0;
}

c_fn size_t ngtcp2_pq_size(const ngtcp2_pq * pq)
  requires struct_valid(pq, lean("ngtcp2_pq"));
  ensures true;
{
  return pq->length;
}

c_tu_end sourceTU

end Ngtcp2.Pq
