import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp3.Lib.Pq

open C99

c_tu_begin pqTU "lib/nghttp3_pq.c"


c_typedef unsigned long size_t;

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

c_proto void nghttp3_mem_free(const nghttp3_mem * mem, void * ptr);

c_proto void * nghttp3_mem_realloc(const nghttp3_mem * mem, void * ptr, size_t size);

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

c_proto void nghttp3_pq_clear(nghttp3_pq * pq);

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

c_fn void nghttp3_pq_init(nghttp3_pq * pq, nghttp3_pq_less less, const nghttp3_mem * mem) {
  pq->q = ((void *)0);
  pq->mem = mem;
  pq->length = 0;
  pq->capacity = 0;
  pq->less = less;
}

c_fn void nghttp3_pq_free(nghttp3_pq * pq) {
  if (!pq) {
    return;
  }
  nghttp3_mem_free(pq->mem, pq->q);
}

c_fn static void swap(nghttp3_pq * pq, size_t i, size_t j) {
  nghttp3_pq_entry * a = pq->q[i];
  nghttp3_pq_entry * b = pq->q[j];
  pq->q[i] = b;
  b->index = i;
  pq->q[j] = a;
  a->index = j;
}

c_fn static void bubble_up(nghttp3_pq * pq, size_t index) {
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

c_fn int nghttp3_pq_push(nghttp3_pq * pq, nghttp3_pq_entry * item) {
  if (pq->capacity <= pq->length) {
    void * nq;
    size_t ncapacity;
    ncapacity = nghttp3_max_unsigned_long_int((4), (pq->capacity * 2));
    nq = nghttp3_mem_realloc(pq->mem, pq->q, ncapacity * (sizeof(nghttp3_pq_entry *)));
    if (nq == ((void *)0)) {
      return -901;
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

c_fn nghttp3_pq_entry * nghttp3_pq_top(const nghttp3_pq * pq) {
  ((void)(sizeof(((pq->length) ? 1 : 0))), __c_stmt_expr({ if (pq->length) { } else __assert_fail("pq->length", __FILE__, 100, __PRETTY_FUNCTION__); }));
  return pq->q[0];
}

c_fn static void bubble_down(nghttp3_pq * pq, size_t index) {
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

c_fn void nghttp3_pq_pop(nghttp3_pq * pq) {
  ((void)(sizeof(((pq->length) ? 1 : 0))), __c_stmt_expr({ if (pq->length) { } else __assert_fail("pq->length", __FILE__, 131, __PRETTY_FUNCTION__); }));
  pq->q[0] = pq->q[pq->length - 1];
  pq->q[0]->index = 0;
  .-pq->length;
  bubble_down(pq, 0);
}

c_fn void nghttp3_pq_remove(nghttp3_pq * pq, nghttp3_pq_entry * item) {
  ((void)(sizeof(((pq->q[item->index] == item) ? 1 : 0))), __c_stmt_expr({ if (pq->q[item->index] == item) { } else __assert_fail("pq->q[item->index] == item", __FILE__, 140, __PRETTY_FUNCTION__); }));
  if (item->index == 0) {
    nghttp3_pq_pop(pq);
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

c_fn int nghttp3_pq_empty(const nghttp3_pq * pq) {
  return pq->length == 0;
}

c_fn size_t nghttp3_pq_size(const nghttp3_pq * pq) {
  return pq->length;
}

c_fn void nghttp3_pq_clear(nghttp3_pq * pq) {
  pq->length = 0;
}

c_tu_end pqTU

end Nghttp3.Lib.Pq
