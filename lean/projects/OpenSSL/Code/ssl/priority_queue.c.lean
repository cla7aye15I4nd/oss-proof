import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Ssl.PriorityQueue

open C99

c_tu_begin sourceTU "ssl/priority_queue.c"


c_typedef unsigned long size_t;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_malloc_array(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc_array(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void * CRYPTO_realloc_array(void * addr, size_t num, size_t size, const char * file, int line);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_fwd struct ossl_pqueue_st;

c_typedef struct ossl_pqueue_st OSSL_PQUEUE;

c_proto void ossl_pqueue_free(OSSL_PQUEUE * pq);

c_proto int ossl_pqueue_reserve(OSSL_PQUEUE * pq, size_t n);

c_proto void * ossl_pqueue_pop(OSSL_PQUEUE * pq);

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_add_size_t(size_t a, size_t b, int * err) {
  size_t r;
  if (!__builtin_add_overflow(a, b, &r))
    return r;
  *err |= 1;
  return a + b;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_sub_size_t(size_t a, size_t b, int * err) {
  if (b > a)
    *err |= 1;
  return a - b;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_mul_size_t(size_t a, size_t b, int * err) {
  size_t r;
  if (!__builtin_mul_overflow(a, b, &r))
    return r;
  *err |= 1;
  return r;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_div_size_t(size_t a, size_t b, int * err) {
  if (b != 0)
    return a / b;
  *err |= 1;
  return ((size_t)~(size_t)0);
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_mod_size_t(size_t a, size_t b, int * err) {
  if (b != 0)
    return a % b;
  *err |= 1;
  return 0;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_div_round_up_size_t(size_t a, size_t b, int * errp) {
  size_t x;
  int * err;
  int err_local = 0;
  err = errp != ((void *)0) ? errp : &err_local;
  if (b > 0 && a > 0) {
    if (a < ((size_t)~(size_t)0) - b)
      return (a + b - 1) / b;
    return a / b + (a % b != 0);
  }
  if (b == 0) {
    *err |= 1;
    return a == 0 ? 0 : ((size_t)~(size_t)0);
  }
  if (a == 0)
    return 0;
  x = safe_mod_size_t(a, b, err);
  return safe_add_size_t(safe_div_size_t(a, b, err), x != 0, err);
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_muldiv_size_t(size_t a, size_t b, size_t c, int * err) {
  int e2 = 0;
  size_t q;
  size_t r;
  size_t x;
  size_t y;
  if (c == 0) {
    *err |= 1;
    return a == 0 || b == 0 ? 0 : ((size_t)~(size_t)0);
  }
  x = safe_mul_size_t(a, b, &e2);
  if (!e2)
    return x / c;
  x = a / c;
  y = a % c;
  q = r = 0;
  e2 = 0;
  while (b != 0) {
    if (b % 2 != 0) {
      q = safe_add_size_t(q, x, &e2);
      if (r >= c - y) {
        r -= c - y;
        q = safe_add_size_t(q, 1, &e2);
      } else {
        r += y;
      }
      if (e2)
        goto overflow;
    }
    b /= 2;
    if (b == 0)
      break;
    x = safe_add_size_t(x, x, &e2);
    if (y >= c - y) {
      y -= c - y;
      x = safe_add_size_t(x, 1, &e2);
    } else {
      y += y;
    }
    if (e2)
      goto overflow;
  }
  return q;
  overflow:
  *err |= 1;
  return ((size_t)~(size_t)0);
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_neg_size_t(size_t a, int * err) {
  if (a == 0)
    return a;
  *err |= 1;
  return 1 + ~a;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t safe_abs_size_t(size_t a, int * err) {
  return a;
}

c_struct pq_heap_st {
  void * data;
  size_t index;
};

c_struct pq_elem_st {
  size_t posn;
};

c_struct ossl_pqueue_st {
  struct pq_heap_st * heap;
  struct pq_elem_st * elements;
  int (*compare)(const void *, const void *);
  size_t htop;
  size_t hmax;
  size_t freelist;
};

c_global static const size_t min_nodes = 8;

c_global static const size_t max_nodes = (18446744073709551615UL) / ((sizeof(struct pq_heap_st)) > (sizeof(struct pq_elem_st)) ? (sizeof(struct pq_heap_st)) : (sizeof(struct pq_elem_st)));

c_fn static inline size_t compute_pqueue_growth(size_t target, size_t current) {
  int err = 0;
  while (current < target) {
    if (current >= max_nodes)
      return 0;
    current = safe_muldiv_size_t(current, 8, 5, &err);
    if (err)
      return 0;
    if (current >= max_nodes)
      current = max_nodes;
  }
  return current;
}

c_fn static inline void pqueue_swap_elem(OSSL_PQUEUE * pq, size_t i, size_t j) {
  struct pq_heap_st * h = pq->heap;
  struct pq_heap_st t_h;
  struct pq_elem_st * e = pq->elements;
  ;
  ;
  t_h = h[i];
  h[i] = h[j];
  h[j] = t_h;
  e[h[i].index].posn = i;
  e[h[j].index].posn = j;
}

c_fn static inline void pqueue_move_elem(OSSL_PQUEUE * pq, size_t from, size_t to) {
  struct pq_heap_st * h = pq->heap;
  struct pq_elem_st * e = pq->elements;
  ;
  h[to] = h[from];
  e[h[to].index].posn = to;
}

c_fn static inline void pqueue_force_bottom(OSSL_PQUEUE * pq, size_t n) {
  ;
  while (n > 0) {
    const size_t p = (n - 1) / 2;
    ;
    pqueue_swap_elem(pq, n, p);
    n = p;
  }
}

c_fn static inline void pqueue_move_down(OSSL_PQUEUE * pq, size_t n) {
  struct pq_heap_st * h = pq->heap;
  ;
  while (n > 0) {
    const size_t p = (n - 1) / 2;
    ;
    if (pq->compare(h[n].data, h[p].data) >= 0)
      break;
    pqueue_swap_elem(pq, n, p);
    n = p;
  }
}

c_fn static inline void pqueue_move_up(OSSL_PQUEUE * pq, size_t n) {
  struct pq_heap_st * h = pq->heap;
  size_t p = n * 2 + 1;
  ;
  if (pq->htop > p + 1) {
    ;
    ;
    if (pq->compare(h[p].data, h[p + 1].data) > 0)
      p++;
  }
  while (pq->htop > p && pq->compare(h[p].data, h[n].data) < 0) {
    ;
    pqueue_swap_elem(pq, n, p);
    n = p;
    p = n * 2 + 1;
    if (pq->htop > p + 1) {
      ;
      if (pq->compare(h[p].data, h[p + 1].data) > 0)
        p++;
    }
  }
}

c_fn int ossl_pqueue_push(OSSL_PQUEUE * pq, void * data, size_t * elem) {
  size_t n;
  size_t m;
  if (!ossl_pqueue_reserve(pq, 1))
    return 0;
  n = pq->htop++;
  m = pq->freelist;
  pq->freelist = pq->elements[m].posn;
  pq->heap[n].data = data;
  pq->heap[n].index = m;
  pq->elements[m].posn = n;
  pqueue_move_down(pq, n);
  if (elem != ((void *)0))
    *elem = m;
  return 1;
}

c_fn void * ossl_pqueue_peek(const OSSL_PQUEUE * pq) {
  if (pq->htop > 0) {
    ;
    return pq->heap->data;
  }
  return ((void *)0);
}

c_fn void * ossl_pqueue_pop(OSSL_PQUEUE * pq) {
  void * res;
  size_t elem;
  if (pq == ((void *)0) || pq->htop == 0)
    return ((void *)0);
  ;
  res = pq->heap->data;
  elem = pq->heap->index;
  if (.-pq->htop != 0) {
    pqueue_move_elem(pq, pq->htop, 0);
    pqueue_move_up(pq, 0);
  }
  pq->elements[elem].posn = pq->freelist;
  pq->freelist = elem;
  return res;
}

c_fn void * ossl_pqueue_remove(OSSL_PQUEUE * pq, size_t elem) {
  size_t n;
  if (pq == ((void *)0) || elem >= pq->hmax || pq->htop == 0)
    return 0;
  ;
  n = pq->elements[elem].posn;
  ;
  if (n == pq->htop - 1) {
    pq->elements[elem].posn = pq->freelist;
    pq->freelist = elem;
    return pq->heap[.-pq->htop].data;
  }
  if (n > 0)
    pqueue_force_bottom(pq, n);
  return ossl_pqueue_pop(pq);
}

c_fn static void pqueue_add_freelist(OSSL_PQUEUE * pq, size_t from) {
  struct pq_elem_st * e = pq->elements;
  size_t i;
  e[from].posn = pq->freelist;
  for (i = from + 1; i < pq->hmax; i++)
    e[i].posn = i - 1;
  pq->freelist = pq->hmax - 1;
}

c_fn int ossl_pqueue_reserve(OSSL_PQUEUE * pq, size_t n) {
  size_t new_max;
  size_t cur_max;
  struct pq_heap_st * h;
  struct pq_elem_st * e;
  if (pq == ((void *)0))
    return 0;
  cur_max = pq->hmax;
  if (pq->htop + n < cur_max)
    return 1;
  new_max = compute_pqueue_growth(n + cur_max, cur_max);
  if (new_max == 0) {
    (ERR_new(), ERR_set_debug("ssl/priority_queue.c", 307, __func__), ERR_set_error)((20), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  h = CRYPTO_realloc_array(pq->heap, new_max, (sizeof((*pq->heap))), "ssl/priority_queue.c", 311);
  if (h == ((void *)0))
    return 0;
  pq->heap = h;
  e = CRYPTO_realloc_array(pq->elements, new_max, (sizeof((*pq->elements))), "ssl/priority_queue.c", 316);
  if (e == ((void *)0))
    return 0;
  pq->elements = e;
  pq->hmax = new_max;
  pqueue_add_freelist(pq, cur_max);
  return 1;
}

c_fn OSSL_PQUEUE * ossl_pqueue_new(int (*compare)(const void *, const void *)) {
  OSSL_PQUEUE * pq;
  if (compare == ((void *)0))
    return ((void *)0);
  pq = CRYPTO_malloc((sizeof((*pq))), "ssl/priority_queue.c", 333);
  if (pq == ((void *)0))
    return ((void *)0);
  pq->compare = compare;
  pq->hmax = min_nodes;
  pq->htop = 0;
  pq->freelist = 0;
  pq->heap = CRYPTO_malloc_array(min_nodes, (sizeof((*pq->heap))), "ssl/priority_queue.c", 340);
  pq->elements = CRYPTO_malloc_array(min_nodes, (sizeof((*pq->elements))), "ssl/priority_queue.c", 341);
  if (pq->heap == ((void *)0) || pq->elements == ((void *)0)) {
    ossl_pqueue_free(pq);
    return ((void *)0);
  }
  pqueue_add_freelist(pq, 0);
  return pq;
}

c_fn void ossl_pqueue_free(OSSL_PQUEUE * pq) {
  if (pq != ((void *)0)) {
    CRYPTO_free(pq->heap, "ssl/priority_queue.c", 353);
    CRYPTO_free(pq->elements, "ssl/priority_queue.c", 354);
    CRYPTO_free(pq, "ssl/priority_queue.c", 355);
  }
}

c_fn void ossl_pqueue_pop_free(OSSL_PQUEUE * pq, void (*freefunc)(void *)) {
  size_t i;
  if (pq != ((void *)0)) {
    for (i = 0; i < pq->htop; i++)
      (*freefunc)(pq->heap[i].data);
    ossl_pqueue_free(pq);
  }
}

c_fn size_t ossl_pqueue_num(const OSSL_PQUEUE * pq) {
  return pq != ((void *)0) ? pq->htop : 0;
}

c_tu_end sourceTU

end OpenSSL.Ssl.PriorityQueue
