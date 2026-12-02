import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Ssl.Pqueue

open C99

c_tu_begin sourceTU "ssl/pqueue.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_typedef __uint64_t uint64_t;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd struct pqueue_st;

c_typedef struct pqueue_st pqueue;

c_fwd struct pitem_st;

c_typedef struct pitem_st pitem;

c_struct pqueue_st {
  pitem * items;
  size_t count;
};

c_struct pitem_st {
  unsigned char priority[8];
  void * data;
  pitem * next;
};

c_typedef struct pitem_st * piterator;

c_proto pitem * pqueue_peek(pqueue * pq);

c_proto pitem * pqueue_find(pqueue * pq, unsigned char * prio64be);

c_fn pitem * pitem_new(unsigned char * prio64be, void * data) {
  pitem * item = CRYPTO_malloc((sizeof((*item))), "ssl/pqueue.c", 15);
  if (item == ((void *)0))
    return ((void *)0);
  memcpy(item->priority, prio64be, (sizeof((item->priority))));
  item->data = data;
  item->next = ((void *)0);
  return item;
}

c_fn pitem * pitem_new_u64(uint64_t prio, void * data) {
  pitem * item = CRYPTO_malloc((sizeof((*item))), "ssl/pqueue.c", 29);
  unsigned char * p_item_prio;
  if (item == ((void *)0))
    return ((void *)0);
  p_item_prio = item->priority;
  (*((p_item_prio)++) = (unsigned char)(((prio) >> 56) & 255), *((p_item_prio)++) = (unsigned char)(((prio) >> 48) & 255), *((p_item_prio)++) = (unsigned char)(((prio) >> 40) & 255), *((p_item_prio)++) = (unsigned char)(((prio) >> 32) & 255), *((p_item_prio)++) = (unsigned char)(((prio) >> 24) & 255), *((p_item_prio)++) = (unsigned char)(((prio) >> 16) & 255), *((p_item_prio)++) = (unsigned char)(((prio) >> 8) & 255), *((p_item_prio)++) = (unsigned char)(((prio)) & 255));
  item->data = data;
  item->next = ((void *)0);
  return item;
}

c_fn void pitem_free(pitem * item) {
  CRYPTO_free(item, "ssl/pqueue.c", 45);
}

c_fn pqueue * pqueue_new(void) {
  pqueue * pq = CRYPTO_zalloc((sizeof((*pq))), "ssl/pqueue.c", 50);
  return pq;
}

c_fn void pqueue_free(pqueue * pq) {
  CRYPTO_free(pq, "ssl/pqueue.c", 57);
}

c_fn pitem * pqueue_insert(pqueue * pq, pitem * item) {
  pitem * curr;
  pitem * next;
  if (pq->items == ((void *)0)) {
    item->next = ((void *)0);
    pq->items = item;
    pq->count++;
    return item;
  }
  for (curr = ((void *)0), next = pq->items; next != ((void *)0); curr = next, next = next->next) {
    int cmp = memcmp(next->priority, item->priority, 8);
    if (cmp > 0) {
      item->next = next;
      if (curr == ((void *)0))
        pq->items = item;
      else
        curr->next = item;
      pq->count++;
      return item;
    } else
      if (cmp == 0)
        return ((void *)0);
  }
  item->next = ((void *)0);
  curr->next = item;
  pq->count++;
  return item;
}

c_fn pitem * pqueue_peek(pqueue * pq) {
  return pq->items;
}

c_fn pitem * pqueue_pop(pqueue * pq) {
  pitem * item = pq->items;
  if (pq->items != ((void *)0)) {
    pq->items = pq->items->next;
    pq->count.-;
  }
  return item;
}

c_fn pitem * pqueue_find(pqueue * pq, unsigned char * prio64be) {
  pitem * next;
  pitem * found = ((void *)0);
  if (pq->items == ((void *)0))
    return ((void *)0);
  for (next = pq->items; next->next != ((void *)0); next = next->next) {
    if (memcmp(next->priority, prio64be, 8) == 0) {
      found = next;
      break;
    }
  }
  if (memcmp(next->priority, prio64be, 8) == 0)
    found = next;
  if (!found)
    return ((void *)0);
  return found;
}

c_fn pitem * pqueue_find_u64(pqueue * pq, uint64_t prio) {
  unsigned char prio64be[8];
  unsigned char * p_prio64be = prio64be;
  (*((p_prio64be)++) = (unsigned char)(((prio) >> 56) & 255), *((p_prio64be)++) = (unsigned char)(((prio) >> 48) & 255), *((p_prio64be)++) = (unsigned char)(((prio) >> 40) & 255), *((p_prio64be)++) = (unsigned char)(((prio) >> 32) & 255), *((p_prio64be)++) = (unsigned char)(((prio) >> 24) & 255), *((p_prio64be)++) = (unsigned char)(((prio) >> 16) & 255), *((p_prio64be)++) = (unsigned char)(((prio) >> 8) & 255), *((p_prio64be)++) = (unsigned char)(((prio)) & 255));
  return pqueue_find(pq, prio64be);
}

c_fn pitem * pqueue_iterator(pqueue * pq) {
  return pqueue_peek(pq);
}

c_fn pitem * pqueue_next(piterator * item) {
  pitem * ret;
  if (item == ((void *)0) || *item == ((void *)0))
    return ((void *)0);
  ret = *item;
  *item = (*item)->next;
  return ret;
}

c_fn size_t pqueue_size(pqueue * pq) {
  return pq->count;
}

c_tu_end sourceTU

end OpenSSL.Ssl.Pqueue
