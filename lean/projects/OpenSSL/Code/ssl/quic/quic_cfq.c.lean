import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.QuicCfq

open C99

c_tu_begin sourceTU "ssl/quic/quic_cfq.c"


c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_fwd struct quic_cfq_st;

c_typedef struct quic_cfq_st QUIC_CFQ;

c_fwd struct quic_cfq_item_st;

c_typedef struct quic_cfq_item_st QUIC_CFQ_ITEM;

c_struct quic_cfq_item_st {
  QUIC_CFQ_ITEM * pkt_prev;
  QUIC_CFQ_ITEM * pkt_next;
};

c_proto int ossl_quic_cfq_item_is_unreliable(const QUIC_CFQ_ITEM * item);

c_typedef_fn void cfq_free_cb(unsigned char *, size_t, void *);

c_proto void ossl_quic_cfq_release(QUIC_CFQ * cfq, QUIC_CFQ_ITEM * item);

c_fwd struct quic_cfq_item_ex_st;

c_typedef struct quic_cfq_item_ex_st QUIC_CFQ_ITEM_EX;

c_struct quic_cfq_item_ex_st {
  QUIC_CFQ_ITEM public;
  QUIC_CFQ_ITEM_EX * prev;
  QUIC_CFQ_ITEM_EX * next;
  unsigned char * encoded;
  cfq_free_cb * free_cb;
  void * free_cb_arg;
  uint64_t frame_type;
  size_t encoded_len;
  uint32_t priority;
  uint32_t pn_space;
  uint32_t flags;
  int state;
};

c_fn uint64_t ossl_quic_cfq_item_get_frame_type(const QUIC_CFQ_ITEM * item) {
  const QUIC_CFQ_ITEM_EX * ex = (const QUIC_CFQ_ITEM_EX *)item;
  return ex->frame_type;
}

c_fn const unsigned char * ossl_quic_cfq_item_get_encoded(const QUIC_CFQ_ITEM * item) {
  const QUIC_CFQ_ITEM_EX * ex = (const QUIC_CFQ_ITEM_EX *)item;
  return ex->encoded;
}

c_fn size_t ossl_quic_cfq_item_get_encoded_len(const QUIC_CFQ_ITEM * item) {
  const QUIC_CFQ_ITEM_EX * ex = (const QUIC_CFQ_ITEM_EX *)item;
  return ex->encoded_len;
}

c_fn int ossl_quic_cfq_item_get_state(const QUIC_CFQ_ITEM * item) {
  const QUIC_CFQ_ITEM_EX * ex = (const QUIC_CFQ_ITEM_EX *)item;
  return ex->state;
}

c_fn uint32_t ossl_quic_cfq_item_get_pn_space(const QUIC_CFQ_ITEM * item) {
  const QUIC_CFQ_ITEM_EX * ex = (const QUIC_CFQ_ITEM_EX *)item;
  return ex->pn_space;
}

c_fn int ossl_quic_cfq_item_is_unreliable(const QUIC_CFQ_ITEM * item) {
  const QUIC_CFQ_ITEM_EX * ex = (const QUIC_CFQ_ITEM_EX *)item;
  return (ex->flags & (1U << 0)) != 0;
}

c_struct quic_cfq_item_list_st {
  QUIC_CFQ_ITEM_EX * head;
  QUIC_CFQ_ITEM_EX * tail;
};

c_typedef struct quic_cfq_item_list_st QUIC_CFQ_ITEM_LIST;

c_struct quic_cfq_st {
  QUIC_CFQ_ITEM_LIST new_list;
  QUIC_CFQ_ITEM_LIST tx_list;
  QUIC_CFQ_ITEM_LIST free_list;
};

c_fn static int compare(const QUIC_CFQ_ITEM_EX * a, const QUIC_CFQ_ITEM_EX * b) {
  if (a->pn_space < b->pn_space)
    return -1;
  else
    if (a->pn_space > b->pn_space)
      return 1;
  if (a->priority > b->priority)
    return -1;
  else
    if (a->priority < b->priority)
      return 1;
  return 0;
}

c_fn static void list_remove(QUIC_CFQ_ITEM_LIST * l, QUIC_CFQ_ITEM_EX * n) {
  if (l->head == n)
    l->head = n->next;
  if (l->tail == n)
    l->tail = n->prev;
  if (n->prev != ((void *)0))
    n->prev->next = n->next;
  if (n->next != ((void *)0))
    n->next->prev = n->prev;
  n->prev = n->next = ((void *)0);
}

c_fn static void list_insert_head(QUIC_CFQ_ITEM_LIST * l, QUIC_CFQ_ITEM_EX * n) {
  n->next = l->head;
  n->prev = ((void *)0);
  l->head = n;
  if (n->next != ((void *)0))
    n->next->prev = n;
  if (l->tail == ((void *)0))
    l->tail = n;
}

c_fn static void list_insert_tail(QUIC_CFQ_ITEM_LIST * l, QUIC_CFQ_ITEM_EX * n) {
  n->prev = l->tail;
  n->next = ((void *)0);
  l->tail = n;
  if (n->prev != ((void *)0))
    n->prev->next = n;
  if (l->head == ((void *)0))
    l->head = n;
}

c_fn static void list_insert_after(QUIC_CFQ_ITEM_LIST * l, QUIC_CFQ_ITEM_EX * ref, QUIC_CFQ_ITEM_EX * n) {
  n->prev = ref;
  n->next = ref->next;
  if (ref->next != ((void *)0))
    ref->next->prev = n;
  ref->next = n;
  if (l->tail == ref)
    l->tail = n;
}

c_fn static void list_insert_sorted(QUIC_CFQ_ITEM_LIST * l, QUIC_CFQ_ITEM_EX * n, int (*cmp)(const QUIC_CFQ_ITEM_EX *, const QUIC_CFQ_ITEM_EX *)) {
  QUIC_CFQ_ITEM_EX * p = l->head;
  QUIC_CFQ_ITEM_EX * pprev = ((void *)0);
  if (p == ((void *)0)) {
    l->head = l->tail = n;
    n->prev = n->next = ((void *)0);
    return;
  }
  for (; p != ((void *)0) && cmp(p, n) < 0; pprev = p, p = p->next)
    ;
  if (p == ((void *)0))
    list_insert_tail(l, n);
  else
    if (pprev == ((void *)0))
      list_insert_head(l, n);
    else
      list_insert_after(l, pprev, n);
}

c_fn QUIC_CFQ * ossl_quic_cfq_new(void) {
  QUIC_CFQ * cfq = CRYPTO_zalloc((sizeof((*cfq))), "ssl/quic/quic_cfq.c", 173);
  if (cfq == ((void *)0))
    return ((void *)0);
  return cfq;
}

c_fn static void clear_item(QUIC_CFQ_ITEM_EX * item) {
  if (item->free_cb != ((void *)0)) {
    item->free_cb(item->encoded, item->encoded_len, item->free_cb_arg);
    item->free_cb = ((void *)0);
    item->encoded = ((void *)0);
    item->encoded_len = 0;
  }
  item->state = -1;
}

c_fn static void free_list_items(QUIC_CFQ_ITEM_LIST * l) {
  QUIC_CFQ_ITEM_EX * p;
  QUIC_CFQ_ITEM_EX * pnext;
  for (p = l->head; p != ((void *)0); p = pnext) {
    pnext = p->next;
    clear_item(p);
    CRYPTO_free(p, "ssl/quic/quic_cfq.c", 201);
  }
}

c_fn void ossl_quic_cfq_free(QUIC_CFQ * cfq) {
  if (cfq == ((void *)0))
    return;
  free_list_items(&cfq->new_list);
  free_list_items(&cfq->tx_list);
  free_list_items(&cfq->free_list);
  CRYPTO_free(cfq, "ssl/quic/quic_cfq.c", 213);
}

c_fn static QUIC_CFQ_ITEM_EX * cfq_get_free(QUIC_CFQ * cfq) {
  QUIC_CFQ_ITEM_EX * item = cfq->free_list.head;
  if (item != ((void *)0))
    return item;
  item = CRYPTO_zalloc((sizeof((*item))), "ssl/quic/quic_cfq.c", 223);
  if (item == ((void *)0))
    return ((void *)0);
  item->state = -1;
  list_insert_tail(&cfq->free_list, item);
  return item;
}

c_fn QUIC_CFQ_ITEM * ossl_quic_cfq_add_frame(QUIC_CFQ * cfq, uint32_t priority, uint32_t pn_space, uint64_t frame_type, uint32_t flags, const unsigned char * encoded, size_t encoded_len, cfq_free_cb * free_cb, void * free_cb_arg) {
  QUIC_CFQ_ITEM_EX * item = cfq_get_free(cfq);
  if (item == ((void *)0))
    return ((void *)0);
  item->priority = priority;
  item->frame_type = frame_type;
  item->pn_space = pn_space;
  item->encoded = (unsigned char *)encoded;
  item->encoded_len = encoded_len;
  item->free_cb = free_cb;
  item->free_cb_arg = free_cb_arg;
  item->state = 0;
  item->flags = flags;
  list_remove(&cfq->free_list, item);
  list_insert_sorted(&cfq->new_list, item, compare);
  return &item->public;
}

c_fn void ossl_quic_cfq_mark_tx(QUIC_CFQ * cfq, QUIC_CFQ_ITEM * item) {
  QUIC_CFQ_ITEM_EX * ex = (QUIC_CFQ_ITEM_EX *)item;
  switch (ex->state) {
  case 0:
    list_remove(&cfq->new_list, ex);
  list_insert_tail(&cfq->tx_list, ex);
  ex->state = 1;
  break;
  case 1:
    break;
  default:
    ((void)(0));
  break;
  }
}

c_fn void ossl_quic_cfq_mark_lost(QUIC_CFQ * cfq, QUIC_CFQ_ITEM * item, uint32_t priority) {
  QUIC_CFQ_ITEM_EX * ex = (QUIC_CFQ_ITEM_EX *)item;
  if (ossl_quic_cfq_item_is_unreliable(item)) {
    ossl_quic_cfq_release(cfq, item);
    return;
  }
  switch (ex->state) {
  case 0:
    if (priority != (4294967295U) && priority != ex->priority) {
      list_remove(&cfq->new_list, ex);
      ex->priority = priority;
      list_insert_sorted(&cfq->new_list, ex, compare);
    }
  break;
  case 1:
    if (priority != (4294967295U))
      ex->priority = priority;
  list_remove(&cfq->tx_list, ex);
  list_insert_sorted(&cfq->new_list, ex, compare);
  ex->state = 0;
  break;
  default:
    ((void)(0));
  break;
  }
}

c_fn int ossl_quic_cfq_discard_unreliable(QUIC_CFQ * cfq, QUIC_CFQ_ITEM * item) {
  int discarded;
  if (ossl_quic_cfq_item_is_unreliable(item)) {
    ossl_quic_cfq_release(cfq, item);
    discarded = 1;
  } else {
    discarded = 0;
  }
  return discarded;
}

c_fn void ossl_quic_cfq_release(QUIC_CFQ * cfq, QUIC_CFQ_ITEM * item) {
  QUIC_CFQ_ITEM_EX * ex = (QUIC_CFQ_ITEM_EX *)item;
  switch (ex->state) {
  case 0:
    list_remove(&cfq->new_list, ex);
  list_insert_tail(&cfq->free_list, ex);
  clear_item(ex);
  break;
  case 1:
    list_remove(&cfq->tx_list, ex);
  list_insert_tail(&cfq->free_list, ex);
  clear_item(ex);
  break;
  default:
    ((void)(0));
  break;
  }
}

c_fn QUIC_CFQ_ITEM * ossl_quic_cfq_get_priority_head(const QUIC_CFQ * cfq, uint32_t pn_space) {
  QUIC_CFQ_ITEM_EX * item = cfq->new_list.head;
  for (; item != ((void *)0) && item->pn_space != pn_space; item = item->next)
    ;
  if (item == ((void *)0))
    return ((void *)0);
  return &item->public;
}

c_fn QUIC_CFQ_ITEM * ossl_quic_cfq_item_get_priority_next(const QUIC_CFQ_ITEM * item, uint32_t pn_space) {
  QUIC_CFQ_ITEM_EX * ex = (QUIC_CFQ_ITEM_EX *)item;
  if (ex == ((void *)0))
    return ((void *)0);
  ex = ex->next;
  for (; ex != ((void *)0) && ex->pn_space != pn_space; ex = ex->next)
    ;
  if (ex == ((void *)0))
    return ((void *)0);
  return &ex->public;
}

c_tu_end sourceTU

end OpenSSL.SslQuic.QuicCfq
