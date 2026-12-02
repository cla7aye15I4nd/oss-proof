import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.QuicReactorWaitCtx

open C99

c_tu_begin sourceTU "ssl/quic/quic_reactor_wait_ctx.c"


c_fwd struct quic_reactor_st;

c_typedef struct quic_reactor_st QUIC_REACTOR;

c_fwd struct quic_reactor_wait_ctx_st;

c_typedef struct quic_reactor_wait_ctx_st QUIC_REACTOR_WAIT_CTX;

c_fwd struct quic_tick_result_st;

c_typedef struct quic_tick_result_st QUIC_TICK_RESULT;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long uintptr_t;

c_typedef unsigned long size_t;

c_fwd struct ssl_st;

c_typedef struct ssl_st SSL;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef struct {
  uint64_t t;
} OSSL_TIME;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_fwd struct crypto_mutex_st;

c_typedef struct crypto_mutex_st CRYPTO_MUTEX;

c_fwd struct crypto_condvar_st;

c_typedef struct crypto_condvar_st CRYPTO_CONDVAR;

c_struct rio_notifier_st {
  int rfd;
  int wfd;
};

c_typedef struct rio_notifier_st RIO_NOTIFIER;

c_struct bio_poll_descriptor_st {
  uint32_t type;
  union {
    int fd;
    void * custom;
    uintptr_t custom_ui;
    SSL * ssl;
  } value;
};

c_typedef struct bio_poll_descriptor_st BIO_POLL_DESCRIPTOR;

c_struct quic_tick_result_st {
  OSSL_TIME tick_deadline;
  char net_read_desired;
  char net_write_desired;
  char notify_other_threads;
};

c_struct quic_reactor_st {
  BIO_POLL_DESCRIPTOR poll_r;
  BIO_POLL_DESCRIPTOR poll_w;
  OSSL_TIME tick_deadline;
  void (*tick_cb)(QUIC_TICK_RESULT *, void *, uint32_t);
  void * tick_cb_arg;
  CRYPTO_MUTEX * mutex;
  RIO_NOTIFIER notifier;
  CRYPTO_CONDVAR * notifier_cv;
  size_t cur_blocking_waiters;
  unsigned int net_read_desired : 1;
  unsigned int net_write_desired : 1;
  unsigned int can_poll_r : 1;
  unsigned int can_poll_w : 1;
  unsigned int have_notifier : 1;
  unsigned int signalled_notifier : 1;
  uint64_t notify_generation;
};

c_proto void ossl_quic_reactor_enter_blocking_section(QUIC_REACTOR * rtor);

c_proto int ossl_quic_reactor_deregister_blocking_section(QUIC_REACTOR * rtor, uint64_t * gen);

c_proto void ossl_quic_reactor_wait_for_notifier_clear(QUIC_REACTOR * rtor, uint64_t gen);

c_fwd struct quic_reactor_wait_slot_st;

c_typedef struct quic_reactor_wait_slot_st QUIC_REACTOR_WAIT_SLOT;

c_fwd struct ossl_list_st_quic_reactor_wait_slot;

c_typedef struct ossl_list_st_quic_reactor_wait_slot OSSL_LIST_quic_reactor_wait_slot;

c_struct ossl_list_st_quic_reactor_wait_slot {
  QUIC_REACTOR_WAIT_SLOT * alpha;
  QUIC_REACTOR_WAIT_SLOT * omega;
  size_t num_elems;
};

c_struct quic_reactor_wait_ctx_st {
  OSSL_LIST_quic_reactor_wait_slot slots;
};

c_struct quic_reactor_wait_slot_st {
  struct {
    QUIC_REACTOR_WAIT_SLOT * next;
    QUIC_REACTOR_WAIT_SLOT * prev;
  } ossl_list_quic_reactor_wait_slot;
  QUIC_REACTOR * rtor;
  size_t blocking_count;
  uint64_t notify_generation;
  unsigned int need_notify_wait : 1;
};

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_quic_reactor_wait_slot_init(OSSL_LIST_quic_reactor_wait_slot * list) {
  memset(list, 0, (sizeof((*list))));
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_quic_reactor_wait_slot_init_elem(QUIC_REACTOR_WAIT_SLOT * elem) {
  memset(&elem->ossl_list_quic_reactor_wait_slot, 0, (sizeof((elem->ossl_list_quic_reactor_wait_slot))));
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_list_quic_reactor_wait_slot_is_empty(const OSSL_LIST_quic_reactor_wait_slot * list) {
  return list->num_elems == 0;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ossl_list_quic_reactor_wait_slot_num(const OSSL_LIST_quic_reactor_wait_slot * list) {
  return list->num_elems;
}

c_pp "__attribute__((unused))"
c_fn static inline QUIC_REACTOR_WAIT_SLOT * ossl_list_quic_reactor_wait_slot_head(const OSSL_LIST_quic_reactor_wait_slot * list) {
  ((void)(0));
  return list->alpha;
}

c_pp "__attribute__((unused))"
c_fn static inline QUIC_REACTOR_WAIT_SLOT * ossl_list_quic_reactor_wait_slot_tail(const OSSL_LIST_quic_reactor_wait_slot * list) {
  ((void)(0));
  return list->omega;
}

c_pp "__attribute__((unused))"
c_fn static inline QUIC_REACTOR_WAIT_SLOT * ossl_list_quic_reactor_wait_slot_next(const QUIC_REACTOR_WAIT_SLOT * elem) {
  ((void)(0));
  return elem->ossl_list_quic_reactor_wait_slot.next;
}

c_pp "__attribute__((unused))"
c_fn static inline QUIC_REACTOR_WAIT_SLOT * ossl_list_quic_reactor_wait_slot_prev(const QUIC_REACTOR_WAIT_SLOT * elem) {
  ((void)(0));
  return elem->ossl_list_quic_reactor_wait_slot.prev;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_quic_reactor_wait_slot_remove(OSSL_LIST_quic_reactor_wait_slot * list, QUIC_REACTOR_WAIT_SLOT * elem) {
  ((void)(0));
  if (list->alpha == elem)
    list->alpha = elem->ossl_list_quic_reactor_wait_slot.next;
  if (list->omega == elem)
    list->omega = elem->ossl_list_quic_reactor_wait_slot.prev;
  if (elem->ossl_list_quic_reactor_wait_slot.prev != ((void *)0))
    elem->ossl_list_quic_reactor_wait_slot.prev->ossl_list_quic_reactor_wait_slot.next = elem->ossl_list_quic_reactor_wait_slot.next;
  if (elem->ossl_list_quic_reactor_wait_slot.next != ((void *)0))
    elem->ossl_list_quic_reactor_wait_slot.next->ossl_list_quic_reactor_wait_slot.prev = elem->ossl_list_quic_reactor_wait_slot.prev;
  list->num_elems.-;
  memset(&elem->ossl_list_quic_reactor_wait_slot, 0, (sizeof((elem->ossl_list_quic_reactor_wait_slot))));
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_quic_reactor_wait_slot_insert_head(OSSL_LIST_quic_reactor_wait_slot * list, QUIC_REACTOR_WAIT_SLOT * elem) {
  ((void)(0));
  if (list->alpha != ((void *)0))
    list->alpha->ossl_list_quic_reactor_wait_slot.prev = elem;
  elem->ossl_list_quic_reactor_wait_slot.next = list->alpha;
  elem->ossl_list_quic_reactor_wait_slot.prev = ((void *)0);
  list->alpha = elem;
  if (list->omega == ((void *)0))
    list->omega = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_quic_reactor_wait_slot_insert_tail(OSSL_LIST_quic_reactor_wait_slot * list, QUIC_REACTOR_WAIT_SLOT * elem) {
  ((void)(0));
  if (list->omega != ((void *)0))
    list->omega->ossl_list_quic_reactor_wait_slot.next = elem;
  elem->ossl_list_quic_reactor_wait_slot.prev = list->omega;
  elem->ossl_list_quic_reactor_wait_slot.next = ((void *)0);
  list->omega = elem;
  if (list->alpha == ((void *)0))
    list->alpha = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_quic_reactor_wait_slot_insert_before(OSSL_LIST_quic_reactor_wait_slot * list, QUIC_REACTOR_WAIT_SLOT * e, QUIC_REACTOR_WAIT_SLOT * elem) {
  ((void)(0));
  elem->ossl_list_quic_reactor_wait_slot.next = e;
  elem->ossl_list_quic_reactor_wait_slot.prev = e->ossl_list_quic_reactor_wait_slot.prev;
  if (e->ossl_list_quic_reactor_wait_slot.prev != ((void *)0))
    e->ossl_list_quic_reactor_wait_slot.prev->ossl_list_quic_reactor_wait_slot.next = elem;
  e->ossl_list_quic_reactor_wait_slot.prev = elem;
  if (list->alpha == e)
    list->alpha = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_quic_reactor_wait_slot_insert_after(OSSL_LIST_quic_reactor_wait_slot * list, QUIC_REACTOR_WAIT_SLOT * e, QUIC_REACTOR_WAIT_SLOT * elem) {
  ((void)(0));
  elem->ossl_list_quic_reactor_wait_slot.prev = e;
  elem->ossl_list_quic_reactor_wait_slot.next = e->ossl_list_quic_reactor_wait_slot.next;
  if (e->ossl_list_quic_reactor_wait_slot.next != ((void *)0))
    e->ossl_list_quic_reactor_wait_slot.next->ossl_list_quic_reactor_wait_slot.prev = elem;
  e->ossl_list_quic_reactor_wait_slot.next = elem;
  if (list->omega == e)
    list->omega = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_quic_reactor_wait_slot_join(OSSL_LIST_quic_reactor_wait_slot * lh, OSSL_LIST_quic_reactor_wait_slot * lt) {
  ;
  if (lt == ((void *)0) || lh == ((void *)0) || lt->num_elems == 0 || lh == lt)
    return;
  lh->num_elems += lt->num_elems;
  if (lh->omega == ((void *)0)) {
    ((void)(0));
    lh->omega = lt->omega;
    lh->alpha = lt->alpha;
  } else {
    if (lt->alpha != ((void *)0))
      ((QUIC_REACTOR_WAIT_SLOT *)lt->alpha)->ossl_list_quic_reactor_wait_slot.prev = lh->omega;
    ((QUIC_REACTOR_WAIT_SLOT *)lh->omega)->ossl_list_quic_reactor_wait_slot.next = lt->alpha;
  }
  ;
  lh->omega = lt->omega;
  lt->alpha = ((void *)0);
  lt->omega = ((void *)0);
  lt->num_elems = 0;
}

c_fwd struct ossl_list_st_quic_reactor_wait_slot;

c_fn void ossl_quic_reactor_wait_ctx_init(QUIC_REACTOR_WAIT_CTX * ctx) {
  ossl_list_quic_reactor_wait_slot_init(&ctx->slots);
}

c_fn static void slot_activate(QUIC_REACTOR_WAIT_SLOT * slot) {
  if (++slot->blocking_count == 1)
    ossl_quic_reactor_enter_blocking_section(slot->rtor);
}

c_fn static void slot_deactivate_deregister(QUIC_REACTOR_WAIT_SLOT * slot) {
  ((void)(0));
  if (.-slot->blocking_count > 0)
    return;
  slot->need_notify_wait = ossl_quic_reactor_deregister_blocking_section(slot->rtor, &slot->notify_generation) != 0;
}

c_fn int ossl_quic_reactor_wait_ctx_enter(QUIC_REACTOR_WAIT_CTX * ctx, QUIC_REACTOR * rtor) {
  QUIC_REACTOR_WAIT_SLOT * slot;
  for ((slot) = (ossl_list_quic_reactor_wait_slot_head(&ctx->slots)); (slot) != ((void *)0); (slot) = ossl_list_quic_reactor_wait_slot_next(slot))
    if (slot->rtor == rtor)
      break;
  if (slot == ((void *)0)) {
    if ((slot = CRYPTO_zalloc((sizeof(QUIC_REACTOR_WAIT_SLOT)), "ssl/quic/quic_reactor_wait_ctx.c", 64)) == ((void *)0))
      return 0;
    slot->rtor = rtor;
    ossl_list_quic_reactor_wait_slot_insert_tail(&ctx->slots, slot);
  }
  slot_activate(slot);
  return 1;
}

c_fn void ossl_quic_reactor_wait_ctx_deregister(QUIC_REACTOR_WAIT_CTX * ctx, QUIC_REACTOR * rtor) {
  QUIC_REACTOR_WAIT_SLOT * slot;
  for ((slot) = (ossl_list_quic_reactor_wait_slot_head(&ctx->slots)); (slot) != ((void *)0); (slot) = ossl_list_quic_reactor_wait_slot_next(slot))
    if (slot->rtor == rtor)
      break;
  ((void)(0));
  slot_deactivate_deregister(slot);
}

c_fn void ossl_quic_reactor_wait_ctx_drain(QUIC_REACTOR_WAIT_CTX * ctx) {
  QUIC_REACTOR_WAIT_SLOT * slot;
  for ((slot) = (ossl_list_quic_reactor_wait_slot_head(&ctx->slots)); (slot) != ((void *)0); (slot) = ossl_list_quic_reactor_wait_slot_next(slot)) {
    ((void)(0));
    if (!slot->need_notify_wait)
      continue;
    ossl_quic_reactor_wait_for_notifier_clear(slot->rtor, slot->notify_generation);
    slot->need_notify_wait = 0;
  }
}

c_fn void ossl_quic_reactor_wait_ctx_cleanup(QUIC_REACTOR_WAIT_CTX * ctx) {
  QUIC_REACTOR_WAIT_SLOT * slot;
  QUIC_REACTOR_WAIT_SLOT * nslot;
  for ((slot) = (ossl_list_quic_reactor_wait_slot_head(&ctx->slots)); (slot) != ((void *)0) && (((nslot) = ossl_list_quic_reactor_wait_slot_next(slot)), 1); (slot) = (nslot)) {
    ((void)(0));
    ((void)(0));
    CRYPTO_free(slot, "ssl/quic/quic_reactor_wait_ctx.c", 118);
  }
}

c_tu_end sourceTU

end OpenSSL.SslQuic.QuicReactorWaitCtx
