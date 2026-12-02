import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.QuicRcidm

open C99

c_tu_begin sourceTU "ssl/quic/quic_rcidm.c"


c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_struct quic_conn_id_st {
  unsigned char id_len;
  unsigned char id[20];
};

c_typedef struct quic_conn_id_st QUIC_CONN_ID;

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_conn_id_eq(const QUIC_CONN_ID * a, const QUIC_CONN_ID * b) {
  if (a->id_len != b->id_len || a->id_len > 20)
    return 0;
  return memcmp(a->id, b->id, a->id_len) == 0;
}

c_typedef struct {
  unsigned char token[16];
} QUIC_STATELESS_RESET_TOKEN;

c_struct ossl_quic_frame_new_conn_id_st {
  uint64_t seq_num;
  uint64_t retire_prior_to;
  QUIC_CONN_ID conn_id;
  QUIC_STATELESS_RESET_TOKEN stateless_reset;
};

c_typedef struct ossl_quic_frame_new_conn_id_st OSSL_QUIC_FRAME_NEW_CONN_ID;

c_fwd struct quic_rcidm_st;

c_typedef struct quic_rcidm_st QUIC_RCIDM;

c_proto size_t ossl_quic_rcidm_get_num_retiring(const QUIC_RCIDM * rcidm);

c_fwd struct ossl_pqueue_st;

c_typedef struct ossl_pqueue_st OSSL_PQUEUE;

c_proto OSSL_PQUEUE * ossl_pqueue_new(int (*compare)(const void *, const void *));

c_proto void ossl_pqueue_free(OSSL_PQUEUE * pq);

c_proto void ossl_pqueue_pop_free(OSSL_PQUEUE * pq, void (*freefunc)(void *));

c_proto int ossl_pqueue_reserve(OSSL_PQUEUE * pq, size_t n);

c_proto size_t ossl_pqueue_num(const OSSL_PQUEUE * pq);

c_proto int ossl_pqueue_push(OSSL_PQUEUE * pq, void * data, size_t * elem);

c_proto void * ossl_pqueue_peek(const OSSL_PQUEUE * pq);

c_proto void * ossl_pqueue_pop(OSSL_PQUEUE * pq);

c_proto void * ossl_pqueue_remove(OSSL_PQUEUE * pq, size_t elem);

c_proto static void rcidm_update(QUIC_RCIDM * rcidm);

c_proto static void rcidm_set_preferred_rcid(QUIC_RCIDM * rcidm, const QUIC_CONN_ID * rcid);

c_enum { RCID_STATE_PENDING, RCID_STATE_CUR, RCID_STATE_RETIRING };

c_enum { RCID_TYPE_INITIAL, RCID_TYPE_PREF_ADDR, RCID_TYPE_NCID };

c_struct rcid_st {
  struct {
    struct rcid_st * next;
    struct rcid_st * prev;
  } ossl_list_retiring;
  QUIC_CONN_ID cid;
  uint64_t seq_num;
  size_t pq_idx;
  unsigned int state : 2;
  unsigned int type : 2;
};

c_typedef struct rcid_st RCID;

c_fwd struct ossl_priority_queue_st_RCID;

c_typedef struct ossl_priority_queue_st_RCID OSSL_PRIORITY_QUEUE_RCID;

c_pp "__attribute__((unused))"
c_fn static inline OSSL_PRIORITY_QUEUE_RCID * ossl_pqueue_RCID_new(int (*compare)(const void *, const void *)) {
  return (OSSL_PRIORITY_QUEUE_RCID *)ossl_pqueue_new(compare);
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_pqueue_RCID_free(OSSL_PRIORITY_QUEUE_RCID * pq) {
  ossl_pqueue_free((OSSL_PQUEUE *)pq);
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_pqueue_RCID_pop_free(OSSL_PRIORITY_QUEUE_RCID * pq, void (*freefunc)(void *)) {
  ossl_pqueue_pop_free((OSSL_PQUEUE *)pq, freefunc);
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_pqueue_RCID_reserve(OSSL_PRIORITY_QUEUE_RCID * pq, size_t n) {
  return ossl_pqueue_reserve((OSSL_PQUEUE *)pq, n);
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ossl_pqueue_RCID_num(const OSSL_PRIORITY_QUEUE_RCID * pq) {
  return ossl_pqueue_num((OSSL_PQUEUE *)pq);
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_pqueue_RCID_push(OSSL_PRIORITY_QUEUE_RCID * pq, RCID * data, size_t * elem) {
  return ossl_pqueue_push((OSSL_PQUEUE *)pq, (void *)data, elem);
}

c_pp "__attribute__((unused))"
c_fn static inline RCID * ossl_pqueue_RCID_peek(const OSSL_PRIORITY_QUEUE_RCID * pq) {
  return (RCID *)ossl_pqueue_peek((OSSL_PQUEUE *)pq);
}

c_pp "__attribute__((unused))"
c_fn static inline RCID * ossl_pqueue_RCID_pop(OSSL_PRIORITY_QUEUE_RCID * pq) {
  return (RCID *)ossl_pqueue_pop((OSSL_PQUEUE *)pq);
}

c_pp "__attribute__((unused))"
c_fn static inline RCID * ossl_pqueue_RCID_remove(OSSL_PRIORITY_QUEUE_RCID * pq, size_t elem) {
  return (RCID *)ossl_pqueue_remove((OSSL_PQUEUE *)pq, elem);
}

c_fwd struct ossl_priority_queue_st_RCID;

c_fwd struct ossl_list_st_retiring;

c_typedef struct ossl_list_st_retiring OSSL_LIST_retiring;

c_struct ossl_list_st_retiring {
  RCID * alpha;
  RCID * omega;
  size_t num_elems;
};

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_retiring_init(OSSL_LIST_retiring * list) {
  memset(list, 0, (sizeof((*list))));
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_retiring_init_elem(RCID * elem) {
  memset(&elem->ossl_list_retiring, 0, (sizeof((elem->ossl_list_retiring))));
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_list_retiring_is_empty(const OSSL_LIST_retiring * list) {
  return list->num_elems == 0;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ossl_list_retiring_num(const OSSL_LIST_retiring * list) {
  return list->num_elems;
}

c_pp "__attribute__((unused))"
c_fn static inline RCID * ossl_list_retiring_head(const OSSL_LIST_retiring * list) {
  ((void)(0));
  return list->alpha;
}

c_pp "__attribute__((unused))"
c_fn static inline RCID * ossl_list_retiring_tail(const OSSL_LIST_retiring * list) {
  ((void)(0));
  return list->omega;
}

c_pp "__attribute__((unused))"
c_fn static inline RCID * ossl_list_retiring_next(const RCID * elem) {
  ((void)(0));
  return elem->ossl_list_retiring.next;
}

c_pp "__attribute__((unused))"
c_fn static inline RCID * ossl_list_retiring_prev(const RCID * elem) {
  ((void)(0));
  return elem->ossl_list_retiring.prev;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_retiring_remove(OSSL_LIST_retiring * list, RCID * elem) {
  ((void)(0));
  if (list->alpha == elem)
    list->alpha = elem->ossl_list_retiring.next;
  if (list->omega == elem)
    list->omega = elem->ossl_list_retiring.prev;
  if (elem->ossl_list_retiring.prev != ((void *)0))
    elem->ossl_list_retiring.prev->ossl_list_retiring.next = elem->ossl_list_retiring.next;
  if (elem->ossl_list_retiring.next != ((void *)0))
    elem->ossl_list_retiring.next->ossl_list_retiring.prev = elem->ossl_list_retiring.prev;
  list->num_elems.-;
  memset(&elem->ossl_list_retiring, 0, (sizeof((elem->ossl_list_retiring))));
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_retiring_insert_head(OSSL_LIST_retiring * list, RCID * elem) {
  ((void)(0));
  if (list->alpha != ((void *)0))
    list->alpha->ossl_list_retiring.prev = elem;
  elem->ossl_list_retiring.next = list->alpha;
  elem->ossl_list_retiring.prev = ((void *)0);
  list->alpha = elem;
  if (list->omega == ((void *)0))
    list->omega = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_retiring_insert_tail(OSSL_LIST_retiring * list, RCID * elem) {
  ((void)(0));
  if (list->omega != ((void *)0))
    list->omega->ossl_list_retiring.next = elem;
  elem->ossl_list_retiring.prev = list->omega;
  elem->ossl_list_retiring.next = ((void *)0);
  list->omega = elem;
  if (list->alpha == ((void *)0))
    list->alpha = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_retiring_insert_before(OSSL_LIST_retiring * list, RCID * e, RCID * elem) {
  ((void)(0));
  elem->ossl_list_retiring.next = e;
  elem->ossl_list_retiring.prev = e->ossl_list_retiring.prev;
  if (e->ossl_list_retiring.prev != ((void *)0))
    e->ossl_list_retiring.prev->ossl_list_retiring.next = elem;
  e->ossl_list_retiring.prev = elem;
  if (list->alpha == e)
    list->alpha = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_retiring_insert_after(OSSL_LIST_retiring * list, RCID * e, RCID * elem) {
  ((void)(0));
  elem->ossl_list_retiring.prev = e;
  elem->ossl_list_retiring.next = e->ossl_list_retiring.next;
  if (e->ossl_list_retiring.next != ((void *)0))
    e->ossl_list_retiring.next->ossl_list_retiring.prev = elem;
  e->ossl_list_retiring.next = elem;
  if (list->omega == e)
    list->omega = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_retiring_join(OSSL_LIST_retiring * lh, OSSL_LIST_retiring * lt) {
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
      ((RCID *)lt->alpha)->ossl_list_retiring.prev = lh->omega;
    ((RCID *)lh->omega)->ossl_list_retiring.next = lt->alpha;
  }
  ;
  lh->omega = lt->omega;
  lt->alpha = ((void *)0);
  lt->omega = ((void *)0);
  lt->num_elems = 0;
}

c_fwd struct ossl_list_st_retiring;

c_struct quic_rcidm_st {
  QUIC_CONN_ID preferred_rcid;
  QUIC_CONN_ID initial_odcid;
  QUIC_CONN_ID retry_odcid;
  uint64_t packets_sent;
  uint64_t num_changes;
  uint64_t retire_prior_to;
  OSSL_PRIORITY_QUEUE_RCID * rcids;
  RCID * cur_rcid;
  OSSL_LIST_retiring retiring_list;
  size_t num_retiring;
  unsigned int preferred_rcid_changed : 1;
  unsigned int have_preferred_rcid : 1;
  unsigned int handshake_complete : 1;
  unsigned int added_initial_odcid : 1;
  unsigned int added_retry_odcid : 1;
  unsigned int added_initial_rcid : 1;
  unsigned int roll_requested : 1;
};

c_proto static void rcidm_transition_rcid(QUIC_RCIDM * rcidm, RCID * rcid, unsigned int state);

c_fn static void rcidm_check_rcid(QUIC_RCIDM * rcidm, RCID * rcid) {
  ((void)(0));
  ((void)(0));
  ((void)(0));
  ((void)(0));
  ((void)(0));
  ((void)(0));
  ((void)(0));
  ((void)(0));
  ((void)(0));
  ((void)(0));
  ((void)(0));
}

c_fn static int rcid_cmp(const void * av, const void * bv) {
  const RCID * a = av;
  const RCID * b = bv;
  if (a->seq_num < b->seq_num)
    return -1;
  if (a->seq_num > b->seq_num)
    return 1;
  return 0;
}

c_fn QUIC_RCIDM * ossl_quic_rcidm_new(const QUIC_CONN_ID * initial_odcid) {
  QUIC_RCIDM * rcidm;
  if ((rcidm = CRYPTO_zalloc((sizeof((*rcidm))), "ssl/quic/quic_rcidm.c", 289)) == ((void *)0))
    return ((void *)0);
  if ((rcidm->rcids = ossl_pqueue_RCID_new(rcid_cmp)) == ((void *)0)) {
    CRYPTO_free(rcidm, "ssl/quic/quic_rcidm.c", 293);
    return ((void *)0);
  }
  if (initial_odcid != ((void *)0)) {
    rcidm->initial_odcid = *initial_odcid;
    rcidm->added_initial_odcid = 1;
  }
  rcidm_update(rcidm);
  return rcidm;
}

c_fn void ossl_quic_rcidm_free(QUIC_RCIDM * rcidm) {
  RCID * rcid;
  RCID * rnext;
  if (rcidm == ((void *)0))
    return;
  CRYPTO_free(rcidm->cur_rcid, "ssl/quic/quic_rcidm.c", 313);
  while ((rcid = ossl_pqueue_RCID_pop(rcidm->rcids)) != ((void *)0))
    CRYPTO_free(rcid, "ssl/quic/quic_rcidm.c", 315);
  for ((rcid) = (ossl_list_retiring_head(&rcidm->retiring_list)); (rcid) != ((void *)0) && (((rnext) = ossl_list_retiring_next(rcid)), 1); (rcid) = (rnext))
    CRYPTO_free(rcid, "ssl/quic/quic_rcidm.c", 318);
  ossl_pqueue_RCID_free(rcidm->rcids);
  CRYPTO_free(rcidm, "ssl/quic/quic_rcidm.c", 321);
}

c_fn static void rcidm_set_preferred_rcid(QUIC_RCIDM * rcidm, const QUIC_CONN_ID * rcid) {
  if (rcid == ((void *)0)) {
    rcidm->preferred_rcid_changed = 1;
    rcidm->have_preferred_rcid = 0;
    return;
  }
  if (ossl_quic_conn_id_eq(&rcidm->preferred_rcid, rcid))
    return;
  rcidm->preferred_rcid = *rcid;
  rcidm->preferred_rcid_changed = 1;
  rcidm->have_preferred_rcid = 1;
}

c_fn static RCID * rcidm_create_rcid(QUIC_RCIDM * rcidm, uint64_t seq_num, const QUIC_CONN_ID * cid, unsigned int type) {
  RCID * rcid;
  if (cid->id_len < 1 || cid->id_len > 20 || seq_num > (((uint64_t)1 << 62) - 1) || ossl_pqueue_RCID_num(rcidm->rcids) + rcidm->num_retiring > ((18446744073709551615UL) / 2))
    return ((void *)0);
  if ((rcid = CRYPTO_zalloc((sizeof((*rcid))), "ssl/quic/quic_rcidm.c", 357)) == ((void *)0))
    return ((void *)0);
  rcid->seq_num = seq_num;
  rcid->cid = *cid;
  rcid->type = type;
  if (rcid->seq_num >= rcidm->retire_prior_to) {
    rcid->state = RCID_STATE_PENDING;
    if (!ossl_pqueue_RCID_push(rcidm->rcids, rcid, &rcid->pq_idx)) {
      CRYPTO_free(rcid, "ssl/quic/quic_rcidm.c", 368);
      return ((void *)0);
    }
  } else {
    rcid->state = RCID_STATE_RETIRING;
    rcid->pq_idx = (18446744073709551615UL);
    ossl_list_retiring_insert_tail(&rcidm->retiring_list, rcid);
    ++rcidm->num_retiring;
  }
  rcidm_check_rcid(rcidm, rcid);
  return rcid;
}

c_fn static void rcidm_transition_rcid(QUIC_RCIDM * rcidm, RCID * rcid, unsigned int state) {
  unsigned int old_state = rcid->state;
  ((void)(0));
  rcidm_check_rcid(rcidm, rcid);
  if (state == old_state)
    return;
  if (rcidm->cur_rcid != ((void *)0) && state == RCID_STATE_CUR) {
    rcidm_transition_rcid(rcidm, rcidm->cur_rcid, RCID_STATE_RETIRING);
    ((void)(0));
  }
  if (old_state == RCID_STATE_PENDING) {
    ossl_pqueue_RCID_remove(rcidm->rcids, rcid->pq_idx);
    rcid->pq_idx = (18446744073709551615UL);
  }
  rcid->state = state;
  if (state == RCID_STATE_CUR) {
    rcidm->cur_rcid = rcid;
  } else
    if (state == RCID_STATE_RETIRING) {
      if (old_state == RCID_STATE_CUR)
        rcidm->cur_rcid = ((void *)0);
      ossl_list_retiring_insert_tail(&rcidm->retiring_list, rcid);
      ++rcidm->num_retiring;
    }
  rcidm_check_rcid(rcidm, rcid);
}

c_fn static void rcidm_free_rcid(QUIC_RCIDM * rcidm, RCID * rcid) {
  if (rcid == ((void *)0))
    return;
  rcidm_check_rcid(rcidm, rcid);
  switch (rcid->state) {
  case RCID_STATE_PENDING:
    ossl_pqueue_RCID_remove(rcidm->rcids, rcid->pq_idx);
  break;
  case RCID_STATE_CUR:
    rcidm->cur_rcid = ((void *)0);
  break;
  case RCID_STATE_RETIRING:
    ossl_list_retiring_remove(&rcidm->retiring_list, rcid);
  .-rcidm->num_retiring;
  break;
  default:
    ((void)(0));
  break;
  }
  CRYPTO_free(rcid, "ssl/quic/quic_rcidm.c", 441);
}

c_fn static void rcidm_handle_retire_prior_to(QUIC_RCIDM * rcidm, uint64_t retire_prior_to) {
  RCID * rcid;
  if (retire_prior_to <= rcidm->retire_prior_to)
    return;
  if (rcidm->cur_rcid != ((void *)0) && rcidm->cur_rcid->seq_num < retire_prior_to)
    rcidm_transition_rcid(rcidm, rcidm->cur_rcid, RCID_STATE_RETIRING);
  while ((rcid = ossl_pqueue_RCID_peek(rcidm->rcids)) != ((void *)0) && rcid->seq_num < retire_prior_to)
    rcidm_transition_rcid(rcidm, rcid, RCID_STATE_RETIRING);
  rcidm->retire_prior_to = retire_prior_to;
}

c_fn static void rcidm_roll(QUIC_RCIDM * rcidm) {
  RCID * rcid;
  if ((rcid = ossl_pqueue_RCID_peek(rcidm->rcids)) == ((void *)0))
    return;
  rcidm_transition_rcid(rcidm, rcid, RCID_STATE_CUR);
  ++rcidm->num_changes;
  rcidm->roll_requested = 0;
  if (rcidm->packets_sent >= 10000)
    rcidm->packets_sent %= 10000;
  else
    rcidm->packets_sent = 0;
}

c_fn static void rcidm_update(QUIC_RCIDM * rcidm) {
  RCID * rcid;
  if (rcidm->cur_rcid == ((void *)0) && (rcid = ossl_pqueue_RCID_peek(rcidm->rcids)) != ((void *)0)) {
    rcidm_transition_rcid(rcidm, rcid, RCID_STATE_CUR);
    ((void)(0));
  }
  if (rcidm->cur_rcid != ((void *)0)) {
    rcidm_check_rcid(rcidm, rcidm->cur_rcid);
    rcidm_set_preferred_rcid(rcidm, &rcidm->cur_rcid->cid);
    return;
  }
  if (rcidm->added_retry_odcid && !rcidm->handshake_complete) {
    rcidm_set_preferred_rcid(rcidm, &rcidm->retry_odcid);
    return;
  }
  if (rcidm->added_initial_odcid && !rcidm->handshake_complete) {
    rcidm_set_preferred_rcid(rcidm, &rcidm->initial_odcid);
    return;
  }
  rcidm_set_preferred_rcid(rcidm, ((void *)0));
}

c_fn static int rcidm_should_roll(QUIC_RCIDM * rcidm) {
  return rcidm->handshake_complete && (rcidm->num_changes == 0 || rcidm->packets_sent >= 10000 || rcidm->roll_requested);
}

c_fn static void rcidm_tick(QUIC_RCIDM * rcidm) {
  if (rcidm_should_roll(rcidm))
    rcidm_roll(rcidm);
  rcidm_update(rcidm);
}

c_fn void ossl_quic_rcidm_on_handshake_complete(QUIC_RCIDM * rcidm) {
  if (rcidm->handshake_complete)
    return;
  rcidm->handshake_complete = 1;
  rcidm_tick(rcidm);
}

c_fn void ossl_quic_rcidm_on_packet_sent(QUIC_RCIDM * rcidm, uint64_t num_packets) {
  if (num_packets == 0)
    return;
  rcidm->packets_sent += num_packets;
  rcidm_tick(rcidm);
}

c_fn void ossl_quic_rcidm_request_roll(QUIC_RCIDM * rcidm) {
  rcidm->roll_requested = 1;
  rcidm_tick(rcidm);
}

c_fn int ossl_quic_rcidm_add_from_initial(QUIC_RCIDM * rcidm, const QUIC_CONN_ID * rcid) {
  RCID * rcid_obj;
  if (rcidm->added_initial_rcid || rcidm->handshake_complete)
    return 0;
  rcid_obj = rcidm_create_rcid(rcidm, 0, rcid, RCID_TYPE_INITIAL);
  if (rcid_obj == ((void *)0))
    return 0;
  rcidm->added_initial_rcid = 1;
  rcidm_tick(rcidm);
  return 1;
}

c_fn int ossl_quic_rcidm_add_from_server_retry(QUIC_RCIDM * rcidm, const QUIC_CONN_ID * retry_odcid) {
  if (rcidm->added_retry_odcid || rcidm->handshake_complete)
    return 0;
  rcidm->retry_odcid = *retry_odcid;
  rcidm->added_retry_odcid = 1;
  rcidm_tick(rcidm);
  return 1;
}

c_fn int ossl_quic_rcidm_add_from_ncid(QUIC_RCIDM * rcidm, const OSSL_QUIC_FRAME_NEW_CONN_ID * ncid) {
  RCID * rcid;
  rcid = rcidm_create_rcid(rcidm, ncid->seq_num, &ncid->conn_id, RCID_TYPE_NCID);
  if (rcid == ((void *)0))
    return 0;
  rcidm_handle_retire_prior_to(rcidm, ncid->retire_prior_to);
  rcidm_tick(rcidm);
  return 1;
}

c_fn static int rcidm_get_retire(QUIC_RCIDM * rcidm, uint64_t * seq_num, int peek) {
  RCID * rcid = ossl_list_retiring_head(&rcidm->retiring_list);
  if (rcid == ((void *)0))
    return 0;
  if (seq_num != ((void *)0))
    *seq_num = rcid->seq_num;
  if (!peek)
    rcidm_free_rcid(rcidm, rcid);
  return 1;
}

c_fn int ossl_quic_rcidm_pop_retire_seq_num(QUIC_RCIDM * rcidm, uint64_t * seq_num) {
  return rcidm_get_retire(rcidm, seq_num, 0);
}

c_fn int ossl_quic_rcidm_peek_retire_seq_num(QUIC_RCIDM * rcidm, uint64_t * seq_num) {
  return rcidm_get_retire(rcidm, seq_num, 1);
}

c_fn int ossl_quic_rcidm_get_preferred_tx_dcid(QUIC_RCIDM * rcidm, QUIC_CONN_ID * tx_dcid) {
  if (!rcidm->have_preferred_rcid)
    return 0;
  *tx_dcid = rcidm->preferred_rcid;
  return 1;
}

c_fn int ossl_quic_rcidm_get_preferred_tx_dcid_changed(QUIC_RCIDM * rcidm, int clear) {
  int r = rcidm->preferred_rcid_changed;
  if (clear)
    rcidm->preferred_rcid_changed = 0;
  return r;
}

c_fn size_t ossl_quic_rcidm_get_num_active(const QUIC_RCIDM * rcidm) {
  return ossl_pqueue_RCID_num(rcidm->rcids) + (rcidm->cur_rcid != ((void *)0) ? 1 : 0) + ossl_quic_rcidm_get_num_retiring(rcidm);
}

c_fn size_t ossl_quic_rcidm_get_num_retiring(const QUIC_RCIDM * rcidm) {
  return rcidm->num_retiring;
}

c_tu_end sourceTU

end OpenSSL.SslQuic.QuicRcidm
