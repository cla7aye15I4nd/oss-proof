import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.QuicFifd

open C99

c_tu_begin sourceTU "ssl/quic/quic_fifd.c"


c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef uint64_t QUIC_PN;

c_fwd struct quic_txpim_st;

c_typedef struct quic_txpim_st QUIC_TXPIM;

c_fwd struct quic_fifd_st;

c_typedef struct quic_fifd_st QUIC_FIFD;

c_fwd struct quic_cfq_st;

c_typedef struct quic_cfq_st QUIC_CFQ;

c_fwd struct ossl_ackm_st;

c_typedef struct ossl_ackm_st OSSL_ACKM;

c_fwd struct quic_sstream_st;

c_typedef struct quic_sstream_st QUIC_SSTREAM;

c_fwd struct quic_cfq_item_st;

c_typedef struct quic_cfq_item_st QUIC_CFQ_ITEM;

c_struct quic_cfq_item_st {
  QUIC_CFQ_ITEM * pkt_prev;
  QUIC_CFQ_ITEM * pkt_next;
};

c_proto void ossl_quic_cfq_mark_tx(QUIC_CFQ * cfq, QUIC_CFQ_ITEM * item);

c_proto void ossl_quic_cfq_mark_lost(QUIC_CFQ * cfq, QUIC_CFQ_ITEM * item, uint32_t priority);

c_proto void ossl_quic_cfq_release(QUIC_CFQ * cfq, QUIC_CFQ_ITEM * item);

c_proto int ossl_quic_cfq_discard_unreliable(QUIC_CFQ * cfq, QUIC_CFQ_ITEM * item);

c_typedef struct {
  uint64_t t;
} OSSL_TIME;

c_fwd struct ossl_ackm_tx_pkt_st;

c_typedef struct ossl_ackm_tx_pkt_st OSSL_ACKM_TX_PKT;

c_struct ossl_ackm_tx_pkt_st {
  QUIC_PN pkt_num;
  size_t num_bytes;
  OSSL_TIME time;
  QUIC_PN largest_acked;
  unsigned int pkt_space : 2;
  unsigned int is_inflight : 1;
  unsigned int is_ack_eliciting : 1;
  unsigned int is_pto_probe : 1;
  unsigned int is_mtu_probe : 1;
  void (*on_lost)(void *);
  void (*on_acked)(void *);
  void (*on_discarded)(void *);
  void * cb_arg;
  struct {
    OSSL_ACKM_TX_PKT * next;
    OSSL_ACKM_TX_PKT * prev;
  } ossl_list_tx_history;
  struct ossl_ackm_tx_pkt_st * anext;
  struct ossl_ackm_tx_pkt_st * lnext;
};

c_proto int ossl_ackm_on_tx_packet(OSSL_ACKM * ackm, OSSL_ACKM_TX_PKT * pkt);

c_struct quic_txpim_pkt_st {
  OSSL_ACKM_TX_PKT ackm_pkt;
  QUIC_CFQ_ITEM * retx_head;
  QUIC_FIFD * fifd;
  unsigned char pkt_type;
  unsigned int had_handshake_done_frame : 1;
  unsigned int had_max_data_frame : 1;
  unsigned int had_max_streams_bidi_frame : 1;
  unsigned int had_max_streams_uni_frame : 1;
  unsigned int had_ack_frame : 1;
  unsigned int had_conn_close : 1;
};

c_typedef struct quic_txpim_pkt_st QUIC_TXPIM_PKT;

c_struct quic_txpim_chunk_st {
  uint64_t stream_id;
  uint64_t start;
  uint64_t end;
  unsigned int has_fin : 1;
  unsigned int has_stop_sending : 1;
  unsigned int has_reset_stream : 1;
};

c_typedef struct quic_txpim_chunk_st QUIC_TXPIM_CHUNK;

c_proto void ossl_quic_txpim_pkt_release(QUIC_TXPIM * txpim, QUIC_TXPIM_PKT * fpkt);

c_proto const QUIC_TXPIM_CHUNK * ossl_quic_txpim_pkt_get_chunks(const QUIC_TXPIM_PKT * fpkt);

c_proto size_t ossl_quic_txpim_pkt_get_num_chunks(const QUIC_TXPIM_PKT * fpkt);

c_fwd struct qlog_st;

c_typedef struct qlog_st QLOG;

c_proto int ossl_quic_sstream_mark_transmitted(QUIC_SSTREAM * qss, uint64_t start, uint64_t end);

c_proto int ossl_quic_sstream_mark_transmitted_fin(QUIC_SSTREAM * qss, uint64_t final_size);

c_proto int ossl_quic_sstream_mark_lost(QUIC_SSTREAM * qss, uint64_t start, uint64_t end);

c_proto int ossl_quic_sstream_mark_lost_fin(QUIC_SSTREAM * qss);

c_proto int ossl_quic_sstream_mark_acked(QUIC_SSTREAM * qss, uint64_t start, uint64_t end);

c_proto int ossl_quic_sstream_mark_acked_fin(QUIC_SSTREAM * qss);

c_proto int ossl_quic_sstream_is_totally_acked(QUIC_SSTREAM * qss);

c_struct quic_fifd_st {
  QUIC_CFQ * cfq;
  OSSL_ACKM * ackm;
  QUIC_TXPIM * txpim;
  QUIC_SSTREAM * (*get_sstream_by_id)(uint64_t, uint32_t, void *);
  void * get_sstream_by_id_arg;
  void (*regen_frame)(uint64_t, uint64_t, QUIC_TXPIM_PKT *, void *);
  void * regen_frame_arg;
  void (*confirm_frame)(uint64_t, uint64_t, QUIC_TXPIM_PKT *, void *);
  void * confirm_frame_arg;
  void (*sstream_updated)(uint64_t, void *);
  void * sstream_updated_arg;
  QLOG * (*get_qlog_cb)(void *);
  void * get_qlog_cb_arg;
};

c_proto void ossl_qlog_event_recovery_packet_lost(QLOG * qlog, const QUIC_TXPIM_PKT * tpkt);

c_fwd struct ossl_list_st_tx_history;

c_typedef struct ossl_list_st_tx_history OSSL_LIST_tx_history;

c_struct ossl_list_st_tx_history {
  OSSL_ACKM_TX_PKT * alpha;
  OSSL_ACKM_TX_PKT * omega;
  size_t num_elems;
};

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_tx_history_init(OSSL_LIST_tx_history * list) {
  memset(list, 0, (sizeof((*list))));
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_tx_history_init_elem(OSSL_ACKM_TX_PKT * elem) {
  memset(&elem->ossl_list_tx_history, 0, (sizeof((elem->ossl_list_tx_history))));
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_list_tx_history_is_empty(const OSSL_LIST_tx_history * list) {
  return list->num_elems == 0;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ossl_list_tx_history_num(const OSSL_LIST_tx_history * list) {
  return list->num_elems;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_ACKM_TX_PKT * ossl_list_tx_history_head(const OSSL_LIST_tx_history * list) {
  ((void)(0));
  return list->alpha;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_ACKM_TX_PKT * ossl_list_tx_history_tail(const OSSL_LIST_tx_history * list) {
  ((void)(0));
  return list->omega;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_ACKM_TX_PKT * ossl_list_tx_history_next(const OSSL_ACKM_TX_PKT * elem) {
  ((void)(0));
  return elem->ossl_list_tx_history.next;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_ACKM_TX_PKT * ossl_list_tx_history_prev(const OSSL_ACKM_TX_PKT * elem) {
  ((void)(0));
  return elem->ossl_list_tx_history.prev;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_tx_history_remove(OSSL_LIST_tx_history * list, OSSL_ACKM_TX_PKT * elem) {
  ((void)(0));
  if (list->alpha == elem)
    list->alpha = elem->ossl_list_tx_history.next;
  if (list->omega == elem)
    list->omega = elem->ossl_list_tx_history.prev;
  if (elem->ossl_list_tx_history.prev != ((void *)0))
    elem->ossl_list_tx_history.prev->ossl_list_tx_history.next = elem->ossl_list_tx_history.next;
  if (elem->ossl_list_tx_history.next != ((void *)0))
    elem->ossl_list_tx_history.next->ossl_list_tx_history.prev = elem->ossl_list_tx_history.prev;
  list->num_elems.-;
  memset(&elem->ossl_list_tx_history, 0, (sizeof((elem->ossl_list_tx_history))));
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_tx_history_insert_head(OSSL_LIST_tx_history * list, OSSL_ACKM_TX_PKT * elem) {
  ((void)(0));
  if (list->alpha != ((void *)0))
    list->alpha->ossl_list_tx_history.prev = elem;
  elem->ossl_list_tx_history.next = list->alpha;
  elem->ossl_list_tx_history.prev = ((void *)0);
  list->alpha = elem;
  if (list->omega == ((void *)0))
    list->omega = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_tx_history_insert_tail(OSSL_LIST_tx_history * list, OSSL_ACKM_TX_PKT * elem) {
  ((void)(0));
  if (list->omega != ((void *)0))
    list->omega->ossl_list_tx_history.next = elem;
  elem->ossl_list_tx_history.prev = list->omega;
  elem->ossl_list_tx_history.next = ((void *)0);
  list->omega = elem;
  if (list->alpha == ((void *)0))
    list->alpha = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_tx_history_insert_before(OSSL_LIST_tx_history * list, OSSL_ACKM_TX_PKT * e, OSSL_ACKM_TX_PKT * elem) {
  ((void)(0));
  elem->ossl_list_tx_history.next = e;
  elem->ossl_list_tx_history.prev = e->ossl_list_tx_history.prev;
  if (e->ossl_list_tx_history.prev != ((void *)0))
    e->ossl_list_tx_history.prev->ossl_list_tx_history.next = elem;
  e->ossl_list_tx_history.prev = elem;
  if (list->alpha == e)
    list->alpha = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_tx_history_insert_after(OSSL_LIST_tx_history * list, OSSL_ACKM_TX_PKT * e, OSSL_ACKM_TX_PKT * elem) {
  ((void)(0));
  elem->ossl_list_tx_history.prev = e;
  elem->ossl_list_tx_history.next = e->ossl_list_tx_history.next;
  if (e->ossl_list_tx_history.next != ((void *)0))
    e->ossl_list_tx_history.next->ossl_list_tx_history.prev = elem;
  e->ossl_list_tx_history.next = elem;
  if (list->omega == e)
    list->omega = elem;
  list->num_elems++;
}

c_pp "__attribute__((unused))"
c_fn static inline void ossl_list_tx_history_join(OSSL_LIST_tx_history * lh, OSSL_LIST_tx_history * lt) {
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
      ((OSSL_ACKM_TX_PKT *)lt->alpha)->ossl_list_tx_history.prev = lh->omega;
    ((OSSL_ACKM_TX_PKT *)lh->omega)->ossl_list_tx_history.next = lt->alpha;
  }
  ;
  lh->omega = lt->omega;
  lt->alpha = ((void *)0);
  lt->omega = ((void *)0);
  lt->num_elems = 0;
}

c_fwd struct ossl_list_st_tx_history;

c_fn int ossl_quic_fifd_init(QUIC_FIFD * fifd, QUIC_CFQ * cfq, OSSL_ACKM * ackm, QUIC_TXPIM * txpim, QUIC_SSTREAM * (*get_sstream_by_id)(uint64_t, uint32_t, void *), void * get_sstream_by_id_arg, void (*regen_frame)(uint64_t, uint64_t, QUIC_TXPIM_PKT *, void *), void * regen_frame_arg, void (*confirm_frame)(uint64_t, uint64_t, QUIC_TXPIM_PKT *, void *), void * confirm_frame_arg, void (*sstream_updated)(uint64_t, void *), void * sstream_updated_arg, QLOG * (*get_qlog_cb)(void *), void * get_qlog_cb_arg) {
  if (cfq == ((void *)0) || ackm == ((void *)0) || txpim == ((void *)0) || get_sstream_by_id == ((void *)0) || regen_frame == ((void *)0))
    return 0;
  fifd->cfq = cfq;
  fifd->ackm = ackm;
  fifd->txpim = txpim;
  fifd->get_sstream_by_id = get_sstream_by_id;
  fifd->get_sstream_by_id_arg = get_sstream_by_id_arg;
  fifd->regen_frame = regen_frame;
  fifd->regen_frame_arg = regen_frame_arg;
  fifd->confirm_frame = confirm_frame;
  fifd->confirm_frame_arg = confirm_frame_arg;
  fifd->sstream_updated = sstream_updated;
  fifd->sstream_updated_arg = sstream_updated_arg;
  fifd->get_qlog_cb = get_qlog_cb;
  fifd->get_qlog_cb_arg = get_qlog_cb_arg;
  return 1;
}

c_fn void ossl_quic_fifd_cleanup(QUIC_FIFD * fifd) {
}

c_fn static void on_acked(void * arg) {
  QUIC_TXPIM_PKT * pkt = arg;
  QUIC_FIFD * fifd = pkt->fifd;
  const QUIC_TXPIM_CHUNK * chunks = ossl_quic_txpim_pkt_get_chunks(pkt);
  size_t i;
  size_t num_chunks = ossl_quic_txpim_pkt_get_num_chunks(pkt);
  QUIC_SSTREAM * sstream;
  QUIC_CFQ_ITEM * cfq_item;
  QUIC_CFQ_ITEM * cfq_item_next;
  for (i = 0; i < num_chunks; ++i) {
    sstream = fifd->get_sstream_by_id(chunks[i].stream_id, pkt->ackm_pkt.pkt_space, fifd->get_sstream_by_id_arg);
    if (sstream != ((void *)0)) {
      if (chunks[i].end >= chunks[i].start)
        ossl_quic_sstream_mark_acked(sstream, chunks[i].start, chunks[i].end);
      if (chunks[i].has_fin && chunks[i].stream_id != (18446744073709551615UL))
        ossl_quic_sstream_mark_acked_fin(sstream);
    }
    if (chunks[i].has_stop_sending && chunks[i].stream_id != (18446744073709551615UL))
      fifd->confirm_frame(5, chunks[i].stream_id, pkt, fifd->confirm_frame_arg);
    if (chunks[i].has_reset_stream && chunks[i].stream_id != (18446744073709551615UL))
      fifd->confirm_frame(4, chunks[i].stream_id, pkt, fifd->confirm_frame_arg);
    if (sstream != ((void *)0) && ossl_quic_sstream_is_totally_acked(sstream))
      fifd->sstream_updated(chunks[i].stream_id, fifd->sstream_updated_arg);
  }
  for (cfq_item = pkt->retx_head; cfq_item != ((void *)0); cfq_item = cfq_item_next) {
    cfq_item_next = cfq_item->pkt_next;
    ossl_quic_cfq_release(fifd->cfq, cfq_item);
  }
  ossl_quic_txpim_pkt_release(fifd->txpim, pkt);
}

c_fn static QLOG * fifd_get_qlog(QUIC_FIFD * fifd) {
  if (fifd->get_qlog_cb == ((void *)0))
    return ((void *)0);
  return fifd->get_qlog_cb(fifd->get_qlog_cb_arg);
}

c_fn static void on_lost(void * arg) {
  QUIC_TXPIM_PKT * pkt = arg;
  QUIC_FIFD * fifd = pkt->fifd;
  const QUIC_TXPIM_CHUNK * chunks = ossl_quic_txpim_pkt_get_chunks(pkt);
  size_t i;
  size_t num_chunks = ossl_quic_txpim_pkt_get_num_chunks(pkt);
  QUIC_SSTREAM * sstream;
  QUIC_CFQ_ITEM * cfq_item;
  QUIC_CFQ_ITEM * cfq_item_next;
  int sstream_updated;
  ossl_qlog_event_recovery_packet_lost(fifd_get_qlog(fifd), pkt);
  for (i = 0; i < num_chunks; ++i) {
    sstream = fifd->get_sstream_by_id(chunks[i].stream_id, pkt->ackm_pkt.pkt_space, fifd->get_sstream_by_id_arg);
    if (sstream == ((void *)0))
      continue;
    sstream_updated = 0;
    if (chunks[i].end >= chunks[i].start) {
      ossl_quic_sstream_mark_lost(sstream, chunks[i].start, chunks[i].end);
      sstream_updated = 1;
    }
    if (chunks[i].has_fin && chunks[i].stream_id != (18446744073709551615UL)) {
      ossl_quic_sstream_mark_lost_fin(sstream);
      sstream_updated = 1;
    }
    if (chunks[i].has_stop_sending && chunks[i].stream_id != (18446744073709551615UL))
      fifd->regen_frame(5, chunks[i].stream_id, pkt, fifd->regen_frame_arg);
    if (chunks[i].has_reset_stream && chunks[i].stream_id != (18446744073709551615UL))
      fifd->regen_frame(4, chunks[i].stream_id, pkt, fifd->regen_frame_arg);
    fifd->regen_frame(17, chunks[i].stream_id, pkt, fifd->regen_frame_arg);
    if (sstream_updated && chunks[i].stream_id != (18446744073709551615UL))
      fifd->sstream_updated(chunks[i].stream_id, fifd->sstream_updated_arg);
  }
  for (cfq_item = pkt->retx_head; cfq_item != ((void *)0); cfq_item = cfq_item_next) {
    cfq_item_next = cfq_item->pkt_next;
    ossl_quic_cfq_mark_lost(fifd->cfq, cfq_item, (4294967295U));
  }
  if (pkt->had_handshake_done_frame)
    fifd->regen_frame(30, (18446744073709551615UL), pkt, fifd->regen_frame_arg);
  if (pkt->had_max_data_frame)
    fifd->regen_frame(16, (18446744073709551615UL), pkt, fifd->regen_frame_arg);
  if (pkt->had_max_streams_bidi_frame)
    fifd->regen_frame(18, (18446744073709551615UL), pkt, fifd->regen_frame_arg);
  if (pkt->had_max_streams_uni_frame)
    fifd->regen_frame(19, (18446744073709551615UL), pkt, fifd->regen_frame_arg);
  if (pkt->had_ack_frame)
    fifd->regen_frame(3, (18446744073709551615UL), pkt, fifd->regen_frame_arg);
  ossl_quic_txpim_pkt_release(fifd->txpim, pkt);
}

c_fn static void on_discarded(void * arg) {
  QUIC_TXPIM_PKT * pkt = arg;
  QUIC_FIFD * fifd = pkt->fifd;
  QUIC_CFQ_ITEM * cfq_item;
  QUIC_CFQ_ITEM * cfq_item_next;
  for (cfq_item = pkt->retx_head; cfq_item != ((void *)0); cfq_item = cfq_item_next) {
    cfq_item_next = cfq_item->pkt_next;
    ossl_quic_cfq_release(fifd->cfq, cfq_item);
  }
  ossl_quic_txpim_pkt_release(fifd->txpim, pkt);
}

c_fn int ossl_quic_fifd_pkt_commit(QUIC_FIFD * fifd, QUIC_TXPIM_PKT * pkt) {
  QUIC_CFQ_ITEM * cfq_item;
  const QUIC_TXPIM_CHUNK * chunks;
  size_t i;
  size_t num_chunks;
  QUIC_SSTREAM * sstream;
  pkt->fifd = fifd;
  pkt->ackm_pkt.on_lost = on_lost;
  pkt->ackm_pkt.on_acked = on_acked;
  pkt->ackm_pkt.on_discarded = on_discarded;
  pkt->ackm_pkt.cb_arg = pkt;
  ossl_list_tx_history_init_elem(&pkt->ackm_pkt);
  pkt->ackm_pkt.anext = pkt->ackm_pkt.lnext = ((void *)0);
  for (cfq_item = pkt->retx_head; cfq_item != ((void *)0); cfq_item = cfq_item->pkt_next)
    ossl_quic_cfq_mark_tx(fifd->cfq, cfq_item);
  chunks = ossl_quic_txpim_pkt_get_chunks(pkt);
  num_chunks = ossl_quic_txpim_pkt_get_num_chunks(pkt);
  for (i = 0; i < num_chunks; ++i) {
    sstream = fifd->get_sstream_by_id(chunks[i].stream_id, pkt->ackm_pkt.pkt_space, fifd->get_sstream_by_id_arg);
    if (sstream == ((void *)0))
      continue;
    if (chunks[i].end >= chunks[i].start && !ossl_quic_sstream_mark_transmitted(sstream, chunks[i].start, chunks[i].end))
      return 0;
    if (chunks[i].has_fin && !ossl_quic_sstream_mark_transmitted_fin(sstream, chunks[i].end + 1))
      return 0;
  }
  return ossl_ackm_on_tx_packet(fifd->ackm, &pkt->ackm_pkt);
}

c_fn void ossl_quic_fifd_set_qlog_cb(QUIC_FIFD * fifd, QLOG * (*get_qlog_cb)(void *), void * get_qlog_cb_arg) {
  fifd->get_qlog_cb = get_qlog_cb;
  fifd->get_qlog_cb_arg = get_qlog_cb_arg;
}

c_fn static void txpim_pkt_remove_cfq_item(QUIC_TXPIM_PKT * pkt, QUIC_CFQ_ITEM * cfq_item) {
  QUIC_CFQ_ITEM * prev = cfq_item->pkt_prev;
  if (prev != ((void *)0)) {
    prev->pkt_next = cfq_item->pkt_next;
  } else {
    pkt->retx_head = cfq_item->pkt_next;
  }
  if (cfq_item->pkt_next != ((void *)0))
    cfq_item->pkt_next->pkt_prev = prev;
  cfq_item->pkt_prev = ((void *)0);
  cfq_item->pkt_next = ((void *)0);
}

c_fn void ossl_quic_fifd_pkt_discard_unreliable(QUIC_FIFD * fifd, QUIC_TXPIM_PKT * pkt) {
  QUIC_CFQ_ITEM * cfq_item;
  QUIC_CFQ_ITEM * cfq_next;
  cfq_item = pkt->retx_head;
  while (cfq_item != ((void *)0)) {
    if (ossl_quic_cfq_discard_unreliable(fifd->cfq, cfq_item)) {
      cfq_next = cfq_item->pkt_next;
      txpim_pkt_remove_cfq_item(pkt, cfq_item);
      cfq_item = cfq_next;
    } else {
      cfq_item = cfq_item->pkt_next;
    }
  }
}

c_tu_end sourceTU

end OpenSSL.SslQuic.QuicFifd
