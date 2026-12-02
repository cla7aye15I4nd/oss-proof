import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.QuicTxpim

open C99

c_tu_begin sourceTU "ssl/quic/quic_txpim.c"


c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_typedef int (*__compar_fn_t)(const void *, const void *);

c_pp "extern void qsort(void *, size_t, size_t, __compar_fn_t) __attribute__((nonnull(1, 4)));"
c_proto extern void qsort(void * __base, size_t __nmemb, size_t __size, __compar_fn_t __compar);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void * CRYPTO_realloc(void * addr, size_t num, const char * file, int line);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef uint64_t QUIC_PN;

c_fwd struct quic_txpim_st;

c_typedef struct quic_txpim_st QUIC_TXPIM;

c_fwd struct quic_fifd_st;

c_typedef struct quic_fifd_st QUIC_FIFD;

c_fwd struct quic_cfq_item_st;

c_typedef struct quic_cfq_item_st QUIC_CFQ_ITEM;

c_struct quic_cfq_item_st {
  QUIC_CFQ_ITEM * pkt_prev;
  QUIC_CFQ_ITEM * pkt_next;
};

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

c_proto void ossl_quic_txpim_pkt_clear_chunks(QUIC_TXPIM_PKT * fpkt);

c_fwd struct quic_txpim_pkt_ex_st;

c_typedef struct quic_txpim_pkt_ex_st QUIC_TXPIM_PKT_EX;

c_struct quic_txpim_pkt_ex_st {
  QUIC_TXPIM_PKT public;
  QUIC_TXPIM_PKT_EX * prev;
  QUIC_TXPIM_PKT_EX * next;
  QUIC_TXPIM_CHUNK * chunks;
  size_t num_chunks;
  size_t alloc_chunks;
  unsigned int chunks_need_sort : 1;
};

c_struct quic_txpim_pkt_ex_list {
  QUIC_TXPIM_PKT_EX * head;
  QUIC_TXPIM_PKT_EX * tail;
};

c_typedef struct quic_txpim_pkt_ex_list QUIC_TXPIM_PKT_EX_LIST;

c_struct quic_txpim_st {
  QUIC_TXPIM_PKT_EX_LIST free_list;
  size_t in_use;
};

c_fn QUIC_TXPIM * ossl_quic_txpim_new(void) {
  QUIC_TXPIM * txpim = CRYPTO_zalloc((sizeof((*txpim))), "ssl/quic/quic_txpim.c", 36);
  if (txpim == ((void *)0))
    return ((void *)0);
  return txpim;
}

c_fn static void free_list(QUIC_TXPIM_PKT_EX_LIST * l) {
  QUIC_TXPIM_PKT_EX * n;
  QUIC_TXPIM_PKT_EX * nnext;
  for (n = l->head; n != ((void *)0); n = nnext) {
    nnext = n->next;
    CRYPTO_free(n->chunks, "ssl/quic/quic_txpim.c", 51);
    CRYPTO_free(n, "ssl/quic/quic_txpim.c", 52);
  }
  l->head = l->tail = ((void *)0);
}

c_fn void ossl_quic_txpim_free(QUIC_TXPIM * txpim) {
  if (txpim == ((void *)0))
    return;
  ((void)(0));
  free_list(&txpim->free_list);
  CRYPTO_free(txpim, "ssl/quic/quic_txpim.c", 65);
}

c_fn static void list_remove(QUIC_TXPIM_PKT_EX_LIST * l, QUIC_TXPIM_PKT_EX * n) {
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

c_fn static void list_insert_tail(QUIC_TXPIM_PKT_EX_LIST * l, QUIC_TXPIM_PKT_EX * n) {
  n->prev = l->tail;
  n->next = ((void *)0);
  l->tail = n;
  if (n->prev != ((void *)0))
    n->prev->next = n;
  if (l->head == ((void *)0))
    l->head = n;
}

c_fn static QUIC_TXPIM_PKT_EX * txpim_get_free(QUIC_TXPIM * txpim) {
  QUIC_TXPIM_PKT_EX * ex = txpim->free_list.head;
  if (ex != ((void *)0))
    return ex;
  ex = CRYPTO_zalloc((sizeof((*ex))), "ssl/quic/quic_txpim.c", 99);
  if (ex == ((void *)0))
    return ((void *)0);
  list_insert_tail(&txpim->free_list, ex);
  return ex;
}

c_fn static void txpim_clear(QUIC_TXPIM_PKT_EX * ex) {
  memset(&ex->public.ackm_pkt, 0, (sizeof((ex->public.ackm_pkt))));
  ossl_quic_txpim_pkt_clear_chunks(&ex->public);
  ex->public.retx_head = ((void *)0);
  ex->public.fifd = ((void *)0);
  ex->public.had_handshake_done_frame = 0;
  ex->public.had_max_data_frame = 0;
  ex->public.had_max_streams_bidi_frame = 0;
  ex->public.had_max_streams_uni_frame = 0;
  ex->public.had_ack_frame = 0;
  ex->public.had_conn_close = 0;
}

c_fn QUIC_TXPIM_PKT * ossl_quic_txpim_pkt_alloc(QUIC_TXPIM * txpim) {
  QUIC_TXPIM_PKT_EX * ex = txpim_get_free(txpim);
  if (ex == ((void *)0))
    return ((void *)0);
  txpim_clear(ex);
  list_remove(&txpim->free_list, ex);
  ++txpim->in_use;
  return &ex->public;
}

c_fn void ossl_quic_txpim_pkt_release(QUIC_TXPIM * txpim, QUIC_TXPIM_PKT * fpkt) {
  QUIC_TXPIM_PKT_EX * ex = (QUIC_TXPIM_PKT_EX *)fpkt;
  ((void)(0));
  .-txpim->in_use;
  list_insert_tail(&txpim->free_list, ex);
}

c_fn void ossl_quic_txpim_pkt_add_cfq_item(QUIC_TXPIM_PKT * fpkt, QUIC_CFQ_ITEM * item) {
  item->pkt_next = fpkt->retx_head;
  item->pkt_prev = ((void *)0);
  fpkt->retx_head = item;
}

c_fn void ossl_quic_txpim_pkt_clear_chunks(QUIC_TXPIM_PKT * fpkt) {
  QUIC_TXPIM_PKT_EX * ex = (QUIC_TXPIM_PKT_EX *)fpkt;
  ex->num_chunks = 0;
}

c_fn int ossl_quic_txpim_pkt_append_chunk(QUIC_TXPIM_PKT * fpkt, const QUIC_TXPIM_CHUNK * chunk) {
  QUIC_TXPIM_PKT_EX * ex = (QUIC_TXPIM_PKT_EX *)fpkt;
  QUIC_TXPIM_CHUNK * new_chunk;
  size_t new_alloc_chunks = ex->alloc_chunks;
  if (ex->num_chunks == ex->alloc_chunks) {
    new_alloc_chunks = (ex->alloc_chunks == 0) ? 4 : ex->alloc_chunks * 8 / 5;
    if (new_alloc_chunks > 512)
      new_alloc_chunks = 512;
    if (ex->num_chunks == new_alloc_chunks)
      return 0;
    new_chunk = CRYPTO_realloc(ex->chunks, new_alloc_chunks * (sizeof(QUIC_TXPIM_CHUNK)), "ssl/quic/quic_txpim.c", 173);
    if (new_chunk == ((void *)0))
      return 0;
    ex->chunks = new_chunk;
    ex->alloc_chunks = new_alloc_chunks;
  }
  ex->chunks[ex->num_chunks++] = *chunk;
  ex->chunks_need_sort = 1;
  return 1;
}

c_fn static int compare(const void * a, const void * b) {
  const QUIC_TXPIM_CHUNK * ac = a;
  const QUIC_TXPIM_CHUNK * bc = b;
  if (ac->stream_id < bc->stream_id)
    return -1;
  else
    if (ac->stream_id > bc->stream_id)
      return 1;
  if (ac->start < bc->start)
    return -1;
  else
    if (ac->start > bc->start)
      return 1;
  return 0;
}

c_fn const QUIC_TXPIM_CHUNK * ossl_quic_txpim_pkt_get_chunks(const QUIC_TXPIM_PKT * fpkt) {
  QUIC_TXPIM_PKT_EX * ex = (QUIC_TXPIM_PKT_EX *)fpkt;
  if (ex->chunks_need_sort) {
    qsort(ex->chunks, ex->num_chunks, (sizeof(QUIC_TXPIM_CHUNK)), compare);
    ex->chunks_need_sort = 0;
  }
  return ex->chunks;
}

c_fn size_t ossl_quic_txpim_pkt_get_num_chunks(const QUIC_TXPIM_PKT * fpkt) {
  QUIC_TXPIM_PKT_EX * ex = (QUIC_TXPIM_PKT_EX *)fpkt;
  return ex->num_chunks;
}

c_fn size_t ossl_quic_txpim_get_in_use(const QUIC_TXPIM * txpim) {
  return txpim->in_use;
}

c_tu_end sourceTU

end OpenSSL.SslQuic.QuicTxpim
