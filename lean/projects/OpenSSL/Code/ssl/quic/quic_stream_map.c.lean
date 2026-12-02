import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.QuicStreamMap

open C99

c_tu_begin sourceTU "ssl/quic/quic_stream_map.c"


c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef struct {
  uint64_t t;
} OSSL_TIME;

c_typedef int (*OPENSSL_LH_COMPFUNC)(const void *, const void *);

c_typedef int (*OPENSSL_LH_COMPFUNCTHUNK)(const void *, const void *, OPENSSL_LH_COMPFUNC);

c_typedef unsigned long (*OPENSSL_LH_HASHFUNC)(const void *);

c_typedef unsigned long (*OPENSSL_LH_HASHFUNCTHUNK)(const void *, OPENSSL_LH_HASHFUNC);

c_typedef void (*OPENSSL_LH_DOALL_FUNC)(void *);

c_typedef void (*OPENSSL_LH_DOALL_FUNC_THUNK)(void *, OPENSSL_LH_DOALL_FUNC);

c_typedef void (*OPENSSL_LH_DOALL_FUNCARG)(void *, void *);

c_typedef void (*OPENSSL_LH_DOALL_FUNCARG_THUNK)(void *, void *, OPENSSL_LH_DOALL_FUNCARG);

c_fwd struct lhash_st;

c_typedef struct lhash_st OPENSSL_LHASH;

c_proto int OPENSSL_LH_error(OPENSSL_LHASH * lh);

c_proto OPENSSL_LHASH * OPENSSL_LH_new(OPENSSL_LH_HASHFUNC h, OPENSSL_LH_COMPFUNC c);

c_proto OPENSSL_LHASH * OPENSSL_LH_set_thunks(OPENSSL_LHASH * lh, OPENSSL_LH_HASHFUNCTHUNK hw, OPENSSL_LH_COMPFUNCTHUNK cw, OPENSSL_LH_DOALL_FUNC_THUNK daw, OPENSSL_LH_DOALL_FUNCARG_THUNK daaw);

c_proto void OPENSSL_LH_free(OPENSSL_LHASH * lh);

c_proto void OPENSSL_LH_flush(OPENSSL_LHASH * lh);

c_proto void * OPENSSL_LH_insert(OPENSSL_LHASH * lh, void * data);

c_proto void * OPENSSL_LH_delete(OPENSSL_LHASH * lh, const void * data);

c_proto void * OPENSSL_LH_retrieve(OPENSSL_LHASH * lh, const void * data);

c_proto void OPENSSL_LH_doall(OPENSSL_LHASH * lh, OPENSSL_LH_DOALL_FUNC func);

c_proto void OPENSSL_LH_doall_arg(OPENSSL_LHASH * lh, OPENSSL_LH_DOALL_FUNCARG func, void * arg);

c_proto unsigned long OPENSSL_LH_num_items(const OPENSSL_LHASH * lh);

c_proto unsigned long OPENSSL_LH_get_down_load(const OPENSSL_LHASH * lh);

c_proto void OPENSSL_LH_set_down_load(OPENSSL_LHASH * lh, unsigned long down_load);

c_fwd struct quic_channel_st;

c_typedef struct quic_channel_st QUIC_CHANNEL;

c_fwd struct quic_stream_map_st;

c_typedef struct quic_stream_map_st QUIC_STREAM_MAP;

c_fwd struct quic_stream_st;

c_typedef struct quic_stream_st QUIC_STREAM;

c_fwd struct quic_sstream_st;

c_typedef struct quic_sstream_st QUIC_SSTREAM;

c_fwd struct quic_rstream_st;

c_typedef struct quic_rstream_st QUIC_RSTREAM;

c_struct ossl_quic_frame_stream_st {
  uint64_t stream_id;
  uint64_t offset;
  uint64_t len;
  const unsigned char * data;
  unsigned int has_explicit_len : 1;
  unsigned int is_fin : 1;
};

c_typedef struct ossl_quic_frame_stream_st OSSL_QUIC_FRAME_STREAM;

c_struct ossl_qtx_iovec_st {
  const unsigned char * buf;
  size_t buf_len;
};

c_typedef struct ossl_qtx_iovec_st OSSL_QTX_IOVEC;

c_fwd struct quic_txfc_st;

c_typedef struct quic_txfc_st QUIC_TXFC;

c_struct quic_txfc_st {
  QUIC_TXFC * parent;
  uint64_t swm;
  uint64_t cwm;
  char has_become_blocked;
};

c_proto uint64_t ossl_quic_txfc_get_credit(QUIC_TXFC * txfc, uint64_t consumed);

c_proto uint64_t ossl_quic_txfc_get_swm(QUIC_TXFC * txfc);

c_fwd struct quic_rxfc_st;

c_typedef struct quic_rxfc_st QUIC_RXFC;

c_struct quic_rxfc_st {
  uint64_t cwm;
  uint64_t swm;
  uint64_t rwm;
  uint64_t esrwm;
  uint64_t hwm;
  uint64_t cur_window_size;
  uint64_t max_window_size;
  OSSL_TIME epoch_start;
  OSSL_TIME (*now)(void *);
  void * now_arg;
  QUIC_RXFC * parent;
  unsigned char error_code;
  unsigned char has_cwm_changed;
  unsigned char is_fin;
  unsigned char standalone;
};

c_proto int ossl_quic_rxfc_on_retire(QUIC_RXFC * rxfc, uint64_t num_bytes, OSSL_TIME rtt);

c_proto int ossl_quic_rxfc_has_cwm_changed(QUIC_RXFC * rxfc, int clear);

c_proto int ossl_quic_rxfc_get_final_size(const QUIC_RXFC * rxfc, uint64_t * final_size);

c_proto void ossl_quic_sstream_free(QUIC_SSTREAM * qss);

c_proto int ossl_quic_sstream_get_stream_frame(QUIC_SSTREAM * qss, size_t skip, OSSL_QUIC_FRAME_STREAM * hdr, OSSL_QTX_IOVEC * iov, size_t * num_iov);

c_proto int ossl_quic_sstream_get_final_size(QUIC_SSTREAM * qss, uint64_t * final_size);

c_proto int ossl_quic_sstream_is_totally_acked(QUIC_SSTREAM * qss);

c_proto void ossl_quic_rstream_free(QUIC_RSTREAM * qrs);

c_fwd struct quic_stream_list_node_st;

c_typedef struct quic_stream_list_node_st QUIC_STREAM_LIST_NODE;

c_struct quic_stream_list_node_st {
  QUIC_STREAM_LIST_NODE * prev;
  QUIC_STREAM_LIST_NODE * next;
};

c_struct quic_stream_st {
  QUIC_STREAM_LIST_NODE active_node;
  QUIC_STREAM_LIST_NODE accept_node;
  QUIC_STREAM_LIST_NODE ready_for_gc_node;
  QUIC_STREAM * txp_next;
  uint64_t id;
  uint64_t stop_sending_aec;
  uint64_t reset_stream_aec;
  uint64_t peer_stop_sending_aec;
  uint64_t peer_reset_stream_aec;
  uint64_t txp_txfc_new_credit_consumed;
  uint64_t send_final_size;
  QUIC_SSTREAM * sstream;
  QUIC_RSTREAM * rstream;
  QUIC_TXFC txfc;
  QUIC_RXFC rxfc;
  unsigned int type : 8;
  unsigned int send_state : 8;
  unsigned int recv_state : 8;
  unsigned int active : 1;
  unsigned int as_server : 1;
  unsigned int stop_sending : 1;
  unsigned int peer_stop_sending : 1;
  unsigned int txp_sent_fc : 1;
  unsigned int txp_sent_stop_sending : 1;
  unsigned int txp_sent_reset_stream : 1;
  unsigned int txp_drained : 1;
  unsigned int txp_blocked : 1;
  unsigned int want_max_stream_data : 1;
  unsigned int want_stop_sending : 1;
  unsigned int want_reset_stream : 1;
  unsigned int acked_stop_sending : 1;
  unsigned int deleted : 1;
  unsigned int ready_for_gc : 1;
  unsigned int shutdown_flush : 1;
  unsigned int have_final_size : 1;
};

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_stream_is_server_init(const QUIC_STREAM * s) {
  return (s->type & 1) == 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_stream_is_bidi(const QUIC_STREAM * s) {
  return (s->type & 2) == 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_stream_is_local_init(const QUIC_STREAM * s) {
  return ossl_quic_stream_is_server_init(s) == s->as_server;
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_stream_has_send(const QUIC_STREAM * s) {
  return s->send_state != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_stream_has_recv(const QUIC_STREAM * s) {
  return s->recv_state != 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_stream_recv_is_reset(const QUIC_STREAM * s) {
  return s->recv_state == 5 || s->recv_state == 6;
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_quic_stream_recv_get_final_size(const QUIC_STREAM * s, uint64_t * final_size) {
  switch (s->recv_state) {
  default:
    ((void)(0));
  case 0:
  case 1:
    return 0;
  case 2:
  case 3:
  case 4:
  case 5:
  case 6:
    if (!__builtin_expect(!!((ossl_quic_rxfc_get_final_size(&s->rxfc, final_size)) != 0), 1))
      return 0;
  return 1;
  }
}

c_fwd struct lhash_st_QUIC_STREAM;

c_struct quic_stream_map_st {
  struct lhash_st_QUIC_STREAM * map;
  QUIC_CHANNEL * ch;
  QUIC_STREAM_LIST_NODE active_list;
  QUIC_STREAM_LIST_NODE accept_list;
  QUIC_STREAM_LIST_NODE ready_for_gc_list;
  size_t rr_stepping;
  size_t rr_counter;
  size_t num_accept_bidi;
  size_t num_accept_uni;
  size_t num_shutdown_flush;
  QUIC_STREAM * rr_cur;
  uint64_t (*get_stream_limit_cb)(int, void *);
  void * get_stream_limit_cb_arg;
  QUIC_RXFC * max_streams_bidi_rxfc;
  QUIC_RXFC * max_streams_uni_rxfc;
};

c_proto void ossl_quic_stream_map_release(QUIC_STREAM_MAP * qsm, QUIC_STREAM * stream);

c_proto void ossl_quic_stream_map_visit(QUIC_STREAM_MAP * qsm, void (*visit_cb)(QUIC_STREAM *, void *), void * visit_cb_arg);

c_proto void ossl_quic_stream_map_update_state(QUIC_STREAM_MAP * qsm, QUIC_STREAM * s);

c_proto int ossl_quic_stream_map_is_local_allowed_by_stream_limit(QUIC_STREAM_MAP * qsm, uint64_t stream_ordinal, int is_uni);

c_proto int ossl_quic_stream_map_ensure_send_part_id(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs);

c_proto int ossl_quic_stream_map_notify_totally_acked(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs);

c_proto int ossl_quic_stream_map_schedule_stop_sending(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs);

c_proto QUIC_STREAM * ossl_quic_stream_map_peek_accept_queue(QUIC_STREAM_MAP * qsm);

c_proto void ossl_quic_stream_map_retire_stream_credit(QUIC_STREAM_MAP * qsm, QUIC_STREAM * s, OSSL_TIME rtt);

c_proto size_t ossl_quic_stream_map_get_accept_queue_len(QUIC_STREAM_MAP * qsm, int is_uni);

c_struct quic_stream_iter_st {
  QUIC_STREAM_MAP * qsm;
  QUIC_STREAM * first_stream;
  QUIC_STREAM * stream;
};

c_typedef struct quic_stream_iter_st QUIC_STREAM_ITER;

c_proto int ossl_quic_channel_is_server(const QUIC_CHANNEL * ch);

c_proto void ossl_quic_channel_notify_flush_done(QUIC_CHANNEL * ch);

c_fwd union lh_QUIC_STREAM_dummy;

c_union lh_QUIC_STREAM_dummy {
  void * d1;
  unsigned long d2;
  int d3;
};

c_struct lhash_st_QUIC_STREAM {
  union lh_QUIC_STREAM_dummy dummy;
};

c_fn static unsigned long lh_QUIC_STREAM_hfn_thunk(const void * data, OPENSSL_LH_HASHFUNC hfn) {
  unsigned long (*hfn_conv)(const QUIC_STREAM *) = (unsigned long (*)(const QUIC_STREAM *))hfn;
  return hfn_conv((const QUIC_STREAM *)data);
}

c_fn static int lh_QUIC_STREAM_cfn_thunk(const void * da, const void * db, OPENSSL_LH_COMPFUNC cfn) {
  int (*cfn_conv)(const QUIC_STREAM *, const QUIC_STREAM *) = (int (*)(const QUIC_STREAM *, const QUIC_STREAM *))cfn;
  return cfn_conv((const QUIC_STREAM *)da, (const QUIC_STREAM *)db);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_QUIC_STREAM_free(struct lhash_st_QUIC_STREAM * lh) {
  OPENSSL_LH_free((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_QUIC_STREAM_flush(struct lhash_st_QUIC_STREAM * lh) {
  OPENSSL_LH_flush((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline QUIC_STREAM * lh_QUIC_STREAM_insert(struct lhash_st_QUIC_STREAM * lh, QUIC_STREAM * d) {
  return (QUIC_STREAM *)OPENSSL_LH_insert((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline QUIC_STREAM * lh_QUIC_STREAM_delete(struct lhash_st_QUIC_STREAM * lh, const QUIC_STREAM * d) {
  return (QUIC_STREAM *)OPENSSL_LH_delete((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline QUIC_STREAM * lh_QUIC_STREAM_retrieve(struct lhash_st_QUIC_STREAM * lh, const QUIC_STREAM * d) {
  return (QUIC_STREAM *)OPENSSL_LH_retrieve((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline int lh_QUIC_STREAM_error(struct lhash_st_QUIC_STREAM * lh) {
  return OPENSSL_LH_error((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned long lh_QUIC_STREAM_num_items(struct lhash_st_QUIC_STREAM * lh) {
  return OPENSSL_LH_num_items((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned long lh_QUIC_STREAM_get_down_load(struct lhash_st_QUIC_STREAM * lh) {
  return OPENSSL_LH_get_down_load((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_QUIC_STREAM_set_down_load(struct lhash_st_QUIC_STREAM * lh, unsigned long dl) {
  OPENSSL_LH_set_down_load((OPENSSL_LHASH *)lh, dl);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_QUIC_STREAM_doall_thunk(void * node, OPENSSL_LH_DOALL_FUNC doall) {
  void (*doall_conv)(QUIC_STREAM *) = (void (*)(QUIC_STREAM *))doall;
  doall_conv((QUIC_STREAM *)node);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_QUIC_STREAM_doall_arg_thunk(void * node, void * arg, OPENSSL_LH_DOALL_FUNCARG doall) {
  void (*doall_conv)(QUIC_STREAM *, void *) = (void (*)(QUIC_STREAM *, void *))doall;
  doall_conv((QUIC_STREAM *)node, arg);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_QUIC_STREAM_doall(struct lhash_st_QUIC_STREAM * lh, void (*doall)(QUIC_STREAM *)) {
  OPENSSL_LH_doall((OPENSSL_LHASH *)lh, (OPENSSL_LH_DOALL_FUNC)doall);
}

c_pp "__attribute__((unused))"
c_fn static inline struct lhash_st_QUIC_STREAM * lh_QUIC_STREAM_new(unsigned long (*hfn)(const QUIC_STREAM *), int (*cfn)(const QUIC_STREAM *, const QUIC_STREAM *)) {
  return (struct lhash_st_QUIC_STREAM *)OPENSSL_LH_set_thunks(OPENSSL_LH_new((OPENSSL_LH_HASHFUNC)hfn, (OPENSSL_LH_COMPFUNC)cfn), lh_QUIC_STREAM_hfn_thunk, lh_QUIC_STREAM_cfn_thunk, lh_QUIC_STREAM_doall_thunk, lh_QUIC_STREAM_doall_arg_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_QUIC_STREAM_doall_arg(struct lhash_st_QUIC_STREAM * lh, void (*doallarg)(QUIC_STREAM *, void *), void * arg) {
  OPENSSL_LH_doall_arg((OPENSSL_LHASH *)lh, (OPENSSL_LH_DOALL_FUNCARG)doallarg, arg);
}

c_fwd struct lhash_st_QUIC_STREAM;

c_proto static void shutdown_flush_done(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs);

c_fn static void list_insert_tail(QUIC_STREAM_LIST_NODE * l, QUIC_STREAM_LIST_NODE * n) {
  ((void)(0));
  n->prev = l->prev;
  n->prev->next = n;
  l->prev = n;
  n->next = l;
}

c_fn static void list_remove(QUIC_STREAM_LIST_NODE * l, QUIC_STREAM_LIST_NODE * n) {
  ((void)(0));
  n->prev->next = n->next;
  n->next->prev = n->prev;
  n->next = n->prev = ((void *)0);
}

c_fn static QUIC_STREAM * list_next(QUIC_STREAM_LIST_NODE * l, QUIC_STREAM_LIST_NODE * n, size_t off) {
  ((void)(0));
  n = n->next;
  if (n == l)
    n = n->next;
  if (n == l)
    return ((void *)0);
  ((void)(0));
  return (QUIC_STREAM *)(((char *)n) - off);
}

c_fn static unsigned long hash_stream(const QUIC_STREAM * s) {
  return (unsigned long)(s->id ^ (s->id >> 2));
}

c_fn static int cmp_stream(const QUIC_STREAM * a, const QUIC_STREAM * b) {
  if (a->id < b->id)
    return -1;
  if (a->id > b->id)
    return 1;
  return 0;
}

c_fn int ossl_quic_stream_map_init(QUIC_STREAM_MAP * qsm, uint64_t (*get_stream_limit_cb)(int, void *), void * get_stream_limit_cb_arg, QUIC_RXFC * max_streams_bidi_rxfc, QUIC_RXFC * max_streams_uni_rxfc, QUIC_CHANNEL * ch) {
  qsm->map = lh_QUIC_STREAM_new(hash_stream, cmp_stream);
  if (qsm->map == ((void *)0))
    return 0;
  qsm->active_list.prev = qsm->active_list.next = &qsm->active_list;
  qsm->accept_list.prev = qsm->accept_list.next = &qsm->accept_list;
  qsm->ready_for_gc_list.prev = qsm->ready_for_gc_list.next = &qsm->ready_for_gc_list;
  qsm->rr_stepping = 1;
  qsm->rr_counter = 0;
  qsm->rr_cur = ((void *)0);
  qsm->num_accept_bidi = 0;
  qsm->num_accept_uni = 0;
  qsm->num_shutdown_flush = 0;
  qsm->get_stream_limit_cb = get_stream_limit_cb;
  qsm->get_stream_limit_cb_arg = get_stream_limit_cb_arg;
  qsm->max_streams_bidi_rxfc = max_streams_bidi_rxfc;
  qsm->max_streams_uni_rxfc = max_streams_uni_rxfc;
  qsm->ch = ch;
  return 1;
}

c_fn static void release_each(QUIC_STREAM * stream, void * arg) {
  QUIC_STREAM_MAP * qsm = arg;
  ossl_quic_stream_map_release(qsm, stream);
}

c_fn void ossl_quic_stream_map_cleanup(QUIC_STREAM_MAP * qsm) {
  if (qsm->map == ((void *)0))
    return;
  lh_QUIC_STREAM_set_down_load(qsm->map, 0);
  ossl_quic_stream_map_visit(qsm, release_each, qsm);
  lh_QUIC_STREAM_free(qsm->map);
  qsm->map = ((void *)0);
}

c_fn void ossl_quic_stream_map_visit(QUIC_STREAM_MAP * qsm, void (*visit_cb)(QUIC_STREAM *, void *), void * visit_cb_arg) {
  lh_QUIC_STREAM_doall_arg(qsm->map, visit_cb, visit_cb_arg);
}

c_fn QUIC_STREAM * ossl_quic_stream_map_alloc(QUIC_STREAM_MAP * qsm, uint64_t stream_id, int type) {
  QUIC_STREAM * s;
  QUIC_STREAM key;
  key.id = stream_id;
  s = lh_QUIC_STREAM_retrieve(qsm->map, &key);
  if (s != ((void *)0))
    return ((void *)0);
  s = CRYPTO_zalloc((sizeof((*s))), "ssl/quic/quic_stream_map.c", 164);
  if (s == ((void *)0))
    return ((void *)0);
  s->id = stream_id;
  s->type = type;
  s->as_server = ossl_quic_channel_is_server(qsm->ch);
  s->send_state = (ossl_quic_stream_is_local_init(s) || ossl_quic_stream_is_bidi(s)) ? 1 : 0;
  s->recv_state = (!ossl_quic_stream_is_local_init(s) || ossl_quic_stream_is_bidi(s)) ? 1 : 0;
  s->send_final_size = (18446744073709551615UL);
  lh_QUIC_STREAM_insert(qsm->map, s);
  if (lh_QUIC_STREAM_error(qsm->map)) {
    CRYPTO_free(s, "ssl/quic/quic_stream_map.c", 184);
    return ((void *)0);
  }
  return s;
}

c_fn void ossl_quic_stream_map_release(QUIC_STREAM_MAP * qsm, QUIC_STREAM * stream) {
  if (stream == ((void *)0))
    return;
  if (stream->active_node.next != ((void *)0))
    list_remove(&qsm->active_list, &stream->active_node);
  if (stream->accept_node.next != ((void *)0))
    list_remove(&qsm->accept_list, &stream->accept_node);
  if (stream->ready_for_gc_node.next != ((void *)0))
    list_remove(&qsm->ready_for_gc_list, &stream->ready_for_gc_node);
  ossl_quic_sstream_free(stream->sstream);
  stream->sstream = ((void *)0);
  ossl_quic_rstream_free(stream->rstream);
  stream->rstream = ((void *)0);
  lh_QUIC_STREAM_delete(qsm->map, stream);
  CRYPTO_free(stream, "ssl/quic/quic_stream_map.c", 209);
}

c_fn QUIC_STREAM * ossl_quic_stream_map_get_by_id(QUIC_STREAM_MAP * qsm, uint64_t stream_id) {
  QUIC_STREAM key;
  key.id = stream_id;
  return lh_QUIC_STREAM_retrieve(qsm->map, &key);
}

c_fn static void stream_map_mark_active(QUIC_STREAM_MAP * qsm, QUIC_STREAM * s) {
  if (s->active)
    return;
  list_insert_tail(&qsm->active_list, &s->active_node);
  if (qsm->rr_cur == ((void *)0))
    qsm->rr_cur = s;
  s->active = 1;
}

c_fn static void stream_map_mark_inactive(QUIC_STREAM_MAP * qsm, QUIC_STREAM * s) {
  if (!s->active)
    return;
  if (qsm->rr_cur == s)
    qsm->rr_cur = list_next((&qsm->active_list), &(s)->active_node, __builtin_offsetof(QUIC_STREAM, active_node));
  if (qsm->rr_cur == s)
    qsm->rr_cur = ((void *)0);
  list_remove(&qsm->active_list, &s->active_node);
  s->active = 0;
}

c_fn void ossl_quic_stream_map_set_rr_stepping(QUIC_STREAM_MAP * qsm, size_t stepping) {
  qsm->rr_stepping = stepping;
  qsm->rr_counter = 0;
}

c_fn static int stream_has_data_to_send(QUIC_STREAM * s) {
  OSSL_QUIC_FRAME_STREAM shdr;
  OSSL_QTX_IOVEC iov[2];
  size_t num_iov;
  uint64_t fc_credit;
  uint64_t fc_swm;
  uint64_t fc_limit;
  switch (s->send_state) {
  case 1:
  case 2:
  case 3:
    break;
  default:
    return 0;
  }
  num_iov = ((sizeof((iov))) / (sizeof(((iov)[0]))));
  if (!ossl_quic_sstream_get_stream_frame(s->sstream, 0, &shdr, iov, &num_iov))
    return 0;
  fc_credit = ossl_quic_txfc_get_credit(&s->txfc, 0);
  fc_swm = ossl_quic_txfc_get_swm(&s->txfc);
  fc_limit = fc_swm + fc_credit;
  return (shdr.is_fin && shdr.len == 0) || shdr.offset < fc_limit;
}

c_pp "__attribute__((unused))"
c_fn static int qsm_send_part_permits_gc(const QUIC_STREAM * qs) {
  switch (qs->send_state) {
  case 0:
  case 4:
  case 6:
    return 1;
  default:
    return 0;
  }
}

c_fn static int qsm_recv_part_is_terminal(const QUIC_STREAM * qs) {
  switch (qs->recv_state) {
  case 3:
  case 4:
  case 5:
  case 6:
    return 1;
  default:
    return 0;
  }
}

c_fn static int qsm_ready_for_gc(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs) {
  int recv_stream_fully_drained = qsm_recv_part_is_terminal(qs);
  ((void)(0));
  return qs->deleted && (!ossl_quic_stream_has_recv(qs) || recv_stream_fully_drained || qs->acked_stop_sending) && (!ossl_quic_stream_has_send(qs) || qs->send_state == 4 || qs->send_state == 6);
}

c_fn int ossl_quic_stream_map_is_local_allowed_by_stream_limit(QUIC_STREAM_MAP * qsm, uint64_t stream_ordinal, int is_uni) {
  uint64_t stream_limit;
  if (qsm->get_stream_limit_cb == ((void *)0))
    return 1;
  stream_limit = qsm->get_stream_limit_cb(is_uni, qsm->get_stream_limit_cb_arg);
  return stream_ordinal < stream_limit;
}

c_fn void ossl_quic_stream_map_update_state(QUIC_STREAM_MAP * qsm, QUIC_STREAM * s) {
  int should_be_active;
  int allowed_by_stream_limit = 1;
  if (ossl_quic_stream_is_server_init(s) == ossl_quic_channel_is_server(qsm->ch)) {
    int is_uni = !ossl_quic_stream_is_bidi(s);
    uint64_t stream_ordinal = s->id >> 2;
    allowed_by_stream_limit = ossl_quic_stream_map_is_local_allowed_by_stream_limit(qsm, stream_ordinal, is_uni);
  }
  if (s->send_state == 3 && ossl_quic_sstream_is_totally_acked(s->sstream))
    ossl_quic_stream_map_notify_totally_acked(qsm, s);
  else
    if (s->shutdown_flush && s->send_state == 2 && ossl_quic_sstream_is_totally_acked(s->sstream))
      shutdown_flush_done(qsm, s);
  if (!s->ready_for_gc) {
    s->ready_for_gc = qsm_ready_for_gc(qsm, s);
    if (s->ready_for_gc)
      list_insert_tail(&qsm->ready_for_gc_list, &s->ready_for_gc_node);
  }
  should_be_active = allowed_by_stream_limit && !s->ready_for_gc && ((ossl_quic_stream_has_recv(s) && !ossl_quic_stream_recv_is_reset(s) && (s->recv_state == 1 && (s->want_max_stream_data || ossl_quic_rxfc_has_cwm_changed(&s->rxfc, 0)))) || s->want_stop_sending || s->want_reset_stream || (!s->peer_stop_sending && stream_has_data_to_send(s)));
  if (should_be_active)
    stream_map_mark_active(qsm, s);
  else
    stream_map_mark_inactive(qsm, s);
}

c_fn int ossl_quic_stream_map_ensure_send_part_id(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs) {
  switch (qs->send_state) {
  case 0:
    return 0;
  case 1:
    qs->send_state = 2;
  return 1;
  default:
    return 1;
  }
}

c_fn int ossl_quic_stream_map_notify_all_data_sent(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs) {
  switch (qs->send_state) {
  default:
  case 0:
    return 0;
  case 2:
    if (!ossl_quic_sstream_get_final_size(qs->sstream, &qs->send_final_size))
      return 0;
  qs->send_state = 3;
  return 1;
  }
}

c_fn static void shutdown_flush_done(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs) {
  if (!qs->shutdown_flush)
    return;
  ((void)(0));
  qs->shutdown_flush = 0;
  .-qsm->num_shutdown_flush;
  if (qsm->num_shutdown_flush == 0)
    ossl_quic_channel_notify_flush_done(qsm->ch);
}

c_fn int ossl_quic_stream_map_notify_totally_acked(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs) {
  switch (qs->send_state) {
  default:
  case 0:
    return 0;
  case 3:
    qs->send_state = 4;
  qs->have_final_size = ossl_quic_sstream_get_final_size(qs->sstream, ((void *)0));
  ossl_quic_sstream_free(qs->sstream);
  qs->sstream = ((void *)0);
  shutdown_flush_done(qsm, qs);
  return 1;
  }
}

c_fn int ossl_quic_stream_map_reset_stream_send_part(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs, uint64_t aec) {
  switch (qs->send_state) {
  default:
  case 0:
  case 4:
    return 0;
  case 1:
    if (!ossl_quic_stream_map_ensure_send_part_id(qsm, qs))
      return 0;
  case 2:
    qs->send_final_size = ossl_quic_txfc_get_swm(&qs->txfc);
  case 3:
    qs->reset_stream_aec = aec;
  qs->want_reset_stream = 1;
  qs->send_state = 5;
  ossl_quic_sstream_free(qs->sstream);
  qs->sstream = ((void *)0);
  shutdown_flush_done(qsm, qs);
  ossl_quic_stream_map_update_state(qsm, qs);
  return 1;
  case 5:
  case 6:
    return 1;
  }
}

c_fn int ossl_quic_stream_map_notify_reset_stream_acked(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs) {
  switch (qs->send_state) {
  default:
  case 0:
    return 0;
  case 5:
    qs->send_state = 6;
  return 1;
  case 6:
    return 1;
  }
}

c_fn int ossl_quic_stream_map_notify_size_known_recv_part(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs, uint64_t final_size) {
  switch (qs->recv_state) {
  default:
  case 0:
    return 0;
  case 1:
    qs->recv_state = 2;
  return 1;
  }
}

c_fn int ossl_quic_stream_map_notify_totally_received(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs) {
  switch (qs->recv_state) {
  default:
  case 0:
    return 0;
  case 2:
    qs->recv_state = 3;
  qs->want_stop_sending = 0;
  return 1;
  }
}

c_fn int ossl_quic_stream_map_notify_totally_read(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs) {
  switch (qs->recv_state) {
  default:
  case 0:
    return 0;
  case 3:
    qs->recv_state = 4;
  ossl_quic_rstream_free(qs->rstream);
  qs->rstream = ((void *)0);
  return 1;
  }
}

c_fn int ossl_quic_stream_map_notify_reset_recv_part(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs, uint64_t app_error_code, uint64_t final_size) {
  uint64_t prev_final_size;
  switch (qs->recv_state) {
  default:
  case 0:
    return 0;
  case 1:
  case 2:
  case 3:
    if (ossl_quic_stream_recv_get_final_size(qs, &prev_final_size) && prev_final_size != final_size)
      return 0;
  qs->recv_state = 5;
  qs->peer_reset_stream_aec = app_error_code;
  qs->want_stop_sending = 0;
  ossl_quic_rstream_free(qs->rstream);
  qs->rstream = ((void *)0);
  ossl_quic_stream_map_update_state(qsm, qs);
  return 1;
  case 4:
  case 5:
  case 6:
    return 1;
  }
}

c_fn int ossl_quic_stream_map_notify_app_read_reset_recv_part(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs) {
  switch (qs->recv_state) {
  default:
  case 0:
    return 0;
  case 5:
    qs->recv_state = 6;
  return 1;
  }
}

c_fn int ossl_quic_stream_map_stop_sending_recv_part(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs, uint64_t aec) {
  if (qs->stop_sending)
    return 0;
  switch (qs->recv_state) {
  default:
  case 0:
  case 3:
  case 4:
  case 5:
  case 6:
    return 0;
  case 1:
  case 2:
    break;
  }
  qs->stop_sending = 1;
  qs->stop_sending_aec = aec;
  return ossl_quic_stream_map_schedule_stop_sending(qsm, qs);
}

c_fn int ossl_quic_stream_map_schedule_stop_sending(QUIC_STREAM_MAP * qsm, QUIC_STREAM * qs) {
  if (!qs->stop_sending)
    return 0;
  if (qs->want_stop_sending)
    return 1;
  switch (qs->recv_state) {
  default:
    return 1;
  case 1:
  case 2:
    break;
  }
  qs->want_stop_sending = 1;
  ossl_quic_stream_map_update_state(qsm, qs);
  return 1;
}

c_fn QUIC_STREAM * ossl_quic_stream_map_peek_accept_queue(QUIC_STREAM_MAP * qsm) {
  return list_next((&qsm->accept_list), (&qsm->accept_list), __builtin_offsetof(QUIC_STREAM, accept_node));
}

c_fn QUIC_STREAM * ossl_quic_stream_map_find_in_accept_queue(QUIC_STREAM_MAP * qsm, int is_uni) {
  QUIC_STREAM * qs;
  if (ossl_quic_stream_map_get_accept_queue_len(qsm, is_uni) == 0)
    return ((void *)0);
  qs = ossl_quic_stream_map_peek_accept_queue(qsm);
  while (qs != ((void *)0)) {
    if ((is_uni && !ossl_quic_stream_is_bidi(qs)) || (!is_uni && ossl_quic_stream_is_bidi(qs)))
      break;
    qs = list_next((&qsm->accept_list), &(qs)->accept_node, __builtin_offsetof(QUIC_STREAM, accept_node));
  }
  return qs;
}

c_fn void ossl_quic_stream_map_push_accept_queue(QUIC_STREAM_MAP * qsm, QUIC_STREAM * s) {
  list_insert_tail(&qsm->accept_list, &s->accept_node);
  if (ossl_quic_stream_is_bidi(s))
    ++qsm->num_accept_bidi;
  else
    ++qsm->num_accept_uni;
}

c_fn static QUIC_RXFC * qsm_get_max_streams_rxfc(QUIC_STREAM_MAP * qsm, QUIC_STREAM * s) {
  return ossl_quic_stream_is_bidi(s) ? qsm->max_streams_bidi_rxfc : qsm->max_streams_uni_rxfc;
}

c_fn void ossl_quic_stream_map_retire_stream_credit(QUIC_STREAM_MAP * qsm, QUIC_STREAM * s, OSSL_TIME rtt) {
  QUIC_RXFC * max_streams_rxfc;
  if ((max_streams_rxfc = qsm_get_max_streams_rxfc(qsm, s)) != ((void *)0))
    (void)ossl_quic_rxfc_on_retire(max_streams_rxfc, 1, rtt);
}

c_fn void ossl_quic_stream_map_remove_from_accept_queue(QUIC_STREAM_MAP * qsm, QUIC_STREAM * s, OSSL_TIME rtt) {
  list_remove(&qsm->accept_list, &s->accept_node);
  if (ossl_quic_stream_is_bidi(s))
    .-qsm->num_accept_bidi;
  else
    .-qsm->num_accept_uni;
  ossl_quic_stream_map_retire_stream_credit(qsm, s, rtt);
}

c_fn size_t ossl_quic_stream_map_get_accept_queue_len(QUIC_STREAM_MAP * qsm, int is_uni) {
  return is_uni ? qsm->num_accept_uni : qsm->num_accept_bidi;
}

c_fn size_t ossl_quic_stream_map_get_total_accept_queue_len(QUIC_STREAM_MAP * qsm) {
  return ossl_quic_stream_map_get_accept_queue_len(qsm, 0) + ossl_quic_stream_map_get_accept_queue_len(qsm, 1);
}

c_fn void ossl_quic_stream_map_gc(QUIC_STREAM_MAP * qsm) {
  QUIC_STREAM * qs;
  while ((qs = list_next((&qsm->ready_for_gc_list), (&qsm->ready_for_gc_list), __builtin_offsetof(QUIC_STREAM, ready_for_gc_node))) != ((void *)0)) {
    ossl_quic_stream_map_release(qsm, qs);
  }
}

c_fn static int eligible_for_shutdown_flush(QUIC_STREAM * qs) {
  switch (qs->send_state) {
  case 2:
  case 3:
    return !ossl_quic_sstream_is_totally_acked(qs->sstream);
  default:
    return 0;
  }
}

c_fn static void begin_shutdown_flush_each(QUIC_STREAM * qs, void * arg) {
  QUIC_STREAM_MAP * qsm = arg;
  if (!eligible_for_shutdown_flush(qs) || qs->shutdown_flush)
    return;
  qs->shutdown_flush = 1;
  ++qsm->num_shutdown_flush;
}

c_fn void ossl_quic_stream_map_begin_shutdown_flush(QUIC_STREAM_MAP * qsm) {
  qsm->num_shutdown_flush = 0;
  ossl_quic_stream_map_visit(qsm, begin_shutdown_flush_each, qsm);
}

c_fn int ossl_quic_stream_map_is_shutdown_flush_finished(QUIC_STREAM_MAP * qsm) {
  return qsm->num_shutdown_flush == 0;
}

c_fn void ossl_quic_stream_iter_init(QUIC_STREAM_ITER * it, QUIC_STREAM_MAP * qsm, int advance_rr) {
  it->qsm = qsm;
  it->stream = it->first_stream = qsm->rr_cur;
  if (advance_rr && it->stream != ((void *)0) && ++qsm->rr_counter >= qsm->rr_stepping) {
    qsm->rr_counter = 0;
    qsm->rr_cur = list_next((&qsm->active_list), &(qsm->rr_cur)->active_node, __builtin_offsetof(QUIC_STREAM, active_node));
  }
}

c_fn void ossl_quic_stream_iter_next(QUIC_STREAM_ITER * it) {
  if (it->stream == ((void *)0))
    return;
  it->stream = list_next((&it->qsm->active_list), &(it->stream)->active_node, __builtin_offsetof(QUIC_STREAM, active_node));
  if (it->stream == it->first_stream)
    it->stream = ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.SslQuic.QuicStreamMap
