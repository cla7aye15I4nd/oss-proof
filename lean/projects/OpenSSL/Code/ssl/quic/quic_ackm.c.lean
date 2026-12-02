import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.QuicAckm

open C99

c_tu_begin sourceTU "ssl/quic/quic_ackm.c"


c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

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

c_typedef struct {
  uint64_t t;
} OSSL_TIME;

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_add_time(uint64_t a, uint64_t b, int * err) {
  uint64_t r;
  if (!__builtin_add_overflow(a, b, &r))
    return r;
  *err |= 1;
  return a + b;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_sub_time(uint64_t a, uint64_t b, int * err) {
  if (b > a)
    *err |= 1;
  return a - b;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_mul_time(uint64_t a, uint64_t b, int * err) {
  uint64_t r;
  if (!__builtin_mul_overflow(a, b, &r))
    return r;
  *err |= 1;
  return r;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_div_time(uint64_t a, uint64_t b, int * err) {
  if (b != 0)
    return a / b;
  *err |= 1;
  return ((uint64_t)~(uint64_t)0);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_ticks2time(uint64_t ticks) {
  OSSL_TIME r;
  r.t = ticks;
  return r;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_zero(void) {
  return ossl_ticks2time(0);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_infinite(void) {
  return ossl_ticks2time(~(uint64_t)0);
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_time_compare(OSSL_TIME a, OSSL_TIME b) {
  if (a.t > b.t)
    return 1;
  if (a.t < b.t)
    return -1;
  return 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_time_is_zero(OSSL_TIME t) {
  return ossl_time_compare(t, ossl_time_zero()) == 0;
}

c_pp "__attribute__((unused))"
c_fn static inline int ossl_time_is_infinite(OSSL_TIME t) {
  return ossl_time_compare(t, ossl_time_infinite()) == 0;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_add(OSSL_TIME a, OSSL_TIME b) {
  OSSL_TIME r;
  int err = 0;
  r.t = safe_add_time(a.t, b.t, &err);
  return err ? ossl_time_infinite() : r;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_subtract(OSSL_TIME a, OSSL_TIME b) {
  OSSL_TIME r;
  int err = 0;
  r.t = safe_sub_time(a.t, b.t, &err);
  return err ? ossl_time_zero() : r;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_multiply(OSSL_TIME a, uint64_t b) {
  OSSL_TIME r;
  int err = 0;
  r.t = safe_mul_time(a.t, b, &err);
  return err ? ossl_time_infinite() : r;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_divide(OSSL_TIME a, uint64_t b) {
  OSSL_TIME r;
  int err = 0;
  r.t = safe_div_time(a.t, b, &err);
  return err ? ossl_time_zero() : r;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_max(OSSL_TIME a, OSSL_TIME b) {
  return a.t > b.t ? a : b;
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_TIME ossl_time_min(OSSL_TIME a, OSSL_TIME b) {
  return a.t < b.t ? a : b;
}

c_fwd struct ossl_ackm_st;

c_typedef struct ossl_ackm_st OSSL_ACKM;

c_fwd struct ossl_cc_data_st;

c_typedef struct ossl_cc_data_st OSSL_CC_DATA;

c_fwd struct ossl_cc_method_st;

c_typedef struct ossl_cc_method_st OSSL_CC_METHOD;

c_fwd struct ossl_statm_st;

c_typedef struct ossl_statm_st OSSL_STATM;

c_struct ossl_statm_st {
  OSSL_TIME smoothed_rtt;
  OSSL_TIME latest_rtt;
  OSSL_TIME min_rtt;
  OSSL_TIME rtt_variance;
  char have_first_sample;
};

c_struct ossl_rtt_info_st {
  OSSL_TIME smoothed_rtt;
  OSSL_TIME latest_rtt;
  OSSL_TIME rtt_variance;
  OSSL_TIME min_rtt;
};

c_typedef struct ossl_rtt_info_st OSSL_RTT_INFO;

c_proto void ossl_statm_get_rtt_info(OSSL_STATM * statm, OSSL_RTT_INFO * rtt_info);

c_proto void ossl_statm_update_rtt(OSSL_STATM * statm, OSSL_TIME ack_delay, OSSL_TIME override_latest_rtt);

c_struct ossl_cc_ack_info_st {
  OSSL_TIME tx_time;
  size_t tx_size;
};

c_typedef struct ossl_cc_ack_info_st OSSL_CC_ACK_INFO;

c_struct ossl_cc_loss_info_st {
  OSSL_TIME tx_time;
  size_t tx_size;
};

c_typedef struct ossl_cc_loss_info_st OSSL_CC_LOSS_INFO;

c_struct ossl_cc_ecn_info_st {
  OSSL_TIME largest_acked_time;
};

c_typedef struct ossl_cc_ecn_info_st OSSL_CC_ECN_INFO;

c_typedef OSSL_TIME (*c2lean_fp_1)(void *);

c_struct ossl_cc_method_st {
  OSSL_CC_DATA * (*new)(c2lean_fp_1, void *);
  void (*free)(OSSL_CC_DATA *);
  void (*reset)(OSSL_CC_DATA *);
  int (*set_input_params)(OSSL_CC_DATA *, const OSSL_PARAM *);
  int (*bind_diagnostics)(OSSL_CC_DATA *, OSSL_PARAM *);
  int (*unbind_diagnostics)(OSSL_CC_DATA *, OSSL_PARAM *);
  uint64_t (*get_tx_allowance)(OSSL_CC_DATA *);
  OSSL_TIME (*get_wakeup_deadline)(OSSL_CC_DATA *);
  int (*on_data_sent)(OSSL_CC_DATA *, uint64_t);
  int (*on_data_acked)(OSSL_CC_DATA *, const OSSL_CC_ACK_INFO *);
  int (*on_data_lost)(OSSL_CC_DATA *, const OSSL_CC_LOSS_INFO *);
  int (*on_data_lost_finished)(OSSL_CC_DATA *, uint32_t);
  int (*on_data_invalidated)(OSSL_CC_DATA *, uint64_t);
  int (*on_ecn)(OSSL_CC_DATA *, const OSSL_CC_ECN_INFO *);
};

c_enum { QUIC_PN_SPACE_INITIAL = 0, QUIC_PN_SPACE_HANDSHAKE, QUIC_PN_SPACE_APP, QUIC_PN_SPACE_NUM };

c_typedef uint64_t QUIC_PN;

c_pp "__attribute__((unused))"
c_fn static inline QUIC_PN ossl_quic_pn_max(QUIC_PN a, QUIC_PN b) {
  return a > b ? a : b;
}

c_struct ossl_quic_ack_range_st {
  QUIC_PN start;
  QUIC_PN end;
};

c_typedef struct ossl_quic_ack_range_st OSSL_QUIC_ACK_RANGE;

c_struct ossl_quic_frame_ack_st {
  OSSL_QUIC_ACK_RANGE * ack_ranges;
  size_t num_ack_ranges;
  OSSL_TIME delay_time;
  uint64_t ect0;
  uint64_t ect1;
  uint64_t ecnce;
  unsigned int ecn_present : 1;
};

c_typedef struct ossl_quic_frame_ack_st OSSL_QUIC_FRAME_ACK;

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

c_struct ossl_ackm_rx_pkt_st {
  QUIC_PN pkt_num;
  OSSL_TIME time;
  unsigned int pkt_space : 2;
  unsigned int is_ack_eliciting : 1;
  unsigned int ecn : 2;
};

c_typedef struct ossl_ackm_rx_pkt_st OSSL_ACKM_RX_PKT;

c_proto OSSL_TIME ossl_ackm_get_ack_deadline(OSSL_ACKM * ackm, int pkt_space);

c_proto int ossl_ackm_is_rx_pn_processable(OSSL_ACKM * ackm, QUIC_PN pn, int pkt_space);

c_struct ossl_ackm_probe_info_st {
  uint32_t anti_deadlock_initial;
  uint32_t anti_deadlock_handshake;
  uint32_t pto[3];
};

c_typedef struct ossl_ackm_probe_info_st OSSL_ACKM_PROBE_INFO;

c_struct uint_range_st {
  uint64_t start;
  uint64_t end;
};

c_typedef struct uint_range_st UINT_RANGE;

c_fwd struct uint_set_item_st;

c_typedef struct uint_set_item_st UINT_SET_ITEM;

c_struct uint_set_item_st {
  struct {
    UINT_SET_ITEM * next;
    UINT_SET_ITEM * prev;
  } ossl_list_uint_set;
  UINT_RANGE range;
};

c_fwd struct ossl_list_st_uint_set;

c_typedef struct ossl_list_st_uint_set OSSL_LIST_uint_set;

c_struct ossl_list_st_uint_set {
  UINT_SET_ITEM * alpha;
  UINT_SET_ITEM * omega;
  size_t num_elems;
};

c_pp "__attribute__((unused))"
c_fn static inline int ossl_list_uint_set_is_empty(const OSSL_LIST_uint_set * list) {
  return list->num_elems == 0;
}

c_pp "__attribute__((unused))"
c_fn static inline size_t ossl_list_uint_set_num(const OSSL_LIST_uint_set * list) {
  return list->num_elems;
}

c_pp "__attribute__((unused))"
c_fn static inline UINT_SET_ITEM * ossl_list_uint_set_head(const OSSL_LIST_uint_set * list) {
  ((void)(0));
  return list->alpha;
}

c_pp "__attribute__((unused))"
c_fn static inline UINT_SET_ITEM * ossl_list_uint_set_tail(const OSSL_LIST_uint_set * list) {
  ((void)(0));
  return list->omega;
}

c_pp "__attribute__((unused))"
c_fn static inline UINT_SET_ITEM * ossl_list_uint_set_prev(const UINT_SET_ITEM * elem) {
  ((void)(0));
  return elem->ossl_list_uint_set.prev;
}

c_typedef OSSL_LIST_uint_set UINT_SET;

c_proto void ossl_uint_set_init(UINT_SET * s);

c_proto void ossl_uint_set_destroy(UINT_SET * s);

c_proto int ossl_uint_set_insert(UINT_SET * s, const UINT_RANGE * range);

c_proto int ossl_uint_set_remove(UINT_SET * s, const UINT_RANGE * range);

c_proto int ossl_uint_set_query(const UINT_SET * s, uint64_t v);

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

c_fwd struct lhash_st_OSSL_ACKM_TX_PKT;

c_struct tx_pkt_history_st {
  OSSL_LIST_tx_history packets;
  struct lhash_st_OSSL_ACKM_TX_PKT * map;
  uint64_t watermark;
  uint64_t highest_sent;
};

c_fwd union lh_OSSL_ACKM_TX_PKT_dummy;

c_union lh_OSSL_ACKM_TX_PKT_dummy {
  void * d1;
  unsigned long d2;
  int d3;
};

c_struct lhash_st_OSSL_ACKM_TX_PKT {
  union lh_OSSL_ACKM_TX_PKT_dummy dummy;
};

c_fn static unsigned long lh_OSSL_ACKM_TX_PKT_hfn_thunk(const void * data, OPENSSL_LH_HASHFUNC hfn) {
  unsigned long (*hfn_conv)(const OSSL_ACKM_TX_PKT *) = (unsigned long (*)(const OSSL_ACKM_TX_PKT *))hfn;
  return hfn_conv((const OSSL_ACKM_TX_PKT *)data);
}

c_fn static int lh_OSSL_ACKM_TX_PKT_cfn_thunk(const void * da, const void * db, OPENSSL_LH_COMPFUNC cfn) {
  int (*cfn_conv)(const OSSL_ACKM_TX_PKT *, const OSSL_ACKM_TX_PKT *) = (int (*)(const OSSL_ACKM_TX_PKT *, const OSSL_ACKM_TX_PKT *))cfn;
  return cfn_conv((const OSSL_ACKM_TX_PKT *)da, (const OSSL_ACKM_TX_PKT *)db);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_OSSL_ACKM_TX_PKT_free(struct lhash_st_OSSL_ACKM_TX_PKT * lh) {
  OPENSSL_LH_free((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_OSSL_ACKM_TX_PKT_flush(struct lhash_st_OSSL_ACKM_TX_PKT * lh) {
  OPENSSL_LH_flush((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_ACKM_TX_PKT * lh_OSSL_ACKM_TX_PKT_insert(struct lhash_st_OSSL_ACKM_TX_PKT * lh, OSSL_ACKM_TX_PKT * d) {
  return (OSSL_ACKM_TX_PKT *)OPENSSL_LH_insert((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_ACKM_TX_PKT * lh_OSSL_ACKM_TX_PKT_delete(struct lhash_st_OSSL_ACKM_TX_PKT * lh, const OSSL_ACKM_TX_PKT * d) {
  return (OSSL_ACKM_TX_PKT *)OPENSSL_LH_delete((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_ACKM_TX_PKT * lh_OSSL_ACKM_TX_PKT_retrieve(struct lhash_st_OSSL_ACKM_TX_PKT * lh, const OSSL_ACKM_TX_PKT * d) {
  return (OSSL_ACKM_TX_PKT *)OPENSSL_LH_retrieve((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline int lh_OSSL_ACKM_TX_PKT_error(struct lhash_st_OSSL_ACKM_TX_PKT * lh) {
  return OPENSSL_LH_error((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned long lh_OSSL_ACKM_TX_PKT_num_items(struct lhash_st_OSSL_ACKM_TX_PKT * lh) {
  return OPENSSL_LH_num_items((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline unsigned long lh_OSSL_ACKM_TX_PKT_get_down_load(struct lhash_st_OSSL_ACKM_TX_PKT * lh) {
  return OPENSSL_LH_get_down_load((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_OSSL_ACKM_TX_PKT_set_down_load(struct lhash_st_OSSL_ACKM_TX_PKT * lh, unsigned long dl) {
  OPENSSL_LH_set_down_load((OPENSSL_LHASH *)lh, dl);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_OSSL_ACKM_TX_PKT_doall_thunk(void * node, OPENSSL_LH_DOALL_FUNC doall) {
  void (*doall_conv)(OSSL_ACKM_TX_PKT *) = (void (*)(OSSL_ACKM_TX_PKT *))doall;
  doall_conv((OSSL_ACKM_TX_PKT *)node);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_OSSL_ACKM_TX_PKT_doall_arg_thunk(void * node, void * arg, OPENSSL_LH_DOALL_FUNCARG doall) {
  void (*doall_conv)(OSSL_ACKM_TX_PKT *, void *) = (void (*)(OSSL_ACKM_TX_PKT *, void *))doall;
  doall_conv((OSSL_ACKM_TX_PKT *)node, arg);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_OSSL_ACKM_TX_PKT_doall(struct lhash_st_OSSL_ACKM_TX_PKT * lh, void (*doall)(OSSL_ACKM_TX_PKT *)) {
  OPENSSL_LH_doall((OPENSSL_LHASH *)lh, (OPENSSL_LH_DOALL_FUNC)doall);
}

c_pp "__attribute__((unused))"
c_fn static inline struct lhash_st_OSSL_ACKM_TX_PKT * lh_OSSL_ACKM_TX_PKT_new(unsigned long (*hfn)(const OSSL_ACKM_TX_PKT *), int (*cfn)(const OSSL_ACKM_TX_PKT *, const OSSL_ACKM_TX_PKT *)) {
  return (struct lhash_st_OSSL_ACKM_TX_PKT *)OPENSSL_LH_set_thunks(OPENSSL_LH_new((OPENSSL_LH_HASHFUNC)hfn, (OPENSSL_LH_COMPFUNC)cfn), lh_OSSL_ACKM_TX_PKT_hfn_thunk, lh_OSSL_ACKM_TX_PKT_cfn_thunk, lh_OSSL_ACKM_TX_PKT_doall_thunk, lh_OSSL_ACKM_TX_PKT_doall_arg_thunk);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_OSSL_ACKM_TX_PKT_doall_arg(struct lhash_st_OSSL_ACKM_TX_PKT * lh, void (*doallarg)(OSSL_ACKM_TX_PKT *, void *), void * arg) {
  OPENSSL_LH_doall_arg((OPENSSL_LHASH *)lh, (OPENSSL_LH_DOALL_FUNCARG)doallarg, arg);
}

c_fwd struct lhash_st_OSSL_ACKM_TX_PKT;

c_fn static unsigned long tx_pkt_info_hash(const OSSL_ACKM_TX_PKT * pkt) {
  return (unsigned long)pkt->pkt_num;
}

c_fn static int tx_pkt_info_compare(const OSSL_ACKM_TX_PKT * a, const OSSL_ACKM_TX_PKT * b) {
  if (a->pkt_num < b->pkt_num)
    return -1;
  if (a->pkt_num > b->pkt_num)
    return 1;
  return 0;
}

c_fn static int tx_pkt_history_init(struct tx_pkt_history_st * h) {
  ossl_list_tx_history_init(&h->packets);
  h->watermark = 0;
  h->highest_sent = 0;
  h->map = lh_OSSL_ACKM_TX_PKT_new(tx_pkt_info_hash, tx_pkt_info_compare);
  if (h->map == ((void *)0))
    return 0;
  return 1;
}

c_fn static void tx_pkt_history_destroy(struct tx_pkt_history_st * h) {
  lh_OSSL_ACKM_TX_PKT_free(h->map);
  h->map = ((void *)0);
  ossl_list_tx_history_init(&h->packets);
}

c_fn static int tx_pkt_history_add_actual(struct tx_pkt_history_st * h, OSSL_ACKM_TX_PKT * pkt) {
  OSSL_ACKM_TX_PKT * existing;
  existing = lh_OSSL_ACKM_TX_PKT_retrieve(h->map, pkt);
  if (!__builtin_expect(!!((existing == ((void *)0)) != 0), 1))
    return 0;
  if (!__builtin_expect(!!((ossl_list_tx_history_next(pkt) == ((void *)0) && ossl_list_tx_history_prev(pkt) == ((void *)0)) != 0), 1))
    return 0;
  lh_OSSL_ACKM_TX_PKT_insert(h->map, pkt);
  if (lh_OSSL_ACKM_TX_PKT_error(h->map))
    return 0;
  ossl_list_tx_history_insert_tail(&h->packets, pkt);
  return 1;
}

c_fn static int tx_pkt_history_add(struct tx_pkt_history_st * h, OSSL_ACKM_TX_PKT * pkt) {
  if (!__builtin_expect(!!((pkt->pkt_num >= h->watermark) != 0), 1))
    return 0;
  if (tx_pkt_history_add_actual(h, pkt) < 1)
    return 0;
  h->watermark = pkt->pkt_num + 1;
  h->highest_sent = pkt->pkt_num;
  return 1;
}

c_fn static OSSL_ACKM_TX_PKT * tx_pkt_history_by_pkt_num(struct tx_pkt_history_st * h, uint64_t pkt_num) {
  OSSL_ACKM_TX_PKT key;
  key.pkt_num = pkt_num;
  return lh_OSSL_ACKM_TX_PKT_retrieve(h->map, &key);
}

c_fn static int tx_pkt_history_remove(struct tx_pkt_history_st * h, uint64_t pkt_num) {
  OSSL_ACKM_TX_PKT key;
  OSSL_ACKM_TX_PKT * pkt;
  key.pkt_num = pkt_num;
  pkt = tx_pkt_history_by_pkt_num(h, pkt_num);
  if (pkt == ((void *)0))
    return 0;
  ossl_list_tx_history_remove(&h->packets, pkt);
  lh_OSSL_ACKM_TX_PKT_delete(h->map, &key);
  return 1;
}

c_struct rx_pkt_history_st {
  UINT_SET set;
  QUIC_PN watermark;
};

c_proto static int rx_pkt_history_bump_watermark(struct rx_pkt_history_st * h, QUIC_PN watermark);

c_fn static void rx_pkt_history_init(struct rx_pkt_history_st * h) {
  ossl_uint_set_init(&h->set);
  h->watermark = 0;
}

c_fn static void rx_pkt_history_destroy(struct rx_pkt_history_st * h) {
  ossl_uint_set_destroy(&h->set);
}

c_fn static void rx_pkt_history_trim_range_count(struct rx_pkt_history_st * h) {
  QUIC_PN highest = (18446744073709551615UL);
  while (ossl_list_uint_set_num(&h->set) > 32) {
    UINT_RANGE r = ossl_list_uint_set_head(&h->set)->range;
    highest = (highest == (18446744073709551615UL)) ? r.end : ossl_quic_pn_max(highest, r.end);
    ossl_uint_set_remove(&h->set, &r);
  }
  if (highest != (18446744073709551615UL))
    rx_pkt_history_bump_watermark(h, highest + 1);
}

c_fn static int rx_pkt_history_add_pn(struct rx_pkt_history_st * h, QUIC_PN pn) {
  UINT_RANGE r;
  r.start = pn;
  r.end = pn;
  if (pn < h->watermark)
    return 1;
  if (ossl_uint_set_insert(&h->set, &r) != 1)
    return 0;
  rx_pkt_history_trim_range_count(h);
  return 1;
}

c_fn static int rx_pkt_history_bump_watermark(struct rx_pkt_history_st * h, QUIC_PN watermark) {
  UINT_RANGE r;
  if (watermark <= h->watermark)
    return 1;
  r.start = 0;
  r.end = watermark - 1;
  if (ossl_uint_set_remove(&h->set, &r) != 1)
    return 0;
  h->watermark = watermark;
  return 1;
}

c_struct ossl_ackm_st {
  struct tx_pkt_history_st tx_history[3];
  struct rx_pkt_history_st rx_history[3];
  OSSL_TIME (*now)(void *);
  void * now_arg;
  OSSL_STATM * statm;
  const OSSL_CC_METHOD * cc_method;
  OSSL_CC_DATA * cc_data;
  uint32_t pto_count;
  QUIC_PN largest_acked_pkt[3];
  OSSL_TIME time_of_last_ack_eliciting_pkt[3];
  OSSL_TIME loss_time[3];
  OSSL_TIME loss_detection_deadline;
  QUIC_PN lowest_unacked_pkt[3];
  OSSL_TIME first_rtt_sample;
  uint64_t bytes_in_flight;
  uint64_t ack_eliciting_bytes_in_flight[3];
  uint64_t peer_ecnce[3];
  char handshake_confirmed;
  char is_server;
  char peer_completed_addr_validation;
  char discarded[3];
  char rx_ack_desired[3];
  char rx_ack_generated[3];
  OSSL_ACKM_PROBE_INFO pending_probe;
  OSSL_QUIC_FRAME_ACK ack[3];
  OSSL_QUIC_ACK_RANGE ack_ranges[3][32];
  QUIC_PN rx_largest_pn[3];
  OSSL_TIME rx_largest_time[3];
  uint64_t rx_ect0[3];
  uint64_t rx_ect1[3];
  uint64_t rx_ecnce[3];
  uint32_t rx_ack_eliciting_pkts_since_last_ack[3];
  OSSL_TIME rx_ack_flush_deadline[3];
  OSSL_TIME rx_max_ack_delay;
  OSSL_TIME tx_max_ack_delay;
  void (*loss_detection_deadline_cb)(OSSL_TIME, void *);
  void * loss_detection_deadline_cb_arg;
  void (*ack_deadline_cb)(OSSL_TIME, int, void *);
  void * ack_deadline_cb_arg;
};

c_fn static inline uint32_t min_u32(uint32_t x, uint32_t y) {
  return x < y ? x : y;
}

c_fn static struct tx_pkt_history_st * get_tx_history(OSSL_ACKM * ackm, int pkt_space) {
  ((void)(0));
  return &ackm->tx_history[pkt_space];
}

c_fn static struct rx_pkt_history_st * get_rx_history(OSSL_ACKM * ackm, int pkt_space) {
  ((void)(0));
  return &ackm->rx_history[pkt_space];
}

c_fn static int ack_includes_ack_eliciting(OSSL_ACKM_TX_PKT * pkt) {
  for (; pkt != ((void *)0); pkt = pkt->anext)
    if (pkt->is_ack_eliciting)
      return 1;
  return 0;
}

c_fn static uint64_t ackm_ack_eliciting_bytes_in_flight(OSSL_ACKM * ackm) {
  int i;
  uint64_t total = 0;
  for (i = 0; i < QUIC_PN_SPACE_NUM; ++i)
    total += ackm->ack_eliciting_bytes_in_flight[i];
  return total;
}

c_fn static int range_contains(const OSSL_QUIC_ACK_RANGE * range, QUIC_PN pn) {
  return pn >= range->start && pn <= range->end;
}

c_fn static OSSL_ACKM_TX_PKT * ackm_detect_and_remove_newly_acked_pkts(OSSL_ACKM * ackm, const OSSL_QUIC_FRAME_ACK * ack, int pkt_space) {
  OSSL_ACKM_TX_PKT * acked_pkts = ((void *)0);
  OSSL_ACKM_TX_PKT * * fixup = &acked_pkts;
  OSSL_ACKM_TX_PKT * pkt;
  OSSL_ACKM_TX_PKT * pprev;
  struct tx_pkt_history_st * h;
  size_t ridx = 0;
  ((void)(0));
  h = get_tx_history(ackm, pkt_space);
  pkt = tx_pkt_history_by_pkt_num(h, ack->ack_ranges[0].end);
  if (pkt == ((void *)0))
    pkt = ossl_list_tx_history_tail(&h->packets);
  for (; pkt != ((void *)0); pkt = pprev) {
    pprev = ossl_list_tx_history_prev(pkt);
    for (; ; ++ridx) {
      if (ridx >= ack->num_ack_ranges) {
        goto stop;
      }
      if (range_contains(&ack->ack_ranges[ridx], pkt->pkt_num)) {
        tx_pkt_history_remove(h, pkt->pkt_num);
        *fixup = pkt;
        fixup = &pkt->anext;
        *fixup = ((void *)0);
        break;
      } else
        if (pkt->pkt_num > ack->ack_ranges[ridx].end) {
          break;
        } else {
          ((void)(0));
          continue;
        }
    }
  }
  stop:
  return acked_pkts;
}

c_fn static OSSL_ACKM_TX_PKT * ackm_detect_and_remove_lost_pkts(OSSL_ACKM * ackm, int pkt_space) {
  OSSL_ACKM_TX_PKT * lost_pkts = ((void *)0);
  OSSL_ACKM_TX_PKT * * fixup = &lost_pkts;
  OSSL_ACKM_TX_PKT * pkt;
  OSSL_ACKM_TX_PKT * pnext;
  OSSL_TIME loss_delay;
  OSSL_TIME lost_send_time;
  OSSL_TIME now;
  OSSL_RTT_INFO rtt;
  struct tx_pkt_history_st * h;
  ((void)(0));
  ossl_statm_get_rtt_info(ackm->statm, &rtt);
  ackm->loss_time[pkt_space] = ossl_time_zero();
  loss_delay = ossl_time_multiply(ossl_time_max(rtt.latest_rtt, rtt.smoothed_rtt), 9);
  loss_delay = ossl_time_divide(loss_delay, 8);
  loss_delay = ossl_time_max(loss_delay, ossl_ticks2time((1 * (((uint64_t)1000000000) / 1000))));
  now = ackm->now(ackm->now_arg);
  lost_send_time = ossl_time_subtract(now, loss_delay);
  h = get_tx_history(ackm, pkt_space);
  pkt = ossl_list_tx_history_head(&h->packets);
  for (; pkt != ((void *)0); pkt = pnext) {
    ((void)(0));
    pnext = ossl_list_tx_history_next(pkt);
    if (pkt->pkt_num > ackm->largest_acked_pkt[pkt_space])
      continue;
    if (ossl_time_compare(pkt->time, lost_send_time) <= 0 || ackm->largest_acked_pkt[pkt_space] >= pkt->pkt_num + 3) {
      tx_pkt_history_remove(h, pkt->pkt_num);
      *fixup = pkt;
      fixup = &pkt->lnext;
      *fixup = ((void *)0);
    } else {
      if (ossl_time_is_zero(ackm->loss_time[pkt_space]))
        ackm->loss_time[pkt_space] = ossl_time_add(pkt->time, loss_delay);
      else
        ackm->loss_time[pkt_space] = ossl_time_min(ackm->loss_time[pkt_space], ossl_time_add(pkt->time, loss_delay));
    }
  }
  return lost_pkts;
}

c_fn static OSSL_TIME ackm_get_loss_time_and_space(OSSL_ACKM * ackm, int * pspace) {
  OSSL_TIME time = ackm->loss_time[QUIC_PN_SPACE_INITIAL];
  int i;
  int space = QUIC_PN_SPACE_INITIAL;
  for (i = space + 1; i < QUIC_PN_SPACE_NUM; ++i)
    if (ossl_time_is_zero(time) || ossl_time_compare(ackm->loss_time[i], time) == -1) {
      time = ackm->loss_time[i];
      space = i;
    }
  *pspace = space;
  return time;
}

c_fn static OSSL_TIME ackm_get_pto_time_and_space(OSSL_ACKM * ackm, int * space) {
  OSSL_RTT_INFO rtt;
  OSSL_TIME duration;
  OSSL_TIME pto_timeout = ossl_time_infinite();
  OSSL_TIME t;
  int pto_space = QUIC_PN_SPACE_INITIAL;
  int i;
  ossl_statm_get_rtt_info(ackm->statm, &rtt);
  duration = ossl_time_add(rtt.smoothed_rtt, ossl_time_max(ossl_time_multiply(rtt.rtt_variance, 4), ossl_ticks2time((1 * (((uint64_t)1000000000) / 1000)))));
  duration = ossl_time_multiply(duration, (uint64_t)1 << min_u32(ackm->pto_count, 16));
  if (ackm_ack_eliciting_bytes_in_flight(ackm) == 0) {
    ((void)(0));
    *space = ackm->discarded[QUIC_PN_SPACE_INITIAL] ? QUIC_PN_SPACE_HANDSHAKE : QUIC_PN_SPACE_INITIAL;
    return ossl_time_add(ackm->now(ackm->now_arg), duration);
  }
  for (i = QUIC_PN_SPACE_INITIAL; i < QUIC_PN_SPACE_NUM; ++i) {
    if (ackm->ack_eliciting_bytes_in_flight[i] == 0 && (ackm->handshake_confirmed == 1 || ackm->is_server == 1))
      continue;
    if (i == QUIC_PN_SPACE_APP) {
      if (!ackm->handshake_confirmed)
        break;
      if (!ossl_time_is_infinite(ackm->rx_max_ack_delay)) {
        uint64_t factor = (uint64_t)1 << min_u32(ackm->pto_count, 16);
        duration = ossl_time_add(duration, ossl_time_multiply(ackm->rx_max_ack_delay, factor));
      }
    }
    if (!ossl_time_is_zero(ackm->time_of_last_ack_eliciting_pkt[i])) {
      t = ossl_time_add(ackm->time_of_last_ack_eliciting_pkt[i], duration);
      if (ossl_time_compare(t, pto_timeout) < 0) {
        pto_timeout = t;
        pto_space = i;
      }
    }
  }
  *space = pto_space;
  return pto_timeout;
}

c_fn static void ackm_set_loss_detection_timer_actual(OSSL_ACKM * ackm, OSSL_TIME deadline) {
  ackm->loss_detection_deadline = deadline;
  if (ackm->loss_detection_deadline_cb != ((void *)0))
    ackm->loss_detection_deadline_cb(deadline, ackm->loss_detection_deadline_cb_arg);
}

c_fn static int ackm_set_loss_detection_timer(OSSL_ACKM * ackm) {
  int space;
  OSSL_TIME earliest_loss_time;
  OSSL_TIME timeout;
  earliest_loss_time = ackm_get_loss_time_and_space(ackm, &space);
  if (!ossl_time_is_zero(earliest_loss_time)) {
    ackm_set_loss_detection_timer_actual(ackm, earliest_loss_time);
    return 1;
  }
  if (ackm_ack_eliciting_bytes_in_flight(ackm) == 0 && ackm->peer_completed_addr_validation) {
    ackm_set_loss_detection_timer_actual(ackm, ossl_time_zero());
    return 1;
  }
  timeout = ackm_get_pto_time_and_space(ackm, &space);
  ackm_set_loss_detection_timer_actual(ackm, timeout);
  return 1;
}

c_fn static int ackm_in_persistent_congestion(OSSL_ACKM * ackm, const OSSL_ACKM_TX_PKT * lpkt) {
  return 0;
}

c_fn static void ackm_on_pkts_lost(OSSL_ACKM * ackm, int pkt_space, const OSSL_ACKM_TX_PKT * lpkt, int pseudo) {
  const OSSL_ACKM_TX_PKT * p;
  const OSSL_ACKM_TX_PKT * pnext;
  OSSL_RTT_INFO rtt;
  QUIC_PN largest_pn_lost = 0;
  OSSL_CC_LOSS_INFO loss_info = { { 0 } };
  uint32_t flags = 0;
  for (p = lpkt; p != ((void *)0); p = pnext) {
    pnext = p->lnext;
    if (p->is_inflight) {
      ackm->bytes_in_flight -= p->num_bytes;
      if (p->is_ack_eliciting)
        ackm->ack_eliciting_bytes_in_flight[p->pkt_space] -= p->num_bytes;
      if (p->pkt_num > largest_pn_lost)
        largest_pn_lost = p->pkt_num;
      if (!pseudo) {
        loss_info.tx_time = p->time;
        loss_info.tx_size = p->num_bytes;
        ackm->cc_method->on_data_lost(ackm->cc_data, &loss_info);
      } else {
        ackm->cc_method->on_data_invalidated(ackm->cc_data, p->num_bytes);
      }
    }
    p->on_lost(p->cb_arg);
  }
  ossl_statm_get_rtt_info(ackm->statm, &rtt);
  if (!ossl_time_is_zero(ackm->first_rtt_sample) && ackm_in_persistent_congestion(ackm, lpkt))
    flags |= (1U << 0);
  ackm->cc_method->on_data_lost_finished(ackm->cc_data, flags);
}

c_fn static void ackm_on_pkts_acked(OSSL_ACKM * ackm, const OSSL_ACKM_TX_PKT * apkt) {
  const OSSL_ACKM_TX_PKT * anext;
  QUIC_PN last_pn_acked = 0;
  OSSL_CC_ACK_INFO ainfo = { { 0 } };
  unsigned int is_inflight;
  for (; apkt != ((void *)0); apkt = anext) {
    if (apkt->is_inflight) {
      ackm->bytes_in_flight -= apkt->num_bytes;
      if (apkt->is_ack_eliciting)
        ackm->ack_eliciting_bytes_in_flight[apkt->pkt_space] -= apkt->num_bytes;
      if (apkt->pkt_num > last_pn_acked)
        last_pn_acked = apkt->pkt_num;
      if (apkt->largest_acked != (18446744073709551615UL))
        rx_pkt_history_bump_watermark(get_rx_history(ackm, apkt->pkt_space), apkt->largest_acked + 1);
    }
    ainfo.tx_time = apkt->time;
    ainfo.tx_size = apkt->num_bytes;
    is_inflight = apkt->is_inflight;
    anext = apkt->anext;
    apkt->on_acked(apkt->cb_arg);
    if (is_inflight)
      ackm->cc_method->on_data_acked(ackm->cc_data, &ainfo);
  }
}

c_fn OSSL_ACKM * ossl_ackm_new(OSSL_TIME (*now)(void *), void * now_arg, OSSL_STATM * statm, const OSSL_CC_METHOD * cc_method, OSSL_CC_DATA * cc_data, int is_server) {
  OSSL_ACKM * ackm;
  int i;
  ackm = CRYPTO_zalloc((sizeof(OSSL_ACKM)), "ssl/quic/quic_ackm.c", 1057);
  if (ackm == ((void *)0))
    return ((void *)0);
  for (i = 0; i < (int)((sizeof((ackm->tx_history))) / (sizeof(((ackm->tx_history)[0])))); ++i) {
    ackm->largest_acked_pkt[i] = (18446744073709551615UL);
    ackm->rx_ack_flush_deadline[i] = ossl_time_infinite();
    if (tx_pkt_history_init(&ackm->tx_history[i]) < 1)
      goto err;
  }
  for (i = 0; i < (int)((sizeof((ackm->rx_history))) / (sizeof(((ackm->rx_history)[0])))); ++i)
    rx_pkt_history_init(&ackm->rx_history[i]);
  ackm->now = now;
  ackm->now_arg = now_arg;
  ackm->statm = statm;
  ackm->cc_method = cc_method;
  ackm->cc_data = cc_data;
  ackm->is_server = (char)is_server;
  ackm->rx_max_ack_delay = ossl_ticks2time((25) * (((uint64_t)1000000000) / 1000));
  ackm->tx_max_ack_delay = ossl_ticks2time((25) * (((uint64_t)1000000000) / 1000));
  return ackm;
  err:
  while (.-i >= 0)
    tx_pkt_history_destroy(&ackm->tx_history[i]);
  CRYPTO_free(ackm, "ssl/quic/quic_ackm.c", 1087);
  return ((void *)0);
}

c_fn void ossl_ackm_free(OSSL_ACKM * ackm) {
  size_t i;
  if (ackm == ((void *)0))
    return;
  for (i = 0; i < ((sizeof((ackm->tx_history))) / (sizeof(((ackm->tx_history)[0])))); ++i)
    if (!ackm->discarded[i]) {
      tx_pkt_history_destroy(&ackm->tx_history[i]);
      rx_pkt_history_destroy(&ackm->rx_history[i]);
    }
  CRYPTO_free(ackm, "ssl/quic/quic_ackm.c", 1104);
}

c_fn int ossl_ackm_on_tx_packet(OSSL_ACKM * ackm, OSSL_ACKM_TX_PKT * pkt) {
  struct tx_pkt_history_st * h = get_tx_history(ackm, pkt->pkt_space);
  if (ossl_time_is_zero(pkt->time) || ossl_time_compare(ackm->time_of_last_ack_eliciting_pkt[pkt->pkt_space], pkt->time) > 0)
    return 0;
  if (pkt->num_bytes == 0)
    return 0;
  if (!pkt->is_inflight && pkt->is_ack_eliciting)
    return 0;
  if (tx_pkt_history_add(h, pkt) == 0)
    return 0;
  if (pkt->is_inflight) {
    if (pkt->is_ack_eliciting) {
      ackm->time_of_last_ack_eliciting_pkt[pkt->pkt_space] = pkt->time;
      ackm->ack_eliciting_bytes_in_flight[pkt->pkt_space] += pkt->num_bytes;
    }
    ackm->bytes_in_flight += pkt->num_bytes;
    ackm_set_loss_detection_timer(ackm);
    ackm->cc_method->on_data_sent(ackm->cc_data, pkt->num_bytes);
  }
  return 1;
}

c_fn int ossl_ackm_on_tx_ack_only_packet(OSSL_ACKM * ackm, OSSL_ACKM_TX_PKT * pkt) {
  struct tx_pkt_history_st * h;
  unsigned int pkt_space;
  if (pkt == ((void *)0) || pkt->pkt_space >= QUIC_PN_SPACE_NUM)
    return 0;
  if (pkt->is_inflight || pkt->is_ack_eliciting)
    return 0;
  pkt_space = pkt->pkt_space;
  h = get_tx_history(ackm, pkt_space);
  h->highest_sent = pkt->pkt_num;
  return 1;
}

c_fn int ossl_ackm_on_rx_datagram(OSSL_ACKM * ackm, size_t num_bytes) {
  return 1;
}

c_fn static void ackm_process_ecn(OSSL_ACKM * ackm, const OSSL_QUIC_FRAME_ACK * ack, int pkt_space) {
  struct tx_pkt_history_st * h;
  OSSL_ACKM_TX_PKT * pkt;
  OSSL_CC_ECN_INFO ecn_info = { { 0 } };
  if (ack->ecnce > ackm->peer_ecnce[pkt_space]) {
    ackm->peer_ecnce[pkt_space] = ack->ecnce;
    h = get_tx_history(ackm, pkt_space);
    pkt = tx_pkt_history_by_pkt_num(h, ack->ack_ranges[0].end);
    if (pkt == ((void *)0))
      return;
    ecn_info.largest_acked_time = pkt->time;
    ackm->cc_method->on_ecn(ackm->cc_data, &ecn_info);
  }
}

c_fn int ossl_ackm_on_rx_ack_frame(OSSL_ACKM * ackm, const OSSL_QUIC_FRAME_ACK * ack, int pkt_space, OSSL_TIME rx_time) {
  OSSL_ACKM_TX_PKT * na_pkts;
  OSSL_ACKM_TX_PKT * lost_pkts;
  struct tx_pkt_history_st * h = get_tx_history(ackm, pkt_space);
  int must_set_timer = 0;
  if (ack->ack_ranges[0].end > h->highest_sent)
    return 0;
  if (ackm->largest_acked_pkt[pkt_space] == (18446744073709551615UL))
    ackm->largest_acked_pkt[pkt_space] = ack->ack_ranges[0].end;
  else
    ackm->largest_acked_pkt[pkt_space] = ossl_quic_pn_max(ackm->largest_acked_pkt[pkt_space], ack->ack_ranges[0].end);
  if (!ackm->peer_completed_addr_validation && pkt_space == QUIC_PN_SPACE_HANDSHAKE) {
    ackm->peer_completed_addr_validation = 1;
    must_set_timer = 1;
  }
  na_pkts = ackm_detect_and_remove_newly_acked_pkts(ackm, ack, pkt_space);
  if (na_pkts == ((void *)0)) {
    if (must_set_timer)
      ackm_set_loss_detection_timer(ackm);
    return 1;
  }
  if (na_pkts->pkt_num == ack->ack_ranges[0].end && ack_includes_ack_eliciting(na_pkts)) {
    OSSL_TIME now = ackm->now(ackm->now_arg);
    OSSL_TIME ack_delay;
    if (ossl_time_is_zero(ackm->first_rtt_sample))
      ackm->first_rtt_sample = now;
    ack_delay = ack->delay_time;
    if (ackm->handshake_confirmed)
      ack_delay = ossl_time_min(ack_delay, ackm->rx_max_ack_delay);
    ossl_statm_update_rtt(ackm->statm, ack_delay, ossl_time_subtract(now, na_pkts->time));
  }
  if (ack->ecn_present)
    ackm_process_ecn(ackm, ack, pkt_space);
  lost_pkts = ackm_detect_and_remove_lost_pkts(ackm, pkt_space);
  if (lost_pkts != ((void *)0))
    ackm_on_pkts_lost(ackm, pkt_space, lost_pkts, 0);
  ackm_on_pkts_acked(ackm, na_pkts);
  if (ackm->peer_completed_addr_validation)
    ackm->pto_count = 0;
  ackm_set_loss_detection_timer(ackm);
  return 1;
}

c_fn int ossl_ackm_on_pkt_space_discarded(OSSL_ACKM * ackm, int pkt_space) {
  OSSL_ACKM_TX_PKT * pkt;
  OSSL_ACKM_TX_PKT * pnext;
  uint64_t num_bytes_invalidated = 0;
  if (ackm->discarded[pkt_space])
    return 0;
  if (pkt_space == QUIC_PN_SPACE_HANDSHAKE)
    ackm->peer_completed_addr_validation = 1;
  for (pkt = ossl_list_tx_history_head(&get_tx_history(ackm, pkt_space)->packets); pkt != ((void *)0); pkt = pnext) {
    pnext = ossl_list_tx_history_next(pkt);
    if (pkt->is_inflight) {
      ackm->bytes_in_flight -= pkt->num_bytes;
      num_bytes_invalidated += pkt->num_bytes;
    }
    pkt->on_discarded(pkt->cb_arg);
  }
  tx_pkt_history_destroy(&ackm->tx_history[pkt_space]);
  rx_pkt_history_destroy(&ackm->rx_history[pkt_space]);
  if (num_bytes_invalidated > 0)
    ackm->cc_method->on_data_invalidated(ackm->cc_data, num_bytes_invalidated);
  ackm->time_of_last_ack_eliciting_pkt[pkt_space] = ossl_time_zero();
  ackm->loss_time[pkt_space] = ossl_time_zero();
  ackm->pto_count = 0;
  ackm->discarded[pkt_space] = 1;
  ackm->ack_eliciting_bytes_in_flight[pkt_space] = 0;
  ackm_set_loss_detection_timer(ackm);
  return 1;
}

c_fn int ossl_ackm_on_handshake_confirmed(OSSL_ACKM * ackm) {
  ackm->handshake_confirmed = 1;
  ackm->peer_completed_addr_validation = 1;
  ackm_set_loss_detection_timer(ackm);
  return 1;
}

c_fn static void ackm_queue_probe_anti_deadlock_handshake(OSSL_ACKM * ackm) {
  ++ackm->pending_probe.anti_deadlock_handshake;
}

c_fn static void ackm_queue_probe_anti_deadlock_initial(OSSL_ACKM * ackm) {
  ++ackm->pending_probe.anti_deadlock_initial;
}

c_fn static void ackm_queue_probe(OSSL_ACKM * ackm, int pkt_space) {
  ++ackm->pending_probe.pto[pkt_space];
}

c_fn int ossl_ackm_on_timeout(OSSL_ACKM * ackm) {
  int pkt_space;
  OSSL_TIME earliest_loss_time;
  OSSL_ACKM_TX_PKT * lost_pkts;
  earliest_loss_time = ackm_get_loss_time_and_space(ackm, &pkt_space);
  if (!ossl_time_is_zero(earliest_loss_time)) {
    lost_pkts = ackm_detect_and_remove_lost_pkts(ackm, pkt_space);
    if (lost_pkts != ((void *)0))
      ackm_on_pkts_lost(ackm, pkt_space, lost_pkts, 0);
    ackm_set_loss_detection_timer(ackm);
    return 1;
  }
  if (ackm_ack_eliciting_bytes_in_flight(ackm) == 0) {
    ((void)(0));
    if (ackm->discarded[QUIC_PN_SPACE_INITIAL])
      ackm_queue_probe_anti_deadlock_handshake(ackm);
    else
      ackm_queue_probe_anti_deadlock_initial(ackm);
  } else {
    ackm_get_pto_time_and_space(ackm, &pkt_space);
    ackm_queue_probe(ackm, pkt_space);
  }
  ++ackm->pto_count;
  ackm_set_loss_detection_timer(ackm);
  return 1;
}

c_fn OSSL_TIME ossl_ackm_get_loss_detection_deadline(OSSL_ACKM * ackm) {
  return ackm->loss_detection_deadline;
}

c_fn OSSL_ACKM_PROBE_INFO * ossl_ackm_get0_probe_request(OSSL_ACKM * ackm) {
  return &ackm->pending_probe;
}

c_fn int ossl_ackm_get_largest_unacked(OSSL_ACKM * ackm, int pkt_space, QUIC_PN * pn) {
  struct tx_pkt_history_st * h;
  OSSL_ACKM_TX_PKT * p;
  h = get_tx_history(ackm, pkt_space);
  p = ossl_list_tx_history_tail(&h->packets);
  if (p != ((void *)0)) {
    *pn = p->pkt_num;
    return 1;
  }
  return 0;
}

c_fn int ossl_ackm_is_ack_desired(OSSL_ACKM * ackm, int pkt_space) {
  return ackm->rx_ack_desired[pkt_space] || (!ossl_time_is_infinite(ackm->rx_ack_flush_deadline[pkt_space]) && ossl_time_compare(ackm->now(ackm->now_arg), ackm->rx_ack_flush_deadline[pkt_space]) >= 0);
}

c_fn static int ack_contains(const OSSL_QUIC_FRAME_ACK * ack, QUIC_PN pkt_num) {
  size_t i;
  for (i = 0; i < ack->num_ack_ranges; ++i)
    if (range_contains(&ack->ack_ranges[i], pkt_num))
      return 1;
  return 0;
}

c_fn static int ackm_is_missing(OSSL_ACKM * ackm, int pkt_space, QUIC_PN pkt_num) {
  return ackm->ack[pkt_space].num_ack_ranges > 0 && pkt_num <= ackm->ack[pkt_space].ack_ranges[0].end && !ack_contains(&ackm->ack[pkt_space], pkt_num);
}

c_fn static int ackm_has_newly_missing(OSSL_ACKM * ackm, int pkt_space) {
  struct rx_pkt_history_st * h;
  h = get_rx_history(ackm, pkt_space);
  if (ossl_list_uint_set_is_empty(&h->set))
    return 0;
  return ackm->ack[pkt_space].num_ack_ranges > 0 && ossl_list_uint_set_tail(&h->set)->range.start == ossl_list_uint_set_tail(&h->set)->range.end && ossl_list_uint_set_tail(&h->set)->range.start > ackm->ack[pkt_space].ack_ranges[0].end + 1;
}

c_fn static void ackm_set_flush_deadline(OSSL_ACKM * ackm, int pkt_space, OSSL_TIME deadline) {
  ackm->rx_ack_flush_deadline[pkt_space] = deadline;
  if (ackm->ack_deadline_cb != ((void *)0))
    ackm->ack_deadline_cb(ossl_ackm_get_ack_deadline(ackm, pkt_space), pkt_space, ackm->ack_deadline_cb_arg);
}

c_fn static void ackm_queue_ack(OSSL_ACKM * ackm, int pkt_space) {
  ackm->rx_ack_desired[pkt_space] = 1;
  ackm_set_flush_deadline(ackm, pkt_space, ossl_time_infinite());
}

c_fn static void ackm_on_rx_ack_eliciting(OSSL_ACKM * ackm, OSSL_TIME rx_time, int pkt_space, int was_missing) {
  OSSL_TIME tx_max_ack_delay;
  if (ackm->rx_ack_desired[pkt_space])
    return;
  ++ackm->rx_ack_eliciting_pkts_since_last_ack[pkt_space];
  if (!ackm->rx_ack_generated[pkt_space] || was_missing || ackm->rx_ack_eliciting_pkts_since_last_ack[pkt_space] >= 2 || ackm_has_newly_missing(ackm, pkt_space)) {
    ackm_queue_ack(ackm, pkt_space);
    return;
  }
  tx_max_ack_delay = ackm->tx_max_ack_delay;
  if (pkt_space == QUIC_PN_SPACE_INITIAL || pkt_space == QUIC_PN_SPACE_HANDSHAKE)
    tx_max_ack_delay = ossl_time_zero();
  if (ossl_time_is_infinite(ackm->rx_ack_flush_deadline[pkt_space]))
    ackm_set_flush_deadline(ackm, pkt_space, ossl_time_add(rx_time, tx_max_ack_delay));
  else
    ackm_set_flush_deadline(ackm, pkt_space, ossl_time_min(ackm->rx_ack_flush_deadline[pkt_space], ossl_time_add(rx_time, tx_max_ack_delay)));
}

c_fn int ossl_ackm_on_rx_packet(OSSL_ACKM * ackm, const OSSL_ACKM_RX_PKT * pkt) {
  struct rx_pkt_history_st * h = get_rx_history(ackm, pkt->pkt_space);
  int was_missing;
  if (ossl_ackm_is_rx_pn_processable(ackm, pkt->pkt_num, pkt->pkt_space) != 1)
    return 1;
  if (pkt->pkt_num > ackm->rx_largest_pn[pkt->pkt_space]) {
    ackm->rx_largest_pn[pkt->pkt_space] = pkt->pkt_num;
    ackm->rx_largest_time[pkt->pkt_space] = pkt->time;
  }
  was_missing = ackm_is_missing(ackm, pkt->pkt_space, pkt->pkt_num);
  if (rx_pkt_history_add_pn(h, pkt->pkt_num) != 1)
    return 0;
  if (pkt->is_ack_eliciting)
    ackm_on_rx_ack_eliciting(ackm, pkt->time, pkt->pkt_space, was_missing);
  switch (pkt->ecn) {
  case 2:
    ++ackm->rx_ect0[pkt->pkt_space];
  break;
  case 1:
    ++ackm->rx_ect1[pkt->pkt_space];
  break;
  case 3:
    ++ackm->rx_ecnce[pkt->pkt_space];
  break;
  default:
    break;
  }
  return 1;
}

c_fn static void ackm_fill_rx_ack_ranges(OSSL_ACKM * ackm, int pkt_space, OSSL_QUIC_FRAME_ACK * ack) {
  struct rx_pkt_history_st * h = get_rx_history(ackm, pkt_space);
  UINT_SET_ITEM * x;
  size_t i = 0;
  for (x = ossl_list_uint_set_tail(&h->set); x != ((void *)0) && i < ((sizeof((ackm->ack_ranges))) / (sizeof(((ackm->ack_ranges)[0])))); x = ossl_list_uint_set_prev(x), ++i) {
    ackm->ack_ranges[pkt_space][i].start = x->range.start;
    ackm->ack_ranges[pkt_space][i].end = x->range.end;
  }
  ack->ack_ranges = ackm->ack_ranges[pkt_space];
  ack->num_ack_ranges = i;
}

c_fn const OSSL_QUIC_FRAME_ACK * ossl_ackm_get_ack_frame(OSSL_ACKM * ackm, int pkt_space) {
  OSSL_QUIC_FRAME_ACK * ack = &ackm->ack[pkt_space];
  OSSL_TIME now = ackm->now(ackm->now_arg);
  ackm_fill_rx_ack_ranges(ackm, pkt_space, ack);
  if (!ossl_time_is_zero(ackm->rx_largest_time[pkt_space]) && ossl_time_compare(now, ackm->rx_largest_time[pkt_space]) > 0 && pkt_space == QUIC_PN_SPACE_APP)
    ack->delay_time = ossl_time_subtract(now, ackm->rx_largest_time[pkt_space]);
  else
    ack->delay_time = ossl_time_zero();
  ack->ect0 = ackm->rx_ect0[pkt_space];
  ack->ect1 = ackm->rx_ect1[pkt_space];
  ack->ecnce = ackm->rx_ecnce[pkt_space];
  ack->ecn_present = 1;
  ackm->rx_ack_eliciting_pkts_since_last_ack[pkt_space] = 0;
  ackm->rx_ack_generated[pkt_space] = 1;
  ackm->rx_ack_desired[pkt_space] = 0;
  ackm_set_flush_deadline(ackm, pkt_space, ossl_time_infinite());
  return ack;
}

c_fn OSSL_TIME ossl_ackm_get_ack_deadline(OSSL_ACKM * ackm, int pkt_space) {
  if (ackm->rx_ack_desired[pkt_space])
    return ossl_time_zero();
  return ackm->rx_ack_flush_deadline[pkt_space];
}

c_fn int ossl_ackm_is_rx_pn_processable(OSSL_ACKM * ackm, QUIC_PN pn, int pkt_space) {
  struct rx_pkt_history_st * h = get_rx_history(ackm, pkt_space);
  return pn >= h->watermark && ossl_uint_set_query(&h->set, pn) == 0;
}

c_fn void ossl_ackm_set_loss_detection_deadline_callback(OSSL_ACKM * ackm, void (*fn)(OSSL_TIME, void *), void * arg) {
  ackm->loss_detection_deadline_cb = fn;
  ackm->loss_detection_deadline_cb_arg = arg;
}

c_fn void ossl_ackm_set_ack_deadline_callback(OSSL_ACKM * ackm, void (*fn)(OSSL_TIME, int, void *), void * arg) {
  ackm->ack_deadline_cb = fn;
  ackm->ack_deadline_cb_arg = arg;
}

c_fn int ossl_ackm_mark_packet_pseudo_lost(OSSL_ACKM * ackm, int pkt_space, QUIC_PN pn) {
  struct tx_pkt_history_st * h = get_tx_history(ackm, pkt_space);
  OSSL_ACKM_TX_PKT * pkt;
  pkt = tx_pkt_history_by_pkt_num(h, pn);
  if (pkt == ((void *)0))
    return 0;
  tx_pkt_history_remove(h, pkt->pkt_num);
  pkt->lnext = ((void *)0);
  ackm_on_pkts_lost(ackm, pkt_space, pkt, 1);
  return 1;
}

c_fn OSSL_TIME ossl_ackm_get_pto_duration(OSSL_ACKM * ackm) {
  OSSL_TIME duration;
  OSSL_RTT_INFO rtt;
  ossl_statm_get_rtt_info(ackm->statm, &rtt);
  duration = ossl_time_add(rtt.smoothed_rtt, ossl_time_max(ossl_time_multiply(rtt.rtt_variance, 4), ossl_ticks2time((1 * (((uint64_t)1000000000) / 1000)))));
  if (!ossl_time_is_infinite(ackm->rx_max_ack_delay))
    duration = ossl_time_add(duration, ackm->rx_max_ack_delay);
  return duration;
}

c_fn QUIC_PN ossl_ackm_get_largest_acked(OSSL_ACKM * ackm, int pkt_space) {
  return ackm->largest_acked_pkt[pkt_space];
}

c_fn void ossl_ackm_set_rx_max_ack_delay(OSSL_ACKM * ackm, OSSL_TIME rx_max_ack_delay) {
  ackm->rx_max_ack_delay = rx_max_ack_delay;
}

c_fn void ossl_ackm_set_tx_max_ack_delay(OSSL_ACKM * ackm, OSSL_TIME tx_max_ack_delay) {
  ackm->tx_max_ack_delay = tx_max_ack_delay;
}

c_tu_end sourceTU

end OpenSSL.SslQuic.QuicAckm
