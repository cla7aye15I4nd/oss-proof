import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.CcNewreno

open C99

c_tu_begin sourceTU "ssl/quic/cc_newreno.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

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

c_proto const OSSL_PARAM * OSSL_PARAM_locate_const(const OSSL_PARAM * p, const char * key);

c_proto int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val);

c_typedef struct {
  uint64_t t;
} OSSL_TIME;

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
c_fn static inline OSSL_TIME ossl_time_max(OSSL_TIME a, OSSL_TIME b) {
  return a.t > b.t ? a : b;
}

c_fwd struct ossl_cc_data_st;

c_typedef struct ossl_cc_data_st OSSL_CC_DATA;

c_fwd struct ossl_cc_method_st;

c_typedef struct ossl_cc_method_st OSSL_CC_METHOD;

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

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_add_u64(uint64_t a, uint64_t b, int * err) {
  uint64_t r;
  if (!__builtin_add_overflow(a, b, &r))
    return r;
  *err |= 1;
  return a + b;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_sub_u64(uint64_t a, uint64_t b, int * err) {
  if (b > a)
    *err |= 1;
  return a - b;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_mul_u64(uint64_t a, uint64_t b, int * err) {
  uint64_t r;
  if (!__builtin_mul_overflow(a, b, &r))
    return r;
  *err |= 1;
  return r;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_div_u64(uint64_t a, uint64_t b, int * err) {
  if (b != 0)
    return a / b;
  *err |= 1;
  return ((uint64_t)~(uint64_t)0);
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_mod_u64(uint64_t a, uint64_t b, int * err) {
  if (b != 0)
    return a % b;
  *err |= 1;
  return 0;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_div_round_up_u64(uint64_t a, uint64_t b, int * errp) {
  uint64_t x;
  int * err;
  int err_local = 0;
  err = errp != ((void *)0) ? errp : &err_local;
  if (b > 0 && a > 0) {
    if (a < ((uint64_t)~(uint64_t)0) - b)
      return (a + b - 1) / b;
    return a / b + (a % b != 0);
  }
  if (b == 0) {
    *err |= 1;
    return a == 0 ? 0 : ((uint64_t)~(uint64_t)0);
  }
  if (a == 0)
    return 0;
  x = safe_mod_u64(a, b, err);
  return safe_add_u64(safe_div_u64(a, b, err), x != 0, err);
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_muldiv_u64(uint64_t a, uint64_t b, uint64_t c, int * err) {
  int e2 = 0;
  uint64_t q;
  uint64_t r;
  uint64_t x;
  uint64_t y;
  if (c == 0) {
    *err |= 1;
    return a == 0 || b == 0 ? 0 : ((uint64_t)~(uint64_t)0);
  }
  x = safe_mul_u64(a, b, &e2);
  if (!e2)
    return x / c;
  x = a / c;
  y = a % c;
  q = r = 0;
  e2 = 0;
  while (b != 0) {
    if (b % 2 != 0) {
      q = safe_add_u64(q, x, &e2);
      if (r >= c - y) {
        r -= c - y;
        q = safe_add_u64(q, 1, &e2);
      } else {
        r += y;
      }
      if (e2)
        goto overflow;
    }
    b /= 2;
    if (b == 0)
      break;
    x = safe_add_u64(x, x, &e2);
    if (y >= c - y) {
      y -= c - y;
      x = safe_add_u64(x, 1, &e2);
    } else {
      y += y;
    }
    if (e2)
      goto overflow;
  }
  return q;
  overflow:
  *err |= 1;
  return ((uint64_t)~(uint64_t)0);
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_neg_u64(uint64_t a, int * err) {
  if (a == 0)
    return a;
  *err |= 1;
  return 1 + ~a;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_abs_u64(uint64_t a, int * err) {
  return a;
}

c_struct ossl_cc_newreno_st {
  OSSL_TIME (*now_cb)(void *);
  void * now_cb_arg;
  uint64_t k_init_wnd;
  uint64_t k_min_wnd;
  uint32_t k_loss_reduction_factor_num;
  uint32_t k_loss_reduction_factor_den;
  uint32_t persistent_cong_thresh;
  size_t max_dgram_size;
  uint64_t bytes_in_flight;
  uint64_t cong_wnd;
  uint64_t slow_start_thresh;
  uint64_t bytes_acked;
  OSSL_TIME cong_recovery_start_time;
  int processing_loss;
  OSSL_TIME tx_time_of_last_loss;
  int in_congestion_recovery;
  size_t * p_diag_max_dgram_payload_len;
  uint64_t * p_diag_cur_cwnd_size;
  uint64_t * p_diag_min_cwnd_size;
  uint64_t * p_diag_cur_bytes_in_flight;
  uint32_t * p_diag_cur_state;
};

c_typedef struct ossl_cc_newreno_st OSSL_CC_NEWRENO;

c_proto static void newreno_set_max_dgram_size(OSSL_CC_NEWRENO * nr, size_t max_dgram_size);

c_proto static void newreno_update_diag(OSSL_CC_NEWRENO * nr);

c_proto static void newreno_reset(OSSL_CC_DATA * cc);

c_fn static OSSL_CC_DATA * newreno_new(OSSL_TIME (*now_cb)(void *), void * now_cb_arg) {
  OSSL_CC_NEWRENO * nr;
  if ((nr = CRYPTO_zalloc((sizeof((*nr))), "ssl/quic/cc_newreno.c", 52)) == ((void *)0))
    return ((void *)0);
  nr->now_cb = now_cb;
  nr->now_cb_arg = now_cb_arg;
  newreno_set_max_dgram_size(nr, 1200);
  newreno_reset((OSSL_CC_DATA *)nr);
  return (OSSL_CC_DATA *)nr;
}

c_fn static void newreno_free(OSSL_CC_DATA * cc) {
  CRYPTO_free(cc, "ssl/quic/cc_newreno.c", 66);
}

c_fn static void newreno_set_max_dgram_size(OSSL_CC_NEWRENO * nr, size_t max_dgram_size) {
  size_t max_init_wnd;
  int is_reduced = (max_dgram_size < nr->max_dgram_size);
  nr->max_dgram_size = max_dgram_size;
  max_init_wnd = 2 * max_dgram_size;
  if (max_init_wnd < 14720)
    max_init_wnd = 14720;
  nr->k_init_wnd = 10 * max_dgram_size;
  if (nr->k_init_wnd > max_init_wnd)
    nr->k_init_wnd = max_init_wnd;
  nr->k_min_wnd = 2 * max_dgram_size;
  if (is_reduced)
    nr->cong_wnd = nr->k_init_wnd;
  newreno_update_diag(nr);
}

c_fn static void newreno_reset(OSSL_CC_DATA * cc) {
  OSSL_CC_NEWRENO * nr = (OSSL_CC_NEWRENO *)cc;
  nr->k_loss_reduction_factor_num = 1;
  nr->k_loss_reduction_factor_den = 2;
  nr->persistent_cong_thresh = 3;
  nr->cong_wnd = nr->k_init_wnd;
  nr->bytes_in_flight = 0;
  nr->bytes_acked = 0;
  nr->slow_start_thresh = (18446744073709551615UL);
  nr->cong_recovery_start_time = ossl_time_zero();
  nr->processing_loss = 0;
  nr->tx_time_of_last_loss = ossl_time_zero();
  nr->in_congestion_recovery = 0;
}

c_fn static int newreno_set_input_params(OSSL_CC_DATA * cc, const OSSL_PARAM * params) {
  OSSL_CC_NEWRENO * nr = (OSSL_CC_NEWRENO *)cc;
  const OSSL_PARAM * p;
  size_t value;
  p = OSSL_PARAM_locate_const(params, "max_dgram_payload_len");
  if (p != ((void *)0)) {
    if (!OSSL_PARAM_get_size_t(p, &value))
      return 0;
    if (value < 1200)
      return 0;
    newreno_set_max_dgram_size(nr, value);
  }
  return 1;
}

c_fn static int bind_diag(OSSL_PARAM * params, const char * param_name, size_t len, void * * pp) {
  const OSSL_PARAM * p = OSSL_PARAM_locate_const(params, param_name);
  *pp = ((void *)0);
  if (p == ((void *)0))
    return 1;
  if (p->data_type != 2 || p->data_size != len)
    return 0;
  *pp = p->data;
  return 1;
}

c_fn static int newreno_bind_diagnostic(OSSL_CC_DATA * cc, OSSL_PARAM * params) {
  OSSL_CC_NEWRENO * nr = (OSSL_CC_NEWRENO *)cc;
  size_t * new_p_max_dgram_payload_len;
  uint64_t * new_p_cur_cwnd_size;
  uint64_t * new_p_min_cwnd_size;
  uint64_t * new_p_cur_bytes_in_flight;
  uint32_t * new_p_cur_state;
  if (!bind_diag(params, "max_dgram_payload_len", (sizeof(size_t)), (void * *)&new_p_max_dgram_payload_len) || !bind_diag(params, "cur_cwnd_size", (sizeof(uint64_t)), (void * *)&new_p_cur_cwnd_size) || !bind_diag(params, "min_cwnd_size", (sizeof(uint64_t)), (void * *)&new_p_min_cwnd_size) || !bind_diag(params, "bytes_in_flight", (sizeof(uint64_t)), (void * *)&new_p_cur_bytes_in_flight) || !bind_diag(params, "cur_state", (sizeof(uint32_t)), (void * *)&new_p_cur_state))
    return 0;
  if (new_p_max_dgram_payload_len != ((void *)0))
    nr->p_diag_max_dgram_payload_len = new_p_max_dgram_payload_len;
  if (new_p_cur_cwnd_size != ((void *)0))
    nr->p_diag_cur_cwnd_size = new_p_cur_cwnd_size;
  if (new_p_min_cwnd_size != ((void *)0))
    nr->p_diag_min_cwnd_size = new_p_min_cwnd_size;
  if (new_p_cur_bytes_in_flight != ((void *)0))
    nr->p_diag_cur_bytes_in_flight = new_p_cur_bytes_in_flight;
  if (new_p_cur_state != ((void *)0))
    nr->p_diag_cur_state = new_p_cur_state;
  newreno_update_diag(nr);
  return 1;
}

c_fn static void unbind_diag(OSSL_PARAM * params, const char * param_name, void * * pp) {
  const OSSL_PARAM * p = OSSL_PARAM_locate_const(params, param_name);
  if (p != ((void *)0))
    *pp = ((void *)0);
}

c_fn static int newreno_unbind_diagnostic(OSSL_CC_DATA * cc, OSSL_PARAM * params) {
  OSSL_CC_NEWRENO * nr = (OSSL_CC_NEWRENO *)cc;
  unbind_diag(params, "max_dgram_payload_len", (void * *)&nr->p_diag_max_dgram_payload_len);
  unbind_diag(params, "cur_cwnd_size", (void * *)&nr->p_diag_cur_cwnd_size);
  unbind_diag(params, "min_cwnd_size", (void * *)&nr->p_diag_min_cwnd_size);
  unbind_diag(params, "bytes_in_flight", (void * *)&nr->p_diag_cur_bytes_in_flight);
  unbind_diag(params, "cur_state", (void * *)&nr->p_diag_cur_state);
  return 1;
}

c_fn static void newreno_update_diag(OSSL_CC_NEWRENO * nr) {
  if (nr->p_diag_max_dgram_payload_len != ((void *)0))
    *nr->p_diag_max_dgram_payload_len = nr->max_dgram_size;
  if (nr->p_diag_cur_cwnd_size != ((void *)0))
    *nr->p_diag_cur_cwnd_size = nr->cong_wnd;
  if (nr->p_diag_min_cwnd_size != ((void *)0))
    *nr->p_diag_min_cwnd_size = nr->k_min_wnd;
  if (nr->p_diag_cur_bytes_in_flight != ((void *)0))
    *nr->p_diag_cur_bytes_in_flight = nr->bytes_in_flight;
  if (nr->p_diag_cur_state != ((void *)0)) {
    if (nr->in_congestion_recovery)
      *nr->p_diag_cur_state = 'R';
    else
      if (nr->cong_wnd < nr->slow_start_thresh)
        *nr->p_diag_cur_state = 'S';
      else
        *nr->p_diag_cur_state = 'A';
  }
}

c_fn static int newreno_in_cong_recovery(OSSL_CC_NEWRENO * nr, OSSL_TIME tx_time) {
  return ossl_time_compare(tx_time, nr->cong_recovery_start_time) <= 0;
}

c_fn static void newreno_cong(OSSL_CC_NEWRENO * nr, OSSL_TIME tx_time) {
  int err = 0;
  if (newreno_in_cong_recovery(nr, tx_time))
    return;
  nr->in_congestion_recovery = 1;
  nr->cong_recovery_start_time = nr->now_cb(nr->now_cb_arg);
  nr->slow_start_thresh = safe_muldiv_u64(nr->cong_wnd, nr->k_loss_reduction_factor_num, nr->k_loss_reduction_factor_den, &err);
  if (err)
    nr->slow_start_thresh = (18446744073709551615UL);
  nr->cong_wnd = nr->slow_start_thresh;
  if (nr->cong_wnd < nr->k_min_wnd)
    nr->cong_wnd = nr->k_min_wnd;
}

c_fn static void newreno_flush(OSSL_CC_NEWRENO * nr, uint32_t flags) {
  if (!nr->processing_loss)
    return;
  newreno_cong(nr, nr->tx_time_of_last_loss);
  if ((flags & (1U << 0)) != 0) {
    nr->cong_wnd = nr->k_min_wnd;
    nr->cong_recovery_start_time = ossl_time_zero();
  }
  nr->processing_loss = 0;
  newreno_update_diag(nr);
}

c_fn static uint64_t newreno_get_tx_allowance(OSSL_CC_DATA * cc) {
  OSSL_CC_NEWRENO * nr = (OSSL_CC_NEWRENO *)cc;
  if (nr->bytes_in_flight >= nr->cong_wnd)
    return 0;
  return nr->cong_wnd - nr->bytes_in_flight;
}

c_fn static OSSL_TIME newreno_get_wakeup_deadline(OSSL_CC_DATA * cc) {
  if (newreno_get_tx_allowance(cc) > 0) {
    return ossl_time_zero();
  } else {
    return ossl_time_infinite();
  }
}

c_fn static int newreno_on_data_sent(OSSL_CC_DATA * cc, uint64_t num_bytes) {
  OSSL_CC_NEWRENO * nr = (OSSL_CC_NEWRENO *)cc;
  nr->bytes_in_flight += num_bytes;
  newreno_update_diag(nr);
  return 1;
}

c_fn static int newreno_is_cong_limited(OSSL_CC_NEWRENO * nr) {
  uint64_t wnd_rem;
  if (nr->bytes_in_flight >= nr->cong_wnd)
    return 1;
  wnd_rem = nr->cong_wnd - nr->bytes_in_flight;
  return (nr->cong_wnd < nr->slow_start_thresh && wnd_rem <= nr->cong_wnd / 2) || wnd_rem <= 3 * nr->max_dgram_size;
}

c_fn static int newreno_on_data_acked(OSSL_CC_DATA * cc, const OSSL_CC_ACK_INFO * info) {
  OSSL_CC_NEWRENO * nr = (OSSL_CC_NEWRENO *)cc;
  nr->bytes_in_flight -= info->tx_size;
  if (!newreno_is_cong_limited(nr))
    goto out;
  if (newreno_in_cong_recovery(nr, info->tx_time)) {
  } else
    if (nr->cong_wnd < nr->slow_start_thresh) {
      nr->cong_wnd += info->tx_size;
      nr->in_congestion_recovery = 0;
    } else {
      nr->bytes_acked += info->tx_size;
      if (nr->bytes_acked >= nr->cong_wnd) {
        nr->bytes_acked -= nr->cong_wnd;
        nr->cong_wnd += nr->max_dgram_size;
      }
      nr->in_congestion_recovery = 0;
    }
  out:
  newreno_update_diag(nr);
  return 1;
}

c_fn static int newreno_on_data_lost(OSSL_CC_DATA * cc, const OSSL_CC_LOSS_INFO * info) {
  OSSL_CC_NEWRENO * nr = (OSSL_CC_NEWRENO *)cc;
  if (info->tx_size > nr->bytes_in_flight)
    return 0;
  nr->bytes_in_flight -= info->tx_size;
  if (!nr->processing_loss) {
    if (ossl_time_compare(info->tx_time, nr->tx_time_of_last_loss) <= 0)
      goto out;
    nr->processing_loss = 1;
    nr->bytes_acked = 0;
  }
  nr->tx_time_of_last_loss = ossl_time_max(nr->tx_time_of_last_loss, info->tx_time);
  out:
  newreno_update_diag(nr);
  return 1;
}

c_fn static int newreno_on_data_lost_finished(OSSL_CC_DATA * cc, uint32_t flags) {
  OSSL_CC_NEWRENO * nr = (OSSL_CC_NEWRENO *)cc;
  newreno_flush(nr, flags);
  return 1;
}

c_fn static int newreno_on_data_invalidated(OSSL_CC_DATA * cc, uint64_t num_bytes) {
  OSSL_CC_NEWRENO * nr = (OSSL_CC_NEWRENO *)cc;
  nr->bytes_in_flight -= num_bytes;
  newreno_update_diag(nr);
  return 1;
}

c_fn static int newreno_on_ecn(OSSL_CC_DATA * cc, const OSSL_CC_ECN_INFO * info) {
  OSSL_CC_NEWRENO * nr = (OSSL_CC_NEWRENO *)cc;
  nr->processing_loss = 1;
  nr->bytes_acked = 0;
  nr->tx_time_of_last_loss = info->largest_acked_time;
  newreno_flush(nr, 0);
  return 1;
}

c_global const OSSL_CC_METHOD ossl_cc_newreno_method = {
  newreno_new, newreno_free, newreno_reset, newreno_set_input_params, newreno_bind_diagnostic, newreno_unbind_diagnostic, newreno_get_tx_allowance, newreno_get_wakeup_deadline,
  newreno_on_data_sent, newreno_on_data_acked, newreno_on_data_lost, newreno_on_data_lost_finished, newreno_on_data_invalidated, newreno_on_ecn
};

c_tu_end sourceTU

end OpenSSL.SslQuic.CcNewreno
