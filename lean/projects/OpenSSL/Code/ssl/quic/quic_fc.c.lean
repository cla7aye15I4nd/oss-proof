import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.QuicFc

open C99

c_tu_begin sourceTU "ssl/quic/quic_fc.c"


c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned long size_t;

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
c_fn static inline uint64_t safe_muldiv_time(uint64_t a, uint64_t b, uint64_t c, int * err) {
  int e2 = 0;
  uint64_t q;
  uint64_t r;
  uint64_t x;
  uint64_t y;
  if (c == 0) {
    *err |= 1;
    return a == 0 || b == 0 ? 0 : ((uint64_t)~(uint64_t)0);
  }
  x = safe_mul_time(a, b, &e2);
  if (!e2)
    return x / c;
  x = a / c;
  y = a % c;
  q = r = 0;
  e2 = 0;
  while (b != 0) {
    if (b % 2 != 0) {
      q = safe_add_time(q, x, &e2);
      if (r >= c - y) {
        r -= c - y;
        q = safe_add_time(q, 1, &e2);
      } else {
        r += y;
      }
      if (e2)
        goto overflow;
    }
    b /= 2;
    if (b == 0)
      break;
    x = safe_add_time(x, x, &e2);
    if (y >= c - y) {
      y -= c - y;
      x = safe_add_time(x, 1, &e2);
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
c_fn static inline OSSL_TIME ossl_time_muldiv(OSSL_TIME a, uint64_t b, uint64_t c) {
  OSSL_TIME r;
  int err = 0;
  r.t = safe_muldiv_time(a.t, b, c, &err);
  return err ? ossl_time_zero() : r;
}

c_fwd struct quic_txfc_st;

c_typedef struct quic_txfc_st QUIC_TXFC;

c_struct quic_txfc_st {
  QUIC_TXFC * parent;
  uint64_t swm;
  uint64_t cwm;
  char has_become_blocked;
};

c_proto uint64_t ossl_quic_txfc_get_credit_local(QUIC_TXFC * txfc, uint64_t consumed);

c_proto int ossl_quic_txfc_consume_credit_local(QUIC_TXFC * txfc, uint64_t num_bytes);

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

c_proto int ossl_quic_rxfc_init(QUIC_RXFC * rxfc, QUIC_RXFC * conn_rxfc, uint64_t initial_window_size, uint64_t max_window_size, OSSL_TIME (*now)(void *), void * now_arg);

c_proto uint64_t ossl_quic_rxfc_get_cwm(const QUIC_RXFC * rxfc);

c_proto uint64_t ossl_quic_rxfc_get_swm(const QUIC_RXFC * rxfc);

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_add_uint64_t(uint64_t a, uint64_t b, int * err) {
  uint64_t r;
  if (!__builtin_add_overflow(a, b, &r))
    return r;
  *err |= 1;
  return a + b;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_sub_uint64_t(uint64_t a, uint64_t b, int * err) {
  if (b > a)
    *err |= 1;
  return a - b;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_mul_uint64_t(uint64_t a, uint64_t b, int * err) {
  uint64_t r;
  if (!__builtin_mul_overflow(a, b, &r))
    return r;
  *err |= 1;
  return r;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_div_uint64_t(uint64_t a, uint64_t b, int * err) {
  if (b != 0)
    return a / b;
  *err |= 1;
  return ((uint64_t)~(uint64_t)0);
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_mod_uint64_t(uint64_t a, uint64_t b, int * err) {
  if (b != 0)
    return a % b;
  *err |= 1;
  return 0;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_div_round_up_uint64_t(uint64_t a, uint64_t b, int * errp) {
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
  x = safe_mod_uint64_t(a, b, err);
  return safe_add_uint64_t(safe_div_uint64_t(a, b, err), x != 0, err);
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_muldiv_uint64_t(uint64_t a, uint64_t b, uint64_t c, int * err) {
  int e2 = 0;
  uint64_t q;
  uint64_t r;
  uint64_t x;
  uint64_t y;
  if (c == 0) {
    *err |= 1;
    return a == 0 || b == 0 ? 0 : ((uint64_t)~(uint64_t)0);
  }
  x = safe_mul_uint64_t(a, b, &e2);
  if (!e2)
    return x / c;
  x = a / c;
  y = a % c;
  q = r = 0;
  e2 = 0;
  while (b != 0) {
    if (b % 2 != 0) {
      q = safe_add_uint64_t(q, x, &e2);
      if (r >= c - y) {
        r -= c - y;
        q = safe_add_uint64_t(q, 1, &e2);
      } else {
        r += y;
      }
      if (e2)
        goto overflow;
    }
    b /= 2;
    if (b == 0)
      break;
    x = safe_add_uint64_t(x, x, &e2);
    if (y >= c - y) {
      y -= c - y;
      x = safe_add_uint64_t(x, 1, &e2);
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
c_fn static inline uint64_t safe_neg_uint64_t(uint64_t a, int * err) {
  if (a == 0)
    return a;
  *err |= 1;
  return 1 + ~a;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t safe_abs_uint64_t(uint64_t a, int * err) {
  return a;
}

c_fn int ossl_quic_txfc_init(QUIC_TXFC * txfc, QUIC_TXFC * conn_txfc) {
  if (conn_txfc != ((void *)0) && conn_txfc->parent != ((void *)0))
    return 0;
  txfc->swm = 0;
  txfc->cwm = 0;
  txfc->parent = conn_txfc;
  txfc->has_become_blocked = 0;
  return 1;
}

c_fn QUIC_TXFC * ossl_quic_txfc_get_parent(QUIC_TXFC * txfc) {
  return txfc->parent;
}

c_fn int ossl_quic_txfc_bump_cwm(QUIC_TXFC * txfc, uint64_t cwm) {
  if (cwm <= txfc->cwm)
    return 0;
  txfc->cwm = cwm;
  return 1;
}

c_fn uint64_t ossl_quic_txfc_get_credit_local(QUIC_TXFC * txfc, uint64_t consumed) {
  ((void)(0));
  return txfc->cwm - (consumed + txfc->swm);
}

c_fn uint64_t ossl_quic_txfc_get_credit(QUIC_TXFC * txfc, uint64_t consumed) {
  uint64_t r;
  uint64_t conn_r;
  r = ossl_quic_txfc_get_credit_local(txfc, 0);
  if (txfc->parent != ((void *)0)) {
    ((void)(0));
    conn_r = ossl_quic_txfc_get_credit_local(txfc->parent, consumed);
    if (conn_r < r)
      r = conn_r;
  }
  return r;
}

c_fn int ossl_quic_txfc_consume_credit_local(QUIC_TXFC * txfc, uint64_t num_bytes) {
  int ok = 1;
  uint64_t credit = ossl_quic_txfc_get_credit_local(txfc, 0);
  if (num_bytes > credit) {
    ok = 0;
    num_bytes = credit;
  }
  if (num_bytes > 0 && num_bytes == credit)
    txfc->has_become_blocked = 1;
  txfc->swm += num_bytes;
  return ok;
}

c_fn int ossl_quic_txfc_consume_credit(QUIC_TXFC * txfc, uint64_t num_bytes) {
  int ok = ossl_quic_txfc_consume_credit_local(txfc, num_bytes);
  if (txfc->parent != ((void *)0)) {
    ((void)(0));
    if (!ossl_quic_txfc_consume_credit_local(txfc->parent, num_bytes))
      return 0;
  }
  return ok;
}

c_fn int ossl_quic_txfc_has_become_blocked(QUIC_TXFC * txfc, int clear) {
  int r = txfc->has_become_blocked;
  if (clear)
    txfc->has_become_blocked = 0;
  return r;
}

c_fn uint64_t ossl_quic_txfc_get_cwm(QUIC_TXFC * txfc) {
  return txfc->cwm;
}

c_fn uint64_t ossl_quic_txfc_get_swm(QUIC_TXFC * txfc) {
  return txfc->swm;
}

c_fn int ossl_quic_rxfc_init(QUIC_RXFC * rxfc, QUIC_RXFC * conn_rxfc, uint64_t initial_window_size, uint64_t max_window_size, OSSL_TIME (*now)(void *), void * now_arg) {
  if (conn_rxfc != ((void *)0) && conn_rxfc->parent != ((void *)0))
    return 0;
  rxfc->swm = 0;
  rxfc->cwm = initial_window_size;
  rxfc->rwm = 0;
  rxfc->esrwm = 0;
  rxfc->hwm = 0;
  rxfc->cur_window_size = initial_window_size;
  rxfc->max_window_size = max_window_size;
  rxfc->parent = conn_rxfc;
  rxfc->error_code = 0;
  rxfc->has_cwm_changed = 0;
  rxfc->epoch_start = ossl_time_zero();
  rxfc->now = now;
  rxfc->now_arg = now_arg;
  rxfc->is_fin = 0;
  rxfc->standalone = 0;
  return 1;
}

c_fn int ossl_quic_rxfc_init_standalone(QUIC_RXFC * rxfc, uint64_t initial_window_size, OSSL_TIME (*now)(void *), void * now_arg) {
  if (!ossl_quic_rxfc_init(rxfc, ((void *)0), initial_window_size, initial_window_size, now, now_arg))
    return 0;
  rxfc->standalone = 1;
  return 1;
}

c_fn QUIC_RXFC * ossl_quic_rxfc_get_parent(QUIC_RXFC * rxfc) {
  return rxfc->parent;
}

c_fn void ossl_quic_rxfc_set_max_window_size(QUIC_RXFC * rxfc, size_t max_window_size) {
  rxfc->max_window_size = max_window_size;
}

c_fn static void rxfc_start_epoch(QUIC_RXFC * rxfc) {
  rxfc->epoch_start = rxfc->now(rxfc->now_arg);
  rxfc->esrwm = rxfc->rwm;
}

c_fn static int on_rx_controlled_bytes(QUIC_RXFC * rxfc, uint64_t num_bytes) {
  int ok = 1;
  uint64_t credit = rxfc->cwm - rxfc->swm;
  if (num_bytes > credit) {
    ok = 0;
    num_bytes = credit;
    rxfc->error_code = 3;
  }
  rxfc->swm += num_bytes;
  return ok;
}

c_fn int ossl_quic_rxfc_on_rx_stream_frame(QUIC_RXFC * rxfc, uint64_t end, int is_fin) {
  uint64_t delta;
  if (!rxfc->standalone && rxfc->parent == ((void *)0))
    return 0;
  if (rxfc->is_fin && ((is_fin && rxfc->hwm != end) || end > rxfc->hwm)) {
    rxfc->error_code = 6;
    return 1;
  }
  if (is_fin)
    rxfc->is_fin = 1;
  if (end > rxfc->hwm) {
    delta = end - rxfc->hwm;
    rxfc->hwm = end;
    on_rx_controlled_bytes(rxfc, delta);
    if (rxfc->parent != ((void *)0))
      on_rx_controlled_bytes(rxfc->parent, delta);
  } else
    if (end < rxfc->hwm && is_fin) {
      rxfc->error_code = 6;
      return 1;
    }
  return 1;
}

c_fn static int rxfc_cwm_bump_desired(QUIC_RXFC * rxfc) {
  int err = 0;
  uint64_t window_rem = rxfc->cwm - rxfc->rwm;
  uint64_t threshold = safe_muldiv_uint64_t(rxfc->cur_window_size, 3, 4, &err);
  if (err)
    threshold = rxfc->cur_window_size / 2;
  return !rxfc->is_fin && window_rem <= threshold;
}

c_fn static int rxfc_should_bump_window_size(QUIC_RXFC * rxfc, OSSL_TIME rtt) {
  uint64_t b = rxfc->rwm - rxfc->esrwm;
  OSSL_TIME now;
  OSSL_TIME dt;
  OSSL_TIME t_window;
  if (b == 0)
    return 0;
  now = rxfc->now(rxfc->now_arg);
  dt = ossl_time_subtract(now, rxfc->epoch_start);
  t_window = ossl_time_muldiv(dt, rxfc->cur_window_size, b);
  return ossl_time_compare(t_window, ossl_time_multiply(rtt, 4)) < 0;
}

c_fn static void rxfc_adjust_window_size(QUIC_RXFC * rxfc, uint64_t min_window_size, OSSL_TIME rtt) {
  uint64_t new_window_size;
  new_window_size = rxfc->cur_window_size;
  if (rxfc_should_bump_window_size(rxfc, rtt))
    new_window_size *= 2;
  if (new_window_size < min_window_size)
    new_window_size = min_window_size;
  if (new_window_size > rxfc->max_window_size)
    new_window_size = rxfc->max_window_size;
  rxfc->cur_window_size = new_window_size;
  rxfc_start_epoch(rxfc);
}

c_fn static void rxfc_update_cwm(QUIC_RXFC * rxfc, uint64_t min_window_size, OSSL_TIME rtt) {
  uint64_t new_cwm;
  if (!rxfc_cwm_bump_desired(rxfc))
    return;
  rxfc_adjust_window_size(rxfc, min_window_size, rtt);
  new_cwm = rxfc->rwm + rxfc->cur_window_size;
  if (new_cwm > rxfc->cwm) {
    rxfc->cwm = new_cwm;
    rxfc->has_cwm_changed = 1;
  }
}

c_fn static int rxfc_on_retire(QUIC_RXFC * rxfc, uint64_t num_bytes, uint64_t min_window_size, OSSL_TIME rtt) {
  if (ossl_time_is_zero(rxfc->epoch_start))
    rxfc_start_epoch(rxfc);
  rxfc->rwm += num_bytes;
  rxfc_update_cwm(rxfc, min_window_size, rtt);
  return 1;
}

c_fn int ossl_quic_rxfc_on_retire(QUIC_RXFC * rxfc, uint64_t num_bytes, OSSL_TIME rtt) {
  if (rxfc->parent == ((void *)0) && !rxfc->standalone)
    return 0;
  if (num_bytes == 0)
    return 1;
  if (rxfc->rwm + num_bytes > rxfc->swm)
    return 0;
  rxfc_on_retire(rxfc, num_bytes, 0, rtt);
  if (!rxfc->standalone)
    rxfc_on_retire(rxfc->parent, num_bytes, rxfc->cur_window_size, rtt);
  return 1;
}

c_fn uint64_t ossl_quic_rxfc_get_cwm(const QUIC_RXFC * rxfc) {
  return rxfc->cwm;
}

c_fn uint64_t ossl_quic_rxfc_get_swm(const QUIC_RXFC * rxfc) {
  return rxfc->swm;
}

c_fn uint64_t ossl_quic_rxfc_get_rwm(const QUIC_RXFC * rxfc) {
  return rxfc->rwm;
}

c_fn uint64_t ossl_quic_rxfc_get_credit(const QUIC_RXFC * rxfc) {
  return ossl_quic_rxfc_get_cwm(rxfc) - ossl_quic_rxfc_get_swm(rxfc);
}

c_fn int ossl_quic_rxfc_has_cwm_changed(QUIC_RXFC * rxfc, int clear) {
  int r = rxfc->has_cwm_changed;
  if (clear)
    rxfc->has_cwm_changed = 0;
  return r;
}

c_fn int ossl_quic_rxfc_get_error(QUIC_RXFC * rxfc, int clear) {
  int r = rxfc->error_code;
  if (r == 0 && rxfc->parent != ((void *)0))
    r = rxfc->parent->error_code;
  if (clear) {
    rxfc->error_code = 0;
    if (rxfc->parent != ((void *)0))
      rxfc->parent->error_code = 0;
  }
  return r;
}

c_fn int ossl_quic_rxfc_get_final_size(const QUIC_RXFC * rxfc, uint64_t * final_size) {
  if (!rxfc->is_fin)
    return 0;
  if (final_size != ((void *)0))
    *final_size = rxfc->hwm;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.SslQuic.QuicFc
