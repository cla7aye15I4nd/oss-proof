import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.SslQuic.QuicStatm

open C99

c_tu_begin sourceTU "ssl/quic/quic_statm.c"

c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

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
c_fn static inline OSSL_TIME ossl_time_abs_difference(OSSL_TIME a, OSSL_TIME b) {
  return a.t > b.t ? ossl_time_subtract(a, b) : ossl_time_subtract(b, a);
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

c_fn void ossl_statm_update_rtt(OSSL_STATM * statm, OSSL_TIME ack_delay, OSSL_TIME override_latest_rtt) {
  OSSL_TIME adjusted_rtt;
  OSSL_TIME latest_rtt = override_latest_rtt;
  if (ossl_time_is_zero(latest_rtt))
    latest_rtt = statm->latest_rtt;
  else
    statm->latest_rtt = latest_rtt;
  if (!statm->have_first_sample) {
    statm->min_rtt = latest_rtt;
    statm->smoothed_rtt = latest_rtt;
    statm->rtt_variance = ossl_time_divide(latest_rtt, 2);
    statm->have_first_sample = 1;
    return;
  }
  if (ossl_time_compare(latest_rtt, statm->min_rtt) < 0)
    statm->min_rtt = latest_rtt;
  adjusted_rtt = latest_rtt;
  if (ossl_time_compare(latest_rtt, ossl_time_add(statm->min_rtt, ack_delay)) >= 0)
    adjusted_rtt = ossl_time_subtract(latest_rtt, ack_delay);
  statm->rtt_variance = ossl_time_divide(ossl_time_add(ossl_time_multiply(statm->rtt_variance, 3), ossl_time_abs_difference(statm->smoothed_rtt, adjusted_rtt)), 4);
  statm->smoothed_rtt = ossl_time_divide(ossl_time_add(ossl_time_multiply(statm->smoothed_rtt, 7), adjusted_rtt), 8);
}

c_fn int ossl_statm_init(OSSL_STATM * statm) {
  statm->smoothed_rtt = ossl_ticks2time((333) * (((uint64_t)1000000000) / 1000));
  statm->latest_rtt = ossl_time_zero();
  statm->min_rtt = ossl_time_infinite();
  statm->rtt_variance = ossl_time_divide(ossl_ticks2time((333) * (((uint64_t)1000000000) / 1000)), 2);
  statm->have_first_sample = 0;
  return 1;
}

c_fn void ossl_statm_destroy(OSSL_STATM * statm) {
}

c_fn void ossl_statm_get_rtt_info(OSSL_STATM * statm, OSSL_RTT_INFO * rtt_info) {
  rtt_info->min_rtt = statm->min_rtt;
  rtt_info->latest_rtt = statm->latest_rtt;
  rtt_info->smoothed_rtt = statm->smoothed_rtt;
  rtt_info->rtt_variance = statm->rtt_variance;
}

c_tu_end sourceTU

end OpenSSL.SslQuic.QuicStatm
