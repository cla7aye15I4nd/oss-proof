import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.Sleep

open C99

c_tu_begin sourceTU "crypto/sleep.c"

c_typedef unsigned long __uint64_t;

c_typedef long __time_t;

c_typedef long __syscall_slong_t;

c_struct timespec {
  __time_t tv_sec;
  __syscall_slong_t tv_nsec;
};

c_proto extern int nanosleep(const struct timespec * __requested_time, struct timespec * __remaining);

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
c_fn static inline OSSL_TIME ossl_ticks2time(uint64_t ticks) {
  OSSL_TIME r;
  r.t = ticks;
  return r;
}

c_pp "__attribute__((unused))"
c_fn static inline uint64_t ossl_time2ticks(OSSL_TIME t) {
  return t.t;
}

c_proto OSSL_TIME ossl_time_now(void);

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

c_fn static void ossl_sleep_millis(uint64_t millis) {
  struct timespec ts;
  ts.tv_sec = (long)(millis / 1000);
  ts.tv_nsec = (long)(millis % 1000) * 1000000UL;
  nanosleep(&ts, ((void *)0));
}

c_fn void OSSL_sleep(uint64_t millis) {
  OSSL_TIME now = ossl_time_now();
  OSSL_TIME finish = ossl_time_add(now, ossl_ticks2time((millis) * (((uint64_t)1000000000) / 1000)));
  uint64_t left = millis;
  do {
    ossl_sleep_millis(left);
    now = ossl_time_now();
    left = (ossl_time2ticks(ossl_time_subtract(finish, now)) / (((uint64_t)1000000000) / 1000));
  } while (ossl_time_compare(now, finish) < 0);
}

c_tu_end sourceTU

end OpenSSL.Crypto.Sleep
