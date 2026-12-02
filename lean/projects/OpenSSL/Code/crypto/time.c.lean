import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.Time

open C99

c_tu_begin sourceTU "crypto/time.c"

c_pp "extern int * __errno_location(void) __attribute__((nothrow, const));"
c_proto extern int * __errno_location(void);

c_typedef unsigned long __uint64_t;

c_typedef long __time_t;

c_typedef long __suseconds_t;

c_typedef __uint64_t uint64_t;

c_struct timeval {
  __time_t tv_sec;
  __suseconds_t tv_usec;
};

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_pp "extern int gettimeofday(struct timeval *restrict, void *restrict) __attribute__((nothrow, nonnull(1)));"
c_proto extern int gettimeofday(struct timeval * __tv, void * __tz);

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

c_fn OSSL_TIME ossl_time_now(void) {
  OSSL_TIME r;
  struct timeval t;
  if (gettimeofday(&t, ((void *)0)) < 0) {
    (ERR_new(), ERR_set_debug("crypto/time.c", 39, __func__), ERR_set_error)(2, (*__errno_location()), "calling gettimeofday()");
    return ossl_time_zero();
  }
  if (t.tv_sec <= 0)
    r.t = t.tv_usec <= 0 ? 0 : t.tv_usec * ((((uint64_t)1000000000) / 1000) / 1000);
  else
    r.t = ((uint64_t)t.tv_sec * 1000000 + t.tv_usec) * ((((uint64_t)1000000000) / 1000) / 1000);
  return r;
}

c_tu_end sourceTU

end OpenSSL.Crypto.Time
