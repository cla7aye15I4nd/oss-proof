import C99.DSL
import Nghttp3.Contract

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp3.Lib.Ratelim

open C99

c_spec_lib C99.Spec

c_tu_begin ratelimTU "lib/nghttp3_ratelim.c"

c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_typedef uint64_t nghttp3_tstamp;

c_typedef uint64_t nghttp3_duration;

c_struct nghttp3_ratelim {
  uint64_t burst;
  uint64_t rate;
  uint64_t tokens;
  uint64_t carry;
  nghttp3_tstamp ts;
};

c_typedef struct nghttp3_ratelim nghttp3_ratelim;

c_proto void nghttp3_ratelim_init(nghttp3_ratelim * rlim, uint64_t burst, uint64_t rate, nghttp3_tstamp ts);

c_proto int nghttp3_ratelim_drain(nghttp3_ratelim * rlim, uint64_t n, nghttp3_tstamp ts);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_fn static inline long long nghttp3_max_long_long_int(long long a, long long b) {
  return a < b ? b : a;
}

c_fn static inline long nghttp3_max_long_int(long a, long b) {
  return a < b ? b : a;
}

c_fn static inline int nghttp3_max_int(int a, int b) {
  return a < b ? b : a;
}

c_fn static inline short nghttp3_max_short_int(short a, short b) {
  return a < b ? b : a;
}

c_fn static inline signed char nghttp3_max_signed_char(signed char a, signed char b) {
  return a < b ? b : a;
}

c_fn static inline char nghttp3_max_char(char a, char b) {
  return a < b ? b : a;
}

c_fn static inline unsigned long long nghttp3_max_unsigned_long_long_int(unsigned long long a, unsigned long long b) {
  return a < b ? b : a;
}

c_fn static inline unsigned long nghttp3_max_unsigned_long_int(unsigned long a, unsigned long b) {
  return a < b ? b : a;
}

c_fn static inline unsigned int nghttp3_max_unsigned_int(unsigned int a, unsigned int b) {
  return a < b ? b : a;
}

c_fn static inline unsigned short nghttp3_max_unsigned_short_int(unsigned short a, unsigned short b) {
  return a < b ? b : a;
}

c_fn static inline unsigned char nghttp3_max_unsigned_char(unsigned char a, unsigned char b) {
  return a < b ? b : a;
}

c_fn static inline long long nghttp3_min_long_long_int(long long a, long long b) {
  return a < b ? a : b;
}

c_fn static inline long nghttp3_min_long_int(long a, long b) {
  return a < b ? a : b;
}

c_fn static inline int nghttp3_min_int(int a, int b) {
  return a < b ? a : b;
}

c_fn static inline short nghttp3_min_short_int(short a, short b) {
  return a < b ? a : b;
}

c_fn static inline signed char nghttp3_min_signed_char(signed char a, signed char b) {
  return a < b ? a : b;
}

c_fn static inline char nghttp3_min_char(char a, char b) {
  return a < b ? a : b;
}

c_fn static inline unsigned long long nghttp3_min_unsigned_long_long_int(unsigned long long a, unsigned long long b) {
  return a < b ? a : b;
}

c_fn static inline unsigned long nghttp3_min_unsigned_long_int(unsigned long a, unsigned long b) {
  return a < b ? a : b;
}

c_fn static inline unsigned int nghttp3_min_unsigned_int(unsigned int a, unsigned int b) {
  return a < b ? a : b;
}

c_fn static inline unsigned short nghttp3_min_unsigned_short_int(unsigned short a, unsigned short b) {
  return a < b ? a : b;
}

c_fn static inline unsigned char nghttp3_min_unsigned_char(unsigned char a, unsigned char b) {
  return a < b ? a : b;
}

c_fn void nghttp3_ratelim_init(nghttp3_ratelim * rlim, uint64_t burst, uint64_t rate, nghttp3_tstamp ts)
  requires valid(rlim) && disjoint_owned(rlim);
  modifies rlim;
  ensures initialized(rlim->burst) && initialized(rlim->rate) && initialized(rlim->tokens) && initialized(rlim->carry) && initialized(rlim->ts) && rlim->rate == rate && rlim->carry == 0 && rlim->ts == ts && rlim->tokens == rlim->burst;
{
  burst = nghttp3_min_unsigned_long_int((burst), (((18446744073709551615UL) / ((nghttp3_duration)(1000ULL * ((nghttp3_duration)(1000ULL * ((nghttp3_duration)(1000ULL * ((nghttp3_duration)1ULL))))))))));
  rlim->burst = burst;
  rlim->rate = rate;
  rlim->tokens = burst;
  rlim->carry = 0;
  rlim->ts = ts;
}

c_fn static void ratelim_update(nghttp3_ratelim * rlim, nghttp3_tstamp ts) {
  uint64_t d;
  uint64_t gain;
  uint64_t gps;
  if (ts >= rlim->ts) { } else { __assert_fail("ts >= rlim->ts", __FILE__, 49, __PRETTY_FUNCTION__); }
  if (ts == rlim->ts) {
    return;
  }
  d = ts - rlim->ts;
  rlim->ts = ts;
  if (rlim->rate <= ((18446744073709551615UL) - rlim->carry) / d) {
    gain = rlim->rate * d + rlim->carry;
    gps = gain / ((nghttp3_duration)(1000ULL * ((nghttp3_duration)(1000ULL * ((nghttp3_duration)(1000ULL * ((nghttp3_duration)1ULL)))))));
    if (gps < rlim->burst && rlim->tokens < rlim->burst - gps) {
      rlim->tokens += gps;
      rlim->carry = gain % ((nghttp3_duration)(1000ULL * ((nghttp3_duration)(1000ULL * ((nghttp3_duration)(1000ULL * ((nghttp3_duration)1ULL)))))));
      return;
    }
  }
  rlim->tokens = rlim->burst;
  rlim->carry = 0;
}

c_fn int nghttp3_ratelim_drain(nghttp3_ratelim * rlim, uint64_t n, nghttp3_tstamp ts)
  requires valid(rlim) && disjoint_owned(rlim);
  requires initialized(rlim->burst) && initialized(rlim->rate) && initialized(rlim->tokens) && initialized(rlim->carry) && initialized(rlim->ts);
  requires rlim->ts <= ts;
  modifies rlim;
  ensures (ret == 0 || ret == -1) && initialized(rlim->burst) && initialized(rlim->rate) && initialized(rlim->tokens) && initialized(rlim->carry) && initialized(rlim->ts) && rlim->ts == ts;
{
  ratelim_update(rlim, ts);
  if (rlim->tokens < n) {
    return -1;
  }
  rlim->tokens -= n;
  return 0;
}

c_tu_end ratelimTU

end Nghttp3.Lib.Ratelim
