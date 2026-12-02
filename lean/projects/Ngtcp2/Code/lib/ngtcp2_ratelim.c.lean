import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Ngtcp2.Ratelim

open C99

c_tu_begin sourceTU "lib/ngtcp2_ratelim.c"

c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_typedef uint64_t ngtcp2_tstamp;

c_typedef uint64_t ngtcp2_duration;

c_struct ngtcp2_ratelim {
  uint64_t burst;
  uint64_t rate;
  uint64_t tokens;
  uint64_t carry;
  ngtcp2_tstamp ts;
};

c_typedef struct ngtcp2_ratelim ngtcp2_ratelim;

c_proto void ngtcp2_ratelim_init(ngtcp2_ratelim * rlim, uint64_t burst, uint64_t rate, ngtcp2_tstamp ts);

c_proto int ngtcp2_ratelim_drain(ngtcp2_ratelim * rlim, uint64_t n, ngtcp2_tstamp ts);

c_pp "extern void __assert_fail(const char *, const char *, unsigned int, const char *) __attribute__((nothrow, noreturn));"
c_proto extern void __assert_fail(const char * __assertion, const char * __file, unsigned int __line, const char * __function);

c_fn static inline long long ngtcp2_max_long_long_int(long long a, long long b) {
  return a < b ? b : a;
}

c_fn static inline long ngtcp2_max_long_int(long a, long b) {
  return a < b ? b : a;
}

c_fn static inline int ngtcp2_max_int(int a, int b) {
  return a < b ? b : a;
}

c_fn static inline short ngtcp2_max_short_int(short a, short b) {
  return a < b ? b : a;
}

c_fn static inline signed char ngtcp2_max_signed_char(signed char a, signed char b) {
  return a < b ? b : a;
}

c_fn static inline char ngtcp2_max_char(char a, char b) {
  return a < b ? b : a;
}

c_fn static inline unsigned long long ngtcp2_max_unsigned_long_long_int(unsigned long long a, unsigned long long b) {
  return a < b ? b : a;
}

c_fn static inline unsigned long ngtcp2_max_unsigned_long_int(unsigned long a, unsigned long b) {
  return a < b ? b : a;
}

c_fn static inline unsigned int ngtcp2_max_unsigned_int(unsigned int a, unsigned int b) {
  return a < b ? b : a;
}

c_fn static inline unsigned short ngtcp2_max_unsigned_short_int(unsigned short a, unsigned short b) {
  return a < b ? b : a;
}

c_fn static inline unsigned char ngtcp2_max_unsigned_char(unsigned char a, unsigned char b) {
  return a < b ? b : a;
}

c_fn static inline long long ngtcp2_min_long_long_int(long long a, long long b) {
  return a < b ? a : b;
}

c_fn static inline long ngtcp2_min_long_int(long a, long b) {
  return a < b ? a : b;
}

c_fn static inline int ngtcp2_min_int(int a, int b) {
  return a < b ? a : b;
}

c_fn static inline short ngtcp2_min_short_int(short a, short b) {
  return a < b ? a : b;
}

c_fn static inline signed char ngtcp2_min_signed_char(signed char a, signed char b) {
  return a < b ? a : b;
}

c_fn static inline char ngtcp2_min_char(char a, char b) {
  return a < b ? a : b;
}

c_fn static inline unsigned long long ngtcp2_min_unsigned_long_long_int(unsigned long long a, unsigned long long b) {
  return a < b ? a : b;
}

c_fn static inline unsigned long ngtcp2_min_unsigned_long_int(unsigned long a, unsigned long b) {
  return a < b ? a : b;
}

c_fn static inline unsigned int ngtcp2_min_unsigned_int(unsigned int a, unsigned int b) {
  return a < b ? a : b;
}

c_fn static inline unsigned short ngtcp2_min_unsigned_short_int(unsigned short a, unsigned short b) {
  return a < b ? a : b;
}

c_fn static inline unsigned char ngtcp2_min_unsigned_char(unsigned char a, unsigned char b) {
  return a < b ? a : b;
}

c_fn void ngtcp2_ratelim_init(ngtcp2_ratelim * rlim, uint64_t burst, uint64_t rate, ngtcp2_tstamp ts) {
  burst = ngtcp2_min_unsigned_long_int((burst), (((18446744073709551615UL) / ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL))))))))));
  *rlim = (ngtcp2_ratelim){ burst, rate, burst, 0, ts };
}

c_fn static void ratelim_update(ngtcp2_ratelim * rlim, ngtcp2_tstamp ts) {
  uint64_t d;
  uint64_t gain;
  uint64_t gps;
  ((void)(sizeof(((ts >= rlim->ts) ? 1 : 0))), __c_stmt_expr({ if (ts >= rlim->ts) { } else __assert_fail("ts >= rlim->ts", __FILE__, 48, __PRETTY_FUNCTION__); }));
  if (ts == rlim->ts) {
    return;
  }
  d = ts - rlim->ts;
  rlim->ts = ts;
  if (rlim->rate <= ((18446744073709551615UL) - rlim->carry) / d) {
    gain = rlim->rate * d + rlim->carry;
    gps = gain / ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL)))))));
    if (gps < rlim->burst && rlim->tokens < rlim->burst - gps) {
      rlim->tokens += gps;
      rlim->carry = gain % ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)(1000ULL * ((ngtcp2_duration)1ULL)))))));
      return;
    }
  }
  rlim->tokens = rlim->burst;
  rlim->carry = 0;
}

c_fn int ngtcp2_ratelim_drain(ngtcp2_ratelim * rlim, uint64_t n, ngtcp2_tstamp ts) {
  ratelim_update(rlim, ts);
  if (rlim->tokens < n) {
    return -1;
  }
  rlim->tokens -= n;
  return 0;
}

c_tu_end sourceTU

end Ngtcp2.Ratelim
