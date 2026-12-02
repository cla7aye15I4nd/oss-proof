import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Nghttp2.Lib.Time

open C99

c_tu_begin timeTU "lib/nghttp2_time.c"

c_typedef unsigned long __uint64_t;

c_typedef long __time_t;

c_typedef int __clockid_t;

c_typedef long __syscall_slong_t;

c_typedef __clockid_t clockid_t;

c_typedef __time_t time_t;

c_struct timespec {
  __time_t tv_sec;
  __syscall_slong_t tv_nsec;
};

c_typedef __uint64_t uint64_t;

c_proto uint64_t nghttp2_time_now_sec(void);

c_proto uint64_t nghttp2_time_now(void);

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

c_pp "extern int clock_gettime(clockid_t, struct timespec *) __attribute__((nothrow, nonnull(2)));"
c_proto extern int clock_gettime(clockid_t __clock_id, struct timespec * __tp);

c_fn static uint64_t time_now(void) {
  time_t t = time(((void *)0));
  if (t == -1) {
    return 0;
  }
  return (uint64_t)t * 1000000000;
}

c_fn uint64_t nghttp2_time_now_sec(void) {
  return nghttp2_time_now() / 1000000000;
}

c_fn uint64_t nghttp2_time_now(void) {
  struct timespec tp;
  int rv = clock_gettime(1, &tp);
  if (rv == -1) {
    return time_now();
  }
  return (uint64_t)tp.tv_sec * 1000000000 + (uint64_t)tp.tv_nsec;
}

c_tu_end timeTU

end Nghttp2.Lib.Time
