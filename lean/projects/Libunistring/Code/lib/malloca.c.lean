import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace Libunistring.Lib.Malloca

open C99

c_tu_begin sourceTU "lib/malloca.c"


c_typedef unsigned long size_t;

c_pp "extern void * malloc(size_t) __attribute__((nothrow, malloc));"
c_proto extern void * malloc(size_t __size);

c_pp "extern void free(void *) __attribute__((nothrow));"
c_proto extern void free(void * __ptr);

c_pp "extern void abort(void) __attribute__((nothrow, cold, noreturn));"
c_proto extern void abort(void);

c_typedef unsigned long uintptr_t;

c_proto extern void libunistring_freea(void * p);

c_pp "extern void * libunistring_mmalloca(size_t) __attribute__((malloc, alloc_size(1)));"
c_proto extern void * libunistring_mmalloca(size_t n);

c_enum {
  sa_alignment_long = (__alignof(long)),
  sa_alignment_double = (__alignof(double)),
  sa_alignment_longlong = (__alignof(long long)),
  sa_alignment_longdouble = (__alignof(long double)),
  sa_alignment_max = 16
};

c_typedef long idx_t;

c_typedef unsigned char small_t;

c_fn void * libunistring_mmalloca(size_t n) {
  uintptr_t alignment2_mask = 2 * sa_alignment_max - 1;
  int plus = (sizeof(small_t)) + alignment2_mask;
  idx_t nplus;
  if (!__builtin_add_overflow((n), (plus), (&nplus)) && !((1) != 0 && ((9223372036854775807L) < (18446744073709551615UL) ? (9223372036854775807L) : (18446744073709551615UL) - 1) / (1) < (nplus))) {
    char * mem = (char *)malloc(nplus);
    if (mem != ((void *)0)) {
      uintptr_t umem = (uintptr_t)mem;
      uintptr_t umemplus;
      __builtin_add_overflow((umem), ((sizeof(small_t)) + sa_alignment_max - 1), (&umemplus));
      idx_t offset = (umemplus - umemplus % (2 * sa_alignment_max) + sa_alignment_max - umem);
      void * p = mem + offset;
      small_t * sp = p;
      sp[-1] = offset;
      return p;
    }
  }
  return ((void *)0);
}

c_fn void libunistring_freea(void * p) {
  uintptr_t u = (uintptr_t)p;
  if (u & (sa_alignment_max - 1)) {
    abort();
  }
  if (u & sa_alignment_max) {
    char * cp = p;
    small_t * sp = p;
    void * mem = cp - sp[-1];
    free(mem);
  }
}

c_tu_end sourceTU

end Libunistring.Lib.Malloca
