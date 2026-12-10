/* Regression test (c2lean temporaries): identifiers that begin with `__` are
 * reserved (C17 7.1.3) but library code uses them (`__tmp`, `__tz`). The
 * translator told its own temporaries `__t<N>` from C locals by the prefix
 * `__t`, moved such locals to function level and so merged two locals of
 * different types in sibling blocks into one. Generated temporaries are now
 * tracked as a set.
 */
#include <stdio.h>
int main(void) {
  long r = 0;
  { char __tmp = 100; r += __tmp; }
  { long __tmp = 100000; r += __tmp; }
  long z = ({ long __tz = 1L << 40; __tz; }) + ({ char __tz = 3; __tz; });
  printf("%ld %ld\n", r, z);
  return 0;
}
