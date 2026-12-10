#include <stdatomic.h>

int main(void) {
  _Atomic(unsigned int) ref;
  __c11_atomic_init(&ref, 10u);
  unsigned int prev1 = __c11_atomic_fetch_add(&ref, 5u, __ATOMIC_RELAXED);
  unsigned int prev2 = __c11_atomic_fetch_sub(&ref, 3u, __ATOMIC_ACQ_REL);
  unsigned int cur = __c11_atomic_load(&ref, __ATOMIC_ACQUIRE);
  /* prev1=10, prev2=15, cur=12 => 37 */
  return (int)(prev1 + prev2 + cur);
}
