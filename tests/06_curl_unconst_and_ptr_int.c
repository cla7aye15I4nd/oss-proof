#include <stdint.h>
#include <stddef.h>

static void *unconst_ptr(const void *p) {
  return (void *)(uintptr_t)p;
}

int main(void) {
  int arr[4] = {10, 20, 30, 40};
  const int *cp = &arr[1];
  int *mp = (int *)unconst_ptr(cp);
  *mp = 25;
  int *end = &arr[4];
  ptrdiff_t d = end - mp; /* 3 */
  uintptr_t z = (uintptr_t)(void *)0;
  uintptr_t addr = (uintptr_t)mp;
  int ok = (z == 0 && addr != 0 && d == 3);
  return ok ? (arr[1] + (int)d) : 1; /* 28 */
}
