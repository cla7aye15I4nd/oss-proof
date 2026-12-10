/* Regression test (P0-1): casting a freed pointer through `uintptr_t` and back
 * to a pointer type must trap as UB (PTR-10 / PTR-19), not silently resurrect
 * dead provenance.
 */
#include <stdint.h>
#include <stdlib.h>

int main(void) {
  int *p = malloc(sizeof(int));
  if (!p) return 0;
  *p = 7;
  free(p);
  int *q = (int *)(uintptr_t)p;
  return *q;
}
