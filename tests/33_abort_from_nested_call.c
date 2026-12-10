/* LIB-11: `abort` called below `main` with live stack and heap objects ends
 * the program abnormally (SIGABRT, reported as status 134). It is defined
 * termination, not undefined behaviour.
 */
#include <stdlib.h>

static int check(const int *v, int n) {
  int sum = 0;
  for (int i = 0; i < n; i++) sum += v[i];
  if (sum != 6) return sum;
  abort();
}

int main(void) {
  int stack[3] = {1, 2, 3};
  int *heap = (int *)malloc(sizeof(int));
  if (!heap) return 1;
  *heap = check(stack, 3);
  free(heap);
  return 2;
}
