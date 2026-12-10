/* Regression test (c2lean labels): GNU C `__label__` declares a label local to
 * a block, so one function can define the same label name several times
 * (here: once per use of a macro). Core-IR labels are per function and `goto`
 * takes the first match, so the second `goto out` jumped back to the first
 * `out:` and the function never terminated. Each label is now named by its
 * declaration.
 */
#include <stdio.h>
#define FIND(arr, n, v) ({ __label__ out; int r = -1; \
  for (int i = 0; i < n; i++) if (arr[i] == v) { r = i; goto out; } out: ; r; })
int main(void) {
  int a[4] = {1, 2, 3, 4};
  int y = 100;
  int x = FIND(a, 4, 3);
  y += FIND(a, 4, 2);
  printf("%d %d\n", x, y);
  return 0;
}
