/* Regression test (c2lean statement expressions): the value of a statement
 * expression is its last expression statement, which may carry a label
 * (`({ …; out: r; })`, the usual shape of a search macro with `__label__`).
 * The translator rejected it ("AST node `LabelStmt` missing `type`").
 */
#include <stdio.h>
#define FIND(arr, n, v) ({ __label__ out; int r = -1; \
  for (int i = 0; i < n; i++) if (arr[i] == v) { r = i; goto out; } out: r; })
int main(void) {
  int a[4] = {1, 2, 3, 4};
  int x = FIND(a, 4, 3);
  int y = FIND(a, 4, 2);
  int z = FIND(a, 4, 9);
  printf("%d %d %d\n", x, y, z);
  return 0;
}
