/* Regression test (c2lean scopes, ledger row E5): an object declared without an
 * initialiser has an indeterminate value each time its declaration is reached
 * (C17 6.2.4p6), also when a backward `goto` in the same block reaches it
 * again; using that value is undefined (6.3.2.1p2, J.2). The block was one
 * scope that the jump never left, so the value of the first pass survived and
 * the program printed 5. Compilers keep the value too; the model must not.
 */
#include <stdio.h>
int main(void) {
  int n = 0;
again:;
  int x;
  if (n == 0) { x = 5; n = 1; goto again; }
  printf("%d\n", x);
  return 0;
}
