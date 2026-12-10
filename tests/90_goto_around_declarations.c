/* Regression test (c2lean scopes, ledger row E5): the scope that a declaration
 * without initialiser opens after a label must leave every defined program as
 * it was: an object assigned after each pass, a forward jump over a
 * declaration into its scope (C17 6.8.6.1p1 forbids that only for variably
 * modified types), an initialised object after a label, and a label inside
 * the new scope reached from before it.
 */
#include <stdio.h>
static int retry(int limit) {
  int tries = 0, sum = 0;
again:;
  int x;
  int arr[2];
  x = tries * 10;
  arr[1] = x + 1;
  sum += arr[1];
  if (++tries < limit) goto again;
  return sum;
}
static int forward(int c) {
  int r = 1;
start:
  if (c > 2) goto tail;
  int y;
  y = c * 3;
  r += y;
tail:
  y = 4;
  r += y;
  if (c++ < 1) goto start;
  return r;
}
static int inited(int n) {
  int acc = 0;
top:;
  int k = n * 2;
  acc += k;
  if (--n > 0) goto top;
  return acc;
}
int main(void) {
  printf("%d %d %d %d\n", retry(3), forward(0), forward(5), inited(3));
  return 0;
}
