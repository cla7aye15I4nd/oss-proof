/* Regression test (c2lean registers and stack objects): a scalar local is a
 * register unless its address is needed. The lvalue `_Generic(0, int: x) = 12`
 * needs it, which the lowering found only when it reached that statement: the
 * uses lowered before it (the initialiser, the read in the loop) went to the
 * register, the later ones to the stack object, and the second pass of the
 * loop read the stale 7 (sum 14 instead of 19). The function is now lowered
 * again with the local known to be a stack object.
 */
#include <stdio.h>
int main(void) {
  int x = 7, s = 0;
  for (int i = 0; i < 2; i++) {
    s += x;
    _Generic(0, int: x, default: x) = 12;
  }
  printf("%d %d\n", s, x);
  return 0;
}
