/* Regression test (c2lean builtins): `__builtin_assume(c)` checks `c` when it
 * has no side effects and does not evaluate it otherwise (so `side()` is not
 * called and the register local `x` is not incremented);
 * `__builtin_ia32_pause()` has no effect on the execution. Both were calls of
 * functions without a rule: undefined behaviour in the model.
 */
#include <stdio.h>
static int calls;
static int side(void) { return ++calls; }
int main(void) {
  int x = 5;
  __builtin_assume(x > 0);
  __builtin_assume(side() > 0);
  __builtin_assume(x++ > 0);
  __builtin_ia32_pause();
  printf("%d %d\n", x, calls);
  return 0;
}
