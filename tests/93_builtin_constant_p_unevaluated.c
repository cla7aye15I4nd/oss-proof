/* Regression test (c2lean builtins): the operand of `__builtin_constant_p` is
 * not evaluated (GCC manual, "Other Builtins"). It was lowered to a call with
 * an evaluated argument, so `bump()` ran (the program printed 0 0 0 3 3), and
 * the answer was 0 for constant expressions and literals too.
 */
#include <stdio.h>
static int calls;
static int bump(void) { return ++calls; }
enum { K = 4 };
int main(void) {
  int a = __builtin_constant_p(bump());
  int b = __builtin_constant_p(K * 3 + sizeof(int));
  int c = __builtin_constant_p("text");
  int d = __builtin_constant_p(bump() + 1) ? 100 : bump();
  printf("%d %d %d %d %d\n", a, b, c, d, calls);
  return 0;
}
