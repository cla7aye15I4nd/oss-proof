/* Regression test (c2lean floating constants): a decimal floating constant
 * beyond the range of its type is converted to the nearest representable value
 * or the larger or smaller one next to it (C17 6.4.4.2p3); Clang gives infinity
 * and prints the value as `+Inf` in its AST dump. The translator stripped the
 * `f` as a suffix, failed to parse the rest and used 0.0.
 */
#include <stdio.h>
int main(void) {
  double d = 1e999;
  float f = 1e40f;
  double n = -1e999;
  printf("%d %d %d\n", d > 1e308, f > 1e38f, n < -1e308);
  return 0;
}
