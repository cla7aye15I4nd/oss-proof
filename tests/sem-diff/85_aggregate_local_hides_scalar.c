/* Regression test (c2lean locals): an identifier declared in an inner block
 * hides the outer one until the block ends (C17 6.2.1p4). A scalar local is a
 * register in Core-IR, an aggregate lives in a stack block; the choice was made
 * per name when each declaration was reached, so after an inner aggregate `x`
 * the outer scalar `x` (set as a register) was read through an address.
 */
#include <stdio.h>
static int f(int p) {
  { int p2[2] = {1, 2}; (void)p2; }
  { struct { int a; } p; p.a = 3; (void)p; }
  return p;
}
int main(void) {
  int x = 5;
  { struct { int a; } x; x.a = 1; if (x.a != 1) return 2; }
  int y = 7;
  { int y[2] = {1, 2}; if (y[1] != 2) return 3; }
  printf("%d %d %d\n", x, y, f(9));
  return (x - 5) + (y - 7);
}
