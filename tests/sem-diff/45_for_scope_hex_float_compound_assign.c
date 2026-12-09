/* Regression test (P0 c2lean):
 *  - `for`-init scope isolation & sequential `for` loops with different types
 *  - C99 hexadecimal floating-point literals (f64 and f32)
 *  - mixed-type `CompoundAssignOperator` (`int += double`, `unsigned char += int`)
 *  - `FloatingToBoolean` and `PointerToBoolean` implicit casts
 *  - `const` struct field with mutable sibling, and `const` compound literal in loop
 *  - narrow integer `++` promotion (`signed char` 127 -> -128 without signed overflow)
 */
#include <stdio.h>

struct Mix {
  const int c;
  int m;
};

static int read_const(const int *p) { return *p; }

int main(void) {
  int x = 11;
  int sum = 0;
  for (int x = 0; x < 4; x++) {
    sum += read_const(&(const int){ x });
  }
  if (x != 11) return 1;

  double acc = 0.0;
  for (double x = 0x1p-1; x < 0x1.8p+1; x += 0x1p-1) {
    acc += x;
  }
  /* 0.5 + 1.0 + 1.5 + 2.0 + 2.5 = 7.5 */
  float f32v = 0x1.8p+1f; /* 3.0f */
  int mix = 1;
  mix += 1.5; /* 2 */
  unsigned char uc = 250;
  uc += 10; /* 4 */

  _Bool fb = 0.5;
  _Bool fz = 0.0;
  _Bool pb = &x;
  _Bool pz = (int *)0;

  signed char sc = 127;
  sc++; /* promotes to int -> 128 -> wraps to -128 in signed char */

  struct Mix st = { 7, 8 };
  st.m = 9;

  printf("%d %d %d %.1f %.1f %d %u %d %d %d %d %d %d\n",
         x, sum, (int)acc, acc, (double)f32v, mix, (unsigned)uc,
         (int)fb, (int)fz, (int)pb, (int)pz, (int)sc, st.c + st.m);

  if (sum != 6) return 2;
  if (acc != 7.5) return 3;
  if (f32v != 3.0f) return 4;
  if (mix != 2 || uc != 4) return 5;
  if (!fb || fz || !pb || pz) return 6;
  if (sc != -128) return 7;
  if (st.c != 7 || st.m != 9) return 8;
  return 0;
}
