#include <stdbool.h>

int main(void) {
  double a = 0x1.8p+1; /* 3.0 */
  double b = 1.5;
  double c = (a + b) * 2.0 - 1.0; /* 8.0 */
  double d = c / 2.0;             /* 4.0 */
  double neg = -d;                /* -4.0 */

  float f1 = (float)d;            /* 4.0f */
  float f2 = f1 + 2.5f;           /* 6.5f */
  double up = (double)f2;         /* 6.5 */

  int r = 0;
  if (a > b && b < d && d == 4.0 && neg < 0.0 && up >= 6.5 && up != 6.0)
    r += 10;
  double neg_zero = -0.0;
  if (neg_zero)
    r += 100; /* must NOT run: -0.0 is falsy */
  if (d)
    r += 5;

  r += (int)up; /* +6 */
  int big = 42;
  bool flag = (bool)big;
  bool zflag = (bool)0;
  if (flag && !zflag)
    r += 3;
  return r; /* 10 + 5 + 6 + 3 = 24 */
}
