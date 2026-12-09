/* Regression test (P0 c2lean + Step.lean resolveGoto):
 *  - `switch` with pre-case unreachable statement (must not execute!)
 *  - `switch` with nested `case` inside `if` and Duff's device `do { ... } while`
 *  - `goto` inside and across blocks with shadowed local variables
 */
#include <stdio.h>

static int side_hits = 0;
static int bump(void) { side_hits++; return 99; }

static int duff_sum(const int *src, int n) {
  int sum = 0;
  int count = (n + 3) / 4;
  switch (n % 4) {
    case 0: do { sum += *src++;
    case 3:      sum += *src++;
    case 2:      sum += *src++;
    case 1:      sum += *src++;
            } while (--count > 0);
  }
  return sum;
}

static int sw_nested(int k) {
  int r = 0;
  switch (k) {
    int skipped = bump();
    case 1:
      r += 10;
      if (0) {
        case 2:
          r += 20;
      }
      break;
    default:
      r = -1;
      break;
  }
  return r;
}

static int goto_shadow(void) {
  int x = 100;
  int acc = 0;
  {
    int x = 1;
  L_LOOP:
    acc += x;
    x++;
    if (x <= 3)
      goto L_LOOP;
  }
  /* outer x must still be 100; acc must be 1 + 2 + 3 = 6 */
  return x + acc;
}

int main(void) {
  int arr[6] = { 1, 2, 3, 4, 5, 6 };
  int d = duff_sum(arr, 6); /* 21 */
  int s1 = sw_nested(1);    /* 10 */
  int s2 = sw_nested(2);    /* 20 */
  int s3 = sw_nested(9);    /* -1 */
  int g = goto_shadow();    /* 106 */
  printf("%d %d %d %d %d %d\n", d, s1, s2, s3, g, side_hits);
  if (d != 21 || s1 != 10 || s2 != 20 || s3 != -1 || g != 106 || side_hits != 0)
    return 1;
  return 0;
}
