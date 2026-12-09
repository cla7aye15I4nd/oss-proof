/* Regression test: goto label placed immediately before the first `case`
 * inside a `switch` statement (as in curl's `lib/mqtt.c:mqtt_read_publish`).
 * `c2lean` must keep the label inside the `switch` so `break` unwinds the switch.
 */
#include <stdio.h>

static int step_state(int st, int pkt) {
  int out = 0;
  switch (st) {
  LBL_FIRST:
  case 1:
    out += 10;
    if (pkt == 2)
      break;
    out += 5;
    break;
  case 2:
    out += 100;
    if (pkt == 1 || pkt == 2) {
      goto LBL_FIRST;
    }
    out += 1;
    break;
  default:
    out = -1;
    break;
  }
  return out;
}

int main(void) {
  int a = step_state(1, 0);
  int b = step_state(2, 1);
  int c = step_state(2, 2);
  int d = step_state(2, 0);
  printf("%d %d %d %d\n", a, b, c, d);
  return (a == 15 && b == 115 && c == 110 && d == 101) ? 0 : 1;
}
