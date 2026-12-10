/* Regression test (c2lean loops): a `for` or `do` loop whose body has a
 * `continue` is lowered with a generated flag that is set where the loop
 * statement begins. A `goto` to a label inside the body (C17 6.8.6.1) jumps
 * over that, and the next pass read the flag unset: the model reported
 * undefined behaviour where C defines the program. The flag now reads 0 when
 * the loop is entered through a label, so the pass after the jump runs the
 * increment (`for`) or the condition (`do`) as C does. A `switch` whose `case`
 * label is inside such a loop (Duff's device) enters it the same way.
 */
#include <stdio.h>
static int into_for(int start) {
  int i = start, r = 0;
  if (start) goto inside;
  for (i = 0; i < 5; i++) {
    if (i == 1) continue;
inside:
    r += i;
  }
  return r;
}
static int into_do(int n) {
  int r = 0;
  goto mid;
  do {
    r += 10;
mid:
    r += 1;
    if (r > 30) continue;
  } while (--n > 0);
  return r;
}
static int twice(int k) {
  int i = 0, r = 0;
again:
  if (k == 2) goto body;
  for (i = 0; i < 3; i++) {
    if (i == 2) continue;
body:
    r += 10 + i;
  }
  if (k++ < 2) goto again;
  return r;
}
static int duff(int n) {
  int r = 0, i = 0;
  switch (n & 3) {
  case 0: do { r += 1;
  case 3:      r += 10;
  case 2:      if (r > 1000) continue;
               r += 100;
  case 1:      r += 1000;
          } while (++i < 3);
  }
  return r;
}
static int switch_into_for(int n) {
  int r = 0, i = 0;
  switch (n) {
  case 0:
    for (i = 0; i < 4; i++) {
      if (i == 1) continue;
  case 1:
      r += i + 1;
    }
  }
  return r;
}
int main(void) {
  printf("%d %d %d %d\n", into_for(0), into_for(3), into_do(3), twice(1));
  printf("%d %d %d %d %d %d\n", duff(0), duff(1), duff(2), duff(3),
         switch_into_for(0), switch_into_for(1));
  return 0;
}
