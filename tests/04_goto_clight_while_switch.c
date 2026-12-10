int main(void) {
  int x = 0;
  int acc = 0;
  /* 1. goto into while loop, then continue, then break, then post-loop stmt */
  goto enter_loop;
  while (x < 10) {
    acc += 100;
  enter_loop:
    x++;
    if (x == 2)
      continue;
    acc += x;
    if (x == 3)
      break;
  }
  /* iter1: x=1, acc=1; iter2: acc=101, x=2 -> continue; iter3: acc=201, x=3, acc=204 -> break */
  acc -= 200; /* 4 */

  /* 2. goto directly into a switch case, fallthrough to next case, break, then outer stmt */
  int sw = 0;
  goto inside_case;
  switch (sw) {
  case 0:
    acc += 50;
  inside_case:
    acc += 10;
  case 1:
    acc += 20;
    break;
  default:
    acc += 99;
    break;
  }
  /* acc = 4 + 10 + 20 = 34 */
  acc += 7;
  return acc; /* 41 */
}
