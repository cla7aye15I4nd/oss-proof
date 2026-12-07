static int eval_sw(int x) {
  int acc = 0;
  switch (x) {
  case 1:
  case 2:
    acc += 10;
    /* fallthrough */
  default:
    acc += 5;
    /* non-final default fallthrough */
  case 3:
    acc += 2;
    {
      int inner = 1;
      acc += inner;
      if (x == 3)
        break;
    }
    acc += 1;
    break;
  case 4:
    switch (x - 2) {
    case 2: acc = 77; break;
    default: acc = 99; break;
    }
    break;
  }
  return acc;
}

int main(void) {
  int s = 0;
  /* eval_sw(1)=19, eval_sw(3)=3, eval_sw(9)=9, eval_sw(4)=77 => sum=108 */
  s += eval_sw(1);
  s += eval_sw(3);
  s += eval_sw(9);
  s += eval_sw(4);
  /* continue inside switch inside while */
  int i = 0;
  while (i < 5) {
    i++;
    switch (i) {
    case 2:
    case 4:
      continue;
    default:
      s += i;
      break;
    }
  }
  /* s = 108 + 1 + 3 + 5 = 117 */
  return s;
}
