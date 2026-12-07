int main(void) {
  int sum = 0;
  for (int i = 0; i < 10; i++) {
    if ((i & 1) == 0)
      continue;
    sum += i;
  }
  /* sum = 1 + 3 + 5 + 7 + 9 = 25 */
  int j = 0;
  do {
    j++;
    if (j == 3)
      continue;
    sum += j;
  } while (j < 5);
  /* + 1 + 2 + 4 + 5 = 12 => total 37 */
  return sum;
}
