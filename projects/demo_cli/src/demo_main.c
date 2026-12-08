/* Reference minimal CLI program verified end-to-end by DemoCli. */

static int clamp_count(int n) {
  if (n < 0) {
    return 0;
  }
  if (n > 10) {
    return 10;
  }
  return n;
}

int main(int argc, char **argv) {
  (void)argv;
  int limit = clamp_count(argc);
  int i = 0;
  int acc = 0;
  while (i < limit) {
    acc = acc + i;
    i = i + 1;
  }
  return acc;
}
