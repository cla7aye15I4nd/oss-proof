/* bytes.c -- reference C for the worked example project (`Example`). */

unsigned max_u(unsigned a, unsigned b) {
  return a > b ? a : b;
}

void fill(unsigned char *dst, unsigned long n, unsigned char v) {
  unsigned long i;
  for (i = 0; i < n; i++)
    dst[i] = v;
}
