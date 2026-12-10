#include <stdio.h>

int main(void) {
  char out[16];
  char nonul[2] = { 'x', 'y' };
  /* UB (LIB-5 / G1): %s reads past non-NUL-terminated buffer */
  int n = snprintf(out, sizeof(out), "%s", nonul);
  return n;
}
