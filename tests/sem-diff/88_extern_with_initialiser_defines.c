/* Regression test (c2lean linkage): a file-scope declaration with an
 * initialiser is a definition even when it says `extern` (C17 6.9.2p1). The
 * translator skipped every `extern` object, so `e` was undefined at link time.
 */
#include <stdio.h>
extern int e = 5;
extern const char msg[] = "ok";
int main(void) {
  e += 1;
  printf("%d %s\n", e, msg);
  return 0;
}
