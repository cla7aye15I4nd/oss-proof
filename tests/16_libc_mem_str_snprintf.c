#include <stdlib.h>
#include <string.h>
#include <stdio.h>

int main(void) {
  char *buf = (char *)calloc(16, 1);
  if (!buf) return 1;
  memcpy(buf, "abcdef", 7);
  /* overlapping memmove */
  memmove(buf + 2, buf, 5); /* "ababcde" */
  int l = (int)strlen(buf); /* 7 */
  int c1 = memcmp(buf, "ababcde", 7); /* 0 */
  int c2 = memcmp(NULL, NULL, 0);     /* 0 (C2y N3322) */
  int c3 = strncmp("a", "b", 100);    /* < 0 */
  char out[8];
  int n0 = snprintf(NULL, 0, "hello"); /* 5 */
  int n1 = snprintf(out, sizeof(out), "hello"); /* 5 */
  memset(buf, 'z', 4);
  int ok = (l == 7 && c1 == 0 && c2 == 0 && c3 < 0 && n0 == 5 && n1 == 5 && buf[0] == 'z' && out[0] == 'h');
  free(buf);
  free(NULL);
  return ok ? 55 : 2;
}
