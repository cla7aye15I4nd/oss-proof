#include <stdio.h>

struct BF {
  unsigned a : 3;
  unsigned b : 5;
};

struct Arr {
  int a[2];
};

static struct Arr make_arr(void) {
  struct Arr t = { { 11, 22 } };
  return t;
}

int main(void) {
  struct BF s;
  s.a = 5;
  int v1 = (int)s.a; /* 5, even though s.b is uninitialized */

  char out[32];
  char nonul[3] = { 'a', 'b', 'c' };
  int r1 = snprintf(out, sizeof(out), "%d %.*s %.*s %% %p", 42, 3, nonul, 0, (const char *)0, (void *)out);
  int v2 = make_arr().a[1]; /* 22 */
  return (r1 >= 0 && v1 == 5 && v2 == 22) ? 41 : 1;
}
