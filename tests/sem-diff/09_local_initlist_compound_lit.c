#include <stddef.h>

struct s_pair {
  int a;
  int b;
};

struct s_uwrap {
  union {
    double d;
    int i;
  } u;
  int tag;
};

static const char g_msg[6] = "hello";
static const struct s_uwrap g_uwrap = { { 0 }, 7 };

int main(void) {
  int arr[4] = { 10 };
  struct s_pair p = { 3, 10 };
  struct s_pair q = (struct s_pair){ p.a + 1, p.b + 2 };
  unsigned int diff = (unsigned int)(q.b - q.a);
  int len1 = (int)(sizeof("hello") - 1);
  int len2 = (int)(sizeof(g_msg) - 1);
  /* 10 + 0 + 8 + 5 + 5 + 7 = 35 (exact C99/DSL/Smoke.lean sem5_run_all) */
  return arr[0] + arr[3] + (int)diff + len1 + len2 + g_uwrap.tag;
}
