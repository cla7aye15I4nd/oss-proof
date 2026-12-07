#include <stdint.h>

static int helper_val(int x) { return x + 2; }

struct cfg_g {
  unsigned int a : 3;
  int b : 3;
  int (*fn)(int);
  const char *label;
};

static int g_target = 12;
static int *g_fwd_ptr = &g_target;
static const int g_arr[4] = { 3, 4 };
static const struct cfg_g g_cfg = { 5, -2, helper_val, "ok" };

union g_u {
  int x;
  unsigned long y;
};
static const union g_u g_un = { .x = 9 };

static int next_count(void) {
  static int counter = 10;
  counter += 1;
  return counter;
}

int main(void) {
  int c1 = next_count(); /* 11 */
  int c2 = next_count(); /* 12 */
  int fv = g_cfg.fn(3);  /* 5 */
  /* 11 + 12 + 5 + 5 + (-2) + 3 + 4 + 0 + 9 + 12 + 2 = 61 */
  int s = c1 + c2 + fv + (int)g_cfg.a + g_cfg.b + g_arr[0] + g_arr[1] + g_arr[3] + g_un.x + *g_fwd_ptr;
  if (g_cfg.label[0] == 'o' && g_cfg.label[1] == 'k')
    s += 2;
  return s; /* 61 */
}
