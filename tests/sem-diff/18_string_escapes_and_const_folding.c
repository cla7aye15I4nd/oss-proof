#include <stddef.h>
#include <stdint.h>
#include <limits.h>

/* Exact OpenSSL stack.c / params.c global constant folding patterns */
static const int g_max_nodes =
    (SIZE_MAX / sizeof(void *) < (size_t)INT_MAX) ? 1 : 23;
static const int g_logic = (0 || 1) + (1 && 1) + (0 && 1);

static int sw_sizeof(size_t sz) {
  switch (sz) {
  case sizeof(int): return 10;
  case sizeof(long): return 20;
  default: return 0;
  }
}

int main(void) {
  const char *s = "a\00012??/z";
  int ok = (s[0] == 'a' && s[1] == '\0' && s[2] == '1' && s[3] == '2' && s[4] == '?' && s[5] == '?' && s[6] == '/' && s[7] == 'z');
  return ok ? (g_max_nodes + g_logic + sw_sizeof(sizeof(long))) : 1; /* 23 + 2 + 20 = 45 */
}
