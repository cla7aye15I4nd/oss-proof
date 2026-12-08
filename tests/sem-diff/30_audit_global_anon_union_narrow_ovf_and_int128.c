/* Regression tests for independent Claude audit findings (H1, M5, LOW):
 *   1. H1: Global struct with anonymous union (positional first-member & designated
 *      second-member init must NOT be zero-clobbered by inactive siblings!).
 *   2. Unnamed enum & typedef padding bitfields (`enum E : 2; const uint32_t : 3;`).
 *   3. `__builtin_{add,sub,mul}_overflow` writing to narrow `signed char` / `short`.
 *   4. `unsigned __int128` division/modulo & `__int128 <-> double` conversions.
 */
#include <stdint.h>
#include <stdbool.h>
#include <string.h>

struct anon_u {
  union {
    int i;
    char c[8];
  };
  int d;
};

static struct anon_u g1 = { 5, 2 };
static struct anon_u g2 = { .c = "curl", .d = 9 };

enum Color { C_RED = 0, C_GREEN = 1, C_BLUE = 2, C_WHITE = 3 };

struct pad_enum_bf {
  enum Color : 2;
  const uint32_t : 3;
  enum Color named : 2;
  int tail;
};

int main(void) {
  /* 1. H1: global anonymous union init must preserve active member */
  if (g1.i != 5 || g1.d != 2) return 1;
  if (strcmp(g2.c, "curl") != 0 || g2.d != 9) return 2;

  /* 2. Unnamed enum & const typedef padding bitfields */
  struct pad_enum_bf pb = { C_BLUE, 77 };
  if (pb.named != C_BLUE || pb.tail != 77) return 3;

  /* 3. __builtin_{add,sub,mul}_overflow into narrow signed char / short */
  signed char sc = 0;
  if (!__builtin_add_overflow(100, 50, &sc)) return 4;
  if (sc != (signed char)-106) return 5;
  if (__builtin_sub_overflow(10, 20, &sc)) return 6;
  if (sc != -10) return 7;
  short sh = 0;
  if (!__builtin_mul_overflow(300, 200, &sh)) return 8; /* 60000 > 32767 -> wraps to -5536 */
  if (sh != -5536) return 9;
  unsigned short ush = 0;
  if (__builtin_mul_overflow(300U, 200U, &ush)) return 10; /* 60000 fits u16 */
  if (ush != 60000U) return 11;
  if (!__builtin_mul_overflow(-1, 5U, &ush)) return 12; /* -5 < 0 overflows u16 */

  /* 4. u128 div/mod and i128 <-> double */
  unsigned __int128 big = ((unsigned __int128)1 << 100) + 123456789ULL;
  unsigned __int128 q = big / 1000000000ULL;
  unsigned __int128 r = big % 1000000000ULL;
  if (q * 1000000000ULL + r != big) return 13;

  __int128 neg = -((__int128)1 << 40);
  double dv = (double)neg;
  __int128 back = (__int128)dv;
  if (back != neg) return 14;

  return 0;
}
