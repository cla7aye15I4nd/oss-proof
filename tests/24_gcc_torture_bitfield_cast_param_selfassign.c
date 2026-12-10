/* Permanent GCC C-torture regression suite covering all 7 bugs caught during
 * the 1,136-test GCC-torture sweep + __builtin_*_overflow / __builtin_expect /
 * const-array global init:
 *   1. gcc-torture 921016-1.c: bitfield assignment expr value (C99 6.5.16p3)
 *   2. gcc-torture pr49768.c: unnamed padding bitfield `unsigned int : 1;`
 *   3. gcc-torture 20020216-1.c & 20100416-1.c: cast-narrowed const global inits
 *   4. gcc-torture 20000706-4.c & 20010118-1.c: address-taken function params
 *   5. gcc-torture 20000731-1.c: floating-point x++ / x--
 *   6. gcc-torture 20071219-1.c: struct self-assignment `b = b;` (memmove)
 *   7. __builtin_{add,sub,mul}_overflow (signed, unsigned, mixed) & __builtin_expect
 */
#include <stdint.h>
#include <stdbool.h>
#include <string.h>

static const signed char g_narrow_i8 = (signed char)0xffffffffU;
static const int64_t g_narrow_i64 = (int64_t)0xf000000000000000ULL;
static const char g_const_tbl[9] = "ABCDEFGH";

struct bf_pad {
  unsigned int : 1;
  signed int m : 11;
  unsigned int : 3;
  unsigned int u : 5;
};

struct pair_box {
  int a;
  long b;
  char tag[8];
};

static int mutate_param(int x, int delta) {
  int *p = &x;
  *p += delta;
  return x;
}

static double bump_double(double d) {
  double a = d++;
  double b = ++d;
  double c = d--;
  return a + b + c + d; /* 1.5 + 3.5 + 3.5 + 2.5 = 11.0 */
}

int main(void) {
  /* 1 & 2: unnamed bitfield padding + truncated signed bitfield assign value */
  struct bf_pad s = { 0, 0 };
  int rv = (s.m = 1081); /* 1081 mod 2048 -> signed 11-bit -967 */
  if (rv != -967 || s.m != -967) return 1;
  unsigned int uv = (s.u = 37); /* 37 mod 32 -> 5 */
  if (uv != 5 || s.u != 5) return 2;

  /* 3: cast-narrowed global initializers + const char[] string literal */
  if (g_narrow_i8 != -1) return 3;
  if (g_narrow_i64 != (-1152921504606846976LL)) return 4;
  if (g_const_tbl[0] != 'A' || g_const_tbl[7] != 'H' || g_const_tbl[8] != '\0') return 5;

  /* 4: address-taken parameter */
  if (mutate_param(19, 23) != 42) return 6;

  /* 5: floating-point ++ / -- */
  if (bump_double(1.5) != 11.0) return 7;

  /* 6: exact-overlap struct self-assignment (C99 6.5.16.1p3) */
  struct pair_box box = { 7, 99L, "curl" };
  box = box;
  if (box.a != 7 || box.b != 99L || strcmp(box.tag, "curl") != 0) return 8;

  /* 7: __builtin_{add,sub,mul}_overflow + __builtin_expect */
  int64_t r64 = 0;
  if (__builtin_mul_overflow((int64_t)1000000000LL, (int64_t)1000LL, &r64)) return 9;
  if (r64 != 1000000000000LL) return 10;
  if (!__builtin_mul_overflow((int64_t)10000000000LL, (int64_t)10000000000LL, &r64)) return 11;

  uint64_t u64 = 0;
  if (!__builtin_mul_overflow(UINT64_MAX, (uint64_t)2ULL, &u64)) return 12;
  if (u64 != UINT64_MAX - 1ULL) return 13;

  int32_t r32 = 0;
  if (!__builtin_add_overflow(INT32_MAX, 1, &r32)) return 14;
  if (r32 != INT32_MIN) return 15;
  if (!__builtin_sub_overflow(INT32_MIN, 1, &r32)) return 16;
  if (r32 != INT32_MAX) return 17;

  if (__builtin_expect(r32 == INT32_MAX, 1) != 1) return 18;
  return 0;
}
