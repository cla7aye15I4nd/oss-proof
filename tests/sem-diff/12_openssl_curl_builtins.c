#include <stdint.h>
#include <stdbool.h>

int main(void) {
  int s = 0;
  if (__builtin_expect(1L, 1L))
    s += 1;
  s += __builtin_ctz(8u);          /* +3 => 4 */
  s += __builtin_ctzl(16UL);       /* +4 => 8 */
  s += __builtin_clz(1u << 28);    /* +3 => 11 */
  s += __builtin_popcountl(0x55UL);/* +4 => 15 */

  uint64_t sw = __builtin_bswap64(0x0102030405060708ULL);
  if (sw == 0x0807060504030201ULL)
    s += 5; /* 20 */

  int out = 0;
  bool ov1 = __builtin_add_overflow(10, 20, &out);
  if (!ov1 && out == 30) s += 3; /* 23 */
  bool ov2 = __builtin_add_overflow(2147483647, 1, &out);
  if (ov2) s += 4; /* 27 */
  bool ov3 = __builtin_sub_overflow(50, 8, &out);
  if (!ov3 && out == 42) s += 5; /* 32 */
  bool ov4 = __builtin_mul_overflow(100000, 100000, &out);
  if (ov4) s += 6; /* 38 */
  __builtin_prefetch(&out);
  return s; /* 38 */
}
