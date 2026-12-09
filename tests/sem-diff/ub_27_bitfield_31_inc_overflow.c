/* Regression test (P0 c2lean): C17 6.3.1.1p2 promotes a 31-bit unsigned
 * bitfield to signed `int` (`i32`); incrementing `0x7fffffff` overflows `int`
 * (INT-1 UB).
 */
struct BF {
  unsigned a : 31;
};

int main(void) {
  struct BF s = { 0x7fffffffU };
  s.a++;
  return (int)s.a;
}
