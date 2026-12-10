/* Regression test (c2lean constant folding): the initialiser of an object with
 * static storage duration is a constant expression (C17 6.6, 6.7.9p4) and every
 * operator in it is evaluated in the type of its operands after the usual
 * arithmetic conversions (C17 6.3.1.8): unsigned arithmetic is reduced modulo
 * 2^N (6.2.5p9), a conversion to floating point may lose precision (6.3.1.4).
 * The folder used to compute in one wide integer type and only reduce the
 * final value, so `(0u - 1) / 2` became 0 and `~0u >> 4` became 0xffffffff.
 */
#include <stdio.h>
unsigned g1 = (0u - 1) / 2;
unsigned long g2 = ~(unsigned long)0 >> 1;
unsigned g3 = ~0u >> 4;
int g4 = -7 / 2;
int g5 = -7 % 3;
unsigned g6 = (unsigned)-1 > 0;
long g7 = (long)(float)16777217;
int g8 = (unsigned char)300 + 1;
int g9 = (1u << 31) >> 31;
long g10 = 0x80000000u * 2;
int g11 = (int)0xFFFFFFFFu < 0;
unsigned long g12 = -1;
unsigned g13 = -1 < 0u;
long g14 = (0u - 1) + 0L;
unsigned short g15 = (unsigned short)-1 >> 1;
int g16 = (signed char)200 >> 1;
int main(void) {
  static unsigned s1 = (0u - 1) / 3;
  printf("%u %lu %u %d %d %u %ld %d %d %ld %d %lu %u %ld %u %d %u\n",
         g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, (unsigned)g15, g16, s1);
  return 0;
}
