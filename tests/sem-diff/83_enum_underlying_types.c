/* Regression test (c2lean enumerations): the integer type compatible with an
 * enumerated type is implementation-defined (C17 6.7.2.2p4). Clang on x86-64
 * uses `unsigned int`, or `int` when an enumerator is negative, widens to a
 * 64-bit type when a value does not fit (a GNU extension), and takes the
 * narrowest type for `__attribute__((packed))`. The translator knew only the
 * two 32-bit types, and only for enumerations declared at file scope.
 */
#include <stdio.h>
enum Big { BA = 1, BB = 0x100000000 };
enum Neg { NA = -1, NB = 5 };
enum __attribute__((packed)) Pk { P1, P2 };
enum __attribute__((packed)) PkNeg { Q1 = -100, Q2 = 100 };
enum U { UA, UB_ = 0x80000000 };
struct S { char c; enum Pk p; enum Big b; };
static long widen_block_enum(void) {
  enum { LA = -2, LB = 1 } v = LA;
  enum Named { NN = -3 } w = NN;
  return (long)v * 10 + (long)w;
}
int main(void) {
  enum Big e = BB;
  enum Neg n = NA;
  enum Pk arr[3] = {P2, P1, P2};
  enum PkNeg q = Q1;
  struct S s = {1, P2, BB};
  long wn = n, wq = q;
  printf("%zu %zu %zu %zu %zu %zu\n", sizeof(enum Big), sizeof(enum Neg), sizeof(enum Pk), sizeof(enum PkNeg), sizeof(struct S), sizeof(arr));
  printf("%d %d %d %d %ld %ld %ld\n", e == 0x100000000, n < 0, s.b == BB, (enum U)UB_ > 0, wn, wq, widen_block_enum());
  return 0;
}
