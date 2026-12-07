#include <stdbool.h>
#include <stdint.h>

struct bf_cross {
  unsigned int lo : 4;
  unsigned int mid : 12;
  unsigned int hi : 8;
  int neg2 : 2;
  bool flag : 1;
  unsigned int : 0;
  unsigned int aligned_bit : 1;
};

int main(void) {
  struct bf_cross b;
  b.lo = 0xA;
  b.mid = 0xBC3;
  b.hi = 0xDE;
  b.neg2 = 3;
  b.flag = 2;
  b.aligned_bit = 1;

  /* Exact regression from fix/bitfield-precedence: overwrite 12-bit cross-byte
     field at shift 4 without corrupting lo (0xA) or hi (0xDE). */
  b.mid = 0x567;
  b.lo += 1;

  int ok = 1;
  if (b.lo != 0xB) ok = 0;
  if (b.mid != 0x567) ok = 0;
  if (b.hi != 0xDE) ok = 0;
  if (b.neg2 != -1) ok = 0;
  if (b.flag != 1) ok = 0;
  if (b.aligned_bit != 1) ok = 0;
  return ok ? 42 : 1;
}
