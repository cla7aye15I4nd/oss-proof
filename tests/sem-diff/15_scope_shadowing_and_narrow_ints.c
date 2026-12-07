#include <stdint.h>

int main(void) {
  int x = 100;
  int outer_upd = 0;
  {
    int x = 7;
    outer_upd = x + 2;
    {
      int x = 1;
      outer_upd += x;
    }
    outer_upd += x; /* inner x=7 still intact => 17 */
  }
  unsigned char uc = (unsigned char)260; /* 4 */
  signed char sc = (signed char)-5;
  int promo = sc + 10; /* 5 */
  uint64_t u = (uint64_t)-1;
  u += 3ULL; /* wrap to 2 */
  /* 100 + 17 + 4 + 5 + 2 = 128 */
  return x + outer_upd + (int)uc + promo + (int)u;
}
