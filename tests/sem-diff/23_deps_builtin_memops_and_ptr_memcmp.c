/* Full 15-dep curl stack idioms: __builtin_memcpy/memset/memmove + PNVI memcmp on pointer repr bytes. */
#include <string.h>

int main(void) {
  unsigned char buf[16];
  unsigned char dst[16];
  int x = 11, y = 22;
  int *p1 = &x;
  int *p2 = &x;
  int *p3 = &y;

  __builtin_memset(buf, 0x41, 16);
  buf[3] = 0x5A;
  __builtin_memcpy(dst, buf, 16);
  __builtin_memmove(dst + 2, dst, 8);
  if (dst[0] != 0x41 || dst[5] != 0x5A) return 1;
  if (memcmp(&p1, &p2, sizeof(p1)) != 0) return 2;
  if (memcmp(&p1, &p3, sizeof(p1)) == 0) return 3;
  return 0;
}
