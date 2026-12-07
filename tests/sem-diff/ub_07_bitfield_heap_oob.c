#include <stdlib.h>
struct bf {
  unsigned int a : 4;
  unsigned int b : 4;
};
int main(void) {
  struct bf *p = (struct bf *)calloc(1, sizeof(struct bf));
  if (!p) return 0;
  p[1].a = 3;
  free(p);
  return 0;
}
