#include <stdlib.h>
int main(void) {
  int *p = (int *)malloc(2 * sizeof(int));
  if (!p) return 0;
  free(p + 1);
  return 0;
}
