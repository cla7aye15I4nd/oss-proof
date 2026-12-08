#include <stdlib.h>
int main(void) {
  int *p = (int *)malloc(sizeof(int));
  if (!p) return 0;
  *p = 7;
  free(p);
  free(p);
  return 0;
}
