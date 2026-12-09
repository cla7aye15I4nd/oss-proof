/* LIB-11: `exit` called three frames below `main` ends the program with its
 * argument. Stack objects of every caller and a heap object are still live,
 * nothing after the call runs, and `main` never returns.
 */
#include <stdlib.h>
#include <string.h>

struct acc {
  int sum;
  char tag[8];
};

static void leaf(struct acc *a, int *heap, int depth) {
  int local[4] = {1, 2, 3, 4};
  a->sum += local[depth & 3] + heap[depth];
  if (depth == 2)
    exit(a->sum + (int)strlen(a->tag)); /* 10 + 6 + 8 + 10 + 3 */
  leaf(a, heap, depth + 1);
  a->sum = 1000; /* not reached */
}

static int middle(int *heap) {
  struct acc a;
  a.sum = 10;
  memcpy(a.tag, "abc", 4);
  leaf(&a, heap, 0);
  return 99; /* not reached */
}

int main(void) {
  int *heap = (int *)malloc(3 * sizeof(int));
  if (!heap) return 1;
  heap[0] = 5;
  heap[1] = 6;
  heap[2] = 7;
  int r = middle(heap);
  free(heap);
  return r;
}
