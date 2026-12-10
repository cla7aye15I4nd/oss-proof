#include <stddef.h>

typedef int (*op_fn)(int, int);

static int add_fn(int a, int b) { return a + b; }
static int sub_fn(int a, int b) { return a - b; }

struct ops {
  op_fn f;
};

int main(void) {
  op_fn p = NULL;
  int r = 0;
  if (p == NULL) r += 1;
  p = add_fn;
  if (p != NULL) r += 2;
  if (p == add_fn) r += 4;
  if (p != sub_fn) r += 8;
  struct ops o = { sub_fn };
  r += p(10, 7);   /* +17 => 32 */
  r += o.f(20, 6); /* +14 => 46 */
  return r;
}
