#include <string.h>

static int compute(int x) {
  int y = ({
    int t = x + 3;
    t * 2;
  });
  ({
    if (x > 0)
      y += 4;
  });
  const char *fn = __func__;
  return y + (int)strlen(fn); /* (5+3)*2 + 4 + 7 = 27 */
}

int main(void) {
  return compute(5);
}
