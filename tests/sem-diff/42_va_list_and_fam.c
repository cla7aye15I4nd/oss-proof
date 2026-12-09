#include <stdarg.h>
#include <stdlib.h>
#include <string.h>

struct fam_pkt {
  int len;
  unsigned char data[];
};

static int sum_v(int n, va_list ap) {
  int total = 0;
  for (int i = 0; i < n; i++) {
    total += va_arg(ap, int);
  }
  return total;
}

static int sum_twice(int n, ...) {
  va_list ap, ap2;
  va_start(ap, n);
  va_copy(ap2, ap);
  int a = sum_v(n, ap);
  int b = sum_v(n, ap2);
  va_end(ap2);
  va_end(ap);
  return a + b;
}

static int mixed_va(int tag, ...) {
  va_list ap;
  va_start(ap, tag);
  int x = va_arg(ap, int);
  long y = va_arg(ap, long);
  const char *s = va_arg(ap, const char *);
  double d = va_arg(ap, double);
  va_end(ap);
  return x + (int)y + (int)strlen(s) + (int)d;
}

int main(void) {
  /* G3: real va_list / va_copy / helper passing. */
  int s1 = sum_twice(3, 10, 20, 12);
  if (s1 != 84) return 1;
  int s2 = mixed_va(1, 5, 10L, "hello", 3.5);
  if (s2 != 23) return 2;

  /* C99 heap flexible array member + zero-length memmove/memset. */
  struct fam_pkt *p = (struct fam_pkt *)malloc(sizeof(struct fam_pkt) + 4);
  if (!p) return 3;
  p->len = 4;
  p->data[0] = 1;
  p->data[1] = 2;
  p->data[2] = 3;
  p->data[3] = 4;
  if (memmove(p->data, p->data, 0) != p->data) { free(p); return 4; }
  if (memset(p->data, 0x55, (size_t)0) != p->data) { free(p); return 5; }
  int sum = p->data[0] + p->data[1] + p->data[2] + p->data[3];
  free(p);
  if (sum != 10) return 6;
  return 0;
}
