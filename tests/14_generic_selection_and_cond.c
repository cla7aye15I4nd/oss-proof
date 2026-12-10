#define KIND_OF(x) _Generic((x), int: 10, long: 20, default: 30)
#define GLIBC_LIKE(p) _Generic(0 ? (p) : (void *)1, const void *: 1, void *: 2)

int main(void) {
  int a = 1;
  long b = 2;
  int buf[2] = { 5, 6 };
  int side = 0;
  /* short-circuit must NOT execute RHS */
  if (0 && (++side)) {
    return 99;
  }
  if (1 || (++side)) {
    /* ok */
  }
  int v = (side += 3, side + 4); /* side=3, v=7 */
  int t = (a < b) ? KIND_OF(a) : KIND_OF(b); /* 10 */
  int g = GLIBC_LIKE(&buf[0]); /* 2 */
  return v + t + g + side; /* 7 + 10 + 2 + 3 = 22 */
}
