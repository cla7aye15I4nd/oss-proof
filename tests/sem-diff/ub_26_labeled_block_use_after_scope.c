/* Regression test (P0 c2lean): a labeled compound block must NOT hoist its
 * locals to function scope; escaping `&x` after leaving the block must trap
 * as use-after-scope UB (PTR-10).
 */
int main(void) {
  int *p = 0;
  int cond = 1;
  {
    int x = 42;
    if (cond)
      goto inside;
    x = 7;
  inside:
    p = &x;
  }
  return *p;
}
