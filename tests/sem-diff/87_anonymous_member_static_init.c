/* Regression test (c2lean initialisers): the members of an anonymous structure
 * or union are members of the containing record (C17 6.7.2.1p13) and are
 * initialised in order like any subaggregate (6.7.9p17, p20). A file-scope
 * initialiser for an anonymous union whose first member is an anonymous
 * structure was dropped (the object stayed zero); the block-scope form was
 * right.
 */
#include <stdio.h>
struct A { int k; union { struct { unsigned lo : 4, hi : 4; }; unsigned char byte; }; struct { int p, q; }; };
struct W { int t; union { struct { short x, y; }; int z; }; };
struct A g = { 1, { { 3, 5 } }, { 7, 8 } };
struct W gw = { 1, { { 3, 4 } } };
int main(void) {
  struct A a = { .k = 2, .hi = 9, .q = 4 };
  struct W w = { 2, { { 7, 8 } } };
  struct W w2 = { .t = 1, .y = 9 };
  a.lo = 1; g.byte += 1; a.p = a.q + 1; struct A *pa = &a; pa->hi++;
  printf("%d %d %d %d %d %d %d %d %zu\n", g.lo, g.hi, g.p, g.q, a.byte, a.p, a.q, pa->hi, sizeof a);
  printf("%d %d %d %d %d %d\n", gw.x, gw.y, w.x, w.y, w2.x, w2.y);
  return 0;
}
