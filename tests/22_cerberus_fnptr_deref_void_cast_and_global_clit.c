/* Cerberus CI 0001/0115/0127/0128/0318/0364/0394: char const, (*f)(), void* fnPtr roundtrip,
   global compound literals, local anon struct array ptrDiff, struct/union copy, main implicit return 0. */
struct t1 { int x; int y; };
struct t2 { struct t1 *a; };
struct t3 { struct t1 *u; struct t2 *v; };
union u2 { int a; char b[4]; };

static struct t3 g_clit = {
  &(struct t1) { 100, 20 },
  &(struct t2) { &(struct t1) { 3, 4 } }
};

static int add1(int n) { return n + 1; }

int main(void) {
  int (*f)(int) = add1;
  void *vp = (void *)f;
  int (*f2)(int) = (int (*)(int))vp;
  struct { int xs[3]; } local_arr[4];
  struct t1 s1 = { 10, 20 }, s2 = { 0, 0 };
  union u2 ua, ub;
  ua.a = 0;
  ub.a = 77;
  s2 = s1;
  ua = ub;
  if (('\xFF' == -1) != 1) return 1;
  if ((*f2)(41) != 42) return 2;
  if (g_clit.u->x + g_clit.u->y + g_clit.v->a->x + g_clit.v->a->y != 127) return 3;
  if ((&local_arr[3] - &local_arr[1]) != 2) return 4;
  if (s2.x + s2.y + ua.a != 107) return 5;
  /* C99 §5.1.2.2.3p1: reaching end of main() returns 0 */
}
