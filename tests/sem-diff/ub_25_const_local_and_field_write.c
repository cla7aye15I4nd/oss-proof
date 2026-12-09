/* Regression test (P0-3): mutating a `const` struct member via a cast-away-const
 * pointer must trap as UB (PTR-13) once initialization completes.
 */
struct Pair {
  const int c;
  int m;
};

int main(void) {
  struct Pair s = { 10, 20 };
  s.m = 30;
  *(int *)&s.c = 99;
  return s.c + s.m;
}
