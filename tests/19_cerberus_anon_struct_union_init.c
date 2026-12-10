/* Cerberus CI 0434/0435/0436: anonymous struct/union positional, designated, and active-field init. */
struct anon_s {
  int a;
  struct { int b; int c; };
  int d;
};

struct anon_u {
  union { int i; char c[4]; };
  int d;
};

int main(void) {
  struct anon_s x = { 1, 2, 3, 4 };
  struct anon_s y = { 1, { 2, 3 }, 4 };
  struct anon_s z = { .b = 2, 3, 4 };
  struct anon_u u = { 5, 2 };
  int s1 = x.a + x.b + x.c + x.d + y.a + y.b + y.c + y.d; /* 20 */
  int s2 = z.a + z.b + z.c + z.d;                         /* 9 */
  int s3 = u.i + u.d;                                     /* 7 */
  return (s1 == 20 && s2 == 9 && s3 == 7) ? 0 : 1;
}
