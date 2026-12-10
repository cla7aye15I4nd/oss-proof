/* Regression test (c2lean builtins): `__builtin_strlen`, `__builtin_strcpy`,
 * `__builtin_memcmp`, `__builtin_printf`, `__builtin_abs`, … are the library
 * functions of those names. They were emitted as calls of functions named
 * `__builtin_…`, which have no definition and no rule, so the model reported
 * undefined behaviour at the first of them. They are now calls of the library
 * functions; a builtin without a rule is a translation error.
 */
#include <stdio.h>
int main(void) {
  char buf[16];
  const char *s = "hello";
  __builtin_strcpy(buf, s);
  __builtin_strcat(buf, "!");
  unsigned long n = __builtin_strlen(buf);
  int c = __builtin_memcmp(buf, "hello!", 7);
  const char *p = __builtin_strchr(buf, 'l');
  int a = __builtin_abs(-7);
  double f = __builtin_fabs(-2.5);
  __builtin_printf("%lu %d %d %d %.1f %d\n", n, c, (int)(p - buf), a, f, __builtin_strcmp("a", "b") < 0);
  if (n != 6) __builtin_abort();
  return 0;
}
