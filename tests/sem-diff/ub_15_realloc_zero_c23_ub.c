/* UB diff test (Audit H2): `realloc(non-null, 0)` is C23 UB and on glibc frees `p`
 * returning NULL, so `if (!q) free(p);` triggers a real double-free crash in Clang ASan!
 * Both Lean `Semantics.Exec` (C23 UB) and Clang ASan (double-free) must trap.
 */
#include <stdlib.h>

int main(void) {
  void *p = malloc(16);
  if (!p) return 0;
  void *q = realloc(p, 0);
  if (!q) free(p);
  else free(q);
  return 0;
}
