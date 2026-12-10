/* UB diff test: calling `realloc` on a stack-allocated pointer (non-heap UB).
 * Both Clang ASan and Lean `Semantics.Exec` (`.libcHeap` domain check) must trap!
 */
#include <stdlib.h>

int main(void) {
  int local_buf[4] = { 1, 2, 3, 4 };
  void *p = realloc(local_buf, 64);
  return p ? 1 : 0;
}
