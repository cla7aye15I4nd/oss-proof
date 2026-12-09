/* A hosted `main(argc, argv)` started without arguments: `argc` is 1,
 * `argv[0]` is a non-empty modifiable string and `argv[argc]` is a null
 * pointer (C17 5.1.2.2.1p2).
 */
#include <string.h>

int main(int argc, char **argv) {
  if (argc != 1) return 1;
  if (argv[0] == NULL || strlen(argv[0]) == 0) return 2;
  if (argv[argc] != NULL) return 3;
  argv[0][0] = 'x';
  return 40 + argc + (argv[0][0] == 'x');
}
