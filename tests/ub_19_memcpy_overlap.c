#include <string.h>
int main(void) {
  char buf[8] = "abcdefg";
  memcpy(buf + 1, buf, 4);
  return buf[1];
}
