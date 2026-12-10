/* Cerberus CI 0340: unsigned char promotes to signed int; shifting into sign bit is UB even if discarded. */
int main(void) {
  unsigned char c = 1;
  c << 31;
  return 0;
}
