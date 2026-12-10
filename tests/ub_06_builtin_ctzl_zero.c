static unsigned long idul(unsigned long x) { return x; }
int main(void) {
  unsigned long z = idul(0UL);
  return __builtin_ctzl(z);
}
