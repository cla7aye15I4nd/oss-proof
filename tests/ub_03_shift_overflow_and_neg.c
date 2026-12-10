static int id(int x) { return x; }
int main(void) {
  int a = id(-1);
  int b = id(2);
  return a << b;
}
