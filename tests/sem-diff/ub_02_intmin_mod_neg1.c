static int id(int x) { return x; }
int main(void) {
  int a = id(-2147483647 - 1);
  int b = id(-1);
  return a % b;
}
