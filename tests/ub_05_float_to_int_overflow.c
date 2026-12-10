static double idd(double x) { return x; }
int main(void) {
  double a = idd(1.0e20);
  int x = (int)a;
  return x & 1;
}
