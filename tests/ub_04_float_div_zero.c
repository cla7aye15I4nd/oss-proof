static double idd(double x) { return x; }
int main(void) {
  double a = idd(1.0);
  double b = idd(0.0);
  double c = a / b;
  return (int)(c > 0.0);
}
