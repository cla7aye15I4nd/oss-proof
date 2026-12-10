/* Cerberus CI 0044/0352/0353/0396/0397: scalar brace init, GNU E1 ?: E3 single-eval, _Generic lvalue. */
static int calls = 0;
static int bump(int v) {
  calls++;
  return v;
}

int main(void) {
  int x = { 7 };
  int arr[4] = { 10, 20, 30, 40 };
  _Generic(0, int: x, default: arr[0]) = 12;
  int (*pa)[4] = &_Generic(0, int: arr);
  long r1 = bump(5) ?: bump(99);
  long r2 = bump(0) ?: bump(42);
  int c = _Generic(1 + 1L, long: 1, default: 0);
  if (x != 12) return 1;
  if ((*pa)[2] != 30) return 2;
  if (r1 != 5 || r2 != 42) return 3;
  if (calls != 3) return 4;
  if (c != 1) return 5;
  return 0;
}
