/* Cerberus CI 0020: dereferencing pointer after block-scope object lifetime ends (ASan use-after-scope). */
int main(void) {
  int *p;
  {
    int x = 42;
    p = &x;
  }
  return *p;
}
