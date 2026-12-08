int main(void) {
  int *p = 0;
  {
    int x = 42;
    p = &x;
    goto out;
  }
out:
  return *p;
}
