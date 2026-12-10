struct TmpArr {
  int a[2];
};

static struct TmpArr make_tmp(void) {
  struct TmpArr t = { { 7, 9 } };
  return t;
}

int main(void) {
  int *p = make_tmp().a;
  /* UB (PTR-26 / G10): temporary object lifetime ended at end of full-expression */
  return *p;
}
