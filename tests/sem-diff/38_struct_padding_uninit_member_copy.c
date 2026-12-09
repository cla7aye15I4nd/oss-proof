/* AGG-4: copying a struct whose padding and one member are uninitialised is
 * defined (C17 6.2.6.1p6: the value of a structure object is never a trap
 * representation). The copies are made by assignment, by passing and by
 * returning; only the initialised members are read afterwards.
 */
struct padded {
  char c; /* 7 padding bytes follow */
  long set;
  int unset; /* never written */
  short s;
};

static struct padded pass(struct padded p) {
  p.set += 1;
  return p;
}

static long get(struct padded p) { return p.set + p.c + p.s; }

int main(void) {
  struct padded a;
  a.c = 2;
  a.set = 30;
  a.s = 4;
  struct padded b;
  b = a;
  struct padded c = pass(b);
  struct padded *pc = &c;
  struct padded d = *pc;
  if (b.set != 30 || c.set != 31 || d.c != 2 || d.s != 4) return 1;
  return (int)get(d) + 5; /* 31 + 2 + 4 + 5 = 42 */
}
