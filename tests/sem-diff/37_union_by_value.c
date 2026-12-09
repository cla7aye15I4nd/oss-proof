/* AGG-3: a union is passed, returned and assigned by value. The copy carries
 * the bytes of the member last stored, also when that member is shorter than
 * the union.
 */
union num {
  unsigned char bytes[8];
  unsigned int u;
  long l;
};

struct tagged {
  int kind;
  union num n;
};

static union num of_long(long v) {
  union num n;
  n.l = v;
  return n;
}

static long plus_one(union num n) {
  n.l += 1;
  return n.l;
}

static unsigned int low(union num n) { return n.u; }

static struct tagged tag(int kind, union num n) {
  struct tagged t;
  t.kind = kind;
  t.n = n;
  return t;
}

int main(void) {
  union num a = of_long(40);
  union num b;
  if (plus_one(a) != 41 || a.l != 40) return 1;
  b = a;
  b.bytes[0] = 7;
  if (a.l != 40 || b.l != 7) return 2;
  union num c;
  c.u = 5; /* only four of the eight bytes are set */
  union num d = c;
  if (low(d) != 5) return 3;
  struct tagged t = tag(2, a);
  return (int)t.n.l + t.kind; /* 42 */
}
