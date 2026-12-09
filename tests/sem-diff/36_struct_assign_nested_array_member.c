/* AGG-2: struct assignment through pointers, with a nested struct and an
 * array member (C17 6.5.16.1). The whole object is copied, the two objects
 * stay independent, and a nested struct and one array element of structs can
 * be assigned on their own.
 */
struct in {
  short a;
  long b;
};

struct out {
  char tag;
  struct in in;
  int arr[4];
  struct in more[2];
};

static void fill(struct out *o, int base) {
  o->tag = (char)('a' + base);
  o->in.a = (short)(base + 1);
  o->in.b = base + 2;
  for (int i = 0; i < 4; i++) o->arr[i] = base * 10 + i;
  o->more[0].a = (short)(base + 3);
  o->more[0].b = base + 4;
  o->more[1].a = (short)(base + 5);
  o->more[1].b = base + 6;
}

static void copy(struct out *dst, const struct out *src) { *dst = *src; }

int main(void) {
  struct out x, y, z;
  struct out *px = &x, *py = &y;
  fill(px, 1);
  fill(py, 2);
  copy(&z, px);
  *px = *py;      /* x := y */
  py->arr[2] = 7; /* does not reach x */
  if (x.tag != 'c' || x.in.a != 3 || x.in.b != 4 || x.arr[2] != 22) return 1;
  if (z.tag != 'b' || z.in.b != 3 || z.arr[3] != 13 || z.more[1].b != 7) return 2;
  z.in = y.in;           /* nested struct on its own */
  z.more[0] = x.more[1]; /* one array element */
  if (z.in.a != 3 || z.in.b != 4 || z.more[0].a != 7 || z.more[0].b != 8) return 3;
  if (z.tag != 'b' || z.arr[0] != 10 || z.more[1].a != 6) return 4;
  *px = *px; /* exact self-assignment is defined */
  return (int)(z.in.b + z.more[0].b) + x.arr[2] + y.arr[2] + 1; /* 4 + 8 + 22 + 7 + 1 = 42 */
}
