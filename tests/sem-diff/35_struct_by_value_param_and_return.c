/* AGG-1: a struct is passed and returned by value (C17 6.5.2.2p4, 6.8.6.4p3).
 * The callee works on its own copy: changing the parameter, also through its
 * address, leaves the caller's object alone. A parameter that is only passed
 * on, and a struct returned through two calls, keep their value.
 */
struct pt {
  int x;
  int y;
};

static struct pt mk(int x, int y) {
  struct pt p;
  p.x = x;
  p.y = y;
  return p;
}

static int bump(struct pt p) {
  struct pt *q = &p;
  p.x += 100;
  q->y += 1000;
  return p.x + p.y;
}

static int forward(struct pt p) { return bump(p); }

static struct pt swap(struct pt p) { return mk(p.y, p.x); }

static struct pt twice(struct pt p) { return swap(swap(p)); }

int main(void) {
  struct pt a = mk(3, 4);
  int r = bump(a); /* 103 + 1004 = 1107 */
  if (a.x != 3 || a.y != 4) return 1;
  if (r != 1107) return 2;
  if (forward(a) != 1107) return 3;
  struct pt s = swap(a);
  if (s.x != 4 || s.y != 3) return 4;
  struct pt t = twice(a);
  if (t.x != 3 || t.y != 4) return 5;
  return 30 + s.x * 2 + t.y; /* 30 + 8 + 4 = 42 */
}
