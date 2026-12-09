/* AGG-6: struct values that are not lvalues: a member of a call result, of a
 * conditional, of an assignment and of a comma expression; a compound literal
 * passed, returned and assigned; a struct-typed conditional as an argument.
 */
struct pt {
  int x;
  int y;
};

static struct pt mk(int x, int y) { return (struct pt){x, y}; }

static int sum(struct pt p) { return p.x + p.y; }

static struct pt pick(int c, struct pt a, struct pt b) { return c ? a : b; }

int main(void) {
  struct pt a = mk(1, 2), b = mk(10, 20), c;
  int r = 0;
  r += mk(3, 4).y;                  /* 4 */
  r += (c = b).x;                   /* 10, and c == b */
  r += (r > 0 ? a : b).y;           /* 2 */
  r += (a, b).x;                    /* 10 */
  r += sum((struct pt){5, 6});      /* 11 */
  r += sum(r > 100 ? a : c);        /* 30 */
  r += pick(0, a, mk(7, 8)).x;      /* 7 */
  c = (struct pt){-30, -2};
  (void)(a = c);
  r += sum(a);                      /* -32 */
  return r;                         /* 42 */
}
