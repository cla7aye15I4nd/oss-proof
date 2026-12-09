/* AGG-5: a struct that holds pointers is copied by value; the pointers in
 * the copy keep their provenance and can be dereferenced, for a stack, a
 * heap and a function pointer, and a null pointer stays null.
 */
#include <stdlib.h>

struct node {
  int *val;
  struct node *next;
  int (*fn)(int);
  const char *name;
};

static int twice(int v) { return 2 * v; }

static struct node link(struct node head, struct node *next) {
  head.next = next;
  return head;
}

static int walk(struct node n) {
  int sum = 0;
  for (const struct node *p = &n; p; p = p->next) sum += p->fn(*p->val) + p->name[0];
  return sum;
}

int main(void) {
  int local = 5;
  int *heap = (int *)malloc(sizeof(int));
  if (!heap) return 1;
  *heap = 6;
  struct node tail = {heap, NULL, twice, "\001"};
  struct node head = {&local, NULL, twice, "\002"};
  struct node copy = tail;
  struct node first = link(head, &copy);
  if (head.next != NULL || first.next != &copy) return 2;
  *copy.val += 1; /* writes the heap object through the copied pointer */
  local += 3;
  int r = walk(first); /* (16 + 2) + (14 + 1) = 33 */
  free(tail.val);
  return r + (first.val == &local) + *first.val; /* 33 + 1 + 8 = 42 */
}
