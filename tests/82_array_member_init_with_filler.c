/* Regression test (c2lean initialisers): an initialiser list for an array member
 * that leaves trailing elements to be zero-filled (C17 6.7.9p21), or names its
 * elements with designators (6.7.9p6, p17), is not a zero initialiser. Clang
 * dumps the elements of such a list under `array_filler`; the translator took
 * the list for empty and dropped it, at file scope and in a block.
 * `g_loc` has the shape of musl's `__c_dot_utf8_locale` (src/locale/c_locale.c).
 */
#include <stdio.h>
#include <string.h>
struct In { int a; char s[4]; };
struct Out { struct In i[2]; int tail; union { int u1; char u2[8]; } u; int arr[5]; };
struct Map { int id; };
struct Loc { const struct Map *cat[6]; };
static const struct Map g_map = {7};
static const struct Loc g_loc = { .cat[0] = &g_map };
struct Out g = { .i[1].s = "abcd", .i[0] = {1, "xy"}, .tail = 9, .u.u2 = "hi", .arr = {[3] = 3, [1] = 1, [3] = 33} };
int gm[2][3] = {{1}, {2, 3}};
int main(void) {
  struct Out l = { .i[1].s = "abcd", .i[0] = {1, "xy"}, .tail = 9, .u.u2 = "hi", .arr = {[3] = 3, [1] = 1, [3] = 33} };
  struct Loc ll = { .cat[1] = &g_map };
  int m[2][3] = {{1}, {2, 3}};
  int flat[2][2] = {1, 2, 3};
  printf("%d %d %d %d %d %d\n", memcmp(&g, &l, sizeof g) == 0, g.arr[1], g.arr[3], g.arr[4], l.arr[1], l.arr[3]);
  printf("%d %d %d %d %d %d\n", gm[0][0], gm[1][1], m[0][1], m[1][1], flat[1][0], flat[1][1]);
  printf("%d %d %d\n", g_loc.cat[0] ? g_loc.cat[0]->id : -1, g_loc.cat[1] == 0, ll.cat[1] ? ll.cat[1]->id : -1);
  return 0;
}
