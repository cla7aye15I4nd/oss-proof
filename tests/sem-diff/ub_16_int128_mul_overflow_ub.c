/* UB diff test (Audit M5): signed `__int128` multiplication overflow.
 * Both Clang UBSan (`signed-integer-overflow`) and Lean `Semantics.Exec` must trap!
 */
int main(void) {
  volatile __int128 a = (__int128)1 << 80;
  volatile __int128 b = (__int128)1 << 60;
  __int128 c = a * b;
  return (int)c;
}
