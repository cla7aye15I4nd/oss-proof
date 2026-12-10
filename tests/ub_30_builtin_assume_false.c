/* Regression test (c2lean builtins): a false `__builtin_assume` is undefined
 * behaviour; UBSan reports "assumption is violated during execution". The
 * model reaches `__builtin_unreachable`, which has no rule.
 */
int main(int argc, char **argv) {
  (void)argv;
  __builtin_assume(argc > 5);
  return 0;
}
