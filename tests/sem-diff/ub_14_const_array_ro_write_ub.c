/* UB diff test: mutating a `const char[]` global lookup table (like curl's
 * `Curl_touppermap` / `curlx_base64encdec`) through a cast-away `char *`.
 * Both Clang (.rodata SIGSEGV) and Lean `Semantics.Exec` (isConst := true -> .ro) must trap!
 */
static const char ro_table[8] = "ABCDEFG";

int main(void) {
  char *p = (char *)ro_table;
  p[0] = 'Z';
  return (int)ro_table[0];
}
