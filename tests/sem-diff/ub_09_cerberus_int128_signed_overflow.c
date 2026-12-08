/* Cerberus CI 0439: signed __int128 addition overflow UB. */
int main(void) {
  __int128 max = (__int128)((~(unsigned __int128)0) >> 1);
  __int128 x = max + 1;
  return (int)x;
}
