/* Cerberus CI 0443: __int128 INT128_MIN / -1 signed division overflow UB. */
int main(void) {
  __int128 imin = -((__int128)((~(unsigned __int128)0) >> 1)) - 1;
  __int128 d = -1;
  __int128 q = imin / d;
  return (int)q;
}
