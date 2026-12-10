/* Cerberus CI 0438 + OpenSSL/krb5 __int128: 128-bit arith, conversions, _Alignof, fnPtr table, switch(u128). */
typedef __int128 i128;
typedef unsigned __int128 u128;

static int sw_u128(u128 x) {
  switch (x) {
    case (u128)1 << 64: return 1;
    case -2: return 2;
    case 3: return 3;
    default: return 0;
  }
}

static int check_arith(void) {
  i128 a = ((i128)0x0123456789abcdefLL << 64) | 0xfedcba9876543210ULL;
  u128 umax = ~(u128)0;
  i128 imax = (i128)(umax >> 1);
  i128 imin = -imax - 1;
  if (sizeof(i128) != 16 || _Alignof(i128) != 16 || _Alignof(u128) != 16) return 1;
  if ((unsigned long long)(a >> 64) != 0x0123456789abcdefULL) return 2;
  if ((unsigned long long)a != 0xfedcba9876543210ULL) return 3;
  if (umax + 1 != 0 || (u128)0 - 1 != umax) return 4;
  if (imax + imin != -1) return 5;
  if ((i128)-7 / 2 != -3 || (i128)-7 % 2 != -1) return 6;
  if ((imin >> 127) != -1 || (umax >> 127) != 1) return 7;
  return 0;
}

static int check_switch(void) {
  if (sw_u128((u128)1 << 64) != 1) return 1;
  if (sw_u128(~(u128)0 - 1) != 2) return 2;
  if (sw_u128(3) != 3) return 3;
  if (sw_u128(((u128)1 << 64) + 3) != 0) return 4;
  return 0;
}

int main(void) {
  int (*groups[])(void) = { check_arith, check_switch };
  for (int k = 0; k < 2; k++) {
    int r = groups[k]();
    if (r) return 10 * (k + 1) + r;
  }
  return 0;
}
