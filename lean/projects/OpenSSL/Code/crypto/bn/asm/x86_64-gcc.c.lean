import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBnAsm.X8664Gcc

open C99

c_tu_begin sourceTU "crypto/bn/asm/x86_64-gcc.c"


c_typedef unsigned long size_t;

c_typedef unsigned long BN_ULONG;

c_fn BN_ULONG bn_mul_add_words(BN_ULONG * rp, const BN_ULONG * ap, int num, BN_ULONG w) {
  BN_ULONG c1 = 0;
  if (num <= 0)
    return c1;
  while (num & ~3) {
    do {
      BN_ULONG high;
      BN_ULONG low;
      __asm__("mulq %3" : "=a"(low), "=d"(high) : "a"(w), "m"(ap[0]) : "cc");
      __asm__("addq %2,%0; adcq %3,%1" : "+r"(c1), "+d"(high) : "a"(low), "g"(0) : "cc");
      __asm__("addq %2,%0; adcq %3,%1" : "+m"(rp[0]), "+d"(high) : "r"(c1), "g"(0) : "cc");
      c1 = high;
    } while (0);
    do {
      BN_ULONG high;
      BN_ULONG low;
      __asm__("mulq %3" : "=a"(low), "=d"(high) : "a"(w), "m"(ap[1]) : "cc");
      __asm__("addq %2,%0; adcq %3,%1" : "+r"(c1), "+d"(high) : "a"(low), "g"(0) : "cc");
      __asm__("addq %2,%0; adcq %3,%1" : "+m"(rp[1]), "+d"(high) : "r"(c1), "g"(0) : "cc");
      c1 = high;
    } while (0);
    do {
      BN_ULONG high;
      BN_ULONG low;
      __asm__("mulq %3" : "=a"(low), "=d"(high) : "a"(w), "m"(ap[2]) : "cc");
      __asm__("addq %2,%0; adcq %3,%1" : "+r"(c1), "+d"(high) : "a"(low), "g"(0) : "cc");
      __asm__("addq %2,%0; adcq %3,%1" : "+m"(rp[2]), "+d"(high) : "r"(c1), "g"(0) : "cc");
      c1 = high;
    } while (0);
    do {
      BN_ULONG high;
      BN_ULONG low;
      __asm__("mulq %3" : "=a"(low), "=d"(high) : "a"(w), "m"(ap[3]) : "cc");
      __asm__("addq %2,%0; adcq %3,%1" : "+r"(c1), "+d"(high) : "a"(low), "g"(0) : "cc");
      __asm__("addq %2,%0; adcq %3,%1" : "+m"(rp[3]), "+d"(high) : "r"(c1), "g"(0) : "cc");
      c1 = high;
    } while (0);
    ap += 4;
    rp += 4;
    num -= 4;
  }
  if (num) {
    do {
      BN_ULONG high;
      BN_ULONG low;
      __asm__("mulq %3" : "=a"(low), "=d"(high) : "a"(w), "m"(ap[0]) : "cc");
      __asm__("addq %2,%0; adcq %3,%1" : "+r"(c1), "+d"(high) : "a"(low), "g"(0) : "cc");
      __asm__("addq %2,%0; adcq %3,%1" : "+m"(rp[0]), "+d"(high) : "r"(c1), "g"(0) : "cc");
      c1 = high;
    } while (0);
    if (.-num == 0)
      return c1;
    do {
      BN_ULONG high;
      BN_ULONG low;
      __asm__("mulq %3" : "=a"(low), "=d"(high) : "a"(w), "m"(ap[1]) : "cc");
      __asm__("addq %2,%0; adcq %3,%1" : "+r"(c1), "+d"(high) : "a"(low), "g"(0) : "cc");
      __asm__("addq %2,%0; adcq %3,%1" : "+m"(rp[1]), "+d"(high) : "r"(c1), "g"(0) : "cc");
      c1 = high;
    } while (0);
    if (.-num == 0)
      return c1;
    do {
      BN_ULONG high;
      BN_ULONG low;
      __asm__("mulq %3" : "=a"(low), "=d"(high) : "a"(w), "m"(ap[2]) : "cc");
      __asm__("addq %2,%0; adcq %3,%1" : "+r"(c1), "+d"(high) : "a"(low), "g"(0) : "cc");
      __asm__("addq %2,%0; adcq %3,%1" : "+m"(rp[2]), "+d"(high) : "r"(c1), "g"(0) : "cc");
      c1 = high;
    } while (0);
    return c1;
  }
  return c1;
}

c_fn BN_ULONG bn_mul_words(BN_ULONG * rp, const BN_ULONG * ap, int num, BN_ULONG w) {
  BN_ULONG c1 = 0;
  if (num <= 0)
    return c1;
  while (num & ~3) {
    do {
      BN_ULONG high;
      BN_ULONG low;
      __asm__("mulq %3" : "=a"(low), "=d"(high) : "a"(w), "g"(ap[0]) : "cc");
      __asm__("addq %2,%0; adcq %3,%1" : "+r"(c1), "+d"(high) : "a"(low), "g"(0) : "cc");
      (rp[0]) = c1, c1 = high;
    } while (0);
    do {
      BN_ULONG high;
      BN_ULONG low;
      __asm__("mulq %3" : "=a"(low), "=d"(high) : "a"(w), "g"(ap[1]) : "cc");
      __asm__("addq %2,%0; adcq %3,%1" : "+r"(c1), "+d"(high) : "a"(low), "g"(0) : "cc");
      (rp[1]) = c1, c1 = high;
    } while (0);
    do {
      BN_ULONG high;
      BN_ULONG low;
      __asm__("mulq %3" : "=a"(low), "=d"(high) : "a"(w), "g"(ap[2]) : "cc");
      __asm__("addq %2,%0; adcq %3,%1" : "+r"(c1), "+d"(high) : "a"(low), "g"(0) : "cc");
      (rp[2]) = c1, c1 = high;
    } while (0);
    do {
      BN_ULONG high;
      BN_ULONG low;
      __asm__("mulq %3" : "=a"(low), "=d"(high) : "a"(w), "g"(ap[3]) : "cc");
      __asm__("addq %2,%0; adcq %3,%1" : "+r"(c1), "+d"(high) : "a"(low), "g"(0) : "cc");
      (rp[3]) = c1, c1 = high;
    } while (0);
    ap += 4;
    rp += 4;
    num -= 4;
  }
  if (num) {
    do {
      BN_ULONG high;
      BN_ULONG low;
      __asm__("mulq %3" : "=a"(low), "=d"(high) : "a"(w), "g"(ap[0]) : "cc");
      __asm__("addq %2,%0; adcq %3,%1" : "+r"(c1), "+d"(high) : "a"(low), "g"(0) : "cc");
      (rp[0]) = c1, c1 = high;
    } while (0);
    if (.-num == 0)
      return c1;
    do {
      BN_ULONG high;
      BN_ULONG low;
      __asm__("mulq %3" : "=a"(low), "=d"(high) : "a"(w), "g"(ap[1]) : "cc");
      __asm__("addq %2,%0; adcq %3,%1" : "+r"(c1), "+d"(high) : "a"(low), "g"(0) : "cc");
      (rp[1]) = c1, c1 = high;
    } while (0);
    if (.-num == 0)
      return c1;
    do {
      BN_ULONG high;
      BN_ULONG low;
      __asm__("mulq %3" : "=a"(low), "=d"(high) : "a"(w), "g"(ap[2]) : "cc");
      __asm__("addq %2,%0; adcq %3,%1" : "+r"(c1), "+d"(high) : "a"(low), "g"(0) : "cc");
      (rp[2]) = c1, c1 = high;
    } while (0);
  }
  return c1;
}

c_fn void bn_sqr_words(BN_ULONG * r, const BN_ULONG * a, int n) {
  if (n <= 0)
    return;
  while (n & ~3) {
    __asm__("mulq %2" : "=a"(r[0]), "=d"(r[1]) : "a"(a[0]) : "cc");
    ;
    __asm__("mulq %2" : "=a"(r[2]), "=d"(r[3]) : "a"(a[1]) : "cc");
    ;
    __asm__("mulq %2" : "=a"(r[4]), "=d"(r[5]) : "a"(a[2]) : "cc");
    ;
    __asm__("mulq %2" : "=a"(r[6]), "=d"(r[7]) : "a"(a[3]) : "cc");
    ;
    a += 4;
    r += 8;
    n -= 4;
  }
  if (n) {
    __asm__("mulq %2" : "=a"(r[0]), "=d"(r[1]) : "a"(a[0]) : "cc");
    ;
    if (.-n == 0)
      return;
    __asm__("mulq %2" : "=a"(r[2]), "=d"(r[3]) : "a"(a[1]) : "cc");
    ;
    if (.-n == 0)
      return;
    __asm__("mulq %2" : "=a"(r[4]), "=d"(r[5]) : "a"(a[2]) : "cc");
    ;
  }
}

c_fn BN_ULONG bn_div_words(BN_ULONG h, BN_ULONG l, BN_ULONG d) {
  BN_ULONG ret;
  BN_ULONG waste;
  __asm__("divq      %4" : "=a"(ret), "=d"(waste) : "a"(l), "d"(h), "r"(d) : "cc");
  return ret;
}

c_fn BN_ULONG bn_add_words(BN_ULONG * rp, const BN_ULONG * ap, const BN_ULONG * bp, int n) {
  BN_ULONG ret;
  size_t i = 0;
  if (n <= 0)
    return 0;
  __asm__("       subq    %0,%0           \x0a       jmp     1f              \x0a.p2align 4                     \x0a1:     movq    (%4,%2,8),%0    \x0a       adcq    (%5,%2,8),%0    \x0a       movq    %0,(%3,%2,8)    \x0a       lea     1(%2),%2        \x0a       dec     %1              \x0a       jnz     1b              \x0a       sbbq    %0,%0           \x0a" : "=&r"(ret), "+c"(n), "+r"(i) : "r"(rp), "r"(ap), "r"(bp) : "cc", "memory");
  return ret & 1;
}

c_fn BN_ULONG bn_sub_words(BN_ULONG * rp, const BN_ULONG * ap, const BN_ULONG * bp, int n) {
  BN_ULONG ret;
  size_t i = 0;
  if (n <= 0)
    return 0;
  __asm__("       subq    %0,%0           \x0a       jmp     1f              \x0a.p2align 4                     \x0a1:     movq    (%4,%2,8),%0    \x0a       sbbq    (%5,%2,8),%0    \x0a       movq    %0,(%3,%2,8)    \x0a       lea     1(%2),%2        \x0a       dec     %1              \x0a       jnz     1b              \x0a       sbbq    %0,%0           \x0a" : "=&r"(ret), "+c"(n), "+r"(i) : "r"(rp), "r"(ap), "r"(bp) : "cc", "memory");
  return ret & 1;
}

c_fn void bn_mul_comba8(BN_ULONG * r, BN_ULONG * a, BN_ULONG * b) {
  BN_ULONG c1;
  BN_ULONG c2;
  BN_ULONG c3;
  c1 = 0;
  c2 = 0;
  c3 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[0]), "m"(b[0]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[0] = c1;
  c1 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[0]), "m"(b[1]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[1]), "m"(b[0]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[1] = c2;
  c2 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[2]), "m"(b[0]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[1]), "m"(b[1]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[0]), "m"(b[2]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[2] = c3;
  c3 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[0]), "m"(b[3]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[1]), "m"(b[2]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[2]), "m"(b[1]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[3]), "m"(b[0]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[3] = c1;
  c1 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[4]), "m"(b[0]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[3]), "m"(b[1]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[2]), "m"(b[2]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[1]), "m"(b[3]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[0]), "m"(b[4]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[4] = c2;
  c2 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[0]), "m"(b[5]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[1]), "m"(b[4]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[2]), "m"(b[3]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[3]), "m"(b[2]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[4]), "m"(b[1]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[5]), "m"(b[0]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[5] = c3;
  c3 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[6]), "m"(b[0]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[5]), "m"(b[1]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[4]), "m"(b[2]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[3]), "m"(b[3]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[2]), "m"(b[4]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[1]), "m"(b[5]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[0]), "m"(b[6]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[6] = c1;
  c1 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[0]), "m"(b[7]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[1]), "m"(b[6]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[2]), "m"(b[5]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[3]), "m"(b[4]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[4]), "m"(b[3]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[5]), "m"(b[2]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[6]), "m"(b[1]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[7]), "m"(b[0]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[7] = c2;
  c2 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[7]), "m"(b[1]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[6]), "m"(b[2]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[5]), "m"(b[3]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[4]), "m"(b[4]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[3]), "m"(b[5]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[2]), "m"(b[6]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[1]), "m"(b[7]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[8] = c3;
  c3 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[2]), "m"(b[7]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[3]), "m"(b[6]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[4]), "m"(b[5]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[5]), "m"(b[4]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[6]), "m"(b[3]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[7]), "m"(b[2]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[9] = c1;
  c1 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[7]), "m"(b[3]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[6]), "m"(b[4]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[5]), "m"(b[5]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[4]), "m"(b[6]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[3]), "m"(b[7]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[10] = c2;
  c2 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[4]), "m"(b[7]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[5]), "m"(b[6]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[6]), "m"(b[5]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[7]), "m"(b[4]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[11] = c3;
  c3 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[7]), "m"(b[5]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[6]), "m"(b[6]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[5]), "m"(b[7]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[12] = c1;
  c1 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[6]), "m"(b[7]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[7]), "m"(b[6]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[13] = c2;
  c2 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[7]), "m"(b[7]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[14] = c3;
  r[15] = c1;
}

c_fn void bn_mul_comba4(BN_ULONG * r, BN_ULONG * a, BN_ULONG * b) {
  BN_ULONG c1;
  BN_ULONG c2;
  BN_ULONG c3;
  c1 = 0;
  c2 = 0;
  c3 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[0]), "m"(b[0]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[0] = c1;
  c1 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[0]), "m"(b[1]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[1]), "m"(b[0]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[1] = c2;
  c2 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[2]), "m"(b[0]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[1]), "m"(b[1]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[0]), "m"(b[2]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[2] = c3;
  c3 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[0]), "m"(b[3]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[1]), "m"(b[2]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[2]), "m"(b[1]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[3]), "m"(b[0]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[3] = c1;
  c1 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[3]), "m"(b[1]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[2]), "m"(b[2]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[1]), "m"(b[3]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[4] = c2;
  c2 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[2]), "m"(b[3]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[3]), "m"(b[2]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[5] = c3;
  c3 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"(a[3]), "m"(b[3]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[6] = c1;
  r[7] = c2;
}

c_fn void bn_sqr_comba8(BN_ULONG * r, const BN_ULONG * a) {
  BN_ULONG c1;
  BN_ULONG c2;
  BN_ULONG c3;
  c1 = 0;
  c2 = 0;
  c3 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %2" : "=a"(t1), "=d"(t2) : "a"(a[0]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[0] = c1;
  c1 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[1]), "m"((a)[0]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[1] = c2;
  c2 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %2" : "=a"(t1), "=d"(t2) : "a"(a[1]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[2]), "m"((a)[0]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[2] = c3;
  c3 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[3]), "m"((a)[0]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[2]), "m"((a)[1]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[3] = c1;
  c1 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %2" : "=a"(t1), "=d"(t2) : "a"(a[2]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[3]), "m"((a)[1]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[4]), "m"((a)[0]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[4] = c2;
  c2 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[5]), "m"((a)[0]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[4]), "m"((a)[1]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[3]), "m"((a)[2]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[5] = c3;
  c3 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %2" : "=a"(t1), "=d"(t2) : "a"(a[3]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[4]), "m"((a)[2]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[5]), "m"((a)[1]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[6]), "m"((a)[0]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[6] = c1;
  c1 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[7]), "m"((a)[0]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[6]), "m"((a)[1]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[5]), "m"((a)[2]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[4]), "m"((a)[3]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[7] = c2;
  c2 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %2" : "=a"(t1), "=d"(t2) : "a"(a[4]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[5]), "m"((a)[3]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[6]), "m"((a)[2]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[7]), "m"((a)[1]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[8] = c3;
  c3 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[7]), "m"((a)[2]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[6]), "m"((a)[3]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[5]), "m"((a)[4]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[9] = c1;
  c1 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %2" : "=a"(t1), "=d"(t2) : "a"(a[5]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[6]), "m"((a)[4]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[7]), "m"((a)[3]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[10] = c2;
  c2 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[7]), "m"((a)[4]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[6]), "m"((a)[5]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[11] = c3;
  c3 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %2" : "=a"(t1), "=d"(t2) : "a"(a[6]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[7]), "m"((a)[5]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[12] = c1;
  c1 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[7]), "m"((a)[6]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[13] = c2;
  c2 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %2" : "=a"(t1), "=d"(t2) : "a"(a[7]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[14] = c3;
  r[15] = c1;
}

c_fn void bn_sqr_comba4(BN_ULONG * r, const BN_ULONG * a) {
  BN_ULONG c1;
  BN_ULONG c2;
  BN_ULONG c3;
  c1 = 0;
  c2 = 0;
  c3 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %2" : "=a"(t1), "=d"(t2) : "a"(a[0]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[0] = c1;
  c1 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[1]), "m"((a)[0]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[1] = c2;
  c2 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %2" : "=a"(t1), "=d"(t2) : "a"(a[1]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[2]), "m"((a)[0]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[2] = c3;
  c3 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[3]), "m"((a)[0]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[2]), "m"((a)[1]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[3] = c1;
  c1 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %2" : "=a"(t1), "=d"(t2) : "a"(a[2]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[3]), "m"((a)[1]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c2), "+r"(c3), "+r"(c1) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[4] = c2;
  c2 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %3" : "=a"(t1), "=d"(t2) : "a"((a)[3]), "m"((a)[2]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c3), "+r"(c1), "+r"(c2) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[5] = c3;
  c3 = 0;
  do {
    BN_ULONG t1;
    BN_ULONG t2;
    __asm__("mulq %2" : "=a"(t1), "=d"(t2) : "a"(a[3]) : "cc");
    __asm__("addq %3,%0; adcq %4,%1; adcq %5,%2" : "+r"(c1), "+r"(c2), "+r"(c3) : "r"(t1), "r"(t2), "g"(0) : "cc");
  } while (0);
  r[6] = c1;
  r[7] = c2;
}

c_tu_end sourceTU

end OpenSSL.CryptoBnAsm.X8664Gcc
