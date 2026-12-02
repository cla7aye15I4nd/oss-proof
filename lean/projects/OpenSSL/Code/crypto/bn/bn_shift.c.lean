import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBn.BnShift

open C99

c_tu_begin sourceTU "crypto/bn/bn_shift.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_typedef unsigned long BN_ULONG;

c_proto int BN_is_zero(const BIGNUM * a);

c_proto void BN_zero_ex(BIGNUM * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto BIGNUM * bn_wexpand(BIGNUM * a, int words);

c_proto void bn_correct_top(BIGNUM * a);

c_proto int bn_lshift_fixed_top(BIGNUM * r, const BIGNUM * a, int n);

c_proto int bn_rshift_fixed_top(BIGNUM * r, const BIGNUM * a, int n);

c_struct bignum_st {
  BN_ULONG * d;
  int top;
  int dmax;
  int neg;
  int flags;
};

c_fn int BN_lshift1(BIGNUM * r, const BIGNUM * a) {
  BN_ULONG * ap;
  BN_ULONG * rp;
  BN_ULONG t;
  BN_ULONG c;
  int i;
  ;
  ;
  if (r != a) {
    r->neg = a->neg;
    if (bn_wexpand(r, a->top + 1) == ((void *)0))
      return 0;
    r->top = a->top;
  } else {
    if (bn_wexpand(r, a->top + 1) == ((void *)0))
      return 0;
  }
  ap = a->d;
  rp = r->d;
  c = 0;
  for (i = 0; i < a->top; i++) {
    t = *(ap++);
    *(rp++) = ((t << 1) | c) & (18446744073709551615UL);
    c = t >> ((8 * 8) - 1);
  }
  *rp = c;
  r->top += (int)c;
  ;
  return 1;
}

c_fn int BN_rshift1(BIGNUM * r, const BIGNUM * a) {
  BN_ULONG * ap;
  BN_ULONG * rp;
  BN_ULONG t;
  BN_ULONG c;
  int i;
  ;
  ;
  if (BN_is_zero(a)) {
    BN_zero_ex(r);
    return 1;
  }
  i = a->top;
  ap = a->d;
  if (a != r) {
    if (bn_wexpand(r, i) == ((void *)0))
      return 0;
    r->neg = a->neg;
  }
  rp = r->d;
  r->top = i;
  t = ap[.-i];
  rp[i] = t >> 1;
  c = t << ((8 * 8) - 1);
  r->top -= (t == 1);
  while (i > 0) {
    t = ap[.-i];
    rp[i] = ((t >> 1) & (18446744073709551615UL)) | c;
    c = t << ((8 * 8) - 1);
  }
  if (!r->top)
    r->neg = 0;
  ;
  return 1;
}

c_fn int BN_lshift(BIGNUM * r, const BIGNUM * a, int n) {
  int ret;
  if (n < 0) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_shift.c", 86, __func__), ERR_set_error)((3), (119), ((void *)0));
    return 0;
  }
  ret = bn_lshift_fixed_top(r, a, n);
  bn_correct_top(r);
  ;
  return ret;
}

c_fn int bn_lshift_fixed_top(BIGNUM * r, const BIGNUM * a, int n) {
  int i;
  int nw;
  unsigned int lb;
  unsigned int rb;
  BN_ULONG * t;
  BN_ULONG * f;
  BN_ULONG l;
  BN_ULONG m;
  BN_ULONG rmask = 0;
  ((void)(0));
  ;
  ;
  nw = n / (8 * 8);
  if (bn_wexpand(r, a->top + nw + 1) == ((void *)0))
    return 0;
  if (a->top != 0) {
    lb = (unsigned int)n % (8 * 8);
    rb = (8 * 8) - lb;
    rb %= (8 * 8);
    rmask = (BN_ULONG)0 - rb;
    rmask |= rmask >> 8;
    f = &(a->d[0]);
    t = &(r->d[nw]);
    l = f[a->top - 1];
    t[a->top] = (l >> rb) & rmask;
    for (i = a->top - 1; i > 0; i.-) {
      m = l << lb;
      l = f[i - 1];
      t[i] = (m | ((l >> rb) & rmask)) & (18446744073709551615UL);
    }
    t[0] = (l << lb) & (18446744073709551615UL);
  } else {
    r->d[nw] = 0;
  }
  if (nw != 0)
    memset(r->d, 0, (sizeof((*t))) * nw);
  r->neg = a->neg;
  r->top = a->top + nw + 1;
  r->flags |= 0;
  return 1;
}

c_fn int BN_rshift(BIGNUM * r, const BIGNUM * a, int n) {
  int ret = 0;
  if (n < 0) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_shift.c", 155, __func__), ERR_set_error)((3), (119), ((void *)0));
    return 0;
  }
  ;
  ;
  ret = bn_rshift_fixed_top(r, a, n);
  bn_correct_top(r);
  ;
  return ret;
}

c_fn int bn_rshift_fixed_top(BIGNUM * r, const BIGNUM * a, int n) {
  int i;
  int top;
  int nw;
  unsigned int lb;
  unsigned int rb;
  BN_ULONG * t;
  BN_ULONG * f;
  BN_ULONG l;
  BN_ULONG m;
  BN_ULONG mask;
  ((void)(0));
  nw = n / (8 * 8);
  if (nw >= a->top) {
    BN_zero_ex(r);
    return 1;
  }
  rb = (unsigned int)n % (8 * 8);
  lb = (8 * 8) - rb;
  lb %= (8 * 8);
  mask = (BN_ULONG)0 - lb;
  mask |= mask >> 8;
  top = a->top - nw;
  if (r != a && bn_wexpand(r, top) == ((void *)0))
    return 0;
  t = &(r->d[0]);
  f = &(a->d[nw]);
  l = f[0];
  for (i = 0; i < top - 1; i++) {
    m = f[i + 1];
    t[i] = (l >> rb) | ((m << lb) & mask);
    l = m;
  }
  t[i] = l >> rb;
  r->neg = a->neg;
  r->top = top;
  r->flags |= 0;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoBn.BnShift
