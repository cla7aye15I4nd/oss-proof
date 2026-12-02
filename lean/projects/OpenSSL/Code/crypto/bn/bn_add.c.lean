import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBn.BnAdd

open C99

c_tu_begin sourceTU "crypto/bn/bn_add.c"

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_typedef unsigned long BN_ULONG;

c_proto void BN_zero_ex(BIGNUM * a);

c_proto int BN_usub(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_uadd(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_ucmp(const BIGNUM * a, const BIGNUM * b);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto BIGNUM * bn_wexpand(BIGNUM * a, int words);

c_proto BN_ULONG bn_add_words(BN_ULONG * rp, const BN_ULONG * ap, const BN_ULONG * bp, int num);

c_proto BN_ULONG bn_sub_words(BN_ULONG * rp, const BN_ULONG * ap, const BN_ULONG * bp, int num);

c_struct bignum_st {
  BN_ULONG * d;
  int top;
  int dmax;
  int neg;
  int flags;
};

c_fn int BN_add(BIGNUM * r, const BIGNUM * a, const BIGNUM * b) {
  int ret;
  int r_neg;
  int cmp_res;
  ;
  ;
  if (a->neg == b->neg) {
    r_neg = a->neg;
    ret = BN_uadd(r, a, b);
  } else {
    cmp_res = BN_ucmp(a, b);
    if (cmp_res > 0) {
      r_neg = a->neg;
      ret = BN_usub(r, a, b);
    } else
      if (cmp_res < 0) {
        r_neg = b->neg;
        ret = BN_usub(r, b, a);
      } else {
        r_neg = 0;
        BN_zero_ex(r);
        ret = 1;
      }
  }
  r->neg = r_neg;
  ;
  return ret;
}

c_fn int BN_sub(BIGNUM * r, const BIGNUM * a, const BIGNUM * b) {
  int ret;
  int r_neg;
  int cmp_res;
  ;
  ;
  if (a->neg != b->neg) {
    r_neg = a->neg;
    ret = BN_uadd(r, a, b);
  } else {
    cmp_res = BN_ucmp(a, b);
    if (cmp_res > 0) {
      r_neg = a->neg;
      ret = BN_usub(r, a, b);
    } else
      if (cmp_res < 0) {
        r_neg = !b->neg;
        ret = BN_usub(r, b, a);
      } else {
        r_neg = 0;
        BN_zero_ex(r);
        ret = 1;
      }
  }
  r->neg = r_neg;
  ;
  return ret;
}

c_fn int BN_uadd(BIGNUM * r, const BIGNUM * a, const BIGNUM * b) {
  int max;
  int min;
  int dif;
  const BN_ULONG * ap;
  const BN_ULONG * bp;
  BN_ULONG * rp;
  BN_ULONG carry;
  BN_ULONG t1;
  BN_ULONG t2;
  ;
  ;
  if (a->top < b->top) {
    const BIGNUM * tmp;
    tmp = a;
    a = b;
    b = tmp;
  }
  max = a->top;
  min = b->top;
  dif = max - min;
  if (bn_wexpand(r, max + 1) == ((void *)0))
    return 0;
  r->top = max;
  if (max == 0)
    goto end;
  ap = a->d;
  bp = b->d;
  rp = r->d;
  carry = bn_add_words(rp, ap, bp, min);
  rp += min;
  ap += min;
  while (dif) {
    dif.-;
    t1 = *(ap++);
    t2 = (t1 + carry) & (18446744073709551615UL);
    *(rp++) = t2;
    carry &= (t2 == 0);
  }
  *rp = carry;
  r->top += (int)carry;
  end:
  r->neg = 0;
  ;
  return 1;
}

c_fn int BN_usub(BIGNUM * r, const BIGNUM * a, const BIGNUM * b) {
  int max;
  int min;
  int dif;
  BN_ULONG t1;
  BN_ULONG t2;
  BN_ULONG borrow;
  BN_ULONG * rp;
  const BN_ULONG * ap;
  const BN_ULONG * bp;
  ;
  ;
  max = a->top;
  min = b->top;
  dif = max - min;
  if (dif < 0) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_add.c", 142, __func__), ERR_set_error)((3), (100), ((void *)0));
    return 0;
  }
  if (bn_wexpand(r, max) == ((void *)0))
    return 0;
  if (max == 0)
    goto end;
  ap = a->d;
  bp = b->d;
  rp = r->d;
  borrow = bn_sub_words(rp, ap, bp, min);
  ap += min;
  rp += min;
  while (dif) {
    dif.-;
    t1 = *(ap++);
    t2 = (t1 - borrow) & (18446744073709551615UL);
    *(rp++) = t2;
    borrow &= (t1 == 0);
  }
  while (max && *.-rp == 0)
    max.-;
  end:
  r->top = max;
  r->neg = 0;
  ;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoBn.BnAdd
