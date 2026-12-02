import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBn.BnWord

open C99

c_tu_begin sourceTU "crypto/bn/bn_word.c"

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_typedef unsigned long BN_ULONG;

c_proto int BN_is_zero(const BIGNUM * a);

c_proto void BN_zero_ex(BIGNUM * a);

c_proto int BN_num_bits_word(BN_ULONG l);

c_proto void BN_set_negative(BIGNUM * b, int n);

c_proto BN_ULONG BN_div_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_add_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_sub_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_set_word(BIGNUM * a, BN_ULONG w);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_lshift(BIGNUM * r, const BIGNUM * a, int n);

c_proto BIGNUM * BN_dup(const BIGNUM * a);

c_proto BIGNUM * bn_wexpand(BIGNUM * a, int words);

c_proto BN_ULONG bn_mul_words(BN_ULONG * rp, const BN_ULONG * ap, int num, BN_ULONG w);

c_proto BN_ULONG bn_div_words(BN_ULONG h, BN_ULONG l, BN_ULONG d);

c_struct bignum_st {
  BN_ULONG * d;
  int top;
  int dmax;
  int neg;
  int flags;
};

c_fn BN_ULONG BN_mod_word(const BIGNUM * a, BN_ULONG w) {
  BN_ULONG ret = 0;
  int i;
  if (w == 0)
    return (BN_ULONG)-1;
  if (w > ((BN_ULONG)1 << 32)) {
    BIGNUM * tmp = BN_dup(a);
    if (tmp == ((void *)0))
      return (BN_ULONG)-1;
    ret = BN_div_word(tmp, w);
    BN_free(tmp);
    return ret;
  }
  ;
  w &= (18446744073709551615UL);
  for (i = a->top - 1; i >= 0; i.-) {
    ret = ((ret << 32) | ((a->d[i] >> 32) & (4294967295L))) % w;
    ret = ((ret << 32) | (a->d[i] & (4294967295L))) % w;
  }
  return (BN_ULONG)ret;
}

c_fn BN_ULONG BN_div_word(BIGNUM * a, BN_ULONG w) {
  BN_ULONG ret = 0;
  int i;
  int j;
  ;
  w &= (18446744073709551615UL);
  if (!w)
    return (BN_ULONG)-1;
  if (a->top == 0)
    return 0;
  j = (8 * 8) - BN_num_bits_word(w);
  w <<= j;
  if (!BN_lshift(a, a, j))
    return (BN_ULONG)-1;
  for (i = a->top - 1; i >= 0; i.-) {
    BN_ULONG l;
    BN_ULONG d;
    l = a->d[i];
    d = bn_div_words(ret, l, w);
    ret = (l - ((d * w) & (18446744073709551615UL))) & (18446744073709551615UL);
    a->d[i] = d;
  }
  if ((a->top > 0) && (a->d[a->top - 1] == 0))
    a->top.-;
  ret >>= j;
  if (!a->top)
    a->neg = 0;
  ;
  return ret;
}

c_fn int BN_add_word(BIGNUM * a, BN_ULONG w) {
  BN_ULONG l;
  int i;
  ;
  w &= (18446744073709551615UL);
  if (!w)
    return 1;
  if (BN_is_zero(a))
    return BN_set_word(a, w);
  if (a->neg) {
    a->neg = 0;
    i = BN_sub_word(a, w);
    if (!BN_is_zero(a))
      a->neg = !(a->neg);
    return i;
  }
  for (i = 0; w != 0 && i < a->top; i++) {
    a->d[i] = l = (a->d[i] + w) & (18446744073709551615UL);
    w = (w > l) ? 1 : 0;
  }
  if (w && i == a->top) {
    if (bn_wexpand(a, a->top + 1) == ((void *)0))
      return 0;
    a->top++;
    a->d[i] = w;
  }
  ;
  return 1;
}

c_fn int BN_sub_word(BIGNUM * a, BN_ULONG w) {
  int i;
  ;
  w &= (18446744073709551615UL);
  if (!w)
    return 1;
  if (BN_is_zero(a)) {
    i = BN_set_word(a, w);
    if (i != 0)
      BN_set_negative(a, 1);
    return i;
  }
  if (a->neg) {
    a->neg = 0;
    i = BN_add_word(a, w);
    a->neg = 1;
    return i;
  }
  if ((a->top == 1) && (a->d[0] < w)) {
    a->d[0] = w - a->d[0];
    a->neg = 1;
    return 1;
  }
  i = 0;
  for (; ; ) {
    if (a->d[i] >= w) {
      a->d[i] -= w;
      break;
    } else {
      a->d[i] = (a->d[i] - w) & (18446744073709551615UL);
      i++;
      w = 1;
    }
  }
  if ((a->d[i] == 0) && (i == (a->top - 1)))
    a->top.-;
  ;
  return 1;
}

c_fn int BN_mul_word(BIGNUM * a, BN_ULONG w) {
  BN_ULONG ll;
  ;
  w &= (18446744073709551615UL);
  if (a->top) {
    if (w == 0)
      BN_zero_ex(a);
    else {
      ll = bn_mul_words(a->d, a->d, a->top, w);
      if (ll) {
        if (bn_wexpand(a, a->top + 1) == ((void *)0))
          return 0;
        a->d[a->top++] = ll;
      }
    }
  }
  ;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoBn.BnWord
