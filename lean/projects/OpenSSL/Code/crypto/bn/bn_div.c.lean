import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBn.BnDiv

open C99

c_tu_begin sourceTU "crypto/bn/bn_div.c"


c_typedef unsigned long size_t;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_typedef unsigned long BN_ULONG;

c_proto int BN_is_zero(const BIGNUM * a);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_num_bits_word(BN_ULONG l);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef unsigned __int128 uint128_t;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto BIGNUM * bn_wexpand(BIGNUM * a, int words);

c_proto void bn_correct_top(BIGNUM * a);

c_proto int bn_lshift_fixed_top(BIGNUM * r, const BIGNUM * a, int n);

c_proto int bn_rshift_fixed_top(BIGNUM * r, const BIGNUM * a, int n);

c_proto int bn_div_fixed_top(BIGNUM * dv, BIGNUM * rem, const BIGNUM * m, const BIGNUM * d, BN_CTX * ctx);

c_proto BN_ULONG bn_mul_words(BN_ULONG * rp, const BN_ULONG * ap, int num, BN_ULONG w);

c_proto BN_ULONG bn_add_words(BN_ULONG * rp, const BN_ULONG * ap, const BN_ULONG * bp, int num);

c_proto BN_ULONG bn_sub_words(BN_ULONG * rp, const BN_ULONG * ap, const BN_ULONG * bp, int num);

c_struct bignum_st {
  BN_ULONG * d;
  int top;
  int dmax;
  int neg;
  int flags;
};

c_fn static int bn_left_align(BIGNUM * num) {
  BN_ULONG * d = num->d;
  BN_ULONG n;
  BN_ULONG m;
  BN_ULONG rmask;
  int top = num->top;
  int rshift = BN_num_bits_word(d[top - 1]);
  int lshift;
  int i;
  lshift = (8 * 8) - rshift;
  rshift %= (8 * 8);
  rmask = (BN_ULONG)0 - rshift;
  rmask |= rmask >> 8;
  for (i = 0, m = 0; i < top; i++) {
    n = d[i];
    d[i] = ((n << lshift) | m) & (18446744073709551615UL);
    m = (n >> rshift) & rmask;
  }
  return lshift;
}

c_fn int BN_div(BIGNUM * dv, BIGNUM * rm, const BIGNUM * num, const BIGNUM * divisor, BN_CTX * ctx) {
  int ret;
  if (BN_is_zero(divisor)) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_div.c", 217, __func__), ERR_set_error)((3), (103), ((void *)0));
    return 0;
  }
  if (divisor->d[divisor->top - 1] == 0) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_div.c", 227, __func__), ERR_set_error)((3), (107), ((void *)0));
    return 0;
  }
  ret = bn_div_fixed_top(dv, rm, num, divisor, ctx);
  if (ret) {
    if (dv != ((void *)0))
      bn_correct_top(dv);
    if (rm != ((void *)0))
      bn_correct_top(rm);
  }
  return ret;
}

c_fn int bn_div_fixed_top(BIGNUM * dv, BIGNUM * rm, const BIGNUM * num, const BIGNUM * divisor, BN_CTX * ctx) {
  int norm_shift;
  int i;
  int j;
  int loop;
  BIGNUM * tmp;
  BIGNUM * snum;
  BIGNUM * sdiv;
  BIGNUM * res;
  BN_ULONG * resp;
  BN_ULONG * wnum;
  BN_ULONG * wnumtop;
  BN_ULONG d0;
  BN_ULONG d1;
  int num_n;
  int div_n;
  int num_neg;
  ((void)(0));
  ;
  ;
  ;
  ;
  BN_CTX_start(ctx);
  res = (dv == ((void *)0)) ? BN_CTX_get(ctx) : dv;
  tmp = BN_CTX_get(ctx);
  snum = BN_CTX_get(ctx);
  sdiv = BN_CTX_get(ctx);
  if (sdiv == ((void *)0))
    goto err;
  if (BN_copy(sdiv, divisor) == ((void *)0))
    goto err;
  norm_shift = bn_left_align(sdiv);
  sdiv->neg = 0;
  if (!(bn_lshift_fixed_top(snum, num, norm_shift)))
    goto err;
  div_n = sdiv->top;
  num_n = snum->top;
  if (num_n <= div_n) {
    if (bn_wexpand(snum, div_n + 1) == ((void *)0))
      goto err;
    memset(&(snum->d[num_n]), 0, (div_n - num_n + 1) * (sizeof(BN_ULONG)));
    snum->top = num_n = div_n + 1;
  }
  loop = num_n - div_n;
  wnum = &(snum->d[loop]);
  wnumtop = &(snum->d[num_n - 1]);
  d0 = sdiv->d[div_n - 1];
  d1 = (div_n == 1) ? 0 : sdiv->d[div_n - 2];
  if (!bn_wexpand(res, loop))
    goto err;
  num_neg = num->neg;
  res->neg = (num_neg ^ divisor->neg);
  res->top = loop;
  res->flags |= 0;
  resp = &(res->d[loop]);
  if (!bn_wexpand(tmp, (div_n + 1)))
    goto err;
  for (i = 0; i < loop; i++, wnumtop.-) {
    BN_ULONG q;
    BN_ULONG l0;
    BN_ULONG n0;
    BN_ULONG n1;
    BN_ULONG rem = 0;
    n0 = wnumtop[0];
    n1 = wnumtop[-1];
    if (n0 == d0)
      q = (18446744073709551615UL);
    else {
      BN_ULONG n2 = (wnumtop == wnum) ? 0 : wnumtop[-2];
      BN_ULONG t2l;
      BN_ULONG t2h;
      q = __c_stmt_expr({ __asm__("divq   %4" : "=a"(q), "=d"(rem) : "a"(n1), "d"(n0), "r"(d0) : "cc"); q; });
      __c_stmt_expr({ uint128_t ret = (uint128_t)(d1) * (q); (t2h) = ret >> 64; (t2l) = ret; });
      for (; ; ) {
        if ((t2h < rem) || ((t2h == rem) && (t2l <= n2)))
          break;
        q.-;
        rem += d0;
        if (rem < d0)
          break;
        if (t2l < d1)
          t2h.-;
        t2l -= d1;
      }
    }
    l0 = bn_mul_words(tmp->d, sdiv->d, div_n, q);
    tmp->d[div_n] = l0;
    wnum.-;
    l0 = bn_sub_words(wnum, wnum, tmp->d, div_n + 1);
    q -= l0;
    for (l0 = 0 - l0, j = 0; j < div_n; j++)
      tmp->d[j] = sdiv->d[j] & l0;
    l0 = bn_add_words(wnum, wnum, tmp->d, div_n);
    (*wnumtop) += l0;
    ((void)(0));
    *.-resp = q;
  }
  snum->neg = num_neg;
  snum->top = div_n;
  snum->flags |= 0;
  if (rm != ((void *)0) && bn_rshift_fixed_top(rm, snum, norm_shift) == 0)
    goto err;
  BN_CTX_end(ctx);
  return 1;
  err:
  ;
  BN_CTX_end(ctx);
  return 0;
}

c_tu_end sourceTU

end OpenSSL.CryptoBn.BnDiv
