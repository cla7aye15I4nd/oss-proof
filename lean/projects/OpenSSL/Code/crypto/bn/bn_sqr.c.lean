import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBn.BnSqr

open C99

c_tu_begin sourceTU "crypto/bn/bn_sqr.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_typedef unsigned long BN_ULONG;

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_num_bits_word(BN_ULONG l);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_proto BIGNUM * bn_wexpand(BIGNUM * a, int words);

c_proto void bn_correct_top(BIGNUM * a);

c_proto int bn_sqr_fixed_top(BIGNUM * r, const BIGNUM * a, BN_CTX * ctx);

c_proto BN_ULONG bn_mul_add_words(BN_ULONG * rp, const BN_ULONG * ap, int num, BN_ULONG w);

c_proto BN_ULONG bn_mul_words(BN_ULONG * rp, const BN_ULONG * ap, int num, BN_ULONG w);

c_proto void bn_sqr_words(BN_ULONG * rp, const BN_ULONG * ap, int num);

c_proto BN_ULONG bn_add_words(BN_ULONG * rp, const BN_ULONG * ap, const BN_ULONG * bp, int num);

c_proto BN_ULONG bn_sub_words(BN_ULONG * rp, const BN_ULONG * ap, const BN_ULONG * bp, int num);

c_struct bignum_st {
  BN_ULONG * d;
  int top;
  int dmax;
  int neg;
  int flags;
};

c_proto void bn_sqr_normal(BN_ULONG * r, const BN_ULONG * a, int n, BN_ULONG * tmp);

c_proto void bn_sqr_comba8(BN_ULONG * r, const BN_ULONG * a);

c_proto void bn_sqr_comba4(BN_ULONG * r, const BN_ULONG * a);

c_proto int bn_cmp_words(const BN_ULONG * a, const BN_ULONG * b, int n);

c_proto void bn_sqr_recursive(BN_ULONG * r, const BN_ULONG * a, int n2, BN_ULONG * t);

c_fn int BN_sqr(BIGNUM * r, const BIGNUM * a, BN_CTX * ctx) {
  int ret = bn_sqr_fixed_top(r, a, ctx);
  bn_correct_top(r);
  ;
  return ret;
}

c_fn int bn_sqr_fixed_top(BIGNUM * r, const BIGNUM * a, BN_CTX * ctx) {
  int max;
  int al;
  int ret = 0;
  BIGNUM * tmp;
  BIGNUM * rr;
  ;
  al = a->top;
  if (al <= 0) {
    r->top = 0;
    r->neg = 0;
    return 1;
  }
  BN_CTX_start(ctx);
  rr = (a != r) ? r : BN_CTX_get(ctx);
  tmp = BN_CTX_get(ctx);
  if (rr == ((void *)0) || tmp == ((void *)0))
    goto err;
  max = 2 * al;
  if (bn_wexpand(rr, max) == ((void *)0))
    goto err;
  if (al == 4) {
    bn_sqr_comba4(rr->d, a->d);
  } else
    if (al == 8) {
      bn_sqr_comba8(rr->d, a->d);
    } else {
      if (al < (16)) {
        BN_ULONG t[32];
        bn_sqr_normal(rr->d, a->d, al, t);
      } else {
        int j;
        int k;
        j = BN_num_bits_word((BN_ULONG)al);
        j = 1 << (j - 1);
        k = j + j;
        if (al == j) {
          if (bn_wexpand(tmp, k * 2) == ((void *)0))
            goto err;
          bn_sqr_recursive(rr->d, a->d, al, tmp->d);
        } else {
          if (bn_wexpand(tmp, max) == ((void *)0))
            goto err;
          bn_sqr_normal(rr->d, a->d, al, tmp->d);
        }
      }
    }
  rr->neg = 0;
  rr->top = max;
  rr->flags |= 0;
  if (r != rr && BN_copy(r, rr) == ((void *)0))
    goto err;
  ret = 1;
  err:
  ;
  ;
  BN_CTX_end(ctx);
  return ret;
}

c_fn void bn_sqr_normal(BN_ULONG * r, const BN_ULONG * a, int n, BN_ULONG * tmp) {
  int i;
  int j;
  int max;
  const BN_ULONG * ap;
  BN_ULONG * rp;
  max = n * 2;
  ap = a;
  rp = r;
  rp[0] = rp[max - 1] = 0;
  rp++;
  j = n;
  if (.-j > 0) {
    ap++;
    rp[j] = bn_mul_words(rp, ap, j, ap[-1]);
    rp += 2;
  }
  for (i = n - 2; i > 0; i.-) {
    j.-;
    ap++;
    rp[j] = bn_mul_add_words(rp, ap, j, ap[-1]);
    rp += 2;
  }
  bn_add_words(r, r, r, max);
  bn_sqr_words(tmp, a, n);
  bn_add_words(r, r, tmp, max);
}

c_fn void bn_sqr_recursive(BN_ULONG * r, const BN_ULONG * a, int n2, BN_ULONG * t) {
  int n = n2 / 2;
  int zero;
  int c1;
  BN_ULONG ln;
  BN_ULONG lo;
  BN_ULONG * p;
  if (n2 == 4) {
    bn_sqr_comba4(r, a);
    return;
  } else
    if (n2 == 8) {
      bn_sqr_comba8(r, a);
      return;
    }
  if (n2 < (16)) {
    bn_sqr_normal(r, a, n2, t);
    return;
  }
  c1 = bn_cmp_words(a, &(a[n]), n);
  zero = 0;
  if (c1 > 0)
    bn_sub_words(t, a, &(a[n]), n);
  else
    if (c1 < 0)
      bn_sub_words(t, &(a[n]), a, n);
    else
      zero = 1;
  p = &(t[n2 * 2]);
  if (!zero)
    bn_sqr_recursive(&(t[n2]), t, n, p);
  else
    memset(&t[n2], 0, (sizeof((*t))) * n2);
  bn_sqr_recursive(r, a, n, p);
  bn_sqr_recursive(&(r[n2]), &(a[n]), n, p);
  c1 = (int)(bn_add_words(t, r, &(r[n2]), n2));
  c1 -= (int)(bn_sub_words(&(t[n2]), t, &(t[n2]), n2));
  c1 += (int)(bn_add_words(&(r[n]), &(r[n]), &(t[n2]), n2));
  if (c1) {
    p = &(r[n + n2]);
    lo = *p;
    ln = (lo + c1) & (18446744073709551615UL);
    *p = ln;
    if (ln < (BN_ULONG)c1) {
      do {
        p++;
        lo = *p;
        ln = (lo + 1) & (18446744073709551615UL);
        *p = ln;
      } while (ln == 0);
    }
  }
}

c_tu_end sourceTU

end OpenSSL.CryptoBn.BnSqr
