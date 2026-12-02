import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBn.BnMul

open C99

c_tu_begin sourceTU "crypto/bn/bn_mul.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_typedef unsigned long BN_ULONG;

c_proto void BN_zero_ex(BIGNUM * a);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_num_bits_word(BN_ULONG l);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_proto BIGNUM * bn_wexpand(BIGNUM * a, int words);

c_proto void bn_correct_top(BIGNUM * a);

c_proto int bn_mul_fixed_top(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto BN_ULONG bn_mul_add_words(BN_ULONG * rp, const BN_ULONG * ap, int num, BN_ULONG w);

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

c_proto void bn_mul_normal(BN_ULONG * r, BN_ULONG * a, int na, BN_ULONG * b, int nb);

c_proto void bn_mul_comba8(BN_ULONG * r, BN_ULONG * a, BN_ULONG * b);

c_proto void bn_mul_comba4(BN_ULONG * r, BN_ULONG * a, BN_ULONG * b);

c_proto int bn_cmp_part_words(const BN_ULONG * a, const BN_ULONG * b, int cl, int dl);

c_proto void bn_mul_recursive(BN_ULONG * r, BN_ULONG * a, BN_ULONG * b, int n2, int dna, int dnb, BN_ULONG * t);

c_proto void bn_mul_part_recursive(BN_ULONG * r, BN_ULONG * a, BN_ULONG * b, int n, int tna, int tnb, BN_ULONG * t);

c_proto void bn_mul_low_normal(BN_ULONG * r, BN_ULONG * a, BN_ULONG * b, int n);

c_proto void bn_mul_low_recursive(BN_ULONG * r, BN_ULONG * a, BN_ULONG * b, int n2, BN_ULONG * t);

c_proto BN_ULONG bn_sub_part_words(BN_ULONG * r, const BN_ULONG * a, const BN_ULONG * b, int cl, int dl);

c_fn BN_ULONG bn_sub_part_words(BN_ULONG * r, const BN_ULONG * a, const BN_ULONG * b, int cl, int dl) {
  BN_ULONG c;
  BN_ULONG t;
  ((void)(0));
  c = bn_sub_words(r, a, b, cl);
  if (dl == 0)
    return c;
  r += cl;
  a += cl;
  b += cl;
  if (dl < 0) {
    for (; ; ) {
      t = b[0];
      r[0] = (0 - t - c) & (18446744073709551615UL);
      if (t != 0)
        c = 1;
      if (++dl >= 0)
        break;
      t = b[1];
      r[1] = (0 - t - c) & (18446744073709551615UL);
      if (t != 0)
        c = 1;
      if (++dl >= 0)
        break;
      t = b[2];
      r[2] = (0 - t - c) & (18446744073709551615UL);
      if (t != 0)
        c = 1;
      if (++dl >= 0)
        break;
      t = b[3];
      r[3] = (0 - t - c) & (18446744073709551615UL);
      if (t != 0)
        c = 1;
      if (++dl >= 0)
        break;
      b += 4;
      r += 4;
    }
  } else {
    int save_dl = dl;
    while (c) {
      t = a[0];
      r[0] = (t - c) & (18446744073709551615UL);
      if (t != 0)
        c = 0;
      if (.-dl <= 0)
        break;
      t = a[1];
      r[1] = (t - c) & (18446744073709551615UL);
      if (t != 0)
        c = 0;
      if (.-dl <= 0)
        break;
      t = a[2];
      r[2] = (t - c) & (18446744073709551615UL);
      if (t != 0)
        c = 0;
      if (.-dl <= 0)
        break;
      t = a[3];
      r[3] = (t - c) & (18446744073709551615UL);
      if (t != 0)
        c = 0;
      if (.-dl <= 0)
        break;
      save_dl = dl;
      a += 4;
      r += 4;
    }
    if (dl > 0) {
      if (save_dl > dl) {
        switch (save_dl - dl) {
        case 1:
          r[1] = a[1];
        if (.-dl <= 0)
          break;
        case 2:
          r[2] = a[2];
        if (.-dl <= 0)
          break;
        case 3:
          r[3] = a[3];
        if (.-dl <= 0)
          break;
        }
        a += 4;
        r += 4;
      }
    }
    if (dl > 0) {
      for (; ; ) {
        r[0] = a[0];
        if (.-dl <= 0)
          break;
        r[1] = a[1];
        if (.-dl <= 0)
          break;
        r[2] = a[2];
        if (.-dl <= 0)
          break;
        r[3] = a[3];
        if (.-dl <= 0)
          break;
        a += 4;
        r += 4;
      }
    }
  }
  return c;
}

c_fn void bn_mul_recursive(BN_ULONG * r, BN_ULONG * a, BN_ULONG * b, int n2, int dna, int dnb, BN_ULONG * t) {
  int n = n2 / 2;
  int c1;
  int c2;
  int tna = n + dna;
  int tnb = n + dnb;
  unsigned int neg;
  unsigned int zero;
  BN_ULONG ln;
  BN_ULONG lo;
  BN_ULONG * p;
  if (n2 == 8 && dna == 0 && dnb == 0) {
    bn_mul_comba8(r, a, b);
    return;
  }
  if (n2 < (16)) {
    bn_mul_normal(r, a, n2 + dna, b, n2 + dnb);
    if ((dna + dnb) < 0)
      memset(&r[2 * n2 + dna + dnb], 0, (sizeof(BN_ULONG)) * -(dna + dnb));
    return;
  }
  c1 = bn_cmp_part_words(a, &(a[n]), tna, n - tna);
  c2 = bn_cmp_part_words(&(b[n]), b, tnb, tnb - n);
  zero = neg = 0;
  switch (c1 * 3 + c2) {
  case -4:
    bn_sub_part_words(t, &(a[n]), a, tna, tna - n);
  bn_sub_part_words(&(t[n]), b, &(b[n]), tnb, n - tnb);
  break;
  case -3:
    zero = 1;
  break;
  case -2:
    bn_sub_part_words(t, &(a[n]), a, tna, tna - n);
  bn_sub_part_words(&(t[n]), &(b[n]), b, tnb, tnb - n);
  neg = 1;
  break;
  case -1:
  case 0:
  case 1:
    zero = 1;
  break;
  case 2:
    bn_sub_part_words(t, a, &(a[n]), tna, n - tna);
  bn_sub_part_words(&(t[n]), b, &(b[n]), tnb, n - tnb);
  neg = 1;
  break;
  case 3:
    zero = 1;
  break;
  case 4:
    bn_sub_part_words(t, a, &(a[n]), tna, n - tna);
  bn_sub_part_words(&(t[n]), &(b[n]), b, tnb, tnb - n);
  break;
  }
  if (n == 4 && dna == 0 && dnb == 0) {
    if (!zero)
      bn_mul_comba4(&(t[n2]), t, &(t[n]));
    else
      memset(&t[n2], 0, (sizeof((*t))) * 8);
    bn_mul_comba4(r, a, b);
    bn_mul_comba4(&(r[n2]), &(a[n]), &(b[n]));
  } else
    if (n == 8 && dna == 0 && dnb == 0) {
      if (!zero)
        bn_mul_comba8(&(t[n2]), t, &(t[n]));
      else
        memset(&t[n2], 0, (sizeof((*t))) * 16);
      bn_mul_comba8(r, a, b);
      bn_mul_comba8(&(r[n2]), &(a[n]), &(b[n]));
    } else {
      p = &(t[n2 * 2]);
      if (!zero)
        bn_mul_recursive(&(t[n2]), t, &(t[n]), n, 0, 0, p);
      else
        memset(&t[n2], 0, (sizeof((*t))) * n2);
      bn_mul_recursive(r, a, b, n, 0, 0, p);
      bn_mul_recursive(&(r[n2]), &(a[n]), &(b[n]), n, dna, dnb, p);
    }
  c1 = (int)(bn_add_words(t, r, &(r[n2]), n2));
  if (neg) {
    c1 -= (int)(bn_sub_words(&(t[n2]), t, &(t[n2]), n2));
  } else {
    c1 += (int)(bn_add_words(&(t[n2]), &(t[n2]), t, n2));
  }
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

c_fn void bn_mul_part_recursive(BN_ULONG * r, BN_ULONG * a, BN_ULONG * b, int n, int tna, int tnb, BN_ULONG * t) {
  int i;
  int j;
  int n2 = n * 2;
  int c1;
  int c2;
  int neg;
  BN_ULONG ln;
  BN_ULONG lo;
  BN_ULONG * p;
  if (n < 8) {
    bn_mul_normal(r, a, n + tna, b, n + tnb);
    return;
  }
  c1 = bn_cmp_part_words(a, &(a[n]), tna, n - tna);
  c2 = bn_cmp_part_words(&(b[n]), b, tnb, tnb - n);
  neg = 0;
  switch (c1 * 3 + c2) {
  case -4:
    bn_sub_part_words(t, &(a[n]), a, tna, tna - n);
  bn_sub_part_words(&(t[n]), b, &(b[n]), tnb, n - tnb);
  break;
  case -3:
  case -2:
    bn_sub_part_words(t, &(a[n]), a, tna, tna - n);
  bn_sub_part_words(&(t[n]), &(b[n]), b, tnb, tnb - n);
  neg = 1;
  break;
  case -1:
  case 0:
  case 1:
  case 2:
    bn_sub_part_words(t, a, &(a[n]), tna, n - tna);
  bn_sub_part_words(&(t[n]), b, &(b[n]), tnb, n - tnb);
  neg = 1;
  break;
  case 3:
  case 4:
    bn_sub_part_words(t, a, &(a[n]), tna, n - tna);
  bn_sub_part_words(&(t[n]), &(b[n]), b, tnb, tnb - n);
  break;
  }
  if (n == 8) {
    bn_mul_comba8(&(t[n2]), t, &(t[n]));
    bn_mul_comba8(r, a, b);
    bn_mul_normal(&(r[n2]), &(a[n]), tna, &(b[n]), tnb);
    memset(&r[n2 + tna + tnb], 0, (sizeof((*r))) * (n2 - tna - tnb));
  } else {
    p = &(t[n2 * 2]);
    bn_mul_recursive(&(t[n2]), t, &(t[n]), n, 0, 0, p);
    bn_mul_recursive(r, a, b, n, 0, 0, p);
    i = n / 2;
    if (tna > tnb)
      j = tna - i;
    else
      j = tnb - i;
    if (j == 0) {
      bn_mul_recursive(&(r[n2]), &(a[n]), &(b[n]), i, tna - i, tnb - i, p);
      memset(&r[n2 + i * 2], 0, (sizeof((*r))) * (n2 - i * 2));
    } else
      if (j > 0) {
        bn_mul_part_recursive(&(r[n2]), &(a[n]), &(b[n]), i, tna - i, tnb - i, p);
        memset(&(r[n2 + tna + tnb]), 0, (sizeof(BN_ULONG)) * (n2 - tna - tnb));
      } else {
        memset(&r[n2], 0, (sizeof((*r))) * n2);
        if (tna < (16) && tnb < (16)) {
          bn_mul_normal(&(r[n2]), &(a[n]), tna, &(b[n]), tnb);
        } else {
          for (; ; ) {
            i /= 2;
            if (i < tna || i < tnb) {
              bn_mul_part_recursive(&(r[n2]), &(a[n]), &(b[n]), i, tna - i, tnb - i, p);
              break;
            } else
              if (i == tna || i == tnb) {
                bn_mul_recursive(&(r[n2]), &(a[n]), &(b[n]), i, tna - i, tnb - i, p);
                break;
              }
          }
        }
      }
  }
  c1 = (int)(bn_add_words(t, r, &(r[n2]), n2));
  if (neg) {
    c1 -= (int)(bn_sub_words(&(t[n2]), t, &(t[n2]), n2));
  } else {
    c1 += (int)(bn_add_words(&(t[n2]), &(t[n2]), t, n2));
  }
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

c_fn void bn_mul_low_recursive(BN_ULONG * r, BN_ULONG * a, BN_ULONG * b, int n2, BN_ULONG * t) {
  int n = n2 / 2;
  bn_mul_recursive(r, a, b, n, 0, 0, &(t[0]));
  if (n >= (32)) {
    bn_mul_low_recursive(&(t[0]), &(a[0]), &(b[n]), n, &(t[n2]));
    bn_add_words(&(r[n]), &(r[n]), &(t[0]), n);
    bn_mul_low_recursive(&(t[0]), &(a[n]), &(b[0]), n, &(t[n2]));
    bn_add_words(&(r[n]), &(r[n]), &(t[0]), n);
  } else {
    bn_mul_low_normal(&(t[0]), &(a[0]), &(b[n]), n);
    bn_mul_low_normal(&(t[n]), &(a[n]), &(b[0]), n);
    bn_add_words(&(r[n]), &(r[n]), &(t[0]), n);
    bn_add_words(&(r[n]), &(r[n]), &(t[n]), n);
  }
}

c_fn int BN_mul(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx) {
  int ret = bn_mul_fixed_top(r, a, b, ctx);
  bn_correct_top(r);
  ;
  return ret;
}

c_fn int bn_mul_fixed_top(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx) {
  int ret = 0;
  int top;
  int al;
  int bl;
  BIGNUM * rr;
  int i;
  BIGNUM * t = ((void *)0);
  int j = 0;
  int k;
  ;
  ;
  ;
  al = a->top;
  bl = b->top;
  if ((al == 0) || (bl == 0)) {
    BN_zero_ex(r);
    return 1;
  }
  top = al + bl;
  BN_CTX_start(ctx);
  if ((r == a) || (r == b)) {
    if ((rr = BN_CTX_get(ctx)) == ((void *)0))
      goto err;
  } else
    rr = r;
  i = al - bl;
  if (i == 0) {
    if (al == 8) {
      if (bn_wexpand(rr, 16) == ((void *)0))
        goto err;
      rr->top = 16;
      bn_mul_comba8(rr->d, a->d, b->d);
      goto end;
    }
  }
  if ((al >= (16)) && (bl >= (16))) {
    if (i >= -1 && i <= 1) {
      if (i >= 0) {
        j = BN_num_bits_word((BN_ULONG)al);
      }
      if (i == -1) {
        j = BN_num_bits_word((BN_ULONG)bl);
      }
      j = 1 << (j - 1);
      ((void)(0));
      k = j + j;
      t = BN_CTX_get(ctx);
      if (t == ((void *)0))
        goto err;
      if (al > j || bl > j) {
        if (bn_wexpand(t, k * 4) == ((void *)0))
          goto err;
        if (bn_wexpand(rr, k * 4) == ((void *)0))
          goto err;
        bn_mul_part_recursive(rr->d, a->d, b->d, j, al - j, bl - j, t->d);
      } else {
        if (bn_wexpand(t, k * 2) == ((void *)0))
          goto err;
        if (bn_wexpand(rr, k * 2) == ((void *)0))
          goto err;
        bn_mul_recursive(rr->d, a->d, b->d, j, al - j, bl - j, t->d);
      }
      rr->top = top;
      goto end;
    }
  }
  if (bn_wexpand(rr, top) == ((void *)0))
    goto err;
  rr->top = top;
  bn_mul_normal(rr->d, a->d, al, b->d, bl);
  end:
  rr->neg = a->neg ^ b->neg;
  rr->flags |= 0;
  if (r != rr && BN_copy(r, rr) == ((void *)0))
    goto err;
  ret = 1;
  err:
  ;
  BN_CTX_end(ctx);
  return ret;
}

c_fn void bn_mul_normal(BN_ULONG * r, BN_ULONG * a, int na, BN_ULONG * b, int nb) {
  BN_ULONG * rr;
  if (na < nb) {
    int itmp;
    BN_ULONG * ltmp;
    itmp = na;
    na = nb;
    nb = itmp;
    ltmp = a;
    a = b;
    b = ltmp;
  }
  rr = &(r[na]);
  if (nb <= 0) {
    (void)bn_mul_words(r, a, na, 0);
    return;
  } else
    rr[0] = bn_mul_words(r, a, na, b[0]);
  for (; ; ) {
    if (.-nb <= 0)
      return;
    rr[1] = bn_mul_add_words(&(r[1]), a, na, b[1]);
    if (.-nb <= 0)
      return;
    rr[2] = bn_mul_add_words(&(r[2]), a, na, b[2]);
    if (.-nb <= 0)
      return;
    rr[3] = bn_mul_add_words(&(r[3]), a, na, b[3]);
    if (.-nb <= 0)
      return;
    rr[4] = bn_mul_add_words(&(r[4]), a, na, b[4]);
    rr += 4;
    r += 4;
    b += 4;
  }
}

c_fn void bn_mul_low_normal(BN_ULONG * r, BN_ULONG * a, BN_ULONG * b, int n) {
  bn_mul_words(r, a, n, b[0]);
  for (; ; ) {
    if (.-n <= 0)
      return;
    bn_mul_add_words(&(r[1]), a, n, b[1]);
    if (.-n <= 0)
      return;
    bn_mul_add_words(&(r[2]), a, n, b[2]);
    if (.-n <= 0)
      return;
    bn_mul_add_words(&(r[3]), a, n, b[3]);
    if (.-n <= 0)
      return;
    bn_mul_add_words(&(r[4]), a, n, b[4]);
    r += 4;
    b += 4;
  }
}

c_tu_end sourceTU

end OpenSSL.CryptoBn.BnMul
