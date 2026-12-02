import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBn.BnMod

open C99

c_tu_begin sourceTU "crypto/bn/bn_mod.c"


c_typedef unsigned long size_t;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_pp "void * CRYPTO_malloc_array(size_t, size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc_array(size_t num, size_t size, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef unsigned long BN_ULONG;

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_proto int BN_sub(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_add(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_mul(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto int BN_sqr(BIGNUM * r, const BIGNUM * a, BN_CTX * ctx);

c_proto int BN_div(BIGNUM * dv, BIGNUM * rem, const BIGNUM * m, const BIGNUM * d, BN_CTX * ctx);

c_proto int BN_nnmod(BIGNUM * r, const BIGNUM * a, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_mod_lshift_quick(BIGNUM * r, const BIGNUM * a, int n, const BIGNUM * m);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_lshift(BIGNUM * r, const BIGNUM * a, int n);

c_proto int BN_lshift1(BIGNUM * r, const BIGNUM * a);

c_proto BIGNUM * BN_dup(const BIGNUM * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto BIGNUM * bn_wexpand(BIGNUM * a, int words);

c_proto void bn_correct_top(BIGNUM * a);

c_proto int bn_mod_add_fixed_top(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m);

c_proto BN_ULONG bn_sub_words(BN_ULONG * rp, const BN_ULONG * ap, const BN_ULONG * bp, int num);

c_struct bignum_st {
  BN_ULONG * d;
  int top;
  int dmax;
  int neg;
  int flags;
};

c_fn int BN_nnmod(BIGNUM * r, const BIGNUM * a, const BIGNUM * m, BN_CTX * ctx) {
  if (r == m) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_mod.c", 22, __func__), ERR_set_error)((3), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (!(BN_div(((void *)0), (r), (a), (m), (ctx))))
    return 0;
  if (!r->neg)
    return 1;
  return (m->neg ? BN_sub : BN_add)(r, r, m);
}

c_fn int BN_mod_add(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m, BN_CTX * ctx) {
  if (!BN_add(r, a, b))
    return 0;
  return BN_nnmod(r, r, m, ctx);
}

c_fn int bn_mod_add_fixed_top(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m) {
  size_t i;
  size_t ai;
  size_t bi;
  size_t mtop = m->top;
  BN_ULONG storage[16];
  BN_ULONG carry;
  BN_ULONG temp;
  BN_ULONG mask;
  BN_ULONG * rp;
  BN_ULONG * tp = storage;
  const BN_ULONG * ap;
  const BN_ULONG * bp;
  if (bn_wexpand(r, (int)mtop) == ((void *)0))
    return 0;
  if (mtop > ((sizeof((storage))) / (sizeof(((storage)[0]))))) {
    tp = CRYPTO_malloc_array(mtop, (sizeof(BN_ULONG)), "crypto/bn/bn_mod.c", 66);
    if (tp == ((void *)0))
      return 0;
  }
  ap = a->d != ((void *)0) ? a->d : tp;
  bp = b->d != ((void *)0) ? b->d : tp;
  for (i = 0, ai = 0, bi = 0, carry = 0; i < mtop; ) {
    mask = (BN_ULONG)0 - ((i - a->top) >> (8 * (sizeof((i))) - 1));
    temp = ((ap[ai] & mask) + carry) & (18446744073709551615UL);
    carry = (temp < carry);
    mask = (BN_ULONG)0 - ((i - b->top) >> (8 * (sizeof((i))) - 1));
    tp[i] = ((bp[bi] & mask) + temp) & (18446744073709551615UL);
    carry += (tp[i] < temp);
    i++;
    ai += (i - a->dmax) >> (8 * (sizeof((i))) - 1);
    bi += (i - b->dmax) >> (8 * (sizeof((i))) - 1);
  }
  rp = r->d;
  carry -= bn_sub_words(rp, tp, m->d, (int)mtop);
  for (i = 0; i < mtop; i++) {
    rp[i] = (carry & tp[i]) | (~carry & rp[i]);
    ((volatile BN_ULONG *)tp)[i] = 0;
  }
  r->top = (int)mtop;
  r->flags |= 0;
  r->neg = 0;
  if (tp != storage)
    CRYPTO_free(tp, "crypto/bn/bn_mod.c", 98);
  return 1;
}

c_fn int BN_mod_add_quick(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m) {
  int ret = bn_mod_add_fixed_top(r, a, b, m);
  if (ret)
    bn_correct_top(r);
  return ret;
}

c_fn int BN_mod_sub(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m, BN_CTX * ctx) {
  if (!BN_sub(r, a, b))
    return 0;
  return BN_nnmod(r, r, m, ctx);
}

c_fn int bn_mod_sub_fixed_top(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m) {
  size_t i;
  size_t ai;
  size_t bi;
  size_t mtop = m->top;
  BN_ULONG borrow;
  BN_ULONG carry;
  BN_ULONG ta;
  BN_ULONG tb;
  BN_ULONG mask;
  BN_ULONG * rp;
  const BN_ULONG * ap;
  const BN_ULONG * bp;
  if (bn_wexpand(r, (int)mtop) == ((void *)0))
    return 0;
  rp = r->d;
  ap = a->d != ((void *)0) ? a->d : rp;
  bp = b->d != ((void *)0) ? b->d : rp;
  for (i = 0, ai = 0, bi = 0, borrow = 0; i < mtop; ) {
    mask = (BN_ULONG)0 - ((i - a->top) >> (8 * (sizeof((i))) - 1));
    ta = ap[ai] & mask;
    mask = (BN_ULONG)0 - ((i - b->top) >> (8 * (sizeof((i))) - 1));
    tb = bp[bi] & mask;
    rp[i] = ta - tb - borrow;
    if (ta != tb)
      borrow = (ta < tb);
    i++;
    ai += (i - a->dmax) >> (8 * (sizeof((i))) - 1);
    bi += (i - b->dmax) >> (8 * (sizeof((i))) - 1);
  }
  ap = m->d;
  for (i = 0, mask = 0 - borrow, carry = 0; i < mtop; i++) {
    ta = ((ap[i] & mask) + carry) & (18446744073709551615UL);
    carry = (ta < carry);
    rp[i] = (rp[i] + ta) & (18446744073709551615UL);
    carry += (rp[i] < ta);
  }
  borrow -= carry;
  for (i = 0, mask = 0 - borrow, carry = 0; i < mtop; i++) {
    ta = ((ap[i] & mask) + carry) & (18446744073709551615UL);
    carry = (ta < carry);
    rp[i] = (rp[i] + ta) & (18446744073709551615UL);
    carry += (rp[i] < ta);
  }
  r->top = (int)mtop;
  r->flags |= 0;
  r->neg = 0;
  return 1;
}

c_fn int BN_mod_sub_quick(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m) {
  if (r == m) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_mod.c", 194, __func__), ERR_set_error)((3), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (!BN_sub(r, a, b))
    return 0;
  if (r->neg)
    return BN_add(r, r, m);
  return 1;
}

c_fn int BN_mod_mul(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m, BN_CTX * ctx) {
  BIGNUM * t;
  int ret = 0;
  ;
  ;
  ;
  BN_CTX_start(ctx);
  if ((t = BN_CTX_get(ctx)) == ((void *)0))
    goto err;
  if (a == b) {
    if (!BN_sqr(t, a, ctx))
      goto err;
  } else {
    if (!BN_mul(t, a, b, ctx))
      goto err;
  }
  if (!BN_nnmod(r, t, m, ctx))
    goto err;
  ;
  ret = 1;
  err:
  BN_CTX_end(ctx);
  return ret;
}

c_fn int BN_mod_sqr(BIGNUM * r, const BIGNUM * a, const BIGNUM * m, BN_CTX * ctx) {
  if (!BN_sqr(r, a, ctx))
    return 0;
  return BN_div(((void *)0), (r), (r), (m), (ctx));
}

c_fn int BN_mod_lshift1(BIGNUM * r, const BIGNUM * a, const BIGNUM * m, BN_CTX * ctx) {
  if (!BN_lshift1(r, a))
    return 0;
  ;
  return BN_nnmod(r, r, m, ctx);
}

c_fn int BN_mod_lshift1_quick(BIGNUM * r, const BIGNUM * a, const BIGNUM * m) {
  if (!BN_lshift1(r, a))
    return 0;
  ;
  if (BN_cmp(r, m) >= 0)
    return BN_sub(r, r, m);
  return 1;
}

c_fn int BN_mod_lshift(BIGNUM * r, const BIGNUM * a, int n, const BIGNUM * m, BN_CTX * ctx) {
  BIGNUM * abs_m = ((void *)0);
  int ret;
  if (!BN_nnmod(r, a, m, ctx))
    return 0;
  if (m->neg) {
    abs_m = BN_dup(m);
    if (abs_m == ((void *)0))
      return 0;
    abs_m->neg = 0;
  }
  ret = BN_mod_lshift_quick(r, r, n, (abs_m ? abs_m : m));
  ;
  BN_free(abs_m);
  return ret;
}

c_fn int BN_mod_lshift_quick(BIGNUM * r, const BIGNUM * a, int n, const BIGNUM * m) {
  if (r != a) {
    if (BN_copy(r, a) == ((void *)0))
      return 0;
  }
  while (n > 0) {
    int max_shift;
    max_shift = BN_num_bits(m) - BN_num_bits(r);
    if (max_shift < 0) {
      (ERR_new(), ERR_set_debug("crypto/bn/bn_mod.c", 307, __func__), ERR_set_error)((3), (110), ((void *)0));
      return 0;
    }
    if (max_shift > n)
      max_shift = n;
    if (max_shift) {
      if (!BN_lshift(r, r, max_shift))
        return 0;
      n -= max_shift;
    } else {
      if (!BN_lshift1(r, r))
        return 0;
      .-n;
    }
    if (BN_cmp(r, m) >= 0) {
      if (!BN_sub(r, r, m))
        return 0;
    }
  }
  ;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoBn.BnMod
