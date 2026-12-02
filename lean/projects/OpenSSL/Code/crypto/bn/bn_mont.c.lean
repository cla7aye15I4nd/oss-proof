import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBn.BnMont

open C99

c_tu_begin sourceTU "crypto/bn/bn_mont.c"


c_typedef unsigned long size_t;

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct bn_mont_ctx_st;

c_typedef struct bn_mont_ctx_st BN_MONT_CTX;

c_typedef void CRYPTO_RWLOCK;

c_proto int CRYPTO_THREAD_read_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef unsigned long BN_ULONG;

c_proto void BN_set_flags(BIGNUM * b, int n);

c_proto int BN_get_flags(const BIGNUM * b, int n);

c_proto int BN_is_zero(const BIGNUM * a);

c_proto int BN_is_one(const BIGNUM * a);

c_proto void BN_zero_ex(BIGNUM * a);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto void BN_clear_free(BIGNUM * a);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_proto BIGNUM * BN_bin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto int BN_div(BIGNUM * dv, BIGNUM * rem, const BIGNUM * m, const BIGNUM * d, BN_CTX * ctx);

c_proto int BN_sub_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_set_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto int BN_lshift(BIGNUM * r, const BIGNUM * a, int n);

c_proto int BN_set_bit(BIGNUM * a, int n);

c_proto BIGNUM * BN_mod_inverse(BIGNUM * ret, const BIGNUM * a, const BIGNUM * n, BN_CTX * ctx);

c_proto BN_MONT_CTX * BN_MONT_CTX_new(void);

c_proto void BN_MONT_CTX_free(BN_MONT_CTX * mont);

c_proto int BN_MONT_CTX_set(BN_MONT_CTX * mont, const BIGNUM * mod, BN_CTX * ctx);

c_proto BIGNUM * bn_wexpand(BIGNUM * a, int words);

c_proto void bn_correct_top(BIGNUM * a);

c_proto int bn_mul_mont_fixed_top(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_MONT_CTX * mont, BN_CTX * ctx);

c_proto int bn_from_mont_fixed_top(BIGNUM * r, const BIGNUM * a, BN_MONT_CTX * mont, BN_CTX * ctx);

c_proto int bn_mul_fixed_top(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto int bn_sqr_fixed_top(BIGNUM * r, const BIGNUM * a, BN_CTX * ctx);

c_proto BN_ULONG bn_mul_add_words(BN_ULONG * rp, const BN_ULONG * ap, int num, BN_ULONG w);

c_proto BN_ULONG bn_sub_words(BN_ULONG * rp, const BN_ULONG * ap, const BN_ULONG * bp, int num);

c_struct bignum_st {
  BN_ULONG * d;
  int top;
  int dmax;
  int neg;
  int flags;
};

c_struct bn_mont_ctx_st {
  BIGNUM RR;
  BIGNUM N;
  BIGNUM Ni;
  BN_ULONG n0[2];
  int ri;
  int flags;
};

c_proto void BN_MONT_CTX_init(BN_MONT_CTX * ctx);

c_proto void bn_init(BIGNUM * a);

c_proto int bn_mul_mont(BN_ULONG * rp, const BN_ULONG * ap, const BN_ULONG * bp, const BN_ULONG * np, const BN_ULONG * n0, int num);

c_proto static int bn_from_montgomery_word(BIGNUM * ret, BIGNUM * r, BN_MONT_CTX * mont);

c_fn int BN_mod_mul_montgomery(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_MONT_CTX * mont, BN_CTX * ctx) {
  int ret = bn_mul_mont_fixed_top(r, a, b, mont, ctx);
  bn_correct_top(r);
  ;
  return ret;
}

c_fn int bn_mul_mont_fixed_top(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_MONT_CTX * mont, BN_CTX * ctx) {
  BIGNUM * tmp;
  int ret = 0;
  int num = mont->N.top;
  if (num > 1 && num <= (4096 / 8) && a->top == num && b->top == num) {
    if (bn_wexpand(r, num) == ((void *)0))
      return 0;
    if (bn_mul_mont(r->d, a->d, b->d, mont->N.d, mont->n0, num)) {
      r->neg = a->neg ^ b->neg;
      r->top = num;
      r->flags |= 0;
      return 1;
    }
  }
  if ((a->top + b->top) > 2 * num)
    return 0;
  BN_CTX_start(ctx);
  tmp = BN_CTX_get(ctx);
  if (tmp == ((void *)0))
    goto err;
  ;
  if (a == b) {
    if (!bn_sqr_fixed_top(tmp, a, ctx))
      goto err;
  } else {
    if (!bn_mul_fixed_top(tmp, a, b, ctx))
      goto err;
  }
  if (!bn_from_montgomery_word(r, tmp, mont))
    goto err;
  ret = 1;
  err:
  BN_CTX_end(ctx);
  return ret;
}

c_fn static int bn_from_montgomery_word(BIGNUM * ret, BIGNUM * r, BN_MONT_CTX * mont) {
  BIGNUM * n;
  BN_ULONG * ap;
  BN_ULONG * np;
  BN_ULONG * rp;
  BN_ULONG n0;
  BN_ULONG v;
  BN_ULONG carry;
  int nl;
  int max;
  int i;
  unsigned int rtop;
  n = &(mont->N);
  nl = n->top;
  if (nl == 0) {
    ret->top = 0;
    return 1;
  }
  max = (2 * nl);
  if (bn_wexpand(r, max) == ((void *)0))
    return 0;
  r->neg ^= n->neg;
  np = n->d;
  rp = r->d;
  for (rtop = r->top, i = 0; i < max; i++) {
    v = (BN_ULONG)0 - ((i - rtop) >> (8 * (sizeof((rtop))) - 1));
    rp[i] &= v;
  }
  r->top = max;
  r->flags |= 0;
  n0 = mont->n0[0];
  for (carry = 0, i = 0; i < nl; i++, rp++) {
    v = bn_mul_add_words(rp, np, nl, (rp[0] * n0) & (18446744073709551615UL));
    v = (v + carry + rp[nl]) & (18446744073709551615UL);
    carry |= (v != rp[nl]);
    carry &= (v <= rp[nl]);
    rp[nl] = v;
  }
  if (bn_wexpand(ret, nl) == ((void *)0))
    return 0;
  ret->top = nl;
  ret->flags |= 0;
  ret->neg = r->neg;
  rp = ret->d;
  ap = &(r->d[nl]);
  carry -= bn_sub_words(rp, ap, np, nl);
  for (i = 0; i < nl; i++) {
    rp[i] = (carry & ap[i]) | (~carry & rp[i]);
    ap[i] = 0;
  }
  return 1;
}

c_fn int BN_from_montgomery(BIGNUM * ret, const BIGNUM * a, BN_MONT_CTX * mont, BN_CTX * ctx) {
  int retn;
  retn = bn_from_mont_fixed_top(ret, a, mont, ctx);
  bn_correct_top(ret);
  ;
  return retn;
}

c_fn int bn_from_mont_fixed_top(BIGNUM * ret, const BIGNUM * a, BN_MONT_CTX * mont, BN_CTX * ctx) {
  int retn = 0;
  BIGNUM * t;
  BN_CTX_start(ctx);
  if ((t = BN_CTX_get(ctx)) && BN_copy(t, a)) {
    retn = bn_from_montgomery_word(ret, t, mont);
  }
  BN_CTX_end(ctx);
  return retn;
}

c_fn int bn_to_mont_fixed_top(BIGNUM * r, const BIGNUM * a, BN_MONT_CTX * mont, BN_CTX * ctx) {
  return bn_mul_mont_fixed_top(r, a, &(mont->RR), mont, ctx);
}

c_fn BN_MONT_CTX * BN_MONT_CTX_new(void) {
  BN_MONT_CTX * ret;
  if ((ret = CRYPTO_malloc((sizeof((*ret))), "crypto/bn/bn_mont.c", 231)) == ((void *)0))
    return ((void *)0);
  BN_MONT_CTX_init(ret);
  ret->flags = 1;
  return ret;
}

c_fn void BN_MONT_CTX_init(BN_MONT_CTX * ctx) {
  ctx->ri = 0;
  bn_init(&ctx->RR);
  bn_init(&ctx->N);
  bn_init(&ctx->Ni);
  ctx->n0[0] = ctx->n0[1] = 0;
  ctx->flags = 0;
}

c_fn void BN_MONT_CTX_free(BN_MONT_CTX * mont) {
  if (mont == ((void *)0))
    return;
  BN_clear_free(&mont->RR);
  BN_clear_free(&mont->N);
  BN_clear_free(&mont->Ni);
  if (mont->flags & 1)
    CRYPTO_free(mont, "crypto/bn/bn_mont.c", 257);
}

c_fn int BN_MONT_CTX_set(BN_MONT_CTX * mont, const BIGNUM * mod, BN_CTX * ctx) {
  int i;
  int ret = 0;
  BIGNUM * Ri;
  BIGNUM * R;
  if (BN_is_zero(mod))
    return 0;
  BN_CTX_start(ctx);
  if ((Ri = BN_CTX_get(ctx)) == ((void *)0))
    goto err;
  R = &(mont->RR);
  if (BN_copy(&(mont->N), mod) == ((void *)0))
    goto err;
  if (BN_get_flags(mod, 4) != 0)
    BN_set_flags(&(mont->N), 4);
  mont->N.neg = 0;
  {
    BIGNUM tmod;
    BN_ULONG buf[2];
    bn_init(&tmod);
    tmod.d = buf;
    tmod.dmax = 2;
    tmod.neg = 0;
    if (BN_get_flags(mod, 4) != 0)
      BN_set_flags(&tmod, 4);
    mont->ri = (BN_num_bits(mod) + ((8 * 8) - 1)) / (8 * 8) * (8 * 8);
    BN_zero_ex(R);
    if (!(BN_set_bit(R, (8 * 8))))
      goto err;
    buf[0] = mod->d[0];
    buf[1] = 0;
    tmod.top = buf[0] != 0 ? 1 : 0;
    if (BN_is_one(&tmod))
      BN_zero_ex(Ri);
    else
      if ((BN_mod_inverse(Ri, R, &tmod, ctx)) == ((void *)0))
        goto err;
    if (!BN_lshift(Ri, Ri, (8 * 8)))
      goto err;
    if (!BN_is_zero(Ri)) {
      if (!BN_sub_word(Ri, 1))
        goto err;
    } else {
      if (!BN_set_word(Ri, (18446744073709551615UL)))
        goto err;
    }
    if (!BN_div(Ri, ((void *)0), Ri, &tmod, ctx))
      goto err;
    mont->n0[0] = (Ri->top > 0) ? Ri->d[0] : 0;
    mont->n0[1] = 0;
  }
  BN_zero_ex(&(mont->RR));
  if (!BN_set_bit(&(mont->RR), mont->ri * 2))
    goto err;
  if (!BN_div(((void *)0), (&(mont->RR)), (&(mont->RR)), (&(mont->N)), (ctx)))
    goto err;
  for (i = mont->RR.top, ret = mont->N.top; i < ret; i++)
    mont->RR.d[i] = 0;
  mont->RR.top = ret;
  mont->RR.flags |= 0;
  ret = 1;
  err:
  BN_CTX_end(ctx);
  return ret;
}

c_fn BN_MONT_CTX * BN_MONT_CTX_copy(BN_MONT_CTX * to, BN_MONT_CTX * from) {
  if (to == from)
    return to;
  if (BN_copy(&(to->RR), &(from->RR)) == ((void *)0))
    return ((void *)0);
  if (BN_copy(&(to->N), &(from->N)) == ((void *)0))
    return ((void *)0);
  if (BN_copy(&(to->Ni), &(from->Ni)) == ((void *)0))
    return ((void *)0);
  to->ri = from->ri;
  to->n0[0] = from->n0[0];
  to->n0[1] = from->n0[1];
  return to;
}

c_fn BN_MONT_CTX * BN_MONT_CTX_set_locked(BN_MONT_CTX * * pmont, CRYPTO_RWLOCK * lock, const BIGNUM * mod, BN_CTX * ctx) {
  BN_MONT_CTX * ret;
  if (!CRYPTO_THREAD_read_lock(lock))
    return ((void *)0);
  ret = *pmont;
  CRYPTO_THREAD_unlock(lock);
  if (ret)
    return ret;
  ret = BN_MONT_CTX_new();
  if (ret == ((void *)0))
    return ((void *)0);
  if (!BN_MONT_CTX_set(ret, mod, ctx)) {
    BN_MONT_CTX_free(ret);
    return ((void *)0);
  }
  if (!CRYPTO_THREAD_write_lock(lock)) {
    BN_MONT_CTX_free(ret);
    return ((void *)0);
  }
  if (*pmont) {
    BN_MONT_CTX_free(ret);
    ret = *pmont;
  } else
    *pmont = ret;
  CRYPTO_THREAD_unlock(lock);
  return ret;
}

c_fn int ossl_bn_mont_ctx_set(BN_MONT_CTX * ctx, const BIGNUM * modulus, int ri, const unsigned char * rr, int rrlen, uint32_t nlo, uint32_t nhi) {
  if (BN_copy(&ctx->N, modulus) == ((void *)0))
    return 0;
  if (BN_bin2bn(rr, rrlen, &ctx->RR) == ((void *)0))
    return 0;
  ctx->ri = ri;
  ctx->n0[0] = ((BN_ULONG)nhi << 32) | nlo;
  ctx->n0[1] = 0;
  return 1;
}

c_fn int ossl_bn_mont_ctx_eq(const BN_MONT_CTX * m1, const BN_MONT_CTX * m2) {
  if (m1->ri != m2->ri)
    return 0;
  if (BN_cmp(&m1->RR, &m2->RR) != 0)
    return 0;
  if (m1->flags != m2->flags)
    return 0;
  if (m1->n0[0] != m2->n0[0])
    return 0;
  if (m1->n0[1] != m2->n0[1])
    return 0;
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoBn.BnMont
