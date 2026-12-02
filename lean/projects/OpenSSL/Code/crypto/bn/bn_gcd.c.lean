import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBn.BnGcd

open C99

c_tu_begin sourceTU "crypto/bn/bn_gcd.c"

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef unsigned long BN_ULONG;

c_proto void BN_set_flags(BIGNUM * b, int n);

c_proto int BN_get_flags(const BIGNUM * b, int n);

c_proto void BN_with_flags(BIGNUM * dest, const BIGNUM * b, int flags);

c_proto int BN_abs_is_word(const BIGNUM * a, const BN_ULONG w);

c_proto int BN_is_zero(const BIGNUM * a);

c_proto int BN_is_one(const BIGNUM * a);

c_proto int BN_is_word(const BIGNUM * a, const BN_ULONG w);

c_proto int BN_is_odd(const BIGNUM * a);

c_proto void BN_zero_ex(BIGNUM * a);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_proto int BN_sub(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_usub(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_uadd(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_add(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_mul(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto int BN_div(BIGNUM * dv, BIGNUM * rem, const BIGNUM * m, const BIGNUM * d, BN_CTX * ctx);

c_proto int BN_nnmod(BIGNUM * r, const BIGNUM * a, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_mul_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_set_word(BIGNUM * a, BN_ULONG w);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_is_bit_set(const BIGNUM * a, int n);

c_proto int BN_lshift(BIGNUM * r, const BIGNUM * a, int n);

c_proto int BN_lshift1(BIGNUM * r, const BIGNUM * a);

c_proto int BN_rshift(BIGNUM * r, const BIGNUM * a, int n);

c_proto int BN_rshift1(BIGNUM * r, const BIGNUM * a);

c_proto int BN_ucmp(const BIGNUM * a, const BIGNUM * b);

c_proto BIGNUM * BN_mod_inverse(BIGNUM * ret, const BIGNUM * a, const BIGNUM * n, BN_CTX * ctx);

c_proto void BN_consttime_swap(BN_ULONG swap, BIGNUM * a, BIGNUM * b, int nwords);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto BIGNUM * bn_wexpand(BIGNUM * a, int words);

c_struct bignum_st {
  BN_ULONG * d;
  int top;
  int dmax;
  int neg;
  int flags;
};

c_proto void bn_init(BIGNUM * a);

c_proto BIGNUM * int_bn_mod_inverse(BIGNUM * in, const BIGNUM * a, const BIGNUM * n, BN_CTX * ctx, int * noinv);

c_fn static inline BN_ULONG value_barrier_bn(BN_ULONG a) {
  BN_ULONG r;
  __asm__("" : "=r"(r) : "0"(a));
  return r;
}

c_fn static inline BN_ULONG constant_time_msb_bn(BN_ULONG a) {
  return 0 - (a >> ((sizeof((a))) * 8 - 1));
}

c_fn static inline BN_ULONG constant_time_is_zero_bn(BN_ULONG a) {
  return constant_time_msb_bn(~a & (a - 1));
}

c_fn static inline BN_ULONG constant_time_select_bn(BN_ULONG mask, BN_ULONG a, BN_ULONG b) {
  return (value_barrier_bn(mask) & a) | (value_barrier_bn(~mask) & b);
}

c_fn static inline BIGNUM * bn_mod_inverse_no_branch(BIGNUM * in, const BIGNUM * a, const BIGNUM * n, BN_CTX * ctx, int * pnoinv) {
  BIGNUM * A;
  BIGNUM * B;
  BIGNUM * X;
  BIGNUM * Y;
  BIGNUM * M;
  BIGNUM * D;
  BIGNUM * T;
  BIGNUM * R = ((void *)0);
  BIGNUM * ret = ((void *)0);
  int sign;
  ;
  ;
  BN_CTX_start(ctx);
  A = BN_CTX_get(ctx);
  B = BN_CTX_get(ctx);
  X = BN_CTX_get(ctx);
  D = BN_CTX_get(ctx);
  M = BN_CTX_get(ctx);
  Y = BN_CTX_get(ctx);
  T = BN_CTX_get(ctx);
  if (T == ((void *)0))
    goto err;
  if (in == ((void *)0))
    R = BN_new();
  else
    R = in;
  if (R == ((void *)0))
    goto err;
  if (!(BN_set_word((X), 1)))
    goto err;
  BN_zero_ex(Y);
  if (BN_copy(B, a) == ((void *)0))
    goto err;
  if (BN_copy(A, n) == ((void *)0))
    goto err;
  A->neg = 0;
  if (B->neg || (BN_ucmp(B, A) >= 0)) {
    {
      BIGNUM local_B;
      bn_init(&local_B);
      BN_with_flags(&local_B, B, 4);
      if (!BN_nnmod(B, &local_B, A, ctx))
        goto err;
    }
  }
  sign = -1;
  while (!BN_is_zero(B)) {
    BIGNUM * tmp;
    {
      BIGNUM local_A;
      bn_init(&local_A);
      BN_with_flags(&local_A, A, 4);
      if (!BN_div(D, M, &local_A, B, ctx))
        goto err;
    }
    tmp = A;
    A = B;
    B = M;
    if (!BN_mul(tmp, D, X, ctx))
      goto err;
    if (!BN_add(tmp, tmp, Y))
      goto err;
    M = Y;
    Y = X;
    X = tmp;
    sign = -sign;
  }
  if (sign < 0) {
    if (!BN_sub(Y, n, Y))
      goto err;
  }
  if (BN_is_one(A)) {
    if (!Y->neg && BN_ucmp(Y, n) < 0) {
      if (BN_copy(R, Y) == ((void *)0))
        goto err;
    } else {
      if (!BN_nnmod(R, Y, n, ctx))
        goto err;
    }
  } else {
    *pnoinv = 1;
    goto err;
  }
  ret = R;
  *pnoinv = 0;
  err:
  if ((ret == ((void *)0)) && (in == ((void *)0)))
    BN_free(R);
  BN_CTX_end(ctx);
  ;
  return ret;
}

c_fn BIGNUM * int_bn_mod_inverse(BIGNUM * in, const BIGNUM * a, const BIGNUM * n, BN_CTX * ctx, int * pnoinv) {
  BIGNUM * A;
  BIGNUM * B;
  BIGNUM * X;
  BIGNUM * Y;
  BIGNUM * M;
  BIGNUM * D;
  BIGNUM * T;
  BIGNUM * R = ((void *)0);
  BIGNUM * ret = ((void *)0);
  int sign;
  if (BN_abs_is_word(n, 1) || BN_is_zero(n)) {
    *pnoinv = 1;
    return ((void *)0);
  }
  *pnoinv = 0;
  if ((BN_get_flags(a, 4) != 0) || (BN_get_flags(n, 4) != 0)) {
    return bn_mod_inverse_no_branch(in, a, n, ctx, pnoinv);
  }
  ;
  ;
  BN_CTX_start(ctx);
  A = BN_CTX_get(ctx);
  B = BN_CTX_get(ctx);
  X = BN_CTX_get(ctx);
  D = BN_CTX_get(ctx);
  M = BN_CTX_get(ctx);
  Y = BN_CTX_get(ctx);
  T = BN_CTX_get(ctx);
  if (T == ((void *)0))
    goto err;
  if (in == ((void *)0))
    R = BN_new();
  else
    R = in;
  if (R == ((void *)0))
    goto err;
  if (!(BN_set_word((X), 1)))
    goto err;
  BN_zero_ex(Y);
  if (BN_copy(B, a) == ((void *)0))
    goto err;
  if (BN_copy(A, n) == ((void *)0))
    goto err;
  A->neg = 0;
  if (B->neg || (BN_ucmp(B, A) >= 0)) {
    if (!BN_nnmod(B, B, A, ctx))
      goto err;
  }
  sign = -1;
  if (BN_is_odd(n) && (BN_num_bits(n) <= 2048)) {
    int shift;
    while (!BN_is_zero(B)) {
      shift = 0;
      while (!BN_is_bit_set(B, shift)) {
        shift++;
        if (BN_is_odd(X)) {
          if (!BN_uadd(X, X, n))
            goto err;
        }
        if (!BN_rshift1(X, X))
          goto err;
      }
      if (shift > 0) {
        if (!BN_rshift(B, B, shift))
          goto err;
      }
      shift = 0;
      while (!BN_is_bit_set(A, shift)) {
        shift++;
        if (BN_is_odd(Y)) {
          if (!BN_uadd(Y, Y, n))
            goto err;
        }
        if (!BN_rshift1(Y, Y))
          goto err;
      }
      if (shift > 0) {
        if (!BN_rshift(A, A, shift))
          goto err;
      }
      if (BN_ucmp(B, A) >= 0) {
        if (!BN_uadd(X, X, Y))
          goto err;
        if (!BN_usub(B, B, A))
          goto err;
      } else {
        if (!BN_uadd(Y, Y, X))
          goto err;
        if (!BN_usub(A, A, B))
          goto err;
      }
    }
  } else {
    while (!BN_is_zero(B)) {
      BIGNUM * tmp;
      if (BN_num_bits(A) == BN_num_bits(B)) {
        if (!(BN_set_word((D), 1)))
          goto err;
        if (!BN_sub(M, A, B))
          goto err;
      } else
        if (BN_num_bits(A) == BN_num_bits(B) + 1) {
          if (!BN_lshift1(T, B))
            goto err;
          if (BN_ucmp(A, T) < 0) {
            if (!(BN_set_word((D), 1)))
              goto err;
            if (!BN_sub(M, A, B))
              goto err;
          } else {
            if (!BN_sub(M, A, T))
              goto err;
            if (!BN_add(D, T, B))
              goto err;
            if (BN_ucmp(A, D) < 0) {
              if (!BN_set_word(D, 2))
                goto err;
            } else {
              if (!BN_set_word(D, 3))
                goto err;
              if (!BN_sub(M, M, B))
                goto err;
            }
          }
        } else {
          if (!BN_div(D, M, A, B, ctx))
            goto err;
        }
      tmp = A;
      A = B;
      B = M;
      if (BN_is_one(D)) {
        if (!BN_add(tmp, X, Y))
          goto err;
      } else {
        if (BN_is_word(D, 2)) {
          if (!BN_lshift1(tmp, X))
            goto err;
        } else
          if (BN_is_word(D, 4)) {
            if (!BN_lshift(tmp, X, 2))
              goto err;
          } else
            if (D->top == 1) {
              if (BN_copy(tmp, X) == ((void *)0))
                goto err;
              if (!BN_mul_word(tmp, D->d[0]))
                goto err;
            } else {
              if (!BN_mul(tmp, D, X, ctx))
                goto err;
            }
        if (!BN_add(tmp, tmp, Y))
          goto err;
      }
      M = Y;
      Y = X;
      X = tmp;
      sign = -sign;
    }
  }
  if (sign < 0) {
    if (!BN_sub(Y, n, Y))
      goto err;
  }
  if (BN_is_one(A)) {
    if (!Y->neg && BN_ucmp(Y, n) < 0) {
      if (BN_copy(R, Y) == ((void *)0))
        goto err;
    } else {
      if (!BN_nnmod(R, Y, n, ctx))
        goto err;
    }
  } else {
    *pnoinv = 1;
    goto err;
  }
  ret = R;
  err:
  if ((ret == ((void *)0)) && (in == ((void *)0)))
    BN_free(R);
  BN_CTX_end(ctx);
  ;
  return ret;
}

c_fn BIGNUM * BN_mod_inverse(BIGNUM * in, const BIGNUM * a, const BIGNUM * n, BN_CTX * ctx) {
  BN_CTX * new_ctx = ((void *)0);
  BIGNUM * rv;
  int noinv = 0;
  if (ctx == ((void *)0)) {
    ctx = new_ctx = BN_CTX_new_ex(((void *)0));
    if (ctx == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/bn/bn_gcd.c", 525, __func__), ERR_set_error)((3), ((3 | (2 << 18L))), ((void *)0));
      return ((void *)0);
    }
  }
  rv = int_bn_mod_inverse(in, a, n, ctx, &noinv);
  if (noinv)
    (ERR_new(), ERR_set_debug("crypto/bn/bn_gcd.c", 532, __func__), ERR_set_error)((3), (108), ((void *)0));
  BN_CTX_free(new_ctx);
  return rv;
}

c_fn int BN_are_coprime(BIGNUM * a, const BIGNUM * b, BN_CTX * ctx) {
  int ret = 0;
  BIGNUM * tmp;
  BN_CTX_start(ctx);
  tmp = BN_CTX_get(ctx);
  if (tmp == ((void *)0))
    goto end;
  ERR_set_mark();
  BN_set_flags(a, 4);
  ret = (BN_mod_inverse(tmp, a, b, ctx) != ((void *)0));
  ERR_pop_to_mark();
  end:
  BN_CTX_end(ctx);
  return ret;
}

c_fn int BN_gcd(BIGNUM * r, const BIGNUM * in_a, const BIGNUM * in_b, BN_CTX * ctx) {
  BIGNUM * g;
  BIGNUM * temp = ((void *)0);
  BN_ULONG pow2_numbits;
  BN_ULONG pow2_numbits_temp;
  BN_ULONG pow2_condition_mask;
  BN_ULONG pow2_flag;
  int i;
  int j;
  int top;
  int rlen;
  int glen;
  int m;
  int delta = 1;
  int cond = 0;
  int pow2_shifts;
  int ret = 0;
  if (BN_is_zero(in_b)) {
    ret = BN_copy(r, in_a) != ((void *)0);
    r->neg = 0;
    return ret;
  }
  if (BN_is_zero(in_a)) {
    ret = BN_copy(r, in_b) != ((void *)0);
    r->neg = 0;
    return ret;
  }
  ;
  ;
  BN_CTX_start(ctx);
  temp = BN_CTX_get(ctx);
  g = BN_CTX_get(ctx);
  if (g == ((void *)0) || !BN_lshift1(g, in_b) || !BN_lshift1(r, in_a))
    goto err;
  pow2_flag = 1;
  pow2_shifts = 0;
  pow2_numbits = 0;
  for (i = 0; i < r->dmax && i < g->dmax; i++) {
    pow2_numbits_temp = r->d[i] | g->d[i];
    pow2_condition_mask = constant_time_is_zero_bn(pow2_flag);
    pow2_flag &= constant_time_is_zero_bn(pow2_numbits_temp);
    pow2_shifts += (int)pow2_flag;
    pow2_numbits = constant_time_select_bn(pow2_condition_mask, pow2_numbits, pow2_numbits_temp);
  }
  pow2_numbits = ~pow2_numbits;
  pow2_shifts *= (8 * 8);
  pow2_flag = 1;
  for (j = 0; j < (8 * 8); j++) {
    pow2_flag &= pow2_numbits;
    pow2_shifts += (int)pow2_flag;
    pow2_numbits >>= 1;
  }
  if (!BN_rshift(r, r, pow2_shifts) || !BN_rshift(g, g, pow2_shifts))
    goto err;
  top = 1 + ((r->top >= g->top) ? r->top : g->top);
  if (bn_wexpand(r, top) == ((void *)0) || bn_wexpand(g, top) == ((void *)0) || bn_wexpand(temp, top) == ((void *)0))
    goto err;
  BN_consttime_swap((~r->d[0]) & 1, r, g, top);
  rlen = BN_num_bits(r);
  glen = BN_num_bits(g);
  m = 4 + 3 * ((rlen >= glen) ? rlen : glen);
  for (i = 0; i < m; i++) {
    cond = ((unsigned int)-delta >> (8 * (sizeof((delta))) - 1)) & (unsigned int)g->d[0] & 1 & (~((unsigned int)(g->top - 1) >> ((sizeof((g->top))) * 8 - 1)));
    delta = (-cond & -delta) | ((cond - 1) & delta);
    r->neg ^= cond;
    BN_consttime_swap(cond, r, g, top);
    delta++;
    if (!BN_add(temp, g, r))
      goto err;
    BN_consttime_swap((unsigned int)g->d[0] & 1 & (~((unsigned int)(g->top - 1) >> ((sizeof((g->top))) * 8 - 1))), g, temp, top);
    if (!BN_rshift1(g, g))
      goto err;
  }
  r->neg = 0;
  if (!BN_lshift(r, r, pow2_shifts) || !BN_rshift1(r, r))
    goto err;
  ret = 1;
  err:
  BN_CTX_end(ctx);
  ;
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoBn.BnGcd
