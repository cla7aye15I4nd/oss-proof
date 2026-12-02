import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBn.BnSqrt

open C99

c_tu_begin sourceTU "crypto/bn/bn_sqrt.c"

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_typedef unsigned long BN_ULONG;

c_proto int BN_abs_is_word(const BIGNUM * a, const BN_ULONG w);

c_proto int BN_is_zero(const BIGNUM * a);

c_proto int BN_is_one(const BIGNUM * a);

c_proto int BN_is_odd(const BIGNUM * a);

c_proto void BN_zero_ex(BIGNUM * a);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_priv_rand_ex(BIGNUM * rnd, int bits, int top, int bottom, unsigned int strength, BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto void BN_clear_free(BIGNUM * a);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_proto int BN_sub(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_add(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_nnmod(BIGNUM * r, const BIGNUM * a, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_mod_mul(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_mod_sqr(BIGNUM * r, const BIGNUM * a, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_mod_lshift1_quick(BIGNUM * r, const BIGNUM * a, const BIGNUM * m);

c_proto int BN_add_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_sub_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_set_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_is_bit_set(const BIGNUM * a, int n);

c_proto int BN_mod_exp(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_rshift(BIGNUM * r, const BIGNUM * a, int n);

c_proto int BN_rshift1(BIGNUM * r, const BIGNUM * a);

c_proto int BN_ucmp(const BIGNUM * a, const BIGNUM * b);

c_proto int BN_kronecker(const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct bignum_st {
  BN_ULONG * d;
  int top;
  int dmax;
  int neg;
  int flags;
};

c_fn BIGNUM * BN_mod_sqrt(BIGNUM * in, const BIGNUM * a, const BIGNUM * p, BN_CTX * ctx) {
  BIGNUM * ret = in;
  int err = 1;
  int r;
  BIGNUM * A;
  BIGNUM * b;
  BIGNUM * q;
  BIGNUM * t;
  BIGNUM * x;
  BIGNUM * y;
  int e;
  int i;
  int j;
  int used_ctx = 0;
  if (!BN_is_odd(p) || BN_abs_is_word(p, 1)) {
    if (BN_abs_is_word(p, 2)) {
      if (ret == ((void *)0))
        ret = BN_new();
      if (ret == ((void *)0))
        goto end;
      if (!BN_set_word(ret, BN_is_bit_set(a, 0))) {
        if (ret != in)
          BN_free(ret);
        return ((void *)0);
      }
      ;
      return ret;
    }
    (ERR_new(), ERR_set_debug("crypto/bn/bn_sqrt.c", 43, __func__), ERR_set_error)((3), (112), ((void *)0));
    return ((void *)0);
  }
  if (BN_is_zero(a) || BN_is_one(a)) {
    if (ret == ((void *)0))
      ret = BN_new();
    if (ret == ((void *)0))
      goto end;
    if (!BN_set_word(ret, BN_is_one(a))) {
      if (ret != in)
        BN_free(ret);
      return ((void *)0);
    }
    ;
    return ret;
  }
  BN_CTX_start(ctx);
  used_ctx = 1;
  A = BN_CTX_get(ctx);
  b = BN_CTX_get(ctx);
  q = BN_CTX_get(ctx);
  t = BN_CTX_get(ctx);
  x = BN_CTX_get(ctx);
  y = BN_CTX_get(ctx);
  if (y == ((void *)0))
    goto end;
  if (ret == ((void *)0))
    ret = BN_new();
  if (ret == ((void *)0))
    goto end;
  if (!BN_nnmod(A, a, p, ctx))
    goto end;
  e = 1;
  while (!BN_is_bit_set(p, e))
    e++;
  if (e == 1) {
    if (!BN_rshift(q, p, 2))
      goto end;
    q->neg = 0;
    if (!BN_add_word(q, 1))
      goto end;
    if (!BN_mod_exp(ret, A, q, p, ctx))
      goto end;
    err = 0;
    goto vrfy;
  }
  if (e == 2) {
    if (!BN_mod_lshift1_quick(t, A, p))
      goto end;
    if (!BN_rshift(q, p, 3))
      goto end;
    q->neg = 0;
    if (!BN_mod_exp(b, t, q, p, ctx))
      goto end;
    if (!BN_mod_sqr(y, b, p, ctx))
      goto end;
    if (!BN_mod_mul(t, t, y, p, ctx))
      goto end;
    if (!BN_sub_word(t, 1))
      goto end;
    if (!BN_mod_mul(x, A, b, p, ctx))
      goto end;
    if (!BN_mod_mul(x, x, t, p, ctx))
      goto end;
    if (BN_copy(ret, x) == ((void *)0))
      goto end;
    err = 0;
    goto vrfy;
  }
  if (BN_copy(q, p) == ((void *)0))
    goto end;
  q->neg = 0;
  i = 2;
  do {
    if (i < 22) {
      if (!BN_set_word(y, i))
        goto end;
    } else {
      if (!BN_priv_rand_ex(y, BN_num_bits(p), 0, 0, 0, ctx))
        goto end;
      if (BN_ucmp(y, p) >= 0) {
        if (!(p->neg ? BN_add : BN_sub)(y, y, p))
          goto end;
      }
      if (BN_is_zero(y))
        if (!BN_set_word(y, i))
          goto end;
    }
    r = BN_kronecker(y, q, ctx);
    if (r < -1)
      goto end;
    if (r == 0) {
      (ERR_new(), ERR_set_debug("crypto/bn/bn_sqrt.c", 203, __func__), ERR_set_error)((3), (112), ((void *)0));
      goto end;
    }
  } while (r == 1 && ++i < 82);
  if (r != -1) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_sqrt.c", 214, __func__), ERR_set_error)((3), (113), ((void *)0));
    goto end;
  }
  if (!BN_rshift(q, q, e))
    goto end;
  if (!BN_mod_exp(y, y, q, p, ctx))
    goto end;
  if (BN_is_one(y)) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_sqrt.c", 229, __func__), ERR_set_error)((3), (112), ((void *)0));
    goto end;
  }
  if (!BN_rshift1(t, q))
    goto end;
  if (BN_is_zero(t)) {
    if (!BN_nnmod(t, A, p, ctx))
      goto end;
    if (BN_is_zero(t)) {
      BN_zero_ex(ret);
      err = 0;
      goto end;
    } else
      if (!(BN_set_word((x), 1)))
        goto end;
  } else {
    if (!BN_mod_exp(x, A, t, p, ctx))
      goto end;
    if (BN_is_zero(x)) {
      BN_zero_ex(ret);
      err = 0;
      goto end;
    }
  }
  if (!BN_mod_sqr(b, x, p, ctx))
    goto end;
  if (!BN_mod_mul(b, b, A, p, ctx))
    goto end;
  if (!BN_mod_mul(x, x, A, p, ctx))
    goto end;
  while (1) {
    if (BN_is_one(b)) {
      if (BN_copy(ret, x) == ((void *)0))
        goto end;
      err = 0;
      goto vrfy;
    }
    for (i = 1; i < e; i++) {
      if (i == 1) {
        if (!BN_mod_sqr(t, b, p, ctx))
          goto end;
      } else {
        if (!BN_mod_mul(t, t, t, p, ctx))
          goto end;
      }
      if (BN_is_one(t))
        break;
    }
    if (i >= e) {
      (ERR_new(), ERR_set_debug("crypto/bn/bn_sqrt.c", 321, __func__), ERR_set_error)((3), (111), ((void *)0));
      goto end;
    }
    if (BN_copy(t, y) == ((void *)0))
      goto end;
    for (j = e - i - 1; j > 0; j.-) {
      if (!BN_mod_sqr(t, t, p, ctx))
        goto end;
    }
    if (!BN_mod_mul(y, t, t, p, ctx))
      goto end;
    if (!BN_mod_mul(x, x, t, p, ctx))
      goto end;
    if (!BN_mod_mul(b, b, y, p, ctx))
      goto end;
    e = i;
  }
  vrfy:
  if (!err) {
    if (!BN_mod_sqr(x, ret, p, ctx))
      err = 1;
    if (!err && 0 != BN_cmp(x, A)) {
      (ERR_new(), ERR_set_debug("crypto/bn/bn_sqrt.c", 352, __func__), ERR_set_error)((3), (111), ((void *)0));
      err = 1;
    }
  }
  end:
  if (err) {
    if (ret != in)
      BN_clear_free(ret);
    ret = ((void *)0);
  }
  if (used_ctx)
    BN_CTX_end(ctx);
  ;
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoBn.BnSqrt
