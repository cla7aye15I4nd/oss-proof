import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBn.BnExp2

open C99

c_tu_begin sourceTU "crypto/bn/bn_exp2.c"

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct bn_mont_ctx_st;

c_typedef struct bn_mont_ctx_st BN_MONT_CTX;

c_typedef unsigned long BN_ULONG;

c_proto int BN_is_zero(const BIGNUM * a);

c_proto int BN_is_odd(const BIGNUM * a);

c_proto void BN_zero_ex(BIGNUM * a);

c_proto const BIGNUM * BN_value_one(void);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto int BN_div(BIGNUM * dv, BIGNUM * rem, const BIGNUM * m, const BIGNUM * d, BN_CTX * ctx);

c_proto int BN_set_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_is_bit_set(const BIGNUM * a, int n);

c_proto int BN_ucmp(const BIGNUM * a, const BIGNUM * b);

c_proto BN_MONT_CTX * BN_MONT_CTX_new(void);

c_proto int BN_mod_mul_montgomery(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_MONT_CTX * mont, BN_CTX * ctx);

c_proto int BN_to_montgomery(BIGNUM * r, const BIGNUM * a, BN_MONT_CTX * mont, BN_CTX * ctx);

c_proto int BN_from_montgomery(BIGNUM * r, const BIGNUM * a, BN_MONT_CTX * mont, BN_CTX * ctx);

c_proto void BN_MONT_CTX_free(BN_MONT_CTX * mont);

c_proto int BN_MONT_CTX_set(BN_MONT_CTX * mont, const BIGNUM * mod, BN_CTX * ctx);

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

c_struct bn_mont_ctx_st {
  BIGNUM RR;
  BIGNUM N;
  BIGNUM Ni;
  BN_ULONG n0[2];
  int ri;
  int flags;
};

c_fn int BN_mod_exp2_mont(BIGNUM * rr, const BIGNUM * a1, const BIGNUM * p1, const BIGNUM * a2, const BIGNUM * p2, const BIGNUM * m, BN_CTX * ctx, BN_MONT_CTX * in_mont) {
  int i;
  int j;
  int bits;
  int b;
  int bits1;
  int bits2;
  int ret = 0;
  int wpos1;
  int wpos2;
  int window1;
  int window2;
  int wvalue1;
  int wvalue2;
  int r_is_one = 1;
  BIGNUM * d;
  BIGNUM * r;
  const BIGNUM * a_mod_m;
  BIGNUM * val1[32];
  BIGNUM * val2[32];
  BN_MONT_CTX * mont = ((void *)0);
  ;
  ;
  ;
  ;
  ;
  if (!BN_is_odd(m)) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_exp2.c", 35, __func__), ERR_set_error)((3), (102), ((void *)0));
    return 0;
  }
  bits1 = BN_num_bits(p1);
  bits2 = BN_num_bits(p2);
  if ((bits1 == 0) && (bits2 == 0)) {
    ret = (BN_set_word((rr), 1));
    return ret;
  }
  bits = (bits1 > bits2) ? bits1 : bits2;
  BN_CTX_start(ctx);
  d = BN_CTX_get(ctx);
  r = BN_CTX_get(ctx);
  val1[0] = BN_CTX_get(ctx);
  val2[0] = BN_CTX_get(ctx);
  if (val2[0] == ((void *)0))
    goto err;
  if (in_mont != ((void *)0))
    mont = in_mont;
  else {
    if ((mont = BN_MONT_CTX_new()) == ((void *)0))
      goto err;
    if (!BN_MONT_CTX_set(mont, m, ctx))
      goto err;
  }
  window1 = ((bits1) > 671 ? 6 : (bits1) > 239 ? 5 : (bits1) > 79 ? 4 : (bits1) > 23 ? 3 : 1);
  window2 = ((bits2) > 671 ? 6 : (bits2) > 239 ? 5 : (bits2) > 79 ? 4 : (bits2) > 23 ? 3 : 1);
  if (a1->neg || BN_ucmp(a1, m) >= 0) {
    if (!BN_div(((void *)0), (val1[0]), (a1), (m), (ctx)))
      goto err;
    a_mod_m = val1[0];
  } else
    a_mod_m = a1;
  if (BN_is_zero(a_mod_m)) {
    BN_zero_ex(rr);
    ret = 1;
    goto err;
  }
  if (!BN_to_montgomery(val1[0], a_mod_m, mont, ctx))
    goto err;
  if (window1 > 1) {
    if (!BN_mod_mul_montgomery(d, val1[0], val1[0], mont, ctx))
      goto err;
    j = 1 << (window1 - 1);
    for (i = 1; i < j; i++) {
      if (((val1[i] = BN_CTX_get(ctx)) == ((void *)0)) || !BN_mod_mul_montgomery(val1[i], val1[i - 1], d, mont, ctx))
        goto err;
    }
  }
  if (a2->neg || BN_ucmp(a2, m) >= 0) {
    if (!BN_div(((void *)0), (val2[0]), (a2), (m), (ctx)))
      goto err;
    a_mod_m = val2[0];
  } else
    a_mod_m = a2;
  if (BN_is_zero(a_mod_m)) {
    BN_zero_ex(rr);
    ret = 1;
    goto err;
  }
  if (!BN_to_montgomery(val2[0], a_mod_m, mont, ctx))
    goto err;
  if (window2 > 1) {
    if (!BN_mod_mul_montgomery(d, val2[0], val2[0], mont, ctx))
      goto err;
    j = 1 << (window2 - 1);
    for (i = 1; i < j; i++) {
      if (((val2[i] = BN_CTX_get(ctx)) == ((void *)0)) || !BN_mod_mul_montgomery(val2[i], val2[i - 1], d, mont, ctx))
        goto err;
    }
  }
  r_is_one = 1;
  wvalue1 = 0;
  wvalue2 = 0;
  wpos1 = 0;
  wpos2 = 0;
  if (!BN_to_montgomery(r, BN_value_one(), mont, ctx))
    goto err;
  for (b = bits - 1; b >= 0; b.-) {
    if (!r_is_one) {
      if (!BN_mod_mul_montgomery(r, r, r, mont, ctx))
        goto err;
    }
    if (!wvalue1)
      if (BN_is_bit_set(p1, b)) {
        i = b - window1 + 1;
        while (!BN_is_bit_set(p1, i))
          i++;
        wpos1 = i;
        wvalue1 = 1;
        for (i = b - 1; i >= wpos1; i.-) {
          wvalue1 <<= 1;
          if (BN_is_bit_set(p1, i))
            wvalue1++;
        }
      }
    if (!wvalue2)
      if (BN_is_bit_set(p2, b)) {
        i = b - window2 + 1;
        while (!BN_is_bit_set(p2, i))
          i++;
        wpos2 = i;
        wvalue2 = 1;
        for (i = b - 1; i >= wpos2; i.-) {
          wvalue2 <<= 1;
          if (BN_is_bit_set(p2, i))
            wvalue2++;
        }
      }
    if (wvalue1 && b == wpos1) {
      if (!BN_mod_mul_montgomery(r, r, val1[wvalue1 >> 1], mont, ctx))
        goto err;
      wvalue1 = 0;
      r_is_one = 0;
    }
    if (wvalue2 && b == wpos2) {
      if (!BN_mod_mul_montgomery(r, r, val2[wvalue2 >> 1], mont, ctx))
        goto err;
      wvalue2 = 0;
      r_is_one = 0;
    }
  }
  if (!BN_from_montgomery(rr, r, mont, ctx))
    goto err;
  ret = 1;
  err:
  if (in_mont == ((void *)0))
    BN_MONT_CTX_free(mont);
  BN_CTX_end(ctx);
  ;
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoBn.BnExp2
