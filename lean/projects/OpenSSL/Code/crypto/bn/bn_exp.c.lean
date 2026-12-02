import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBn.BnExp

open C99

c_tu_begin sourceTU "crypto/bn/bn_exp.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct bn_mont_ctx_st;

c_typedef struct bn_mont_ctx_st BN_MONT_CTX;

c_fwd struct bn_recp_ctx_st;

c_typedef struct bn_recp_ctx_st BN_RECP_CTX;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_typedef unsigned long BN_ULONG;

c_proto int BN_get_flags(const BIGNUM * b, int n);

c_proto int BN_abs_is_word(const BIGNUM * a, const BN_ULONG w);

c_proto int BN_is_zero(const BIGNUM * a);

c_proto int BN_is_odd(const BIGNUM * a);

c_proto void BN_zero_ex(BIGNUM * a);

c_proto const BIGNUM * BN_value_one(void);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_proto int BN_mul(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto int BN_sqr(BIGNUM * r, const BIGNUM * a, BN_CTX * ctx);

c_proto int BN_div(BIGNUM * dv, BIGNUM * rem, const BIGNUM * m, const BIGNUM * d, BN_CTX * ctx);

c_proto int BN_nnmod(BIGNUM * r, const BIGNUM * a, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_mod_mul(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_mul_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_set_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_is_bit_set(const BIGNUM * a, int n);

c_proto int BN_mod_exp_mont(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx, BN_MONT_CTX * m_ctx);

c_proto int BN_mod_exp_mont_consttime(BIGNUM * rr, const BIGNUM * a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx, BN_MONT_CTX * in_mont);

c_proto int BN_mod_exp_mont_word(BIGNUM * r, BN_ULONG a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx, BN_MONT_CTX * m_ctx);

c_proto int BN_ucmp(const BIGNUM * a, const BIGNUM * b);

c_proto BN_MONT_CTX * BN_MONT_CTX_new(void);

c_proto int BN_mod_mul_montgomery(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_MONT_CTX * mont, BN_CTX * ctx);

c_proto int BN_to_montgomery(BIGNUM * r, const BIGNUM * a, BN_MONT_CTX * mont, BN_CTX * ctx);

c_proto int BN_from_montgomery(BIGNUM * r, const BIGNUM * a, BN_MONT_CTX * mont, BN_CTX * ctx);

c_proto void BN_MONT_CTX_free(BN_MONT_CTX * mont);

c_proto int BN_MONT_CTX_set(BN_MONT_CTX * mont, const BIGNUM * mod, BN_CTX * ctx);

c_proto void BN_RECP_CTX_free(BN_RECP_CTX * recp);

c_proto int BN_RECP_CTX_set(BN_RECP_CTX * recp, const BIGNUM * rdiv, BN_CTX * ctx);

c_proto int BN_mod_mul_reciprocal(BIGNUM * r, const BIGNUM * x, const BIGNUM * y, BN_RECP_CTX * recp, BN_CTX * ctx);

c_proto int BN_mod_exp_recp(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto static inline unsigned int constant_time_msb(unsigned int a);

c_proto static inline unsigned int constant_time_is_zero(unsigned int a);

c_proto static inline unsigned int constant_time_eq(unsigned int a, unsigned int b);

c_proto static inline unsigned int constant_time_eq_int(int a, int b);

c_fn static inline unsigned int constant_time_msb(unsigned int a) {
  return 0 - (a >> ((sizeof((a))) * 8 - 1));
}

c_fn static inline BN_ULONG value_barrier_bn(BN_ULONG a) {
  BN_ULONG r;
  __asm__("" : "=r"(r) : "0"(a));
  return r;
}

c_fn static inline unsigned int constant_time_is_zero(unsigned int a) {
  return constant_time_msb(~a & (a - 1));
}

c_fn static inline unsigned int constant_time_eq(unsigned int a, unsigned int b) {
  return constant_time_is_zero(a ^ b);
}

c_fn static inline unsigned int constant_time_eq_int(int a, int b) {
  return constant_time_eq((unsigned int)(a), (unsigned int)(b));
}

c_proto BIGNUM * bn_wexpand(BIGNUM * a, int words);

c_proto void bn_correct_top(BIGNUM * a);

c_proto int bn_mul_mont_fixed_top(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_MONT_CTX * mont, BN_CTX * ctx);

c_proto int bn_mod_exp_mont_fixed_top(BIGNUM * rr, const BIGNUM * a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx, BN_MONT_CTX * in_mont);

c_proto int bn_to_mont_fixed_top(BIGNUM * r, const BIGNUM * a, BN_MONT_CTX * mont, BN_CTX * ctx);

c_proto int bn_from_mont_fixed_top(BIGNUM * r, const BIGNUM * a, BN_MONT_CTX * mont, BN_CTX * ctx);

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

c_struct bn_recp_ctx_st {
  BIGNUM N;
  BIGNUM Nr;
  int num_bits;
  int shift;
  int flags;
};

c_proto void BN_RECP_CTX_init(BN_RECP_CTX * recp);

c_proto int bn_mul_mont(BN_ULONG * rp, const BN_ULONG * ap, const BN_ULONG * bp, const BN_ULONG * np, const BN_ULONG * n0, int num);

c_proto void RSAZ_1024_mod_exp_avx2(BN_ULONG * result, const BN_ULONG * base_norm, const BN_ULONG * exponent, const BN_ULONG * m_norm, const BN_ULONG * RR, BN_ULONG k0);

c_proto int rsaz_avx2_eligible(void);

c_proto void RSAZ_512_mod_exp(BN_ULONG * result, const BN_ULONG * base_norm, const BN_ULONG * exponent, const BN_ULONG * m_norm, BN_ULONG k0, const BN_ULONG * RR);

c_proto int ossl_rsaz_avx512ifma_eligible(void);

c_proto int ossl_rsaz_avxifma_eligible(void);

c_proto int ossl_rsaz_mod_exp_avx512_x2(BN_ULONG * res1, const BN_ULONG * base1, const BN_ULONG * exponent1, const BN_ULONG * m1, const BN_ULONG * RR1, BN_ULONG k0_1, BN_ULONG * res2, const BN_ULONG * base2, const BN_ULONG * exponent2, const BN_ULONG * m2, const BN_ULONG * RR2, BN_ULONG k0_2, int factor_size);

c_fn int BN_exp(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, BN_CTX * ctx) {
  int i;
  int bits;
  int ret = 0;
  BIGNUM * v;
  BIGNUM * rr;
  if (BN_get_flags(p, 4) != 0 || BN_get_flags(a, 4) != 0) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_exp.c", 57, __func__), ERR_set_error)((3), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  BN_CTX_start(ctx);
  rr = ((r == a) || (r == p)) ? BN_CTX_get(ctx) : r;
  v = BN_CTX_get(ctx);
  if (rr == ((void *)0) || v == ((void *)0))
    goto err;
  if (BN_copy(v, a) == ((void *)0))
    goto err;
  bits = BN_num_bits(p);
  if (BN_is_odd(p)) {
    if (BN_copy(rr, a) == ((void *)0))
      goto err;
  } else {
    if (!(BN_set_word((rr), 1)))
      goto err;
  }
  for (i = 1; i < bits; i++) {
    if (!BN_sqr(v, v, ctx))
      goto err;
    if (BN_is_bit_set(p, i)) {
      if (!BN_mul(rr, rr, v, ctx))
        goto err;
    }
  }
  if (r != rr && BN_copy(r, rr) == ((void *)0))
    goto err;
  ret = 1;
  err:
  BN_CTX_end(ctx);
  ;
  return ret;
}

c_fn int BN_mod_exp(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx) {
  int ret;
  ;
  ;
  ;
  if (BN_is_odd(m)) {
    if (a->top == 1 && !a->neg && (BN_get_flags(p, 4) == 0) && (BN_get_flags(a, 4) == 0) && (BN_get_flags(m, 4) == 0)) {
      BN_ULONG A = a->d[0];
      ret = BN_mod_exp_mont_word(r, A, p, m, ctx, ((void *)0));
    } else
      ret = BN_mod_exp_mont(r, a, p, m, ctx, ((void *)0));
  } else {
    ret = BN_mod_exp_recp(r, a, p, m, ctx);
  }
  ;
  return ret;
}

c_fn int BN_mod_exp_recp(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx) {
  int i;
  int j;
  int bits;
  int ret = 0;
  int wstart;
  int wend;
  int window;
  int start = 1;
  BIGNUM * aa;
  BIGNUM * val[32];
  BN_RECP_CTX recp;
  if (BN_get_flags(p, 4) != 0 || BN_get_flags(a, 4) != 0 || BN_get_flags(m, 4) != 0) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_exp.c", 183, __func__), ERR_set_error)((3), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  bits = BN_num_bits(p);
  if (bits == 0) {
    if (BN_abs_is_word(m, 1)) {
      ret = 1;
      BN_zero_ex(r);
    } else {
      ret = (BN_set_word((r), 1));
    }
    return ret;
  }
  BN_RECP_CTX_init(&recp);
  BN_CTX_start(ctx);
  aa = BN_CTX_get(ctx);
  val[0] = BN_CTX_get(ctx);
  if (val[0] == ((void *)0))
    goto err;
  if (m->neg) {
    if (BN_copy(aa, m) == ((void *)0))
      goto err;
    aa->neg = 0;
    if (BN_RECP_CTX_set(&recp, aa, ctx) <= 0)
      goto err;
  } else {
    if (BN_RECP_CTX_set(&recp, m, ctx) <= 0)
      goto err;
  }
  if (!BN_nnmod(val[0], a, m, ctx))
    goto err;
  if (BN_is_zero(val[0])) {
    BN_zero_ex(r);
    ret = 1;
    goto err;
  }
  window = ((bits) > 671 ? 6 : (bits) > 239 ? 5 : (bits) > 79 ? 4 : (bits) > 23 ? 3 : 1);
  if (window > 1) {
    if (!BN_mod_mul_reciprocal(aa, val[0], val[0], &recp, ctx))
      goto err;
    j = 1 << (window - 1);
    for (i = 1; i < j; i++) {
      if (((val[i] = BN_CTX_get(ctx)) == ((void *)0)) || !BN_mod_mul_reciprocal(val[i], val[i - 1], aa, &recp, ctx))
        goto err;
    }
  }
  start = 1;
  wstart = bits - 1;
  wend = 0;
  if (r == p) {
    BIGNUM * p_dup = BN_CTX_get(ctx);
    if (p_dup == ((void *)0) || BN_copy(p_dup, p) == ((void *)0))
      goto err;
    p = p_dup;
  }
  if (!(BN_set_word((r), 1)))
    goto err;
  for (; ; ) {
    int wvalue;
    if (BN_is_bit_set(p, wstart) == 0) {
      if (!start)
        if (!BN_mod_mul_reciprocal(r, r, r, &recp, ctx))
          goto err;
      if (wstart == 0)
        break;
      wstart.-;
      continue;
    }
    wvalue = 1;
    wend = 0;
    for (i = 1; i < window; i++) {
      if (wstart - i < 0)
        break;
      if (BN_is_bit_set(p, wstart - i)) {
        wvalue <<= (i - wend);
        wvalue |= 1;
        wend = i;
      }
    }
    j = wend + 1;
    if (!start)
      for (i = 0; i < j; i++) {
        if (!BN_mod_mul_reciprocal(r, r, r, &recp, ctx))
          goto err;
      }
    if (!BN_mod_mul_reciprocal(r, r, val[wvalue >> 1], &recp, ctx))
      goto err;
    wstart -= wend + 1;
    start = 0;
    if (wstart < 0)
      break;
  }
  ret = 1;
  err:
  BN_CTX_end(ctx);
  BN_RECP_CTX_free(&recp);
  ;
  return ret;
}

c_fn int BN_mod_exp_mont(BIGNUM * rr, const BIGNUM * a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx, BN_MONT_CTX * in_mont) {
  int i;
  int j;
  int bits;
  int ret = 0;
  int wstart;
  int wend;
  int window;
  int start = 1;
  BIGNUM * d;
  BIGNUM * r;
  const BIGNUM * aa;
  BIGNUM * val[32];
  BN_MONT_CTX * mont = ((void *)0);
  ;
  ;
  ;
  if (!BN_is_odd(m)) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_exp.c", 327, __func__), ERR_set_error)((3), (102), ((void *)0));
    return 0;
  }
  if (m->top <= (2147483647 / 8 / 256) && (BN_get_flags(p, 4) != 0 || BN_get_flags(a, 4) != 0 || BN_get_flags(m, 4) != 0)) {
    return BN_mod_exp_mont_consttime(rr, a, p, m, ctx, in_mont);
  }
  bits = BN_num_bits(p);
  if (bits == 0) {
    if (BN_abs_is_word(m, 1)) {
      ret = 1;
      BN_zero_ex(rr);
    } else {
      ret = (BN_set_word((rr), 1));
    }
    return ret;
  }
  BN_CTX_start(ctx);
  d = BN_CTX_get(ctx);
  r = BN_CTX_get(ctx);
  val[0] = BN_CTX_get(ctx);
  if (val[0] == ((void *)0))
    goto err;
  if (in_mont != ((void *)0))
    mont = in_mont;
  else {
    if ((mont = BN_MONT_CTX_new()) == ((void *)0))
      goto err;
    if (!BN_MONT_CTX_set(mont, m, ctx))
      goto err;
  }
  if (a->neg || BN_ucmp(a, m) >= 0) {
    if (!BN_nnmod(val[0], a, m, ctx))
      goto err;
    aa = val[0];
  } else
    aa = a;
  if (!bn_to_mont_fixed_top(val[0], aa, mont, ctx))
    goto err;
  window = ((bits) > 671 ? 6 : (bits) > 239 ? 5 : (bits) > 79 ? 4 : (bits) > 23 ? 3 : 1);
  if (window > 1) {
    if (!bn_mul_mont_fixed_top(d, val[0], val[0], mont, ctx))
      goto err;
    j = 1 << (window - 1);
    for (i = 1; i < j; i++) {
      if (((val[i] = BN_CTX_get(ctx)) == ((void *)0)) || !bn_mul_mont_fixed_top(val[i], val[i - 1], d, mont, ctx))
        goto err;
    }
  }
  start = 1;
  wstart = bits - 1;
  wend = 0;
  j = m->top;
  if (m->d[j - 1] & (((BN_ULONG)1) << ((8 * 8) - 1))) {
    if (bn_wexpand(r, j) == ((void *)0))
      goto err;
    r->d[0] = (0 - m->d[0]) & (18446744073709551615UL);
    for (i = 1; i < j; i++)
      r->d[i] = (~m->d[i]) & (18446744073709551615UL);
    r->top = j;
    r->flags |= 0;
  } else
    if (!bn_to_mont_fixed_top(r, BN_value_one(), mont, ctx))
      goto err;
  for (; ; ) {
    int wvalue;
    if (BN_is_bit_set(p, wstart) == 0) {
      if (!start) {
        if (!bn_mul_mont_fixed_top(r, r, r, mont, ctx))
          goto err;
      }
      if (wstart == 0)
        break;
      wstart.-;
      continue;
    }
    wvalue = 1;
    wend = 0;
    for (i = 1; i < window; i++) {
      if (wstart - i < 0)
        break;
      if (BN_is_bit_set(p, wstart - i)) {
        wvalue <<= (i - wend);
        wvalue |= 1;
        wend = i;
      }
    }
    j = wend + 1;
    if (!start)
      for (i = 0; i < j; i++) {
        if (!bn_mul_mont_fixed_top(r, r, r, mont, ctx))
          goto err;
      }
    if (!bn_mul_mont_fixed_top(r, r, val[wvalue >> 1], mont, ctx))
      goto err;
    wstart -= wend + 1;
    start = 0;
    if (wstart < 0)
      break;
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

c_fn static BN_ULONG bn_get_bits(const BIGNUM * a, int bitpos) {
  BN_ULONG ret = 0;
  int wordpos;
  wordpos = bitpos / (8 * 8);
  bitpos %= (8 * 8);
  if (wordpos >= 0 && wordpos < a->top) {
    ret = a->d[wordpos] & (18446744073709551615UL);
    if (bitpos) {
      ret >>= bitpos;
      if (++wordpos < a->top)
        ret |= a->d[wordpos] << ((8 * 8) - bitpos);
    }
  }
  return ret & (18446744073709551615UL);
}

c_fn static int MOD_EXP_CTIME_COPY_TO_PREBUF(const BIGNUM * b, int top, unsigned char * buf, int idx, int window) {
  int i;
  int j;
  int width = 1 << window;
  BN_ULONG * table = (BN_ULONG *)buf;
  if (top > b->top)
    top = b->top;
  for (i = 0, j = idx; i < top; i++, j += width) {
    table[j] = b->d[i];
  }
  return 1;
}

c_fn static int MOD_EXP_CTIME_COPY_FROM_PREBUF(BIGNUM * b, int top, unsigned char * buf, int idx, int window) {
  int i;
  int j;
  int width = 1 << window;
  volatile BN_ULONG * table = (volatile BN_ULONG *)buf;
  if (bn_wexpand(b, top) == ((void *)0))
    return 0;
  if (window <= 3) {
    for (i = 0; i < top; i++, table += width) {
      BN_ULONG acc = 0;
      for (j = 0; j < width; j++) {
        acc |= table[j] & value_barrier_bn((BN_ULONG)0 - (constant_time_eq_int(j, idx) & 1));
      }
      b->d[i] = acc;
    }
  } else {
    int xstride = 1 << (window - 2);
    BN_ULONG y0;
    BN_ULONG y1;
    BN_ULONG y2;
    BN_ULONG y3;
    i = idx >> (window - 2);
    idx &= xstride - 1;
    y0 = (BN_ULONG)0 - (constant_time_eq_int(i, 0) & 1);
    y1 = (BN_ULONG)0 - (constant_time_eq_int(i, 1) & 1);
    y2 = (BN_ULONG)0 - (constant_time_eq_int(i, 2) & 1);
    y3 = (BN_ULONG)0 - (constant_time_eq_int(i, 3) & 1);
    for (i = 0; i < top; i++, table += width) {
      BN_ULONG acc = 0;
      for (j = 0; j < xstride; j++) {
        acc |= ((table[j + 0 * xstride] & value_barrier_bn(y0)) | (table[j + 1 * xstride] & value_barrier_bn(y1)) | (table[j + 2 * xstride] & value_barrier_bn(y2)) | (table[j + 3 * xstride] & value_barrier_bn(y3))) & value_barrier_bn((BN_ULONG)0 - (constant_time_eq_int(j, idx) & 1));
      }
      b->d[i] = acc;
    }
  }
  b->top = top;
  b->flags |= 0;
  return 1;
}

c_proto void bn_mul_mont_gather5(BN_ULONG * rp, const BN_ULONG * ap, const void * table, const BN_ULONG * np, const BN_ULONG * n0, int num, int power);

c_proto void bn_scatter5(const BN_ULONG * inp, size_t num, void * table, size_t power);

c_proto void bn_gather5(BN_ULONG * out, size_t num, void * table, size_t power);

c_proto void bn_power5(BN_ULONG * rp, const BN_ULONG * ap, const void * table, const BN_ULONG * np, const BN_ULONG * n0, int num, int power);

c_proto int bn_get_bits5(const BN_ULONG * ap, int off);

c_fn int bn_mod_exp_mont_fixed_top(BIGNUM * rr, const BIGNUM * a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx, BN_MONT_CTX * in_mont) {
  int i;
  int bits;
  int ret = 0;
  int window;
  int wvalue;
  int wmask;
  int window0;
  int top;
  BN_MONT_CTX * mont = ((void *)0);
  int numPowers;
  unsigned char * powerbufFree = ((void *)0);
  int powerbufLen = 0;
  unsigned char * powerbuf = ((void *)0);
  BIGNUM tmp;
  BIGNUM am;
  if (!BN_is_odd(m)) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_exp.c", 622, __func__), ERR_set_error)((3), (102), ((void *)0));
    return 0;
  }
  top = m->top;
  if (top > (2147483647 / 8 / 256)) {
    return BN_mod_exp_mont(rr, a, p, m, ctx, in_mont);
  }
  bits = p->top * (8 * 8);
  if (bits == 0) {
    if (BN_abs_is_word(m, 1)) {
      ret = 1;
      BN_zero_ex(rr);
    } else {
      ret = (BN_set_word((rr), 1));
    }
    return ret;
  }
  BN_CTX_start(ctx);
  if (in_mont != ((void *)0))
    mont = in_mont;
  else {
    if ((mont = BN_MONT_CTX_new()) == ((void *)0))
      goto err;
    if (!BN_MONT_CTX_set(mont, m, ctx))
      goto err;
  }
  if (a->neg || BN_ucmp(a, m) >= 0) {
    BIGNUM * reduced = BN_CTX_get(ctx);
    if (reduced == ((void *)0) || !BN_nnmod(reduced, a, m, ctx)) {
      goto err;
    }
    a = reduced;
  }
  if ((16 == a->top) && (16 == p->top) && (BN_num_bits(m) == 1024) && rsaz_avx2_eligible()) {
    if (((void *)0) == bn_wexpand(rr, 16))
      goto err;
    RSAZ_1024_mod_exp_avx2(rr->d, a->d, p->d, m->d, mont->RR.d, mont->n0[0]);
    rr->top = 16;
    rr->neg = 0;
    bn_correct_top(rr);
    ret = 1;
    goto err;
  } else
    if ((8 == a->top) && (8 == p->top) && (BN_num_bits(m) == 512)) {
      if (((void *)0) == bn_wexpand(rr, 8))
        goto err;
      RSAZ_512_mod_exp(rr->d, a->d, p->d, m->d, mont->n0[0], mont->RR.d);
      rr->top = 8;
      rr->neg = 0;
      bn_correct_top(rr);
      ret = 1;
      goto err;
    }
  window = ((bits) > 937 ? 6 : (bits) > 306 ? 5 : (bits) > 89 ? 4 : (bits) > 22 ? 3 : 1);
  if (window >= 5 && top <= (4096 / 8)) {
    window = 5;
    powerbufLen += top * (sizeof((mont->N.d[0])));
  }
  (void)0;
  numPowers = 1 << window;
  powerbufLen += (sizeof((m->d[0]))) * (top * numPowers + ((2 * top) > numPowers ? (2 * top) : numPowers));
  if (powerbufLen < 3072)
    powerbufFree = __builtin_alloca(powerbufLen + (64));
  else
    if ((powerbufFree = CRYPTO_malloc(powerbufLen + (64), "crypto/bn/bn_exp.c", 730)) == ((void *)0))
      goto err;
  powerbuf = ((unsigned char *)(powerbufFree) + ((64) - (((size_t)(powerbufFree)) & (((64) - 1)))));
  memset(powerbuf, 0, powerbufLen);
  if (powerbufLen < 3072)
    powerbufFree = ((void *)0);
  tmp.d = (BN_ULONG *)(powerbuf + (sizeof((m->d[0]))) * top * numPowers);
  am.d = tmp.d + top;
  tmp.top = am.top = 0;
  tmp.dmax = am.dmax = top;
  tmp.neg = am.neg = 0;
  tmp.flags = am.flags = 2;
  if (m->d[top - 1] & (((BN_ULONG)1) << ((8 * 8) - 1))) {
    tmp.d[0] = (0 - m->d[0]) & (18446744073709551615UL);
    for (i = 1; i < top; i++)
      tmp.d[i] = (~m->d[i]) & (18446744073709551615UL);
    tmp.top = top;
    tmp.flags |= 0;
  } else
    if (!bn_to_mont_fixed_top(&tmp, BN_value_one(), mont, ctx))
      goto err;
  if (!bn_to_mont_fixed_top(&am, a, mont, ctx))
    goto err;
  if (top > (4096 / 8))
    goto fallback;
  if (window == 5 && top > 1) {
    BN_ULONG * n0 = mont->n0;
    BN_ULONG * np;
    for (i = am.top; i < top; i++)
      am.d[i] = 0;
    for (i = tmp.top; i < top; i++)
      tmp.d[i] = 0;
    for (np = am.d + top, i = 0; i < top; i++)
      np[i] = mont->N.d[i];
    bn_scatter5(tmp.d, top, powerbuf, 0);
    bn_scatter5(am.d, am.top, powerbuf, 1);
    bn_mul_mont(tmp.d, am.d, am.d, np, n0, top);
    bn_scatter5(tmp.d, top, powerbuf, 2);
    for (i = 4; i < 32; i *= 2) {
      bn_mul_mont(tmp.d, tmp.d, tmp.d, np, n0, top);
      bn_scatter5(tmp.d, top, powerbuf, i);
    }
    for (i = 3; i < 8; i += 2) {
      int j;
      bn_mul_mont_gather5(tmp.d, am.d, powerbuf, np, n0, top, i - 1);
      bn_scatter5(tmp.d, top, powerbuf, i);
      for (j = 2 * i; j < 32; j *= 2) {
        bn_mul_mont(tmp.d, tmp.d, tmp.d, np, n0, top);
        bn_scatter5(tmp.d, top, powerbuf, j);
      }
    }
    for (; i < 16; i += 2) {
      bn_mul_mont_gather5(tmp.d, am.d, powerbuf, np, n0, top, i - 1);
      bn_scatter5(tmp.d, top, powerbuf, i);
      bn_mul_mont(tmp.d, tmp.d, tmp.d, np, n0, top);
      bn_scatter5(tmp.d, top, powerbuf, 2 * i);
    }
    for (; i < 32; i += 2) {
      bn_mul_mont_gather5(tmp.d, am.d, powerbuf, np, n0, top, i - 1);
      bn_scatter5(tmp.d, top, powerbuf, i);
    }
    window0 = (bits - 1) % 5 + 1;
    wmask = (1 << window0) - 1;
    bits -= window0;
    wvalue = bn_get_bits(p, bits) & wmask;
    bn_gather5(tmp.d, top, powerbuf, wvalue);
    if (top & 7) {
      while (bits > 0) {
        bn_mul_mont(tmp.d, tmp.d, tmp.d, np, n0, top);
        bn_mul_mont(tmp.d, tmp.d, tmp.d, np, n0, top);
        bn_mul_mont(tmp.d, tmp.d, tmp.d, np, n0, top);
        bn_mul_mont(tmp.d, tmp.d, tmp.d, np, n0, top);
        bn_mul_mont(tmp.d, tmp.d, tmp.d, np, n0, top);
        bn_mul_mont_gather5(tmp.d, tmp.d, powerbuf, np, n0, top, bn_get_bits5(p->d, bits -= 5));
      }
    } else {
      while (bits > 0) {
        bn_power5(tmp.d, tmp.d, powerbuf, np, n0, top, bn_get_bits5(p->d, bits -= 5));
      }
    }
    tmp.top = top;
  } else {
    fallback:
    if (!MOD_EXP_CTIME_COPY_TO_PREBUF(&tmp, top, powerbuf, 0, window))
      goto err;
    if (!MOD_EXP_CTIME_COPY_TO_PREBUF(&am, top, powerbuf, 1, window))
      goto err;
    if (window > 1) {
      if (!bn_mul_mont_fixed_top(&tmp, &am, &am, mont, ctx))
        goto err;
      if (!MOD_EXP_CTIME_COPY_TO_PREBUF(&tmp, top, powerbuf, 2, window))
        goto err;
      for (i = 3; i < numPowers; i++) {
        if (!bn_mul_mont_fixed_top(&tmp, &am, &tmp, mont, ctx))
          goto err;
        if (!MOD_EXP_CTIME_COPY_TO_PREBUF(&tmp, top, powerbuf, i, window))
          goto err;
      }
    }
    window0 = (bits - 1) % window + 1;
    wmask = (1 << window0) - 1;
    bits -= window0;
    wvalue = bn_get_bits(p, bits) & wmask;
    if (!MOD_EXP_CTIME_COPY_FROM_PREBUF(&tmp, top, powerbuf, wvalue, window))
      goto err;
    wmask = (1 << window) - 1;
    while (bits > 0) {
      for (i = 0; i < window; i++)
        if (!bn_mul_mont_fixed_top(&tmp, &tmp, &tmp, mont, ctx))
          goto err;
      bits -= window;
      wvalue = bn_get_bits(p, bits) & wmask;
      if (!MOD_EXP_CTIME_COPY_FROM_PREBUF(&am, top, powerbuf, wvalue, window))
        goto err;
      if (!bn_mul_mont_fixed_top(&tmp, &tmp, &am, mont, ctx))
        goto err;
    }
  }
  if (!bn_from_mont_fixed_top(rr, &tmp, mont, ctx))
    goto err;
  ret = 1;
  err:
  if (in_mont == ((void *)0))
    BN_MONT_CTX_free(mont);
  if (powerbuf != ((void *)0)) {
    OPENSSL_cleanse(powerbuf, powerbufLen);
    CRYPTO_free(powerbufFree, "crypto/bn/bn_exp.c", 1141);
  }
  BN_CTX_end(ctx);
  return ret;
}

c_fn int BN_mod_exp_mont_consttime(BIGNUM * rr, const BIGNUM * a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx, BN_MONT_CTX * in_mont) {
  ;
  ;
  ;
  if (!bn_mod_exp_mont_fixed_top(rr, a, p, m, ctx, in_mont))
    return 0;
  bn_correct_top(rr);
  return 1;
}

c_fn int BN_mod_exp_mont_word(BIGNUM * rr, BN_ULONG a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx, BN_MONT_CTX * in_mont) {
  BN_MONT_CTX * mont = ((void *)0);
  int b;
  int bits;
  int ret = 0;
  int r_is_one;
  BN_ULONG w;
  BN_ULONG next_w;
  BIGNUM * r;
  BIGNUM * t;
  BIGNUM * swap_tmp;
  if (BN_get_flags(p, 4) != 0 || BN_get_flags(m, 4) != 0) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_exp.c", 1188, __func__), ERR_set_error)((3), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  ;
  ;
  if (!BN_is_odd(m)) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_exp.c", 1196, __func__), ERR_set_error)((3), (102), ((void *)0));
    return 0;
  }
  if (m->top == 1)
    a %= m->d[0];
  bits = BN_num_bits(p);
  if (bits == 0) {
    if (BN_abs_is_word(m, 1)) {
      ret = 1;
      BN_zero_ex(rr);
    } else {
      ret = (BN_set_word((rr), 1));
    }
    return ret;
  }
  if (a == 0) {
    BN_zero_ex(rr);
    ret = 1;
    return ret;
  }
  BN_CTX_start(ctx);
  r = BN_CTX_get(ctx);
  t = BN_CTX_get(ctx);
  if (t == ((void *)0))
    goto err;
  if (in_mont != ((void *)0))
    mont = in_mont;
  else {
    if ((mont = BN_MONT_CTX_new()) == ((void *)0))
      goto err;
    if (!BN_MONT_CTX_set(mont, m, ctx))
      goto err;
  }
  r_is_one = 1;
  w = a;
  for (b = bits - 2; b >= 0; b.-) {
    next_w = w * w;
    if ((next_w / w) != w) {
      if (r_is_one) {
        if (!(BN_set_word(r, (w)) && BN_to_montgomery(r, r, (mont), ctx)))
          goto err;
        r_is_one = 0;
      } else {
        if (!(BN_mul_word(r, (w)) && ((BN_div(((void *)0), (t), (r), (m), (ctx)) && (swap_tmp = r, r = t, t = swap_tmp, 1)))))
          goto err;
      }
      next_w = 1;
    }
    w = next_w;
    if (!r_is_one) {
      if (!BN_mod_mul_montgomery(r, r, r, mont, ctx))
        goto err;
    }
    if (BN_is_bit_set(p, b)) {
      next_w = w * a;
      if ((next_w / a) != w) {
        if (r_is_one) {
          if (!(BN_set_word(r, (w)) && BN_to_montgomery(r, r, (mont), ctx)))
            goto err;
          r_is_one = 0;
        } else {
          if (!(BN_mul_word(r, (w)) && ((BN_div(((void *)0), (t), (r), (m), (ctx)) && (swap_tmp = r, r = t, t = swap_tmp, 1)))))
            goto err;
        }
        next_w = a;
      }
      w = next_w;
    }
  }
  if (w != 1) {
    if (r_is_one) {
      if (!(BN_set_word(r, (w)) && BN_to_montgomery(r, r, (mont), ctx)))
        goto err;
      r_is_one = 0;
    } else {
      if (!(BN_mul_word(r, (w)) && ((BN_div(((void *)0), (t), (r), (m), (ctx)) && (swap_tmp = r, r = t, t = swap_tmp, 1)))))
        goto err;
    }
  }
  if (r_is_one) {
    if (!(BN_set_word((rr), 1)))
      goto err;
  } else {
    if (!BN_from_montgomery(rr, r, mont, ctx))
      goto err;
  }
  ret = 1;
  err:
  if (in_mont == ((void *)0))
    BN_MONT_CTX_free(mont);
  BN_CTX_end(ctx);
  ;
  return ret;
}

c_fn int BN_mod_exp_simple(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx) {
  int i;
  int j;
  int bits;
  int ret = 0;
  int wstart;
  int wend;
  int window;
  int start = 1;
  BIGNUM * d;
  BIGNUM * val[32];
  if (BN_get_flags(p, 4) != 0 || BN_get_flags(a, 4) != 0 || BN_get_flags(m, 4) != 0) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_exp.c", 1320, __func__), ERR_set_error)((3), ((257 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (r == m) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_exp.c", 1325, __func__), ERR_set_error)((3), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  bits = BN_num_bits(p);
  if (bits == 0) {
    if (BN_abs_is_word(m, 1)) {
      ret = 1;
      BN_zero_ex(r);
    } else {
      ret = (BN_set_word((r), 1));
    }
    return ret;
  }
  BN_CTX_start(ctx);
  d = BN_CTX_get(ctx);
  val[0] = BN_CTX_get(ctx);
  if (val[0] == ((void *)0))
    goto err;
  if (!BN_nnmod(val[0], a, m, ctx))
    goto err;
  if (BN_is_zero(val[0])) {
    BN_zero_ex(r);
    ret = 1;
    goto err;
  }
  window = ((bits) > 671 ? 6 : (bits) > 239 ? 5 : (bits) > 79 ? 4 : (bits) > 23 ? 3 : 1);
  if (window > 1) {
    if (!BN_mod_mul(d, val[0], val[0], m, ctx))
      goto err;
    j = 1 << (window - 1);
    for (i = 1; i < j; i++) {
      if (((val[i] = BN_CTX_get(ctx)) == ((void *)0)) || !BN_mod_mul(val[i], val[i - 1], d, m, ctx))
        goto err;
    }
  }
  start = 1;
  wstart = bits - 1;
  wend = 0;
  if (r == p) {
    BIGNUM * p_dup = BN_CTX_get(ctx);
    if (p_dup == ((void *)0) || BN_copy(p_dup, p) == ((void *)0))
      goto err;
    p = p_dup;
  }
  if (!(BN_set_word((r), 1)))
    goto err;
  for (; ; ) {
    int wvalue;
    if (BN_is_bit_set(p, wstart) == 0) {
      if (!start)
        if (!BN_mod_mul(r, r, r, m, ctx))
          goto err;
      if (wstart == 0)
        break;
      wstart.-;
      continue;
    }
    wvalue = 1;
    wend = 0;
    for (i = 1; i < window; i++) {
      if (wstart - i < 0)
        break;
      if (BN_is_bit_set(p, wstart - i)) {
        wvalue <<= (i - wend);
        wvalue |= 1;
        wend = i;
      }
    }
    j = wend + 1;
    if (!start)
      for (i = 0; i < j; i++) {
        if (!BN_mod_mul(r, r, r, m, ctx))
          goto err;
      }
    if (!BN_mod_mul(r, r, val[wvalue >> 1], m, ctx))
      goto err;
    wstart -= wend + 1;
    start = 0;
    if (wstart < 0)
      break;
  }
  ret = 1;
  err:
  BN_CTX_end(ctx);
  ;
  return ret;
}

c_fn int BN_mod_exp_mont_consttime_x2(BIGNUM * rr1, const BIGNUM * a1, const BIGNUM * p1, const BIGNUM * m1, BN_MONT_CTX * in_mont1, BIGNUM * rr2, const BIGNUM * a2, const BIGNUM * p2, const BIGNUM * m2, BN_MONT_CTX * in_mont2, BN_CTX * ctx) {
  int ret = 0;
  BN_MONT_CTX * mont1 = ((void *)0);
  BN_MONT_CTX * mont2 = ((void *)0);
  if ((ossl_rsaz_avx512ifma_eligible() || ossl_rsaz_avxifma_eligible()) && (((a1->top == 16) && (p1->top == 16) && (BN_num_bits(m1) == 1024) && (a2->top == 16) && (p2->top == 16) && (BN_num_bits(m2) == 1024)) || ((a1->top == 24) && (p1->top == 24) && (BN_num_bits(m1) == 1536) && (a2->top == 24) && (p2->top == 24) && (BN_num_bits(m2) == 1536)) || ((a1->top == 32) && (p1->top == 32) && (BN_num_bits(m1) == 2048) && (a2->top == 32) && (p2->top == 32) && (BN_num_bits(m2) == 2048)))) {
    int topn = a1->top;
    int mod_bits = BN_num_bits(m1);
    if (bn_wexpand(rr1, topn) == ((void *)0))
      goto err;
    if (bn_wexpand(rr2, topn) == ((void *)0))
      goto err;
    if (in_mont1 != ((void *)0)) {
      mont1 = in_mont1;
    } else {
      if ((mont1 = BN_MONT_CTX_new()) == ((void *)0))
        goto err;
      if (!BN_MONT_CTX_set(mont1, m1, ctx))
        goto err;
    }
    if (in_mont2 != ((void *)0)) {
      mont2 = in_mont2;
    } else {
      if ((mont2 = BN_MONT_CTX_new()) == ((void *)0))
        goto err;
      if (!BN_MONT_CTX_set(mont2, m2, ctx))
        goto err;
    }
    ret = ossl_rsaz_mod_exp_avx512_x2(rr1->d, a1->d, p1->d, m1->d, mont1->RR.d, mont1->n0[0], rr2->d, a2->d, p2->d, m2->d, mont2->RR.d, mont2->n0[0], mod_bits);
    rr1->top = topn;
    rr1->neg = 0;
    bn_correct_top(rr1);
    ;
    rr2->top = topn;
    rr2->neg = 0;
    bn_correct_top(rr2);
    ;
    goto err;
  }
  ret = BN_mod_exp_mont_consttime(rr1, a1, p1, m1, ctx, in_mont1);
  ret &= BN_mod_exp_mont_consttime(rr2, a2, p2, m2, ctx, in_mont2);
  err:
  if (in_mont2 == ((void *)0))
    BN_MONT_CTX_free(mont2);
  if (in_mont1 == ((void *)0))
    BN_MONT_CTX_free(mont1);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoBn.BnExp
