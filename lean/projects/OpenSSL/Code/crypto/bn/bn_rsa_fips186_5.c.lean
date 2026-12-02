import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBn.BnRsaFips1865

open C99

c_tu_begin sourceTU "crypto/bn/bn_rsa_fips186_5.c"

c_typedef unsigned int __uint32_t;

c_typedef __uint32_t uint32_t;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct bn_gencb_st;

c_typedef struct bn_gencb_st BN_GENCB;

c_typedef unsigned long BN_ULONG;

c_proto void BN_set_flags(BIGNUM * b, int n);

c_proto int BN_GENCB_call(BN_GENCB * cb, int a, int b);

c_proto const BIGNUM * BN_value_one(void);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_priv_rand_ex(BIGNUM * rnd, int bits, int top, int bottom, unsigned int strength, BN_CTX * ctx);

c_proto int BN_priv_rand_range_ex(BIGNUM * r, const BIGNUM * range, unsigned int strength, BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_proto int BN_sub(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_add(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_mul(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto int BN_is_negative(const BIGNUM * b);

c_proto int BN_mod_sub(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_add_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_sub_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_lshift(BIGNUM * r, const BIGNUM * a, int n);

c_proto int BN_lshift1(BIGNUM * r, const BIGNUM * a);

c_proto void BN_clear(BIGNUM * a);

c_proto int BN_are_coprime(BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto BIGNUM * BN_mod_inverse(BIGNUM * ret, const BIGNUM * a, const BIGNUM * n, BN_CTX * ctx);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto BN_ULONG * bn_get_words(const BIGNUM * a);

c_proto int ossl_bn_check_generated_prime(const BIGNUM * w, int checks, BN_CTX * ctx, BN_GENCB * cb);

c_proto int ossl_bn_rsa_fips186_5_derive_prime(BIGNUM * Y, BIGNUM * X, const BIGNUM * Xin, const BIGNUM * r1, const BIGNUM * r2, int nlen, const BIGNUM * e, BN_CTX * ctx, BN_GENCB * cb, uint32_t c);

c_global extern const BIGNUM ossl_bn_inv_sqrt_2;

c_struct bignum_st {
  BN_ULONG * d;
  int top;
  int dmax;
  int neg;
  int flags;
};

c_struct bn_gencb_st {
  unsigned int ver;
  void * arg;
  union {
    void (*cb_1)(int, int, void *);
    int (*cb_2)(int, int, BN_GENCB *);
  } cb;
};

c_global static const BN_ULONG inv_sqrt_2_val[4] = { (BN_ULONG)3977751685UL << 32 | 2201196822UL, (BN_ULONG)493838522UL << 32 | 2302388300UL, (BN_ULONG)1501399475UL << 32 | 1967832735UL, (BN_ULONG)3037000499UL << 32 | 4192101508UL };

c_global const BIGNUM ossl_bn_inv_sqrt_2 = { (BN_ULONG *)inv_sqrt_2_val, ((sizeof((inv_sqrt_2_val))) / (sizeof(((inv_sqrt_2_val)[0])))), ((sizeof((inv_sqrt_2_val))) / (sizeof(((inv_sqrt_2_val)[0])))), 0, 2 };

c_fn static int bn_rsa_fips186_5_aux_prime_MR_rounds(int nbits) {
  if (nbits >= 4096)
    return 44;
  if (nbits >= 3072)
    return 41;
  if (nbits >= 2048)
    return 38;
  return 0;
}

c_fn static int bn_rsa_fips186_5_prime_MR_rounds(int nbits) {
  if (nbits >= 3072)
    return 4;
  if (nbits >= 2048)
    return 5;
  return 0;
}

c_fn static int bn_rsa_fips186_5_aux_prime_min_size(int nbits) {
  if (nbits >= 4096)
    return 201;
  if (nbits >= 3072)
    return 171;
  if (nbits >= 2048)
    return 141;
  return 0;
}

c_fn static int bn_rsa_fips186_5_aux_prime_max_sum_size_for_prob_primes(int nbits, uint32_t c) {
  int reduce_bits = (c == 0) ? 0 : 3;
  if (nbits >= 4096)
    return 2030 - reduce_bits;
  if (nbits >= 3072)
    return 1518 - reduce_bits;
  if (nbits >= 2048)
    return 1007 - reduce_bits;
  return 0;
}

c_fn static int bn_rsa_fips186_5_find_aux_prob_prime(const BIGNUM * Xp1, BIGNUM * p1, BN_CTX * ctx, int rounds, BN_GENCB * cb) {
  int ret = 0;
  int i = 0;
  int tmp = 0;
  if (BN_copy(p1, Xp1) == ((void *)0))
    return 0;
  BN_set_flags(p1, 4);
  for (; ; ) {
    i++;
    BN_GENCB_call(cb, 0, i);
    tmp = ossl_bn_check_generated_prime(p1, rounds, ctx, cb);
    if (tmp > 0)
      break;
    if (tmp < 0)
      goto err;
    if (!BN_add_word(p1, 2))
      goto err;
  }
  BN_GENCB_call(cb, 2, i);
  ret = 1;
  err:
  return ret;
}

c_fn int ossl_bn_rsa_fips186_5_gen_prob_primes(BIGNUM * p, BIGNUM * Xpout, BIGNUM * p1, BIGNUM * p2, const BIGNUM * Xp, const BIGNUM * Xp1, const BIGNUM * Xp2, int nlen, const BIGNUM * e, BN_CTX * ctx, BN_GENCB * cb, uint32_t c) {
  int ret = 0;
  BIGNUM * p1i = ((void *)0);
  BIGNUM * p2i = ((void *)0);
  BIGNUM * Xp1i = ((void *)0);
  BIGNUM * Xp2i = ((void *)0);
  int bitlen;
  int rounds;
  if (p == ((void *)0) || Xpout == ((void *)0))
    return 0;
  BN_CTX_start(ctx);
  p1i = (p1 != ((void *)0)) ? p1 : BN_CTX_get(ctx);
  p2i = (p2 != ((void *)0)) ? p2 : BN_CTX_get(ctx);
  Xp1i = (Xp1 != ((void *)0)) ? (BIGNUM *)Xp1 : BN_CTX_get(ctx);
  Xp2i = (Xp2 != ((void *)0)) ? (BIGNUM *)Xp2 : BN_CTX_get(ctx);
  if (p1i == ((void *)0) || p2i == ((void *)0) || Xp1i == ((void *)0) || Xp2i == ((void *)0))
    goto err;
  bitlen = bn_rsa_fips186_5_aux_prime_min_size(nlen);
  if (bitlen == 0)
    goto err;
  rounds = bn_rsa_fips186_5_aux_prime_MR_rounds(nlen);
  if (Xp1 == ((void *)0)) {
    if (!BN_priv_rand_ex(Xp1i, bitlen, 0, 1, 0, ctx))
      goto err;
  }
  if (Xp2 == ((void *)0)) {
    if (!BN_priv_rand_ex(Xp2i, bitlen, 0, 1, 0, ctx))
      goto err;
  }
  if (!bn_rsa_fips186_5_find_aux_prob_prime(Xp1i, p1i, ctx, rounds, cb) || !bn_rsa_fips186_5_find_aux_prob_prime(Xp2i, p2i, ctx, rounds, cb))
    goto err;
  if ((BN_num_bits(p1i) + BN_num_bits(p2i)) >= bn_rsa_fips186_5_aux_prime_max_sum_size_for_prob_primes(nlen, c))
    goto err;
  if (!ossl_bn_rsa_fips186_5_derive_prime(p, Xpout, Xp, p1i, p2i, nlen, e, ctx, cb, c))
    goto err;
  ret = 1;
  err:
  if (p1 == ((void *)0))
    BN_clear(p1i);
  if (p2 == ((void *)0))
    BN_clear(p2i);
  if (Xp1 == ((void *)0))
    BN_clear(Xp1i);
  if (Xp2 == ((void *)0))
    BN_clear(Xp2i);
  BN_CTX_end(ctx);
  return ret;
}

c_fn static inline int get_multiple_of_y_congruent_to_cmod8(BIGNUM * y, const BIGNUM * r1r2x2, int c) {
  int i = 0;
  for (i = 0; i < 3; ++i) {
    if ((int)(*bn_get_words(y) & 7) == c)
      return 1;
    if (!BN_add(y, y, r1r2x2))
      return 0;
  }
  return 1;
}

c_fn int ossl_bn_rsa_fips186_5_derive_prime(BIGNUM * Y, BIGNUM * X, const BIGNUM * Xin, const BIGNUM * r1, const BIGNUM * r2, int nlen, const BIGNUM * e, BN_CTX * ctx, BN_GENCB * cb, uint32_t c) {
  int ret = 0;
  int i;
  int imax;
  int rounds;
  int bits = nlen >> 1;
  BIGNUM * tmp;
  BIGNUM * R;
  BIGNUM * r1r2x2;
  BIGNUM * r1r2x8;
  BIGNUM * y1;
  BIGNUM * r1x2;
  BIGNUM * base;
  BIGNUM * range;
  BIGNUM * r1r2x2_step;
  BN_CTX_start(ctx);
  base = BN_CTX_get(ctx);
  range = BN_CTX_get(ctx);
  R = BN_CTX_get(ctx);
  tmp = BN_CTX_get(ctx);
  r1r2x2 = BN_CTX_get(ctx);
  r1r2x8 = BN_CTX_get(ctx);
  y1 = BN_CTX_get(ctx);
  r1x2 = BN_CTX_get(ctx);
  if (r1x2 == ((void *)0))
    goto err;
  if (Xin != ((void *)0) && BN_copy(X, Xin) == ((void *)0))
    goto err;
  if (Xin == ((void *)0)) {
    if (bits < BN_num_bits(&ossl_bn_inv_sqrt_2))
      goto err;
    if (!BN_lshift(base, &ossl_bn_inv_sqrt_2, bits - BN_num_bits(&ossl_bn_inv_sqrt_2)) || !BN_lshift(range, BN_value_one(), bits) || !BN_sub(range, range, base))
      goto err;
  }
  if (!(BN_lshift1(r1x2, r1) && (BN_mod_inverse(tmp, r1x2, r2, ctx) != ((void *)0)) && (BN_mod_inverse(R, r2, r1x2, ctx) != ((void *)0)) && BN_mul(R, R, r2, ctx) && BN_mul(tmp, tmp, r1x2, ctx) && BN_sub(R, R, tmp) && BN_mul(r1r2x2, r1x2, r2, ctx)))
    goto err;
  if (BN_is_negative(R) && !BN_add(R, R, r1r2x2))
    goto err;
  if (c == 0) {
    r1r2x2_step = r1r2x2;
  } else {
    if (!BN_lshift(r1r2x8, r1r2x2, 2))
      goto err;
    r1r2x2_step = r1r2x8;
  }
  rounds = bn_rsa_fips186_5_prime_MR_rounds(nlen);
  imax = 20 * bits;
  for (; ; ) {
    if (Xin == ((void *)0)) {
      if (!BN_priv_rand_range_ex(X, range, 0, ctx) || !BN_add(X, X, base))
        goto err;
    }
    if (!BN_mod_sub(Y, R, X, r1r2x2, ctx) || !BN_add(Y, Y, X))
      goto err;
    if (c != 0) {
      if (!get_multiple_of_y_congruent_to_cmod8(Y, r1r2x2, c))
        goto err;
    }
    i = 0;
    for (; ; ) {
      if (BN_num_bits(Y) > bits) {
        if (Xin == ((void *)0))
          break;
        else
          goto err;
      }
      BN_GENCB_call(cb, 0, 2);
      if (BN_copy(y1, Y) == ((void *)0) || !BN_sub_word(y1, 1))
        goto err;
      if (BN_are_coprime(y1, e, ctx)) {
        int rv = ossl_bn_check_generated_prime(Y, rounds, ctx, cb);
        if (rv > 0)
          goto end;
        if (rv < 0)
          goto err;
      }
      if (++i >= imax) {
        (ERR_new(), ERR_set_debug("crypto/bn/bn_rsa_fips186_5.c", 437, __func__), ERR_set_error)((3), (121), ((void *)0));
        goto err;
      }
      if (!BN_add(Y, Y, r1r2x2_step))
        goto err;
    }
  }
  end:
  ret = 1;
  BN_GENCB_call(cb, 3, 0);
  err:
  BN_clear(y1);
  BN_CTX_end(ctx);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoBn.BnRsaFips1865
