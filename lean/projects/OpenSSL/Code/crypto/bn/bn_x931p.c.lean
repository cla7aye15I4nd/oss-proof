import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBn.BnX931p

open C99

c_tu_begin sourceTU "crypto/bn/bn_x931p.c"

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct bn_gencb_st;

c_typedef struct bn_gencb_st BN_GENCB;

c_typedef unsigned long BN_ULONG;

c_proto int BN_GENCB_call(BN_GENCB * cb, int a, int b);

c_proto int BN_is_one(const BIGNUM * a);

c_proto int BN_is_odd(const BIGNUM * a);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_priv_rand_ex(BIGNUM * rnd, int bits, int top, int bottom, unsigned int strength, BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_proto int BN_sub(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_add(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_mul(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto int BN_mod_sub(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_add_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_sub_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_gcd(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto BIGNUM * BN_mod_inverse(BIGNUM * ret, const BIGNUM * a, const BIGNUM * n, BN_CTX * ctx);

c_proto int BN_check_prime(const BIGNUM * p, BN_CTX * ctx, BN_GENCB * cb);

c_proto extern int BN_X931_derive_prime_ex(BIGNUM * p, BIGNUM * p1, BIGNUM * p2, const BIGNUM * Xp, const BIGNUM * Xp1, const BIGNUM * Xp2, const BIGNUM * e, BN_CTX * ctx, BN_GENCB * cb);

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

c_fn static int bn_x931_derive_pi(BIGNUM * pi, const BIGNUM * Xpi, BN_CTX * ctx, BN_GENCB * cb) {
  int i = 0;
  int is_prime;
  if (BN_copy(pi, Xpi) == ((void *)0))
    return 0;
  if (!BN_is_odd(pi) && !BN_add_word(pi, 1))
    return 0;
  for (; ; ) {
    i++;
    BN_GENCB_call(cb, 0, i);
    is_prime = BN_check_prime(pi, ctx, cb);
    if (is_prime < 0)
      return 0;
    if (is_prime)
      break;
    if (!BN_add_word(pi, 2))
      return 0;
  }
  BN_GENCB_call(cb, 2, i);
  return 1;
}

c_fn int BN_X931_derive_prime_ex(BIGNUM * p, BIGNUM * p1, BIGNUM * p2, const BIGNUM * Xp, const BIGNUM * Xp1, const BIGNUM * Xp2, const BIGNUM * e, BN_CTX * ctx, BN_GENCB * cb) {
  int ret = 0;
  BIGNUM * t;
  BIGNUM * p1p2;
  BIGNUM * pm1;
  if (!BN_is_odd(e))
    return 0;
  BN_CTX_start(ctx);
  if (p1 == ((void *)0))
    p1 = BN_CTX_get(ctx);
  if (p2 == ((void *)0))
    p2 = BN_CTX_get(ctx);
  t = BN_CTX_get(ctx);
  p1p2 = BN_CTX_get(ctx);
  pm1 = BN_CTX_get(ctx);
  if (pm1 == ((void *)0))
    goto err;
  if (!bn_x931_derive_pi(p1, Xp1, ctx, cb))
    goto err;
  if (!bn_x931_derive_pi(p2, Xp2, ctx, cb))
    goto err;
  if (!BN_mul(p1p2, p1, p2, ctx))
    goto err;
  if (!BN_mod_inverse(p, p2, p1, ctx))
    goto err;
  if (!BN_mul(p, p, p2, ctx))
    goto err;
  if (!BN_mod_inverse(t, p1, p2, ctx))
    goto err;
  if (!BN_mul(t, t, p1, ctx))
    goto err;
  if (!BN_sub(p, p, t))
    goto err;
  if (p->neg && !BN_add(p, p, p1p2))
    goto err;
  if (!BN_mod_sub(p, p, Xp, p1p2, ctx))
    goto err;
  if (!BN_add(p, p, Xp))
    goto err;
  for (; ; ) {
    int i = 1;
    BN_GENCB_call(cb, 0, i++);
    if (BN_copy(pm1, p) == ((void *)0))
      goto err;
    if (!BN_sub_word(pm1, 1))
      goto err;
    if (!BN_gcd(t, pm1, e, ctx))
      goto err;
    if (BN_is_one(t)) {
      int r = BN_check_prime(p, ctx, cb);
      if (r < 0)
        goto err;
      if (r)
        break;
    }
    if (!BN_add(p, p, p1p2))
      goto err;
  }
  BN_GENCB_call(cb, 3, 0);
  ret = 1;
  err:
  BN_CTX_end(ctx);
  return ret;
}

c_fn int BN_X931_generate_Xpq(BIGNUM * Xp, BIGNUM * Xq, int nbits, BN_CTX * ctx) {
  BIGNUM * t;
  int i;
  if ((nbits < 1024) || (nbits & 255))
    return 0;
  nbits >>= 1;
  if (!BN_priv_rand_ex(Xp, nbits, 1, 0, 0, ctx))
    return 0;
  BN_CTX_start(ctx);
  t = BN_CTX_get(ctx);
  if (t == ((void *)0))
    goto err;
  for (i = 0; i < 1000; i++) {
    if (!BN_priv_rand_ex(Xq, nbits, 1, 0, 0, ctx))
      goto err;
    if (!BN_sub(t, Xp, Xq))
      goto err;
    if (BN_num_bits(t) > (nbits - 100))
      break;
  }
  BN_CTX_end(ctx);
  if (i < 1000)
    return 1;
  return 0;
  err:
  BN_CTX_end(ctx);
  return 0;
}

c_fn int BN_X931_generate_prime_ex(BIGNUM * p, BIGNUM * p1, BIGNUM * p2, BIGNUM * Xp1, BIGNUM * Xp2, const BIGNUM * Xp, const BIGNUM * e, BN_CTX * ctx, BN_GENCB * cb) {
  int ret = 0;
  BN_CTX_start(ctx);
  if (Xp1 == ((void *)0))
    Xp1 = BN_CTX_get(ctx);
  if (Xp2 == ((void *)0))
    Xp2 = BN_CTX_get(ctx);
  if (Xp1 == ((void *)0) || Xp2 == ((void *)0))
    goto error;
  if (!BN_priv_rand_ex(Xp1, 101, 0, 0, 0, ctx))
    goto error;
  if (!BN_priv_rand_ex(Xp2, 101, 0, 0, 0, ctx))
    goto error;
  if (!BN_X931_derive_prime_ex(p, p1, p2, Xp, Xp1, Xp2, e, ctx, cb))
    goto error;
  ret = 1;
  error:
  BN_CTX_end(ctx);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoBn.BnX931p
