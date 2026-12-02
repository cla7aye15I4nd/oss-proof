import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBn.BnDepr

open C99

c_tu_begin sourceTU "crypto/bn/bn_depr.c"

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct bn_gencb_st;

c_typedef struct bn_gencb_st BN_GENCB;

c_typedef unsigned long BN_ULONG;

c_proto void BN_GENCB_set_old(BN_GENCB * gencb, void (*callback)(int, int, void *), void * cb_arg);

c_proto BIGNUM * BN_new(void);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_generate_prime_ex(BIGNUM * ret, int bits, int safe, const BIGNUM * add, const BIGNUM * rem, BN_GENCB * cb);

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

c_proto int ossl_bn_check_prime(const BIGNUM * w, int checks, BN_CTX * ctx, int do_trial_division, BN_GENCB * cb);

c_fn BIGNUM * BN_generate_prime(BIGNUM * ret, int bits, int safe, const BIGNUM * add, const BIGNUM * rem, void (*callback)(int, int, void *), void * cb_arg) {
  BN_GENCB cb;
  BIGNUM * rnd = ((void *)0);
  BN_GENCB_set_old(&cb, callback, cb_arg);
  if (ret == ((void *)0)) {
    if ((rnd = BN_new()) == ((void *)0))
      goto err;
  } else
    rnd = ret;
  if (!BN_generate_prime_ex(rnd, bits, safe, add, rem, &cb))
    goto err;
  return rnd;
  err:
  BN_free(rnd);
  return ((void *)0);
}

c_fn int BN_is_prime(const BIGNUM * a, int checks, void (*callback)(int, int, void *), BN_CTX * ctx_passed, void * cb_arg) {
  BN_GENCB cb;
  BN_GENCB_set_old(&cb, callback, cb_arg);
  return ossl_bn_check_prime(a, checks, ctx_passed, 0, &cb);
}

c_fn int BN_is_prime_fasttest(const BIGNUM * a, int checks, void (*callback)(int, int, void *), BN_CTX * ctx_passed, void * cb_arg, int do_trial_division) {
  BN_GENCB cb;
  BN_GENCB_set_old(&cb, callback, cb_arg);
  return ossl_bn_check_prime(a, checks, ctx_passed, do_trial_division, &cb);
}

c_tu_end sourceTU

end OpenSSL.CryptoBn.BnDepr
