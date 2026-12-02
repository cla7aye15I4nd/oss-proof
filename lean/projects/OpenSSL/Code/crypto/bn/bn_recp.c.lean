import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBn.BnRecp

open C99

c_tu_begin sourceTU "crypto/bn/bn_recp.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct bn_recp_ctx_st;

c_typedef struct bn_recp_ctx_st BN_RECP_CTX;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef unsigned long BN_ULONG;

c_proto int BN_is_zero(const BIGNUM * a);

c_proto void BN_zero_ex(BIGNUM * a);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_proto int BN_usub(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_mul(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_CTX * ctx);

c_proto int BN_sqr(BIGNUM * r, const BIGNUM * a, BN_CTX * ctx);

c_proto int BN_div(BIGNUM * dv, BIGNUM * rem, const BIGNUM * m, const BIGNUM * d, BN_CTX * ctx);

c_proto int BN_add_word(BIGNUM * a, BN_ULONG w);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_reciprocal(BIGNUM * r, const BIGNUM * m, int len, BN_CTX * ctx);

c_proto int BN_rshift(BIGNUM * r, const BIGNUM * a, int n);

c_proto int BN_ucmp(const BIGNUM * a, const BIGNUM * b);

c_proto int BN_set_bit(BIGNUM * a, int n);

c_proto int BN_div_recp(BIGNUM * dv, BIGNUM * rem, const BIGNUM * m, BN_RECP_CTX * recp, BN_CTX * ctx);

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

c_struct bn_recp_ctx_st {
  BIGNUM N;
  BIGNUM Nr;
  int num_bits;
  int shift;
  int flags;
};

c_proto void bn_init(BIGNUM * a);

c_fn void BN_RECP_CTX_init(BN_RECP_CTX * recp) {
  memset(recp, 0, (sizeof((*recp))));
  bn_init(&(recp->N));
  bn_init(&(recp->Nr));
}

c_fn BN_RECP_CTX * BN_RECP_CTX_new(void) {
  BN_RECP_CTX * ret;
  if ((ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/bn/bn_recp.c", 24)) == ((void *)0))
    return ((void *)0);
  bn_init(&(ret->N));
  bn_init(&(ret->Nr));
  ret->flags = 1;
  return ret;
}

c_fn void BN_RECP_CTX_free(BN_RECP_CTX * recp) {
  if (recp == ((void *)0))
    return;
  BN_free(&recp->N);
  BN_free(&recp->Nr);
  if (recp->flags & 1)
    CRYPTO_free(recp, "crypto/bn/bn_recp.c", 40);
}

c_fn int BN_RECP_CTX_set(BN_RECP_CTX * recp, const BIGNUM * d, BN_CTX * ctx) {
  if (BN_is_zero(d) || BN_copy(&(recp->N), d) == ((void *)0))
    return 0;
  BN_zero_ex(&(recp->Nr));
  recp->num_bits = BN_num_bits(d);
  recp->shift = 0;
  return 1;
}

c_fn int BN_mod_mul_reciprocal(BIGNUM * r, const BIGNUM * x, const BIGNUM * y, BN_RECP_CTX * recp, BN_CTX * ctx) {
  int ret = 0;
  BIGNUM * a;
  const BIGNUM * ca;
  BN_CTX_start(ctx);
  if ((a = BN_CTX_get(ctx)) == ((void *)0))
    goto err;
  if (y != ((void *)0)) {
    if (x == y) {
      if (!BN_sqr(a, x, ctx))
        goto err;
    } else {
      if (!BN_mul(a, x, y, ctx))
        goto err;
    }
    ca = a;
  } else
    ca = x;
  ret = BN_div_recp(((void *)0), r, ca, recp, ctx);
  err:
  BN_CTX_end(ctx);
  ;
  return ret;
}

c_fn int BN_div_recp(BIGNUM * dv, BIGNUM * rem, const BIGNUM * m, BN_RECP_CTX * recp, BN_CTX * ctx) {
  int i;
  int j;
  int ret = 0;
  BIGNUM * a;
  BIGNUM * b;
  BIGNUM * d;
  BIGNUM * r;
  BN_CTX_start(ctx);
  d = (dv != ((void *)0)) ? dv : BN_CTX_get(ctx);
  r = (rem != ((void *)0)) ? rem : BN_CTX_get(ctx);
  a = BN_CTX_get(ctx);
  b = BN_CTX_get(ctx);
  if (b == ((void *)0))
    goto err;
  if (BN_ucmp(m, &(recp->N)) < 0) {
    BN_zero_ex(d);
    if (BN_copy(r, m) == ((void *)0)) {
      BN_CTX_end(ctx);
      return 0;
    }
    BN_CTX_end(ctx);
    return 1;
  }
  i = BN_num_bits(m);
  j = recp->num_bits << 1;
  if (j > i)
    i = j;
  if (i != recp->shift)
    recp->shift = BN_reciprocal(&(recp->Nr), &(recp->N), i, ctx);
  if (recp->shift == -1)
    goto err;
  if (!BN_rshift(a, m, recp->num_bits))
    goto err;
  if (!BN_mul(b, a, &(recp->Nr), ctx))
    goto err;
  if (!BN_rshift(d, b, i - recp->num_bits))
    goto err;
  d->neg = 0;
  if (!BN_mul(b, &(recp->N), d, ctx))
    goto err;
  if (!BN_usub(r, m, b))
    goto err;
  r->neg = 0;
  j = 0;
  while (BN_ucmp(r, &(recp->N)) >= 0) {
    if (j++ > 2) {
      (ERR_new(), ERR_set_debug("crypto/bn/bn_recp.c", 147, __func__), ERR_set_error)((3), (101), ((void *)0));
      goto err;
    }
    if (!BN_usub(r, r, &(recp->N)))
      goto err;
    if (!BN_add_word(d, 1))
      goto err;
  }
  r->neg = BN_is_zero(r) ? 0 : m->neg;
  d->neg = m->neg ^ recp->N.neg;
  ret = 1;
  err:
  BN_CTX_end(ctx);
  ;
  ;
  return ret;
}

c_fn int BN_reciprocal(BIGNUM * r, const BIGNUM * m, int len, BN_CTX * ctx) {
  int ret = -1;
  BIGNUM * t;
  BN_CTX_start(ctx);
  if ((t = BN_CTX_get(ctx)) == ((void *)0))
    goto err;
  if (!BN_set_bit(t, len))
    goto err;
  if (!BN_div(r, ((void *)0), t, m, ctx))
    goto err;
  ret = len;
  err:
  ;
  BN_CTX_end(ctx);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoBn.BnRecp
