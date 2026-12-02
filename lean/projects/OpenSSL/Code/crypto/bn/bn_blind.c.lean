import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoBn.BnBlind

open C99

c_tu_begin sourceTU "crypto/bn/bn_blind.c"


c_typedef unsigned long size_t;

c_typedef unsigned long pthread_t;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct bn_blinding_st;

c_typedef struct bn_blinding_st BN_BLINDING;

c_fwd struct bn_mont_ctx_st;

c_typedef struct bn_mont_ctx_st BN_MONT_CTX;

c_typedef void CRYPTO_RWLOCK;

c_proto CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_proto void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef pthread_t CRYPTO_THREAD_ID;

c_proto CRYPTO_THREAD_ID CRYPTO_THREAD_get_current_id(void);

c_proto int CRYPTO_THREAD_compare_id(CRYPTO_THREAD_ID a, CRYPTO_THREAD_ID b);

c_typedef unsigned long BN_ULONG;

c_proto void BN_set_flags(BIGNUM * b, int n);

c_proto int BN_get_flags(const BIGNUM * b, int n);

c_proto int BN_priv_rand_range_ex(BIGNUM * r, const BIGNUM * range, unsigned int strength, BN_CTX * ctx);

c_proto BIGNUM * BN_new(void);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_proto int BN_mod_mul(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m, BN_CTX * ctx);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_mod_exp(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx);

c_proto BIGNUM * BN_dup(const BIGNUM * a);

c_proto int BN_mod_mul_montgomery(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_MONT_CTX * mont, BN_CTX * ctx);

c_proto BN_BLINDING * BN_BLINDING_new(const BIGNUM * A, const BIGNUM * Ai, BIGNUM * mod);

c_proto void BN_BLINDING_free(BN_BLINDING * b);

c_proto int BN_BLINDING_update(BN_BLINDING * b, BN_CTX * ctx);

c_proto int BN_BLINDING_convert_ex(BIGNUM * n, BIGNUM * r, BN_BLINDING * b, BN_CTX * arg3);

c_proto int BN_BLINDING_invert_ex(BIGNUM * n, const BIGNUM * r, BN_BLINDING * b, BN_CTX * arg3);

c_proto void BN_BLINDING_set_current_thread(BN_BLINDING * b);

c_proto BN_BLINDING * BN_BLINDING_create_param(BN_BLINDING * b, const BIGNUM * e, BIGNUM * m, BN_CTX * ctx, int (*bn_mod_exp)(BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *, BN_MONT_CTX *), BN_MONT_CTX * m_ctx);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int bn_mul_mont_fixed_top(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, BN_MONT_CTX * mont, BN_CTX * ctx);

c_proto int bn_to_mont_fixed_top(BIGNUM * r, const BIGNUM * a, BN_MONT_CTX * mont, BN_CTX * ctx);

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

c_proto void bn_correct_top_consttime(BIGNUM * a);

c_proto BIGNUM * int_bn_mod_inverse(BIGNUM * in, const BIGNUM * a, const BIGNUM * n, BN_CTX * ctx, int * noinv);

c_struct bn_blinding_st {
  BIGNUM * A;
  BIGNUM * Ai;
  BIGNUM * e;
  BIGNUM * mod;
  CRYPTO_THREAD_ID tid;
  int counter;
  unsigned long flags;
  BN_MONT_CTX * m_ctx;
  int (*bn_mod_exp)(BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *, BN_MONT_CTX *);
  CRYPTO_RWLOCK * lock;
};

c_fn BN_BLINDING * BN_BLINDING_new(const BIGNUM * A, const BIGNUM * Ai, BIGNUM * mod) {
  BN_BLINDING * ret = ((void *)0);
  ;
  if ((ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/bn/bn_blind.c", 36)) == ((void *)0))
    return ((void *)0);
  ret->lock = CRYPTO_THREAD_lock_new();
  if (ret->lock == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_blind.c", 41, __func__), ERR_set_error)((3), ((15 | (2 << 18L))), ((void *)0));
    CRYPTO_free(ret, "crypto/bn/bn_blind.c", 42);
    return ((void *)0);
  }
  BN_BLINDING_set_current_thread(ret);
  if (A != ((void *)0)) {
    if ((ret->A = BN_dup(A)) == ((void *)0))
      goto err;
  }
  if (Ai != ((void *)0)) {
    if ((ret->Ai = BN_dup(Ai)) == ((void *)0))
      goto err;
  }
  if ((ret->mod = BN_dup(mod)) == ((void *)0))
    goto err;
  if (BN_get_flags(mod, 4) != 0)
    BN_set_flags(ret->mod, 4);
  ret->counter = -1;
  return ret;
  err:
  BN_BLINDING_free(ret);
  return ((void *)0);
}

c_fn void BN_BLINDING_free(BN_BLINDING * r) {
  if (r == ((void *)0))
    return;
  BN_free(r->A);
  BN_free(r->Ai);
  BN_free(r->e);
  BN_free(r->mod);
  CRYPTO_THREAD_lock_free(r->lock);
  CRYPTO_free(r, "crypto/bn/bn_blind.c", 88);
}

c_fn int BN_BLINDING_update(BN_BLINDING * b, BN_CTX * ctx) {
  int ret = 0;
  if ((b->A == ((void *)0)) || (b->Ai == ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_blind.c", 96, __func__), ERR_set_error)((3), (107), ((void *)0));
    goto err;
  }
  if (b->counter == -1)
    b->counter = 0;
  if (++b->counter == 32 && b->e != ((void *)0) && !(b->flags & 2)) {
    if (!BN_BLINDING_create_param(b, ((void *)0), ((void *)0), ctx, ((void *)0), ((void *)0)))
      goto err;
  } else
    if (!(b->flags & 1)) {
      if (b->m_ctx != ((void *)0)) {
        if (!bn_mul_mont_fixed_top(b->Ai, b->Ai, b->Ai, b->m_ctx, ctx) || !bn_mul_mont_fixed_top(b->A, b->A, b->A, b->m_ctx, ctx))
          goto err;
      } else {
        if (!BN_mod_mul(b->Ai, b->Ai, b->Ai, b->mod, ctx) || !BN_mod_mul(b->A, b->A, b->A, b->mod, ctx))
          goto err;
      }
    }
  ret = 1;
  err:
  if (b->counter == 32)
    b->counter = 0;
  return ret;
}

c_fn int BN_BLINDING_convert(BIGNUM * n, BN_BLINDING * b, BN_CTX * ctx) {
  return BN_BLINDING_convert_ex(n, ((void *)0), b, ctx);
}

c_fn int BN_BLINDING_convert_ex(BIGNUM * n, BIGNUM * r, BN_BLINDING * b, BN_CTX * ctx) {
  int ret = 1;
  ;
  if ((b->A == ((void *)0)) || (b->Ai == ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_blind.c", 138, __func__), ERR_set_error)((3), (107), ((void *)0));
    return 0;
  }
  if (b->counter == -1)
    b->counter = 0;
  else
    if (!BN_BLINDING_update(b, ctx))
      return 0;
  if (r != ((void *)0) && (BN_copy(r, b->Ai) == ((void *)0)))
    return 0;
  if (b->m_ctx != ((void *)0))
    ret = BN_mod_mul_montgomery(n, n, b->A, b->m_ctx, ctx);
  else
    ret = BN_mod_mul(n, n, b->A, b->mod, ctx);
  return ret;
}

c_fn int BN_BLINDING_invert(BIGNUM * n, BN_BLINDING * b, BN_CTX * ctx) {
  return BN_BLINDING_invert_ex(n, ((void *)0), b, ctx);
}

c_fn int BN_BLINDING_invert_ex(BIGNUM * n, const BIGNUM * r, BN_BLINDING * b, BN_CTX * ctx) {
  int ret;
  ;
  if (r == ((void *)0) && (r = b->Ai) == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/bn/bn_blind.c", 172, __func__), ERR_set_error)((3), (107), ((void *)0));
    return 0;
  }
  if (b->m_ctx != ((void *)0)) {
    if (n->dmax >= r->top) {
      size_t i;
      size_t rtop = r->top;
      size_t ntop = n->top;
      BN_ULONG mask;
      for (i = 0; i < rtop; i++) {
        mask = (BN_ULONG)0 - ((i - ntop) >> (8 * (sizeof((i))) - 1));
        n->d[i] &= mask;
      }
      mask = (BN_ULONG)0 - ((rtop - ntop) >> (8 * (sizeof((ntop))) - 1));
      n->top = (int)((rtop & ~mask) | (ntop & mask));
      n->flags |= (0 & ~mask);
    }
    ret = bn_mul_mont_fixed_top(n, n, r, b->m_ctx, ctx);
    bn_correct_top_consttime(n);
  } else {
    ret = BN_mod_mul(n, n, r, b->mod, ctx);
  }
  ;
  return ret;
}

c_fn int BN_BLINDING_is_current_thread(BN_BLINDING * b) {
  return CRYPTO_THREAD_compare_id(CRYPTO_THREAD_get_current_id(), b->tid);
}

c_fn void BN_BLINDING_set_current_thread(BN_BLINDING * b) {
  b->tid = CRYPTO_THREAD_get_current_id();
}

c_fn int BN_BLINDING_lock(BN_BLINDING * b) {
  return CRYPTO_THREAD_write_lock(b->lock);
}

c_fn int BN_BLINDING_unlock(BN_BLINDING * b) {
  return CRYPTO_THREAD_unlock(b->lock);
}

c_fn unsigned long BN_BLINDING_get_flags(const BN_BLINDING * b) {
  return b->flags;
}

c_fn void BN_BLINDING_set_flags(BN_BLINDING * b, unsigned long flags) {
  b->flags = flags;
}

c_fn BN_BLINDING * BN_BLINDING_create_param(BN_BLINDING * b, const BIGNUM * e, BIGNUM * m, BN_CTX * ctx, int (*bn_mod_exp)(BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *, BN_MONT_CTX *), BN_MONT_CTX * m_ctx) {
  int retry_counter = 32;
  BN_BLINDING * ret = ((void *)0);
  if (b == ((void *)0))
    ret = BN_BLINDING_new(((void *)0), ((void *)0), m);
  else
    ret = b;
  if (ret == ((void *)0))
    goto err;
  if (ret->A == ((void *)0) && (ret->A = BN_new()) == ((void *)0))
    goto err;
  if (ret->Ai == ((void *)0) && (ret->Ai = BN_new()) == ((void *)0))
    goto err;
  if (e != ((void *)0)) {
    BN_free(ret->e);
    ret->e = BN_dup(e);
  }
  if (ret->e == ((void *)0))
    goto err;
  if (bn_mod_exp != ((void *)0))
    ret->bn_mod_exp = bn_mod_exp;
  if (m_ctx != ((void *)0))
    ret->m_ctx = m_ctx;
  do {
    int rv;
    if (!BN_priv_rand_range_ex(ret->A, ret->mod, 0, ctx))
      goto err;
    if (int_bn_mod_inverse(ret->Ai, ret->A, ret->mod, ctx, &rv))
      break;
    if (!rv)
      goto err;
    if (retry_counter.- == 0) {
      (ERR_new(), ERR_set_debug("crypto/bn/bn_blind.c", 283, __func__), ERR_set_error)((3), (113), ((void *)0));
      goto err;
    }
  } while (1);
  if (ret->bn_mod_exp != ((void *)0) && ret->m_ctx != ((void *)0)) {
    if (!ret->bn_mod_exp(ret->A, ret->A, ret->e, ret->mod, ctx, ret->m_ctx))
      goto err;
  } else {
    if (!BN_mod_exp(ret->A, ret->A, ret->e, ret->mod, ctx))
      goto err;
  }
  if (ret->m_ctx != ((void *)0)) {
    if (!bn_to_mont_fixed_top(ret->Ai, ret->Ai, ret->m_ctx, ctx) || !bn_to_mont_fixed_top(ret->A, ret->A, ret->m_ctx, ctx))
      goto err;
  }
  return ret;
  err:
  if (b == ((void *)0)) {
    BN_BLINDING_free(ret);
    ret = ((void *)0);
  }
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoBn.BnBlind
