import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDsa.DsaOssl

open C99

c_tu_begin sourceTU "crypto/dsa/dsa_ossl.c"


c_typedef unsigned long size_t;

c_typedef int __int32_t;

c_typedef __int32_t int32_t;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct bn_mont_ctx_st;

c_typedef struct bn_mont_ctx_st BN_MONT_CTX;

c_fwd struct bn_gencb_st;

c_typedef struct bn_gencb_st BN_GENCB;

c_fwd struct dsa_st;

c_typedef struct dsa_st DSA;

c_fwd struct dsa_method;

c_typedef struct dsa_method DSA_METHOD;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_typedef unsigned long BN_ULONG;

c_proto void BN_set_flags(BIGNUM * b, int n);

c_proto int BN_is_zero(const BIGNUM * a);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_priv_rand_ex(BIGNUM * rnd, int bits, int top, int bottom, unsigned int strength, BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto void BN_clear_free(BIGNUM * a);

c_proto BIGNUM * BN_bin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto int BN_sub(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_add(BIGNUM * r, const BIGNUM * a, const BIGNUM * b);

c_proto int BN_is_negative(const BIGNUM * b);

c_proto int BN_div(BIGNUM * dv, BIGNUM * rem, const BIGNUM * m, const BIGNUM * d, BN_CTX * ctx);

c_proto int BN_mod_add_quick(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m);

c_proto int BN_mod_mul(BIGNUM * r, const BIGNUM * a, const BIGNUM * b, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_set_word(BIGNUM * a, BN_ULONG w);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_is_bit_set(const BIGNUM * a, int n);

c_proto int BN_mod_exp_mont(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx, BN_MONT_CTX * m_ctx);

c_proto int BN_mod_exp2_mont(BIGNUM * r, const BIGNUM * a1, const BIGNUM * p1, const BIGNUM * a2, const BIGNUM * p2, const BIGNUM * m, BN_CTX * ctx, BN_MONT_CTX * m_ctx);

c_proto int BN_ucmp(const BIGNUM * a, const BIGNUM * b);

c_proto BIGNUM * BN_mod_inverse(BIGNUM * ret, const BIGNUM * a, const BIGNUM * n, BN_CTX * ctx);

c_proto void BN_consttime_swap(BN_ULONG swap, BIGNUM * a, BIGNUM * b, int nwords);

c_proto void BN_MONT_CTX_free(BN_MONT_CTX * mont);

c_proto BN_MONT_CTX * BN_MONT_CTX_set_locked(BN_MONT_CTX * * pmont, CRYPTO_RWLOCK * lock, const BIGNUM * mod, BN_CTX * ctx);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto BIGNUM * bn_wexpand(BIGNUM * a, int words);

c_proto int bn_get_top(const BIGNUM * a);

c_proto int ossl_bn_is_word_fixed_top(const BIGNUM * a, const BN_ULONG w);

c_proto int ossl_bn_priv_rand_range_fixed_top(BIGNUM * r, const BIGNUM * range, unsigned int strength, BN_CTX * ctx);

c_proto int ossl_bn_gen_dsa_nonce_fixed_top(BIGNUM * out, const BIGNUM * range, const BIGNUM * priv, const unsigned char * message, size_t message_len, BN_CTX * ctx);

c_fwd struct DSA_SIG_st;

c_typedef struct DSA_SIG_st DSA_SIG;

c_proto DSA_SIG * DSA_SIG_new(void);

c_proto void DSA_SIG_free(DSA_SIG * a);

c_proto void DSA_SIG_get0(const DSA_SIG * sig, const BIGNUM * * pr, const BIGNUM * * ps);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct ffc_params_st {
  BIGNUM * p;
  BIGNUM * q;
  BIGNUM * g;
  BIGNUM * j;
  unsigned char * seed;
  size_t seedlen;
  int pcounter;
  int nid;
  int gindex;
  int h;
  unsigned int flags;
  const char * mdname;
  const char * mdprops;
  int keylength;
};

c_typedef struct ffc_params_st FFC_PARAMS;

c_struct dsa_st {
  int pad;
  int32_t version;
  FFC_PARAMS params;
  BIGNUM * pub_key;
  BIGNUM * priv_key;
  int flags;
  BN_MONT_CTX * method_mont_p;
  CRYPTO_REF_COUNT references;
  CRYPTO_EX_DATA ex_data;
  const DSA_METHOD * meth;
  CRYPTO_RWLOCK * lock;
  OSSL_LIB_CTX * libctx;
  size_t dirty_cnt;
};

c_struct DSA_SIG_st {
  BIGNUM * r;
  BIGNUM * s;
};

c_struct dsa_method {
  char * name;
  DSA_SIG * (*dsa_do_sign)(const unsigned char *, int, DSA *);
  int (*dsa_sign_setup)(DSA *, BN_CTX *, BIGNUM * *, BIGNUM * *);
  int (*dsa_do_verify)(const unsigned char *, int, DSA_SIG *, DSA *);
  int (*dsa_mod_exp)(DSA *, BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *, BN_MONT_CTX *);
  int (*bn_mod_exp)(DSA *, BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *, BN_MONT_CTX *);
  int (*init)(DSA *);
  int (*finish)(DSA *);
  int flags;
  void * app_data;
  int (*dsa_paramgen)(DSA *, int, const unsigned char *, int, int *, unsigned long *, BN_GENCB *);
  int (*dsa_keygen)(DSA *);
};

c_proto DSA_SIG * ossl_dsa_do_sign_int(const unsigned char * dgst, int dlen, DSA * dsa, unsigned int nonce_type, const char * digestname, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int ossl_gen_deterministic_nonce_rfc6979(BIGNUM * out, const BIGNUM * q, const BIGNUM * priv, const unsigned char * message, size_t message_len, const char * digestname, OSSL_LIB_CTX * libctx, const char * propq);

c_proto static DSA_SIG * dsa_do_sign(const unsigned char * dgst, int dlen, DSA * dsa);

c_proto static int dsa_sign_setup_no_digest(DSA * dsa, BN_CTX * ctx_in, BIGNUM * * kinvp, BIGNUM * * rp);

c_proto static int dsa_sign_setup(DSA * dsa, BN_CTX * ctx_in, BIGNUM * * kinvp, BIGNUM * * rp, const unsigned char * dgst, int dlen, unsigned int nonce_type, const char * digestname, OSSL_LIB_CTX * libctx, const char * propq);

c_proto static int dsa_do_verify(const unsigned char * dgst, int dgst_len, DSA_SIG * sig, DSA * dsa);

c_proto static int dsa_init(DSA * dsa);

c_proto static int dsa_finish(DSA * dsa);

c_proto static BIGNUM * dsa_mod_inverse_fermat(const BIGNUM * k, const BIGNUM * q, BN_CTX * ctx);

c_global static const DSA_METHOD openssl_dsa_meth = {
  "OpenSSL DSA method", dsa_do_sign, dsa_sign_setup_no_digest, dsa_do_verify, ((void *)0), ((void *)0), dsa_init, dsa_finish,
  1024, ((void *)0), ((void *)0), ((void *)0)
};

c_global static const DSA_METHOD * default_DSA_method = &openssl_dsa_meth;

c_fn void DSA_set_default_method(const DSA_METHOD * meth) {
  default_DSA_method = meth;
}

c_fn const DSA_METHOD * DSA_get_default_method(void) {
  return default_DSA_method;
}

c_fn const DSA_METHOD * DSA_OpenSSL(void) {
  return &openssl_dsa_meth;
}

c_fn DSA_SIG * ossl_dsa_do_sign_int(const unsigned char * dgst, int dlen, DSA * dsa, unsigned int nonce_type, const char * digestname, OSSL_LIB_CTX * libctx, const char * propq) {
  BIGNUM * kinv = ((void *)0);
  BIGNUM * m;
  BIGNUM * blind;
  BIGNUM * blindm;
  BIGNUM * tmp;
  BN_CTX * ctx = ((void *)0);
  int reason = (3 | (2 << 18L));
  DSA_SIG * ret = ((void *)0);
  int rv = 0;
  int retries = 0;
  if (dsa->params.p == ((void *)0) || dsa->params.q == ((void *)0) || dsa->params.g == ((void *)0)) {
    reason = 101;
    goto err;
  }
  if (dsa->priv_key == ((void *)0)) {
    reason = 111;
    goto err;
  }
  ret = DSA_SIG_new();
  if (ret == ((void *)0))
    goto err;
  ret->r = BN_new();
  ret->s = BN_new();
  if (ret->r == ((void *)0) || ret->s == ((void *)0))
    goto err;
  ctx = BN_CTX_new_ex(dsa->libctx);
  if (ctx == ((void *)0))
    goto err;
  m = BN_CTX_get(ctx);
  blind = BN_CTX_get(ctx);
  blindm = BN_CTX_get(ctx);
  tmp = BN_CTX_get(ctx);
  if (tmp == ((void *)0))
    goto err;
  redo:
  if (!dsa_sign_setup(dsa, ctx, &kinv, &ret->r, dgst, dlen, nonce_type, digestname, libctx, propq))
    goto err;
  if (dlen > ((BN_num_bits(dsa->params.q) + 7) / 8))
    dlen = ((BN_num_bits(dsa->params.q) + 7) / 8);
  if (BN_bin2bn(dgst, dlen, m) == ((void *)0))
    goto err;
  do {
    if (!BN_priv_rand_ex(blind, BN_num_bits(dsa->params.q) - 1, -1, 0, 0, ctx))
      goto err;
  } while (BN_is_zero(blind));
  BN_set_flags(blind, 4);
  BN_set_flags(blindm, 4);
  BN_set_flags(tmp, 4);
  if (!BN_mod_mul(tmp, blind, dsa->priv_key, dsa->params.q, ctx))
    goto err;
  if (!BN_mod_mul(tmp, tmp, ret->r, dsa->params.q, ctx))
    goto err;
  if (!BN_mod_mul(blindm, blind, m, dsa->params.q, ctx))
    goto err;
  if (!BN_mod_add_quick(ret->s, tmp, blindm, dsa->params.q))
    goto err;
  if (!BN_mod_mul(ret->s, ret->s, kinv, dsa->params.q, ctx))
    goto err;
  if (BN_mod_inverse(blind, blind, dsa->params.q, ctx) == ((void *)0))
    goto err;
  if (!BN_mod_mul(ret->s, ret->s, blind, dsa->params.q, ctx))
    goto err;
  if (BN_is_zero(ret->r) || BN_is_zero(ret->s)) {
    if (retries++ > 8) {
      reason = 116;
      goto err;
    }
    goto redo;
  }
  rv = 1;
  err:
  if (rv == 0) {
    (ERR_new(), ERR_set_debug("crypto/dsa/dsa_ossl.c", 195, __func__), ERR_set_error)((10), (reason), ((void *)0));
    DSA_SIG_free(ret);
    ret = ((void *)0);
  }
  BN_CTX_free(ctx);
  BN_clear_free(kinv);
  return ret;
}

c_fn static DSA_SIG * dsa_do_sign(const unsigned char * dgst, int dlen, DSA * dsa) {
  return ossl_dsa_do_sign_int(dgst, dlen, dsa, 0, ((void *)0), ((void *)0), ((void *)0));
}

c_fn static int dsa_sign_setup_no_digest(DSA * dsa, BN_CTX * ctx_in, BIGNUM * * kinvp, BIGNUM * * rp) {
  return dsa_sign_setup(dsa, ctx_in, kinvp, rp, ((void *)0), 0, 0, ((void *)0), ((void *)0), ((void *)0));
}

c_fn static int dsa_sign_setup(DSA * dsa, BN_CTX * ctx_in, BIGNUM * * kinvp, BIGNUM * * rp, const unsigned char * dgst, int dlen, unsigned int nonce_type, const char * digestname, OSSL_LIB_CTX * libctx, const char * propq) {
  BN_CTX * ctx = ((void *)0);
  BIGNUM * k;
  BIGNUM * kinv = ((void *)0);
  BIGNUM * r = *rp;
  BIGNUM * l;
  int ret = 0;
  int q_bits;
  int q_words;
  if (!dsa->params.p || !dsa->params.q || !dsa->params.g) {
    (ERR_new(), ERR_set_debug("crypto/dsa/dsa_ossl.c", 230, __func__), ERR_set_error)((10), (101), ((void *)0));
    return 0;
  }
  if (BN_is_zero(dsa->params.p) || BN_is_zero(dsa->params.q) || BN_is_zero(dsa->params.g) || BN_is_negative(dsa->params.p) || BN_is_negative(dsa->params.q) || BN_is_negative(dsa->params.g)) {
    (ERR_new(), ERR_set_debug("crypto/dsa/dsa_ossl.c", 241, __func__), ERR_set_error)((10), (112), ((void *)0));
    return 0;
  }
  if (dsa->priv_key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dsa/dsa_ossl.c", 245, __func__), ERR_set_error)((10), (111), ((void *)0));
    return 0;
  }
  k = BN_new();
  l = BN_new();
  if (k == ((void *)0) || l == ((void *)0))
    goto err;
  if (ctx_in == ((void *)0)) {
    if ((ctx = BN_CTX_new_ex(((void *)0))) == ((void *)0))
      goto err;
  } else
    ctx = ctx_in;
  q_bits = BN_num_bits(dsa->params.q);
  q_words = bn_get_top(dsa->params.q);
  if (q_bits < 128 || !bn_wexpand(k, q_words + 2) || !bn_wexpand(l, q_words + 2))
    goto err;
  do {
    if (dgst != ((void *)0)) {
      if (nonce_type == 1) {
        if (!ossl_gen_deterministic_nonce_rfc6979(k, dsa->params.q, dsa->priv_key, dgst, dlen, digestname, libctx, propq))
          goto err;
      } else {
        if (!ossl_bn_gen_dsa_nonce_fixed_top(k, dsa->params.q, dsa->priv_key, dgst, dlen, ctx))
          goto err;
      }
    } else
      if (!ossl_bn_priv_rand_range_fixed_top(k, dsa->params.q, 0, ctx))
        goto err;
  } while (ossl_bn_is_word_fixed_top(k, 0));
  BN_set_flags(k, 4);
  BN_set_flags(l, 4);
  if (dsa->flags & 1) {
    if (!BN_MONT_CTX_set_locked(&dsa->method_mont_p, dsa->lock, dsa->params.p, ctx))
      goto err;
  }
  if (!BN_add(l, k, dsa->params.q) || !BN_add(k, l, dsa->params.q))
    goto err;
  BN_consttime_swap(BN_is_bit_set(l, q_bits), k, l, q_words + 2);
  if ((dsa)->meth->bn_mod_exp != ((void *)0)) {
    if (!dsa->meth->bn_mod_exp(dsa, r, dsa->params.g, k, dsa->params.p, ctx, dsa->method_mont_p))
      goto err;
  } else {
    if (!BN_mod_exp_mont(r, dsa->params.g, k, dsa->params.p, ctx, dsa->method_mont_p))
      goto err;
  }
  if (!BN_div(((void *)0), (r), (r), (dsa->params.q), (ctx)))
    goto err;
  if ((kinv = dsa_mod_inverse_fermat(k, dsa->params.q, ctx)) == ((void *)0))
    goto err;
  BN_clear_free(*kinvp);
  *kinvp = kinv;
  kinv = ((void *)0);
  ret = 1;
  err:
  if (!ret)
    (ERR_new(), ERR_set_debug("crypto/dsa/dsa_ossl.c", 347, __func__), ERR_set_error)((10), ((3 | (2 << 18L))), ((void *)0));
  if (ctx != ctx_in)
    BN_CTX_free(ctx);
  BN_clear_free(k);
  BN_clear_free(l);
  return ret;
}

c_fn static int dsa_do_verify(const unsigned char * dgst, int dgst_len, DSA_SIG * sig, DSA * dsa) {
  BN_CTX * ctx;
  BIGNUM * u1;
  BIGNUM * u2;
  BIGNUM * t1;
  BN_MONT_CTX * mont = ((void *)0);
  const BIGNUM * r;
  const BIGNUM * s;
  int ret = -1;
  int i;
  if (dsa->params.p == ((void *)0) || dsa->params.q == ((void *)0) || dsa->params.g == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dsa/dsa_ossl.c", 367, __func__), ERR_set_error)((10), (101), ((void *)0));
    return -1;
  }
  i = BN_num_bits(dsa->params.q);
  if (i != 160 && i != 224 && i != 256) {
    (ERR_new(), ERR_set_debug("crypto/dsa/dsa_ossl.c", 374, __func__), ERR_set_error)((10), (102), ((void *)0));
    return -1;
  }
  if (BN_num_bits(dsa->params.p) > 10000) {
    (ERR_new(), ERR_set_debug("crypto/dsa/dsa_ossl.c", 379, __func__), ERR_set_error)((10), (103), ((void *)0));
    return -1;
  }
  u1 = BN_new();
  u2 = BN_new();
  t1 = BN_new();
  ctx = BN_CTX_new_ex(((void *)0));
  if (u1 == ((void *)0) || u2 == ((void *)0) || t1 == ((void *)0) || ctx == ((void *)0))
    goto err;
  DSA_SIG_get0(sig, &r, &s);
  if (BN_is_zero(r) || BN_is_negative(r) || BN_ucmp(r, dsa->params.q) >= 0) {
    ret = 0;
    goto err;
  }
  if (BN_is_zero(s) || BN_is_negative(s) || BN_ucmp(s, dsa->params.q) >= 0) {
    ret = 0;
    goto err;
  }
  if ((BN_mod_inverse(u2, s, dsa->params.q, ctx)) == ((void *)0))
    goto err;
  if (dgst_len > (i >> 3))
    dgst_len = (i >> 3);
  if (BN_bin2bn(dgst, dgst_len, u1) == ((void *)0))
    goto err;
  if (!BN_mod_mul(u1, u1, u2, dsa->params.q, ctx))
    goto err;
  if (!BN_mod_mul(u2, r, u2, dsa->params.q, ctx))
    goto err;
  if (dsa->flags & 1) {
    mont = BN_MONT_CTX_set_locked(&dsa->method_mont_p, dsa->lock, dsa->params.p, ctx);
    if (!mont)
      goto err;
  }
  if (dsa->meth->dsa_mod_exp != ((void *)0)) {
    if (!dsa->meth->dsa_mod_exp(dsa, t1, dsa->params.g, u1, dsa->pub_key, u2, dsa->params.p, ctx, mont))
      goto err;
  } else {
    if (!BN_mod_exp2_mont(t1, dsa->params.g, u1, dsa->pub_key, u2, dsa->params.p, ctx, mont))
      goto err;
  }
  if (!BN_div(((void *)0), (u1), (t1), (dsa->params.q), (ctx)))
    goto err;
  ret = (BN_ucmp(u1, r) == 0);
  err:
  if (ret < 0)
    (ERR_new(), ERR_set_debug("crypto/dsa/dsa_ossl.c", 453, __func__), ERR_set_error)((10), ((3 | (2 << 18L))), ((void *)0));
  BN_CTX_free(ctx);
  BN_free(u1);
  BN_free(u2);
  BN_free(t1);
  return ret;
}

c_fn static int dsa_init(DSA * dsa) {
  dsa->flags |= 1;
  dsa->dirty_cnt++;
  return 1;
}

c_fn static int dsa_finish(DSA * dsa) {
  BN_MONT_CTX_free(dsa->method_mont_p);
  dsa->method_mont_p = ((void *)0);
  return 1;
}

c_fn static BIGNUM * dsa_mod_inverse_fermat(const BIGNUM * k, const BIGNUM * q, BN_CTX * ctx) {
  BIGNUM * res = ((void *)0);
  BIGNUM * r;
  BIGNUM * e;
  if ((r = BN_new()) == ((void *)0))
    return ((void *)0);
  BN_CTX_start(ctx);
  if ((e = BN_CTX_get(ctx)) != ((void *)0) && BN_set_word(r, 2) && BN_sub(e, q, r) && BN_mod_exp_mont(r, k, e, q, ctx, ((void *)0)))
    res = r;
  else
    BN_free(r);
  BN_CTX_end(ctx);
  return res;
}

c_tu_end sourceTU

end OpenSSL.CryptoDsa.DsaOssl
