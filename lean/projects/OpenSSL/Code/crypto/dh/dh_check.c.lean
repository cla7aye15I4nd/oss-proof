import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDh.DhCheck

open C99

c_tu_begin sourceTU "crypto/dh/dh_check.c"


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

c_fwd struct dh_st;

c_typedef struct dh_st DH;

c_fwd struct dh_method;

c_typedef struct dh_method DH_METHOD;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_self_test_st;

c_typedef struct ossl_self_test_st OSSL_SELF_TEST;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_typedef unsigned long BN_ULONG;

c_proto int BN_is_zero(const BIGNUM * a);

c_proto int BN_is_one(const BIGNUM * a);

c_proto int BN_is_odd(const BIGNUM * a);

c_proto const BIGNUM * BN_value_one(void);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_proto int BN_is_negative(const BIGNUM * b);

c_proto int BN_div(BIGNUM * dv, BIGNUM * rem, const BIGNUM * m, const BIGNUM * d, BN_CTX * ctx);

c_proto int BN_sub_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_lshift(BIGNUM * r, const BIGNUM * a, int n);

c_proto int BN_mod_exp(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx);

c_proto int BN_rshift1(BIGNUM * r, const BIGNUM * a);

c_proto int BN_ucmp(const BIGNUM * a, const BIGNUM * b);

c_proto int BN_check_prime(const BIGNUM * p, BN_CTX * ctx, BN_GENCB * cb);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void OSSL_SELF_TEST_get_callback(OSSL_LIB_CTX * libctx, OSSL_CALLBACK * * cb, void * * cbarg);

c_proto OSSL_SELF_TEST * OSSL_SELF_TEST_new(OSSL_CALLBACK * cb, void * cbarg);

c_proto void OSSL_SELF_TEST_free(OSSL_SELF_TEST * st);

c_proto void OSSL_SELF_TEST_onbegin(OSSL_SELF_TEST * st, const char * type, const char * desc);

c_proto void OSSL_SELF_TEST_onend(OSSL_SELF_TEST * st, int ret);

c_proto extern int DH_check_params(const DH * dh, int * ret);

c_proto extern int DH_check(const DH * dh, int * codes);

c_proto extern int DH_check_pub_key(const DH * dh, const BIGNUM * pub_key, int * codes);

c_proto extern int DH_get_nid(const DH * dh);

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

c_proto int ossl_ffc_validate_public_key(const FFC_PARAMS * params, const BIGNUM * pub_key, int * ret);

c_proto int ossl_ffc_validate_public_key_partial(const FFC_PARAMS * params, const BIGNUM * pub_key, int * ret);

c_proto int ossl_ffc_validate_private_key(const BIGNUM * upper, const BIGNUM * priv_key, int * ret);

c_struct dh_st {
  int pad;
  int version;
  FFC_PARAMS params;
  int32_t length;
  BIGNUM * pub_key;
  BIGNUM * priv_key;
  int flags;
  BN_MONT_CTX * method_mont_p;
  CRYPTO_REF_COUNT references;
  CRYPTO_EX_DATA ex_data;
  OSSL_LIB_CTX * libctx;
  const DH_METHOD * meth;
  CRYPTO_RWLOCK * lock;
  size_t dirty_cnt;
};

c_struct dh_method {
  char * name;
  int (*generate_key)(DH *);
  int (*compute_key)(unsigned char *, const BIGNUM *, DH *);
  int (*bn_mod_exp)(const DH *, BIGNUM *, const BIGNUM *, const BIGNUM *, const BIGNUM *, BN_CTX *, BN_MONT_CTX *);
  int (*init)(DH *);
  int (*finish)(DH *);
  int flags;
  char * app_data;
  int (*generate_params)(DH *, int, int, BN_GENCB *);
};

c_proto int ossl_dh_generate_public_key(BN_CTX * ctx, const DH * dh, const BIGNUM * priv_key, BIGNUM * pub_key);

c_fn int DH_check_params_ex(const DH * dh) {
  int errflags = 0;
  if (!DH_check_params(dh, &errflags))
    return 0;
  if ((errflags & 1) != 0)
    (ERR_new(), ERR_set_debug("crypto/dh/dh_check.c", 37, __func__), ERR_set_error)((5), (117), ((void *)0));
  if ((errflags & 8) != 0)
    (ERR_new(), ERR_set_debug("crypto/dh/dh_check.c", 39, __func__), ERR_set_error)((5), (120), ((void *)0));
  if ((errflags & 128) != 0)
    (ERR_new(), ERR_set_debug("crypto/dh/dh_check.c", 41, __func__), ERR_set_error)((5), (126), ((void *)0));
  if ((errflags & 256) != 0)
    (ERR_new(), ERR_set_debug("crypto/dh/dh_check.c", 43, __func__), ERR_set_error)((5), (103), ((void *)0));
  return errflags == 0;
}

c_fn int DH_check_params(const DH * dh, int * ret) {
  int ok = 0;
  BIGNUM * tmp = ((void *)0);
  BN_CTX * ctx = ((void *)0);
  *ret = 0;
  if (dh->params.p == ((void *)0) || dh->params.g == ((void *)0)) {
    *ret = 8 | 1;
    return 1;
  }
  ctx = BN_CTX_new_ex(dh->libctx);
  if (ctx == ((void *)0))
    goto err;
  BN_CTX_start(ctx);
  tmp = BN_CTX_get(ctx);
  if (tmp == ((void *)0))
    goto err;
  if (!BN_is_odd(dh->params.p))
    *ret |= 1;
  if (BN_is_negative(dh->params.g) || BN_is_zero(dh->params.g) || BN_is_one(dh->params.g))
    *ret |= 8;
  if (BN_copy(tmp, dh->params.p) == ((void *)0) || !BN_sub_word(tmp, 1))
    goto err;
  if (BN_cmp(dh->params.g, tmp) >= 0)
    *ret |= 8;
  if (BN_num_bits(dh->params.p) < 512)
    *ret |= 128;
  if (BN_num_bits(dh->params.p) > 10000)
    *ret |= 256;
  ok = 1;
  err:
  BN_CTX_end(ctx);
  BN_CTX_free(ctx);
  return ok;
}

c_fn int DH_check_ex(const DH * dh) {
  int errflags = 0;
  if (!DH_check(dh, &errflags))
    return 0;
  if ((errflags & 8) != 0)
    (ERR_new(), ERR_set_debug("crypto/dh/dh_check.c", 128, __func__), ERR_set_error)((5), (120), ((void *)0));
  if ((errflags & 16) != 0)
    (ERR_new(), ERR_set_debug("crypto/dh/dh_check.c", 130, __func__), ERR_set_error)((5), (119), ((void *)0));
  if ((errflags & 32) != 0)
    (ERR_new(), ERR_set_debug("crypto/dh/dh_check.c", 132, __func__), ERR_set_error)((5), (116), ((void *)0));
  if ((errflags & 64) != 0)
    (ERR_new(), ERR_set_debug("crypto/dh/dh_check.c", 134, __func__), ERR_set_error)((5), (115), ((void *)0));
  if ((errflags & 4) != 0)
    (ERR_new(), ERR_set_debug("crypto/dh/dh_check.c", 136, __func__), ERR_set_error)((5), (121), ((void *)0));
  if ((errflags & 1) != 0)
    (ERR_new(), ERR_set_debug("crypto/dh/dh_check.c", 138, __func__), ERR_set_error)((5), (117), ((void *)0));
  if ((errflags & 2) != 0)
    (ERR_new(), ERR_set_debug("crypto/dh/dh_check.c", 140, __func__), ERR_set_error)((5), (118), ((void *)0));
  if ((errflags & 128) != 0)
    (ERR_new(), ERR_set_debug("crypto/dh/dh_check.c", 142, __func__), ERR_set_error)((5), (126), ((void *)0));
  if ((errflags & 256) != 0)
    (ERR_new(), ERR_set_debug("crypto/dh/dh_check.c", 144, __func__), ERR_set_error)((5), (103), ((void *)0));
  return errflags == 0;
}

c_fn int DH_check(const DH * dh, int * ret) {
  int ok = 0;
  int r;
  int q_good = 0;
  BN_CTX * ctx = ((void *)0);
  BIGNUM * t1 = ((void *)0);
  BIGNUM * t2 = ((void *)0);
  int nid = DH_get_nid((DH *)dh);
  *ret = 0;
  if (dh->params.p == ((void *)0) || dh->params.g == ((void *)0)) {
    *ret = 8 | 1;
    return 1;
  }
  if (nid != 0)
    return 1;
  if (BN_num_bits(dh->params.p) > 32768) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_check.c", 171, __func__), ERR_set_error)((5), (103), ((void *)0));
    *ret = 256 | 1;
    return 0;
  }
  if (!DH_check_params(dh, ret))
    return 0;
  ctx = BN_CTX_new_ex(dh->libctx);
  if (ctx == ((void *)0))
    goto err;
  BN_CTX_start(ctx);
  t1 = BN_CTX_get(ctx);
  t2 = BN_CTX_get(ctx);
  if (t2 == ((void *)0))
    goto err;
  if (dh->params.q != ((void *)0)) {
    if (BN_ucmp(dh->params.p, dh->params.q) > 0)
      q_good = 1;
    else
      *ret |= 32;
  }
  if (q_good) {
    if (BN_cmp(dh->params.g, BN_value_one()) <= 0)
      *ret |= 8;
    else
      if (BN_cmp(dh->params.g, dh->params.p) >= 0)
        *ret |= 8;
      else {
        if (!BN_mod_exp(t1, dh->params.g, dh->params.q, dh->params.p, ctx))
          goto err;
        if (!BN_is_one(t1))
          *ret |= 8;
      }
    r = BN_check_prime(dh->params.q, ctx, ((void *)0));
    if (r < 0)
      goto err;
    if (!r)
      *ret |= 16;
    if (!BN_div(t1, t2, dh->params.p, dh->params.q, ctx))
      goto err;
    if (!BN_is_one(t2))
      *ret |= 32;
    if (dh->params.j != ((void *)0) && BN_cmp(dh->params.j, t1))
      *ret |= 64;
  }
  r = BN_check_prime(dh->params.p, ctx, ((void *)0));
  if (r < 0)
    goto err;
  if (!r)
    *ret |= 1;
  else
    if (dh->params.q == ((void *)0)) {
      if (!BN_rshift1(t1, dh->params.p))
        goto err;
      r = BN_check_prime(t1, ctx, ((void *)0));
      if (r < 0)
        goto err;
      if (!r)
        *ret |= 2;
    }
  ok = 1;
  err:
  BN_CTX_end(ctx);
  BN_CTX_free(ctx);
  return ok;
}

c_fn int DH_check_pub_key_ex(const DH * dh, const BIGNUM * pub_key) {
  int errflags = 0;
  if (!DH_check_pub_key(dh, pub_key, &errflags))
    return 0;
  if ((errflags & 1) != 0)
    (ERR_new(), ERR_set_debug("crypto/dh/dh_check.c", 252, __func__), ERR_set_error)((5), (124), ((void *)0));
  if ((errflags & 2) != 0)
    (ERR_new(), ERR_set_debug("crypto/dh/dh_check.c", 254, __func__), ERR_set_error)((5), (123), ((void *)0));
  if ((errflags & 4) != 0)
    (ERR_new(), ERR_set_debug("crypto/dh/dh_check.c", 256, __func__), ERR_set_error)((5), (122), ((void *)0));
  return errflags == 0;
}

c_fn int DH_check_pub_key(const DH * dh, const BIGNUM * pub_key, int * ret) {
  *ret = 0;
  if (dh->params.p == ((void *)0)) {
    *ret = 4;
    return 1;
  }
  if (BN_num_bits(dh->params.p) > 32768) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_check.c", 277, __func__), ERR_set_error)((5), (103), ((void *)0));
    *ret = 256 | 4;
    return 0;
  }
  if (dh->params.q != ((void *)0) && BN_ucmp(dh->params.p, dh->params.q) < 0) {
    *ret |= 32 | 4;
    return 1;
  }
  return ossl_ffc_validate_public_key(&dh->params, pub_key, ret);
}

c_fn int ossl_dh_check_pub_key_partial(const DH * dh, const BIGNUM * pub_key, int * ret) {
  return ossl_ffc_validate_public_key_partial(&dh->params, pub_key, ret) && *ret == 0;
}

c_fn int ossl_dh_check_priv_key(const DH * dh, const BIGNUM * priv_key, int * ret) {
  int ok = 0;
  BIGNUM * two_powN = ((void *)0);
  BIGNUM * upper;
  *ret = 0;
  two_powN = BN_new();
  if (two_powN == ((void *)0))
    return 0;
  if (dh->params.q != ((void *)0)) {
    upper = dh->params.q;
  } else
    if (dh->params.p != ((void *)0)) {
      int length = dh->length;
      if (length == 0) {
        length = BN_num_bits(dh->params.p) - 1;
        if (BN_num_bits(priv_key) <= length && BN_num_bits(priv_key) > 1)
          ok = 1;
      } else
        if (BN_num_bits(priv_key) == length) {
          ok = 1;
        }
      goto end;
    } else {
      goto end;
    }
  if (DH_get_nid((DH *)dh) != 0 && dh->length != 0) {
    if (!BN_lshift(two_powN, BN_value_one(), dh->length))
      goto end;
    if (BN_cmp(two_powN, dh->params.q) < 0)
      upper = two_powN;
  }
  if (!ossl_ffc_validate_private_key(upper, priv_key, ret))
    goto end;
  ok = 1;
  end:
  BN_free(two_powN);
  return ok;
}

c_fn int ossl_dh_check_pairwise(const DH * dh, int return_on_null_numbers) {
  int ret = 0;
  BN_CTX * ctx = ((void *)0);
  BIGNUM * pub_key = ((void *)0);
  OSSL_SELF_TEST * st = ((void *)0);
  OSSL_CALLBACK * stcb = ((void *)0);
  void * stcbarg = ((void *)0);
  if (dh->params.p == ((void *)0) || dh->params.g == ((void *)0) || dh->priv_key == ((void *)0) || dh->pub_key == ((void *)0))
    return return_on_null_numbers;
  OSSL_SELF_TEST_get_callback(dh->libctx, &stcb, &stcbarg);
  st = OSSL_SELF_TEST_new(stcb, stcbarg);
  if (st == ((void *)0))
    goto err;
  OSSL_SELF_TEST_onbegin(st, "Conditional_PCT", "DH");
  ctx = BN_CTX_new_ex(dh->libctx);
  if (ctx == ((void *)0))
    goto err;
  pub_key = BN_new();
  if (pub_key == ((void *)0))
    goto err;
  if (!ossl_dh_generate_public_key(ctx, dh, dh->priv_key, pub_key))
    goto err;
  ret = BN_cmp(pub_key, dh->pub_key) == 0;
  err:
  BN_free(pub_key);
  BN_CTX_free(ctx);
  OSSL_SELF_TEST_onend(st, ret);
  OSSL_SELF_TEST_free(st);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoDh.DhCheck
