import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoFfc.FfcKeyValidate

open C99

c_tu_begin sourceTU "crypto/ffc/ffc_key_validate.c"


c_typedef unsigned long size_t;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef unsigned long BN_ULONG;

c_proto int BN_is_one(const BIGNUM * a);

c_proto const BIGNUM * BN_value_one(void);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_proto int BN_sub_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_set_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto int BN_mod_exp(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx);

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

c_proto int ossl_ffc_validate_public_key_partial(const FFC_PARAMS * params, const BIGNUM * pub_key, int * ret);

c_fn int ossl_ffc_validate_public_key_partial(const FFC_PARAMS * params, const BIGNUM * pub_key, int * ret) {
  int ok = 0;
  BIGNUM * tmp = ((void *)0);
  BN_CTX * ctx = ((void *)0);
  *ret = 0;
  if (params == ((void *)0) || pub_key == ((void *)0) || params->p == ((void *)0)) {
    *ret = 64;
    return 1;
  }
  ctx = BN_CTX_new_ex(((void *)0));
  if (ctx == ((void *)0))
    goto err;
  BN_CTX_start(ctx);
  tmp = BN_CTX_get(ctx);
  if (tmp == ((void *)0) || !BN_set_word(tmp, 1))
    goto err;
  if (BN_cmp(pub_key, tmp) <= 0)
    *ret |= 1;
  if (BN_copy(tmp, params->p) == ((void *)0) || !BN_sub_word(tmp, 1))
    goto err;
  if (BN_cmp(pub_key, tmp) >= 0)
    *ret |= 2;
  ok = 1;
  err:
  if (ctx != ((void *)0)) {
    BN_CTX_end(ctx);
    BN_CTX_free(ctx);
  }
  return ok;
}

c_fn int ossl_ffc_validate_public_key(const FFC_PARAMS * params, const BIGNUM * pub_key, int * ret) {
  int ok = 0;
  BIGNUM * tmp = ((void *)0);
  BN_CTX * ctx = ((void *)0);
  if (!ossl_ffc_validate_public_key_partial(params, pub_key, ret))
    return 0;
  if (*ret == 0 && params->q != ((void *)0)) {
    ctx = BN_CTX_new_ex(((void *)0));
    if (ctx == ((void *)0))
      goto err;
    BN_CTX_start(ctx);
    tmp = BN_CTX_get(ctx);
    if (tmp == ((void *)0) || !BN_mod_exp(tmp, pub_key, params->q, params->p, ctx))
      goto err;
    if (!BN_is_one(tmp))
      *ret |= 4;
  }
  ok = 1;
  err:
  if (ctx != ((void *)0)) {
    BN_CTX_end(ctx);
    BN_CTX_free(ctx);
  }
  return ok;
}

c_fn int ossl_ffc_validate_private_key(const BIGNUM * upper, const BIGNUM * priv, int * ret) {
  int ok = 0;
  *ret = 0;
  if (priv == ((void *)0) || upper == ((void *)0)) {
    *ret = 64;
    goto err;
  }
  if (BN_cmp(priv, BN_value_one()) < 0) {
    *ret |= 16;
    goto err;
  }
  if (BN_cmp(priv, upper) >= 0) {
    *ret |= 32;
    goto err;
  }
  ok = 1;
  err:
  return ok;
}

c_tu_end sourceTU

end OpenSSL.CryptoFfc.FfcKeyValidate
