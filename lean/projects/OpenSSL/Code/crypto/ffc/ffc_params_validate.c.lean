import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoFfc.FfcParamsValidate

open C99

c_tu_begin sourceTU "crypto/ffc/ffc_params_validate.c"


c_typedef unsigned long size_t;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

c_fwd struct bignum_ctx;

c_typedef struct bignum_ctx BN_CTX;

c_fwd struct bn_mont_ctx_st;

c_typedef struct bn_mont_ctx_st BN_MONT_CTX;

c_fwd struct bn_gencb_st;

c_typedef struct bn_gencb_st BN_GENCB;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto const BIGNUM * BN_value_one(void);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto int BN_mod_exp_mont(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx, BN_MONT_CTX * m_ctx);

c_proto int BN_check_prime(const BIGNUM * p, BN_CTX * ctx, BN_GENCB * cb);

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

c_proto void ossl_ffc_params_cleanup(FFC_PARAMS * params);

c_proto int ossl_ffc_params_copy(FFC_PARAMS * dst, const FFC_PARAMS * src);

c_proto int ossl_ffc_params_FIPS186_4_gen_verify(OSSL_LIB_CTX * libctx, FFC_PARAMS * params, int mode, int type, size_t L, size_t N, int * res, BN_GENCB * cb);

c_proto int ossl_ffc_params_FIPS186_2_gen_verify(OSSL_LIB_CTX * libctx, FFC_PARAMS * params, int mode, int type, size_t L, size_t N, int * res, BN_GENCB * cb);

c_proto int ossl_ffc_params_simple_validate(OSSL_LIB_CTX * libctx, const FFC_PARAMS * params, int paramstype, int * res);

c_proto int ossl_ffc_params_FIPS186_4_validate(OSSL_LIB_CTX * libctx, const FFC_PARAMS * params, int type, int * res, BN_GENCB * cb);

c_proto int ossl_ffc_params_FIPS186_2_validate(OSSL_LIB_CTX * libctx, const FFC_PARAMS * params, int type, int * res, BN_GENCB * cb);

c_fn int ossl_ffc_params_validate_unverifiable_g(BN_CTX * ctx, BN_MONT_CTX * mont, const BIGNUM * p, const BIGNUM * q, const BIGNUM * g, BIGNUM * tmp, int * ret) {
  if (BN_cmp(g, BN_value_one()) <= 0 || BN_cmp(g, p) >= 0) {
    *ret |= 8;
    return 0;
  }
  if (!BN_mod_exp_mont(tmp, g, q, p, ctx, mont))
    return 0;
  if (BN_cmp(tmp, BN_value_one()) != 0) {
    *ret |= 8;
    return 0;
  }
  return 1;
}

c_fn int ossl_ffc_params_FIPS186_4_validate(OSSL_LIB_CTX * libctx, const FFC_PARAMS * params, int type, int * res, BN_GENCB * cb) {
  size_t L;
  size_t N;
  if (params == ((void *)0) || params->p == ((void *)0) || params->q == ((void *)0))
    return 0;
  L = BN_num_bits(params->p);
  N = BN_num_bits(params->q);
  return ossl_ffc_params_FIPS186_4_gen_verify(libctx, (FFC_PARAMS *)params, 0, type, L, N, res, cb);
}

c_fn int ossl_ffc_params_FIPS186_2_validate(OSSL_LIB_CTX * libctx, const FFC_PARAMS * params, int type, int * res, BN_GENCB * cb) {
  size_t L;
  size_t N;
  if (params == ((void *)0) || params->p == ((void *)0) || params->q == ((void *)0)) {
    *res = 2048;
    return 0;
  }
  L = BN_num_bits(params->p);
  N = BN_num_bits(params->q);
  return ossl_ffc_params_FIPS186_2_gen_verify(libctx, (FFC_PARAMS *)params, 0, type, L, N, res, cb);
}

c_fn int ossl_ffc_params_simple_validate(OSSL_LIB_CTX * libctx, const FFC_PARAMS * params, int paramstype, int * res) {
  int ret;
  int tmpres = 0;
  FFC_PARAMS tmpparams = { 0 };
  if (params == ((void *)0))
    return 0;
  if (res == ((void *)0))
    res = &tmpres;
  if (!ossl_ffc_params_copy(&tmpparams, params))
    return 0;
  tmpparams.flags = 2;
  tmpparams.gindex = -1;
  if (params->flags & 4)
    ret = ossl_ffc_params_FIPS186_2_validate(libctx, &tmpparams, paramstype, res, ((void *)0));
  else
    ret = ossl_ffc_params_FIPS186_4_validate(libctx, &tmpparams, paramstype, res, ((void *)0));
  if (ret == 0 && (*res & 8) != 0) {
    (ERR_new(), ERR_set_debug("crypto/ffc/ffc_params_validate.c", 125, __func__), ERR_set_error)((5), (120), ((void *)0));
  }
  ossl_ffc_params_cleanup(&tmpparams);
  return ret != 0;
}

c_fn int ossl_ffc_params_full_validate(OSSL_LIB_CTX * libctx, const FFC_PARAMS * params, int paramstype, int * res) {
  int tmpres = 0;
  if (params == ((void *)0))
    return 0;
  if (res == ((void *)0))
    res = &tmpres;
  if (params->seed != ((void *)0)) {
    if (params->flags & 4)
      return ossl_ffc_params_FIPS186_2_validate(libctx, params, paramstype, res, ((void *)0));
    else
      return ossl_ffc_params_FIPS186_4_validate(libctx, params, paramstype, res, ((void *)0));
  } else {
    int ret = 0;
    ret = ossl_ffc_params_simple_validate(libctx, params, paramstype, res);
    if (ret) {
      BN_CTX * ctx;
      if ((ctx = BN_CTX_new_ex(libctx)) == ((void *)0))
        return 0;
      if (BN_check_prime(params->q, ctx, ((void *)0)) != 1) {
        (ERR_new(), ERR_set_debug("crypto/ffc/ffc_params_validate.c", 172, __func__), ERR_set_error)((10), (113), ((void *)0));
        ret = 0;
      }
      if (ret && BN_check_prime(params->p, ctx, ((void *)0)) != 1) {
        (ERR_new(), ERR_set_debug("crypto/ffc/ffc_params_validate.c", 178, __func__), ERR_set_error)((10), (115), ((void *)0));
        ret = 0;
      }
      BN_CTX_free(ctx);
    }
    return ret;
  }
}

c_tu_end sourceTU

end OpenSSL.CryptoFfc.FfcParamsValidate
