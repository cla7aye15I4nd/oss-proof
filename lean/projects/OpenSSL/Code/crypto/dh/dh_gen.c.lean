import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDh.DhGen

open C99

c_tu_begin sourceTU "crypto/dh/dh_gen.c"


c_typedef unsigned long size_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef __int32_t int32_t;

c_typedef __uint16_t uint16_t;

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

c_typedef void CRYPTO_RWLOCK;

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_typedef unsigned long BN_ULONG;

c_proto int BN_GENCB_call(BN_GENCB * cb, int a, int b);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto BIGNUM * BN_new(void);

c_proto int BN_set_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_generate_prime_ex2(BIGNUM * ret, int bits, int safe, const BIGNUM * add, const BIGNUM * rem, BN_GENCB * cb, BN_CTX * ctx);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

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

c_proto int ossl_ffc_params_FIPS186_4_generate(OSSL_LIB_CTX * libctx, FFC_PARAMS * params, int type, size_t L, size_t N, int * res, BN_GENCB * cb);

c_proto int ossl_ffc_params_FIPS186_2_generate(OSSL_LIB_CTX * libctx, FFC_PARAMS * params, int type, size_t L, size_t N, int * res, BN_GENCB * cb);

c_proto uint16_t ossl_ifc_ffc_compute_security_bits(int n);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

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

c_proto static int dh_builtin_genparams(DH * ret, int prime_len, int generator, BN_GENCB * cb);

c_fn int ossl_dh_generate_ffc_parameters(DH * dh, int type, int pbits, int qbits, BN_GENCB * cb) {
  int ret;
  int res;
  if (type == 1)
    ret = ossl_ffc_params_FIPS186_2_generate(dh->libctx, &dh->params, 1, pbits, qbits, &res, cb);
  else
    ret = ossl_ffc_params_FIPS186_4_generate(dh->libctx, &dh->params, 1, pbits, qbits, &res, cb);
  if (ret > 0)
    dh->dirty_cnt++;
  return ret;
}

c_fn int ossl_dh_get_named_group_uid_from_size(int pbits) {
  int nid;
  switch (pbits) {
  case 2048:
    nid = 1126;
  break;
  case 3072:
    nid = 1127;
  break;
  case 4096:
    nid = 1128;
  break;
  case 6144:
    nid = 1129;
  break;
  case 8192:
    nid = 1130;
  break;
  default:
    return 0;
  }
  return nid;
}

c_fn int DH_generate_parameters_ex(DH * ret, int prime_len, int generator, BN_GENCB * cb) {
  if (ret->meth->generate_params)
    return ret->meth->generate_params(ret, prime_len, generator, cb);
  return dh_builtin_genparams(ret, prime_len, generator, cb);
}

c_fn static int dh_builtin_genparams(DH * ret, int prime_len, int generator, BN_GENCB * cb) {
  BIGNUM * t1;
  BIGNUM * t2;
  int g;
  int ok = -1;
  BN_CTX * ctx = ((void *)0);
  if (prime_len > 10000) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_gen.c", 164, __func__), ERR_set_error)((5), (103), ((void *)0));
    return 0;
  }
  if (prime_len < 512) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_gen.c", 169, __func__), ERR_set_error)((5), (126), ((void *)0));
    return 0;
  }
  ctx = BN_CTX_new_ex(ret->libctx);
  if (ctx == ((void *)0))
    goto err;
  BN_CTX_start(ctx);
  t1 = BN_CTX_get(ctx);
  t2 = BN_CTX_get(ctx);
  if (t2 == ((void *)0))
    goto err;
  if (ret->params.p == ((void *)0) && ((ret->params.p = BN_new()) == ((void *)0)))
    goto err;
  if (ret->params.g == ((void *)0) && ((ret->params.g = BN_new()) == ((void *)0)))
    goto err;
  if (generator <= 1) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_gen.c", 189, __func__), ERR_set_error)((5), (101), ((void *)0));
    goto err;
  }
  if (generator == 2) {
    if (!BN_set_word(t1, 24))
      goto err;
    if (!BN_set_word(t2, 23))
      goto err;
    g = 2;
  } else
    if (generator == 5) {
      if (!BN_set_word(t1, 60))
        goto err;
      if (!BN_set_word(t2, 59))
        goto err;
      g = 5;
    } else {
      if (!BN_set_word(t1, 12))
        goto err;
      if (!BN_set_word(t2, 11))
        goto err;
      g = generator;
    }
  if (!BN_generate_prime_ex2(ret->params.p, prime_len, 1, t1, t2, cb, ctx))
    goto err;
  if (!BN_GENCB_call(cb, 3, 0))
    goto err;
  if (!BN_set_word(ret->params.g, g))
    goto err;
  ret->length = (2 * ossl_ifc_ffc_compute_security_bits(prime_len) + 24) / 25 * 25;
  ret->dirty_cnt++;
  ok = 1;
  err:
  if (ok == -1) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_gen.c", 231, __func__), ERR_set_error)((5), ((3 | (2 << 18L))), ((void *)0));
    ok = 0;
  }
  BN_CTX_end(ctx);
  BN_CTX_free(ctx);
  return ok;
}

c_tu_end sourceTU

end OpenSSL.CryptoDh.DhGen
