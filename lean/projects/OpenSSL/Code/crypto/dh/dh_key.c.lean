import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDh.DhKey

open C99

c_tu_begin sourceTU "crypto/dh/dh_key.c"


c_typedef unsigned long size_t;

c_typedef unsigned short __uint16_t;

c_typedef int __int32_t;

c_typedef __int32_t int32_t;

c_pp "extern void * memmove(void *, const void *, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memmove(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef unsigned long BN_ULONG;

c_proto void BN_set_flags(BIGNUM * b, int n);

c_proto void BN_with_flags(BIGNUM * dest, const BIGNUM * b, int flags);

c_proto int BN_is_word(const BIGNUM * a, const BN_ULONG w);

c_proto const BIGNUM * BN_value_one(void);

c_proto BN_CTX * BN_CTX_new_ex(OSSL_LIB_CTX * ctx);

c_proto void BN_CTX_free(BN_CTX * c);

c_proto void BN_CTX_start(BN_CTX * ctx);

c_proto BIGNUM * BN_CTX_get(BN_CTX * ctx);

c_proto void BN_CTX_end(BN_CTX * ctx);

c_proto int BN_priv_rand_ex(BIGNUM * rnd, int bits, int top, int bottom, unsigned int strength, BN_CTX * ctx);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto BIGNUM * BN_new(void);

c_proto BIGNUM * BN_secure_new(void);

c_proto void BN_clear_free(BIGNUM * a);

c_proto BIGNUM * BN_copy(BIGNUM * a, const BIGNUM * b);

c_proto BIGNUM * BN_bin2bn(const unsigned char * s, int len, BIGNUM * ret);

c_proto int BN_bn2binpad(const BIGNUM * a, unsigned char * to, int tolen);

c_proto int BN_sub_word(BIGNUM * a, BN_ULONG w);

c_proto int BN_cmp(const BIGNUM * a, const BIGNUM * b);

c_proto void BN_free(BIGNUM * a);

c_proto int BN_is_bit_set(const BIGNUM * a, int n);

c_proto int BN_mod_exp_mont(BIGNUM * r, const BIGNUM * a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx, BN_MONT_CTX * m_ctx);

c_proto void BN_clear(BIGNUM * a);

c_proto int BN_clear_bit(BIGNUM * a, int n);

c_proto void BN_MONT_CTX_free(BN_MONT_CTX * mont);

c_proto BN_MONT_CTX * BN_MONT_CTX_set_locked(BN_MONT_CTX * * pmont, CRYPTO_RWLOCK * lock, const BIGNUM * mod, BN_CTX * ctx);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto extern int DH_get_nid(const DH * dh);

c_proto extern void DH_get0_pqg(const DH * dh, const BIGNUM * * p, const BIGNUM * * q, const BIGNUM * * g);

c_proto extern void DH_get0_key(const DH * dh, const BIGNUM * * pub_key, const BIGNUM * * priv_key);

c_proto extern int DH_set0_key(DH * dh, BIGNUM * pub_key, BIGNUM * priv_key);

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

c_proto int ossl_ffc_params_simple_validate(OSSL_LIB_CTX * libctx, const FFC_PARAMS * params, int paramstype, int * res);

c_proto int ossl_ffc_generate_private_key(BN_CTX * ctx, const FFC_PARAMS * params, int N, int s, BIGNUM * priv);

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

c_proto int ossl_dh_compute_key(unsigned char * key, const BIGNUM * pub_key, DH * dh);

c_proto int ossl_dh_check_pub_key_partial(const DH * dh, const BIGNUM * pub_key, int * ret);

c_proto uint16_t ossl_ifc_ffc_compute_security_bits(int n);

c_proto static int generate_key(DH * dh);

c_proto static int dh_bn_mod_exp(const DH * dh, BIGNUM * r, const BIGNUM * a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx, BN_MONT_CTX * m_ctx);

c_proto static int dh_init(DH * dh);

c_proto static int dh_finish(DH * dh);

c_fn int ossl_dh_compute_key(unsigned char * key, const BIGNUM * pub_key, DH * dh) {
  BN_CTX * ctx = ((void *)0);
  BN_MONT_CTX * mont = ((void *)0);
  BIGNUM * z = ((void *)0);
  BIGNUM * pminus1;
  int ret = -1;
  if (BN_num_bits(dh->params.p) > 10000) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_key.c", 48, __func__), ERR_set_error)((5), (103), ((void *)0));
    goto err;
  }
  if (dh->params.q != ((void *)0) && BN_num_bits(dh->params.q) > 10000) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_key.c", 54, __func__), ERR_set_error)((5), (130), ((void *)0));
    goto err;
  }
  if (BN_num_bits(dh->params.p) < 512) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_key.c", 59, __func__), ERR_set_error)((5), (126), ((void *)0));
    return 0;
  }
  ctx = BN_CTX_new_ex(dh->libctx);
  if (ctx == ((void *)0))
    goto err;
  BN_CTX_start(ctx);
  pminus1 = BN_CTX_get(ctx);
  z = BN_CTX_get(ctx);
  if (z == ((void *)0))
    goto err;
  if (dh->priv_key == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_key.c", 73, __func__), ERR_set_error)((5), (100), ((void *)0));
    goto err;
  }
  if (dh->flags & 1) {
    mont = BN_MONT_CTX_set_locked(&dh->method_mont_p, dh->lock, dh->params.p, ctx);
    BN_set_flags(dh->priv_key, 4);
    if (!mont)
      goto err;
  }
  if (!dh->meth->bn_mod_exp(dh, z, pub_key, dh->priv_key, dh->params.p, ctx, mont)) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_key.c", 88, __func__), ERR_set_error)((5), ((3 | (2 << 18L))), ((void *)0));
    goto err;
  }
  if (BN_copy(pminus1, dh->params.p) == ((void *)0) || !BN_sub_word(pminus1, 1) || BN_cmp(z, BN_value_one()) <= 0 || BN_cmp(z, pminus1) == 0) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_key.c", 97, __func__), ERR_set_error)((5), (128), ((void *)0));
    goto err;
  }
  ret = BN_bn2binpad(z, key, ((BN_num_bits(dh->params.p) + 7) / 8));
  err:
  BN_clear(z);
  BN_CTX_end(ctx);
  BN_CTX_free(ctx);
  return ret;
}

c_fn int DH_compute_key(unsigned char * key, const BIGNUM * pub_key, DH * dh) {
  int ret = 0;
  int i;
  volatile int npad = 0;
  volatile int mask = 1;
  ret = dh->meth->compute_key(key, pub_key, dh);
  if (ret <= 0)
    return ret;
  for (i = 0; i < ret; i++) {
    mask &= !key[i];
    npad += mask;
  }
  ret -= npad;
  memmove(key, key + npad, ret);
  memset(key + ret, 0, npad);
  return ret;
}

c_fn int DH_compute_key_padded(unsigned char * key, const BIGNUM * pub_key, DH * dh) {
  int rv;
  int pad;
  rv = dh->meth->compute_key(key, pub_key, dh);
  if (rv <= 0)
    return rv;
  pad = ((BN_num_bits(dh->params.p) + 7) / 8) - rv;
  if (pad > 0) {
    memmove(key + pad, key, rv);
    memset(key, 0, pad);
  }
  return rv + pad;
}

c_global static DH_METHOD dh_ossl = {
  "OpenSSL DH Method", generate_key, ossl_dh_compute_key, dh_bn_mod_exp, dh_init, dh_finish, 1024, ((void *)0),
  ((void *)0)
};

c_global static const DH_METHOD * default_DH_method = &dh_ossl;

c_fn const DH_METHOD * DH_OpenSSL(void) {
  return &dh_ossl;
}

c_fn const DH_METHOD * DH_get_default_method(void) {
  return default_DH_method;
}

c_fn static int dh_bn_mod_exp(const DH * dh, BIGNUM * r, const BIGNUM * a, const BIGNUM * p, const BIGNUM * m, BN_CTX * ctx, BN_MONT_CTX * m_ctx) {
  return BN_mod_exp_mont(r, a, p, m, ctx, m_ctx);
}

c_fn static int dh_init(DH * dh) {
  dh->flags |= 1;
  dh->dirty_cnt++;
  return 1;
}

c_fn static int dh_finish(DH * dh) {
  BN_MONT_CTX_free(dh->method_mont_p);
  dh->method_mont_p = ((void *)0);
  return 1;
}

c_fn void DH_set_default_method(const DH_METHOD * meth) {
  default_DH_method = meth;
}

c_fn int DH_generate_key(DH * dh) {
  return dh->meth->generate_key(dh);
}

c_fn int ossl_dh_generate_public_key(BN_CTX * ctx, const DH * dh, const BIGNUM * priv_key, BIGNUM * pub_key) {
  int ret = 0;
  BIGNUM * prk = BN_new();
  BN_MONT_CTX * mont = ((void *)0);
  if (prk == ((void *)0))
    return 0;
  if (dh->flags & 1) {
    BN_MONT_CTX * * pmont = (BN_MONT_CTX * *)&dh->method_mont_p;
    mont = BN_MONT_CTX_set_locked(pmont, dh->lock, dh->params.p, ctx);
    if (mont == ((void *)0))
      goto err;
  }
  BN_with_flags(prk, priv_key, 4);
  if (!dh->meth->bn_mod_exp(dh, pub_key, dh->params.g, prk, dh->params.p, ctx, mont))
    goto err;
  ret = 1;
  err:
  BN_clear_free(prk);
  return ret;
}

c_fn static int generate_key(DH * dh) {
  int ok = 0;
  int generate_new_key = 0;
  int l;
  BN_CTX * ctx = ((void *)0);
  BIGNUM * pub_key = ((void *)0);
  BIGNUM * priv_key = ((void *)0);
  if (BN_num_bits(dh->params.p) > 10000) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_key.c", 277, __func__), ERR_set_error)((5), (103), ((void *)0));
    return 0;
  }
  if (dh->params.q != ((void *)0) && BN_num_bits(dh->params.q) > 10000) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_key.c", 283, __func__), ERR_set_error)((5), (130), ((void *)0));
    return 0;
  }
  if (BN_num_bits(dh->params.p) < 512) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_key.c", 288, __func__), ERR_set_error)((5), (126), ((void *)0));
    return 0;
  }
  ctx = BN_CTX_new_ex(dh->libctx);
  if (ctx == ((void *)0))
    goto err;
  if (dh->priv_key == ((void *)0)) {
    priv_key = BN_secure_new();
    if (priv_key == ((void *)0))
      goto err;
    generate_new_key = 1;
  } else {
    priv_key = dh->priv_key;
  }
  if (dh->pub_key == ((void *)0)) {
    pub_key = BN_new();
    if (pub_key == ((void *)0))
      goto err;
  } else {
    pub_key = dh->pub_key;
  }
  if (generate_new_key) {
    if (DH_get_nid(dh) != 0) {
      int max_strength = ossl_ifc_ffc_compute_security_bits(BN_num_bits(dh->params.p));
      if (dh->params.q == ((void *)0) || dh->length > BN_num_bits(dh->params.q))
        goto err;
      if (!ossl_ffc_generate_private_key(ctx, &dh->params, dh->length, max_strength, priv_key))
        goto err;
    } else {
      if (dh->params.q == ((void *)0)) {
        l = BN_num_bits(dh->params.p);
        if (dh->length >= l)
          goto err;
        l -= 2;
        if (dh->length != 0 && dh->length < l)
          l = dh->length;
        if (!BN_priv_rand_ex(priv_key, l, 0, 0, 0, ctx))
          goto err;
        if (BN_is_word(dh->params.g, 2) && !BN_is_bit_set(dh->params.p, 2)) {
          if (!BN_clear_bit(priv_key, 0))
            goto err;
        }
      } else {
        if (!ossl_ffc_params_simple_validate(dh->libctx, &dh->params, 1, ((void *)0)))
          goto err;
        if (!ossl_ffc_generate_private_key(ctx, &dh->params, BN_num_bits(dh->params.q), 80, priv_key))
          goto err;
      }
    }
  }
  if (!ossl_dh_generate_public_key(ctx, dh, priv_key, pub_key))
    goto err;
  dh->pub_key = pub_key;
  dh->priv_key = priv_key;
  dh->dirty_cnt++;
  ok = 1;
  err:
  if (ok != 1)
    (ERR_new(), ERR_set_debug("crypto/dh/dh_key.c", 380, __func__), ERR_set_error)((5), ((3 | (2 << 18L))), ((void *)0));
  if (pub_key != dh->pub_key)
    BN_free(pub_key);
  if (priv_key != dh->priv_key)
    BN_free(priv_key);
  BN_CTX_free(ctx);
  return ok;
}

c_fn int ossl_dh_buf2key(DH * dh, const unsigned char * buf, size_t len) {
  int err_reason = 106;
  BIGNUM * pubkey = ((void *)0);
  const BIGNUM * p;
  int ret;
  if (len > 2147483647 || (pubkey = BN_bin2bn(buf, (int)len, ((void *)0))) == ((void *)0))
    goto err;
  DH_get0_pqg(dh, &p, ((void *)0), ((void *)0));
  if (p == ((void *)0) || ((BN_num_bits(p) + 7) / 8) == 0) {
    err_reason = 107;
    goto err;
  }
  if (!ossl_dh_check_pub_key_partial(dh, pubkey, &ret)) {
    err_reason = 102;
    goto err;
  }
  if (DH_set0_key(dh, pubkey, ((void *)0)) != 1)
    goto err;
  return 1;
  err:
  (ERR_new(), ERR_set_debug("crypto/dh/dh_key.c", 413, __func__), ERR_set_error)((5), (err_reason), ((void *)0));
  BN_free(pubkey);
  return 0;
}

c_fn size_t ossl_dh_key2buf(const DH * dh, unsigned char * * pbuf_out, size_t size, int alloc) {
  const BIGNUM * pubkey;
  unsigned char * pbuf = ((void *)0);
  const BIGNUM * p;
  int p_size;
  DH_get0_pqg(dh, &p, ((void *)0), ((void *)0));
  DH_get0_key(dh, &pubkey, ((void *)0));
  if (p == ((void *)0) || pubkey == ((void *)0) || (p_size = ((BN_num_bits(p) + 7) / 8)) == 0 || ((BN_num_bits(pubkey) + 7) / 8) == 0) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_key.c", 431, __func__), ERR_set_error)((5), (102), ((void *)0));
    return 0;
  }
  if (pbuf_out != ((void *)0) && (alloc || *pbuf_out != ((void *)0))) {
    if (!alloc) {
      if (size >= (size_t)p_size)
        pbuf = *pbuf_out;
      if (pbuf == ((void *)0))
        (ERR_new(), ERR_set_debug("crypto/dh/dh_key.c", 439, __func__), ERR_set_error)((5), (129), ((void *)0));
    } else {
      pbuf = CRYPTO_malloc(p_size, "crypto/dh/dh_key.c", 441);
    }
    if (pbuf == ((void *)0))
      return 0;
    if (BN_bn2binpad(pubkey, pbuf, p_size) < 0) {
      if (alloc)
        CRYPTO_free(pbuf, "crypto/dh/dh_key.c", 453);
      (ERR_new(), ERR_set_debug("crypto/dh/dh_key.c", 454, __func__), ERR_set_error)((5), (106), ((void *)0));
      return 0;
    }
    *pbuf_out = pbuf;
  }
  return p_size;
}

c_tu_end sourceTU

end OpenSSL.CryptoDh.DhKey
