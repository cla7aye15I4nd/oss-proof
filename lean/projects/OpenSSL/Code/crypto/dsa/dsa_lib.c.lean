import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDsa.DsaLib

open C99

c_tu_begin sourceTU "crypto/dsa/dsa_lib.c"


c_typedef int __int32_t;

c_typedef __int32_t int32_t;

c_typedef unsigned long size_t;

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

c_fwd struct dsa_st;

c_typedef struct dsa_st DSA;

c_fwd struct dsa_method;

c_typedef struct dsa_method DSA_METHOD;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef void CRYPTO_RWLOCK;

c_proto CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void);

c_proto void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_proto int CRYPTO_new_ex_data_ex(OSSL_LIB_CTX * ctx, int class_index, void * obj, CRYPTO_EX_DATA * ad);

c_proto void CRYPTO_free_ex_data(int class_index, void * obj, CRYPTO_EX_DATA * ad);

c_proto int CRYPTO_set_ex_data(CRYPTO_EX_DATA * ad, int idx, void * val);

c_proto void * CRYPTO_get_ex_data(const CRYPTO_EX_DATA * ad, int idx);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto int BN_security_bits(int L, int N);

c_proto void BN_clear_free(BIGNUM * a);

c_proto void BN_free(BIGNUM * a);

c_proto BIGNUM * BN_dup(const BIGNUM * a);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_enum memory_order {
  memory_order_relaxed = 0,
  memory_order_consume = 1,
  memory_order_acquire = 2,
  memory_order_release = 3,
  memory_order_acq_rel = 4,
  memory_order_seq_cst = 5
};

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fn static inline _Bool CRYPTO_UP_REF(CRYPTO_REF_COUNT * refcnt, int * ret) {
  *ret = __c11_atomic_fetch_add(&refcnt->val, 1, memory_order_relaxed) + 1;
  return 1;
}

c_fn static inline int CRYPTO_DOWN_REF(CRYPTO_REF_COUNT * refcnt, int * ret) {
  *ret = __c11_atomic_fetch_sub(&refcnt->val, 1, memory_order_release) - 1;
  if (*ret == 0)
    __c11_atomic_thread_fence(memory_order_acquire);
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline int CRYPTO_NEW_REF(CRYPTO_REF_COUNT * refcnt, int n) {
  refcnt->val = n;
  return 1;
}

c_pp "__attribute__((unused))"
c_fn static inline void CRYPTO_FREE_REF(CRYPTO_REF_COUNT * refcnt) {
}

c_proto extern DH * DH_new(void);

c_proto extern void DH_free(DH * dh);

c_proto extern int DH_set0_key(DH * dh, BIGNUM * pub_key, BIGNUM * priv_key);

c_fwd struct DSA_SIG_st;

c_typedef struct DSA_SIG_st DSA_SIG;

c_proto extern const DSA_METHOD * DSA_get_default_method(void);

c_proto extern void DSA_free(DSA * r);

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

c_proto void ossl_ffc_params_init(FFC_PARAMS * params);

c_proto void ossl_ffc_params_cleanup(FFC_PARAMS * params);

c_proto void ossl_ffc_params_set0_pqg(FFC_PARAMS * params, BIGNUM * p, BIGNUM * q, BIGNUM * g);

c_proto void ossl_ffc_params_get0_pqg(const FFC_PARAMS * params, const BIGNUM * * p, const BIGNUM * * q, const BIGNUM * * g);

c_proto int ossl_ffc_params_copy(FFC_PARAMS * dst, const FFC_PARAMS * src);

c_proto int ossl_ffc_params_fromdata(FFC_PARAMS * ffc, const OSSL_PARAM * params);

c_proto FFC_PARAMS * ossl_dsa_get0_params(DSA * dsa);

c_proto FFC_PARAMS * ossl_dh_get0_params(DH * dh);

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

c_proto static DSA * dsa_new_intern(OSSL_LIB_CTX * libctx);

c_fn int DSA_set_ex_data(DSA * d, int idx, void * arg) {
  return CRYPTO_set_ex_data(&d->ex_data, idx, arg);
}

c_fn void * DSA_get_ex_data(const DSA * d, int idx) {
  return CRYPTO_get_ex_data(&d->ex_data, idx);
}

c_fn DH * DSA_dup_DH(const DSA * r) {
  DH * ret = ((void *)0);
  BIGNUM * pub_key = ((void *)0);
  BIGNUM * priv_key = ((void *)0);
  if (r == ((void *)0))
    goto err;
  ret = DH_new();
  if (ret == ((void *)0))
    goto err;
  if (!ossl_ffc_params_copy(ossl_dh_get0_params(ret), &r->params))
    goto err;
  if (r->pub_key != ((void *)0)) {
    pub_key = BN_dup(r->pub_key);
    if (pub_key == ((void *)0))
      goto err;
    if (r->priv_key != ((void *)0)) {
      priv_key = BN_dup(r->priv_key);
      if (priv_key == ((void *)0))
        goto err;
    }
    if (!DH_set0_key(ret, pub_key, priv_key))
      goto err;
  } else
    if (r->priv_key != ((void *)0)) {
      goto err;
    }
  return ret;
  err:
  BN_free(pub_key);
  BN_free(priv_key);
  DH_free(ret);
  return ((void *)0);
}

c_fn void DSA_clear_flags(DSA * d, int flags) {
  d->flags &= ~flags;
}

c_fn int DSA_test_flags(const DSA * d, int flags) {
  return d->flags & flags;
}

c_fn void DSA_set_flags(DSA * d, int flags) {
  d->flags |= flags;
}

c_fn int DSA_set_method(DSA * dsa, const DSA_METHOD * meth) {
  const DSA_METHOD * mtmp;
  mtmp = dsa->meth;
  if (mtmp->finish)
    mtmp->finish(dsa);
  dsa->meth = meth;
  if (meth->init)
    meth->init(dsa);
  return 1;
}

c_fn const DSA_METHOD * DSA_get_method(DSA * d) {
  return d->meth;
}

c_fn static DSA * dsa_new_intern(OSSL_LIB_CTX * libctx) {
  DSA * ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/dsa/dsa_lib.c", 123);
  if (ret == ((void *)0))
    return ((void *)0);
  ret->lock = CRYPTO_THREAD_lock_new();
  if (ret->lock == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dsa/dsa_lib.c", 130, __func__), ERR_set_error)((10), ((15 | (2 << 18L))), ((void *)0));
    CRYPTO_free(ret, "crypto/dsa/dsa_lib.c", 131);
    return ((void *)0);
  }
  if (!CRYPTO_NEW_REF(&ret->references, 1)) {
    CRYPTO_THREAD_lock_free(ret->lock);
    CRYPTO_free(ret, "crypto/dsa/dsa_lib.c", 137);
    return ((void *)0);
  }
  ret->libctx = libctx;
  ret->meth = DSA_get_default_method();
  ret->flags = ret->meth->flags & ~1024;
  if (!CRYPTO_new_ex_data_ex(libctx, 7, ret, &ret->ex_data))
    goto err;
  ossl_ffc_params_init(&ret->params);
  if ((ret->meth->init != ((void *)0)) && !ret->meth->init(ret)) {
    (ERR_new(), ERR_set_debug("crypto/dsa/dsa_lib.c", 155, __func__), ERR_set_error)((10), ((261 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  return ret;
  err:
  DSA_free(ret);
  return ((void *)0);
}

c_fn DSA * DSA_new_method(ENGINE * engine) {
  if (!__builtin_expect(!!((engine == ((void *)0)) != 0), 1))
    return ((void *)0);
  return dsa_new_intern(((void *)0));
}

c_fn DSA * ossl_dsa_new(OSSL_LIB_CTX * libctx) {
  return dsa_new_intern(libctx);
}

c_fn DSA * DSA_new(void) {
  return dsa_new_intern(((void *)0));
}

c_fn void DSA_free(DSA * r) {
  int i;
  if (r == ((void *)0))
    return;
  CRYPTO_DOWN_REF(&r->references, &i);
  ((void)0);
  ;
  if (i > 0)
    return;
  ;
  if (r->meth != ((void *)0) && r->meth->finish != ((void *)0))
    r->meth->finish(r);
  CRYPTO_free_ex_data(7, r, &r->ex_data);
  CRYPTO_THREAD_lock_free(r->lock);
  CRYPTO_FREE_REF(&r->references);
  ossl_ffc_params_cleanup(&r->params);
  BN_clear_free(r->pub_key);
  BN_clear_free(r->priv_key);
  CRYPTO_free(r, "crypto/dsa/dsa_lib.c", 211);
}

c_fn int DSA_up_ref(DSA * r) {
  int i;
  if (!CRYPTO_UP_REF(&r->references, &i))
    return 0;
  ((void)0);
  ;
  ;
  return ((i > 1) ? 1 : 0);
}

c_fn OSSL_LIB_CTX * ossl_dsa_get0_libctx(const DSA * d) {
  return d->libctx;
}

c_fn void ossl_dsa_set0_libctx(DSA * d, OSSL_LIB_CTX * libctx) {
  d->libctx = libctx;
}

c_fn void DSA_get0_pqg(const DSA * d, const BIGNUM * * p, const BIGNUM * * q, const BIGNUM * * g) {
  ossl_ffc_params_get0_pqg(&d->params, p, q, g);
}

c_fn int DSA_set0_pqg(DSA * d, BIGNUM * p, BIGNUM * q, BIGNUM * g) {
  if ((d->params.p == ((void *)0) && p == ((void *)0)) || (d->params.q == ((void *)0) && q == ((void *)0)) || (d->params.g == ((void *)0) && g == ((void *)0)))
    return 0;
  ossl_ffc_params_set0_pqg(&d->params, p, q, g);
  d->dirty_cnt++;
  return 1;
}

c_fn const BIGNUM * DSA_get0_p(const DSA * d) {
  return d->params.p;
}

c_fn const BIGNUM * DSA_get0_q(const DSA * d) {
  return d->params.q;
}

c_fn const BIGNUM * DSA_get0_g(const DSA * d) {
  return d->params.g;
}

c_fn const BIGNUM * DSA_get0_pub_key(const DSA * d) {
  return d->pub_key;
}

c_fn const BIGNUM * DSA_get0_priv_key(const DSA * d) {
  return d->priv_key;
}

c_fn void DSA_get0_key(const DSA * d, const BIGNUM * * pub_key, const BIGNUM * * priv_key) {
  if (pub_key != ((void *)0))
    *pub_key = d->pub_key;
  if (priv_key != ((void *)0))
    *priv_key = d->priv_key;
}

c_fn int DSA_set0_key(DSA * d, BIGNUM * pub_key, BIGNUM * priv_key) {
  if (pub_key != ((void *)0)) {
    BN_free(d->pub_key);
    d->pub_key = pub_key;
  }
  if (priv_key != ((void *)0)) {
    BN_free(d->priv_key);
    d->priv_key = priv_key;
  }
  d->dirty_cnt++;
  return 1;
}

c_fn int DSA_security_bits(const DSA * d) {
  if (d->params.p != ((void *)0) && d->params.q != ((void *)0))
    return BN_security_bits(BN_num_bits(d->params.p), BN_num_bits(d->params.q));
  return -1;
}

c_fn int DSA_bits(const DSA * dsa) {
  if (dsa->params.p != ((void *)0))
    return BN_num_bits(dsa->params.p);
  return -1;
}

c_fn FFC_PARAMS * ossl_dsa_get0_params(DSA * dsa) {
  return &dsa->params;
}

c_fn int ossl_dsa_ffc_params_fromdata(DSA * dsa, const OSSL_PARAM * params) {
  int ret;
  FFC_PARAMS * ffc = ossl_dsa_get0_params(dsa);
  ret = ossl_ffc_params_fromdata(ffc, params);
  if (ret)
    dsa->dirty_cnt++;
  return ret;
}

c_tu_end sourceTU

end OpenSSL.CryptoDsa.DsaLib
