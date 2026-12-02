import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoDh.DhLib

open C99

c_tu_begin sourceTU "crypto/dh/dh_lib.c"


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

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct crypto_ex_data_st;

c_typedef struct crypto_ex_data_st CRYPTO_EX_DATA;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_typedef void CRYPTO_RWLOCK;

c_proto CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void);

c_proto void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock);

c_fwd struct stack_st_void;

c_struct crypto_ex_data_st {
  OSSL_LIB_CTX * ctx;
  struct stack_st_void * sk;
};

c_fwd struct stack_st_void;

c_proto int CRYPTO_new_ex_data(int class_index, void * obj, CRYPTO_EX_DATA * ad);

c_proto void CRYPTO_free_ex_data(int class_index, void * obj, CRYPTO_EX_DATA * ad);

c_proto int CRYPTO_set_ex_data(CRYPTO_EX_DATA * ad, int idx, void * val);

c_proto void * CRYPTO_get_ex_data(const CRYPTO_EX_DATA * ad, int idx);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int BN_num_bits(const BIGNUM * a);

c_proto int BN_security_bits(int L, int N);

c_proto void BN_clear_free(BIGNUM * a);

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

c_proto extern const DH_METHOD * DH_get_default_method(void);

c_proto extern void DH_free(DH * dh);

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

c_proto void ossl_dh_cache_named_group(DH * dh);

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

c_proto static DH * dh_new_intern(OSSL_LIB_CTX * libctx);

c_fn int DH_set_method(DH * dh, const DH_METHOD * meth) {
  const DH_METHOD * mtmp;
  mtmp = dh->meth;
  if (mtmp->finish)
    mtmp->finish(dh);
  dh->meth = meth;
  if (meth->init)
    meth->init(dh);
  return 1;
}

c_fn const DH_METHOD * ossl_dh_get_method(const DH * dh) {
  return dh->meth;
}

c_fn DH * DH_new(void) {
  return dh_new_intern(((void *)0));
}

c_fn DH * DH_new_method(ENGINE * engine) {
  if (!__builtin_expect(!!((engine == ((void *)0)) != 0), 1))
    return ((void *)0);
  return dh_new_intern(((void *)0));
}

c_fn DH * ossl_dh_new_ex(OSSL_LIB_CTX * libctx) {
  return dh_new_intern(libctx);
}

c_fn static DH * dh_new_intern(OSSL_LIB_CTX * libctx) {
  DH * ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/dh/dh_lib.c", 72);
  if (ret == ((void *)0))
    return ((void *)0);
  ret->lock = CRYPTO_THREAD_lock_new();
  if (ret->lock == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_lib.c", 79, __func__), ERR_set_error)((5), ((15 | (2 << 18L))), ((void *)0));
    CRYPTO_free(ret, "crypto/dh/dh_lib.c", 80);
    return ((void *)0);
  }
  if (!CRYPTO_NEW_REF(&ret->references, 1)) {
    CRYPTO_THREAD_lock_free(ret->lock);
    CRYPTO_free(ret, "crypto/dh/dh_lib.c", 86);
    return ((void *)0);
  }
  ret->libctx = libctx;
  ret->meth = DH_get_default_method();
  ret->flags = ret->meth->flags;
  if (!CRYPTO_new_ex_data(6, ret, &ret->ex_data))
    goto err;
  ossl_ffc_params_init(&ret->params);
  if ((ret->meth->init != ((void *)0)) && !ret->meth->init(ret)) {
    (ERR_new(), ERR_set_debug("crypto/dh/dh_lib.c", 102, __func__), ERR_set_error)((5), ((261 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    goto err;
  }
  return ret;
  err:
  DH_free(ret);
  return ((void *)0);
}

c_fn void DH_free(DH * r) {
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
  CRYPTO_free_ex_data(6, r, &r->ex_data);
  CRYPTO_THREAD_lock_free(r->lock);
  CRYPTO_FREE_REF(&r->references);
  ossl_ffc_params_cleanup(&r->params);
  BN_clear_free(r->pub_key);
  BN_clear_free(r->priv_key);
  CRYPTO_free(r, "crypto/dh/dh_lib.c", 138);
}

c_fn int DH_up_ref(DH * r) {
  int i;
  if (!CRYPTO_UP_REF(&r->references, &i))
    return 0;
  ((void)0);
  ;
  ;
  return ((i > 1) ? 1 : 0);
}

c_fn OSSL_LIB_CTX * ossl_dh_get0_libctx(const DH * dh) {
  return dh->libctx;
}

c_fn void ossl_dh_set0_libctx(DH * d, OSSL_LIB_CTX * libctx) {
  d->libctx = libctx;
}

c_fn int DH_set_ex_data(DH * d, int idx, void * arg) {
  return CRYPTO_set_ex_data(&d->ex_data, idx, arg);
}

c_fn void * DH_get_ex_data(const DH * d, int idx) {
  return CRYPTO_get_ex_data(&d->ex_data, idx);
}

c_fn int DH_bits(const DH * dh) {
  if (dh->params.p != ((void *)0))
    return BN_num_bits(dh->params.p);
  return -1;
}

c_fn int DH_size(const DH * dh) {
  if (dh->params.p != ((void *)0))
    return ((BN_num_bits(dh->params.p) + 7) / 8);
  return -1;
}

c_fn int DH_security_bits(const DH * dh) {
  int N;
  if (dh->params.q != ((void *)0))
    N = BN_num_bits(dh->params.q);
  else
    if (dh->length)
      N = dh->length;
    else
      N = -1;
  if (dh->params.p != ((void *)0))
    return BN_security_bits(BN_num_bits(dh->params.p), N);
  return -1;
}

c_fn void DH_get0_pqg(const DH * dh, const BIGNUM * * p, const BIGNUM * * q, const BIGNUM * * g) {
  ossl_ffc_params_get0_pqg(&dh->params, p, q, g);
}

c_fn int DH_set0_pqg(DH * dh, BIGNUM * p, BIGNUM * q, BIGNUM * g) {
  if ((dh->params.p == ((void *)0) && p == ((void *)0)) || (dh->params.g == ((void *)0) && g == ((void *)0)))
    return 0;
  ossl_ffc_params_set0_pqg(&dh->params, p, q, g);
  ossl_dh_cache_named_group(dh);
  dh->dirty_cnt++;
  return 1;
}

c_fn long DH_get_length(const DH * dh) {
  return dh->length;
}

c_fn int DH_set_length(DH * dh, long length) {
  dh->length = length;
  dh->dirty_cnt++;
  return 1;
}

c_fn void DH_get0_key(const DH * dh, const BIGNUM * * pub_key, const BIGNUM * * priv_key) {
  if (pub_key != ((void *)0))
    *pub_key = dh->pub_key;
  if (priv_key != ((void *)0))
    *priv_key = dh->priv_key;
}

c_fn int DH_set0_key(DH * dh, BIGNUM * pub_key, BIGNUM * priv_key) {
  if (pub_key != ((void *)0)) {
    BN_clear_free(dh->pub_key);
    dh->pub_key = pub_key;
  }
  if (priv_key != ((void *)0)) {
    BN_clear_free(dh->priv_key);
    dh->priv_key = priv_key;
  }
  dh->dirty_cnt++;
  return 1;
}

c_fn const BIGNUM * DH_get0_p(const DH * dh) {
  return dh->params.p;
}

c_fn const BIGNUM * DH_get0_q(const DH * dh) {
  return dh->params.q;
}

c_fn const BIGNUM * DH_get0_g(const DH * dh) {
  return dh->params.g;
}

c_fn const BIGNUM * DH_get0_priv_key(const DH * dh) {
  return dh->priv_key;
}

c_fn const BIGNUM * DH_get0_pub_key(const DH * dh) {
  return dh->pub_key;
}

c_fn void DH_clear_flags(DH * dh, int flags) {
  dh->flags &= ~flags;
}

c_fn int DH_test_flags(const DH * dh, int flags) {
  return dh->flags & flags;
}

c_fn void DH_set_flags(DH * dh, int flags) {
  dh->flags |= flags;
}

c_fn FFC_PARAMS * ossl_dh_get0_params(DH * dh) {
  return &dh->params;
}

c_fn int ossl_dh_get0_nid(const DH * dh) {
  return dh->params.nid;
}

c_tu_end sourceTU

end OpenSSL.CryptoDh.DhLib
