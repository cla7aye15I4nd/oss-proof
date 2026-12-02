import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsRands.Drbg

open C99

c_tu_begin sourceTU "providers/implementations/rands/drbg.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef long __time_t;

c_typedef __time_t time_t;

c_pp "extern time_t time(time_t *) __attribute__((nothrow));"
c_proto extern time_t time(time_t * __timer);

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_core_handle_st;

c_typedef struct ossl_core_handle_st OSSL_CORE_HANDLE;

c_struct ossl_dispatch_st {
  int function_id;
  void (*function)(void);
};

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_typedef_fn int OSSL_INOUT_CALLBACK(const OSSL_PARAM *, OSSL_PARAM *, void *);

c_typedef void CRYPTO_RWLOCK;

c_proto CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_proto void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_atomic_add(int * val, int amount, int * ret, CRYPTO_RWLOCK * lock);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_pp "void * CRYPTO_secure_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_secure_malloc(size_t num, const char * file, int line);

c_proto void CRYPTO_secure_clear_free(void * ptr, size_t num, const char * file, int line);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto OSSL_PARAM OSSL_PARAM_construct_uint(const char * key, unsigned int * buf);

c_proto int OSSL_PARAM_get_uint(const OSSL_PARAM * p, unsigned int * val);

c_proto int OSSL_PARAM_get_time_t(const OSSL_PARAM * p, time_t * val);

c_proto int OSSL_PARAM_set_int(OSSL_PARAM * p, int val);

c_proto int OSSL_PARAM_set_uint(OSSL_PARAM * p, unsigned int val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_proto int OSSL_PARAM_set_time_t(OSSL_PARAM * p, time_t val);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn size_t OSSL_FUNC_rand_nonce_fn(void *, unsigned char *, unsigned int, size_t, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rand_nonce_fn * OSSL_FUNC_rand_nonce(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rand_nonce_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_rand_enable_locking_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rand_enable_locking_fn * OSSL_FUNC_rand_enable_locking(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rand_enable_locking_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_rand_lock_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rand_lock_fn * OSSL_FUNC_rand_lock(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rand_lock_fn *)opf->function;
}

c_typedef_fn void OSSL_FUNC_rand_unlock_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rand_unlock_fn * OSSL_FUNC_rand_unlock(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rand_unlock_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_rand_get_ctx_params_fn(void *, OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rand_get_ctx_params_fn * OSSL_FUNC_rand_get_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rand_get_ctx_params_fn *)opf->function;
}

c_typedef_fn size_t OSSL_FUNC_rand_get_seed_fn(void *, unsigned char * *, int, size_t, size_t, int, const unsigned char *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rand_get_seed_fn * OSSL_FUNC_rand_get_seed(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rand_get_seed_fn *)opf->function;
}

c_typedef_fn void OSSL_FUNC_rand_clear_seed_fn(void *, unsigned char *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_rand_clear_seed_fn * OSSL_FUNC_rand_clear_seed(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_rand_clear_seed_fn *)opf->function;
}

c_proto int EVP_MD_xof(const EVP_MD * md);

c_global extern const char *const OSSL_DRBG_PARAM_reseed_counter;

c_global extern const char *const OSSL_RAND_PARAM_strength;

c_enum memory_order {
  memory_order_relaxed = 0,
  memory_order_consume = 1,
  memory_order_acquire = 2,
  memory_order_release = 3,
  memory_order_acq_rel = 4,
  memory_order_seq_cst = 5
};

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_fwd struct prov_drbg_st;

c_typedef struct prov_drbg_st PROV_DRBG;

c_struct prov_drbg_st {
  CRYPTO_RWLOCK * lock;
  PROV_CTX * provctx;
  int (*instantiate)(PROV_DRBG *, const unsigned char *, size_t, const unsigned char *, size_t, const unsigned char *, size_t);
  int (*uninstantiate)(PROV_DRBG *);
  int (*reseed)(PROV_DRBG *, const unsigned char *, size_t, const unsigned char *, size_t);
  int (*generate)(PROV_DRBG *, unsigned char *, size_t, const unsigned char *, size_t);
  void * parent;
  OSSL_FUNC_rand_enable_locking_fn * parent_enable_locking;
  OSSL_FUNC_rand_lock_fn * parent_lock;
  OSSL_FUNC_rand_unlock_fn * parent_unlock;
  OSSL_FUNC_rand_get_ctx_params_fn * parent_get_ctx_params;
  OSSL_FUNC_rand_nonce_fn * parent_nonce;
  OSSL_FUNC_rand_get_seed_fn * parent_get_seed;
  OSSL_FUNC_rand_clear_seed_fn * parent_clear_seed;
  int fork_id;
  unsigned short flags;
  unsigned int strength;
  size_t max_request;
  size_t min_entropylen;
  size_t max_entropylen;
  size_t min_noncelen;
  size_t max_noncelen;
  size_t max_perslen;
  size_t max_adinlen;
  unsigned int generate_counter;
  unsigned int reseed_interval;
  time_t reseed_time;
  time_t reseed_time_interval;
  _Atomic(unsigned int) reseed_counter;
  unsigned int reseed_next_counter;
  unsigned int parent_reseed_counter;
  size_t seedlen;
  int state;
  void * data;
  void * callback_arg;
  OSSL_INOUT_CALLBACK * get_entropy_fn;
  OSSL_CALLBACK * cleanup_entropy_fn;
  OSSL_INOUT_CALLBACK * get_nonce_fn;
  OSSL_CALLBACK * cleanup_nonce_fn;
};

c_proto int ossl_prov_drbg_instantiate(PROV_DRBG * drbg, unsigned int strength, int prediction_resistance, const unsigned char * pers, size_t perslen);

c_proto int ossl_prov_drbg_generate(PROV_DRBG * drbg, unsigned char * out, size_t outlen, unsigned int strength, int prediction_resistance, const unsigned char * adin, size_t adinlen);

c_struct drbg_get_ctx_params_st {
  OSSL_PARAM * state;
  OSSL_PARAM * str;
  OSSL_PARAM * maxreq;
  OSSL_PARAM * minentlen;
  OSSL_PARAM * maxentlen;
  OSSL_PARAM * minnonlen;
  OSSL_PARAM * maxnonlen;
  OSSL_PARAM * maxperlen;
  OSSL_PARAM * maxadlen;
  OSSL_PARAM * reseed_cnt;
  OSSL_PARAM * reseed_time;
  OSSL_PARAM * reseed_req;
  OSSL_PARAM * reseed_int;
  OSSL_PARAM * ind;
  OSSL_PARAM * cipher;
  OSSL_PARAM * df;
  OSSL_PARAM * digest;
};

c_struct drbg_set_ctx_params_st {
  OSSL_PARAM * propq;
  OSSL_PARAM * cipher;
  OSSL_PARAM * df;
  OSSL_PARAM * digest;
  OSSL_PARAM * ind_d;
  OSSL_PARAM * prov;
  OSSL_PARAM * reseed_req;
  OSSL_PARAM * reseed_time;
};

c_proto int openssl_get_fork_id(void);

c_proto void * ossl_lib_ctx_get_data(OSSL_LIB_CTX * arg0, int arg1);

c_proto size_t ossl_prov_get_entropy(PROV_CTX * prov_ctx, unsigned char * * pout, int entropy, size_t min_len, size_t max_len);

c_proto void ossl_prov_cleanup_entropy(PROV_CTX * prov_ctx, unsigned char * buf, size_t len);

c_proto size_t ossl_prov_get_nonce(PROV_CTX * prov_ctx, unsigned char * * pout, size_t min_len, size_t max_len, const void * salt, size_t salt_len);

c_proto void ossl_prov_cleanup_nonce(PROV_CTX * prov_ctx, unsigned char * buf, size_t len);

c_proto int ossl_prov_is_running(void);

c_global static const char ossl_pers_string[29] = "OpenSSL NIST SP 800-90A DRBG";

c_proto static const OSSL_DISPATCH * find_call(const OSSL_DISPATCH * dispatch, int function);

c_proto static int rand_drbg_restart(PROV_DRBG * drbg);

c_fn int ossl_drbg_lock(void * vctx) {
  return 1;
}

c_fn void ossl_drbg_unlock(void * vctx) {
}

c_fn static int ossl_drbg_lock_parent(PROV_DRBG * drbg) {
  void * parent = drbg->parent;
  if (parent != ((void *)0) && drbg->parent_lock != ((void *)0) && !drbg->parent_lock(parent)) {
    (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 70, __func__), ERR_set_error)((57), (182), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static void ossl_drbg_unlock_parent(PROV_DRBG * drbg) {
  void * parent = drbg->parent;
  if (parent != ((void *)0) && drbg->parent_unlock != ((void *)0))
    drbg->parent_unlock(parent);
}

c_fn static int get_parent_strength(PROV_DRBG * drbg, unsigned int * str) {
  OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  void * parent = drbg->parent;
  int res;
  if (drbg->parent_get_ctx_params == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 91, __func__), ERR_set_error)((57), (199), ((void *)0));
    return 0;
  }
  *params = OSSL_PARAM_construct_uint(OSSL_RAND_PARAM_strength, str);
  if (!ossl_drbg_lock_parent(drbg)) {
    (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 97, __func__), ERR_set_error)((57), (201), ((void *)0));
    return 0;
  }
  res = drbg->parent_get_ctx_params(parent, params);
  ossl_drbg_unlock_parent(drbg);
  if (!res) {
    (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 103, __func__), ERR_set_error)((57), (199), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static unsigned int get_parent_reseed_count(PROV_DRBG * drbg) {
  OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  void * parent = drbg->parent;
  unsigned int r = 0;
  *params = OSSL_PARAM_construct_uint(OSSL_DRBG_PARAM_reseed_counter, &r);
  if (!ossl_drbg_lock_parent(drbg)) {
    (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 117, __func__), ERR_set_error)((57), (201), ((void *)0));
    goto err;
  }
  if (!drbg->parent_get_ctx_params(parent, params))
    r = 0;
  ossl_drbg_unlock_parent(drbg);
  return r;
  err:
  r = __c11_atomic_load((&drbg->reseed_counter), memory_order_relaxed) - 2;
  if (r == 0)
    r = (2147483647 * 2U + 1U);
  return r;
}

c_fn size_t ossl_drbg_get_seed(void * vdrbg, unsigned char * * pout, int entropy, size_t min_len, size_t max_len, int prediction_resistance, const unsigned char * adin, size_t adin_len) {
  PROV_DRBG * drbg = (PROV_DRBG *)vdrbg;
  size_t bytes_needed;
  unsigned char * buffer;
  bytes_needed = entropy >= 0 ? (entropy + 7) / 8 : 0;
  if (bytes_needed < min_len)
    bytes_needed = min_len;
  if (bytes_needed > max_len)
    bytes_needed = max_len;
  buffer = CRYPTO_secure_malloc(bytes_needed, "providers/implementations/rands/drbg.c", 161);
  if (buffer == ((void *)0))
    return 0;
  if (!ossl_prov_drbg_generate(drbg, buffer, bytes_needed, drbg->strength, prediction_resistance, (unsigned char *)&drbg, (sizeof((drbg))))) {
    CRYPTO_secure_clear_free(buffer, bytes_needed, "providers/implementations/rands/drbg.c", 177);
    (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 178, __func__), ERR_set_error)((57), (191), ((void *)0));
    return 0;
  }
  *pout = buffer;
  return bytes_needed;
}

c_fn void ossl_drbg_clear_seed(void * vdrbg, unsigned char * out, size_t outlen) {
  CRYPTO_secure_clear_free(out, outlen, "providers/implementations/rands/drbg.c", 189);
}

c_fn static size_t get_entropy(PROV_DRBG * drbg, unsigned char * * pout, int entropy, size_t min_len, size_t max_len, int prediction_resistance) {
  size_t bytes;
  unsigned int p_str;
  if (drbg->parent == ((void *)0))
    return ossl_prov_get_entropy(drbg->provctx, pout, entropy, min_len, max_len);
  if (drbg->parent_get_seed == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 208, __func__), ERR_set_error)((57), (187), ((void *)0));
    return 0;
  }
  if (!get_parent_strength(drbg, &p_str))
    return 0;
  if (drbg->strength > p_str) {
    (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 218, __func__), ERR_set_error)((57), (194), ((void *)0));
    return 0;
  }
  if (!ossl_drbg_lock_parent(drbg))
    return 0;
  bytes = drbg->parent_get_seed(drbg->parent, pout, entropy > 0 ? entropy : (int)drbg->strength, min_len, max_len, prediction_resistance, (unsigned char *)&drbg, (sizeof((drbg))));
  ossl_drbg_unlock_parent(drbg);
  return bytes;
}

c_fn static void cleanup_entropy(PROV_DRBG * drbg, unsigned char * out, size_t outlen) {
  if (drbg->parent == ((void *)0)) {
    ossl_prov_cleanup_entropy(drbg->provctx, out, outlen);
  } else
    if (drbg->parent_clear_seed != ((void *)0)) {
      if (!ossl_drbg_lock_parent(drbg))
        return;
      drbg->parent_clear_seed(drbg->parent, out, outlen);
      ossl_drbg_unlock_parent(drbg);
    }
}

c_struct prov_drbg_nonce_global_st {
  CRYPTO_RWLOCK * rand_nonce_lock;
  int rand_nonce_count;
};

c_typedef struct prov_drbg_nonce_global_st PROV_DRBG_NONCE_GLOBAL;

c_fn void * ossl_prov_drbg_nonce_ctx_new(OSSL_LIB_CTX * libctx) {
  PROV_DRBG_NONCE_GLOBAL * dngbl = CRYPTO_zalloc((sizeof((*dngbl))), "providers/implementations/rands/drbg.c", 273);
  if (dngbl == ((void *)0))
    return ((void *)0);
  dngbl->rand_nonce_lock = CRYPTO_THREAD_lock_new();
  if (dngbl->rand_nonce_lock == ((void *)0)) {
    CRYPTO_free(dngbl, "providers/implementations/rands/drbg.c", 280);
    return ((void *)0);
  }
  return dngbl;
}

c_fn void ossl_prov_drbg_nonce_ctx_free(void * vdngbl) {
  PROV_DRBG_NONCE_GLOBAL * dngbl = vdngbl;
  if (dngbl == ((void *)0))
    return;
  CRYPTO_THREAD_lock_free(dngbl->rand_nonce_lock);
  CRYPTO_free(dngbl, "providers/implementations/rands/drbg.c", 296);
}

c_struct c2lean_anon_1 {
  void * drbg;
  int count;
};

c_fn static size_t prov_drbg_get_nonce(PROV_DRBG * drbg, unsigned char * * pout, size_t min_len, size_t max_len) {
  size_t ret = 0;
  size_t n;
  unsigned char * buf = ((void *)0);
  OSSL_LIB_CTX * libctx = ossl_prov_ctx_get0_libctx(drbg->provctx);
  PROV_DRBG_NONCE_GLOBAL * dngbl = ossl_lib_ctx_get_data(libctx, 6);
  struct c2lean_anon_1 data;
  if (dngbl == ((void *)0))
    return 0;
  if (drbg->parent != ((void *)0) && drbg->parent_nonce != ((void *)0)) {
    n = drbg->parent_nonce(drbg->parent, ((void *)0), 0, drbg->min_noncelen, drbg->max_noncelen);
    if (n > 0 && (buf = CRYPTO_malloc(n, "providers/implementations/rands/drbg.c", 319)) != ((void *)0)) {
      ret = drbg->parent_nonce(drbg->parent, buf, 0, drbg->min_noncelen, drbg->max_noncelen);
      if (ret == n) {
        *pout = buf;
        return ret;
      }
      CRYPTO_free(buf, "providers/implementations/rands/drbg.c", 326);
    }
  }
  memset(&data, 0, (sizeof((data))));
  data.drbg = drbg;
  if (!CRYPTO_atomic_add(&dngbl->rand_nonce_count, 1, &data.count, dngbl->rand_nonce_lock))
    return 0;
  return ossl_prov_get_nonce(drbg->provctx, pout, min_len, max_len, &data, (sizeof((data))));
}

c_fn int ossl_prov_drbg_instantiate(PROV_DRBG * drbg, unsigned int strength, int prediction_resistance, const unsigned char * pers, size_t perslen) {
  unsigned char * nonce = ((void *)0);
  unsigned char * entropy = ((void *)0);
  size_t noncelen = 0;
  size_t entropylen = 0;
  unsigned int min_entropy;
  size_t min_entropylen;
  size_t max_entropylen;
  if (strength > drbg->strength) {
    (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 359, __func__), ERR_set_error)((57), (181), ((void *)0));
    goto end;
  }
  min_entropy = drbg->strength;
  min_entropylen = drbg->min_entropylen;
  max_entropylen = drbg->max_entropylen;
  if (pers == ((void *)0)) {
    pers = (const unsigned char *)ossl_pers_string;
    perslen = (sizeof((ossl_pers_string)));
  }
  if (perslen > drbg->max_perslen) {
    (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 371, __func__), ERR_set_error)((57), (195), ((void *)0));
    goto end;
  }
  if (drbg->state != 0) {
    if (drbg->state == 2)
      (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 377, __func__), ERR_set_error)((57), (192), ((void *)0));
    else
      (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 379, __func__), ERR_set_error)((57), (185), ((void *)0));
    goto end;
  }
  drbg->state = 2;
  if (drbg->min_noncelen > 0) {
    if (drbg->parent_nonce != ((void *)0)) {
      noncelen = drbg->parent_nonce(drbg->parent, ((void *)0), drbg->strength, drbg->min_noncelen, drbg->max_noncelen);
      if (noncelen == 0) {
        (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 391, __func__), ERR_set_error)((57), (190), ((void *)0));
        goto end;
      }
      nonce = CRYPTO_malloc(noncelen, "providers/implementations/rands/drbg.c", 394);
      if (nonce == ((void *)0)) {
        (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 396, __func__), ERR_set_error)((57), (190), ((void *)0));
        goto end;
      }
      if (noncelen != drbg->parent_nonce(drbg->parent, nonce, drbg->strength, drbg->min_noncelen, drbg->max_noncelen)) {
        (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 400, __func__), ERR_set_error)((57), (190), ((void *)0));
        goto end;
      }
    } else
      if (drbg->parent != ((void *)0)) {
        min_entropy += drbg->strength / 2;
        min_entropylen += drbg->min_noncelen;
        max_entropylen += drbg->max_noncelen;
      } else {
        noncelen = prov_drbg_get_nonce(drbg, &nonce, drbg->min_noncelen, drbg->max_noncelen);
        if (noncelen < drbg->min_noncelen || noncelen > drbg->max_noncelen) {
          (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 423, __func__), ERR_set_error)((57), (190), ((void *)0));
          goto end;
        }
      }
  }
  drbg->reseed_next_counter = __c11_atomic_load((&drbg->reseed_counter), memory_order_relaxed);
  if (drbg->reseed_next_counter) {
    drbg->reseed_next_counter++;
    if (!drbg->reseed_next_counter)
      drbg->reseed_next_counter = 1;
  }
  entropylen = get_entropy(drbg, &entropy, min_entropy, min_entropylen, max_entropylen, prediction_resistance);
  if (entropylen < min_entropylen || entropylen > max_entropylen) {
    (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 442, __func__), ERR_set_error)((57), (189), ((void *)0));
    goto end;
  }
  if (!drbg->instantiate(drbg, entropy, entropylen, nonce, noncelen, pers, perslen)) {
    cleanup_entropy(drbg, entropy, entropylen);
    (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 449, __func__), ERR_set_error)((57), (188), ((void *)0));
    goto end;
  }
  cleanup_entropy(drbg, entropy, entropylen);
  drbg->state = 1;
  drbg->generate_counter = 1;
  drbg->reseed_time = time(((void *)0));
  __c11_atomic_store((&drbg->reseed_counter), (drbg->reseed_next_counter), memory_order_relaxed);
  end:
  if (nonce != ((void *)0))
    ossl_prov_cleanup_nonce(drbg->provctx, nonce, noncelen);
  if (drbg->state == 1)
    return 1;
  return 0;
}

c_fn int ossl_prov_drbg_uninstantiate(PROV_DRBG * drbg) {
  drbg->state = 0;
  return 1;
}

c_fn static int ossl_prov_drbg_reseed_unlocked(PROV_DRBG * drbg, int prediction_resistance, const unsigned char * ent, size_t ent_len, const unsigned char * adin, size_t adinlen) {
  unsigned char * entropy = ((void *)0);
  size_t entropylen = 0;
  if (!ossl_prov_is_running())
    return 0;
  if (drbg->state != 1) {
    rand_drbg_restart(drbg);
    if (drbg->state == 2) {
      (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 498, __func__), ERR_set_error)((57), (192), ((void *)0));
      return 0;
    }
    if (drbg->state == 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 502, __func__), ERR_set_error)((57), (193), ((void *)0));
      return 0;
    }
  }
  if (ent != ((void *)0)) {
    if (ent_len < drbg->min_entropylen) {
      (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 509, __func__), ERR_set_error)((36), (124), ((void *)0));
      drbg->state = 2;
      return 0;
    }
    if (ent_len > drbg->max_entropylen) {
      (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 514, __func__), ERR_set_error)((36), (106), ((void *)0));
      drbg->state = 2;
      return 0;
    }
  }
  if (adin == ((void *)0)) {
    adinlen = 0;
  } else
    if (adinlen > drbg->max_adinlen) {
      (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 523, __func__), ERR_set_error)((57), (184), ((void *)0));
      return 0;
    }
  drbg->state = 2;
  drbg->reseed_next_counter = __c11_atomic_load((&drbg->reseed_counter), memory_order_relaxed);
  if (drbg->reseed_next_counter) {
    drbg->reseed_next_counter++;
    if (!drbg->reseed_next_counter)
      drbg->reseed_next_counter = 1;
  }
  if (ent != ((void *)0)) {
    if (!drbg->reseed(drbg, ent, ent_len, adin, adinlen)) {
      (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 551, __func__), ERR_set_error)((57), (204), ((void *)0));
      return 0;
    }
    adin = ((void *)0);
    adinlen = 0;
  }
  entropylen = get_entropy(drbg, &entropy, drbg->strength, drbg->min_entropylen, drbg->max_entropylen, prediction_resistance);
  if (entropylen < drbg->min_entropylen || entropylen > drbg->max_entropylen) {
    (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 566, __func__), ERR_set_error)((57), (189), ((void *)0));
    goto end;
  }
  if (!drbg->reseed(drbg, entropy, entropylen, adin, adinlen))
    goto end;
  drbg->state = 1;
  drbg->generate_counter = 1;
  drbg->reseed_time = time(((void *)0));
  __c11_atomic_store((&drbg->reseed_counter), (drbg->reseed_next_counter), memory_order_relaxed);
  if (drbg->parent != ((void *)0))
    drbg->parent_reseed_counter = get_parent_reseed_count(drbg);
  end:
  cleanup_entropy(drbg, entropy, entropylen);
  if (drbg->state == 1)
    return 1;
  return 0;
}

c_fn int ossl_prov_drbg_reseed(PROV_DRBG * drbg, int prediction_resistance, const unsigned char * ent, size_t ent_len, const unsigned char * adin, size_t adinlen) {
  int ret;
  if (drbg->lock != ((void *)0) && !CRYPTO_THREAD_write_lock(drbg->lock))
    return 0;
  ret = ossl_prov_drbg_reseed_unlocked(drbg, prediction_resistance, ent, ent_len, adin, adinlen);
  if (drbg->lock != ((void *)0))
    CRYPTO_THREAD_unlock(drbg->lock);
  return ret;
}

c_fn int ossl_prov_drbg_generate(PROV_DRBG * drbg, unsigned char * out, size_t outlen, unsigned int strength, int prediction_resistance, const unsigned char * adin, size_t adinlen) {
  int fork_id;
  int reseed_required = 0;
  int ret = 0;
  time_t reseed_time_interval = drbg->reseed_time_interval;
  time_t now = 0;
  if (!ossl_prov_is_running())
    return 0;
  fork_id = openssl_get_fork_id();
  if (reseed_time_interval > 0)
    now = time(((void *)0));
  if (drbg->lock != ((void *)0) && !CRYPTO_THREAD_write_lock(drbg->lock))
    return 0;
  if (drbg->state != 1) {
    rand_drbg_restart(drbg);
    if (drbg->state == 2) {
      (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 648, __func__), ERR_set_error)((57), (192), ((void *)0));
      goto err;
    }
    if (drbg->state == 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 652, __func__), ERR_set_error)((57), (193), ((void *)0));
      goto err;
    }
  }
  if (strength > drbg->strength) {
    (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 657, __func__), ERR_set_error)((57), (181), ((void *)0));
    goto err;
  }
  if (outlen > drbg->max_request) {
    (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 662, __func__), ERR_set_error)((57), (196), ((void *)0));
    goto err;
  }
  if (adinlen > drbg->max_adinlen) {
    (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 666, __func__), ERR_set_error)((57), (184), ((void *)0));
    goto err;
  }
  if (drbg->fork_id != fork_id) {
    drbg->fork_id = fork_id;
    reseed_required = 1;
  }
  if (drbg->reseed_interval > 0) {
    if (drbg->generate_counter >= drbg->reseed_interval)
      reseed_required = 1;
  }
  if (reseed_time_interval > 0) {
    if (now < drbg->reseed_time || now - drbg->reseed_time >= reseed_time_interval)
      reseed_required = 1;
  }
  if (drbg->parent != ((void *)0) && get_parent_reseed_count(drbg) != drbg->parent_reseed_counter)
    reseed_required = 1;
  if (reseed_required || prediction_resistance) {
    if (!ossl_prov_drbg_reseed_unlocked(drbg, prediction_resistance, ((void *)0), 0, adin, adinlen)) {
      (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 691, __func__), ERR_set_error)((57), (197), ((void *)0));
      goto err;
    }
    adin = ((void *)0);
    adinlen = 0;
  }
  if (!drbg->generate(drbg, out, outlen, adin, adinlen)) {
    drbg->state = 2;
    (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 700, __func__), ERR_set_error)((57), (191), ((void *)0));
    goto err;
  }
  drbg->generate_counter++;
  ret = 1;
  err:
  if (drbg->lock != ((void *)0))
    CRYPTO_THREAD_unlock(drbg->lock);
  return ret;
}

c_fn static int rand_drbg_restart(PROV_DRBG * drbg) {
  if (drbg->state == 2)
    drbg->uninstantiate(drbg);
  if (drbg->state == 0)
    ossl_prov_drbg_instantiate(drbg, drbg->strength, 0, ((void *)0), 0);
  return drbg->state == 1;
}

c_fn static const OSSL_DISPATCH * find_call(const OSSL_DISPATCH * dispatch, int function) {
  if (dispatch != ((void *)0))
    while (dispatch->function_id != 0) {
      if (dispatch->function_id == function)
        return dispatch;
      dispatch++;
    }
  return ((void *)0);
}

c_fn int ossl_drbg_enable_locking(void * vctx) {
  PROV_DRBG * drbg = vctx;
  if (drbg != ((void *)0) && drbg->lock == ((void *)0)) {
    if (drbg->parent_enable_locking != ((void *)0))
      if (!drbg->parent_enable_locking(drbg->parent)) {
        (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 765, __func__), ERR_set_error)((57), (182), ((void *)0));
        return 0;
      }
    drbg->lock = CRYPTO_THREAD_lock_new();
    if (drbg->lock == ((void *)0)) {
      (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 770, __func__), ERR_set_error)((57), (180), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_fn PROV_DRBG * ossl_rand_drbg_new(void * provctx, void * parent, const OSSL_DISPATCH * p_dispatch, int (*dnew)(PROV_DRBG *), void (*dfree)(void *), int (*instantiate)(PROV_DRBG *, const unsigned char *, size_t, const unsigned char *, size_t, const unsigned char *, size_t), int (*uninstantiate)(PROV_DRBG *), int (*reseed)(PROV_DRBG *, const unsigned char *, size_t, const unsigned char *, size_t), int (*generate)(PROV_DRBG *, unsigned char *, size_t, const unsigned char *, size_t)) {
  PROV_DRBG * drbg;
  unsigned int p_str;
  const OSSL_DISPATCH * pfunc;
  if (!ossl_prov_is_running())
    return ((void *)0);
  drbg = CRYPTO_zalloc((sizeof((*drbg))), "providers/implementations/rands/drbg.c", 805);
  if (drbg == ((void *)0))
    return ((void *)0);
  drbg->provctx = provctx;
  drbg->instantiate = instantiate;
  drbg->uninstantiate = uninstantiate;
  drbg->reseed = reseed;
  drbg->generate = generate;
  drbg->fork_id = openssl_get_fork_id();
  drbg->parent = parent;
  if ((pfunc = find_call(p_dispatch, 8)) != ((void *)0))
    drbg->parent_enable_locking = OSSL_FUNC_rand_enable_locking(pfunc);
  if ((pfunc = find_call(p_dispatch, 9)) != ((void *)0))
    drbg->parent_lock = OSSL_FUNC_rand_lock(pfunc);
  if ((pfunc = find_call(p_dispatch, 10)) != ((void *)0))
    drbg->parent_unlock = OSSL_FUNC_rand_unlock(pfunc);
  if ((pfunc = find_call(p_dispatch, 15)) != ((void *)0))
    drbg->parent_get_ctx_params = OSSL_FUNC_rand_get_ctx_params(pfunc);
  if ((pfunc = find_call(p_dispatch, 7)) != ((void *)0))
    drbg->parent_nonce = OSSL_FUNC_rand_nonce(pfunc);
  if ((pfunc = find_call(p_dispatch, 18)) != ((void *)0))
    drbg->parent_get_seed = OSSL_FUNC_rand_get_seed(pfunc);
  if ((pfunc = find_call(p_dispatch, 19)) != ((void *)0))
    drbg->parent_clear_seed = OSSL_FUNC_rand_clear_seed(pfunc);
  drbg->max_entropylen = (2147483647);
  drbg->max_noncelen = (2147483647);
  drbg->max_perslen = (2147483647);
  drbg->max_adinlen = (2147483647);
  drbg->generate_counter = 1;
  drbg->reseed_counter = 1;
  drbg->reseed_interval = (1 << 8);
  drbg->reseed_time_interval = (60 * 60);
  if (!dnew(drbg))
    goto err;
  if (parent != ((void *)0)) {
    if (!get_parent_strength(drbg, &p_str))
      goto err;
    if (drbg->strength > p_str) {
      (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 854, __func__), ERR_set_error)((57), (194), ((void *)0));
      goto err;
    }
  }
  return drbg;
  err:
  dfree(drbg);
  return ((void *)0);
}

c_fn void ossl_rand_drbg_free(PROV_DRBG * drbg) {
  if (drbg == ((void *)0))
    return;
  CRYPTO_THREAD_lock_free(drbg->lock);
  CRYPTO_free(drbg, "providers/implementations/rands/drbg.c", 875);
}

c_fn int ossl_drbg_get_ctx_params(PROV_DRBG * drbg, const struct drbg_get_ctx_params_st * p) {
  if (p->state != ((void *)0) && !OSSL_PARAM_set_int(p->state, drbg->state))
    return 0;
  if (p->str != ((void *)0) && !OSSL_PARAM_set_int(p->str, drbg->strength))
    return 0;
  if (p->minentlen != ((void *)0) && !OSSL_PARAM_set_size_t(p->minentlen, drbg->min_entropylen))
    return 0;
  if (p->maxentlen != ((void *)0) && !OSSL_PARAM_set_size_t(p->maxentlen, drbg->max_entropylen))
    return 0;
  if (p->minnonlen != ((void *)0) && !OSSL_PARAM_set_size_t(p->minnonlen, drbg->min_noncelen))
    return 0;
  if (p->maxnonlen != ((void *)0) && !OSSL_PARAM_set_size_t(p->maxnonlen, drbg->max_noncelen))
    return 0;
  if (p->maxperlen != ((void *)0) && !OSSL_PARAM_set_size_t(p->maxperlen, drbg->max_perslen))
    return 0;
  if (p->maxadlen != ((void *)0) && !OSSL_PARAM_set_size_t(p->maxadlen, drbg->max_adinlen))
    return 0;
  if (p->reseed_req != ((void *)0) && !OSSL_PARAM_set_uint(p->reseed_req, drbg->reseed_interval))
    return 0;
  if (p->reseed_time != ((void *)0) && !OSSL_PARAM_set_time_t(p->reseed_time, drbg->reseed_time))
    return 0;
  if (p->reseed_int != ((void *)0) && !OSSL_PARAM_set_time_t(p->reseed_int, drbg->reseed_time_interval))
    return 0;
  if (!1)
    return 0;
  return 1;
}

c_fn int ossl_drbg_get_ctx_params_no_lock(PROV_DRBG * drbg, const struct drbg_get_ctx_params_st * p, const OSSL_PARAM * params, int * complete) {
  size_t cnt = 0;
  if (p->maxreq != ((void *)0)) {
    if (!OSSL_PARAM_set_size_t(p->maxreq, drbg->max_request))
      return 0;
    cnt++;
  }
  if (p->reseed_cnt != ((void *)0)) {
    if (!OSSL_PARAM_set_uint(p->reseed_cnt, __c11_atomic_load((&drbg->reseed_counter), memory_order_relaxed)))
      return 0;
    cnt++;
  }
  if (params[cnt].key == ((void *)0))
    *complete = 1;
  else
    *complete = 0;
  return 1;
}

c_fn int ossl_drbg_set_ctx_params(PROV_DRBG * drbg, const struct drbg_set_ctx_params_st * p) {
  if (p->reseed_req != ((void *)0) && !OSSL_PARAM_get_uint(p->reseed_req, &drbg->reseed_interval))
    return 0;
  if (p->reseed_time != ((void *)0) && !OSSL_PARAM_get_time_t(p->reseed_time, &drbg->reseed_time_interval))
    return 0;
  return 1;
}

c_fn int ossl_drbg_verify_digest(PROV_DRBG * drbg, OSSL_LIB_CTX * libctx, const EVP_MD * md) {
  if (EVP_MD_xof(md)) {
    (ERR_new(), ERR_set_debug("providers/implementations/rands/drbg.c", 1021, __func__), ERR_set_error)((57), (183), ((void *)0));
    return 0;
  }
  return 1;
}

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsRands.Drbg
