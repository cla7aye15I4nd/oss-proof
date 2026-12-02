import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoRand.RandLib

open C99

c_tu_begin sourceTU "crypto/rand/rand_lib.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef long __time_t;

c_typedef __time_t time_t;

c_typedef int pthread_once_t;

c_typedef __uint64_t uint64_t;

c_fwd struct async_job_st;

c_typedef struct async_job_st ASYNC_JOB;

c_proto ASYNC_JOB * ASYNC_get_current_job(void);

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct evp_rand_st;

c_typedef struct evp_rand_st EVP_RAND;

c_fwd struct evp_rand_ctx_st;

c_typedef struct evp_rand_ctx_st EVP_RAND_CTX;

c_fwd struct rand_meth_st;

c_typedef struct rand_meth_st RAND_METHOD;

c_fwd struct conf_st;

c_typedef struct conf_st CONF;

c_fwd struct ossl_init_settings_st;

c_typedef struct ossl_init_settings_st OPENSSL_INIT_SETTINGS;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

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

c_typedef void (*OSSL_thread_stop_handler_fn)(void *);

c_typedef void CRYPTO_RWLOCK;

c_proto CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void);

c_proto int CRYPTO_THREAD_read_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_proto void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_atomic_load_ptr(void * * ptr, void * * ret, CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_atomic_store_ptr(void * * dst, void * * val, CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_atomic_cmp_exch_ptr(void * * ptr, void * * expect, void * desire, CRYPTO_RWLOCK * lock, int * lock_failed);

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int OPENSSL_init_crypto(uint64_t opts, const OPENSSL_INIT_SETTINGS * settings);

c_typedef pthread_once_t CRYPTO_ONCE;

c_proto int CRYPTO_THREAD_run_once(CRYPTO_ONCE * once, void (*init)(void));

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

c_proto int ERR_count_to_mark(void);

c_global extern const char *const OSSL_ALG_PARAM_mac;

c_global extern const char *const OSSL_DRBG_PARAM_cipher;

c_global extern const char *const OSSL_DRBG_PARAM_digest;

c_global extern const char *const OSSL_DRBG_PARAM_properties;

c_global extern const char *const OSSL_DRBG_PARAM_reseed_requests;

c_global extern const char *const OSSL_DRBG_PARAM_reseed_time_interval;

c_global extern const char *const OSSL_DRBG_PARAM_use_df;

c_proto int OSSL_PROVIDER_unload(OSSL_PROVIDER * prov);

c_proto const char * OSSL_PROVIDER_get0_name(const OSSL_PROVIDER * prov);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_proto OSSL_LIB_CTX * ossl_lib_ctx_get_concrete(OSSL_LIB_CTX * ctx);

c_proto void * ossl_lib_ctx_get_data(OSSL_LIB_CTX * arg0, int arg1);

c_proto const OSSL_PARAM * OSSL_PARAM_locate_const(const OSSL_PARAM * p, const char * key);

c_proto OSSL_PARAM OSSL_PARAM_construct_int(const char * key, int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_uint(const char * key, unsigned int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_time_t(const char * key, time_t * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_fwd struct dso_st;

c_typedef struct dso_st DSO;

c_proto OSSL_PROVIDER * ossl_provider_find(OSSL_LIB_CTX * libctx, const char * name, int noconfig);

c_proto int ossl_provider_random_bytes(const OSSL_PROVIDER * prov, int which, void * buf, size_t n, unsigned int strength);

c_typedef enum { CRYPTO_THREAD_LOCAL_RCU_KEY = 0, CRYPTO_THREAD_LOCAL_DRBG_PRIV_KEY, CRYPTO_THREAD_LOCAL_DRBG_PUB_KEY, CRYPTO_THREAD_LOCAL_ERR_KEY, CRYPTO_THREAD_LOCAL_ASYNC_CTX_KEY, CRYPTO_THREAD_LOCAL_ASYNC_POOL_KEY, CRYPTO_THREAD_LOCAL_TEVENT_KEY, CRYPTO_THREAD_LOCAL_TANDEM_ID_KEY, CRYPTO_THREAD_LOCAL_FIPS_DEFERRED_KEY, CRYPTO_THREAD_LOCAL_RAND_SEED_KEY, CRYPTO_THREAD_LOCAL_KEY_MAX } CRYPTO_THREAD_LOCAL_KEY_ID;

c_proto void * CRYPTO_THREAD_get_local_ex(CRYPTO_THREAD_LOCAL_KEY_ID id, OSSL_LIB_CTX * ctx);

c_proto int CRYPTO_THREAD_set_local_ex(CRYPTO_THREAD_LOCAL_KEY_ID id, OSSL_LIB_CTX * ctx, void * data);

c_proto EVP_RAND * EVP_RAND_fetch(OSSL_LIB_CTX * libctx, const char * algorithm, const char * properties);

c_proto void EVP_RAND_free(EVP_RAND * rand);

c_proto EVP_RAND_CTX * EVP_RAND_CTX_new(EVP_RAND * rand, EVP_RAND_CTX * parent);

c_proto void EVP_RAND_CTX_free(EVP_RAND_CTX * ctx);

c_proto const OSSL_PARAM * EVP_RAND_CTX_settable_params(EVP_RAND_CTX * ctx);

c_proto int EVP_RAND_instantiate(EVP_RAND_CTX * ctx, unsigned int strength, int prediction_resistance, const unsigned char * pstr, size_t pstr_len, const OSSL_PARAM * params);

c_proto int EVP_RAND_generate(EVP_RAND_CTX * ctx, unsigned char * out, size_t outlen, unsigned int strength, int prediction_resistance, const unsigned char * addin, size_t addin_len);

c_proto int EVP_RAND_reseed(EVP_RAND_CTX * ctx, int prediction_resistance, const unsigned char * ent, size_t ent_len, const unsigned char * addin, size_t addin_len);

c_proto int EVP_RAND_enable_locking(EVP_RAND_CTX * ctx);

c_proto int EVP_RAND_get_state(EVP_RAND_CTX * ctx);

c_struct rand_meth_st {
  int (*seed)(const void *, int);
  int (*bytes)(unsigned char *, int);
  void (*cleanup)(void);
  int (*add)(const void *, int, double);
  int (*pseudorand)(unsigned char *, int);
  int (*status)(void);
};

c_proto extern int RAND_set_rand_method(const RAND_METHOD * meth);

c_proto extern const RAND_METHOD * RAND_get_rand_method(void);

c_proto extern RAND_METHOD * RAND_OpenSSL(void);

c_proto int RAND_priv_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_proto int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength);

c_proto EVP_RAND_CTX * RAND_get0_primary(OSSL_LIB_CTX * ctx);

c_proto void RAND_seed(const void * buf, int num);

c_proto int RAND_set1_random_provider(OSSL_LIB_CTX * ctx, OSSL_PROVIDER * p);

c_struct rand_pool_st {
  unsigned char * buffer;
  size_t len;
  int attached;
  int secure;
  size_t min_len;
  size_t max_len;
  size_t alloc_len;
  size_t entropy;
  size_t entropy_requested;
};

c_typedef struct rand_pool_st RAND_POOL;

c_proto RAND_POOL * ossl_rand_pool_new(int entropy_requested, int secure, size_t min_len, size_t max_len);

c_proto void ossl_rand_pool_free(RAND_POOL * pool);

c_proto const unsigned char * ossl_rand_pool_buffer(RAND_POOL * pool);

c_proto size_t ossl_rand_pool_entropy(RAND_POOL * pool);

c_proto size_t ossl_rand_pool_length(RAND_POOL * pool);

c_proto int ossl_rand_pool_init(void);

c_proto void ossl_rand_pool_cleanup(void);

c_proto void ossl_rand_pool_keep_random_devices_open(int keep);

c_proto size_t ossl_pool_acquire_entropy(RAND_POOL * pool);

c_proto int ossl_init_thread_start(const void * index, void * arg, OSSL_thread_stop_handler_fn handfn);

c_global extern RAND_METHOD ossl_rand_meth;

c_proto void ossl_release_default_drbg_ctx(void);

c_struct rand_global_st {
  CRYPTO_RWLOCK * lock;
  EVP_RAND_CTX * seed;
  EVP_RAND_CTX * primary;
  OSSL_PROVIDER * random_provider;
  char * random_provider_name;
  char * rng_name;
  char * rng_cipher;
  char * rng_digest;
  char * rng_propq;
  char * seed_name;
  char * seed_propq;
  int seed_strict;
};

c_typedef struct rand_global_st RAND_GLOBAL;

c_proto static EVP_RAND_CTX * rand_get0_primary(OSSL_LIB_CTX * ctx, RAND_GLOBAL * dgbl);

c_proto static EVP_RAND_CTX * rand_get0_public(OSSL_LIB_CTX * ctx, RAND_GLOBAL * dgbl);

c_proto static EVP_RAND_CTX * rand_get0_private(OSSL_LIB_CTX * ctx, RAND_GLOBAL * dgbl);

c_fn static RAND_GLOBAL * rand_get_global(OSSL_LIB_CTX * libctx) {
  return ossl_lib_ctx_get_data(libctx, 5);
}

c_typedef struct {
  char * section;
  char * name;
  char * value;
} CONF_VALUE;

c_fwd struct stack_st_CONF_VALUE;

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_CONF_VALUE_sk_type(const struct stack_st_CONF_VALUE * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_fwd union lh_CONF_VALUE_dummy;

c_union lh_CONF_VALUE_dummy {
  void * d1;
  unsigned long d2;
  int d3;
};

c_struct lhash_st_CONF_VALUE {
  union lh_CONF_VALUE_dummy dummy;
};

c_fwd struct conf_method_st;

c_typedef struct conf_method_st CONF_METHOD;

c_struct conf_method_st {
  const char * name;
  CONF * (*create)(CONF_METHOD *);
  int (*init)(CONF *);
  int (*destroy)(CONF *);
  int (*destroy_data)(CONF *);
  int (*load_bio)(CONF *, BIO *, long *);
  int (*dump)(const CONF *, BIO *);
  int (*is_number)(const CONF *, char);
  int (*to_int)(const CONF *, char);
  int (*load)(CONF *, const char *, long *);
};

c_struct conf_st {
  CONF_METHOD * meth;
  void * meth_data;
  struct lhash_st_CONF_VALUE * data;
  int flag_dollarid;
  int flag_abspath;
  char * includedir;
  OSSL_LIB_CTX * libctx;
};

c_fwd struct conf_imodule_st;

c_typedef struct conf_imodule_st CONF_IMODULE;

c_fwd struct conf_module_st;

c_typedef struct conf_module_st CONF_MODULE;

c_typedef_fn int conf_init_func(CONF_IMODULE *, const CONF *);

c_typedef_fn void conf_finish_func(CONF_IMODULE *);

c_proto OSSL_LIB_CTX * NCONF_get0_libctx(const CONF * conf);

c_proto struct stack_st_CONF_VALUE * NCONF_get_section(const CONF * conf, const char * section);

c_proto int CONF_module_add(const char * name, conf_init_func * ifunc, conf_finish_func * ffunc);

c_proto const char * CONF_imodule_get_value(const CONF_IMODULE * md);

c_struct ossl_init_settings_st {
  char * filename;
  char * appname;
  unsigned long flags;
};

c_struct conf_module_st {
  DSO * dso;
  char * name;
  conf_init_func * init;
  conf_finish_func * finish;
  int links;
  void * usr_data;
};

c_struct conf_imodule_st {
  CONF_MODULE * pmod;
  OSSL_LIB_CTX * libctx;
  char * name;
  char * value;
  unsigned long flags;
  void * usr_data;
};

c_proto int ossl_conf_parse_bool(const char * value, int * result);

c_global static const char random_provider_fips_name[5] = "fips";

c_fn static int set_random_provider_name(RAND_GLOBAL * dgbl, const char * name) {
  if (dgbl->random_provider_name != ((void *)0) && OPENSSL_strcasecmp(dgbl->random_provider_name, name) == 0)
    return 1;
  CRYPTO_free(dgbl->random_provider_name, "crypto/rand/rand_lib.c", 116);
  dgbl->random_provider_name = CRYPTO_strdup(name, "crypto/rand/rand_lib.c", 117);
  return dgbl->random_provider_name != ((void *)0);
}

c_global static CRYPTO_RWLOCK * rand_meth_lock;

c_global static const RAND_METHOD * default_RAND_meth;

c_global static CRYPTO_ONCE rand_init = 0;

c_global static int rand_inited = 0;

c_proto static int do_rand_init(void);

c_global static int do_rand_init_ossl_ret_ = 0;

c_fn static void do_rand_init_ossl_(void) {
  do_rand_init_ossl_ret_ = do_rand_init();
}

c_fn static int do_rand_init(void) {
  rand_meth_lock = CRYPTO_THREAD_lock_new();
  if (rand_meth_lock == ((void *)0))
    goto err;
  if (!ossl_rand_pool_init())
    goto err;
  rand_inited = 1;
  return 1;
  err:
  CRYPTO_THREAD_lock_free(rand_meth_lock);
  rand_meth_lock = ((void *)0);
  return 0;
}

c_fn void ossl_rand_cleanup_int(void) {
  const RAND_METHOD * meth = default_RAND_meth;
  if (!rand_inited)
    return;
  if (meth != ((void *)0) && meth->cleanup != ((void *)0))
    meth->cleanup();
  RAND_set_rand_method(((void *)0));
  ossl_rand_pool_cleanup();
  CRYPTO_THREAD_lock_free(rand_meth_lock);
  rand_meth_lock = ((void *)0);
  ossl_release_default_drbg_ctx();
  rand_inited = 0;
}

c_fn void RAND_keep_random_devices_open(int keep) {
  if ((CRYPTO_THREAD_run_once(&rand_init, do_rand_init_ossl_) ? do_rand_init_ossl_ret_ : 0))
    ossl_rand_pool_keep_random_devices_open(keep);
}

c_fn int RAND_poll(void) {
  static const char salt[8] = "polling";
  const RAND_METHOD * meth = RAND_get_rand_method();
  int ret = meth == RAND_OpenSSL();
  if (meth == ((void *)0))
    return 0;
  if (!ret) {
    RAND_POOL * pool = ossl_rand_pool_new(256, 1, (256 + 7) / 8, (256 * 3 * (256 / 16)));
    if (pool == ((void *)0))
      return 0;
    if (ossl_pool_acquire_entropy(pool) == 0)
      goto err;
    if (meth->add == ((void *)0) || meth->add(ossl_rand_pool_buffer(pool), (int)ossl_rand_pool_length(pool), (ossl_rand_pool_entropy(pool) / __c_flt "8.0")) == 0)
      goto err;
    ret = 1;
    err:
    ossl_rand_pool_free(pool);
    return ret;
  }
  RAND_seed(salt, (sizeof((salt))));
  return 1;
}

c_fn static int rand_set_rand_method_internal(const RAND_METHOD * meth, ENGINE * e) {
  if (!__builtin_expect(!!((e == ((void *)0)) != 0), 1))
    return 0;
  if (!(CRYPTO_THREAD_run_once(&rand_init, do_rand_init_ossl_) ? do_rand_init_ossl_ret_ : 0))
    return 0;
  if (!CRYPTO_atomic_store_ptr((void * *)&default_RAND_meth, (void * *)&meth, rand_meth_lock))
    return 0;
  return 1;
}

c_fn int RAND_set_rand_method(const RAND_METHOD * meth) {
  return rand_set_rand_method_internal(meth, ((void *)0));
}

c_fn const RAND_METHOD * RAND_get_rand_method(void) {
  const RAND_METHOD * tmp_meth = ((void *)0);
  int lock_failed;
  if (!(CRYPTO_THREAD_run_once(&rand_init, do_rand_init_ossl_) ? do_rand_init_ossl_ret_ : 0))
    goto end;
  if (CRYPTO_atomic_load_ptr((void * *)&default_RAND_meth, (void * *)&tmp_meth, rand_meth_lock)) {
    if (tmp_meth != ((void *)0))
      return tmp_meth;
  } else {
    return ((void *)0);
  }
  if (CRYPTO_atomic_cmp_exch_ptr((void * *)&default_RAND_meth, (void * *)&tmp_meth, (void *)&ossl_rand_meth, rand_meth_lock, &lock_failed)) {
    tmp_meth = &ossl_rand_meth;
  } else {
    if (lock_failed == 1)
      return ((void *)0);
  }
  end:
  return tmp_meth;
}

c_fn void RAND_seed(const void * buf, int num) {
  EVP_RAND_CTX * drbg;
  const RAND_METHOD * meth = RAND_get_rand_method();
  if (meth != ((void *)0) && meth->seed != ((void *)0)) {
    meth->seed(buf, num);
    return;
  }
  drbg = RAND_get0_primary(((void *)0));
  if (drbg != ((void *)0) && num > 0)
    EVP_RAND_reseed(drbg, 0, ((void *)0), 0, buf, num);
}

c_fn void RAND_add(const void * buf, int num, double randomness) {
  EVP_RAND_CTX * drbg;
  const RAND_METHOD * meth = RAND_get_rand_method();
  if (meth != ((void *)0) && meth->add != ((void *)0)) {
    meth->add(buf, num, randomness);
    return;
  }
  drbg = RAND_get0_primary(((void *)0));
  if (drbg != ((void *)0) && num > 0)
    EVP_RAND_reseed(drbg, 0, ((void *)0), 0, buf, num);
}

c_fn int RAND_pseudo_bytes(unsigned char * buf, int num) {
  const RAND_METHOD * meth = RAND_get_rand_method();
  if (meth != ((void *)0) && meth->pseudorand != ((void *)0))
    return meth->pseudorand(buf, num);
  (ERR_new(), ERR_set_debug("crypto/rand/rand_lib.c", 332, __func__), ERR_set_error)((36), (101), ((void *)0));
  return -1;
}

c_fn int RAND_status(void) {
  EVP_RAND_CTX * rand;
  const RAND_METHOD * meth = RAND_get_rand_method();
  if (meth != ((void *)0) && meth != RAND_OpenSSL())
    return meth->status != ((void *)0) ? meth->status() : 0;
  if ((rand = RAND_get0_primary(((void *)0))) == ((void *)0))
    return 0;
  return EVP_RAND_get_state(rand) == 1;
}

c_fn int RAND_priv_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength) {
  RAND_GLOBAL * dgbl;
  EVP_RAND_CTX * rand;
  const RAND_METHOD * meth = RAND_get_rand_method();
  if (meth != ((void *)0) && meth != RAND_OpenSSL()) {
    if (num > 2147483647) {
      (ERR_new(), ERR_set_debug("crypto/rand/rand_lib.c", 376, __func__), ERR_set_error)((36), (105), ((void *)0));
      return -1;
    }
    if (meth->bytes != ((void *)0))
      return meth->bytes(buf, (int)num);
    (ERR_new(), ERR_set_debug("crypto/rand/rand_lib.c", 381, __func__), ERR_set_error)((36), (101), ((void *)0));
    return -1;
  }
  dgbl = rand_get_global(ctx);
  if (dgbl == ((void *)0))
    return 0;
  if (dgbl->random_provider != ((void *)0))
    return ossl_provider_random_bytes(dgbl->random_provider, 1, buf, num, strength);
  rand = rand_get0_private(ctx, dgbl);
  if (rand != ((void *)0))
    return EVP_RAND_generate(rand, buf, num, strength, 0, ((void *)0), 0);
  return 0;
}

c_fn int RAND_priv_bytes(unsigned char * buf, int num) {
  if (num < 0)
    return 0;
  return RAND_priv_bytes_ex(((void *)0), buf, (size_t)num, 0);
}

c_fn int RAND_bytes_ex(OSSL_LIB_CTX * ctx, unsigned char * buf, size_t num, unsigned int strength) {
  RAND_GLOBAL * dgbl;
  EVP_RAND_CTX * rand;
  const RAND_METHOD * meth = RAND_get_rand_method();
  if (meth != ((void *)0) && meth != RAND_OpenSSL()) {
    if (num > 2147483647) {
      (ERR_new(), ERR_set_debug("crypto/rand/rand_lib.c", 419, __func__), ERR_set_error)((36), (105), ((void *)0));
      return -1;
    }
    if (meth->bytes != ((void *)0))
      return meth->bytes(buf, (int)num);
    (ERR_new(), ERR_set_debug("crypto/rand/rand_lib.c", 424, __func__), ERR_set_error)((36), (101), ((void *)0));
    return -1;
  }
  dgbl = rand_get_global(ctx);
  if (dgbl == ((void *)0))
    return 0;
  if (dgbl->random_provider != ((void *)0))
    return ossl_provider_random_bytes(dgbl->random_provider, 0, buf, num, strength);
  rand = rand_get0_public(ctx, dgbl);
  if (rand != ((void *)0))
    return EVP_RAND_generate(rand, buf, num, strength, 0, ((void *)0), 0);
  return 0;
}

c_fn int RAND_bytes(unsigned char * buf, int num) {
  if (num < 0)
    return 0;
  return RAND_bytes_ex(((void *)0), buf, (size_t)num, 0);
}

c_fn void * ossl_rand_ctx_new(OSSL_LIB_CTX * libctx) {
  RAND_GLOBAL * dgbl = CRYPTO_zalloc((sizeof((*dgbl))), "crypto/rand/rand_lib.c", 459);
  if (dgbl == ((void *)0))
    return ((void *)0);
  dgbl->seed_strict = -1;
  OPENSSL_init_crypto(262144L, ((void *)0));
  dgbl->random_provider_name = CRYPTO_strdup(random_provider_fips_name, "crypto/rand/rand_lib.c", 474);
  if (dgbl->random_provider_name == ((void *)0))
    goto err0;
  dgbl->lock = CRYPTO_THREAD_lock_new();
  if (dgbl->lock == ((void *)0))
    goto err1;
  return dgbl;
  err1:
  CRYPTO_THREAD_lock_free(dgbl->lock);
  err0:
  CRYPTO_free(dgbl->random_provider_name, "crypto/rand/rand_lib.c", 489);
  CRYPTO_free(dgbl, "crypto/rand/rand_lib.c", 491);
  return ((void *)0);
}

c_fn void ossl_rand_ctx_free(void * vdgbl) {
  RAND_GLOBAL * dgbl = vdgbl;
  if (dgbl == ((void *)0))
    return;
  CRYPTO_THREAD_lock_free(dgbl->lock);
  EVP_RAND_CTX_free(dgbl->primary);
  EVP_RAND_CTX_free(dgbl->seed);
  CRYPTO_free(dgbl->random_provider_name, "crypto/rand/rand_lib.c", 506);
  CRYPTO_free(dgbl->rng_name, "crypto/rand/rand_lib.c", 508);
  CRYPTO_free(dgbl->rng_cipher, "crypto/rand/rand_lib.c", 509);
  CRYPTO_free(dgbl->rng_digest, "crypto/rand/rand_lib.c", 510);
  CRYPTO_free(dgbl->rng_propq, "crypto/rand/rand_lib.c", 511);
  CRYPTO_free(dgbl->seed_name, "crypto/rand/rand_lib.c", 512);
  CRYPTO_free(dgbl->seed_propq, "crypto/rand/rand_lib.c", 513);
  CRYPTO_free(dgbl, "crypto/rand/rand_lib.c", 515);
}

c_fn static void rand_delete_thread_state(void * arg) {
  OSSL_LIB_CTX * ctx = arg;
  RAND_GLOBAL * dgbl = rand_get_global(ctx);
  EVP_RAND_CTX * rand;
  if (dgbl == ((void *)0))
    return;
  rand = CRYPTO_THREAD_get_local_ex(CRYPTO_THREAD_LOCAL_DRBG_PUB_KEY, ctx);
  CRYPTO_THREAD_set_local_ex(CRYPTO_THREAD_LOCAL_DRBG_PUB_KEY, ctx, ((void *)0));
  EVP_RAND_CTX_free(rand);
  rand = CRYPTO_THREAD_get_local_ex(CRYPTO_THREAD_LOCAL_DRBG_PRIV_KEY, ctx);
  CRYPTO_THREAD_set_local_ex(CRYPTO_THREAD_LOCAL_DRBG_PRIV_KEY, ctx, ((void *)0));
  EVP_RAND_CTX_free(rand);
}

c_fn static int rand_seed_source_strict(RAND_GLOBAL * dgbl) {
  const char * name;
  if (dgbl->seed_strict >= 0)
    return dgbl->seed_strict;
  name = dgbl->seed_name != ((void *)0) ? dgbl->seed_name : "SEED-SRC";
  return OPENSSL_strcasecmp(name, "JITTER") == 0;
}

c_fn static EVP_RAND_CTX * rand_new_seed(OSSL_LIB_CTX * libctx) {
  EVP_RAND * rand;
  const char * propq;
  char * name;
  EVP_RAND_CTX * ctx = ((void *)0);
  int fallback = 0;
  RAND_GLOBAL * dgbl = rand_get_global(libctx);
  if (dgbl == ((void *)0))
    return ((void *)0);
  propq = dgbl->seed_propq;
  if (dgbl->seed_name != ((void *)0)) {
    name = dgbl->seed_name;
  } else {
    fallback = !rand_seed_source_strict(dgbl);
    name = "SEED-SRC";
  }
  ERR_set_mark();
  rand = EVP_RAND_fetch(libctx, name, propq);
  ERR_pop_to_mark();
  if (rand == ((void *)0)) {
    if (!fallback)
      (ERR_new(), ERR_set_debug("crypto/rand/rand_lib.c", 591, __func__), ERR_set_error)((36), (144), ((void *)0));
    goto err;
  }
  ctx = EVP_RAND_CTX_new(rand, ((void *)0));
  EVP_RAND_free(rand);
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rand/rand_lib.c", 597, __func__), ERR_set_error)((36), (143), ((void *)0));
    goto err;
  }
  if (!EVP_RAND_instantiate(ctx, 0, 0, ((void *)0), 0, ((void *)0))) {
    (ERR_new(), ERR_set_debug("crypto/rand/rand_lib.c", 601, __func__), ERR_set_error)((36), (108), ((void *)0));
    goto err;
  }
  return ctx;
  err:
  EVP_RAND_CTX_free(ctx);
  return ((void *)0);
}

c_struct rand_seed_construction_st {
  ASYNC_JOB * job;
  struct rand_seed_construction_st * next;
};

c_typedef struct rand_seed_construction_st RAND_SEED_CONSTRUCTION;

c_fn static int rand_seed_construction_begin(OSSL_LIB_CTX * ctx, RAND_SEED_CONSTRUCTION * marker) {
  RAND_SEED_CONSTRUCTION * current;
  RAND_SEED_CONSTRUCTION * head;
  ASYNC_JOB * job = ASYNC_get_current_job();
  head = CRYPTO_THREAD_get_local_ex(CRYPTO_THREAD_LOCAL_RAND_SEED_KEY, ctx);
  for (current = head; current != ((void *)0); current = current->next) {
    if (current->job != job)
      continue;
    (ERR_new(), ERR_set_debug("crypto/rand/rand_lib.c", 631, __func__), ERR_set_error)((36), (108), ((void *)0));
    return 0;
  }
  marker->job = job;
  marker->next = head;
  if (!CRYPTO_THREAD_set_local_ex(CRYPTO_THREAD_LOCAL_RAND_SEED_KEY, ctx, marker)) {
    (ERR_new(), ERR_set_debug("crypto/rand/rand_lib.c", 641, __func__), ERR_set_error)((36), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static int rand_seed_construction_end(OSSL_LIB_CTX * ctx, RAND_SEED_CONSTRUCTION * marker) {
  RAND_SEED_CONSTRUCTION * current;
  RAND_SEED_CONSTRUCTION * head;
  head = CRYPTO_THREAD_get_local_ex(CRYPTO_THREAD_LOCAL_RAND_SEED_KEY, ctx);
  if (head == marker) {
    if (!CRYPTO_THREAD_set_local_ex(CRYPTO_THREAD_LOCAL_RAND_SEED_KEY, ctx, marker->next)) {
      (ERR_new(), ERR_set_debug("crypto/rand/rand_lib.c", 656, __func__), ERR_set_error)((36), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
      return 0;
    }
    return 1;
  }
  for (current = head; current != ((void *)0); current = current->next) {
    if (current->next == marker) {
      current->next = marker->next;
      return 1;
    }
  }
  (ERR_new(), ERR_set_debug("crypto/rand/rand_lib.c", 669, __func__), ERR_set_error)((36), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  return 0;
}

c_fn static EVP_RAND_CTX * rand_get0_seed(OSSL_LIB_CTX * ctx, RAND_GLOBAL * dgbl) {
  EVP_RAND_CTX * ret;
  EVP_RAND_CTX * seed;
  RAND_SEED_CONSTRUCTION marker;
  if (!CRYPTO_THREAD_read_lock(dgbl->lock))
    return ((void *)0);
  ret = dgbl->seed;
  CRYPTO_THREAD_unlock(dgbl->lock);
  if (ret != ((void *)0))
    return ret;
  if (!rand_seed_construction_begin(ctx, &marker))
    return ((void *)0);
  seed = rand_new_seed(ctx);
  if (!rand_seed_construction_end(ctx, &marker)) {
    EVP_RAND_CTX_free(seed);
    return ((void *)0);
  }
  if (seed == ((void *)0))
    return ((void *)0);
  if (!CRYPTO_THREAD_write_lock(dgbl->lock)) {
    EVP_RAND_CTX_free(seed);
    return ((void *)0);
  }
  if (dgbl->seed == ((void *)0)) {
    dgbl->seed = seed;
    seed = ((void *)0);
  }
  ret = dgbl->seed;
  CRYPTO_THREAD_unlock(dgbl->lock);
  EVP_RAND_CTX_free(seed);
  return ret;
}

c_fn EVP_RAND_CTX * ossl_rand_get0_seed_noncreating(OSSL_LIB_CTX * ctx) {
  RAND_GLOBAL * dgbl = rand_get_global(ctx);
  EVP_RAND_CTX * ret;
  if (dgbl == ((void *)0))
    return ((void *)0);
  if (!CRYPTO_THREAD_read_lock(dgbl->lock))
    return ((void *)0);
  ret = dgbl->seed;
  CRYPTO_THREAD_unlock(dgbl->lock);
  return ret;
}

c_fn EVP_RAND_CTX * ossl_rand_get0_seed(OSSL_LIB_CTX * ctx) {
  RAND_GLOBAL * dgbl = rand_get_global(ctx);
  if (dgbl == ((void *)0))
    return ((void *)0);
  return rand_get0_seed(ctx, dgbl);
}

c_fn int ossl_rand_seed_source_strict(OSSL_LIB_CTX * ctx) {
  RAND_GLOBAL * dgbl = rand_get_global(ctx);
  return dgbl != ((void *)0) && rand_seed_source_strict(dgbl);
}

c_fn static EVP_RAND_CTX * rand_new_drbg(OSSL_LIB_CTX * libctx, EVP_RAND_CTX * parent, unsigned int reseed_interval, time_t reseed_time_interval) {
  EVP_RAND * rand;
  RAND_GLOBAL * dgbl = rand_get_global(libctx);
  EVP_RAND_CTX * ctx;
  OSSL_PARAM params[9];
  OSSL_PARAM * p = params;
  const OSSL_PARAM * settables;
  char * name;
  char * cipher;
  int use_df = 1;
  if (dgbl == ((void *)0))
    return ((void *)0);
  name = dgbl->rng_name != ((void *)0) ? dgbl->rng_name : "CTR-DRBG";
  rand = EVP_RAND_fetch(libctx, name, dgbl->rng_propq);
  if (rand == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rand/rand_lib.c", 771, __func__), ERR_set_error)((36), (144), ((void *)0));
    return ((void *)0);
  }
  ctx = EVP_RAND_CTX_new(rand, parent);
  EVP_RAND_free(rand);
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rand/rand_lib.c", 777, __func__), ERR_set_error)((36), (143), ((void *)0));
    return ((void *)0);
  }
  settables = EVP_RAND_CTX_settable_params(ctx);
  if (OSSL_PARAM_locate_const(settables, "cipher")) {
    cipher = dgbl->rng_cipher != ((void *)0) ? dgbl->rng_cipher : "AES-256-CTR";
    *p++ = OSSL_PARAM_construct_utf8_string(OSSL_DRBG_PARAM_cipher, cipher, 0);
  }
  if (dgbl->rng_digest != ((void *)0) && OSSL_PARAM_locate_const(settables, "digest"))
    *p++ = OSSL_PARAM_construct_utf8_string(OSSL_DRBG_PARAM_digest, dgbl->rng_digest, 0);
  if (dgbl->rng_propq != ((void *)0))
    *p++ = OSSL_PARAM_construct_utf8_string(OSSL_DRBG_PARAM_properties, dgbl->rng_propq, 0);
  if (OSSL_PARAM_locate_const(settables, "mac"))
    *p++ = OSSL_PARAM_construct_utf8_string(OSSL_ALG_PARAM_mac, "HMAC", 0);
  if (OSSL_PARAM_locate_const(settables, "use_derivation_function"))
    *p++ = OSSL_PARAM_construct_int(OSSL_DRBG_PARAM_use_df, &use_df);
  *p++ = OSSL_PARAM_construct_uint(OSSL_DRBG_PARAM_reseed_requests, &reseed_interval);
  *p++ = OSSL_PARAM_construct_time_t(OSSL_DRBG_PARAM_reseed_time_interval, &reseed_time_interval);
  *p = OSSL_PARAM_construct_end();
  if (!EVP_RAND_instantiate(ctx, 0, 0, ((void *)0), 0, params)) {
    (ERR_new(), ERR_set_debug("crypto/rand/rand_lib.c", 804, __func__), ERR_set_error)((36), (108), ((void *)0));
    EVP_RAND_CTX_free(ctx);
    return ((void *)0);
  }
  return ctx;
}

c_fn static EVP_RAND_CTX * rand_get0_primary(OSSL_LIB_CTX * ctx, RAND_GLOBAL * dgbl) {
  EVP_RAND_CTX * ret;
  EVP_RAND_CTX * seed = ((void *)0);
  EVP_RAND_CTX * primary;
  if (dgbl == ((void *)0))
    return ((void *)0);
  if (!CRYPTO_THREAD_read_lock(dgbl->lock))
    return ((void *)0);
  ret = dgbl->primary;
  CRYPTO_THREAD_unlock(dgbl->lock);
  if (ret != ((void *)0))
    return ret;
  ERR_set_mark();
  seed = rand_get0_seed(ctx, dgbl);
  if (seed == ((void *)0) && ERR_count_to_mark() > 0) {
    ERR_clear_last_mark();
    return ((void *)0);
  }
  ERR_pop_to_mark();
  ret = rand_new_drbg(ctx, seed, (1 << 8), (60 * 60));
  if (ret == ((void *)0))
    return ((void *)0);
  if (!EVP_RAND_enable_locking(ret)) {
    (ERR_new(), ERR_set_debug("crypto/rand/rand_lib.c", 886, __func__), ERR_set_error)((6), (212), ((void *)0));
    EVP_RAND_CTX_free(ret);
    return ((void *)0);
  }
  if (!CRYPTO_THREAD_write_lock(dgbl->lock)) {
    EVP_RAND_CTX_free(ret);
    return ((void *)0);
  }
  primary = dgbl->primary;
  if (primary != ((void *)0)) {
    CRYPTO_THREAD_unlock(dgbl->lock);
    EVP_RAND_CTX_free(ret);
    return primary;
  }
  dgbl->primary = ret;
  CRYPTO_THREAD_unlock(dgbl->lock);
  return ret;
}

c_fn EVP_RAND_CTX * RAND_get0_primary(OSSL_LIB_CTX * ctx) {
  RAND_GLOBAL * dgbl = rand_get_global(ctx);
  return dgbl == ((void *)0) ? ((void *)0) : rand_get0_primary(ctx, dgbl);
}

c_fn static EVP_RAND_CTX * rand_get0_public(OSSL_LIB_CTX * ctx, RAND_GLOBAL * dgbl) {
  EVP_RAND_CTX * rand;
  EVP_RAND_CTX * primary;
  OSSL_LIB_CTX * origctx = ctx;
  ctx = ossl_lib_ctx_get_concrete(ctx);
  if (ctx == ((void *)0))
    return ((void *)0);
  if (dgbl == ((void *)0))
    return ((void *)0);
  rand = CRYPTO_THREAD_get_local_ex(CRYPTO_THREAD_LOCAL_DRBG_PUB_KEY, ctx);
  if (rand == ((void *)0)) {
    primary = rand_get0_primary(origctx, dgbl);
    if (primary == ((void *)0))
      return ((void *)0);
    if (CRYPTO_THREAD_get_local_ex(CRYPTO_THREAD_LOCAL_DRBG_PRIV_KEY, ctx) == ((void *)0) && !ossl_init_thread_start(((void *)0), ctx, rand_delete_thread_state))
      return ((void *)0);
    rand = rand_new_drbg(ctx, primary, (1 << 16), (7 * 60));
    if (!CRYPTO_THREAD_set_local_ex(CRYPTO_THREAD_LOCAL_DRBG_PUB_KEY, ctx, rand)) {
      EVP_RAND_CTX_free(rand);
      rand = ((void *)0);
    }
  }
  return rand;
}

c_fn EVP_RAND_CTX * RAND_get0_public(OSSL_LIB_CTX * ctx) {
  RAND_GLOBAL * dgbl = rand_get_global(ctx);
  return dgbl == ((void *)0) ? ((void *)0) : rand_get0_public(ctx, dgbl);
}

c_fn static EVP_RAND_CTX * rand_get0_private(OSSL_LIB_CTX * ctx, RAND_GLOBAL * dgbl) {
  EVP_RAND_CTX * rand;
  EVP_RAND_CTX * primary;
  OSSL_LIB_CTX * origctx = ctx;
  ctx = ossl_lib_ctx_get_concrete(ctx);
  if (ctx == ((void *)0))
    return ((void *)0);
  rand = CRYPTO_THREAD_get_local_ex(CRYPTO_THREAD_LOCAL_DRBG_PRIV_KEY, ctx);
  if (rand == ((void *)0)) {
    primary = rand_get0_primary(origctx, dgbl);
    if (primary == ((void *)0))
      return ((void *)0);
    if (CRYPTO_THREAD_get_local_ex(CRYPTO_THREAD_LOCAL_DRBG_PUB_KEY, ctx) == ((void *)0) && !ossl_init_thread_start(((void *)0), ctx, rand_delete_thread_state))
      return ((void *)0);
    rand = rand_new_drbg(ctx, primary, (1 << 16), (7 * 60));
    if (!CRYPTO_THREAD_set_local_ex(CRYPTO_THREAD_LOCAL_DRBG_PRIV_KEY, ctx, rand)) {
      EVP_RAND_CTX_free(rand);
      rand = ((void *)0);
    }
  }
  return rand;
}

c_fn EVP_RAND_CTX * RAND_get0_private(OSSL_LIB_CTX * ctx) {
  RAND_GLOBAL * dgbl = rand_get_global(ctx);
  return dgbl == ((void *)0) ? ((void *)0) : rand_get0_private(ctx, dgbl);
}

c_fn int RAND_set0_public(OSSL_LIB_CTX * ctx, EVP_RAND_CTX * rand) {
  RAND_GLOBAL * dgbl = rand_get_global(ctx);
  EVP_RAND_CTX * old;
  int r;
  if (dgbl == ((void *)0))
    return 0;
  old = CRYPTO_THREAD_get_local_ex(CRYPTO_THREAD_LOCAL_DRBG_PUB_KEY, ctx);
  if ((r = CRYPTO_THREAD_set_local_ex(CRYPTO_THREAD_LOCAL_DRBG_PUB_KEY, ctx, rand)) > 0)
    EVP_RAND_CTX_free(old);
  return r;
}

c_fn int RAND_set0_private(OSSL_LIB_CTX * ctx, EVP_RAND_CTX * rand) {
  RAND_GLOBAL * dgbl = rand_get_global(ctx);
  EVP_RAND_CTX * old;
  int r;
  if (dgbl == ((void *)0))
    return 0;
  old = CRYPTO_THREAD_get_local_ex(CRYPTO_THREAD_LOCAL_DRBG_PRIV_KEY, ctx);
  if ((r = CRYPTO_THREAD_set_local_ex(CRYPTO_THREAD_LOCAL_DRBG_PRIV_KEY, ctx, rand)) > 0)
    EVP_RAND_CTX_free(old);
  return r;
}

c_fn static int random_set_string(char * * p, const char * s) {
  char * d = ((void *)0);
  if (s != ((void *)0)) {
    d = CRYPTO_strdup(s, "crypto/rand/rand_lib.c", 1056);
    if (d == ((void *)0))
      return 0;
  }
  CRYPTO_free(*p, "crypto/rand/rand_lib.c", 1060);
  *p = d;
  return 1;
}

c_fn static int random_set_bool(int * p, const CONF_VALUE * cval) {
  if (!ossl_conf_parse_bool(cval->value, p)) {
    (ERR_new(), ERR_set_debug("crypto/rand/rand_lib.c", 1068, __func__), ERR_set_error)(15, 119, "name=%s, value=%s", cval->name, cval->value);
    return 0;
  }
  return 1;
}

c_fn static int random_conf_init(CONF_IMODULE * md, const CONF * cnf) {
  struct stack_st_CONF_VALUE * elist;
  CONF_VALUE * cval;
  OSSL_LIB_CTX * libctx = NCONF_get0_libctx((CONF *)cnf);
  RAND_GLOBAL * dgbl = rand_get_global(libctx);
  int i;
  int r = 1;
  ((void)0);
  elist = NCONF_get_section(cnf, CONF_imodule_get_value(md));
  if (elist == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rand/rand_lib.c", 1092, __func__), ERR_set_error)((15), (119), ((void *)0));
    return 0;
  }
  if (dgbl == ((void *)0))
    return 0;
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CONF_VALUE_sk_type(elist)); i++) {
    cval = ((CONF_VALUE *)OPENSSL_sk_value(ossl_check_const_CONF_VALUE_sk_type(elist), (i)));
    if (OPENSSL_strcasecmp(cval->name, "random") == 0) {
      if (!random_set_string(&dgbl->rng_name, cval->value))
        return 0;
    } else
      if (OPENSSL_strcasecmp(cval->name, "cipher") == 0) {
        if (!random_set_string(&dgbl->rng_cipher, cval->value))
          return 0;
      } else
        if (OPENSSL_strcasecmp(cval->name, "digest") == 0) {
          if (!random_set_string(&dgbl->rng_digest, cval->value))
            return 0;
        } else
          if (OPENSSL_strcasecmp(cval->name, "properties") == 0) {
            if (!random_set_string(&dgbl->rng_propq, cval->value))
              return 0;
          } else
            if (OPENSSL_strcasecmp(cval->name, "seed") == 0) {
              if (!random_set_string(&dgbl->seed_name, cval->value))
                return 0;
            } else
              if (OPENSSL_strcasecmp(cval->name, "seed_properties") == 0) {
                if (!random_set_string(&dgbl->seed_propq, cval->value))
                  return 0;
              } else
                if (OPENSSL_strcasecmp(cval->name, "seed_strict") == 0) {
                  if (!random_set_bool(&dgbl->seed_strict, cval))
                    return 0;
                } else
                  if (OPENSSL_strcasecmp(cval->name, "random_provider") == 0) {
                    OSSL_PROVIDER * prov = ossl_provider_find(libctx, cval->value, 0);
                    if (prov != ((void *)0)) {
                      if (!RAND_set1_random_provider(libctx, prov)) {
                        (ERR_new(), ERR_set_debug("crypto/rand/rand_lib.c", 1128, __func__), ERR_set_error)((15), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
                        OSSL_PROVIDER_unload(prov);
                        return 0;
                      }
                      OSSL_PROVIDER_unload(prov);
                    } else
                      if (!set_random_provider_name(dgbl, cval->value))
                        return 0;
                  } else {
                    (ERR_new(), ERR_set_debug("crypto/rand/rand_lib.c", 1148, __func__), ERR_set_error)(15, 120, "name=%s, value=%s", cval->name, cval->value);
                    r = 0;
                  }
  }
  return r;
}

c_fn static void random_conf_deinit(CONF_IMODULE * md) {
  ((void)0);
}

c_fn void ossl_random_add_conf_module(void) {
  ((void)0);
  CONF_module_add("random", random_conf_init, random_conf_deinit);
}

c_fn int RAND_set_DRBG_type(OSSL_LIB_CTX * ctx, const char * drbg, const char * propq, const char * cipher, const char * digest) {
  RAND_GLOBAL * dgbl = rand_get_global(ctx);
  if (dgbl == ((void *)0))
    return 0;
  if (dgbl->primary != ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rand/rand_lib.c", 1176, __func__), ERR_set_error)((36), (103), ((void *)0));
    return 0;
  }
  return random_set_string(&dgbl->rng_name, drbg) && random_set_string(&dgbl->rng_propq, propq) && random_set_string(&dgbl->rng_cipher, cipher) && random_set_string(&dgbl->rng_digest, digest);
}

c_fn int RAND_set_seed_source_type(OSSL_LIB_CTX * ctx, const char * seed, const char * propq) {
  RAND_GLOBAL * dgbl = rand_get_global(ctx);
  if (dgbl == ((void *)0))
    return 0;
  if (dgbl->seed != ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/rand/rand_lib.c", 1193, __func__), ERR_set_error)((36), (103), ((void *)0));
    return 0;
  }
  return random_set_string(&dgbl->seed_name, seed) && random_set_string(&dgbl->seed_propq, propq);
}

c_fn int RAND_set1_random_provider(OSSL_LIB_CTX * ctx, OSSL_PROVIDER * prov) {
  RAND_GLOBAL * dgbl = rand_get_global(ctx);
  if (dgbl == ((void *)0))
    return 0;
  if (prov == ((void *)0)) {
    CRYPTO_free(dgbl->random_provider_name, "crypto/rand/rand_lib.c", 1208);
    dgbl->random_provider_name = ((void *)0);
    dgbl->random_provider = ((void *)0);
    return 1;
  }
  if (dgbl->random_provider == prov)
    return 1;
  if (!set_random_provider_name(dgbl, OSSL_PROVIDER_get0_name(prov)))
    return 0;
  dgbl->random_provider = prov;
  return 1;
}

c_fn int ossl_rand_check_random_provider_on_load(OSSL_LIB_CTX * ctx, OSSL_PROVIDER * prov) {
  RAND_GLOBAL * dgbl = rand_get_global(ctx);
  if (dgbl == ((void *)0))
    return 0;
  if (dgbl->random_provider_name == ((void *)0) || dgbl->random_provider != ((void *)0))
    return 1;
  if (strcmp(dgbl->random_provider_name, OSSL_PROVIDER_get0_name(prov)) != 0)
    return 1;
  dgbl->random_provider = prov;
  return 1;
}

c_fn int ossl_rand_check_random_provider_on_unload(OSSL_LIB_CTX * ctx, OSSL_PROVIDER * prov) {
  RAND_GLOBAL * dgbl = rand_get_global(ctx);
  if (dgbl == ((void *)0))
    return 0;
  if (dgbl->random_provider == prov)
    dgbl->random_provider = ((void *)0);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoRand.RandLib
