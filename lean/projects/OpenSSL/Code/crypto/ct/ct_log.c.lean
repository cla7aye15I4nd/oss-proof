import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoCt.CtLog

open C99

c_tu_begin sourceTU "crypto/ct/ct_log.c"


c_typedef unsigned long size_t;

c_typedef unsigned char __uint8_t;

c_pp "extern int memcmp(const void *, const void *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int memcmp(const void * __s1, const void * __s2, size_t __n);

c_typedef __uint8_t uint8_t;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_typedef void * (*OPENSSL_sk_copyfunc)(const void *);

c_typedef void * (*OPENSSL_sk_copyfunc_thunk)(OPENSSL_sk_copyfunc, const void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto void * OPENSSL_sk_value(const OPENSSL_STACK * arg0, int arg1);

c_proto OPENSSL_STACK * OPENSSL_sk_new_null(void);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_typedef int (*c2lean_fp_1)(const void *, const void *);

c_proto OPENSSL_STACK * OPENSSL_sk_set_cmp_thunks(OPENSSL_STACK * st, int (*c_thunk)(c2lean_fp_1, const void *, const void *));

c_proto OPENSSL_STACK * OPENSSL_sk_set_copy_thunks(OPENSSL_STACK * st, OPENSSL_sk_copyfunc_thunk cp_thunk);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto int OPENSSL_sk_push(OPENSSL_STACK * st, const void * data);

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct conf_st;

c_typedef struct conf_st CONF;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct ctlog_st;

c_typedef struct ctlog_st CTLOG;

c_fwd struct ctlog_store_st;

c_typedef struct ctlog_store_st CTLOG_STORE;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto char * CRYPTO_strndup(const char * str, size_t s, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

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

c_proto CONF * NCONF_new(CONF_METHOD * meth);

c_proto void NCONF_free(CONF * conf);

c_proto int NCONF_load(CONF * conf, const char * file, long * eline);

c_proto char * NCONF_get_string(const CONF * conf, const char * group, const char * name);

c_proto int CONF_parse_list(const char * list, int sep, int nospc, int (*list_cb)(const char *, int, void *), void * arg);

c_proto int EVP_Digest(const void * data, size_t count, unsigned char * md, unsigned int * size, const EVP_MD * type, ENGINE * impl);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto extern int i2d_PUBKEY(const EVP_PKEY * a, unsigned char * * out);

c_fwd struct stack_st_CTLOG;

c_typedef void (*sk_CTLOG_freefunc)(CTLOG *);

c_typedef CTLOG * (*sk_CTLOG_copyfunc)(const CTLOG *);

c_fn static inline void sk_CTLOG_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_CTLOG_freefunc freefunc = (sk_CTLOG_freefunc)freefunc_arg;
  freefunc((CTLOG *)ptr);
}

c_fn static inline void * sk_CTLOG_copyfunc_thunk(OPENSSL_sk_copyfunc copyfunc_arg, const void * ptr) {
  sk_CTLOG_copyfunc copyfunc = (sk_CTLOG_copyfunc)copyfunc_arg;
  return (void *)copyfunc((const CTLOG *)ptr);
}

c_fn static inline int sk_CTLOG_cmpfunc_thunk(int (*cmp)(const void *, const void *), const void * a, const void * b) {
  int (*realcmp)(const CTLOG *const *, const CTLOG *const *) = (int (*)(const CTLOG *const *, const CTLOG *const *))(cmp);
  const CTLOG *const * at = (const CTLOG *const *)a;
  const CTLOG *const * bt = (const CTLOG *const *)b;
  return realcmp(at, bt);
}

c_pp "__attribute__((unused))"
c_fn static inline CTLOG * ossl_check_CTLOG_type(CTLOG * ptr) {
  return ptr;
}

c_pp "__attribute__((unused))"
c_fn static inline const OPENSSL_STACK * ossl_check_const_CTLOG_sk_type(const struct stack_st_CTLOG * sk) {
  return (const OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_STACK * ossl_check_CTLOG_sk_type(struct stack_st_CTLOG * sk) {
  return (OPENSSL_STACK *)sk;
}

c_pp "__attribute__((unused))"
c_fn static inline OPENSSL_sk_freefunc ossl_check_CTLOG_freefunc_type(sk_CTLOG_freefunc fr) {
  return (OPENSSL_sk_freefunc)fr;
}

c_proto CTLOG * CTLOG_new_ex(EVP_PKEY * public_key, const char * name, OSSL_LIB_CTX * libctx, const char * propq);

c_proto int CTLOG_new_from_base64_ex(CTLOG * * ct_log, const char * pkey_base64, const char * name, OSSL_LIB_CTX * libctx, const char * propq);

c_proto void CTLOG_free(CTLOG * log);

c_proto CTLOG_STORE * CTLOG_STORE_new_ex(OSSL_LIB_CTX * libctx, const char * propq);

c_proto void CTLOG_STORE_free(CTLOG_STORE * store);

c_proto int CTLOG_STORE_load_file(CTLOG_STORE * store, const char * file);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto char * ossl_safe_getenv(const char * name);

c_struct ctlog_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
  char * name;
  uint8_t log_id[32];
  EVP_PKEY * public_key;
};

c_struct ctlog_store_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
  struct stack_st_CTLOG * logs;
};

c_struct ctlog_store_load_ctx_st {
  CTLOG_STORE * log_store;
  CONF * conf;
  size_t invalid_log_entries;
};

c_typedef struct ctlog_store_load_ctx_st CTLOG_STORE_LOAD_CTX;

c_proto static CTLOG_STORE_LOAD_CTX * ctlog_store_load_ctx_new(void);

c_proto static void ctlog_store_load_ctx_free(CTLOG_STORE_LOAD_CTX * ctx);

c_fn static CTLOG_STORE_LOAD_CTX * ctlog_store_load_ctx_new(void) {
  CTLOG_STORE_LOAD_CTX * ctx = CRYPTO_zalloc((sizeof((*ctx))), "crypto/ct/ct_log.c", 63);
  return ctx;
}

c_fn static void ctlog_store_load_ctx_free(CTLOG_STORE_LOAD_CTX * ctx) {
  CRYPTO_free(ctx, "crypto/ct/ct_log.c", 70);
}

c_fn static int ct_v1_log_id_from_pkey(CTLOG * log, EVP_PKEY * pkey) {
  int ret = 0;
  unsigned char * pkey_der = ((void *)0);
  int pkey_der_len = i2d_PUBKEY(pkey, &pkey_der);
  unsigned int len;
  EVP_MD * sha256 = ((void *)0);
  if (pkey_der_len <= 0) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_log.c", 83, __func__), ERR_set_error)((50), (113), ((void *)0));
    goto err;
  }
  sha256 = EVP_MD_fetch(log->libctx, "SHA2-256", log->propq);
  if (sha256 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_log.c", 88, __func__), ERR_set_error)((50), ((6 | (2 << 18L))), ((void *)0));
    goto err;
  }
  ret = EVP_Digest(pkey_der, pkey_der_len, log->log_id, &len, sha256, ((void *)0));
  err:
  EVP_MD_free(sha256);
  CRYPTO_free(pkey_der, "crypto/ct/ct_log.c", 96);
  return ret;
}

c_fn CTLOG_STORE * CTLOG_STORE_new_ex(OSSL_LIB_CTX * libctx, const char * propq) {
  CTLOG_STORE * ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/ct/ct_log.c", 102);
  if (ret == ((void *)0))
    return ((void *)0);
  ret->libctx = libctx;
  if (propq != ((void *)0)) {
    ret->propq = CRYPTO_strdup(propq, "crypto/ct/ct_log.c", 109);
    if (ret->propq == ((void *)0))
      goto err;
  }
  ret->logs = ((struct stack_st_CTLOG *)OPENSSL_sk_set_thunks(OPENSSL_sk_set_copy_thunks(OPENSSL_sk_set_cmp_thunks(OPENSSL_sk_new_null(), sk_CTLOG_cmpfunc_thunk), sk_CTLOG_copyfunc_thunk), sk_CTLOG_freefunc_thunk));
  if (ret->logs == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_log.c", 116, __func__), ERR_set_error)((50), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  return ret;
  err:
  CTLOG_STORE_free(ret);
  return ((void *)0);
}

c_fn CTLOG_STORE * CTLOG_STORE_new(void) {
  return CTLOG_STORE_new_ex(((void *)0), ((void *)0));
}

c_fn void CTLOG_STORE_free(CTLOG_STORE * store) {
  if (store != ((void *)0)) {
    CRYPTO_free(store->propq, "crypto/ct/ct_log.c", 134);
    OPENSSL_sk_pop_free(ossl_check_CTLOG_sk_type(store->logs), ossl_check_CTLOG_freefunc_type(CTLOG_free));
    CRYPTO_free(store, "crypto/ct/ct_log.c", 136);
  }
}

c_fn static int ctlog_new_from_conf(CTLOG_STORE * store, CTLOG * * ct_log, const CONF * conf, const char * section) {
  const char * description = NCONF_get_string(conf, section, "description");
  char * pkey_base64;
  if (description == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_log.c", 147, __func__), ERR_set_error)((50), (111), ((void *)0));
    return 0;
  }
  pkey_base64 = NCONF_get_string(conf, section, "key");
  if (pkey_base64 == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_log.c", 153, __func__), ERR_set_error)((50), (112), ((void *)0));
    return 0;
  }
  return CTLOG_new_from_base64_ex(ct_log, pkey_base64, description, store->libctx, store->propq);
}

c_fn int CTLOG_STORE_load_default_file(CTLOG_STORE * store) {
  const char * fpath = ossl_safe_getenv("CTLOG_FILE");
  if (fpath == ((void *)0))
    fpath = "/usr/local/ssl/ct_log_list.cnf";
  return CTLOG_STORE_load_file(store, fpath);
}

c_fn static int ctlog_store_load_log(const char * log_name, int log_name_len, void * arg) {
  CTLOG_STORE_LOAD_CTX * load_ctx = arg;
  CTLOG * ct_log = ((void *)0);
  char * tmp;
  int ret = 0;
  if (log_name == ((void *)0))
    return 1;
  tmp = CRYPTO_strndup(log_name, log_name_len, "crypto/ct/ct_log.c", 190);
  if (tmp == ((void *)0))
    return -1;
  ret = ctlog_new_from_conf(load_ctx->log_store, &ct_log, load_ctx->conf, tmp);
  CRYPTO_free(tmp, "crypto/ct/ct_log.c", 195);
  if (ret < 0) {
    return ret;
  }
  if (ret == 0) {
    ++load_ctx->invalid_log_entries;
    return 1;
  }
  if (!OPENSSL_sk_push(ossl_check_CTLOG_sk_type(load_ctx->log_store->logs), ossl_check_CTLOG_type(ct_log))) {
    CTLOG_free(ct_log);
    (ERR_new(), ERR_set_debug("crypto/ct/ct_log.c", 209, __func__), ERR_set_error)((50), ((15 | (2 << 18L))), ((void *)0));
    return -1;
  }
  return 1;
}

c_fn int CTLOG_STORE_load_file(CTLOG_STORE * store, const char * file) {
  int ret = 0;
  char * enabled_logs;
  CTLOG_STORE_LOAD_CTX * load_ctx = ctlog_store_load_ctx_new();
  if (load_ctx == ((void *)0))
    return 0;
  load_ctx->log_store = store;
  load_ctx->conf = NCONF_new(((void *)0));
  if (load_ctx->conf == ((void *)0))
    goto end;
  if (NCONF_load(load_ctx->conf, file, ((void *)0)) <= 0) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_log.c", 229, __func__), ERR_set_error)((50), (109), ((void *)0));
    goto end;
  }
  enabled_logs = NCONF_get_string(load_ctx->conf, ((void *)0), "enabled_logs");
  if (enabled_logs == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_log.c", 235, __func__), ERR_set_error)((50), (109), ((void *)0));
    goto end;
  }
  if (CONF_parse_list(enabled_logs, ',', 1, ctlog_store_load_log, load_ctx) <= 0 || load_ctx->invalid_log_entries > 0) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_log.c", 241, __func__), ERR_set_error)((50), (109), ((void *)0));
    goto end;
  }
  ret = 1;
  end:
  NCONF_free(load_ctx->conf);
  ctlog_store_load_ctx_free(load_ctx);
  return ret;
}

c_fn CTLOG * CTLOG_new_ex(EVP_PKEY * public_key, const char * name, OSSL_LIB_CTX * libctx, const char * propq) {
  CTLOG * ret = CRYPTO_zalloc((sizeof((*ret))), "crypto/ct/ct_log.c", 260);
  if (ret == ((void *)0))
    return ((void *)0);
  ret->libctx = libctx;
  if (propq != ((void *)0)) {
    ret->propq = CRYPTO_strdup(propq, "crypto/ct/ct_log.c", 267);
    if (ret->propq == ((void *)0))
      goto err;
  }
  ret->name = CRYPTO_strdup(name, "crypto/ct/ct_log.c", 272);
  if (ret->name == ((void *)0))
    goto err;
  if (ct_v1_log_id_from_pkey(ret, public_key) != 1)
    goto err;
  ret->public_key = public_key;
  return ret;
  err:
  CTLOG_free(ret);
  return ((void *)0);
}

c_fn CTLOG * CTLOG_new(EVP_PKEY * public_key, const char * name) {
  return CTLOG_new_ex(public_key, name, ((void *)0), ((void *)0));
}

c_fn void CTLOG_free(CTLOG * log) {
  if (log != ((void *)0)) {
    CRYPTO_free(log->name, "crypto/ct/ct_log.c", 295);
    EVP_PKEY_free(log->public_key);
    CRYPTO_free(log->propq, "crypto/ct/ct_log.c", 297);
    CRYPTO_free(log, "crypto/ct/ct_log.c", 298);
  }
}

c_fn const char * CTLOG_get0_name(const CTLOG * log) {
  return log->name;
}

c_fn void CTLOG_get0_log_id(const CTLOG * log, const uint8_t * * log_id, size_t * log_id_len) {
  *log_id = log->log_id;
  *log_id_len = 32;
}

c_fn EVP_PKEY * CTLOG_get0_public_key(const CTLOG * log) {
  return log->public_key;
}

c_fn int CTLOG_STORE_add0_log(CTLOG_STORE * store, CTLOG * log) {
  if (store == ((void *)0) || log == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_log.c", 322, __func__), ERR_set_error)((50), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (!OPENSSL_sk_push(ossl_check_CTLOG_sk_type(store->logs), ossl_check_CTLOG_type(log))) {
    (ERR_new(), ERR_set_debug("crypto/ct/ct_log.c", 327, __func__), ERR_set_error)((50), ((15 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn const CTLOG * CTLOG_STORE_get0_log_by_id(const CTLOG_STORE * store, const uint8_t * log_id, size_t log_id_len) {
  int i;
  if (log_id_len != 32)
    return ((void *)0);
  for (i = 0; i < OPENSSL_sk_num(ossl_check_const_CTLOG_sk_type(store->logs)); ++i) {
    const CTLOG * log = ((CTLOG *)OPENSSL_sk_value(ossl_check_const_CTLOG_sk_type(store->logs), (i)));
    if (memcmp(log->log_id, log_id, log_id_len) == 0)
      return log;
  }
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoCt.CtLog
