import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.Context

open C99

c_tu_begin sourceTU "crypto/context.c"


c_typedef unsigned long size_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint64_t uint64_t;

c_typedef unsigned int pthread_key_t;

c_typedef int pthread_once_t;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct conf_st;

c_typedef struct conf_st CONF;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_core_handle_st;

c_typedef struct ossl_core_handle_st OSSL_CORE_HANDLE;

c_struct ossl_dispatch_st {
  int function_id;
  void (*function)(void);
};

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_typedef void CRYPTO_RWLOCK;

c_proto CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void);

c_proto int CRYPTO_THREAD_read_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_proto void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_atomic_and(uint64_t * val, uint64_t op, uint64_t * ret, CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_atomic_load(uint64_t * val, uint64_t * ret, CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_atomic_store(uint64_t * dst, uint64_t val, CRYPTO_RWLOCK * lock);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef pthread_once_t CRYPTO_ONCE;

c_typedef pthread_key_t CRYPTO_THREAD_LOCAL;

c_proto int CRYPTO_THREAD_run_once(CRYPTO_ONCE * once, void (*init)(void));

c_proto int CRYPTO_THREAD_init_local(CRYPTO_THREAD_LOCAL * key, void (*cleanup)(void *));

c_proto void * CRYPTO_THREAD_get_local(CRYPTO_THREAD_LOCAL * key);

c_proto int CRYPTO_THREAD_set_local(CRYPTO_THREAD_LOCAL * key, void * val);

c_proto int CRYPTO_THREAD_cleanup_local(CRYPTO_THREAD_LOCAL * key);

c_proto OSSL_LIB_CTX * OSSL_LIB_CTX_new(void);

c_proto OSSL_LIB_CTX * OSSL_LIB_CTX_new_from_dispatch(const OSSL_CORE_HANDLE * handle, const OSSL_DISPATCH * in);

c_proto void OSSL_LIB_CTX_free(OSSL_LIB_CTX * arg0);

c_fwd struct stack_st_EX_CALLBACK;

c_proto int ossl_do_ex_data_init(OSSL_LIB_CTX * ctx);

c_proto void ossl_crypto_cleanup_all_ex_data_int(OSSL_LIB_CTX * ctx);

c_struct ex_callbacks_st {
  struct stack_st_EX_CALLBACK * meth;
};

c_typedef struct ex_callbacks_st EX_CALLBACKS;

c_struct ossl_ex_data_global_st {
  CRYPTO_RWLOCK * ex_data_lock;
  EX_CALLBACKS ex_data[18];
};

c_typedef struct ossl_ex_data_global_st OSSL_EX_DATA_GLOBAL;

c_proto OSSL_LIB_CTX * ossl_lib_ctx_get_concrete(OSSL_LIB_CTX * ctx);

c_proto int ossl_lib_ctx_is_default(OSSL_LIB_CTX * ctx);

c_proto int ossl_lib_ctx_is_default_nocreate(OSSL_LIB_CTX * ctx);

c_proto int ossl_lib_ctx_is_global_default(OSSL_LIB_CTX * ctx);

c_proto void * ossl_lib_ctx_get_data(OSSL_LIB_CTX * arg0, int arg1);

c_fwd struct stack_st_SSL_COMP;

c_proto struct stack_st_SSL_COMP * ossl_load_builtin_compressions(void);

c_proto void ossl_free_compression_methods_int(struct stack_st_SSL_COMP * methods);

c_proto void ossl_ctx_thread_stop(OSSL_LIB_CTX * ctx);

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

c_proto int CONF_modules_load_file_ex(OSSL_LIB_CTX * libctx, const char * filename, const char * appname, unsigned long flags);

c_fwd struct ossl_method_store_st;

c_typedef struct ossl_method_store_st OSSL_METHOD_STORE;

c_proto int ossl_property_parse_init(OSSL_LIB_CTX * ctx);

c_proto OSSL_METHOD_STORE * ossl_method_store_new(OSSL_LIB_CTX * ctx);

c_proto void ossl_method_store_free(OSSL_METHOD_STORE * store);

c_proto int ossl_lib_ctx_detach_ssl_conf_imodule(OSSL_LIB_CTX * ctx, CONF_IMODULE * md);

c_proto int ossl_bio_init_core(OSSL_LIB_CTX * libctx, const OSSL_DISPATCH * fns);

c_fwd struct dso_st;

c_typedef struct dso_st DSO;

c_proto int ossl_provider_init_as_child(OSSL_LIB_CTX * ctx, const OSSL_CORE_HANDLE * handle, const OSSL_DISPATCH * in);

c_proto void ossl_provider_deinit_child(OSSL_LIB_CTX * ctx);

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

c_proto void * ossl_decoder_cache_new(OSSL_LIB_CTX * ctx);

c_proto void ossl_decoder_cache_free(void * vcache);

c_proto void * ossl_provider_store_new(OSSL_LIB_CTX * arg0);

c_proto void * ossl_property_string_data_new(OSSL_LIB_CTX * arg0);

c_proto void * ossl_stored_namemap_new(OSSL_LIB_CTX * arg0);

c_proto void * ossl_property_defns_new(OSSL_LIB_CTX * arg0);

c_proto void * ossl_ctx_global_properties_new(OSSL_LIB_CTX * arg0);

c_proto void * ossl_rand_ctx_new(OSSL_LIB_CTX * arg0);

c_proto void * ossl_prov_conf_ctx_new(OSSL_LIB_CTX * arg0);

c_proto void * ossl_bio_core_globals_new(OSSL_LIB_CTX * arg0);

c_proto void * ossl_child_prov_ctx_new(OSSL_LIB_CTX * arg0);

c_proto void * ossl_prov_drbg_nonce_ctx_new(OSSL_LIB_CTX * arg0);

c_proto void * ossl_self_test_set_callback_new(OSSL_LIB_CTX * arg0);

c_proto void * ossl_indicator_set_callback_new(OSSL_LIB_CTX * arg0);

c_proto void * ossl_threads_ctx_new(OSSL_LIB_CTX * arg0);

c_proto void ossl_provider_store_free(void * arg0);

c_proto void ossl_property_string_data_free(void * arg0);

c_proto void ossl_stored_namemap_free(void * arg0);

c_proto void ossl_property_defns_free(void * arg0);

c_proto void ossl_ctx_global_properties_free(void * arg0);

c_proto void ossl_rand_ctx_free(void * arg0);

c_proto void ossl_prov_conf_ctx_free(void * arg0);

c_proto void ossl_bio_core_globals_free(void * arg0);

c_proto void ossl_child_prov_ctx_free(void * arg0);

c_proto void ossl_prov_drbg_nonce_ctx_free(void * arg0);

c_proto void ossl_indicator_set_callback_free(void * cb);

c_proto void ossl_self_test_set_callback_free(void * arg0);

c_proto void ossl_threads_ctx_free(void * arg0);

c_struct ossl_lib_ctx_st {
  CRYPTO_RWLOCK * lock;
  OSSL_EX_DATA_GLOBAL global;
  CONF_IMODULE * ssl_imod;
  void * property_string_data;
  void * evp_method_store;
  void * provider_store;
  void * namemap;
  void * property_defns;
  void * global_properties;
  void * drbg;
  void * drbg_nonce;
  void * provider_conf;
  void * bio_core;
  void * child_provider;
  OSSL_METHOD_STORE * decoder_store;
  void * decoder_cache;
  OSSL_METHOD_STORE * encoder_store;
  OSSL_METHOD_STORE * store_loader_store;
  void * self_test_cb;
  void * indicator_cb;
  void * threads;
  struct stack_st_SSL_COMP * comp_methods;
  int ischild;
  int conf_diagnostics;
  uint64_t new_provider_loaded;
};

c_fn int ossl_lib_ctx_write_lock(OSSL_LIB_CTX * ctx) {
  if ((ctx = ossl_lib_ctx_get_concrete(ctx)) == ((void *)0))
    return 0;
  return CRYPTO_THREAD_write_lock(ctx->lock);
}

c_fn int ossl_lib_ctx_read_lock(OSSL_LIB_CTX * ctx) {
  if ((ctx = ossl_lib_ctx_get_concrete(ctx)) == ((void *)0))
    return 0;
  return CRYPTO_THREAD_read_lock(ctx->lock);
}

c_fn int ossl_lib_ctx_unlock(OSSL_LIB_CTX * ctx) {
  if ((ctx = ossl_lib_ctx_get_concrete(ctx)) == ((void *)0))
    return 0;
  return CRYPTO_THREAD_unlock(ctx->lock);
}

c_fn int ossl_lib_ctx_is_child(OSSL_LIB_CTX * ctx) {
  ctx = ossl_lib_ctx_get_concrete(ctx);
  if (ctx == ((void *)0))
    return 0;
  return ctx->ischild;
}

c_fn int ossl_lib_ctx_attach_ssl_conf_imodule(OSSL_LIB_CTX * ctx, CONF_IMODULE * md) {
  if (ctx == ((void *)0) || md == ((void *)0) || ctx->ssl_imod != ((void *)0))
    return 0;
  ctx->ssl_imod = md;
  md->libctx = ctx;
  return 1;
}

c_fn int ossl_lib_ctx_detach_ssl_conf_imodule(OSSL_LIB_CTX * ctx, CONF_IMODULE * md) {
  if (ctx != ((void *)0) && md != ((void *)0))
    return 0;
  if (ctx != ((void *)0) && ctx->ssl_imod) {
    ctx->ssl_imod->libctx = ((void *)0);
    ctx->ssl_imod = ((void *)0);
  }
  if (md != ((void *)0) && md->libctx) {
    md->libctx->ssl_imod = ((void *)0);
    md->libctx = ((void *)0);
  }
  return 1;
}

c_proto static void context_deinit_objs(OSSL_LIB_CTX * ctx);

c_fn static int context_init(OSSL_LIB_CTX * ctx) {
  int exdata_done = 0;
  ctx->lock = CRYPTO_THREAD_lock_new();
  if (ctx->lock == ((void *)0))
    goto err;
  if (!ossl_do_ex_data_init(ctx))
    goto err;
  exdata_done = 1;
  if (!CRYPTO_atomic_store(&ctx->new_provider_loaded, (18446744073709551615UL), ctx->lock))
    goto err;
  ctx->evp_method_store = ossl_method_store_new(ctx);
  if (ctx->evp_method_store == ((void *)0))
    goto err;
  ((void)0);
  ctx->provider_conf = ossl_prov_conf_ctx_new(ctx);
  if (ctx->provider_conf == ((void *)0))
    goto err;
  ctx->drbg = ossl_rand_ctx_new(ctx);
  if (ctx->drbg == ((void *)0))
    goto err;
  ctx->decoder_store = ossl_method_store_new(ctx);
  if (ctx->decoder_store == ((void *)0))
    goto err;
  ctx->decoder_cache = ossl_decoder_cache_new(ctx);
  if (ctx->decoder_cache == ((void *)0))
    goto err;
  ctx->encoder_store = ossl_method_store_new(ctx);
  if (ctx->encoder_store == ((void *)0))
    goto err;
  ctx->store_loader_store = ossl_method_store_new(ctx);
  if (ctx->store_loader_store == ((void *)0))
    goto err;
  ctx->provider_store = ossl_provider_store_new(ctx);
  if (ctx->provider_store == ((void *)0))
    goto err;
  ctx->property_string_data = ossl_property_string_data_new(ctx);
  if (ctx->property_string_data == ((void *)0))
    goto err;
  ctx->namemap = ossl_stored_namemap_new(ctx);
  if (ctx->namemap == ((void *)0))
    goto err;
  ctx->property_defns = ossl_property_defns_new(ctx);
  if (ctx->property_defns == ((void *)0))
    goto err;
  ctx->global_properties = ossl_ctx_global_properties_new(ctx);
  if (ctx->global_properties == ((void *)0))
    goto err;
  ctx->bio_core = ossl_bio_core_globals_new(ctx);
  if (ctx->bio_core == ((void *)0))
    goto err;
  ctx->drbg_nonce = ossl_prov_drbg_nonce_ctx_new(ctx);
  if (ctx->drbg_nonce == ((void *)0))
    goto err;
  ctx->self_test_cb = ossl_self_test_set_callback_new(ctx);
  if (ctx->self_test_cb == ((void *)0))
    goto err;
  ctx->indicator_cb = ossl_indicator_set_callback_new(ctx);
  if (ctx->indicator_cb == ((void *)0))
    goto err;
  ctx->threads = ossl_threads_ctx_new(ctx);
  if (ctx->threads == ((void *)0))
    goto err;
  ctx->child_provider = ossl_child_prov_ctx_new(ctx);
  if (ctx->child_provider == ((void *)0))
    goto err;
  if (!ossl_property_parse_init(ctx))
    goto err;
  ctx->comp_methods = ossl_load_builtin_compressions();
  return 1;
  err:
  context_deinit_objs(ctx);
  if (exdata_done)
    ossl_crypto_cleanup_all_ex_data_int(ctx);
  CRYPTO_THREAD_lock_free(ctx->lock);
  memset(ctx, '\x00', (sizeof((*ctx))));
  return 0;
}

c_fn static void context_deinit_objs(OSSL_LIB_CTX * ctx) {
  if (ctx->drbg != ((void *)0)) {
    ossl_rand_ctx_free(ctx->drbg);
    ctx->drbg = ((void *)0);
  }
  if (ctx->provider_conf != ((void *)0)) {
    ossl_prov_conf_ctx_free(ctx->provider_conf);
    ctx->provider_conf = ((void *)0);
  }
  if (ctx->decoder_cache != ((void *)0)) {
    ossl_decoder_cache_free(ctx->decoder_cache);
    ctx->decoder_cache = ((void *)0);
  }
  if (ctx->decoder_store != ((void *)0)) {
    ossl_method_store_free(ctx->decoder_store);
    ctx->decoder_store = ((void *)0);
  }
  if (ctx->encoder_store != ((void *)0)) {
    ossl_method_store_free(ctx->encoder_store);
    ctx->encoder_store = ((void *)0);
  }
  if (ctx->store_loader_store != ((void *)0)) {
    ossl_method_store_free(ctx->store_loader_store);
    ctx->store_loader_store = ((void *)0);
  }
  if (ctx->provider_store != ((void *)0)) {
    ossl_provider_store_free(ctx->provider_store);
    ctx->provider_store = ((void *)0);
  }
  if (ctx->evp_method_store != ((void *)0)) {
    ossl_method_store_free(ctx->evp_method_store);
    ctx->evp_method_store = ((void *)0);
  }
  if (ctx->property_string_data != ((void *)0)) {
    ossl_property_string_data_free(ctx->property_string_data);
    ctx->property_string_data = ((void *)0);
  }
  if (ctx->namemap != ((void *)0)) {
    ossl_stored_namemap_free(ctx->namemap);
    ctx->namemap = ((void *)0);
  }
  if (ctx->property_defns != ((void *)0)) {
    ossl_property_defns_free(ctx->property_defns);
    ctx->property_defns = ((void *)0);
  }
  if (ctx->global_properties != ((void *)0)) {
    ossl_ctx_global_properties_free(ctx->global_properties);
    ctx->global_properties = ((void *)0);
  }
  if (ctx->bio_core != ((void *)0)) {
    ossl_bio_core_globals_free(ctx->bio_core);
    ctx->bio_core = ((void *)0);
  }
  if (ctx->drbg_nonce != ((void *)0)) {
    ossl_prov_drbg_nonce_ctx_free(ctx->drbg_nonce);
    ctx->drbg_nonce = ((void *)0);
  }
  if (ctx->indicator_cb != ((void *)0)) {
    ossl_indicator_set_callback_free(ctx->indicator_cb);
    ctx->indicator_cb = ((void *)0);
  }
  if (ctx->self_test_cb != ((void *)0)) {
    ossl_self_test_set_callback_free(ctx->self_test_cb);
    ctx->self_test_cb = ((void *)0);
  }
  if (ctx->threads != ((void *)0)) {
    ossl_threads_ctx_free(ctx->threads);
    ctx->threads = ((void *)0);
  }
  if (ctx->child_provider != ((void *)0)) {
    ossl_child_prov_ctx_free(ctx->child_provider);
    ctx->child_provider = ((void *)0);
  }
  if (ctx->comp_methods != ((void *)0)) {
    ossl_free_compression_methods_int(ctx->comp_methods);
    ctx->comp_methods = ((void *)0);
  }
}

c_fn static int context_deinit(OSSL_LIB_CTX * ctx) {
  if (ctx == ((void *)0))
    return 1;
  ossl_lib_ctx_detach_ssl_conf_imodule(ctx, ((void *)0));
  ossl_ctx_thread_stop(ctx);
  context_deinit_objs(ctx);
  ossl_crypto_cleanup_all_ex_data_int(ctx);
  CRYPTO_THREAD_lock_free(ctx->lock);
  ctx->lock = ((void *)0);
  return 1;
}

c_global static OSSL_LIB_CTX default_context_int;

c_global static CRYPTO_ONCE default_context_init = 0;

c_global static CRYPTO_ONCE default_context_thread_key_init = 0;

c_global static CRYPTO_THREAD_LOCAL default_context_thread_local;

c_global static int default_context_inited = 0;

c_proto static int default_context_do_thread_key_init(void);

c_global static int default_context_do_thread_key_init_ossl_ret_ = 0;

c_fn static void default_context_do_thread_key_init_ossl_(void) {
  default_context_do_thread_key_init_ossl_ret_ = default_context_do_thread_key_init();
}

c_fn static int default_context_do_thread_key_init(void) {
  if (!CRYPTO_THREAD_init_local(&default_context_thread_local, ((void *)0)))
    return 0;
  return 1;
}

c_proto static int default_context_do_init(void);

c_global static int default_context_do_init_ossl_ret_ = 0;

c_fn static void default_context_do_init_ossl_(void) {
  default_context_do_init_ossl_ret_ = default_context_do_init();
}

c_fn static int default_context_do_init(void) {
  if (!context_init(&default_context_int))
    return 0;
  default_context_inited = 1;
  return 1;
}

c_fn void ossl_lib_ctx_default_deinit(void) {
  if (!default_context_inited)
    return;
  context_deinit(&default_context_int);
  CRYPTO_THREAD_cleanup_local(&default_context_thread_local);
  default_context_inited = 0;
}

c_fn static OSSL_LIB_CTX * get_thread_default_context(void) {
  if (!(CRYPTO_THREAD_run_once(&default_context_thread_key_init, default_context_do_thread_key_init_ossl_) ? default_context_do_thread_key_init_ossl_ret_ : 0))
    return ((void *)0);
  if (!(CRYPTO_THREAD_run_once(&default_context_init, default_context_do_init_ossl_) ? default_context_do_init_ossl_ret_ : 0))
    return ((void *)0);
  return CRYPTO_THREAD_get_local(&default_context_thread_local);
}

c_fn static OSSL_LIB_CTX * check_thread_default_context(void) {
  if (!(CRYPTO_THREAD_run_once(&default_context_thread_key_init, default_context_do_thread_key_init_ossl_) ? default_context_do_thread_key_init_ossl_ret_ : 0))
    return ((void *)0);
  return CRYPTO_THREAD_get_local(&default_context_thread_local);
}

c_fn static OSSL_LIB_CTX * get_default_context(void) {
  OSSL_LIB_CTX * current_defctx = get_thread_default_context();
  if (current_defctx == ((void *)0) && default_context_inited)
    current_defctx = &default_context_int;
  return current_defctx;
}

c_fn static OSSL_LIB_CTX * check_default_context(void) {
  OSSL_LIB_CTX * current_defctx = check_thread_default_context();
  if (current_defctx == ((void *)0) && default_context_inited)
    current_defctx = &default_context_int;
  return current_defctx;
}

c_fn static int set_default_context(OSSL_LIB_CTX * defctx) {
  if (defctx == &default_context_int)
    defctx = ((void *)0);
  return CRYPTO_THREAD_set_local(&default_context_thread_local, defctx);
}

c_fn OSSL_LIB_CTX * OSSL_LIB_CTX_new(void) {
  OSSL_LIB_CTX * ctx = CRYPTO_zalloc((sizeof((*ctx))), "crypto/context.c", 490);
  if (ctx != ((void *)0) && !context_init(ctx)) {
    CRYPTO_free(ctx, "crypto/context.c", 493);
    ctx = ((void *)0);
  }
  return ctx;
}

c_fn OSSL_LIB_CTX * OSSL_LIB_CTX_new_from_dispatch(const OSSL_CORE_HANDLE * handle, const OSSL_DISPATCH * in) {
  OSSL_LIB_CTX * ctx = OSSL_LIB_CTX_new();
  if (ctx == ((void *)0))
    return ((void *)0);
  if (!ossl_bio_init_core(ctx, in)) {
    OSSL_LIB_CTX_free(ctx);
    return ((void *)0);
  }
  return ctx;
}

c_fn OSSL_LIB_CTX * OSSL_LIB_CTX_new_child(const OSSL_CORE_HANDLE * handle, const OSSL_DISPATCH * in) {
  OSSL_LIB_CTX * ctx = OSSL_LIB_CTX_new_from_dispatch(handle, in);
  if (ctx == ((void *)0))
    return ((void *)0);
  if (!ossl_provider_init_as_child(ctx, handle, in)) {
    OSSL_LIB_CTX_free(ctx);
    return ((void *)0);
  }
  ctx->ischild = 1;
  return ctx;
}

c_fn int OSSL_LIB_CTX_load_config(OSSL_LIB_CTX * ctx, const char * config_file) {
  return CONF_modules_load_file_ex(ctx, config_file, ((void *)0), 0) > 0;
}

c_fn void OSSL_LIB_CTX_free(OSSL_LIB_CTX * ctx) {
  if (ctx == ((void *)0) || ossl_lib_ctx_is_default_nocreate(ctx))
    return;
  if (ctx->ischild)
    ossl_provider_deinit_child(ctx);
  context_deinit(ctx);
  CRYPTO_free(ctx, "crypto/context.c", 549);
}

c_fn OSSL_LIB_CTX * OSSL_LIB_CTX_get0_global_default(void) {
  if (!(CRYPTO_THREAD_run_once(&default_context_thread_key_init, default_context_do_thread_key_init_ossl_) ? default_context_do_thread_key_init_ossl_ret_ : 0))
    return ((void *)0);
  if (!(CRYPTO_THREAD_run_once(&default_context_init, default_context_do_init_ossl_) ? default_context_do_init_ossl_ret_ : 0))
    return ((void *)0);
  return &default_context_int;
}

c_fn OSSL_LIB_CTX * OSSL_LIB_CTX_set0_default(OSSL_LIB_CTX * libctx) {
  OSSL_LIB_CTX * current_defctx;
  if ((current_defctx = get_default_context()) != ((void *)0)) {
    if (libctx != ((void *)0))
      set_default_context(libctx);
    return current_defctx;
  }
  return ((void *)0);
}

c_fn void ossl_release_default_drbg_ctx(void) {
  if (default_context_int.drbg != ((void *)0)) {
    ossl_rand_ctx_free(default_context_int.drbg);
    default_context_int.drbg = ((void *)0);
  }
}

c_fn OSSL_LIB_CTX * ossl_lib_ctx_get_concrete(OSSL_LIB_CTX * ctx) {
  if (ctx == ((void *)0))
    return get_default_context();
  return ctx;
}

c_fn int ossl_lib_ctx_is_default(OSSL_LIB_CTX * ctx) {
  if (ctx == ((void *)0) || ctx == get_default_context())
    return 1;
  return 0;
}

c_fn int ossl_lib_ctx_is_default_nocreate(OSSL_LIB_CTX * ctx) {
  if (ctx == ((void *)0) || ctx == check_default_context())
    return 1;
  return 0;
}

c_fn int ossl_lib_ctx_is_global_default(OSSL_LIB_CTX * ctx) {
  if (ossl_lib_ctx_get_concrete(ctx) == &default_context_int)
    return 1;
  return 0;
}

c_fn void * ossl_lib_ctx_get_data(OSSL_LIB_CTX * ctx, int index) {
  ctx = ossl_lib_ctx_get_concrete(ctx);
  if (ctx == ((void *)0))
    return ((void *)0);
  switch (index) {
  case 3:
    return ctx->property_string_data;
  case 0:
    return ctx->evp_method_store;
  case 1:
    return ctx->provider_store;
  case 4:
    return ctx->namemap;
  case 2:
    return ctx->property_defns;
  case 14:
    return ctx->global_properties;
  case 5:
    return ctx->drbg;
  case 6:
    return ctx->drbg_nonce;
  case 16:
    return ctx->provider_conf;
  case 17:
    return ctx->bio_core;
  case 18:
    return ctx->child_provider;
  case 11:
    return ctx->decoder_store;
  case 20:
    return ctx->decoder_cache;
  case 10:
    return ctx->encoder_store;
  case 15:
    return ctx->store_loader_store;
  case 12:
    return ctx->self_test_cb;
  case 22:
    return ctx->indicator_cb;
  case 19:
    return ctx->threads;
  case 21:
    return (void *)&ctx->comp_methods;
  case 23:
    return (void *)ctx->ssl_imod;
  default:
    return ((void *)0);
  }
}

c_fn int ossl_lib_ctx_get_new_providers_loaded(OSSL_LIB_CTX * ctx, int op) {
  uint64_t ret = 0;
  ctx = ossl_lib_ctx_get_concrete(ctx);
  if (!CRYPTO_atomic_load(&ctx->new_provider_loaded, &ret, ctx->lock))
    return 1;
  return !!(ret & (1ULL << op));
}

c_fn int ossl_lib_ctx_set_new_providers_loaded(OSSL_LIB_CTX * ctx) {
  ctx = ossl_lib_ctx_get_concrete(ctx);
  if (!CRYPTO_atomic_store(&ctx->new_provider_loaded, (18446744073709551615UL), ctx->lock))
    return 0;
  return 1;
}

c_fn int ossl_lib_ctx_clear_new_providers_loaded(OSSL_LIB_CTX * ctx, int op) {
  uint64_t val = ~(1ULL << op);
  uint64_t ret;
  ctx = ossl_lib_ctx_get_concrete(ctx);
  if (!CRYPTO_atomic_and(&ctx->new_provider_loaded, val, &ret, ctx->lock))
    return 0;
  return 1;
}

c_fn void * OSSL_LIB_CTX_get_data(OSSL_LIB_CTX * ctx, int index) {
  return ossl_lib_ctx_get_data(ctx, index);
}

c_fn OSSL_EX_DATA_GLOBAL * ossl_lib_ctx_get_ex_data_global(OSSL_LIB_CTX * ctx) {
  ctx = ossl_lib_ctx_get_concrete(ctx);
  if (ctx == ((void *)0))
    return ((void *)0);
  return &ctx->global;
}

c_fn const char * ossl_lib_ctx_get_descriptor(OSSL_LIB_CTX * libctx) {
  if (ossl_lib_ctx_is_global_default(libctx))
    return "Global default library context";
  if (ossl_lib_ctx_is_default(libctx))
    return "Thread-local default library context";
  return "Non-default library context";
}

c_fn int OSSL_LIB_CTX_get_conf_diagnostics(OSSL_LIB_CTX * libctx) {
  libctx = ossl_lib_ctx_get_concrete(libctx);
  if (libctx == ((void *)0))
    return 0;
  return libctx->conf_diagnostics;
}

c_fn void OSSL_LIB_CTX_set_conf_diagnostics(OSSL_LIB_CTX * libctx, int value) {
  libctx = ossl_lib_ctx_get_concrete(libctx);
  if (libctx == ((void *)0))
    return;
  libctx->conf_diagnostics = value;
}

c_tu_end sourceTU

end OpenSSL.Crypto.Context
