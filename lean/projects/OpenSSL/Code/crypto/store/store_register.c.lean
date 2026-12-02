import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoStore.StoreRegister

open C99

c_tu_begin sourceTU "crypto/store/store_register.c"

c_include "stdarg.h"


c_typedef unsigned long size_t;

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_typedef int pthread_once_t;

c_fwd struct __va_list_tag;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_pkey_st;

c_typedef struct evp_pkey_st EVP_PKEY;

c_fwd struct evp_skey_st;

c_typedef struct evp_skey_st EVP_SKEY;

c_fwd struct x509_st;

c_typedef struct x509_st X509;

c_fwd struct X509_crl_st;

c_typedef struct X509_crl_st X509_CRL;

c_fwd struct X509_name_st;

c_typedef struct X509_name_st X509_NAME;

c_fwd struct ui_method_st;

c_typedef struct ui_method_st UI_METHOD;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

c_fwd struct ossl_store_info_st;

c_typedef struct ossl_store_info_st OSSL_STORE_INFO;

c_fwd struct ossl_store_search_st;

c_typedef struct ossl_store_search_st OSSL_STORE_SEARCH;

c_fwd struct ossl_store_loader_st;

c_typedef struct ossl_store_loader_st OSSL_STORE_LOADER;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_core_bio_st;

c_typedef struct ossl_core_bio_st OSSL_CORE_BIO;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_typedef_fn int OSSL_PASSPHRASE_CALLBACK(char *, size_t, size_t *, const OSSL_PARAM *, void *);

c_typedef void CRYPTO_RWLOCK;

c_proto CRYPTO_RWLOCK * CRYPTO_THREAD_lock_new(void);

c_proto int CRYPTO_THREAD_write_lock(CRYPTO_RWLOCK * lock);

c_proto int CRYPTO_THREAD_unlock(CRYPTO_RWLOCK * lock);

c_proto void CRYPTO_THREAD_lock_free(CRYPTO_RWLOCK * lock);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_typedef pthread_once_t CRYPTO_ONCE;

c_proto int CRYPTO_THREAD_run_once(CRYPTO_ONCE * once, void (*init)(void));

c_typedef int (*OPENSSL_LH_COMPFUNC)(const void *, const void *);

c_typedef int (*OPENSSL_LH_COMPFUNCTHUNK)(const void *, const void *, OPENSSL_LH_COMPFUNC);

c_typedef unsigned long (*OPENSSL_LH_HASHFUNC)(const void *);

c_typedef unsigned long (*OPENSSL_LH_HASHFUNCTHUNK)(const void *, OPENSSL_LH_HASHFUNC);

c_typedef void (*OPENSSL_LH_DOALL_FUNC)(void *);

c_typedef void (*OPENSSL_LH_DOALL_FUNC_THUNK)(void *, OPENSSL_LH_DOALL_FUNC);

c_typedef void (*OPENSSL_LH_DOALL_FUNCARG)(void *, void *);

c_typedef void (*OPENSSL_LH_DOALL_FUNCARG_THUNK)(void *, void *, OPENSSL_LH_DOALL_FUNCARG);

c_fwd struct lhash_st;

c_typedef struct lhash_st OPENSSL_LHASH;

c_proto int OPENSSL_LH_error(OPENSSL_LHASH * lh);

c_proto OPENSSL_LHASH * OPENSSL_LH_new(OPENSSL_LH_HASHFUNC h, OPENSSL_LH_COMPFUNC c);

c_proto OPENSSL_LHASH * OPENSSL_LH_set_thunks(OPENSSL_LHASH * lh, OPENSSL_LH_HASHFUNCTHUNK hw, OPENSSL_LH_COMPFUNCTHUNK cw, OPENSSL_LH_DOALL_FUNC_THUNK daw, OPENSSL_LH_DOALL_FUNCARG_THUNK daaw);

c_proto void OPENSSL_LH_free(OPENSSL_LHASH * lh);

c_proto void * OPENSSL_LH_insert(OPENSSL_LHASH * lh, void * data);

c_proto void * OPENSSL_LH_delete(OPENSSL_LHASH * lh, const void * data);

c_proto void * OPENSSL_LH_retrieve(OPENSSL_LHASH * lh, const void * data);

c_proto void OPENSSL_LH_doall_arg_thunk(OPENSSL_LHASH * lh, OPENSSL_LH_DOALL_FUNCARG_THUNK daaw, OPENSSL_LH_DOALL_FUNCARG fn, void * arg);

c_proto unsigned long OPENSSL_LH_strhash(const char * c);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ossl_ctype_check(int c, unsigned int mask);

c_typedef_fn void * OSSL_FUNC_store_open_fn(void *, const char *);

c_typedef_fn void * OSSL_FUNC_store_attach_fn(void *, OSSL_CORE_BIO *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_store_settable_ctx_params_fn(void *);

c_typedef_fn int OSSL_FUNC_store_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_store_load_fn(void *, OSSL_CALLBACK *, void *, OSSL_PASSPHRASE_CALLBACK *, void *);

c_typedef_fn int OSSL_FUNC_store_eof_fn(void *);

c_typedef_fn int OSSL_FUNC_store_close_fn(void *);

c_typedef_fn int OSSL_FUNC_store_export_object_fn(void *, const void *, size_t, OSSL_CALLBACK *, void *);

c_typedef_fn int OSSL_FUNC_store_delete_fn(void *, const char *, const OSSL_PARAM *, OSSL_PASSPHRASE_CALLBACK *, void *);

c_typedef_fn void * OSSL_FUNC_store_open_ex_fn(void *, const char *, const OSSL_PARAM *, OSSL_PASSPHRASE_CALLBACK *, void *);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_fwd struct ossl_store_loader_ctx_st;

c_typedef struct ossl_store_loader_ctx_st OSSL_STORE_LOADER_CTX;

c_typedef OSSL_STORE_LOADER_CTX * (*OSSL_STORE_open_fn)(const OSSL_STORE_LOADER *, const char *, const UI_METHOD *, void *);

c_typedef OSSL_STORE_LOADER_CTX * (*OSSL_STORE_open_ex_fn)(const OSSL_STORE_LOADER *, const char *, OSSL_LIB_CTX *, const char *, const UI_METHOD *, void *);

c_typedef OSSL_STORE_LOADER_CTX * (*OSSL_STORE_attach_fn)(const OSSL_STORE_LOADER *, BIO *, OSSL_LIB_CTX *, const char *, const UI_METHOD *, void *);

c_typedef int (*OSSL_STORE_ctrl_fn)(OSSL_STORE_LOADER_CTX *, int, va_list);

c_typedef int (*OSSL_STORE_expect_fn)(OSSL_STORE_LOADER_CTX *, int);

c_typedef int (*OSSL_STORE_find_fn)(OSSL_STORE_LOADER_CTX *, const OSSL_STORE_SEARCH *);

c_typedef OSSL_STORE_INFO * (*OSSL_STORE_load_fn)(OSSL_STORE_LOADER_CTX *, const UI_METHOD *, void *);

c_typedef int (*OSSL_STORE_eof_fn)(OSSL_STORE_LOADER_CTX *);

c_typedef int (*OSSL_STORE_error_fn)(OSSL_STORE_LOADER_CTX *);

c_typedef int (*OSSL_STORE_close_fn)(OSSL_STORE_LOADER_CTX *);

c_struct ossl_store_info_st {
  int type;
  union {
    void * data;
    struct {
      char * name;
      char * desc;
    } name;
    EVP_PKEY * params;
    EVP_PKEY * pubkey;
    EVP_PKEY * pkey;
    X509 * x509;
    X509_CRL * crl;
    EVP_SKEY * skey;
  } _;
};

c_struct ossl_store_search_st {
  int search_type;
  const X509_NAME * name;
  const ASN1_INTEGER * serial;
  const EVP_MD * digest;
  const unsigned char * string;
  size_t stringlength;
};

c_proto int ossl_store_register_loader_int(OSSL_STORE_LOADER * loader);

c_proto OSSL_STORE_LOADER * ossl_store_unregister_loader_int(const char * scheme);

c_struct ossl_store_loader_st {
  const char * scheme;
  OSSL_STORE_open_fn open;
  OSSL_STORE_attach_fn attach;
  OSSL_STORE_ctrl_fn ctrl;
  OSSL_STORE_expect_fn expect;
  OSSL_STORE_find_fn find;
  OSSL_STORE_load_fn load;
  OSSL_STORE_eof_fn eof;
  OSSL_STORE_error_fn error;
  OSSL_STORE_close_fn closefn;
  OSSL_STORE_open_ex_fn open_ex;
  OSSL_PROVIDER * prov;
  int scheme_id;
  const char * propdef;
  const char * description;
  int no_store;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_store_open_fn * p_open;
  OSSL_FUNC_store_attach_fn * p_attach;
  OSSL_FUNC_store_settable_ctx_params_fn * p_settable_ctx_params;
  OSSL_FUNC_store_set_ctx_params_fn * p_set_ctx_params;
  OSSL_FUNC_store_load_fn * p_load;
  OSSL_FUNC_store_eof_fn * p_eof;
  OSSL_FUNC_store_close_fn * p_close;
  OSSL_FUNC_store_export_object_fn * p_export_object;
  OSSL_FUNC_store_delete_fn * p_delete;
  OSSL_FUNC_store_open_ex_fn * p_open_ex;
};

c_fwd union lh_OSSL_STORE_LOADER_dummy;

c_union lh_OSSL_STORE_LOADER_dummy {
  void * d1;
  unsigned long d2;
  int d3;
};

c_struct lhash_st_OSSL_STORE_LOADER {
  union lh_OSSL_STORE_LOADER_dummy dummy;
};

c_fn static unsigned long lh_OSSL_STORE_LOADER_hfn_thunk(const void * data, OPENSSL_LH_HASHFUNC hfn) {
  unsigned long (*hfn_conv)(const OSSL_STORE_LOADER *) = (unsigned long (*)(const OSSL_STORE_LOADER *))hfn;
  return hfn_conv((const OSSL_STORE_LOADER *)data);
}

c_fn static int lh_OSSL_STORE_LOADER_cfn_thunk(const void * da, const void * db, OPENSSL_LH_COMPFUNC cfn) {
  int (*cfn_conv)(const OSSL_STORE_LOADER *, const OSSL_STORE_LOADER *) = (int (*)(const OSSL_STORE_LOADER *, const OSSL_STORE_LOADER *))cfn;
  return cfn_conv((const OSSL_STORE_LOADER *)da, (const OSSL_STORE_LOADER *)db);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_OSSL_STORE_LOADER_free(struct lhash_st_OSSL_STORE_LOADER * lh) {
  OPENSSL_LH_free((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_STORE_LOADER * lh_OSSL_STORE_LOADER_insert(struct lhash_st_OSSL_STORE_LOADER * lh, OSSL_STORE_LOADER * d) {
  return (OSSL_STORE_LOADER *)OPENSSL_LH_insert((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_STORE_LOADER * lh_OSSL_STORE_LOADER_delete(struct lhash_st_OSSL_STORE_LOADER * lh, const OSSL_STORE_LOADER * d) {
  return (OSSL_STORE_LOADER *)OPENSSL_LH_delete((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_STORE_LOADER * lh_OSSL_STORE_LOADER_retrieve(struct lhash_st_OSSL_STORE_LOADER * lh, const OSSL_STORE_LOADER * d) {
  return (OSSL_STORE_LOADER *)OPENSSL_LH_retrieve((OPENSSL_LHASH *)lh, d);
}

c_pp "__attribute__((unused))"
c_fn static inline int lh_OSSL_STORE_LOADER_error(struct lhash_st_OSSL_STORE_LOADER * lh) {
  return OPENSSL_LH_error((OPENSSL_LHASH *)lh);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_OSSL_STORE_LOADER_doall_thunk(void * node, OPENSSL_LH_DOALL_FUNC doall) {
  void (*doall_conv)(OSSL_STORE_LOADER *) = (void (*)(OSSL_STORE_LOADER *))doall;
  doall_conv((OSSL_STORE_LOADER *)node);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_OSSL_STORE_LOADER_doall_arg_thunk(void * node, void * arg, OPENSSL_LH_DOALL_FUNCARG doall) {
  void (*doall_conv)(OSSL_STORE_LOADER *, void *) = (void (*)(OSSL_STORE_LOADER *, void *))doall;
  doall_conv((OSSL_STORE_LOADER *)node, arg);
}

c_pp "__attribute__((unused))"
c_fn static inline struct lhash_st_OSSL_STORE_LOADER * lh_OSSL_STORE_LOADER_new(unsigned long (*hfn)(const OSSL_STORE_LOADER *), int (*cfn)(const OSSL_STORE_LOADER *, const OSSL_STORE_LOADER *)) {
  return (struct lhash_st_OSSL_STORE_LOADER *)OPENSSL_LH_set_thunks(OPENSSL_LH_new((OPENSSL_LH_HASHFUNC)hfn, (OPENSSL_LH_COMPFUNC)cfn), lh_OSSL_STORE_LOADER_hfn_thunk, lh_OSSL_STORE_LOADER_cfn_thunk, lh_OSSL_STORE_LOADER_doall_thunk, lh_OSSL_STORE_LOADER_doall_arg_thunk);
}

c_global static CRYPTO_RWLOCK * registry_lock;

c_global static CRYPTO_ONCE registry_init = 0;

c_proto static int do_registry_init(void);

c_global static int do_registry_init_ossl_ret_ = 0;

c_fn static void do_registry_init_ossl_(void) {
  do_registry_init_ossl_ret_ = do_registry_init();
}

c_fn static int do_registry_init(void) {
  registry_lock = CRYPTO_THREAD_lock_new();
  return registry_lock != ((void *)0);
}

c_fn OSSL_STORE_LOADER * OSSL_STORE_LOADER_new(ENGINE * e, const char * scheme) {
  OSSL_STORE_LOADER * res = ((void *)0);
  if (!__builtin_expect(!!((e == ((void *)0)) != 0), 1))
    return ((void *)0);
  if (scheme == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/store/store_register.c", 44, __func__), ERR_set_error)((44), (106), ((void *)0));
    return ((void *)0);
  }
  if ((res = CRYPTO_zalloc((sizeof((*res))), "crypto/store/store_register.c", 48)) == ((void *)0))
    return ((void *)0);
  res->scheme = scheme;
  return res;
}

c_fn const char * OSSL_STORE_LOADER_get0_scheme(const OSSL_STORE_LOADER * loader) {
  return loader->scheme;
}

c_fn int OSSL_STORE_LOADER_set_open(OSSL_STORE_LOADER * loader, OSSL_STORE_open_fn open_function) {
  loader->open = open_function;
  return 1;
}

c_fn int OSSL_STORE_LOADER_set_open_ex(OSSL_STORE_LOADER * loader, OSSL_STORE_open_ex_fn open_ex_function) {
  loader->open_ex = open_ex_function;
  return 1;
}

c_fn int OSSL_STORE_LOADER_set_attach(OSSL_STORE_LOADER * loader, OSSL_STORE_attach_fn attach_function) {
  loader->attach = attach_function;
  return 1;
}

c_fn int OSSL_STORE_LOADER_set_ctrl(OSSL_STORE_LOADER * loader, OSSL_STORE_ctrl_fn ctrl_function) {
  loader->ctrl = ctrl_function;
  return 1;
}

c_fn int OSSL_STORE_LOADER_set_expect(OSSL_STORE_LOADER * loader, OSSL_STORE_expect_fn expect_function) {
  loader->expect = expect_function;
  return 1;
}

c_fn int OSSL_STORE_LOADER_set_find(OSSL_STORE_LOADER * loader, OSSL_STORE_find_fn find_function) {
  loader->find = find_function;
  return 1;
}

c_fn int OSSL_STORE_LOADER_set_load(OSSL_STORE_LOADER * loader, OSSL_STORE_load_fn load_function) {
  loader->load = load_function;
  return 1;
}

c_fn int OSSL_STORE_LOADER_set_eof(OSSL_STORE_LOADER * loader, OSSL_STORE_eof_fn eof_function) {
  loader->eof = eof_function;
  return 1;
}

c_fn int OSSL_STORE_LOADER_set_error(OSSL_STORE_LOADER * loader, OSSL_STORE_error_fn error_function) {
  loader->error = error_function;
  return 1;
}

c_fn int OSSL_STORE_LOADER_set_close(OSSL_STORE_LOADER * loader, OSSL_STORE_close_fn close_function) {
  loader->closefn = close_function;
  return 1;
}

c_fn static unsigned long store_loader_hash(const OSSL_STORE_LOADER * v) {
  return OPENSSL_LH_strhash(v->scheme);
}

c_fn static int store_loader_cmp(const OSSL_STORE_LOADER * a, const OSSL_STORE_LOADER * b) {
  ((void)(0));
  return strcmp(a->scheme, b->scheme);
}

c_global static struct lhash_st_OSSL_STORE_LOADER * loader_register = ((void *)0);

c_fn static int ossl_store_register_init(void) {
  if (loader_register == ((void *)0)) {
    loader_register = lh_OSSL_STORE_LOADER_new(store_loader_hash, store_loader_cmp);
  }
  return loader_register != ((void *)0);
}

c_fn int ossl_store_register_loader_int(OSSL_STORE_LOADER * loader) {
  const char * scheme = loader->scheme;
  int ok = 0;
  do {
    if ((ossl_ctype_check((*(scheme)), (1 | 2))))
      while (*(scheme) != '\x00' && ((ossl_ctype_check((*(scheme)), ((1 | 2) | 4))) || strchr("+-.", *(scheme)) != ((void *)0)))
        (scheme)++;
  } while (0);
  if (*loader->scheme == '\x00' || *scheme != '\x00') {
    (ERR_new(), ERR_set_debug("crypto/store/store_register.c", 169, __func__), ERR_set_error)(44, 106, "scheme=%s", loader->scheme);
    return 0;
  }
  if (loader->open == ((void *)0) || loader->load == ((void *)0) || loader->eof == ((void *)0) || loader->error == ((void *)0) || loader->closefn == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/store/store_register.c", 177, __func__), ERR_set_error)((44), (116), ((void *)0));
    return 0;
  }
  if (!(CRYPTO_THREAD_run_once(&registry_init, do_registry_init_ossl_) ? do_registry_init_ossl_ret_ : 0)) {
    (ERR_new(), ERR_set_debug("crypto/store/store_register.c", 183, __func__), ERR_set_error)((44), ((15 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (!CRYPTO_THREAD_write_lock(registry_lock))
    return 0;
  if (ossl_store_register_init() && (lh_OSSL_STORE_LOADER_insert(loader_register, loader) != ((void *)0) || lh_OSSL_STORE_LOADER_error(loader_register) == 0))
    ok = 1;
  CRYPTO_THREAD_unlock(registry_lock);
  return ok;
}

c_fn int OSSL_STORE_register_loader(OSSL_STORE_LOADER * loader) {
  return ossl_store_register_loader_int(loader);
}

c_fn const OSSL_STORE_LOADER * ossl_store_get0_loader_int(const char * scheme) {
  OSSL_STORE_LOADER template;
  OSSL_STORE_LOADER * loader = ((void *)0);
  template.scheme = scheme;
  template.open = ((void *)0);
  template.load = ((void *)0);
  template.eof = ((void *)0);
  template.closefn = ((void *)0);
  template.open_ex = ((void *)0);
  if (!(CRYPTO_THREAD_run_once(&registry_init, do_registry_init_ossl_) ? do_registry_init_ossl_ret_ : 0)) {
    (ERR_new(), ERR_set_debug("crypto/store/store_register.c", 217, __func__), ERR_set_error)((44), ((15 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if (!CRYPTO_THREAD_write_lock(registry_lock))
    return ((void *)0);
  if (!ossl_store_register_init())
    (ERR_new(), ERR_set_debug("crypto/store/store_register.c", 224, __func__), ERR_set_error)((44), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  else
    if ((loader = lh_OSSL_STORE_LOADER_retrieve(loader_register, &template)) == ((void *)0))
      (ERR_new(), ERR_set_debug("crypto/store/store_register.c", 228, __func__), ERR_set_error)(44, 105, "scheme=%s", scheme);
  CRYPTO_THREAD_unlock(registry_lock);
  return loader;
}

c_fn OSSL_STORE_LOADER * ossl_store_unregister_loader_int(const char * scheme) {
  OSSL_STORE_LOADER template;
  OSSL_STORE_LOADER * loader = ((void *)0);
  template.scheme = scheme;
  template.open = ((void *)0);
  template.load = ((void *)0);
  template.eof = ((void *)0);
  template.closefn = ((void *)0);
  if (!(CRYPTO_THREAD_run_once(&registry_init, do_registry_init_ossl_) ? do_registry_init_ossl_ret_ : 0)) {
    (ERR_new(), ERR_set_debug("crypto/store/store_register.c", 249, __func__), ERR_set_error)((44), ((15 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  if (!CRYPTO_THREAD_write_lock(registry_lock))
    return ((void *)0);
  if (!ossl_store_register_init())
    (ERR_new(), ERR_set_debug("crypto/store/store_register.c", 256, __func__), ERR_set_error)((44), ((259 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
  else
    if ((loader = lh_OSSL_STORE_LOADER_delete(loader_register, &template)) == ((void *)0))
      (ERR_new(), ERR_set_debug("crypto/store/store_register.c", 260, __func__), ERR_set_error)(44, 105, "scheme=%s", scheme);
  CRYPTO_THREAD_unlock(registry_lock);
  return loader;
}

c_fn OSSL_STORE_LOADER * OSSL_STORE_unregister_loader(const char * scheme) {
  return ossl_store_unregister_loader_int(scheme);
}

c_fn void ossl_store_destroy_loaders_int(void) {
  lh_OSSL_STORE_LOADER_free(loader_register);
  loader_register = ((void *)0);
  CRYPTO_THREAD_lock_free(registry_lock);
  registry_lock = ((void *)0);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_OSSL_STORE_LOADER_doall_void_thunk(void * node, void * arg, OPENSSL_LH_DOALL_FUNCARG fn) {
  void (*fn_conv)(const OSSL_STORE_LOADER *, void *) = (void (*)(const OSSL_STORE_LOADER *, void *))fn;
  fn_conv((const OSSL_STORE_LOADER *)node, (void *)arg);
}

c_pp "__attribute__((unused))"
c_fn static inline void lh_OSSL_STORE_LOADER_doall_void(struct lhash_st_OSSL_STORE_LOADER * lh, void (*fn)(const OSSL_STORE_LOADER *, void *), void * arg) {
  OPENSSL_LH_doall_arg_thunk((OPENSSL_LHASH *)lh, lh_OSSL_STORE_LOADER_doall_void_thunk, (OPENSSL_LH_DOALL_FUNCARG)fn, (void *)arg);
}

c_fwd struct lhash_st_OSSL_STORE_LOADER;

c_fn int OSSL_STORE_do_all_loaders(void (*do_function)(const OSSL_STORE_LOADER *, void *), void * do_arg) {
  if (ossl_store_register_init())
    lh_OSSL_STORE_LOADER_doall_void(loader_register, do_function, do_arg);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoStore.StoreRegister
