import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoStore.StoreLib

open C99

c_tu_begin sourceTU "crypto/store/store_lib.c"

c_include "stdarg.h"


c_typedef unsigned long size_t;

c_pp "extern int strncmp(const char *, const char *, size_t) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strncmp(const char * __s1, const char * __s2, size_t __n);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_fwd struct __va_list_tag;

c_fwd struct stack_st;

c_typedef struct stack_st OPENSSL_STACK;

c_typedef void (*OPENSSL_sk_freefunc)(void *);

c_typedef void (*OPENSSL_sk_freefunc_thunk)(OPENSSL_sk_freefunc, void *);

c_proto int OPENSSL_sk_num(const OPENSSL_STACK * arg0);

c_proto OPENSSL_STACK * OPENSSL_sk_set_thunks(OPENSSL_STACK * st, OPENSSL_sk_freefunc_thunk f_thunk);

c_proto void OPENSSL_sk_free(OPENSSL_STACK * arg0);

c_proto void OPENSSL_sk_pop_free(OPENSSL_STACK * st, OPENSSL_sk_freefunc func);

c_proto void * OPENSSL_sk_shift(OPENSSL_STACK * st);

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct asn1_string_st;

c_typedef struct asn1_string_st ASN1_INTEGER;

c_fwd struct bio_st;

c_typedef struct bio_st BIO;

c_fwd struct bignum_st;

c_typedef struct bignum_st BIGNUM;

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

c_fwd struct ossl_param_bld_st;

c_typedef struct ossl_param_bld_st OSSL_PARAM_BLD;

c_typedef_fn int pem_password_cb(char *, int, int, void *);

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

c_proto size_t OPENSSL_strlcpy(char * dst, const char * src, size_t siz);

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int ERR_set_mark(void);

c_proto int ERR_pop_to_mark(void);

c_proto int ERR_clear_last_mark(void);

c_global extern const char *const OSSL_STORE_PARAM_alias;

c_global extern const char *const OSSL_STORE_PARAM_digest;

c_global extern const char *const OSSL_STORE_PARAM_expect;

c_global extern const char *const OSSL_STORE_PARAM_fingerprint;

c_global extern const char *const OSSL_STORE_PARAM_issuer;

c_global extern const char *const OSSL_STORE_PARAM_properties;

c_global extern const char *const OSSL_STORE_PARAM_serial;

c_global extern const char *const OSSL_STORE_PARAM_subject;

c_proto void * OSSL_PROVIDER_get0_provider_ctx(const OSSL_PROVIDER * prov);

c_proto void BN_free(BIGNUM * a);

c_proto const OSSL_PARAM * OSSL_PARAM_locate_const(const OSSL_PARAM * p, const char * key);

c_proto OSSL_PARAM OSSL_PARAM_construct_int(const char * key, int * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto void OSSL_PARAM_free(OSSL_PARAM * p);

c_proto OSSL_PARAM_BLD * OSSL_PARAM_BLD_new(void);

c_proto OSSL_PARAM * OSSL_PARAM_BLD_to_param(OSSL_PARAM_BLD * bld);

c_proto void OSSL_PARAM_BLD_free(OSSL_PARAM_BLD * bld);

c_proto int OSSL_PARAM_BLD_push_BN(OSSL_PARAM_BLD * bld, const char * key, const BIGNUM * bn);

c_proto int OSSL_PARAM_BLD_push_utf8_string(OSSL_PARAM_BLD * bld, const char * key, const char * buf, size_t bsize);

c_proto int OSSL_PARAM_BLD_push_octet_string(OSSL_PARAM_BLD * bld, const char * key, const void * buf, size_t bsize);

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

c_proto BIGNUM * ASN1_INTEGER_to_BN(const ASN1_INTEGER * ai, BIGNUM * bn);

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto int EVP_PKEY_up_ref(EVP_PKEY * pkey);

c_proto void EVP_PKEY_free(EVP_PKEY * pkey);

c_proto int EVP_SKEY_up_ref(EVP_SKEY * skey);

c_proto void EVP_SKEY_free(EVP_SKEY * skey);

c_proto extern int i2d_X509_NAME(const X509_NAME * a, unsigned char * * out);

c_proto extern void X509_free(X509 * a);

c_proto extern void X509_CRL_free(X509_CRL * a);

c_proto int X509_up_ref(X509 * x);

c_proto int X509_CRL_up_ref(X509_CRL * crl);

c_fwd struct ossl_store_ctx_st;

c_typedef struct ossl_store_ctx_st OSSL_STORE_CTX;

c_typedef OSSL_STORE_INFO * (*OSSL_STORE_post_process_info_fn)(OSSL_STORE_INFO *, void *);

c_proto OSSL_STORE_CTX * OSSL_STORE_open_ex(const char * uri, OSSL_LIB_CTX * libctx, const char * propq, const UI_METHOD * ui_method, void * ui_data, const OSSL_PARAM * params, OSSL_STORE_post_process_info_fn post_process, void * post_process_data);

c_proto extern int OSSL_STORE_vctrl(OSSL_STORE_CTX * ctx, int cmd, va_list args);

c_proto int OSSL_STORE_eof(OSSL_STORE_CTX * ctx);

c_proto OSSL_STORE_INFO * OSSL_STORE_INFO_new(int type, void * data);

c_proto int OSSL_STORE_INFO_get_type(const OSSL_STORE_INFO * info);

c_proto void OSSL_STORE_INFO_free(OSSL_STORE_INFO * info);

c_proto OSSL_STORE_LOADER * OSSL_STORE_LOADER_fetch(OSSL_LIB_CTX * libctx, const char * scheme, const char * properties);

c_proto void OSSL_STORE_LOADER_free(OSSL_STORE_LOADER * loader);

c_proto const OSSL_PROVIDER * OSSL_STORE_LOADER_get0_provider(const OSSL_STORE_LOADER * loader);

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

c_proto int ossl_ctype_check(int c, unsigned int mask);

c_proto void * ossl_provider_ctx(const OSSL_PROVIDER * prov);

c_proto OSSL_CORE_BIO * ossl_core_bio_new_from_bio(BIO * bio);

c_proto int ossl_core_bio_free(OSSL_CORE_BIO * cb);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_enum { is_expl_passphrase = 1, is_pem_password, is_ossl_passphrase, is_ui_method };

c_struct ossl_passphrase_data_st {
  unsigned int type;
  union {
    struct {
      char * passphrase_copy;
      size_t passphrase_len;
    } expl_passphrase;
    struct {
      pem_password_cb * password_cb;
      void * password_cbarg;
    } pem_password;
    struct {
      OSSL_PASSPHRASE_CALLBACK * passphrase_cb;
      void * passphrase_cbarg;
    } ossl_passphrase;
    struct {
      const UI_METHOD * ui_method;
      void * ui_method_data;
    } ui_method;
  } _;
  unsigned int flag_cache_passphrase : 1;
  char * cached_passphrase;
  size_t cached_passphrase_len;
};

c_proto void ossl_pw_clear_passphrase_data(struct ossl_passphrase_data_st * data);

c_proto void ossl_pw_clear_passphrase_cache(struct ossl_passphrase_data_st * data);

c_proto int ossl_pw_set_ui_method(struct ossl_passphrase_data_st * data, const UI_METHOD * ui_method, void * ui_data);

c_proto int ossl_pw_enable_passphrase_caching(struct ossl_passphrase_data_st * data);

c_proto int ossl_pw_passphrase_callback_dec(char * arg0, size_t arg1, size_t * arg2, const OSSL_PARAM * arg3, void * arg4);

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

c_fwd struct stack_st_OSSL_STORE_INFO;

c_typedef void (*sk_OSSL_STORE_INFO_freefunc)(OSSL_STORE_INFO *);

c_fn static inline void sk_OSSL_STORE_INFO_freefunc_thunk(OPENSSL_sk_freefunc freefunc_arg, void * ptr) {
  sk_OSSL_STORE_INFO_freefunc freefunc = (sk_OSSL_STORE_INFO_freefunc)freefunc_arg;
  freefunc((OSSL_STORE_INFO *)ptr);
}

c_pp "__attribute__((unused))"
c_fn static inline int sk_OSSL_STORE_INFO_num(const struct stack_st_OSSL_STORE_INFO * sk) {
  return OPENSSL_sk_num((const OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_STORE_INFO_free(struct stack_st_OSSL_STORE_INFO * sk) {
  OPENSSL_sk_free((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline OSSL_STORE_INFO * sk_OSSL_STORE_INFO_shift(struct stack_st_OSSL_STORE_INFO * sk) {
  return (OSSL_STORE_INFO *)OPENSSL_sk_shift((OPENSSL_STACK *)sk);
}

c_pp "__attribute__((unused))"
c_fn static inline void sk_OSSL_STORE_INFO_pop_free(struct stack_st_OSSL_STORE_INFO * sk, sk_OSSL_STORE_INFO_freefunc freefunc) {
  OPENSSL_sk_freefunc_thunk f_thunk;
  f_thunk = (OPENSSL_sk_freefunc_thunk)sk_OSSL_STORE_INFO_freefunc_thunk;
  sk = (struct stack_st_OSSL_STORE_INFO *)OPENSSL_sk_set_thunks((OPENSSL_STACK *)sk, f_thunk);
  OPENSSL_sk_pop_free((OPENSSL_STACK *)sk, (OPENSSL_sk_freefunc)freefunc);
}

c_struct ossl_store_search_st {
  int search_type;
  const X509_NAME * name;
  const ASN1_INTEGER * serial;
  const EVP_MD * digest;
  const unsigned char * string;
  size_t stringlength;
};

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

c_proto const OSSL_STORE_LOADER * ossl_store_get0_loader_int(const char * scheme);

c_struct ossl_store_ctx_st {
  const OSSL_STORE_LOADER * loader;
  OSSL_STORE_LOADER * fetched_loader;
  OSSL_STORE_LOADER_CTX * loader_ctx;
  OSSL_STORE_post_process_info_fn post_process;
  void * post_process_data;
  int expected_type;
  char * properties;
  int loading;
  int error_flag;
  struct stack_st_OSSL_STORE_INFO * cached_info;
  struct ossl_passphrase_data_st pwdata;
};

c_struct ossl_load_result_data_st {
  OSSL_STORE_INFO * v;
  OSSL_STORE_CTX * ctx;
};

c_proto int ossl_store_handle_load_result(const OSSL_PARAM * arg0, void * arg1);

c_proto static int ossl_store_close_it(OSSL_STORE_CTX * ctx);

c_fn static int loader_set_params(OSSL_STORE_LOADER * loader, OSSL_STORE_LOADER_CTX * loader_ctx, const OSSL_PARAM * params, const char * propq) {
  if (params != ((void *)0)) {
    if (!loader->p_set_ctx_params(loader_ctx, params))
      return 0;
  }
  if (propq != ((void *)0)) {
    OSSL_PARAM propp[2];
    if (OSSL_PARAM_locate_const(params, "properties") != ((void *)0))
      return 1;
    propp[0] = OSSL_PARAM_construct_utf8_string(OSSL_STORE_PARAM_properties, (char *)propq, 0);
    propp[1] = OSSL_PARAM_construct_end();
    if (!loader->p_set_ctx_params(loader_ctx, propp))
      return 0;
  }
  return 1;
}

c_fn OSSL_STORE_CTX * OSSL_STORE_open_ex(const char * uri, OSSL_LIB_CTX * libctx, const char * propq, const UI_METHOD * ui_method, void * ui_data, const OSSL_PARAM * params, OSSL_STORE_post_process_info_fn post_process, void * post_process_data) {
  struct ossl_passphrase_data_st pwdata = { 0 };
  const OSSL_STORE_LOADER * loader = ((void *)0);
  OSSL_STORE_LOADER * fetched_loader = ((void *)0);
  OSSL_STORE_LOADER_CTX * loader_ctx = ((void *)0);
  OSSL_STORE_CTX * ctx = ((void *)0);
  char * propq_copy = ((void *)0);
  int no_loader_found = 1;
  char scheme_copy[256];
  char * p = scheme_copy;
  char * schemes[2];
  char * scheme = ((void *)0);
  size_t schemes_n = 0;
  size_t i;
  if (uri == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/store/store_lib.c", 82, __func__), ERR_set_error)((44), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  schemes[schemes_n++] = "file";
  OPENSSL_strlcpy(scheme_copy, uri, (sizeof((scheme_copy))));
  do {
    if ((ossl_ctype_check((*(p)), (1 | 2))))
      while (*(p) != '\x00' && ((ossl_ctype_check((*(p)), ((1 | 2) | 4))) || strchr("+-.", *(p)) != ((void *)0)))
        (p)++;
  } while (0);
  if (p != scheme_copy && *p == ':') {
    *p++ = '\x00';
    if (OPENSSL_strcasecmp(scheme_copy, "file") != 0) {
      if (strncmp(p, "//", (sizeof(("//"))) - 1) == 0)
        schemes_n.-;
      schemes[schemes_n++] = scheme_copy;
    }
  }
  ERR_set_mark();
  if (ui_method != ((void *)0) && (!ossl_pw_set_ui_method(&pwdata, ui_method, ui_data) || !ossl_pw_enable_passphrase_caching(&pwdata))) {
    (ERR_new(), ERR_set_debug("crypto/store/store_lib.c", 116, __func__), ERR_set_error)((44), ((15 | (2 << 18L))), ((void *)0));
    goto err;
  }
  for (i = 0; loader_ctx == ((void *)0) && i < schemes_n; i++) {
    scheme = schemes[i];
    ((void)0);
    ERR_set_mark();
    if ((loader = ossl_store_get0_loader_int(scheme)) != ((void *)0)) {
      ERR_clear_last_mark();
      no_loader_found = 0;
      if (loader->open_ex != ((void *)0))
        loader_ctx = loader->open_ex(loader, uri, libctx, propq, ui_method, ui_data);
      else
        loader_ctx = loader->open(loader, uri, ui_method, ui_data);
    } else {
      ERR_pop_to_mark();
    }
    if (loader == ((void *)0) && (fetched_loader = OSSL_STORE_LOADER_fetch(libctx, scheme, propq)) != ((void *)0)) {
      const OSSL_PROVIDER * provider = OSSL_STORE_LOADER_get0_provider(fetched_loader);
      void * provctx = OSSL_PROVIDER_get0_provider_ctx(provider);
      no_loader_found = 0;
      if (fetched_loader->p_open_ex != ((void *)0)) {
        loader_ctx = fetched_loader->p_open_ex(provctx, uri, params, ossl_pw_passphrase_callback_dec, &pwdata);
      } else {
        if (fetched_loader->p_open != ((void *)0) && (loader_ctx = fetched_loader->p_open(provctx, uri)) != ((void *)0) && !loader_set_params(fetched_loader, loader_ctx, params, propq)) {
          (void)fetched_loader->p_close(loader_ctx);
          loader_ctx = ((void *)0);
        }
      }
      if (loader_ctx == ((void *)0)) {
        OSSL_STORE_LOADER_free(fetched_loader);
        fetched_loader = ((void *)0);
      }
      loader = fetched_loader;
      (void)ossl_pw_clear_passphrase_cache(&pwdata);
    }
  }
  if (no_loader_found)
    goto err;
  ((void)0);
  if (loader_ctx == ((void *)0))
    goto err;
  ((void)0);
  if ((propq != ((void *)0) && (propq_copy = CRYPTO_strdup(propq, "crypto/store/store_lib.c", 190)) == ((void *)0)) || (ctx = CRYPTO_zalloc((sizeof((*ctx))), "crypto/store/store_lib.c", 191)) == ((void *)0))
    goto err;
  ctx->properties = propq_copy;
  ctx->fetched_loader = fetched_loader;
  ctx->loader = loader;
  ctx->loader_ctx = loader_ctx;
  ctx->post_process = post_process;
  ctx->post_process_data = post_process_data;
  ctx->pwdata = pwdata;
  ERR_pop_to_mark();
  return ctx;
  err:
  ERR_clear_last_mark();
  if (loader_ctx != ((void *)0)) {
    OSSL_STORE_CTX tmpctx = { ((void *)0) };
    tmpctx.fetched_loader = fetched_loader;
    tmpctx.loader = loader;
    tmpctx.loader_ctx = loader_ctx;
    (void)ossl_store_close_it(&tmpctx);
  }
  OSSL_STORE_LOADER_free(fetched_loader);
  CRYPTO_free(propq_copy, "crypto/store/store_lib.c", 236);
  CRYPTO_free(ctx, "crypto/store/store_lib.c", 237);
  return ((void *)0);
}

c_fn OSSL_STORE_CTX * OSSL_STORE_open(const char * uri, const UI_METHOD * ui_method, void * ui_data, OSSL_STORE_post_process_info_fn post_process, void * post_process_data) {
  return OSSL_STORE_open_ex(uri, ((void *)0), ((void *)0), ui_method, ui_data, ((void *)0), post_process, post_process_data);
}

c_fn int OSSL_STORE_ctrl(OSSL_STORE_CTX * ctx, int cmd, ...) {
  va_list args;
  int ret;
  __builtin_va_start(args, cmd);
  ret = OSSL_STORE_vctrl(ctx, cmd, args);
  __builtin_va_end(args);
  return ret;
}

c_fn int OSSL_STORE_vctrl(OSSL_STORE_CTX * ctx, int cmd, va_list args) {
  if (ctx->fetched_loader != ((void *)0)) {
    if (ctx->fetched_loader->p_set_ctx_params != ((void *)0)) {
      OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
      switch (cmd) {
      case 1:
        {
          int on = *(va_arg(args, int *));
          params[0] = OSSL_PARAM_construct_int("use_secmem", &on);
        }
      break;
      default:
        break;
      }
      return ctx->fetched_loader->p_set_ctx_params(ctx->loader_ctx, params);
    }
  } else
    if (ctx->loader->ctrl != ((void *)0)) {
      return ctx->loader->ctrl(ctx->loader_ctx, cmd, args);
    }
  return 1;
}

c_fn int OSSL_STORE_expect(OSSL_STORE_CTX * ctx, int expected_type) {
  int ret = 1;
  if (ctx == ((void *)0) || expected_type < 0 || expected_type > 7) {
    (ERR_new(), ERR_set_debug("crypto/store/store_lib.c", 300, __func__), ERR_set_error)((44), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (ctx->loading) {
    (ERR_new(), ERR_set_debug("crypto/store/store_lib.c", 304, __func__), ERR_set_error)((44), (117), ((void *)0));
    return 0;
  }
  ctx->expected_type = expected_type;
  if (ctx->fetched_loader != ((void *)0) && ctx->fetched_loader->p_set_ctx_params != ((void *)0)) {
    OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
    params[0] = OSSL_PARAM_construct_int(OSSL_STORE_PARAM_expect, &expected_type);
    ret = ctx->fetched_loader->p_set_ctx_params(ctx->loader_ctx, params);
  }
  if (ctx->fetched_loader == ((void *)0) && ctx->loader->expect != ((void *)0)) {
    ret = ctx->loader->expect(ctx->loader_ctx, expected_type);
  }
  return ret;
}

c_fn int OSSL_STORE_find(OSSL_STORE_CTX * ctx, const OSSL_STORE_SEARCH * search) {
  int ret = 1;
  if (ctx->loading) {
    (ERR_new(), ERR_set_debug("crypto/store/store_lib.c", 330, __func__), ERR_set_error)((44), (117), ((void *)0));
    return 0;
  }
  if (search == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/store/store_lib.c", 334, __func__), ERR_set_error)((44), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ctx->fetched_loader != ((void *)0)) {
    OSSL_PARAM_BLD * bld;
    OSSL_PARAM * params;
    void * name_der = ((void *)0);
    int name_der_sz;
    BIGNUM * number = ((void *)0);
    if (ctx->fetched_loader->p_set_ctx_params == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/store/store_lib.c", 348, __func__), ERR_set_error)((44), (118), ((void *)0));
      return 0;
    }
    if ((bld = OSSL_PARAM_BLD_new()) == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/store/store_lib.c", 353, __func__), ERR_set_error)((44), ((15 | (2 << 18L))), ((void *)0));
      return 0;
    }
    ret = 0;
    switch (search->search_type) {
    case 1:
      if ((name_der_sz = i2d_X509_NAME(search->name, (unsigned char * *)&name_der)) > 0 && OSSL_PARAM_BLD_push_octet_string(bld, OSSL_STORE_PARAM_subject, name_der, name_der_sz))
        ret = 1;
    break;
    case 2:
      if ((name_der_sz = i2d_X509_NAME(search->name, (unsigned char * *)&name_der)) > 0 && (number = ASN1_INTEGER_to_BN(search->serial, ((void *)0))) != ((void *)0) && OSSL_PARAM_BLD_push_octet_string(bld, OSSL_STORE_PARAM_issuer, name_der, name_der_sz) && OSSL_PARAM_BLD_push_BN(bld, OSSL_STORE_PARAM_serial, number))
        ret = 1;
    break;
    case 3:
      if (OSSL_PARAM_BLD_push_utf8_string(bld, OSSL_STORE_PARAM_digest, EVP_MD_get0_name(search->digest), 0) && OSSL_PARAM_BLD_push_octet_string(bld, OSSL_STORE_PARAM_fingerprint, search->string, search->stringlength))
        ret = 1;
    break;
    case 4:
      if (OSSL_PARAM_BLD_push_utf8_string(bld, OSSL_STORE_PARAM_alias, (char *)search->string, search->stringlength))
        ret = 1;
    break;
    }
    if (ret) {
      params = OSSL_PARAM_BLD_to_param(bld);
      ret = ctx->fetched_loader->p_set_ctx_params(ctx->loader_ctx, params);
      OSSL_PARAM_free(params);
    }
    OSSL_PARAM_BLD_free(bld);
    CRYPTO_free(name_der, "crypto/store/store_lib.c", 405);
    BN_free(number);
  } else {
    if (ctx->loader->find == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/store/store_lib.c", 411, __func__), ERR_set_error)((44), (118), ((void *)0));
      return 0;
    }
    ret = ctx->loader->find(ctx->loader_ctx, search);
  }
  return ret;
}

c_fn OSSL_STORE_INFO * OSSL_STORE_load(OSSL_STORE_CTX * ctx) {
  OSSL_STORE_INFO * v = ((void *)0);
  ctx->loading = 1;
  again:
  if (OSSL_STORE_eof(ctx))
    return ((void *)0);
  if (ctx->loader != ((void *)0))
    ((void)0);
  if (ctx->cached_info != ((void *)0)) {
    v = sk_OSSL_STORE_INFO_shift(ctx->cached_info);
  } else {
    if (ctx->fetched_loader != ((void *)0)) {
      struct ossl_load_result_data_st load_data;
      load_data.v = ((void *)0);
      load_data.ctx = ctx;
      ctx->error_flag = 0;
      if (!ctx->fetched_loader->p_load(ctx->loader_ctx, ossl_store_handle_load_result, &load_data, ossl_pw_passphrase_callback_dec, &ctx->pwdata)) {
        ctx->error_flag = 1;
        return ((void *)0);
      }
      v = load_data.v;
    }
    if (ctx->fetched_loader == ((void *)0))
      v = ctx->loader->load(ctx->loader_ctx, ctx->pwdata._.ui_method.ui_method, ctx->pwdata._.ui_method.ui_method_data);
  }
  if (ctx->post_process != ((void *)0) && v != ((void *)0)) {
    v = ctx->post_process(v, ctx->post_process_data);
    if (v == ((void *)0))
      goto again;
  }
  (void)ossl_pw_clear_passphrase_cache(&ctx->pwdata);
  if (v != ((void *)0) && ctx->expected_type != 0) {
    int returned_type = OSSL_STORE_INFO_get_type(v);
    if (returned_type != 1 && returned_type != 0) {
      if (ctx->expected_type != returned_type) {
        OSSL_STORE_INFO_free(v);
        goto again;
      }
    }
  }
  if (v != ((void *)0))
    ((void)0);
  return v;
}

c_fn int OSSL_STORE_delete(const char * uri, OSSL_LIB_CTX * libctx, const char * propq, const UI_METHOD * ui_method, void * ui_data, const OSSL_PARAM * params) {
  OSSL_STORE_LOADER * fetched_loader = ((void *)0);
  char scheme[256];
  char * p;
  int res = 0;
  struct ossl_passphrase_data_st pwdata = { 0 };
  if (uri == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/store/store_lib.c", 503, __func__), ERR_set_error)((44), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  OPENSSL_strlcpy(scheme, uri, (sizeof((scheme))));
  if ((p = strchr(scheme, ':')) != ((void *)0))
    *p++ = '\x00';
  else
    return 0;
  if (ui_method != ((void *)0) && (!ossl_pw_set_ui_method(&pwdata, ui_method, ui_data) || !ossl_pw_enable_passphrase_caching(&pwdata))) {
    (ERR_new(), ERR_set_debug("crypto/store/store_lib.c", 515, __func__), ERR_set_error)((44), ((15 | (2 << 18L))), ((void *)0));
    return 0;
  }
  ((void)0);
  fetched_loader = OSSL_STORE_LOADER_fetch(libctx, scheme, propq);
  if (fetched_loader != ((void *)0) && fetched_loader->p_delete != ((void *)0)) {
    const OSSL_PROVIDER * provider = OSSL_STORE_LOADER_get0_provider(fetched_loader);
    void * provctx = OSSL_PROVIDER_get0_provider_ctx(provider);
    ((void)0);
    res = fetched_loader->p_delete(provctx, uri, params, ossl_pw_passphrase_callback_dec, &pwdata);
  }
  (void)ossl_pw_clear_passphrase_cache(&pwdata);
  OSSL_STORE_LOADER_free(fetched_loader);
  return res;
}

c_fn int OSSL_STORE_error(OSSL_STORE_CTX * ctx) {
  int ret = 1;
  if (ctx->fetched_loader != ((void *)0))
    ret = ctx->error_flag;
  if (ctx->fetched_loader == ((void *)0))
    ret = ctx->loader->error(ctx->loader_ctx);
  return ret;
}

c_fn int OSSL_STORE_eof(OSSL_STORE_CTX * ctx) {
  int ret = 0;
  if (ctx->cached_info != ((void *)0) && sk_OSSL_STORE_INFO_num(ctx->cached_info) == 0) {
    sk_OSSL_STORE_INFO_free(ctx->cached_info);
    ctx->cached_info = ((void *)0);
  }
  if (ctx->cached_info == ((void *)0)) {
    ret = 1;
    if (ctx->fetched_loader != ((void *)0))
      ret = ctx->loader->p_eof(ctx->loader_ctx);
    if (ctx->fetched_loader == ((void *)0))
      ret = ctx->loader->eof(ctx->loader_ctx);
  }
  return ret != 0;
}

c_fn static int ossl_store_close_it(OSSL_STORE_CTX * ctx) {
  int ret = 0;
  if (ctx == ((void *)0))
    return 1;
  ((void)0);
  if (ctx->fetched_loader != ((void *)0))
    ret = ctx->loader->p_close(ctx->loader_ctx);
  if (ctx->fetched_loader == ((void *)0))
    ret = ctx->loader->closefn(ctx->loader_ctx);
  sk_OSSL_STORE_INFO_pop_free(ctx->cached_info, OSSL_STORE_INFO_free);
  OSSL_STORE_LOADER_free(ctx->fetched_loader);
  CRYPTO_free(ctx->properties, "crypto/store/store_lib.c", 595);
  ossl_pw_clear_passphrase_data(&ctx->pwdata);
  return ret;
}

c_fn int OSSL_STORE_close(OSSL_STORE_CTX * ctx) {
  int ret = ossl_store_close_it(ctx);
  CRYPTO_free(ctx, "crypto/store/store_lib.c", 604);
  return ret;
}

c_fn OSSL_STORE_INFO * OSSL_STORE_INFO_new(int type, void * data) {
  OSSL_STORE_INFO * info = CRYPTO_zalloc((sizeof((*info))), "crypto/store/store_lib.c", 617);
  if (info == ((void *)0))
    return ((void *)0);
  info->type = type;
  info->_.data = data;
  return info;
}

c_fn OSSL_STORE_INFO * OSSL_STORE_INFO_new_NAME(char * name) {
  OSSL_STORE_INFO * info = OSSL_STORE_INFO_new(1, ((void *)0));
  if (info == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/store/store_lib.c", 632, __func__), ERR_set_error)((44), ((44 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  info->_.name.name = name;
  info->_.name.desc = ((void *)0);
  return info;
}

c_fn int OSSL_STORE_INFO_set0_NAME_description(OSSL_STORE_INFO * info, char * desc) {
  if (info->type != 1) {
    (ERR_new(), ERR_set_debug("crypto/store/store_lib.c", 645, __func__), ERR_set_error)((44), ((262 | (2 << 18L))), ((void *)0));
    return 0;
  }
  if (info->_.name.desc != desc)
    CRYPTO_free(info->_.name.desc, "crypto/store/store_lib.c", 650);
  info->_.name.desc = desc;
  return 1;
}

c_fn OSSL_STORE_INFO * OSSL_STORE_INFO_new_PARAMS(EVP_PKEY * params) {
  OSSL_STORE_INFO * info = OSSL_STORE_INFO_new(2, params);
  if (info == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/store/store_lib.c", 660, __func__), ERR_set_error)((44), ((44 | (2 << 18L))), ((void *)0));
  return info;
}

c_fn OSSL_STORE_INFO * OSSL_STORE_INFO_new_PUBKEY(EVP_PKEY * pkey) {
  OSSL_STORE_INFO * info = OSSL_STORE_INFO_new(3, pkey);
  if (info == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/store/store_lib.c", 669, __func__), ERR_set_error)((44), ((44 | (2 << 18L))), ((void *)0));
  return info;
}

c_fn OSSL_STORE_INFO * OSSL_STORE_INFO_new_PKEY(EVP_PKEY * pkey) {
  OSSL_STORE_INFO * info = OSSL_STORE_INFO_new(4, pkey);
  if (info == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/store/store_lib.c", 678, __func__), ERR_set_error)((44), ((44 | (2 << 18L))), ((void *)0));
  return info;
}

c_fn OSSL_STORE_INFO * OSSL_STORE_INFO_new_CERT(X509 * x509) {
  OSSL_STORE_INFO * info = OSSL_STORE_INFO_new(5, x509);
  if (info == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/store/store_lib.c", 687, __func__), ERR_set_error)((44), ((44 | (2 << 18L))), ((void *)0));
  return info;
}

c_fn OSSL_STORE_INFO * OSSL_STORE_INFO_new_CRL(X509_CRL * crl) {
  OSSL_STORE_INFO * info = OSSL_STORE_INFO_new(6, crl);
  if (info == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/store/store_lib.c", 696, __func__), ERR_set_error)((44), ((44 | (2 << 18L))), ((void *)0));
  return info;
}

c_fn OSSL_STORE_INFO * OSSL_STORE_INFO_new_SKEY(EVP_SKEY * skey) {
  OSSL_STORE_INFO * info = OSSL_STORE_INFO_new(7, skey);
  if (info == ((void *)0))
    (ERR_new(), ERR_set_debug("crypto/store/store_lib.c", 705, __func__), ERR_set_error)((44), ((44 | (2 << 18L))), ((void *)0));
  return info;
}

c_fn int OSSL_STORE_INFO_get_type(const OSSL_STORE_INFO * info) {
  return info->type;
}

c_fn void * OSSL_STORE_INFO_get0_data(int type, const OSSL_STORE_INFO * info) {
  if (info->type == type)
    return info->_.data;
  return ((void *)0);
}

c_fn const char * OSSL_STORE_INFO_get0_NAME(const OSSL_STORE_INFO * info) {
  if (info->type == 1)
    return info->_.name.name;
  return ((void *)0);
}

c_fn char * OSSL_STORE_INFO_get1_NAME(const OSSL_STORE_INFO * info) {
  if (info->type == 1)
    return CRYPTO_strdup(info->_.name.name, "crypto/store/store_lib.c", 734);
  (ERR_new(), ERR_set_debug("crypto/store/store_lib.c", 735, __func__), ERR_set_error)((44), (103), ((void *)0));
  return ((void *)0);
}

c_fn const char * OSSL_STORE_INFO_get0_NAME_description(const OSSL_STORE_INFO * info) {
  if (info->type == 1)
    return info->_.name.desc;
  return ((void *)0);
}

c_fn char * OSSL_STORE_INFO_get1_NAME_description(const OSSL_STORE_INFO * info) {
  if (info->type == 1)
    return CRYPTO_strdup(info->_.name.desc ? info->_.name.desc : "", "crypto/store/store_lib.c", 749);
  (ERR_new(), ERR_set_debug("crypto/store/store_lib.c", 750, __func__), ERR_set_error)((44), (103), ((void *)0));
  return ((void *)0);
}

c_fn EVP_PKEY * OSSL_STORE_INFO_get0_PARAMS(const OSSL_STORE_INFO * info) {
  if (info->type == 2)
    return info->_.params;
  return ((void *)0);
}

c_fn EVP_PKEY * OSSL_STORE_INFO_get1_PARAMS(const OSSL_STORE_INFO * info) {
  if (info->type == 2) {
    if (!EVP_PKEY_up_ref(info->_.params))
      return ((void *)0);
    return info->_.params;
  }
  (ERR_new(), ERR_set_debug("crypto/store/store_lib.c", 768, __func__), ERR_set_error)((44), (104), ((void *)0));
  return ((void *)0);
}

c_fn EVP_PKEY * OSSL_STORE_INFO_get0_PUBKEY(const OSSL_STORE_INFO * info) {
  if (info->type == 3)
    return info->_.pubkey;
  return ((void *)0);
}

c_fn EVP_PKEY * OSSL_STORE_INFO_get1_PUBKEY(const OSSL_STORE_INFO * info) {
  if (info->type == 3) {
    if (!EVP_PKEY_up_ref(info->_.pubkey))
      return ((void *)0);
    return info->_.pubkey;
  }
  (ERR_new(), ERR_set_debug("crypto/store/store_lib.c", 786, __func__), ERR_set_error)((44), (122), ((void *)0));
  return ((void *)0);
}

c_fn EVP_PKEY * OSSL_STORE_INFO_get0_PKEY(const OSSL_STORE_INFO * info) {
  if (info->type == 4)
    return info->_.pkey;
  return ((void *)0);
}

c_fn EVP_PKEY * OSSL_STORE_INFO_get1_PKEY(const OSSL_STORE_INFO * info) {
  if (info->type == 4) {
    if (!EVP_PKEY_up_ref(info->_.pkey))
      return ((void *)0);
    return info->_.pkey;
  }
  (ERR_new(), ERR_set_debug("crypto/store/store_lib.c", 804, __func__), ERR_set_error)((44), (102), ((void *)0));
  return ((void *)0);
}

c_fn X509 * OSSL_STORE_INFO_get0_CERT(const OSSL_STORE_INFO * info) {
  if (info->type == 5)
    return info->_.x509;
  return ((void *)0);
}

c_fn X509 * OSSL_STORE_INFO_get1_CERT(const OSSL_STORE_INFO * info) {
  if (info->type == 5) {
    if (!X509_up_ref(info->_.x509))
      return ((void *)0);
    return info->_.x509;
  }
  (ERR_new(), ERR_set_debug("crypto/store/store_lib.c", 822, __func__), ERR_set_error)((44), (100), ((void *)0));
  return ((void *)0);
}

c_fn X509_CRL * OSSL_STORE_INFO_get0_CRL(const OSSL_STORE_INFO * info) {
  if (info->type == 6)
    return info->_.crl;
  return ((void *)0);
}

c_fn X509_CRL * OSSL_STORE_INFO_get1_CRL(const OSSL_STORE_INFO * info) {
  if (info->type == 6) {
    if (!X509_CRL_up_ref(info->_.crl))
      return ((void *)0);
    return info->_.crl;
  }
  (ERR_new(), ERR_set_debug("crypto/store/store_lib.c", 840, __func__), ERR_set_error)((44), (101), ((void *)0));
  return ((void *)0);
}

c_fn EVP_SKEY * OSSL_STORE_INFO_get0_SKEY(const OSSL_STORE_INFO * info) {
  if (info->type == 7)
    return info->_.skey;
  return ((void *)0);
}

c_fn EVP_SKEY * OSSL_STORE_INFO_get1_SKEY(const OSSL_STORE_INFO * info) {
  if (info->type == 7) {
    if (!EVP_SKEY_up_ref(info->_.skey))
      return ((void *)0);
    return info->_.skey;
  }
  (ERR_new(), ERR_set_debug("crypto/store/store_lib.c", 858, __func__), ERR_set_error)((44), (124), ((void *)0));
  return ((void *)0);
}

c_fn void OSSL_STORE_INFO_free(OSSL_STORE_INFO * info) {
  if (info != ((void *)0)) {
    switch (info->type) {
    case 1:
      CRYPTO_free(info->_.name.name, "crypto/store/store_lib.c", 870);
    CRYPTO_free(info->_.name.desc, "crypto/store/store_lib.c", 871);
    break;
    case 2:
      EVP_PKEY_free(info->_.params);
    break;
    case 3:
      EVP_PKEY_free(info->_.pubkey);
    break;
    case 4:
      EVP_PKEY_free(info->_.pkey);
    break;
    case 5:
      X509_free(info->_.x509);
    break;
    case 6:
      X509_CRL_free(info->_.crl);
    break;
    case 7:
      EVP_SKEY_free(info->_.skey);
    break;
    }
    CRYPTO_free(info, "crypto/store/store_lib.c", 892);
  }
}

c_fn int OSSL_STORE_supports_search(OSSL_STORE_CTX * ctx, int search_type) {
  int ret = 0;
  if (ctx->fetched_loader != ((void *)0)) {
    void * provctx = ossl_provider_ctx(OSSL_STORE_LOADER_get0_provider(ctx->fetched_loader));
    const OSSL_PARAM * params;
    const OSSL_PARAM * p_subject = ((void *)0);
    const OSSL_PARAM * p_issuer = ((void *)0);
    const OSSL_PARAM * p_serial = ((void *)0);
    const OSSL_PARAM * p_fingerprint = ((void *)0);
    const OSSL_PARAM * p_alias = ((void *)0);
    if (ctx->fetched_loader->p_settable_ctx_params == ((void *)0))
      return 0;
    params = ctx->fetched_loader->p_settable_ctx_params(provctx);
    p_subject = OSSL_PARAM_locate_const(params, "subject");
    p_issuer = OSSL_PARAM_locate_const(params, "name");
    p_serial = OSSL_PARAM_locate_const(params, "serial");
    p_fingerprint = OSSL_PARAM_locate_const(params, "fingerprint");
    p_alias = OSSL_PARAM_locate_const(params, "alias");
    switch (search_type) {
    case 1:
      ret = (p_subject != ((void *)0));
    break;
    case 2:
      ret = (p_issuer != ((void *)0) && p_serial != ((void *)0));
    break;
    case 3:
      ret = (p_fingerprint != ((void *)0));
    break;
    case 4:
      ret = (p_alias != ((void *)0));
    break;
    }
  }
  if (ctx->fetched_loader == ((void *)0)) {
    OSSL_STORE_SEARCH tmp_search;
    if (ctx->loader->find == ((void *)0))
      return 0;
    tmp_search.search_type = search_type;
    ret = ctx->loader->find(((void *)0), &tmp_search);
  }
  return ret;
}

c_fn OSSL_STORE_SEARCH * OSSL_STORE_SEARCH_by_name(const X509_NAME * name) {
  OSSL_STORE_SEARCH * search = CRYPTO_zalloc((sizeof((*search))), "crypto/store/store_lib.c", 950);
  if (search == ((void *)0))
    return ((void *)0);
  search->search_type = 1;
  search->name = name;
  return search;
}

c_fn OSSL_STORE_SEARCH * OSSL_STORE_SEARCH_by_issuer_serial(const X509_NAME * name, const ASN1_INTEGER * serial) {
  OSSL_STORE_SEARCH * search = CRYPTO_zalloc((sizeof((*search))), "crypto/store/store_lib.c", 963);
  if (search == ((void *)0))
    return ((void *)0);
  search->search_type = 2;
  search->name = name;
  search->serial = serial;
  return search;
}

c_fn OSSL_STORE_SEARCH * OSSL_STORE_SEARCH_by_key_fingerprint(const EVP_MD * digest, const unsigned char * bytes, size_t len) {
  OSSL_STORE_SEARCH * search = CRYPTO_zalloc((sizeof((*search))), "crypto/store/store_lib.c", 979);
  int md_size;
  if (search == ((void *)0))
    return ((void *)0);
  md_size = EVP_MD_get_size(digest);
  if (md_size <= 0) {
    CRYPTO_free(search, "crypto/store/store_lib.c", 987);
    return ((void *)0);
  }
  if (digest != ((void *)0) && len != (size_t)md_size) {
    (ERR_new(), ERR_set_debug("crypto/store/store_lib.c", 992, __func__), ERR_set_error)(44, 121, "%s size is %d, fingerprint size is %zu", EVP_MD_get0_name(digest), md_size, len);
    CRYPTO_free(search, "crypto/store/store_lib.c", 996);
    return ((void *)0);
  }
  search->search_type = 3;
  search->digest = digest;
  search->string = bytes;
  search->stringlength = len;
  return search;
}

c_fn OSSL_STORE_SEARCH * OSSL_STORE_SEARCH_by_alias(const char * alias) {
  OSSL_STORE_SEARCH * search = CRYPTO_zalloc((sizeof((*search))), "crypto/store/store_lib.c", 1009);
  if (search == ((void *)0))
    return ((void *)0);
  search->search_type = 4;
  search->string = (const unsigned char *)alias;
  search->stringlength = strlen(alias);
  return search;
}

c_fn void OSSL_STORE_SEARCH_free(OSSL_STORE_SEARCH * search) {
  CRYPTO_free(search, "crypto/store/store_lib.c", 1023);
}

c_fn int OSSL_STORE_SEARCH_get_type(const OSSL_STORE_SEARCH * criterion) {
  return criterion->search_type;
}

c_fn const X509_NAME * OSSL_STORE_SEARCH_get0_name(const OSSL_STORE_SEARCH * criterion) {
  return criterion->name;
}

c_fn const ASN1_INTEGER * OSSL_STORE_SEARCH_get0_serial(const OSSL_STORE_SEARCH * criterion) {
  return criterion->serial;
}

c_fn const unsigned char * OSSL_STORE_SEARCH_get0_bytes(const OSSL_STORE_SEARCH * criterion, size_t * length) {
  *length = criterion->stringlength;
  return criterion->string;
}

c_fn const char * OSSL_STORE_SEARCH_get0_string(const OSSL_STORE_SEARCH * criterion) {
  return (const char *)criterion->string;
}

c_fn const EVP_MD * OSSL_STORE_SEARCH_get0_digest(const OSSL_STORE_SEARCH * criterion) {
  return criterion->digest;
}

c_fn OSSL_STORE_CTX * OSSL_STORE_attach(BIO * bp, const char * scheme, OSSL_LIB_CTX * libctx, const char * propq, const UI_METHOD * ui_method, void * ui_data, const OSSL_PARAM * params, OSSL_STORE_post_process_info_fn post_process, void * post_process_data) {
  const OSSL_STORE_LOADER * loader = ((void *)0);
  OSSL_STORE_LOADER * fetched_loader = ((void *)0);
  OSSL_STORE_LOADER_CTX * loader_ctx = ((void *)0);
  OSSL_STORE_CTX * ctx = ((void *)0);
  if (scheme == ((void *)0))
    scheme = "file";
  ((void)0);
  ERR_set_mark();
  if ((loader = ossl_store_get0_loader_int(scheme)) != ((void *)0))
    loader_ctx = loader->attach(loader, bp, libctx, propq, ui_method, ui_data);
  if (loader == ((void *)0) && (fetched_loader = OSSL_STORE_LOADER_fetch(libctx, scheme, propq)) != ((void *)0)) {
    const OSSL_PROVIDER * provider = OSSL_STORE_LOADER_get0_provider(fetched_loader);
    void * provctx = OSSL_PROVIDER_get0_provider_ctx(provider);
    OSSL_CORE_BIO * cbio = ossl_core_bio_new_from_bio(bp);
    if (cbio == ((void *)0) || fetched_loader->p_attach == ((void *)0) || (loader_ctx = fetched_loader->p_attach(provctx, cbio)) == ((void *)0)) {
      OSSL_STORE_LOADER_free(fetched_loader);
      fetched_loader = ((void *)0);
    } else
      if (!loader_set_params(fetched_loader, loader_ctx, params, propq)) {
        (void)fetched_loader->p_close(loader_ctx);
        loader_ctx = ((void *)0);
        OSSL_STORE_LOADER_free(fetched_loader);
        fetched_loader = ((void *)0);
      }
    loader = fetched_loader;
    ossl_core_bio_free(cbio);
  }
  if (loader_ctx == ((void *)0)) {
    goto err;
  }
  if ((ctx = CRYPTO_zalloc((sizeof((*ctx))), "crypto/store/store_lib.c", 1109)) == ((void *)0)) {
    goto err;
  }
  if (ui_method != ((void *)0) && !ossl_pw_set_ui_method(&ctx->pwdata, ui_method, ui_data)) {
    goto err;
  }
  ctx->fetched_loader = fetched_loader;
  ctx->loader = loader;
  ctx->loader_ctx = loader_ctx;
  ctx->post_process = post_process;
  ctx->post_process_data = post_process_data;
  ERR_pop_to_mark();
  return ctx;
  err:
  ERR_clear_last_mark();
  if (loader_ctx != ((void *)0)) {
    OSSL_STORE_CTX tmpctx = { ((void *)0) };
    tmpctx.fetched_loader = fetched_loader;
    tmpctx.loader = loader;
    tmpctx.loader_ctx = loader_ctx;
    (void)ossl_store_close_it(&tmpctx);
    fetched_loader = ((void *)0);
  }
  OSSL_STORE_LOADER_free(fetched_loader);
  CRYPTO_free(ctx, "crypto/store/store_lib.c", 1154);
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoStore.StoreLib
