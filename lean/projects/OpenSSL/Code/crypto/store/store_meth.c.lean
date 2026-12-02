import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoStore.StoreMeth

open C99

c_tu_begin sourceTU "crypto/store/store_meth.c"

c_include "stdarg.h"


c_typedef unsigned long size_t;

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

c_fwd struct ossl_store_info_st;

c_typedef struct ossl_store_info_st OSSL_STORE_INFO;

c_fwd struct ossl_store_search_st;

c_typedef struct ossl_store_search_st OSSL_STORE_SEARCH;

c_fwd struct ossl_store_loader_st;

c_typedef struct ossl_store_loader_st OSSL_STORE_LOADER;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_algorithm_st;

c_typedef struct ossl_algorithm_st OSSL_ALGORITHM;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_fwd struct ossl_core_bio_st;

c_typedef struct ossl_core_bio_st OSSL_CORE_BIO;

c_struct ossl_dispatch_st {
  int function_id;
  void (*function)(void);
};

c_struct ossl_algorithm_st {
  const char * algorithm_names;
  const char * property_definition;
  const OSSL_DISPATCH * implementation;
  const char * algorithm_description;
};

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_typedef_fn int OSSL_PASSPHRASE_CALLBACK(char *, size_t, size_t *, const OSSL_PARAM *, void *);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef_fn void * OSSL_FUNC_store_open_fn(void *, const char *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_store_open_fn * OSSL_FUNC_store_open(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_store_open_fn *)opf->function;
}

c_typedef_fn void * OSSL_FUNC_store_attach_fn(void *, OSSL_CORE_BIO *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_store_attach_fn * OSSL_FUNC_store_attach(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_store_attach_fn *)opf->function;
}

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_store_settable_ctx_params_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_store_settable_ctx_params_fn * OSSL_FUNC_store_settable_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_store_settable_ctx_params_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_store_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_store_set_ctx_params_fn * OSSL_FUNC_store_set_ctx_params(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_store_set_ctx_params_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_store_load_fn(void *, OSSL_CALLBACK *, void *, OSSL_PASSPHRASE_CALLBACK *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_store_load_fn * OSSL_FUNC_store_load(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_store_load_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_store_eof_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_store_eof_fn * OSSL_FUNC_store_eof(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_store_eof_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_store_close_fn(void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_store_close_fn * OSSL_FUNC_store_close(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_store_close_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_store_export_object_fn(void *, const void *, size_t, OSSL_CALLBACK *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_store_export_object_fn * OSSL_FUNC_store_export_object(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_store_export_object_fn *)opf->function;
}

c_typedef_fn int OSSL_FUNC_store_delete_fn(void *, const char *, const OSSL_PARAM *, OSSL_PASSPHRASE_CALLBACK *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_store_delete_fn * OSSL_FUNC_store_delete(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_store_delete_fn *)opf->function;
}

c_typedef_fn void * OSSL_FUNC_store_open_ex_fn(void *, const char *, const OSSL_PARAM *, OSSL_PASSPHRASE_CALLBACK *, void *);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_store_open_ex_fn * OSSL_FUNC_store_open_ex(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_store_open_ex_fn *)opf->function;
}

c_proto int OSSL_STORE_LOADER_up_ref(OSSL_STORE_LOADER * loader);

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

c_struct ossl_method_construct_method_st {
  void * (*get_tmp_store)(void *);
  int (*lock_store)(void *, void *);
  int (*unlock_store)(void *, void *);
  void * (*get)(void *, const OSSL_PROVIDER * *, void *);
  int (*put)(void *, void *, const OSSL_PROVIDER *, const char *, const char *, void *);
  void * (*construct)(const OSSL_ALGORITHM *, OSSL_PROVIDER *, void *, int);
  void (*destruct)(void *, void *);
};

c_typedef struct ossl_method_construct_method_st OSSL_METHOD_CONSTRUCT_METHOD;

c_proto void * ossl_method_construct(OSSL_LIB_CTX * ctx, int operation_id, OSSL_PROVIDER * * provider_rw, int force_cache, OSSL_METHOD_CONSTRUCT_METHOD * mcm, void * mcm_data);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto void * ossl_lib_ctx_get_data(OSSL_LIB_CTX * arg0, int arg1);

c_proto const char * ossl_lib_ctx_get_descriptor(OSSL_LIB_CTX * libctx);

c_fwd struct ossl_namemap_st;

c_typedef struct ossl_namemap_st OSSL_NAMEMAP;

c_proto OSSL_NAMEMAP * ossl_namemap_stored(OSSL_LIB_CTX * libctx);

c_proto int ossl_namemap_add_name(OSSL_NAMEMAP * namemap, int number, const char * name);

c_proto int ossl_namemap_name2num(const OSSL_NAMEMAP * namemap, const char * name);

c_proto const char * ossl_namemap_num2name(const OSSL_NAMEMAP * namemap, int number, int idx);

c_proto int ossl_namemap_doall_names(const OSSL_NAMEMAP * namemap, int number, void (*fn)(const char *, void *), void * data);

c_fwd struct ossl_method_store_st;

c_typedef struct ossl_method_store_st OSSL_METHOD_STORE;

c_proto OSSL_METHOD_STORE * ossl_method_store_new(OSSL_LIB_CTX * ctx);

c_proto void ossl_method_store_free(OSSL_METHOD_STORE * store);

c_proto int ossl_method_lock_store(OSSL_METHOD_STORE * store);

c_proto int ossl_method_unlock_store(OSSL_METHOD_STORE * store);

c_proto int ossl_method_store_add(OSSL_METHOD_STORE * store, const OSSL_PROVIDER * prov, int nid, const char * properties, void * method, int (*method_up_ref)(void *), void (*method_destruct)(void *));

c_proto void ossl_method_store_do_all(OSSL_METHOD_STORE * store, void (*fn)(int, void *, void *), void * fnarg);

c_proto int ossl_method_store_fetch(OSSL_METHOD_STORE * store, int nid, const char * prop_query, const OSSL_PROVIDER * * prov, void * * method);

c_proto int ossl_method_store_remove_all_provided(OSSL_METHOD_STORE * store, const OSSL_PROVIDER * prov);

c_proto int ossl_method_store_cache_get(OSSL_METHOD_STORE * store, OSSL_PROVIDER * prov, int nid, const char * prop_query, void * * result);

c_proto int ossl_method_store_cache_set(OSSL_METHOD_STORE * store, OSSL_PROVIDER * prov, int nid, const char * prop_query, void * result, int (*method_up_ref)(void *), void (*method_destruct)(void *));

c_proto int ossl_method_store_cache_flush_all(OSSL_METHOD_STORE * store);

c_proto int ossl_provider_up_ref(OSSL_PROVIDER * prov);

c_proto void ossl_provider_free(OSSL_PROVIDER * prov);

c_proto OSSL_LIB_CTX * ossl_provider_libctx(const OSSL_PROVIDER * prov);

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

c_fn static int up_ref_loader(void * method) {
  OSSL_STORE_LOADER * loader = (OSSL_STORE_LOADER *)method;
  int ref = 0;
  if (loader->prov != ((void *)0))
    return CRYPTO_UP_REF(&loader->refcnt, &ref);
  return 1;
}

c_fn static void free_loader(void * method) {
  OSSL_STORE_LOADER * loader = (OSSL_STORE_LOADER *)method;
  if (loader != ((void *)0) && loader->prov != ((void *)0)) {
    int i;
    CRYPTO_DOWN_REF(&loader->refcnt, &i);
    if (i > 0)
      return;
    ossl_provider_free(loader->prov);
    CRYPTO_FREE_REF(&loader->refcnt);
  }
  CRYPTO_free(loader, "crypto/store/store_meth.c", 42);
}

c_fn int OSSL_STORE_LOADER_up_ref(OSSL_STORE_LOADER * loader) {
  if (loader->no_store != 0)
    return up_ref_loader(loader);
  return 1;
}

c_fn void OSSL_STORE_LOADER_free(OSSL_STORE_LOADER * loader) {
  if (loader != ((void *)0) && (loader->no_store != 0 || loader->prov == ((void *)0)))
    free_loader(loader);
}

c_fn static OSSL_STORE_LOADER * new_loader(OSSL_PROVIDER * prov) {
  OSSL_STORE_LOADER * loader;
  if ((loader = CRYPTO_zalloc((sizeof((*loader))), "crypto/store/store_meth.c", 75)) == ((void *)0) || !CRYPTO_NEW_REF(&loader->refcnt, 1) || !ossl_provider_up_ref(prov)) {
    if (loader != ((void *)0))
      CRYPTO_FREE_REF(&loader->refcnt);
    CRYPTO_free(loader, "crypto/store/store_meth.c", 80);
    return ((void *)0);
  }
  loader->prov = prov;
  return loader;
}

c_struct loader_data_st {
  OSSL_LIB_CTX * libctx;
  int scheme_id;
  const char * scheme;
  const char * propquery;
  OSSL_METHOD_STORE * tmp_store;
  unsigned int flag_construct_error_occurred : 1;
};

c_fn static void * get_tmp_loader_store(void * data) {
  struct loader_data_st * methdata = data;
  if (methdata->tmp_store == ((void *)0))
    methdata->tmp_store = ossl_method_store_new(methdata->libctx);
  return methdata->tmp_store;
}

c_fn static void dealloc_tmp_loader_store(void * store) {
  if (store != ((void *)0))
    ossl_method_store_free(store);
}

c_fn static OSSL_METHOD_STORE * get_loader_store(OSSL_LIB_CTX * libctx) {
  return ossl_lib_ctx_get_data(libctx, 15);
}

c_fn static int reserve_loader_store(void * store, void * data) {
  struct loader_data_st * methdata = data;
  if (store == ((void *)0) && (store = get_loader_store(methdata->libctx)) == ((void *)0))
    return 0;
  return ossl_method_lock_store(store);
}

c_fn static int unreserve_loader_store(void * store, void * data) {
  struct loader_data_st * methdata = data;
  if (store == ((void *)0) && (store = get_loader_store(methdata->libctx)) == ((void *)0))
    return 0;
  return ossl_method_unlock_store(store);
}

c_fn static void * get_loader_from_store(void * store, const OSSL_PROVIDER * * prov, void * data) {
  struct loader_data_st * methdata = data;
  void * method = ((void *)0);
  int id;
  if ((id = methdata->scheme_id) == 0) {
    OSSL_NAMEMAP * namemap = ossl_namemap_stored(methdata->libctx);
    id = ossl_namemap_name2num(namemap, methdata->scheme);
  }
  if (store == ((void *)0) && (store = get_loader_store(methdata->libctx)) == ((void *)0))
    return ((void *)0);
  if (!ossl_method_store_fetch(store, id, methdata->propquery, prov, &method))
    return ((void *)0);
  return method;
}

c_fn static int put_loader_in_store(void * store, void * method, const OSSL_PROVIDER * prov, const char * scheme, const char * propdef, void * data) {
  struct loader_data_st * methdata = data;
  OSSL_NAMEMAP * namemap;
  int id;
  if ((namemap = ossl_namemap_stored(methdata->libctx)) == ((void *)0) || (id = ossl_namemap_name2num(namemap, scheme)) == 0)
    return 0;
  if (store == ((void *)0) && (store = get_loader_store(methdata->libctx)) == ((void *)0))
    return 0;
  return ossl_method_store_add(store, prov, id, propdef, method, up_ref_loader, free_loader);
}

c_fn static void * loader_from_algorithm(int scheme_id, const OSSL_ALGORITHM * algodef, OSSL_PROVIDER * prov, int no_store) {
  OSSL_STORE_LOADER * loader = ((void *)0);
  const OSSL_DISPATCH * fns = algodef->implementation;
  if ((loader = new_loader(prov)) == ((void *)0))
    return ((void *)0);
  loader->scheme_id = scheme_id;
  loader->propdef = algodef->property_definition;
  loader->description = algodef->algorithm_description;
  loader->no_store = no_store;
  for (; fns->function_id != 0; fns++) {
    switch (fns->function_id) {
    case 1:
      if (loader->p_open == ((void *)0))
        loader->p_open = OSSL_FUNC_store_open(fns);
    break;
    case 2:
      if (loader->p_attach == ((void *)0))
        loader->p_attach = OSSL_FUNC_store_attach(fns);
    break;
    case 3:
      if (loader->p_settable_ctx_params == ((void *)0))
        loader->p_settable_ctx_params = OSSL_FUNC_store_settable_ctx_params(fns);
    break;
    case 4:
      if (loader->p_set_ctx_params == ((void *)0))
        loader->p_set_ctx_params = OSSL_FUNC_store_set_ctx_params(fns);
    break;
    case 5:
      if (loader->p_load == ((void *)0))
        loader->p_load = OSSL_FUNC_store_load(fns);
    break;
    case 6:
      if (loader->p_eof == ((void *)0))
        loader->p_eof = OSSL_FUNC_store_eof(fns);
    break;
    case 7:
      if (loader->p_close == ((void *)0))
        loader->p_close = OSSL_FUNC_store_close(fns);
    break;
    case 8:
      if (loader->p_export_object == ((void *)0))
        loader->p_export_object = OSSL_FUNC_store_export_object(fns);
    break;
    case 9:
      if (loader->p_delete == ((void *)0))
        loader->p_delete = OSSL_FUNC_store_delete(fns);
    break;
    case 10:
      if (loader->p_open_ex == ((void *)0))
        loader->p_open_ex = OSSL_FUNC_store_open_ex(fns);
    break;
    }
  }
  if ((loader->p_open == ((void *)0) && loader->p_attach == ((void *)0)) || loader->p_load == ((void *)0) || loader->p_eof == ((void *)0) || loader->p_close == ((void *)0)) {
    free_loader(loader);
    (ERR_new(), ERR_set_debug("crypto/store/store_meth.c", 257, __func__), ERR_set_error)((44), (116), ((void *)0));
    return ((void *)0);
  }
  return loader;
}

c_fn static void * construct_loader(const OSSL_ALGORITHM * algodef, OSSL_PROVIDER * prov, void * data, int no_store) {
  struct loader_data_st * methdata = data;
  OSSL_LIB_CTX * libctx = ossl_provider_libctx(prov);
  OSSL_NAMEMAP * namemap = ossl_namemap_stored(libctx);
  const char * scheme = algodef->algorithm_names;
  int id = ossl_namemap_add_name(namemap, 0, scheme);
  void * method = ((void *)0);
  if (id != 0)
    method = loader_from_algorithm(id, algodef, prov, no_store);
  if (method == ((void *)0))
    methdata->flag_construct_error_occurred = 1;
  return method;
}

c_fn static void destruct_loader(void * method, void * data) {
  free_loader(method);
}

c_fn static OSSL_STORE_LOADER * inner_loader_fetch(struct loader_data_st * methdata, const char * scheme, const char * properties) {
  OSSL_METHOD_STORE * store = get_loader_store(methdata->libctx);
  OSSL_NAMEMAP * namemap = ossl_namemap_stored(methdata->libctx);
  const char *const propq = properties != ((void *)0) ? properties : "";
  void * method = ((void *)0);
  int unsupported;
  int id;
  if (store == ((void *)0) || namemap == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/store/store_meth.c", 316, __func__), ERR_set_error)((44), ((262 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  id = ossl_namemap_name2num(namemap, scheme);
  unsupported = id == 0;
  if (id == 0 || !ossl_method_store_cache_get(store, ((void *)0), id, propq, &method)) {
    OSSL_METHOD_CONSTRUCT_METHOD mcm = { get_tmp_loader_store, reserve_loader_store, unreserve_loader_store, get_loader_from_store, put_loader_in_store, construct_loader, destruct_loader };
    OSSL_PROVIDER * prov = ((void *)0);
    methdata->scheme_id = id;
    methdata->scheme = scheme;
    methdata->propquery = propq;
    methdata->flag_construct_error_occurred = 0;
    if ((method = ossl_method_construct(methdata->libctx, 22, &prov, 0, &mcm, methdata)) != ((void *)0)) {
      if (id == 0)
        id = ossl_namemap_name2num(namemap, scheme);
      if (id != 0 && methdata->tmp_store == ((void *)0)) {
        ossl_method_store_cache_set(store, prov, id, propq, method, up_ref_loader, free_loader);
      } else {
        OSSL_STORE_LOADER_up_ref((OSSL_STORE_LOADER *)method);
      }
    }
    unsupported = !methdata->flag_construct_error_occurred;
  }
  if ((id != 0 || scheme != ((void *)0)) && method == ((void *)0)) {
    int code = unsupported ? (268 | (2 << 18L)) : (269 | (2 << 18L));
    const char * helpful_msg = unsupported ? ("No store loader found. For standard store loaders you need at least one of the default or base providers available. Did you forget to load them? Info: ") : "";
    if (scheme == ((void *)0))
      scheme = ossl_namemap_num2name(namemap, id, 0);
    (ERR_new(), ERR_set_debug("crypto/store/store_meth.c", 389, __func__), ERR_set_error)(44, code, "%s%s, Scheme (%s : %d), Properties (%s)", helpful_msg, ossl_lib_ctx_get_descriptor(methdata->libctx), scheme == ((void *)0) ? "<null>" : scheme, id, properties == ((void *)0) ? "<null>" : properties);
  }
  return method;
}

c_fn OSSL_STORE_LOADER * OSSL_STORE_LOADER_fetch(OSSL_LIB_CTX * libctx, const char * scheme, const char * properties) {
  struct loader_data_st methdata;
  void * method;
  methdata.libctx = libctx;
  methdata.tmp_store = ((void *)0);
  method = inner_loader_fetch(&methdata, scheme, properties);
  dealloc_tmp_loader_store(methdata.tmp_store);
  return method;
}

c_fn int ossl_store_loader_store_cache_flush(OSSL_LIB_CTX * libctx) {
  OSSL_METHOD_STORE * store = get_loader_store(libctx);
  if (store != ((void *)0))
    return ossl_method_store_cache_flush_all(store);
  return 1;
}

c_fn int ossl_store_loader_store_remove_all_provided(const OSSL_PROVIDER * prov) {
  OSSL_LIB_CTX * libctx = ossl_provider_libctx(prov);
  OSSL_METHOD_STORE * store = get_loader_store(libctx);
  if (store != ((void *)0))
    return ossl_method_store_remove_all_provided(store, prov);
  return 1;
}

c_fn const OSSL_PROVIDER * OSSL_STORE_LOADER_get0_provider(const OSSL_STORE_LOADER * loader) {
  if (!__builtin_expect(!!((loader != ((void *)0)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/store/store_meth.c", 440, __func__), ERR_set_error)((44), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return loader->prov;
}

c_fn const char * OSSL_STORE_LOADER_get0_properties(const OSSL_STORE_LOADER * loader) {
  if (!__builtin_expect(!!((loader != ((void *)0)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/store/store_meth.c", 450, __func__), ERR_set_error)((44), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return loader->propdef;
}

c_fn int ossl_store_loader_get_number(const OSSL_STORE_LOADER * loader) {
  if (!__builtin_expect(!!((loader != ((void *)0)) != 0), 1)) {
    (ERR_new(), ERR_set_debug("crypto/store/store_meth.c", 460, __func__), ERR_set_error)((44), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  return loader->scheme_id;
}

c_fn const char * OSSL_STORE_LOADER_get0_description(const OSSL_STORE_LOADER * loader) {
  return loader->description;
}

c_fn int OSSL_STORE_LOADER_is_a(const OSSL_STORE_LOADER * loader, const char * name) {
  if (loader->prov != ((void *)0)) {
    OSSL_LIB_CTX * libctx = ossl_provider_libctx(loader->prov);
    OSSL_NAMEMAP * namemap = ossl_namemap_stored(libctx);
    return ossl_namemap_name2num(namemap, name) == loader->scheme_id;
  }
  return 0;
}

c_struct do_one_data_st {
  void (*user_fn)(OSSL_STORE_LOADER *, void *);
  void * user_arg;
};

c_fn static void do_one(int id, void * method, void * arg) {
  struct do_one_data_st * data = arg;
  data->user_fn(method, data->user_arg);
}

c_fn void OSSL_STORE_LOADER_do_all_provided(OSSL_LIB_CTX * libctx, void (*user_fn)(OSSL_STORE_LOADER *, void *), void * user_arg) {
  struct loader_data_st methdata;
  struct do_one_data_st data;
  methdata.libctx = libctx;
  methdata.tmp_store = ((void *)0);
  (void)inner_loader_fetch(&methdata, ((void *)0), ((void *)0));
  data.user_fn = user_fn;
  data.user_arg = user_arg;
  if (methdata.tmp_store != ((void *)0))
    ossl_method_store_do_all(methdata.tmp_store, &do_one, &data);
  ossl_method_store_do_all(get_loader_store(libctx), &do_one, &data);
  dealloc_tmp_loader_store(methdata.tmp_store);
}

c_fn int OSSL_STORE_LOADER_names_do_all(const OSSL_STORE_LOADER * loader, void (*fn)(const char *, void *), void * data) {
  if (loader == ((void *)0))
    return 0;
  if (loader->prov != ((void *)0)) {
    OSSL_LIB_CTX * libctx = ossl_provider_libctx(loader->prov);
    OSSL_NAMEMAP * namemap = ossl_namemap_stored(libctx);
    return ossl_namemap_doall_names(namemap, loader->scheme_id, fn, data);
  }
  return 1;
}

c_fn const OSSL_PARAM * OSSL_STORE_LOADER_settable_ctx_params(const OSSL_STORE_LOADER * loader) {
  if (loader != ((void *)0) && loader->p_settable_ctx_params != ((void *)0))
    return loader->p_settable_ctx_params(((void *)0));
  return ((void *)0);
}

c_tu_end sourceTU

end OpenSSL.CryptoStore.StoreMeth
