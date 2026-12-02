import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.Crypto.CoreAlgorithm

open C99

c_tu_begin sourceTU "crypto/core_algorithm.c"


c_typedef unsigned long size_t;

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_algorithm_st;

c_typedef struct ossl_algorithm_st OSSL_ALGORITHM;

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

c_proto char * CRYPTO_strndup(const char * str, size_t s, const char * file, int line);

c_pp "extern char * strchr(const char *, int) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern char * strchr(const char * __s, int __c);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_proto OSSL_LIB_CTX * ossl_lib_ctx_get_concrete(OSSL_LIB_CTX * ctx);

c_proto int ossl_provider_doall_activated(OSSL_LIB_CTX * arg0, int (*cb)(OSSL_PROVIDER *, void *), void * cbdata);

c_proto OSSL_LIB_CTX * ossl_provider_libctx(const OSSL_PROVIDER * prov);

c_proto const OSSL_ALGORITHM * ossl_provider_query_operation(const OSSL_PROVIDER * prov, int operation_id, int * no_cache);

c_proto void ossl_provider_unquery_operation(const OSSL_PROVIDER * prov, int operation_id, const OSSL_ALGORITHM * algs);

c_struct algorithm_data_st {
  OSSL_LIB_CTX * libctx;
  int operation_id;
  int (*pre)(OSSL_PROVIDER *, int, int, void *, int *);
  int (*reserve_store)(int, void *);
  void (*fn)(OSSL_PROVIDER *, const OSSL_ALGORITHM *, int, void *);
  int (*unreserve_store)(void *);
  int (*post)(OSSL_PROVIDER *, int, int, void *, int *);
  void * data;
};

c_fn static int algorithm_do_map(OSSL_PROVIDER * provider, const OSSL_ALGORITHM * map, int cur_operation, int no_store, void * cbdata) {
  struct algorithm_data_st * data = cbdata;
  int ret = 0;
  if (!data->reserve_store(no_store, data->data))
    return -1;
  if (data->pre == ((void *)0)) {
    ret = 1;
  } else
    if (!data->pre(provider, cur_operation, no_store, data->data, &ret)) {
      ret = -1;
      goto end;
    }
  if (ret == 0) {
    ret = 1;
    goto end;
  }
  if (map != ((void *)0)) {
    const OSSL_ALGORITHM * thismap;
    for (thismap = map; thismap->algorithm_names != ((void *)0); thismap++)
      data->fn(provider, thismap, no_store, data->data);
  }
  if (data->post == ((void *)0)) {
    ret = 1;
  } else
    if (!data->post(provider, cur_operation, no_store, data->data, &ret)) {
      ret = -1;
    }
  end:
  data->unreserve_store(data->data);
  return ret;
}

c_fn static int algorithm_do_this(OSSL_PROVIDER * provider, void * cbdata) {
  struct algorithm_data_st * data = cbdata;
  int first_operation = 1;
  int last_operation = 22;
  int cur_operation;
  int ok = 1;
  if (data->operation_id != 0)
    first_operation = last_operation = data->operation_id;
  for (cur_operation = first_operation; cur_operation <= last_operation; cur_operation++) {
    int no_store = 0;
    const OSSL_ALGORITHM * map = ((void *)0);
    int ret = 0;
    map = ossl_provider_query_operation(provider, cur_operation, &no_store);
    ret = algorithm_do_map(provider, map, cur_operation, no_store, data);
    ossl_provider_unquery_operation(provider, cur_operation, map);
    if (ret < 0)
      return 0;
    if (!ret)
      ok = 0;
  }
  return ok;
}

c_fn void ossl_algorithm_do_all(OSSL_LIB_CTX * libctx, int operation_id, OSSL_PROVIDER * provider, int (*pre)(OSSL_PROVIDER *, int, int, void *, int *), int (*reserve_store)(int, void *), void (*fn)(OSSL_PROVIDER *, const OSSL_ALGORITHM *, int, void *), int (*unreserve_store)(void *), int (*post)(OSSL_PROVIDER *, int, int, void *, int *), void * data) {
  struct algorithm_data_st cbdata = { 0 };
  cbdata.libctx = libctx;
  cbdata.operation_id = operation_id;
  cbdata.pre = pre;
  cbdata.reserve_store = reserve_store;
  cbdata.fn = fn;
  cbdata.unreserve_store = unreserve_store;
  cbdata.post = post;
  cbdata.data = data;
  if (provider == ((void *)0)) {
    ossl_provider_doall_activated(libctx, algorithm_do_this, &cbdata);
  } else {
    OSSL_LIB_CTX * libctx2 = ossl_provider_libctx(provider);
    if (!__builtin_expect(!!((ossl_lib_ctx_get_concrete(libctx) == ossl_lib_ctx_get_concrete(libctx2)) != 0), 1))
      return;
    cbdata.libctx = libctx2;
    algorithm_do_this(provider, &cbdata);
  }
}

c_fn char * ossl_algorithm_get1_first_name(const OSSL_ALGORITHM * algo) {
  const char * first_name_end = ((void *)0);
  size_t first_name_len = 0;
  char * ret;
  if (algo->algorithm_names == ((void *)0))
    return ((void *)0);
  first_name_end = strchr(algo->algorithm_names, ':');
  if (first_name_end == ((void *)0))
    first_name_len = strlen(algo->algorithm_names);
  else
    first_name_len = first_name_end - algo->algorithm_names;
  ret = CRYPTO_strndup(algo->algorithm_names, first_name_len, "crypto/core_algorithm.c", 197);
  return ret;
}

c_tu_end sourceTU

end OpenSSL.Crypto.CoreAlgorithm
