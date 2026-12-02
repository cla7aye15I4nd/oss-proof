import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersCommon.ProviderSeeding

open C99

c_tu_begin sourceTU "providers/common/provider_seeding.c"


c_typedef unsigned long size_t;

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

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn size_t OSSL_FUNC_get_entropy_fn(const OSSL_CORE_HANDLE *, unsigned char * *, int, size_t, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_get_entropy_fn * OSSL_FUNC_get_entropy(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_get_entropy_fn *)opf->function;
}

c_typedef_fn size_t OSSL_FUNC_get_user_entropy_fn(const OSSL_CORE_HANDLE *, unsigned char * *, int, size_t, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_get_user_entropy_fn * OSSL_FUNC_get_user_entropy(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_get_user_entropy_fn *)opf->function;
}

c_typedef_fn void OSSL_FUNC_cleanup_entropy_fn(const OSSL_CORE_HANDLE *, unsigned char *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_cleanup_entropy_fn * OSSL_FUNC_cleanup_entropy(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_cleanup_entropy_fn *)opf->function;
}

c_typedef_fn void OSSL_FUNC_cleanup_user_entropy_fn(const OSSL_CORE_HANDLE *, unsigned char *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_cleanup_user_entropy_fn * OSSL_FUNC_cleanup_user_entropy(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_cleanup_user_entropy_fn *)opf->function;
}

c_typedef_fn size_t OSSL_FUNC_get_nonce_fn(const OSSL_CORE_HANDLE *, unsigned char * *, size_t, size_t, const void *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_get_nonce_fn * OSSL_FUNC_get_nonce(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_get_nonce_fn *)opf->function;
}

c_typedef_fn size_t OSSL_FUNC_get_user_nonce_fn(const OSSL_CORE_HANDLE *, unsigned char * *, size_t, size_t, const void *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_get_user_nonce_fn * OSSL_FUNC_get_user_nonce(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_get_user_nonce_fn *)opf->function;
}

c_typedef_fn void OSSL_FUNC_cleanup_nonce_fn(const OSSL_CORE_HANDLE *, unsigned char *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_cleanup_nonce_fn * OSSL_FUNC_cleanup_nonce(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_cleanup_nonce_fn *)opf->function;
}

c_typedef_fn void OSSL_FUNC_cleanup_user_nonce_fn(const OSSL_CORE_HANDLE *, unsigned char *, size_t);

c_pp "__attribute__((unused))"
c_fn static inline OSSL_FUNC_cleanup_user_nonce_fn * OSSL_FUNC_cleanup_user_nonce(const OSSL_DISPATCH * opf) {
  return (OSSL_FUNC_cleanup_user_nonce_fn *)opf->function;
}

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto const OSSL_CORE_HANDLE * ossl_prov_ctx_get0_handle(PROV_CTX * ctx);

c_global static OSSL_FUNC_get_entropy_fn * c_get_entropy = ((void *)0);

c_global static OSSL_FUNC_get_user_entropy_fn * c_get_user_entropy = ((void *)0);

c_global static OSSL_FUNC_cleanup_entropy_fn * c_cleanup_entropy = ((void *)0);

c_global static OSSL_FUNC_cleanup_user_entropy_fn * c_cleanup_user_entropy = ((void *)0);

c_global static OSSL_FUNC_get_nonce_fn * c_get_nonce = ((void *)0);

c_global static OSSL_FUNC_get_user_nonce_fn * c_get_user_nonce = ((void *)0);

c_global static OSSL_FUNC_cleanup_nonce_fn * c_cleanup_nonce = ((void *)0);

c_global static OSSL_FUNC_cleanup_user_nonce_fn * c_cleanup_user_nonce = ((void *)0);

c_fn int ossl_prov_seeding_from_dispatch(const OSSL_DISPATCH * fns) {
  for (; fns->function_id != 0; fns++) {
    switch (fns->function_id) {
    case 101:
      do {
        if (c_get_entropy == ((void *)0))
          c_get_entropy = OSSL_FUNC_get_entropy(fns);
        else
          if (c_get_entropy != OSSL_FUNC_get_entropy(fns))
            return 0;
      } while (0);
    break;
    case 98:
      do {
        if (c_get_user_entropy == ((void *)0))
          c_get_user_entropy = OSSL_FUNC_get_user_entropy(fns);
        else
          if (c_get_user_entropy != OSSL_FUNC_get_user_entropy(fns))
            return 0;
      } while (0);
    break;
    case 102:
      do {
        if (c_cleanup_entropy == ((void *)0))
          c_cleanup_entropy = OSSL_FUNC_cleanup_entropy(fns);
        else
          if (c_cleanup_entropy != OSSL_FUNC_cleanup_entropy(fns))
            return 0;
      } while (0);
    break;
    case 96:
      do {
        if (c_cleanup_user_entropy == ((void *)0))
          c_cleanup_user_entropy = OSSL_FUNC_cleanup_user_entropy(fns);
        else
          if (c_cleanup_user_entropy != OSSL_FUNC_cleanup_user_entropy(fns))
            return 0;
      } while (0);
    break;
    case 103:
      do {
        if (c_get_nonce == ((void *)0))
          c_get_nonce = OSSL_FUNC_get_nonce(fns);
        else
          if (c_get_nonce != OSSL_FUNC_get_nonce(fns))
            return 0;
      } while (0);
    break;
    case 99:
      do {
        if (c_get_user_nonce == ((void *)0))
          c_get_user_nonce = OSSL_FUNC_get_user_nonce(fns);
        else
          if (c_get_user_nonce != OSSL_FUNC_get_user_nonce(fns))
            return 0;
      } while (0);
    break;
    case 104:
      do {
        if (c_cleanup_nonce == ((void *)0))
          c_cleanup_nonce = OSSL_FUNC_cleanup_nonce(fns);
        else
          if (c_cleanup_nonce != OSSL_FUNC_cleanup_nonce(fns))
            return 0;
      } while (0);
    break;
    case 97:
      do {
        if (c_cleanup_user_nonce == ((void *)0))
          c_cleanup_user_nonce = OSSL_FUNC_cleanup_user_nonce(fns);
        else
          if (c_cleanup_user_nonce != OSSL_FUNC_cleanup_user_nonce(fns))
            return 0;
      } while (0);
    break;
    }
  }
  return 1;
}

c_fn size_t ossl_prov_get_entropy(PROV_CTX * prov_ctx, unsigned char * * pout, int entropy, size_t min_len, size_t max_len) {
  const OSSL_CORE_HANDLE * handle = ossl_prov_ctx_get0_handle(prov_ctx);
  if (c_get_user_entropy != ((void *)0))
    return c_get_user_entropy(handle, pout, entropy, min_len, max_len);
  if (c_get_entropy != ((void *)0))
    return c_get_entropy(handle, pout, entropy, min_len, max_len);
  return 0;
}

c_fn void ossl_prov_cleanup_entropy(PROV_CTX * prov_ctx, unsigned char * buf, size_t len) {
  const OSSL_CORE_HANDLE * handle = ossl_prov_ctx_get0_handle(prov_ctx);
  if (c_cleanup_user_entropy != ((void *)0))
    c_cleanup_user_entropy(handle, buf, len);
  else
    if (c_cleanup_entropy != ((void *)0))
      c_cleanup_entropy(handle, buf, len);
}

c_fn size_t ossl_prov_get_nonce(PROV_CTX * prov_ctx, unsigned char * * pout, size_t min_len, size_t max_len, const void * salt, size_t salt_len) {
  const OSSL_CORE_HANDLE * handle = ossl_prov_ctx_get0_handle(prov_ctx);
  if (c_get_user_nonce != ((void *)0))
    return c_get_user_nonce(handle, pout, min_len, max_len, salt, salt_len);
  if (c_get_nonce != ((void *)0))
    return c_get_nonce(handle, pout, min_len, max_len, salt, salt_len);
  return 0;
}

c_fn void ossl_prov_cleanup_nonce(PROV_CTX * prov_ctx, unsigned char * buf, size_t len) {
  const OSSL_CORE_HANDLE * handle = ossl_prov_ctx_get0_handle(prov_ctx);
  if (c_cleanup_user_nonce != ((void *)0))
    c_cleanup_user_nonce(handle, buf, len);
  else
    if (c_cleanup_nonce != ((void *)0))
      c_cleanup_nonce(handle, buf, len);
}

c_tu_end sourceTU

end OpenSSL.ProvidersCommon.ProviderSeeding
