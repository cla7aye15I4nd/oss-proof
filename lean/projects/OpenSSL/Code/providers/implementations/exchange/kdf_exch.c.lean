import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsExchange.KdfExch

open C99

c_tu_begin sourceTU "providers/implementations/exchange/kdf_exch.c"


c_typedef unsigned long size_t;

c_fwd struct evp_kdf_st;

c_typedef struct evp_kdf_st EVP_KDF;

c_fwd struct evp_kdf_ctx_st;

c_typedef struct evp_kdf_ctx_st EVP_KDF_CTX;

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

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void EVP_KDF_free(EVP_KDF * kdf);

c_proto EVP_KDF * EVP_KDF_fetch(OSSL_LIB_CTX * libctx, const char * algorithm, const char * properties);

c_proto EVP_KDF_CTX * EVP_KDF_CTX_new(EVP_KDF * kdf);

c_proto void EVP_KDF_CTX_free(EVP_KDF_CTX * ctx);

c_proto EVP_KDF_CTX * EVP_KDF_CTX_dup(const EVP_KDF_CTX * src);

c_proto size_t EVP_KDF_CTX_get_kdf_size(EVP_KDF_CTX * ctx);

c_proto int EVP_KDF_derive(EVP_KDF_CTX * ctx, unsigned char * key, size_t keylen, const OSSL_PARAM * params);

c_proto int EVP_KDF_CTX_get_params(EVP_KDF_CTX * ctx, OSSL_PARAM * params);

c_proto int EVP_KDF_CTX_set_params(EVP_KDF_CTX * ctx, const OSSL_PARAM * params);

c_proto const OSSL_PARAM * EVP_KDF_gettable_ctx_params(const EVP_KDF * kdf);

c_proto const OSSL_PARAM * EVP_KDF_settable_ctx_params(const EVP_KDF * kdf);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_keyexch_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_keyexch_init_fn(void *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_keyexch_derive_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn void OSSL_FUNC_keyexch_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_keyexch_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_keyexch_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keyexch_settable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_keyexch_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_keyexch_gettable_ctx_params_fn(void *, void *);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct kdf_data_st {
  OSSL_LIB_CTX * libctx;
  CRYPTO_REF_COUNT refcnt;
};

c_typedef struct kdf_data_st KDF_DATA;

c_proto void ossl_kdf_data_free(KDF_DATA * kdfdata);

c_proto int ossl_kdf_data_up_ref(KDF_DATA * kdfdata);

c_proto int ossl_prov_is_running(void);

c_proto static void * kdf_tls1_prf_newctx(void * arg0);

c_proto static void * kdf_hkdf_newctx(void * arg0);

c_proto static void * kdf_scrypt_newctx(void * arg0);

c_proto static int kdf_init(void * arg0, void * arg1, const OSSL_PARAM * arg2);

c_proto static int kdf_derive(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto static void kdf_freectx(void * arg0);

c_proto static void * kdf_dupctx(void * arg0);

c_proto static int kdf_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static int kdf_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * kdf_tls1_prf_settable_ctx_params(void * arg0, void * arg1);

c_proto static const OSSL_PARAM * kdf_hkdf_settable_ctx_params(void * arg0, void * arg1);

c_proto static const OSSL_PARAM * kdf_scrypt_settable_ctx_params(void * arg0, void * arg1);

c_proto static const OSSL_PARAM * kdf_tls1_prf_gettable_ctx_params(void * arg0, void * arg1);

c_proto static const OSSL_PARAM * kdf_hkdf_gettable_ctx_params(void * arg0, void * arg1);

c_proto static const OSSL_PARAM * kdf_scrypt_gettable_ctx_params(void * arg0, void * arg1);

c_typedef struct {
  void * provctx;
  EVP_KDF_CTX * kdfctx;
  KDF_DATA * kdfdata;
} PROV_KDF_CTX;

c_fn static void * kdf_newctx(const char * kdfname, void * provctx) {
  PROV_KDF_CTX * kdfctx;
  EVP_KDF * kdf = ((void *)0);
  if (!ossl_prov_is_running())
    return ((void *)0);
  kdfctx = CRYPTO_zalloc((sizeof(PROV_KDF_CTX)), "providers/implementations/exchange/kdf_exch.c", 53);
  if (kdfctx == ((void *)0))
    return ((void *)0);
  kdfctx->provctx = provctx;
  kdf = EVP_KDF_fetch(ossl_prov_ctx_get0_libctx((provctx)), kdfname, ((void *)0));
  if (kdf == ((void *)0))
    goto err;
  kdfctx->kdfctx = EVP_KDF_CTX_new(kdf);
  EVP_KDF_free(kdf);
  if (kdfctx->kdfctx == ((void *)0))
    goto err;
  return kdfctx;
  err:
  CRYPTO_free(kdfctx, "providers/implementations/exchange/kdf_exch.c", 70);
  return ((void *)0);
}

c_fn static void * kdf_tls1_prf_newctx(void * provctx) {
  return kdf_newctx("TLS1-PRF", provctx);
}

c_fn static void * kdf_hkdf_newctx(void * provctx) {
  return kdf_newctx("HKDF", provctx);
}

c_fn static void * kdf_scrypt_newctx(void * provctx) {
  return kdf_newctx("SCRYPT", provctx);
}

c_fn static int kdf_init(void * vpkdfctx, void * vkdf, const OSSL_PARAM * params) {
  PROV_KDF_CTX * pkdfctx = (PROV_KDF_CTX *)vpkdfctx;
  if (!ossl_prov_is_running() || pkdfctx == ((void *)0) || vkdf == ((void *)0) || !ossl_kdf_data_up_ref(vkdf))
    return 0;
  pkdfctx->kdfdata = vkdf;
  return kdf_set_ctx_params(pkdfctx, params);
}

c_fn static int kdf_derive(void * vpkdfctx, unsigned char * secret, size_t * secretlen, size_t outlen) {
  PROV_KDF_CTX * pkdfctx = (PROV_KDF_CTX *)vpkdfctx;
  size_t kdfsize;
  int ret;
  if (!ossl_prov_is_running())
    return 0;
  kdfsize = EVP_KDF_CTX_get_kdf_size(pkdfctx->kdfctx);
  if (secret == ((void *)0)) {
    *secretlen = kdfsize;
    return 1;
  }
  if (kdfsize != (18446744073709551615UL)) {
    if (outlen < kdfsize) {
      (ERR_new(), ERR_set_debug("providers/implementations/exchange/kdf_exch.c", 117, __func__), ERR_set_error)((57), (106), ((void *)0));
      return 0;
    }
    outlen = kdfsize;
  }
  ret = EVP_KDF_derive(pkdfctx->kdfctx, secret, outlen, ((void *)0));
  if (ret <= 0)
    return 0;
  *secretlen = outlen;
  return 1;
}

c_fn static void kdf_freectx(void * vpkdfctx) {
  PROV_KDF_CTX * pkdfctx = (PROV_KDF_CTX *)vpkdfctx;
  EVP_KDF_CTX_free(pkdfctx->kdfctx);
  ossl_kdf_data_free(pkdfctx->kdfdata);
  CRYPTO_free(pkdfctx, "providers/implementations/exchange/kdf_exch.c", 138);
}

c_fn static void * kdf_dupctx(void * vpkdfctx) {
  PROV_KDF_CTX * srcctx = (PROV_KDF_CTX *)vpkdfctx;
  PROV_KDF_CTX * dstctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  dstctx = CRYPTO_zalloc((sizeof((*srcctx))), "providers/implementations/exchange/kdf_exch.c", 149);
  if (dstctx == ((void *)0))
    return ((void *)0);
  *dstctx = *srcctx;
  dstctx->kdfctx = EVP_KDF_CTX_dup(srcctx->kdfctx);
  if (dstctx->kdfctx == ((void *)0)) {
    CRYPTO_free(dstctx, "providers/implementations/exchange/kdf_exch.c", 157);
    return ((void *)0);
  }
  if (!ossl_kdf_data_up_ref(dstctx->kdfdata)) {
    EVP_KDF_CTX_free(dstctx->kdfctx);
    CRYPTO_free(dstctx, "providers/implementations/exchange/kdf_exch.c", 162);
    return ((void *)0);
  }
  return dstctx;
}

c_fn static int kdf_set_ctx_params(void * vpkdfctx, const OSSL_PARAM * params) {
  PROV_KDF_CTX * pkdfctx = (PROV_KDF_CTX *)vpkdfctx;
  return EVP_KDF_CTX_set_params(pkdfctx->kdfctx, params);
}

c_fn static int kdf_get_ctx_params(void * vpkdfctx, OSSL_PARAM * params) {
  PROV_KDF_CTX * pkdfctx = (PROV_KDF_CTX *)vpkdfctx;
  return EVP_KDF_CTX_get_params(pkdfctx->kdfctx, params);
}

c_fn static const OSSL_PARAM * kdf_settable_ctx_params(void * vpkdfctx, void * provctx, const char * kdfname) {
  EVP_KDF * kdf = EVP_KDF_fetch(ossl_prov_ctx_get0_libctx((provctx)), kdfname, ((void *)0));
  const OSSL_PARAM * params;
  if (kdf == ((void *)0))
    return ((void *)0);
  params = EVP_KDF_settable_ctx_params(kdf);
  EVP_KDF_free(kdf);
  return params;
}

c_fn static const OSSL_PARAM * kdf_tls1_prf_settable_ctx_params(void * vpkdfctx, void * provctx) {
  return kdf_settable_ctx_params(vpkdfctx, provctx, "TLS1-PRF");
}

c_fn static const OSSL_PARAM * kdf_hkdf_settable_ctx_params(void * vpkdfctx, void * provctx) {
  return kdf_settable_ctx_params(vpkdfctx, provctx, "HKDF");
}

c_fn static const OSSL_PARAM * kdf_scrypt_settable_ctx_params(void * vpkdfctx, void * provctx) {
  return kdf_settable_ctx_params(vpkdfctx, provctx, "SCRYPT");
}

c_fn static const OSSL_PARAM * kdf_gettable_ctx_params(void * vpkdfctx, void * provctx, const char * kdfname) {
  EVP_KDF * kdf = EVP_KDF_fetch(ossl_prov_ctx_get0_libctx((provctx)), kdfname, ((void *)0));
  const OSSL_PARAM * params;
  if (kdf == ((void *)0))
    return ((void *)0);
  params = EVP_KDF_gettable_ctx_params(kdf);
  EVP_KDF_free(kdf);
  return params;
}

c_fn static const OSSL_PARAM * kdf_tls1_prf_gettable_ctx_params(void * vpkdfctx, void * provctx) {
  return kdf_gettable_ctx_params(vpkdfctx, provctx, "TLS1-PRF");
}

c_fn static const OSSL_PARAM * kdf_hkdf_gettable_ctx_params(void * vpkdfctx, void * provctx) {
  return kdf_gettable_ctx_params(vpkdfctx, provctx, "HKDF");
}

c_fn static const OSSL_PARAM * kdf_scrypt_gettable_ctx_params(void * vpkdfctx, void * provctx) {
  return kdf_gettable_ctx_params(vpkdfctx, provctx, "SCRYPT");
}

c_global const OSSL_DISPATCH ossl_kdf_tls1_prf_keyexch_functions[10] = {
  { 1, (void (*)(void))kdf_tls1_prf_newctx }, { 2, (void (*)(void))kdf_init }, { 3, (void (*)(void))kdf_derive }, { 5, (void (*)(void))kdf_freectx }, { 6, (void (*)(void))kdf_dupctx }, { 7, (void (*)(void))kdf_set_ctx_params }, { 9, (void (*)(void))kdf_get_ctx_params }, { 8, (void (*)(void))kdf_tls1_prf_settable_ctx_params },
  { 10, (void (*)(void))kdf_tls1_prf_gettable_ctx_params }, { 0, ((void *)0) }
};

c_global const OSSL_DISPATCH ossl_kdf_hkdf_keyexch_functions[10] = {
  { 1, (void (*)(void))kdf_hkdf_newctx }, { 2, (void (*)(void))kdf_init }, { 3, (void (*)(void))kdf_derive }, { 5, (void (*)(void))kdf_freectx }, { 6, (void (*)(void))kdf_dupctx }, { 7, (void (*)(void))kdf_set_ctx_params }, { 9, (void (*)(void))kdf_get_ctx_params }, { 8, (void (*)(void))kdf_hkdf_settable_ctx_params },
  { 10, (void (*)(void))kdf_hkdf_gettable_ctx_params }, { 0, ((void *)0) }
};

c_global const OSSL_DISPATCH ossl_kdf_scrypt_keyexch_functions[10] = {
  { 1, (void (*)(void))kdf_scrypt_newctx }, { 2, (void (*)(void))kdf_init }, { 3, (void (*)(void))kdf_derive }, { 5, (void (*)(void))kdf_freectx }, { 6, (void (*)(void))kdf_dupctx }, { 7, (void (*)(void))kdf_set_ctx_params }, { 9, (void (*)(void))kdf_get_ctx_params }, { 8, (void (*)(void))kdf_scrypt_settable_ctx_params },
  { 10, (void (*)(void))kdf_scrypt_gettable_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsExchange.KdfExch
