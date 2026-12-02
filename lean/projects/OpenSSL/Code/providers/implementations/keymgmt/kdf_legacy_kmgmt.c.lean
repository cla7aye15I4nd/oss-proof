import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKeymgmt.KdfLegacyKmgmt

open C99

c_tu_begin sourceTU "providers/implementations/keymgmt/kdf_legacy_kmgmt.c"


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

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_keymgmt_new_fn(void *);

c_typedef_fn void OSSL_FUNC_keymgmt_free_fn(void *);

c_typedef_fn int OSSL_FUNC_keymgmt_has_fn(const void *, int);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto int ossl_prov_is_running(void);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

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

c_struct kdf_data_st {
  OSSL_LIB_CTX * libctx;
  CRYPTO_REF_COUNT refcnt;
};

c_typedef struct kdf_data_st KDF_DATA;

c_proto KDF_DATA * ossl_kdf_data_new(void * provctx);

c_proto void ossl_kdf_data_free(KDF_DATA * kdfdata);

c_proto static void * kdf_newdata(void * arg0);

c_proto static void kdf_freedata(void * arg0);

c_proto static int kdf_has(const void * arg0, int arg1);

c_fn KDF_DATA * ossl_kdf_data_new(void * provctx) {
  KDF_DATA * kdfdata;
  if (!ossl_prov_is_running())
    return ((void *)0);
  kdfdata = CRYPTO_zalloc((sizeof((*kdfdata))), "providers/implementations/keymgmt/kdf_legacy_kmgmt.c", 36);
  if (kdfdata == ((void *)0))
    return ((void *)0);
  if (!CRYPTO_NEW_REF(&kdfdata->refcnt, 1)) {
    CRYPTO_free(kdfdata, "providers/implementations/keymgmt/kdf_legacy_kmgmt.c", 41);
    return ((void *)0);
  }
  kdfdata->libctx = ossl_prov_ctx_get0_libctx((provctx));
  return kdfdata;
}

c_fn void ossl_kdf_data_free(KDF_DATA * kdfdata) {
  int ref = 0;
  if (kdfdata == ((void *)0))
    return;
  CRYPTO_DOWN_REF(&kdfdata->refcnt, &ref);
  if (ref > 0)
    return;
  CRYPTO_FREE_REF(&kdfdata->refcnt);
  CRYPTO_free(kdfdata, "providers/implementations/keymgmt/kdf_legacy_kmgmt.c", 61);
}

c_fn int ossl_kdf_data_up_ref(KDF_DATA * kdfdata) {
  int ref = 0;
  if (!ossl_prov_is_running())
    return 0;
  return CRYPTO_UP_REF(&kdfdata->refcnt, &ref);
}

c_fn static void * kdf_newdata(void * provctx) {
  return ossl_kdf_data_new(provctx);
}

c_fn static void kdf_freedata(void * kdfdata) {
  ossl_kdf_data_free(kdfdata);
}

c_fn static int kdf_has(const void * keydata, int selection) {
  return 1;
}

c_global const OSSL_DISPATCH ossl_kdf_keymgmt_functions[4] = { { 1, (void (*)(void))kdf_newdata }, { 10, (void (*)(void))kdf_freedata }, { 21, (void (*)(void))kdf_has }, { 0, ((void *)0) } };

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKeymgmt.KdfLegacyKmgmt
