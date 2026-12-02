import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsSignature.MacLegacySig

open C99

c_tu_begin sourceTU "providers/implementations/signature/mac_legacy_sig.c"


c_typedef unsigned long size_t;

c_fwd struct evp_cipher_st;

c_typedef struct evp_cipher_st EVP_CIPHER;

c_fwd struct evp_mac_st;

c_typedef struct evp_mac_st EVP_MAC;

c_fwd struct evp_mac_ctx_st;

c_typedef struct evp_mac_ctx_st EVP_MAC_CTX;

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

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_signature_newctx_fn(void *, const char *);

c_typedef_fn int OSSL_FUNC_signature_digest_sign_init_fn(void *, const char *, void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_signature_digest_sign_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_signature_digest_sign_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn void OSSL_FUNC_signature_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_signature_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_signature_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_signature_settable_ctx_params_fn(void *, void *);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto const char * EVP_CIPHER_get0_name(const EVP_CIPHER * cipher);

c_proto EVP_MAC * EVP_MAC_fetch(OSSL_LIB_CTX * libctx, const char * algorithm, const char * properties);

c_proto void EVP_MAC_free(EVP_MAC * mac);

c_proto EVP_MAC_CTX * EVP_MAC_CTX_new(EVP_MAC * mac);

c_proto void EVP_MAC_CTX_free(EVP_MAC_CTX * ctx);

c_proto EVP_MAC_CTX * EVP_MAC_CTX_dup(const EVP_MAC_CTX * src);

c_proto int EVP_MAC_CTX_set_params(EVP_MAC_CTX * ctx, const OSSL_PARAM * params);

c_proto int EVP_MAC_init(EVP_MAC_CTX * ctx, const unsigned char * key, size_t keylen, const OSSL_PARAM * params);

c_proto int EVP_MAC_update(EVP_MAC_CTX * ctx, const unsigned char * data, size_t datalen);

c_proto int EVP_MAC_final(EVP_MAC_CTX * ctx, unsigned char * out, size_t * outl, size_t outsize);

c_proto const OSSL_PARAM * EVP_MAC_settable_ctx_params(const EVP_MAC * mac);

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

c_typedef struct {
  const EVP_CIPHER * cipher;
  EVP_CIPHER * alloc_cipher;
} PROV_CIPHER;

c_proto int ossl_prov_set_macctx(EVP_MAC_CTX * macctx, const char * ciphername, const char * mdname, const char * properties, const OSSL_PARAM * param);

c_struct mac_key_st {
  OSSL_LIB_CTX * libctx;
  CRYPTO_REF_COUNT refcnt;
  unsigned char * priv_key;
  size_t priv_key_len;
  PROV_CIPHER cipher;
  char * properties;
  int cmac;
};

c_typedef struct mac_key_st MAC_KEY;

c_proto void ossl_mac_key_free(MAC_KEY * mackey);

c_proto int ossl_mac_key_up_ref(MAC_KEY * mackey);

c_proto int ossl_prov_is_running(void);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM mac_legacy_get_ctx_params_list[1] = { { ((void *)0), 0, ((void *)0), 0, 0 } };

c_proto static void * mac_hmac_newctx(void * arg0, const char * arg1);

c_proto static void * mac_siphash_newctx(void * arg0, const char * arg1);

c_proto static void * mac_poly1305_newctx(void * arg0, const char * arg1);

c_proto static void * mac_cmac_newctx(void * arg0, const char * arg1);

c_proto static int mac_digest_sign_init(void * arg0, const char * arg1, void * arg2, const OSSL_PARAM * arg3);

c_proto static int mac_digest_sign_update(void * arg0, const unsigned char * arg1, size_t arg2);

c_proto static int mac_digest_sign_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto static void mac_freectx(void * arg0);

c_proto static void * mac_dupctx(void * arg0);

c_proto static int mac_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * mac_hmac_settable_ctx_params(void * arg0, void * arg1);

c_proto static const OSSL_PARAM * mac_siphash_settable_ctx_params(void * arg0, void * arg1);

c_proto static const OSSL_PARAM * mac_poly1305_settable_ctx_params(void * arg0, void * arg1);

c_proto static const OSSL_PARAM * mac_cmac_settable_ctx_params(void * arg0, void * arg1);

c_typedef struct {
  OSSL_LIB_CTX * libctx;
  char * propq;
  MAC_KEY * key;
  EVP_MAC_CTX * macctx;
} PROV_MAC_CTX;

c_fn static void * mac_newctx(void * provctx, const char * propq, const char * macname) {
  PROV_MAC_CTX * pmacctx;
  EVP_MAC * mac = ((void *)0);
  if (!ossl_prov_is_running())
    return ((void *)0);
  pmacctx = CRYPTO_zalloc((sizeof(PROV_MAC_CTX)), "providers/implementations/signature/mac_legacy_sig.c", 66);
  if (pmacctx == ((void *)0))
    return ((void *)0);
  pmacctx->libctx = ossl_prov_ctx_get0_libctx((provctx));
  if (propq != ((void *)0) && (pmacctx->propq = CRYPTO_strdup(propq, "providers/implementations/signature/mac_legacy_sig.c", 71)) == ((void *)0))
    goto err;
  mac = EVP_MAC_fetch(pmacctx->libctx, macname, propq);
  if (mac == ((void *)0))
    goto err;
  pmacctx->macctx = EVP_MAC_CTX_new(mac);
  if (pmacctx->macctx == ((void *)0))
    goto err;
  EVP_MAC_free(mac);
  return pmacctx;
  err:
  CRYPTO_free(pmacctx->propq, "providers/implementations/signature/mac_legacy_sig.c", 91);
  CRYPTO_free(pmacctx, "providers/implementations/signature/mac_legacy_sig.c", 92);
  EVP_MAC_free(mac);
  return ((void *)0);
}

c_fn static void * mac_hmac_newctx(void * provctx, const char * propq) {
  return mac_newctx(provctx, propq, "HMAC");
}

c_fn static void * mac_siphash_newctx(void * provctx, const char * propq) {
  return mac_newctx(provctx, propq, "SIPHASH");
}

c_fn static void * mac_poly1305_newctx(void * provctx, const char * propq) {
  return mac_newctx(provctx, propq, "POLY1305");
}

c_fn static void * mac_cmac_newctx(void * provctx, const char * propq) {
  return mac_newctx(provctx, propq, "CMAC");
}

c_fn static int mac_digest_sign_init(void * vpmacctx, const char * mdname, void * vkey, const OSSL_PARAM * params) {
  PROV_MAC_CTX * pmacctx = (PROV_MAC_CTX *)vpmacctx;
  const char * ciphername = ((void *)0);
  if (!ossl_prov_is_running() || pmacctx == ((void *)0))
    return 0;
  if (pmacctx->key == ((void *)0) && vkey == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/signature/mac_legacy_sig.c", 140, __func__), ERR_set_error)((57), (114), ((void *)0));
    return 0;
  }
  if (vkey != ((void *)0)) {
    if (!ossl_mac_key_up_ref(vkey))
      return 0;
    ossl_mac_key_free(pmacctx->key);
    pmacctx->key = vkey;
  }
  if (pmacctx->key->cipher.cipher != ((void *)0))
    ciphername = EVP_CIPHER_get0_name(pmacctx->key->cipher.cipher);
  if (!ossl_prov_set_macctx(pmacctx->macctx, ciphername, mdname, pmacctx->key->properties, params))
    return 0;
  if (!EVP_MAC_init(pmacctx->macctx, pmacctx->key->priv_key, pmacctx->key->priv_key_len, ((void *)0)))
    return 0;
  return 1;
}

c_fn static int mac_digest_sign_update(void * vpmacctx, const unsigned char * data, size_t datalen) {
  PROV_MAC_CTX * pmacctx = (PROV_MAC_CTX *)vpmacctx;
  if (pmacctx == ((void *)0) || pmacctx->macctx == ((void *)0))
    return 0;
  return EVP_MAC_update(pmacctx->macctx, data, datalen);
}

c_fn static int mac_digest_sign_final(void * vpmacctx, unsigned char * mac, size_t * maclen, size_t macsize) {
  PROV_MAC_CTX * pmacctx = (PROV_MAC_CTX *)vpmacctx;
  if (!ossl_prov_is_running() || pmacctx == ((void *)0) || pmacctx->macctx == ((void *)0))
    return 0;
  return EVP_MAC_final(pmacctx->macctx, mac, maclen, macsize);
}

c_fn static void mac_freectx(void * vpmacctx) {
  PROV_MAC_CTX * ctx = (PROV_MAC_CTX *)vpmacctx;
  CRYPTO_free(ctx->propq, "providers/implementations/signature/mac_legacy_sig.c", 198);
  EVP_MAC_CTX_free(ctx->macctx);
  ossl_mac_key_free(ctx->key);
  CRYPTO_free(ctx, "providers/implementations/signature/mac_legacy_sig.c", 201);
}

c_fn static void * mac_dupctx(void * vpmacctx) {
  PROV_MAC_CTX * srcctx = (PROV_MAC_CTX *)vpmacctx;
  PROV_MAC_CTX * dstctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  dstctx = CRYPTO_zalloc((sizeof((*srcctx))), "providers/implementations/signature/mac_legacy_sig.c", 212);
  if (dstctx == ((void *)0))
    return ((void *)0);
  *dstctx = *srcctx;
  dstctx->propq = ((void *)0);
  dstctx->key = ((void *)0);
  dstctx->macctx = ((void *)0);
  if (srcctx->propq != ((void *)0) && (dstctx->propq = CRYPTO_strdup(srcctx->propq, "providers/implementations/signature/mac_legacy_sig.c", 221)) == ((void *)0))
    goto err;
  if (srcctx->key != ((void *)0) && !ossl_mac_key_up_ref(srcctx->key))
    goto err;
  dstctx->key = srcctx->key;
  if (srcctx->macctx != ((void *)0)) {
    dstctx->macctx = EVP_MAC_CTX_dup(srcctx->macctx);
    if (dstctx->macctx == ((void *)0))
      goto err;
  }
  return dstctx;
  err:
  mac_freectx(dstctx);
  return ((void *)0);
}

c_fn static int mac_set_ctx_params(void * vpmacctx, const OSSL_PARAM * params) {
  PROV_MAC_CTX * ctx = (PROV_MAC_CTX *)vpmacctx;
  return EVP_MAC_CTX_set_params(ctx->macctx, params);
}

c_fn static const OSSL_PARAM * mac_settable_ctx_params(void * ctx, void * provctx, const char * macname) {
  EVP_MAC * mac = EVP_MAC_fetch(ossl_prov_ctx_get0_libctx((provctx)), macname, ((void *)0));
  const OSSL_PARAM * params;
  if (mac == ((void *)0))
    return ((void *)0);
  params = EVP_MAC_settable_ctx_params(mac);
  EVP_MAC_free(mac);
  return params;
}

c_fn static const OSSL_PARAM * mac_gettable_ctx_params(void * vctx, void * provctx) {
  return mac_legacy_get_ctx_params_list;
}

c_fn static int mac_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  PROV_MAC_CTX * ctx = vctx;
  if (ctx == ((void *)0))
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * mac_hmac_settable_ctx_params(void * ctx, void * provctx) {
  return mac_settable_ctx_params(ctx, provctx, "HMAC");
}

c_fn static const OSSL_PARAM * mac_siphash_settable_ctx_params(void * ctx, void * provctx) {
  return mac_settable_ctx_params(ctx, provctx, "SIPHASH");
}

c_fn static const OSSL_PARAM * mac_poly1305_settable_ctx_params(void * ctx, void * provctx) {
  return mac_settable_ctx_params(ctx, provctx, "POLY1305");
}

c_fn static const OSSL_PARAM * mac_cmac_settable_ctx_params(void * ctx, void * provctx) {
  return mac_settable_ctx_params(ctx, provctx, "CMAC");
}

c_global const OSSL_DISPATCH ossl_mac_legacy_hmac_signature_functions[11] = {
  { 1, (void (*)(void))mac_hmac_newctx }, { 8, (void (*)(void))mac_digest_sign_init }, { 9, (void (*)(void))mac_digest_sign_update }, { 10, (void (*)(void))mac_digest_sign_final }, { 16, (void (*)(void))mac_freectx }, { 17, (void (*)(void))mac_dupctx }, { 20, (void (*)(void))mac_set_ctx_params }, { 21, (void (*)(void))mac_hmac_settable_ctx_params },
  { 18, (void (*)(void))mac_get_ctx_params }, { 19, (void (*)(void))mac_gettable_ctx_params }, { 0, ((void *)0) }
};

c_global const OSSL_DISPATCH ossl_mac_legacy_siphash_signature_functions[11] = {
  { 1, (void (*)(void))mac_siphash_newctx }, { 8, (void (*)(void))mac_digest_sign_init }, { 9, (void (*)(void))mac_digest_sign_update }, { 10, (void (*)(void))mac_digest_sign_final }, { 16, (void (*)(void))mac_freectx }, { 17, (void (*)(void))mac_dupctx }, { 20, (void (*)(void))mac_set_ctx_params }, { 21, (void (*)(void))mac_siphash_settable_ctx_params },
  { 18, (void (*)(void))mac_get_ctx_params }, { 19, (void (*)(void))mac_gettable_ctx_params }, { 0, ((void *)0) }
};

c_global const OSSL_DISPATCH ossl_mac_legacy_poly1305_signature_functions[11] = {
  { 1, (void (*)(void))mac_poly1305_newctx }, { 8, (void (*)(void))mac_digest_sign_init }, { 9, (void (*)(void))mac_digest_sign_update }, { 10, (void (*)(void))mac_digest_sign_final }, { 16, (void (*)(void))mac_freectx }, { 17, (void (*)(void))mac_dupctx }, { 20, (void (*)(void))mac_set_ctx_params }, { 21, (void (*)(void))mac_poly1305_settable_ctx_params },
  { 18, (void (*)(void))mac_get_ctx_params }, { 19, (void (*)(void))mac_gettable_ctx_params }, { 0, ((void *)0) }
};

c_global const OSSL_DISPATCH ossl_mac_legacy_cmac_signature_functions[11] = {
  { 1, (void (*)(void))mac_cmac_newctx }, { 8, (void (*)(void))mac_digest_sign_init }, { 9, (void (*)(void))mac_digest_sign_update }, { 10, (void (*)(void))mac_digest_sign_final }, { 16, (void (*)(void))mac_freectx }, { 17, (void (*)(void))mac_dupctx }, { 20, (void (*)(void))mac_set_ctx_params }, { 21, (void (*)(void))mac_cmac_settable_ctx_params },
  { 18, (void (*)(void))mac_get_ctx_params }, { 19, (void (*)(void))mac_gettable_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsSignature.MacLegacySig
