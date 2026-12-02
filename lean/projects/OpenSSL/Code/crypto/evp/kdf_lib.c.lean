import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.CryptoEvp.KdfLib

open C99

c_tu_begin sourceTU "crypto/evp/kdf_lib.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_fwd struct ossl_provider_st;

c_typedef struct ossl_provider_st OSSL_PROVIDER;

c_fwd struct evp_skey_st;

c_typedef struct evp_skey_st EVP_SKEY;

c_fwd struct evp_kdf_st;

c_typedef struct evp_kdf_st EVP_KDF;

c_fwd struct evp_kdf_ctx_st;

c_typedef struct evp_kdf_ctx_st EVP_KDF_CTX;

c_fwd struct evp_skeymgmt_st;

c_typedef struct evp_skeymgmt_st EVP_SKEYMGMT;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

c_struct ossl_param_st {
  const char * key;
  unsigned int data_type;
  void * data;
  size_t data_size;
  size_t return_size;
};

c_typedef_fn int OSSL_CALLBACK(const OSSL_PARAM *, void *);

c_typedef void CRYPTO_RWLOCK;

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto const OSSL_PARAM * OSSL_PARAM_locate_const(const OSSL_PARAM * p, const char * key);

c_proto OSSL_PARAM OSSL_PARAM_construct_size_t(const char * key, size_t * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_utf8_string(const char * key, char * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_octet_string(const char * key, void * buf, size_t bsize);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto int OSSL_PARAM_get_octet_string_ptr(const OSSL_PARAM * p, const void * * val, size_t * used_len);

c_typedef_fn void OSSL_FUNC_skeymgmt_free_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_skeymgmt_imp_settable_params_fn(void *);

c_typedef_fn void * OSSL_FUNC_skeymgmt_import_fn(void *, int, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_skeymgmt_export_fn(void *, int, OSSL_CALLBACK *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_skeymgmt_gen_settable_params_fn(void *);

c_typedef_fn void * OSSL_FUNC_skeymgmt_generate_fn(void *, const OSSL_PARAM *);

c_typedef_fn const char * OSSL_FUNC_skeymgmt_get_key_id_fn(void *);

c_typedef_fn int OSSL_FUNC_skeymgmt_get_local_keyid_fn(void *, const unsigned char * *, size_t *);

c_typedef_fn int OSSL_FUNC_skeymgmt_get_algorithm_id_fn(void *, const unsigned char * *, size_t *, const unsigned char * *, size_t *);

c_typedef_fn void * OSSL_FUNC_kdf_newctx_fn(void *);

c_typedef_fn void * OSSL_FUNC_kdf_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_kdf_freectx_fn(void *);

c_typedef_fn void OSSL_FUNC_kdf_reset_fn(void *);

c_typedef_fn int OSSL_FUNC_kdf_derive_fn(void *, unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kdf_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kdf_gettable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kdf_settable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_kdf_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kdf_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kdf_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kdf_set_skey_fn(void *, void *, const char *);

c_typedef_fn void * OSSL_FUNC_kdf_derive_skey_fn(void *, const char *, void *, OSSL_FUNC_skeymgmt_import_fn *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kdf_derive_multi_fn(void *, const OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_kdf_get_skey_fn(void *, const char *, void *, OSSL_FUNC_skeymgmt_import_fn *);

c_typedef_fn int OSSL_FUNC_kdf_get_iv_fn(void *, const char *, const unsigned char * *, size_t *);

c_proto EVP_SKEYMGMT * EVP_SKEYMGMT_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto void EVP_SKEYMGMT_free(EVP_SKEYMGMT * keymgmt);

c_proto EVP_SKEY * EVP_SKEY_import_SKEYMGMT(OSSL_LIB_CTX * libctx, EVP_SKEYMGMT * skeymgmt, int selection, const OSSL_PARAM * params);

c_proto int EVP_SKEY_export(const EVP_SKEY * skey, int selection, OSSL_CALLBACK * export_cb, void * export_cbarg);

c_proto void EVP_SKEY_free(EVP_SKEY * skey);

c_proto int EVP_KDF_up_ref(EVP_KDF * kdf);

c_proto void EVP_KDF_free(EVP_KDF * kdf);

c_proto void EVP_KDF_CTX_free(EVP_KDF_CTX * ctx);

c_proto const EVP_KDF * EVP_KDF_CTX_get0_kdf(const EVP_KDF_CTX * ctx);

c_global extern const char *const OSSL_KDF_PARAM_key;

c_global extern const char *const OSSL_KDF_PARAM_size;

c_global extern const char *const OSSL_SKEY_PARAM_raw_bytes;

c_typedef struct {
  _Atomic(int) val;
} CRYPTO_REF_COUNT;

c_struct evp_kdf_st {
  OSSL_PROVIDER * prov;
  int name_id;
  int no_store;
  char * type_name;
  const char * description;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_kdf_newctx_fn * newctx;
  OSSL_FUNC_kdf_dupctx_fn * dupctx;
  OSSL_FUNC_kdf_freectx_fn * freectx;
  OSSL_FUNC_kdf_reset_fn * reset;
  OSSL_FUNC_kdf_derive_fn * derive;
  OSSL_FUNC_kdf_gettable_params_fn * gettable_params;
  OSSL_FUNC_kdf_gettable_ctx_params_fn * gettable_ctx_params;
  OSSL_FUNC_kdf_settable_ctx_params_fn * settable_ctx_params;
  OSSL_FUNC_kdf_get_params_fn * get_params;
  OSSL_FUNC_kdf_get_ctx_params_fn * get_ctx_params;
  OSSL_FUNC_kdf_set_ctx_params_fn * set_ctx_params;
  OSSL_FUNC_kdf_set_skey_fn * set_skey;
  OSSL_FUNC_kdf_derive_skey_fn * derive_skey;
  OSSL_FUNC_kdf_derive_multi_fn * derive_multi;
  OSSL_FUNC_kdf_get_skey_fn * get_skey;
  OSSL_FUNC_kdf_get_iv_fn * get_iv;
};

c_struct evp_skey_st {
  CRYPTO_REF_COUNT references;
  CRYPTO_RWLOCK * lock;
  void * keydata;
  EVP_SKEYMGMT * skeymgmt;
};

c_proto EVP_SKEY * evp_skey_alloc(EVP_SKEYMGMT * skeymgmt);

c_proto EVP_SKEYMGMT * evp_skeymgmt_fetch_from_prov(OSSL_PROVIDER * prov, const char * name, const char * properties);

c_proto void * ossl_provider_ctx(const OSSL_PROVIDER * prov);

c_proto OSSL_LIB_CTX * ossl_provider_libctx(const OSSL_PROVIDER * prov);

c_struct evp_kdf_ctx_st {
  EVP_KDF * meth;
  void * algctx;
};

c_struct evp_skeymgmt_st {
  int name_id;
  int no_store;
  char * type_name;
  const char * description;
  OSSL_PROVIDER * prov;
  CRYPTO_REF_COUNT refcnt;
  OSSL_FUNC_skeymgmt_imp_settable_params_fn * imp_params;
  OSSL_FUNC_skeymgmt_import_fn * import;
  OSSL_FUNC_skeymgmt_export_fn * export;
  OSSL_FUNC_skeymgmt_gen_settable_params_fn * gen_params;
  OSSL_FUNC_skeymgmt_generate_fn * generate;
  OSSL_FUNC_skeymgmt_get_key_id_fn * get_key_id;
  OSSL_FUNC_skeymgmt_get_local_keyid_fn * get_local_keyid;
  OSSL_FUNC_skeymgmt_get_algorithm_id_fn * get_algorithm_id;
  OSSL_FUNC_skeymgmt_free_fn * free;
};

c_proto int evp_is_a(OSSL_PROVIDER * prov, int number, const char * legacy_name, const char * name);

c_proto int evp_names_do_all(OSSL_PROVIDER * prov, int number, void (*fn)(const char *, void *), void * data);

c_fn EVP_KDF_CTX * EVP_KDF_CTX_new(EVP_KDF * kdf) {
  EVP_KDF_CTX * ctx = ((void *)0);
  if (kdf == ((void *)0))
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof(EVP_KDF_CTX)), "crypto/evp/kdf_lib.c", 32);
  if (ctx == ((void *)0) || (ctx->algctx = kdf->newctx(ossl_provider_ctx(kdf->prov))) == ((void *)0) || !EVP_KDF_up_ref(kdf)) {
    (ERR_new(), ERR_set_debug("crypto/evp/kdf_lib.c", 36, __func__), ERR_set_error)((6), ((6 | (2 << 18L))), ((void *)0));
    if (ctx != ((void *)0))
      kdf->freectx(ctx->algctx);
    CRYPTO_free(ctx, "crypto/evp/kdf_lib.c", 39);
    ctx = ((void *)0);
  } else {
    ctx->meth = kdf;
  }
  return ctx;
}

c_fn void EVP_KDF_CTX_free(EVP_KDF_CTX * ctx) {
  if (ctx == ((void *)0))
    return;
  ctx->meth->freectx(ctx->algctx);
  ctx->algctx = ((void *)0);
  EVP_KDF_free(ctx->meth);
  CRYPTO_free(ctx, "crypto/evp/kdf_lib.c", 54);
}

c_fn EVP_KDF_CTX * EVP_KDF_CTX_dup(const EVP_KDF_CTX * src) {
  EVP_KDF_CTX * dst;
  if (src == ((void *)0) || src->algctx == ((void *)0) || src->meth->dupctx == ((void *)0))
    return ((void *)0);
  dst = CRYPTO_malloc((sizeof((*dst))), "crypto/evp/kdf_lib.c", 64);
  if (dst == ((void *)0))
    return ((void *)0);
  memcpy(dst, src, (sizeof((*dst))));
  if (!EVP_KDF_up_ref(dst->meth)) {
    (ERR_new(), ERR_set_debug("crypto/evp/kdf_lib.c", 70, __func__), ERR_set_error)((6), ((6 | (2 << 18L))), ((void *)0));
    CRYPTO_free(dst, "crypto/evp/kdf_lib.c", 71);
    return ((void *)0);
  }
  dst->algctx = src->meth->dupctx(src->algctx);
  if (dst->algctx == ((void *)0)) {
    EVP_KDF_CTX_free(dst);
    return ((void *)0);
  }
  return dst;
}

c_fn int evp_kdf_get_number(const EVP_KDF * kdf) {
  return kdf->name_id;
}

c_fn const char * EVP_KDF_get0_name(const EVP_KDF * kdf) {
  return kdf->type_name;
}

c_fn const char * EVP_KDF_get0_description(const EVP_KDF * kdf) {
  return kdf->description;
}

c_fn int EVP_KDF_is_a(const EVP_KDF * kdf, const char * name) {
  return kdf != ((void *)0) && evp_is_a(kdf->prov, kdf->name_id, ((void *)0), name);
}

c_fn const OSSL_PROVIDER * EVP_KDF_get0_provider(const EVP_KDF * kdf) {
  return kdf->prov;
}

c_fn const EVP_KDF * EVP_KDF_CTX_get0_kdf(const EVP_KDF_CTX * ctx) {
  return ctx->meth;
}

c_fn const EVP_KDF * EVP_KDF_CTX_kdf(const EVP_KDF_CTX * ctx) {
  return EVP_KDF_CTX_get0_kdf(ctx);
}

c_fn EVP_KDF * EVP_KDF_CTX_get1_kdf(const EVP_KDF_CTX * ctx) {
  if (!EVP_KDF_up_ref(ctx->meth))
    return ((void *)0);
  return ctx->meth;
}

c_fn void EVP_KDF_CTX_reset(EVP_KDF_CTX * ctx) {
  if (ctx == ((void *)0))
    return;
  if (ctx->meth->reset != ((void *)0))
    ctx->meth->reset(ctx->algctx);
}

c_fn size_t EVP_KDF_CTX_get_kdf_size(EVP_KDF_CTX * ctx) {
  OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  size_t s = 0;
  if (ctx == ((void *)0))
    return 0;
  *params = OSSL_PARAM_construct_size_t(OSSL_KDF_PARAM_size, &s);
  if (ctx->meth->get_ctx_params != ((void *)0) && ctx->meth->get_ctx_params(ctx->algctx, params))
    return s;
  if (ctx->meth->get_params != ((void *)0) && ctx->meth->get_params(params))
    return s;
  return 0;
}

c_fn int EVP_KDF_derive(EVP_KDF_CTX * ctx, unsigned char * key, size_t keylen, const OSSL_PARAM * params) {
  if (ctx == ((void *)0))
    return 0;
  return ctx->meth->derive(ctx->algctx, key, keylen, params);
}

c_struct convert_key {
  const char * name;
  OSSL_PARAM * param;
};

c_fn static int convert_key_cb(const OSSL_PARAM * params, void * arg) {
  struct convert_key * ckey = arg;
  const OSSL_PARAM * raw_bytes;
  unsigned char * data;
  size_t len;
  raw_bytes = OSSL_PARAM_locate_const(params, "raw-bytes");
  if (raw_bytes == ((void *)0))
    return 0;
  if (!OSSL_PARAM_get_octet_string_ptr(raw_bytes, (const void * *)&data, &len))
    return 0;
  *ckey->param = OSSL_PARAM_construct_octet_string(ckey->name, data, len);
  return 1;
}

c_fn int EVP_KDF_CTX_set_SKEY(EVP_KDF_CTX * ctx, EVP_SKEY * key, const char * paramname) {
  struct convert_key ckey;
  OSSL_PARAM params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
  if (ctx == ((void *)0))
    return 0;
  ckey.name = (paramname != ((void *)0)) ? paramname : OSSL_KDF_PARAM_key;
  if (ctx->meth->set_skey != ((void *)0) && ctx->meth->prov == key->skeymgmt->prov)
    return ctx->meth->set_skey(ctx->algctx, key->keydata, ckey.name);
  ckey.param = &params[0];
  if (!ctx->meth->set_ctx_params)
    return 0;
  if (EVP_SKEY_export(key, 2, convert_key_cb, &ckey))
    return ctx->meth->set_ctx_params(ctx->algctx, params);
  return 0;
}

c_fn EVP_SKEY * EVP_KDF_derive_SKEY(EVP_KDF_CTX * ctx, EVP_SKEYMGMT * mgmt, const char * key_type, const char * propquery, size_t keylen, const OSSL_PARAM * params) {
  EVP_SKEYMGMT * skeymgmt = ((void *)0);
  EVP_SKEY * ret = ((void *)0);
  if (ctx == ((void *)0) || key_type == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/kdf_lib.c", 232, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if (mgmt != ((void *)0)) {
    skeymgmt = mgmt;
  } else {
    skeymgmt = evp_skeymgmt_fetch_from_prov(ctx->meth->prov, key_type, propquery);
    if (skeymgmt == ((void *)0)) {
      skeymgmt = EVP_SKEYMGMT_fetch(ossl_provider_libctx(ctx->meth->prov), key_type, propquery);
    }
    if (skeymgmt == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/kdf_lib.c", 251, __func__), ERR_set_error)((6), ((269 | (2 << 18L))), ((void *)0));
      return ((void *)0);
    }
  }
  if (skeymgmt->prov != ctx->meth->prov || ctx->meth->derive_skey == ((void *)0)) {
    unsigned char * key = ((void *)0);
    OSSL_PARAM import_params[2] = { { ((void *)0), 0, ((void *)0), 0, 0 }, { ((void *)0), 0, ((void *)0), 0, 0 } };
    if (ctx->meth->derive == ((void *)0)) {
      (ERR_new(), ERR_set_debug("crypto/evp/kdf_lib.c", 262, __func__), ERR_set_error)(((6 | (2 << 18L))), ((268 | (2 << 18L))), ((void *)0));
      return ((void *)0);
    }
    key = CRYPTO_zalloc(keylen, "crypto/evp/kdf_lib.c", 266);
    if (!key)
      return ((void *)0);
    if (!ctx->meth->derive(ctx->algctx, key, keylen, params)) {
      CRYPTO_free(key, "crypto/evp/kdf_lib.c", 271);
      return ((void *)0);
    }
    import_params[0] = OSSL_PARAM_construct_octet_string(OSSL_SKEY_PARAM_raw_bytes, key, keylen);
    ret = EVP_SKEY_import_SKEYMGMT(ossl_provider_libctx(ctx->meth->prov), skeymgmt, 2, import_params);
    if (mgmt != skeymgmt)
      EVP_SKEYMGMT_free(skeymgmt);
    CRYPTO_clear_free(key, keylen, "crypto/evp/kdf_lib.c", 283);
    return ret;
  }
  ret = evp_skey_alloc(skeymgmt);
  if (ret == ((void *)0)) {
    if (mgmt != skeymgmt)
      EVP_SKEYMGMT_free(skeymgmt);
    return ((void *)0);
  }
  ret->keydata = ctx->meth->derive_skey(ctx->algctx, key_type, ossl_provider_ctx(skeymgmt->prov), skeymgmt->import, keylen, params);
  if (ret->keydata == ((void *)0)) {
    EVP_SKEY_free(ret);
    ret = ((void *)0);
  }
  if (mgmt != skeymgmt)
    EVP_SKEYMGMT_free(skeymgmt);
  return ret;
}

c_fn int EVP_KDF_derive_SKEYs(EVP_KDF_CTX * ctx, const OSSL_PARAM * params) {
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/kdf_lib.c", 308, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ctx->meth->derive_multi == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/kdf_lib.c", 313, __func__), ERR_set_error)((6), ((268 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return ctx->meth->derive_multi(ctx->algctx, params);
}

c_fn EVP_SKEY * EVP_KDF_CTX_get1_SKEY(EVP_KDF_CTX * ctx, const char * purpose, const char * propquery) {
  EVP_SKEY * skey = ((void *)0);
  EVP_SKEYMGMT * skeymgmt;
  char keytype[50] = "";
  OSSL_PARAM p[2];
  void * keydata;
  if (ctx == ((void *)0) || purpose == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/kdf_lib.c", 330, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  if (ctx->meth->get_skey == ((void *)0) || ctx->meth->get_ctx_params == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/kdf_lib.c", 336, __func__), ERR_set_error)((6), ((268 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  p[0] = OSSL_PARAM_construct_utf8_string(purpose, keytype, (sizeof((keytype))));
  p[1] = OSSL_PARAM_construct_end();
  if (!ctx->meth->get_ctx_params(ctx->algctx, p) || keytype[0] == '\x00') {
    (ERR_new(), ERR_set_debug("crypto/evp/kdf_lib.c", 350, __func__), ERR_set_error)(6, 163, "no key derived for purpose %s", purpose);
    return ((void *)0);
  }
  skeymgmt = evp_skeymgmt_fetch_from_prov(ctx->meth->prov, keytype, propquery);
  if (skeymgmt == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/kdf_lib.c", 358, __func__), ERR_set_error)((6), ((269 | (2 << 18L))), ((void *)0));
    return ((void *)0);
  }
  keydata = ctx->meth->get_skey(ctx->algctx, purpose, ossl_provider_ctx(skeymgmt->prov), skeymgmt->import);
  if (keydata != ((void *)0) && (skey = evp_skey_alloc(skeymgmt)) != ((void *)0)) {
    skey->keydata = keydata;
  } else
    if (keydata != ((void *)0)) {
      skeymgmt->free(keydata);
    }
  EVP_SKEYMGMT_free(skeymgmt);
  return skey;
}

c_fn int EVP_KDF_CTX_get0_IV(EVP_KDF_CTX * ctx, const char * purpose, const unsigned char * * pIV, size_t * pIVlen) {
  if (ctx == ((void *)0) || purpose == ((void *)0) || pIV == ((void *)0) || pIVlen == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/kdf_lib.c", 382, __func__), ERR_set_error)((6), ((258 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return 0;
  }
  if (ctx->meth->get_iv == ((void *)0)) {
    (ERR_new(), ERR_set_debug("crypto/evp/kdf_lib.c", 387, __func__), ERR_set_error)((6), ((268 | (2 << 18L))), ((void *)0));
    return 0;
  }
  return ctx->meth->get_iv(ctx->algctx, purpose, pIV, pIVlen);
}

c_fn int EVP_KDF_get_params(EVP_KDF * kdf, OSSL_PARAM * params) {
  if (kdf->get_params != ((void *)0))
    return kdf->get_params(params);
  return 1;
}

c_fn int EVP_KDF_CTX_get_params(EVP_KDF_CTX * ctx, OSSL_PARAM * params) {
  if (ctx->meth->get_ctx_params != ((void *)0))
    return ctx->meth->get_ctx_params(ctx->algctx, params);
  return 1;
}

c_fn int EVP_KDF_CTX_set_params(EVP_KDF_CTX * ctx, const OSSL_PARAM * params) {
  if (ctx->meth->set_ctx_params != ((void *)0))
    return ctx->meth->set_ctx_params(ctx->algctx, params);
  return 1;
}

c_fn int EVP_KDF_names_do_all(const EVP_KDF * kdf, void (*fn)(const char *, void *), void * data) {
  if (kdf->prov != ((void *)0))
    return evp_names_do_all(kdf->prov, kdf->name_id, fn, data);
  return 1;
}

c_tu_end sourceTU

end OpenSSL.CryptoEvp.KdfLib
