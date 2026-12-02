import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsKdfs.HmacdrbgKdf

open C99

c_tu_begin sourceTU "providers/implementations/kdfs/hmacdrbg_kdf.c"


c_typedef unsigned long size_t;

c_pp "extern void * memcpy(void *restrict, const void *restrict, size_t) __attribute__((nothrow, nonnull(1, 2)));"
c_proto extern void * memcpy(void * __dest, const void * __src, size_t __n);

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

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

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_global extern const char *const OSSL_KDF_PARAM_digest;

c_global extern const char *const OSSL_KDF_PARAM_hmacdrbg_entropy;

c_global extern const char *const OSSL_KDF_PARAM_hmacdrbg_nonce;

c_global extern const char *const OSSL_KDF_PARAM_mac;

c_global extern const char *const OSSL_KDF_PARAM_properties;

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_set_utf8_string(OSSL_PARAM * p, const char * val);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_kdf_newctx_fn(void *);

c_typedef_fn void * OSSL_FUNC_kdf_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_kdf_freectx_fn(void *);

c_typedef_fn void OSSL_FUNC_kdf_reset_fn(void *);

c_typedef_fn int OSSL_FUNC_kdf_derive_fn(void *, unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kdf_gettable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_kdf_settable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_kdf_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_kdf_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_proto int ossl_prov_is_running(void);

c_proto const char * EVP_MD_get0_name(const EVP_MD * md);

c_proto int EVP_MD_get_size(const EVP_MD * md);

c_proto int EVP_MD_xof(const EVP_MD * md);

c_proto const char * EVP_MAC_get0_name(const EVP_MAC * mac);

c_proto void EVP_MAC_CTX_free(EVP_MAC_CTX * ctx);

c_proto EVP_MAC_CTX * EVP_MAC_CTX_dup(const EVP_MAC_CTX * src);

c_proto EVP_MAC * EVP_MAC_CTX_get0_mac(EVP_MAC_CTX * ctx);

c_typedef struct {
  const EVP_MD * md;
  EVP_MD * alloc_md;
} PROV_DIGEST;

c_proto int ossl_prov_digest_load(PROV_DIGEST * pd, const OSSL_PARAM * digest, const OSSL_PARAM * propq, OSSL_LIB_CTX * ctx);

c_proto void ossl_prov_digest_reset(PROV_DIGEST * pd);

c_proto int ossl_prov_digest_copy(PROV_DIGEST * dst, const PROV_DIGEST * src);

c_proto const EVP_MD * ossl_prov_digest_md(const PROV_DIGEST * pd);

c_proto int ossl_prov_macctx_load(EVP_MAC_CTX * * macctx, const OSSL_PARAM * pmac, const OSSL_PARAM * pcipher, const OSSL_PARAM * pdigest, const OSSL_PARAM * propq, const char * macname, const char * ciphername, const char * mdname, OSSL_LIB_CTX * libctx);

c_proto int ossl_prov_memdup(const void * src, size_t src_len, unsigned char * * dest, size_t * dest_len);

c_struct drbg_hmac_st {
  EVP_MAC_CTX * ctx;
  PROV_DIGEST digest;
  size_t blocklen;
  unsigned char K[64];
  unsigned char V[64];
};

c_typedef struct drbg_hmac_st PROV_DRBG_HMAC;

c_proto int ossl_drbg_hmac_init(PROV_DRBG_HMAC * drbg, const unsigned char * ent, size_t ent_len, const unsigned char * nonce, size_t nonce_len, const unsigned char * pstr, size_t pstr_len);

c_proto int ossl_drbg_hmac_generate(PROV_DRBG_HMAC * hmac, unsigned char * out, size_t outlen, const unsigned char * adin, size_t adin_len);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM hmac_drbg_kdf_get_ctx_params_list[3] = { { (("mac")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct hmac_drbg_kdf_get_ctx_params_st {
  OSSL_PARAM * digest;
  OSSL_PARAM * mac;
};

c_pp "__attribute__((unused))"
c_fn static int hmac_drbg_kdf_get_ctx_params_decoder(const OSSL_PARAM * p, struct hmac_drbg_kdf_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_KDF_PARAM_digest ? 1366 : s == OSSL_KDF_PARAM_mac ? 1284 : -1) {
        default:
          break;
        case 1366:
          goto ossl_kdf_param_digest;
        case 1284:
          goto ossl_kdf_param_mac;
        }
      switch (s[0]) {
      default:
        break;
      case 'd':
        if (__builtin_expect(!!(strcmp("igest", s + 1) == 0), 1)) {
          ossl_kdf_param_digest:
          if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hmacdrbg_kdf.inc", 64, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->digest = (OSSL_PARAM *)p;
        }
      break;
      case 'm':
        if (__builtin_expect(!!(strcmp("ac", s + 1) == 0), 1)) {
          ossl_kdf_param_mac:
          if (__builtin_expect(!!(r->mac != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hmacdrbg_kdf.inc", 76, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->mac = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM hmac_drbg_kdf_set_ctx_params_list[5] = { { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("entropy")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("nonce")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct hmac_drbg_kdf_set_ctx_params_st {
  OSSL_PARAM * digest;
  OSSL_PARAM * ent;
  OSSL_PARAM * nonce;
  OSSL_PARAM * propq;
};

c_pp "__attribute__((unused))"
c_fn static int hmac_drbg_kdf_set_ctx_params_decoder(const OSSL_PARAM * p, struct hmac_drbg_kdf_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_KDF_PARAM_digest ? 1366 : s == OSSL_KDF_PARAM_hmacdrbg_entropy ? 2759 : s == OSSL_KDF_PARAM_hmacdrbg_nonce ? 3319 : s == OSSL_KDF_PARAM_properties ? 1599 : -1) {
        default:
          break;
        case 1366:
          goto ossl_kdf_param_digest;
        case 2759:
          goto ossl_kdf_param_hmacdrbg_entropy;
        case 3319:
          goto ossl_kdf_param_hmacdrbg_nonce;
        case 1599:
          goto ossl_kdf_param_properties;
        }
      switch (s[0]) {
      default:
        break;
      case 'd':
        if (__builtin_expect(!!(strcmp("igest", s + 1) == 0), 1)) {
          ossl_kdf_param_digest:
          if (__builtin_expect(!!(r->digest != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hmacdrbg_kdf.inc", 143, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->digest = (OSSL_PARAM *)p;
        }
      break;
      case 'e':
        if (__builtin_expect(!!(strcmp("ntropy", s + 1) == 0), 1)) {
          ossl_kdf_param_hmacdrbg_entropy:
          if (__builtin_expect(!!(r->ent != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hmacdrbg_kdf.inc", 155, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->ent = (OSSL_PARAM *)p;
        }
      break;
      case 'n':
        if (__builtin_expect(!!(strcmp("once", s + 1) == 0), 1)) {
          ossl_kdf_param_hmacdrbg_nonce:
          if (__builtin_expect(!!(r->nonce != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hmacdrbg_kdf.inc", 167, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->nonce = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("roperties", s + 1) == 0), 1)) {
          ossl_kdf_param_properties:
          if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/kdfs/hmacdrbg_kdf.inc", 179, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->propq = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_proto static void * hmac_drbg_kdf_new(void * arg0);

c_proto static void * hmac_drbg_kdf_dup(void * arg0);

c_proto static void hmac_drbg_kdf_free(void * arg0);

c_proto static void hmac_drbg_kdf_reset(void * arg0);

c_proto static int hmac_drbg_kdf_derive(void * arg0, unsigned char * arg1, size_t arg2, const OSSL_PARAM * arg3);

c_proto static const OSSL_PARAM * hmac_drbg_kdf_settable_ctx_params(void * arg0, void * arg1);

c_proto static int hmac_drbg_kdf_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * hmac_drbg_kdf_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int hmac_drbg_kdf_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_typedef struct {
  PROV_DRBG_HMAC base;
  void * provctx;
  unsigned char * entropy;
  unsigned char * nonce;
  size_t entropylen;
  size_t noncelen;
  int init;
} KDF_HMAC_DRBG;

c_fn static void * hmac_drbg_kdf_new(void * provctx) {
  KDF_HMAC_DRBG * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/kdfs/hmacdrbg_kdf.c", 56);
  if (ctx == ((void *)0)) {
    (ERR_new(), ERR_set_debug("providers/implementations/kdfs/hmacdrbg_kdf.c", 58, __func__), ERR_set_error)((57), ((256 | ((1 << 18L) | (2 << 18L)))), ((void *)0));
    return ((void *)0);
  }
  ctx->provctx = provctx;
  return ctx;
}

c_fn static void hmac_drbg_kdf_reset(void * vctx) {
  KDF_HMAC_DRBG * ctx = (KDF_HMAC_DRBG *)vctx;
  PROV_DRBG_HMAC * drbg = &ctx->base;
  void * provctx = ctx->provctx;
  EVP_MAC_CTX_free(drbg->ctx);
  ossl_prov_digest_reset(&drbg->digest);
  CRYPTO_clear_free(ctx->entropy, ctx->entropylen, "providers/implementations/kdfs/hmacdrbg_kdf.c", 73);
  CRYPTO_clear_free(ctx->nonce, ctx->noncelen, "providers/implementations/kdfs/hmacdrbg_kdf.c", 74);
  OPENSSL_cleanse(ctx, (sizeof((*ctx))));
  ctx->provctx = provctx;
}

c_fn static void hmac_drbg_kdf_free(void * vctx) {
  KDF_HMAC_DRBG * ctx = (KDF_HMAC_DRBG *)vctx;
  if (ctx != ((void *)0)) {
    hmac_drbg_kdf_reset(ctx);
    CRYPTO_free(ctx, "providers/implementations/kdfs/hmacdrbg_kdf.c", 85);
  }
}

c_fn static int ossl_drbg_hmac_dup(PROV_DRBG_HMAC * dst, const PROV_DRBG_HMAC * src) {
  if (src->ctx != ((void *)0)) {
    dst->ctx = EVP_MAC_CTX_dup(src->ctx);
    if (dst->ctx == ((void *)0))
      return 0;
  }
  if (!ossl_prov_digest_copy(&dst->digest, &src->digest))
    return 0;
  memcpy(dst->K, src->K, (sizeof((dst->K))));
  memcpy(dst->V, src->V, (sizeof((dst->V))));
  dst->blocklen = src->blocklen;
  return 1;
}

c_fn static void * hmac_drbg_kdf_dup(void * vctx) {
  const KDF_HMAC_DRBG * src = (const KDF_HMAC_DRBG *)vctx;
  KDF_HMAC_DRBG * dst;
  dst = hmac_drbg_kdf_new(src->provctx);
  if (dst != ((void *)0)) {
    if (!ossl_drbg_hmac_dup(&dst->base, &src->base) || !ossl_prov_memdup(src->entropy, src->entropylen, &dst->entropy, &dst->entropylen) || !ossl_prov_memdup(src->nonce, src->noncelen, &dst->nonce, &dst->noncelen))
      goto err;
    dst->init = src->init;
  }
  return dst;
  err:
  hmac_drbg_kdf_free(dst);
  return ((void *)0);
}

c_fn static int hmac_drbg_kdf_derive(void * vctx, unsigned char * out, size_t outlen, const OSSL_PARAM * params) {
  KDF_HMAC_DRBG * ctx = (KDF_HMAC_DRBG *)vctx;
  PROV_DRBG_HMAC * drbg = &ctx->base;
  if (!ossl_prov_is_running() || !hmac_drbg_kdf_set_ctx_params(vctx, params))
    return 0;
  if (!ctx->init) {
    if (ctx->entropy == ((void *)0) || ctx->entropylen == 0 || ctx->nonce == ((void *)0) || ctx->noncelen == 0 || !ossl_drbg_hmac_init(drbg, ctx->entropy, ctx->entropylen, ctx->nonce, ctx->noncelen, ((void *)0), 0))
      return 0;
    ctx->init = 1;
  }
  return ossl_drbg_hmac_generate(drbg, out, outlen, ((void *)0), 0);
}

c_fn static int hmac_drbg_kdf_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  KDF_HMAC_DRBG * hmac = (KDF_HMAC_DRBG *)vctx;
  PROV_DRBG_HMAC * drbg = &hmac->base;
  const char * name;
  const EVP_MD * md;
  struct hmac_drbg_kdf_get_ctx_params_st p;
  if (hmac == ((void *)0) || !hmac_drbg_kdf_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.mac != ((void *)0)) {
    if (drbg->ctx == ((void *)0))
      return 0;
    name = EVP_MAC_get0_name(EVP_MAC_CTX_get0_mac(drbg->ctx));
    if (!OSSL_PARAM_set_utf8_string(p.mac, name))
      return 0;
  }
  if (p.digest != ((void *)0)) {
    md = ossl_prov_digest_md(&drbg->digest);
    if (md == ((void *)0) || !OSSL_PARAM_set_utf8_string(p.digest, EVP_MD_get0_name(md)))
      return 0;
  }
  return 1;
}

c_fn static const OSSL_PARAM * hmac_drbg_kdf_gettable_ctx_params(void * vctx, void * p_ctx) {
  return hmac_drbg_kdf_get_ctx_params_list;
}

c_fn static int hmac_drbg_kdf_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  KDF_HMAC_DRBG * hmac = (KDF_HMAC_DRBG *)vctx;
  PROV_DRBG_HMAC * drbg;
  OSSL_LIB_CTX * libctx;
  const EVP_MD * md;
  struct hmac_drbg_kdf_set_ctx_params_st p;
  void * ptr = ((void *)0);
  size_t size = 0;
  int md_size;
  if (hmac == ((void *)0) || !hmac_drbg_kdf_set_ctx_params_decoder(params, &p))
    return 0;
  drbg = &hmac->base;
  libctx = ossl_prov_ctx_get0_libctx((hmac->provctx));
  if (p.ent != ((void *)0)) {
    if (!OSSL_PARAM_get_octet_string(p.ent, &ptr, 0, &size))
      return 0;
    CRYPTO_free(hmac->entropy, "providers/implementations/kdfs/hmacdrbg_kdf.c", 204);
    hmac->entropy = ptr;
    hmac->entropylen = size;
    hmac->init = 0;
    ptr = ((void *)0);
  }
  if (p.nonce != ((void *)0)) {
    if (!OSSL_PARAM_get_octet_string(p.nonce, &ptr, 0, &size))
      return 0;
    CRYPTO_free(hmac->nonce, "providers/implementations/kdfs/hmacdrbg_kdf.c", 214);
    hmac->nonce = ptr;
    hmac->noncelen = size;
    hmac->init = 0;
  }
  if (p.digest != ((void *)0)) {
    if (!ossl_prov_digest_load(&drbg->digest, p.digest, p.propq, libctx))
      return 0;
    md = ossl_prov_digest_md(&drbg->digest);
    if (md != ((void *)0)) {
      if (EVP_MD_xof(md)) {
        (ERR_new(), ERR_set_debug("providers/implementations/kdfs/hmacdrbg_kdf.c", 228, __func__), ERR_set_error)((57), (183), ((void *)0));
        return 0;
      }
      md_size = EVP_MD_get_size(md);
      if (md_size <= 0)
        return 0;
      drbg->blocklen = (size_t)md_size;
    }
    if (!ossl_prov_macctx_load(&drbg->ctx, ((void *)0), ((void *)0), p.digest, p.propq, "HMAC", ((void *)0), ((void *)0), libctx))
      return 0;
  }
  return 1;
}

c_fn static const OSSL_PARAM * hmac_drbg_kdf_settable_ctx_params(void * vctx, void * p_ctx) {
  return hmac_drbg_kdf_set_ctx_params_list;
}

c_global const OSSL_DISPATCH ossl_kdf_hmac_drbg_functions[10] = {
  { 1, (void (*)(void))hmac_drbg_kdf_new }, { 3, (void (*)(void))hmac_drbg_kdf_free }, { 2, (void (*)(void))hmac_drbg_kdf_dup }, { 4, (void (*)(void))hmac_drbg_kdf_reset }, { 5, (void (*)(void))hmac_drbg_kdf_derive }, { 8, (void (*)(void))hmac_drbg_kdf_settable_ctx_params }, { 11, (void (*)(void))hmac_drbg_kdf_set_ctx_params }, { 7, (void (*)(void))hmac_drbg_kdf_gettable_ctx_params },
  { 10, (void (*)(void))hmac_drbg_kdf_get_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsKdfs.HmacdrbgKdf
