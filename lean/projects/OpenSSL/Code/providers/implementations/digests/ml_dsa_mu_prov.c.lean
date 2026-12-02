import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsDigests.MlDsaMuProv

open C99

c_tu_begin sourceTU "providers/implementations/digests/ml_dsa_mu_prov.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

c_fwd struct engine_st;

c_typedef struct engine_st ENGINE;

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

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_proto int OSSL_PARAM_get_octet_string(const OSSL_PARAM * p, void * * val, size_t max_len, size_t * used_len);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_digest_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_digest_init_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_digest_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn void OSSL_FUNC_digest_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_digest_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_digest_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_gettable_ctx_params_fn(void *, void *);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto int EVP_MD_CTX_reset(EVP_MD_CTX * ctx);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_MD_CTX_copy_ex(EVP_MD_CTX * out, const EVP_MD_CTX * in);

c_proto int EVP_DigestInit_ex(EVP_MD_CTX * ctx, const EVP_MD * type, ENGINE * impl);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestFinalXOF(EVP_MD_CTX * ctx, unsigned char * out, size_t outlen);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto int EVP_MD_up_ref(EVP_MD * md);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_global extern const char *const OSSL_DIGEST_PARAM_mu_context_string;

c_global extern const char *const OSSL_DIGEST_PARAM_mu_digest;

c_global extern const char *const OSSL_DIGEST_PARAM_mu_properties;

c_global extern const char *const OSSL_DIGEST_PARAM_mu_pub_key;

c_global extern const char *const OSSL_DIGEST_PARAM_size;

c_global extern const char *const OSSL_DIGEST_PARAM_xoflen;

c_proto EVP_MD_CTX * ossl_ml_dsa_mu_init_int(EVP_MD * shake256_md, const uint8_t * tr, size_t tr_len, int encode, int prehash, const uint8_t * ctx, size_t ctx_len);

c_proto int ossl_ml_dsa_mu_update(EVP_MD_CTX * md_ctx, const uint8_t * msg, size_t msg_len);

c_proto int ossl_ml_dsa_mu_finalize(EVP_MD_CTX * md_ctx, uint8_t * mu, size_t mu_len);

c_struct prov_ctx_st {
  const OSSL_CORE_HANDLE * handle;
  OSSL_LIB_CTX * libctx;
  BIO_METHOD * corebiometh;
  OSSL_FUNC_core_get_params_fn * core_get_params;
};

c_typedef struct prov_ctx_st PROV_CTX;

c_proto OSSL_LIB_CTX * ossl_prov_ctx_get0_libctx(PROV_CTX * ctx);

c_proto int ossl_prov_is_running(void);

c_proto const OSSL_PARAM * ossl_digest_default_gettable_params(void * provctx);

c_proto int ossl_digest_default_get_params(OSSL_PARAM * params, size_t blksz, size_t paramsz, unsigned long flags);

c_proto int ossl_der_oid_pq_dsa_prehash_digest(const char * oid_digest_name, const uint8_t * * oid, size_t * oidlen, size_t * sz);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ml_dsa_mu_get_ctx_params_list[3] = { { (("size")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("xoflen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct ml_dsa_mu_get_ctx_params_st {
  OSSL_PARAM * size;
  OSSL_PARAM * xoflen;
};

c_pp "__attribute__((unused))"
c_fn static int ml_dsa_mu_get_ctx_params_decoder(const OSSL_PARAM * p, struct ml_dsa_mu_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_DIGEST_PARAM_size ? 2294 : s == OSSL_DIGEST_PARAM_xoflen ? 3844 : -1) {
        default:
          break;
        case 2294:
          goto ossl_digest_param_size;
        case 3844:
          goto ossl_digest_param_xoflen;
        }
      switch (s[0]) {
      default:
        break;
      case 'f':
        break;
      case 's':
        if (__builtin_expect(!!(strcmp("ize", s + 1) == 0), 1)) {
          ossl_digest_param_size:
          if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/digests/ml_dsa_mu_prov.inc", 84, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->size = (OSSL_PARAM *)p;
        }
      break;
      case 'x':
        if (__builtin_expect(!!(strcmp("oflen", s + 1) == 0), 1)) {
          ossl_digest_param_xoflen:
          if (__builtin_expect(!!(r->xoflen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/digests/ml_dsa_mu_prov.inc", 96, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->xoflen = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM ml_dsa_mu_set_ctx_params_list[5] = { { (("context-string")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("pub")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("digest")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct ml_dsa_mu_set_ctx_params_st {
  OSSL_PARAM * ctx;
  OSSL_PARAM * digestname;
  OSSL_PARAM * propq;
  OSSL_PARAM * pubkey;
};

c_pp "__attribute__((unused))"
c_fn static int ml_dsa_mu_set_ctx_params_decoder(const OSSL_PARAM * p, struct ml_dsa_mu_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_DIGEST_PARAM_mu_context_string ? 1863 : s == OSSL_DIGEST_PARAM_mu_digest ? 1366 : s == OSSL_DIGEST_PARAM_mu_properties ? 1599 : s == OSSL_DIGEST_PARAM_mu_pub_key ? 4055 : -1) {
        default:
          break;
        case 1863:
          goto ossl_digest_param_mu_context_string;
        case 1366:
          goto ossl_digest_param_mu_digest;
        case 1599:
          goto ossl_digest_param_mu_properties;
        case 4055:
          goto ossl_digest_param_mu_pub_key;
        }
      switch (s[0]) {
      default:
        break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ontext-string", s + 1) == 0), 1)) {
          ossl_digest_param_mu_context_string:
          if (__builtin_expect(!!(r->ctx != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/digests/ml_dsa_mu_prov.inc", 163, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->ctx = (OSSL_PARAM *)p;
        }
      break;
      case 'd':
        if (__builtin_expect(!!(strcmp("igest", s + 1) == 0), 1)) {
          ossl_digest_param_mu_digest:
          if (__builtin_expect(!!(r->digestname != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/digests/ml_dsa_mu_prov.inc", 175, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->digestname = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        switch (s[1]) {
        default:
          break;
        case 'r':
          if (__builtin_expect(!!(strcmp("operties", s + 2) == 0), 1)) {
            ossl_digest_param_mu_properties:
            if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/digests/ml_dsa_mu_prov.inc", 191, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->propq = (OSSL_PARAM *)p;
          }
        break;
        case 'u':
          if (__builtin_expect(!!(strcmp("b", s + 2) == 0), 1)) {
            ossl_digest_param_mu_pub_key:
            if (__builtin_expect(!!(r->pubkey != ((void *)0)), 0)) {
              (ERR_new(), ERR_set_debug("./providers/implementations/digests/ml_dsa_mu_prov.inc", 203, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
              return 0;
            }
            r->pubkey = (OSSL_PARAM *)p;
          }
        }
      }
    }
  return 1;
}

c_struct mu_ctx_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
  EVP_MD_CTX * mdctx;
  EVP_MD * md;
  uint8_t context[255];
  size_t context_len;
  uint8_t tr[64];
  size_t keylen;
  const uint8_t * oid;
  size_t oid_len;
  size_t digest_len;
  size_t remaining;
};

c_typedef struct mu_ctx_st MU_CTX;

c_proto static void * mu_newctx(void * arg0);

c_proto static void mu_freectx(void * arg0);

c_proto static int mu_get_params(OSSL_PARAM * arg0);

c_proto static void * mu_dupctx(void * arg0);

c_proto static int mu_init(void * arg0, const OSSL_PARAM * arg1);

c_proto static int mu_update(void * arg0, const unsigned char * arg1, size_t arg2);

c_proto static int mu_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto static int mu_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * mu_settable_ctx_params(void * arg0, void * arg1);

c_proto static int mu_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * mu_gettable_ctx_params(void * arg0, void * arg1);

c_fn static void * mu_newctx(void * provctx) {
  MU_CTX * ctx;
  if (__builtin_expect(!!(!ossl_prov_is_running()), 0))
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/digests/ml_dsa_mu_prov.c", 73);
  if (ctx != ((void *)0))
    ctx->libctx = ossl_prov_ctx_get0_libctx((provctx));
  return ctx;
}

c_fn static void mu_freectx(void * vctx) {
  MU_CTX * ctx = (MU_CTX *)vctx;
  CRYPTO_free(ctx->propq, "providers/implementations/digests/ml_dsa_mu_prov.c", 83);
  EVP_MD_free(ctx->md);
  EVP_MD_CTX_free(ctx->mdctx);
  CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/digests/ml_dsa_mu_prov.c", 86);
}

c_fn static void * mu_dupctx(void * ctx) {
  MU_CTX * src = (MU_CTX *)ctx;
  MU_CTX * dst = ossl_prov_is_running() ? CRYPTO_malloc((sizeof((*dst))), "providers/implementations/digests/ml_dsa_mu_prov.c", 92) : ((void *)0);
  if (dst == ((void *)0))
    return ((void *)0);
  *dst = *src;
  dst->mdctx = ((void *)0);
  dst->propq = ((void *)0);
  dst->md = ((void *)0);
  if (src->md != ((void *)0)) {
    if (!EVP_MD_up_ref(src->md))
      goto err;
    dst->md = src->md;
  }
  if (src->mdctx != ((void *)0)) {
    dst->mdctx = EVP_MD_CTX_new();
    if (dst->mdctx == ((void *)0) || !EVP_MD_CTX_copy_ex(dst->mdctx, src->mdctx))
      goto err;
  }
  if (src->propq != ((void *)0)) {
    dst->propq = CRYPTO_strdup(src->propq, "providers/implementations/digests/ml_dsa_mu_prov.c", 112);
    if (dst->propq == ((void *)0))
      goto err;
  }
  return dst;
  err:
  mu_freectx(dst);
  return ((void *)0);
}

c_fn static int mu_init(void * vctx, const OSSL_PARAM * params) {
  MU_CTX * ctx = (MU_CTX *)vctx;
  if (__builtin_expect(!!(!ossl_prov_is_running()), 0))
    return 0;
  if (ctx->mdctx != ((void *)0) && !EVP_MD_CTX_reset(ctx->mdctx))
    return 0;
  ctx->remaining = ctx->digest_len;
  return mu_set_ctx_params(vctx, params);
}

c_fn static int mu_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, (1600 - 256 * 2) / 8, 64, (2));
}

c_fn static const OSSL_PARAM * mu_settable_ctx_params(void * ctx, void * provctx) {
  return ml_dsa_mu_set_ctx_params_list;
}

c_fn static int set_property_query(MU_CTX * ctx, const char * propq) {
  CRYPTO_free(ctx->propq, "providers/implementations/digests/ml_dsa_mu_prov.c", 149);
  ctx->propq = ((void *)0);
  if (propq != ((void *)0)) {
    ctx->propq = CRYPTO_strdup(propq, "providers/implementations/digests/ml_dsa_mu_prov.c", 152);
    if (ctx->propq == ((void *)0))
      return 0;
  }
  return 1;
}

c_fn static EVP_MD * shake_digest(MU_CTX * ctx) {
  if (ctx->md == ((void *)0))
    ctx->md = EVP_MD_fetch(ctx->libctx, "SHAKE256", ctx->propq);
  return ctx->md;
}

c_fn static int digest_public_key(MU_CTX * ctx, const uint8_t * pub, size_t publen) {
  int ret;
  EVP_MD * md;
  EVP_MD_CTX * mdctx;
  if (publen != 1312 && publen != 1952 && publen != 2592) {
    (ERR_new(), ERR_set_debug("providers/implementations/digests/ml_dsa_mu_prov.c", 175, __func__), ERR_set_error)((57), (105), ((void *)0));
    return 0;
  }
  md = shake_digest(ctx);
  if (md == ((void *)0))
    return 0;
  mdctx = EVP_MD_CTX_new();
  if (mdctx == ((void *)0))
    return 0;
  ret = EVP_DigestInit_ex(mdctx, md, ((void *)0)) && EVP_DigestUpdate(mdctx, pub, publen) && EVP_DigestFinalXOF(mdctx, ctx->tr, (sizeof((ctx->tr))));
  EVP_MD_CTX_free(mdctx);
  return ret;
}

c_fn static int mu_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  MU_CTX * ctx = (MU_CTX *)vctx;
  struct ml_dsa_mu_set_ctx_params_st p;
  if (ctx == ((void *)0) || !ml_dsa_mu_set_ctx_params_decoder(params, &p))
    return 0;
  if (p.ctx != ((void *)0)) {
    void * vp = ctx->context;
    if (!OSSL_PARAM_get_octet_string(p.ctx, &vp, (sizeof((ctx->context))), &(ctx->context_len))) {
      ctx->context_len = 0;
      return 0;
    }
  }
  if (p.propq != ((void *)0)) {
    if (p.propq->data_type != 4 || !set_property_query(ctx, p.propq->data))
      return 0;
  }
  if (p.pubkey != ((void *)0)) {
    if (p.pubkey->data_type != 5)
      return 0;
    if (!digest_public_key(ctx, p.pubkey->data, p.pubkey->data_size))
      return 0;
    ctx->keylen = p.pubkey->data_size;
  }
  if (p.digestname != ((void *)0)) {
    int ret;
    if (p.digestname->data_type != 4)
      return 0;
    ret = ossl_der_oid_pq_dsa_prehash_digest(p.digestname->data, &ctx->oid, &ctx->oid_len, &ctx->digest_len);
    if (ret)
      ctx->remaining = ctx->digest_len;
    else
      (ERR_new(), ERR_set_debug("providers/implementations/digests/ml_dsa_mu_prov.c", 232, __func__), ERR_set_error)(57, 122, "%s is not supported", p.digestname->data);
    return ret;
  }
  return 1;
}

c_fn static const OSSL_PARAM * mu_gettable_ctx_params(void * ctx, void * provctx) {
  return ml_dsa_mu_get_ctx_params_list;
}

c_fn static int mu_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  MU_CTX * ctx = (MU_CTX *)vctx;
  struct ml_dsa_mu_get_ctx_params_st p;
  if (ctx == ((void *)0) || !ml_dsa_mu_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.xoflen != ((void *)0) || p.size != ((void *)0)) {
    size_t xoflen = 64;
    if (p.size != ((void *)0) && !OSSL_PARAM_set_size_t(p.size, xoflen)) {
      (ERR_new(), ERR_set_debug("providers/implementations/digests/ml_dsa_mu_prov.c", 258, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (p.xoflen != ((void *)0) && !OSSL_PARAM_set_size_t(p.xoflen, xoflen)) {
      (ERR_new(), ERR_set_debug("providers/implementations/digests/ml_dsa_mu_prov.c", 262, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_fn static int check_init(MU_CTX * ctx) {
  if (ctx->mdctx == ((void *)0)) {
    EVP_MD * md = shake_digest(ctx);
    if (md == ((void *)0))
      return 0;
    if (ctx->keylen == 0) {
      (ERR_new(), ERR_set_debug("providers/implementations/digests/ml_dsa_mu_prov.c", 277, __func__), ERR_set_error)((57), (128), ((void *)0));
      return 0;
    }
    ctx->mdctx = ossl_ml_dsa_mu_init_int(md, ctx->tr, (sizeof((ctx->tr))), 1, ctx->oid_len != 0, ctx->context, ctx->context_len);
    if (ctx->mdctx == ((void *)0))
      return 0;
    if (!ossl_ml_dsa_mu_update(ctx->mdctx, ctx->oid, ctx->oid_len))
      return 0;
  }
  return 1;
}

c_fn static int mu_update(void * vctx, const unsigned char * in, size_t inlen) {
  MU_CTX * ctx = (MU_CTX *)vctx;
  int ret;
  if (ctx->oid_len > 0) {
    if (inlen > ctx->remaining) {
      (ERR_new(), ERR_set_debug("providers/implementations/digests/ml_dsa_mu_prov.c", 298, __func__), ERR_set_error)((57), (115), ((void *)0));
      return 0;
    }
    ctx->remaining -= inlen;
  }
  ret = check_init(ctx) && ossl_ml_dsa_mu_update(ctx->mdctx, in, inlen);
  return ret;
}

c_fn static int mu_final(void * vctx, uint8_t * out, size_t * outl, size_t outsz) {
  MU_CTX * ctx = (MU_CTX *)vctx;
  size_t len = 64;
  if (__builtin_expect(!!(!ossl_prov_is_running()), 0))
    return 0;
  if (out == ((void *)0)) {
    if (outl == ((void *)0))
      return 0;
  } else
    if (outsz > 0) {
      if (outsz < len)
        return 0;
      if (ctx->remaining != 0 || !check_init(ctx))
        return 0;
      if (!ossl_ml_dsa_mu_finalize(ctx->mdctx, out, len))
        return 0;
    }
  *outl = len;
  return 1;
}

c_global const OSSL_DISPATCH ossl_ml_dsa_mu_functions[13] = {
  { 1, (void (*)(void))mu_newctx }, { 2, (void (*)(void))mu_init }, { 3, (void (*)(void))mu_update }, { 4, (void (*)(void))mu_final }, { 6, (void (*)(void))mu_freectx }, { 7, (void (*)(void))mu_dupctx }, { 9, (void (*)(void))mu_set_ctx_params }, { 12, (void (*)(void))mu_settable_ctx_params },
  { 10, (void (*)(void))mu_get_ctx_params }, { 13, (void (*)(void))mu_gettable_ctx_params }, { 8, (void (*)(void))mu_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsDigests.MlDsaMuProv
