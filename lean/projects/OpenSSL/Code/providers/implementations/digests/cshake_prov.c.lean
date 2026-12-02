import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsDigests.CshakeProv

open C99

c_tu_begin sourceTU "providers/implementations/digests/cshake_prov.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_pp "extern unsigned long strlen(const char *) __attribute__((nothrow, pure, nonnull(1)));"
c_proto extern unsigned long strlen(const char * __s);

c_typedef unsigned char __uint8_t;

c_typedef __uint8_t uint8_t;

c_fwd struct evp_md_st;

c_typedef struct evp_md_st EVP_MD;

c_fwd struct evp_md_ctx_st;

c_typedef struct evp_md_ctx_st EVP_MD_CTX;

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

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto char * CRYPTO_strdup(const char * str, const char * file, int line);

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto OSSL_PARAM OSSL_PARAM_construct_size_t(const char * key, size_t * buf);

c_proto OSSL_PARAM OSSL_PARAM_construct_end(void);

c_proto int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_typedef_fn int OSSL_FUNC_core_get_params_fn(const OSSL_CORE_HANDLE *, OSSL_PARAM *);

c_typedef_fn void * OSSL_FUNC_digest_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_digest_init_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_digest_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_digest_squeeze_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn void OSSL_FUNC_digest_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_digest_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_digest_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_gettable_ctx_params_fn(void *, void *);

c_fwd struct bio_method_st;

c_typedef struct bio_method_st BIO_METHOD;

c_proto int EVP_MD_is_a(const EVP_MD * md, const char * name);

c_proto int EVP_MD_CTX_get_size_ex(const EVP_MD_CTX * ctx);

c_proto int EVP_MD_CTX_set_params(EVP_MD_CTX * ctx, const OSSL_PARAM * params);

c_proto EVP_MD_CTX * EVP_MD_CTX_new(void);

c_proto void EVP_MD_CTX_free(EVP_MD_CTX * ctx);

c_proto int EVP_MD_CTX_copy_ex(EVP_MD_CTX * out, const EVP_MD_CTX * in);

c_proto int EVP_DigestInit_ex2(EVP_MD_CTX * ctx, const EVP_MD * type, const OSSL_PARAM * params);

c_proto int EVP_DigestUpdate(EVP_MD_CTX * ctx, const void * d, size_t cnt);

c_proto int EVP_DigestFinal_ex(EVP_MD_CTX * ctx, unsigned char * md, unsigned int * s);

c_proto int EVP_DigestSqueeze(EVP_MD_CTX * ctx, unsigned char * out, size_t outlen);

c_proto EVP_MD * EVP_MD_fetch(OSSL_LIB_CTX * ctx, const char * algorithm, const char * properties);

c_proto int EVP_MD_up_ref(EVP_MD * md);

c_proto void EVP_MD_free(EVP_MD * md);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_global extern const char *const OSSL_DIGEST_PARAM_customization;

c_global extern const char *const OSSL_DIGEST_PARAM_function_name;

c_global extern const char *const OSSL_DIGEST_PARAM_properties;

c_global extern const char *const OSSL_DIGEST_PARAM_size;

c_global extern const char *const OSSL_DIGEST_PARAM_xoflen;

c_proto int ossl_sp800_185_encode_string(unsigned char * out, size_t out_max_len, size_t * out_len, const unsigned char * in, size_t in_len);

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

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM cshake_set_ctx_params_list[6] = { { (("xoflen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("function-name")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("customization")), (4), ((((void *)0))), (0), ((size_t)-1) }, { (("properties")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct cshake_set_ctx_params_st {
  OSSL_PARAM * custom;
  OSSL_PARAM * func;
  OSSL_PARAM * propq;
  OSSL_PARAM * xoflen;
};

c_pp "__attribute__((unused))"
c_fn static int cshake_set_ctx_params_decoder(const OSSL_PARAM * p, struct cshake_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_DIGEST_PARAM_customization ? 2159 : s == OSSL_DIGEST_PARAM_function_name ? 2173 : s == OSSL_DIGEST_PARAM_properties ? 1599 : s == OSSL_DIGEST_PARAM_size ? 2294 : s == OSSL_DIGEST_PARAM_xoflen ? 3844 : -1) {
        default:
          break;
        case 2159:
          goto ossl_digest_param_customization;
        case 2173:
          goto ossl_digest_param_function_name;
        case 1599:
          goto ossl_digest_param_properties;
        case 2294:
          goto ossl_digest_param_size;
        case 3844:
          goto ossl_digest_param_xoflen;
        }
      switch (s[0]) {
      default:
        break;
      case 'c':
        if (__builtin_expect(!!(strcmp("ustomization", s + 1) == 0), 1)) {
          ossl_digest_param_customization:
          if (__builtin_expect(!!(r->custom != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/digests/cshake_prov.inc", 77, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->custom = (OSSL_PARAM *)p;
        }
      break;
      case 'f':
        if (__builtin_expect(!!(strcmp("unction-name", s + 1) == 0), 1)) {
          ossl_digest_param_function_name:
          if (__builtin_expect(!!(r->func != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/digests/cshake_prov.inc", 89, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->func = (OSSL_PARAM *)p;
        }
      break;
      case 'p':
        if (__builtin_expect(!!(strcmp("roperties", s + 1) == 0), 1)) {
          ossl_digest_param_properties:
          if (__builtin_expect(!!(r->propq != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/digests/cshake_prov.inc", 101, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->propq = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("ize", s + 1) == 0), 1)) {
          ossl_digest_param_size:
          if (__builtin_expect(!!(r->xoflen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/digests/cshake_prov.inc", 113, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->xoflen = (OSSL_PARAM *)p;
        }
      break;
      case 'x':
        if (__builtin_expect(!!(strcmp("oflen", s + 1) == 0), 1)) {
          ossl_digest_param_xoflen:
          if (__builtin_expect(!!(r->xoflen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/digests/cshake_prov.inc", 125, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->xoflen = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM cshake_get_ctx_params_list[3] = { { (("xoflen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct cshake_get_ctx_params_st {
  OSSL_PARAM * size;
  OSSL_PARAM * xoflen;
};

c_pp "__attribute__((unused))"
c_fn static int cshake_get_ctx_params_decoder(const OSSL_PARAM * p, struct cshake_get_ctx_params_st * r) {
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
            (ERR_new(), ERR_set_debug("./providers/implementations/digests/cshake_prov.inc", 202, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->size = (OSSL_PARAM *)p;
        }
      break;
      case 'x':
        if (__builtin_expect(!!(strcmp("oflen", s + 1) == 0), 1)) {
          ossl_digest_param_xoflen:
          if (__builtin_expect(!!(r->xoflen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/digests/cshake_prov.inc", 214, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->xoflen = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_struct cshake_ctx_st {
  OSSL_LIB_CTX * libctx;
  char * propq;
  EVP_MD_CTX * mdctx;
  EVP_MD * md;
  const uint8_t * func;
  uint8_t custom[516];
  size_t funclen;
  size_t customlen;
  size_t bitlen;
  size_t xoflen;
  int inited;
};

c_typedef struct cshake_ctx_st CSHAKE_CTX;

c_proto static void cshake_freectx(void * arg0);

c_proto static void * cshake_dupctx(void * arg0);

c_proto static int cshake_init(void * arg0, const OSSL_PARAM * arg1);

c_proto static int cshake_update(void * arg0, const unsigned char * arg1, size_t arg2);

c_proto static int cshake_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto static int cshake_squeeze(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto static int cshake_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * cshake_settable_ctx_params(void * arg0, void * arg1);

c_proto static int cshake_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * cshake_gettable_ctx_params(void * arg0, void * arg1);

c_struct name_encode_map_st {
  const char * name;
  const uint8_t * encoding;
  size_t encodinglen;
};

c_typedef struct name_encode_map_st NAME_ENCODE_MAP;

c_global static const unsigned char empty_encoded_string[2] = { 1, 0 };

c_global static const unsigned char kmac_encoded_string[6] = { 1, 32, 75, 77, 65, 67 };

c_global static const unsigned char tuplehash_encoded_string[11] = {
  1, 72, 84, 117, 112, 108, 101, 72,
  97, 115, 104
};

c_global static const unsigned char parallelhash_encoded_string[14] = {
  1, 96, 80, 97, 114, 97, 108, 108,
  101, 108, 72, 97, 115, 104
};

c_fn static int cshake_set_func_encode_string(const char * in, const uint8_t * * out, size_t * outlen) {
  static NAME_ENCODE_MAP functionNameMap[5] = { { "", empty_encoded_string, (sizeof((empty_encoded_string))) }, { "KMAC", kmac_encoded_string, (sizeof((kmac_encoded_string))) }, { "TupleHash", tuplehash_encoded_string, (sizeof((tuplehash_encoded_string))) }, { "ParallelHash", parallelhash_encoded_string, (sizeof((parallelhash_encoded_string))) }, { ((void *)0), ((void *)0), 0 } };
  *out = ((void *)0);
  *outlen = 0;
  if (in == ((void *)0) || in[0] == 0)
    return 1;
  {
    int i = 1;
    for (; functionNameMap[i].name != ((void *)0); ++i) {
      if (functionNameMap[i].name[0] == in[0]) {
        if (OPENSSL_strcasecmp(functionNameMap[i].name, in) == 0) {
          *out = functionNameMap[i].encoding;
          *outlen = functionNameMap[i].encodinglen;
          return 1;
        }
        return 0;
      }
    }
  }
  return 0;
}

c_fn static int cshake_set_encode_string(const char * in, uint8_t * out, size_t outmax, size_t * outlen) {
  size_t inlen;
  if (*outlen != 0)
    OPENSSL_cleanse(out, outmax);
  *outlen = 0;
  if (in == ((void *)0))
    return 1;
  inlen = strlen(in);
  if (inlen == 0)
    return 1;
  if (inlen > 512)
    return 0;
  return ossl_sp800_185_encode_string(out, outmax, outlen, (const unsigned char *)in, inlen);
}

c_fn static int cshake_set_xoflen(CSHAKE_CTX * ctx, size_t xoflen) {
  OSSL_PARAM params[2];
  params[0] = OSSL_PARAM_construct_size_t(OSSL_DIGEST_PARAM_xoflen, &xoflen);
  params[1] = OSSL_PARAM_construct_end();
  ctx->xoflen = xoflen;
  if (ctx->md != ((void *)0))
    return EVP_MD_CTX_set_params(ctx->mdctx, params);
  return 1;
}

c_fn static int cshake_set_shake_mode(CSHAKE_CTX * ctx, int shake) {
  OSSL_PARAM params[2];
  const char * name;
  if (shake)
    name = (ctx->bitlen == 128 ? "SHAKE128" : "SHAKE256");
  else
    name = (ctx->bitlen == 128 ? "CSHAKE-KECCAK-128" : "CSHAKE-KECCAK-256");
  if (ctx->md == ((void *)0) || !EVP_MD_is_a(ctx->md, name)) {
    ctx->md = EVP_MD_fetch(ctx->libctx, name, ctx->propq);
    if (ctx->md == ((void *)0))
      return 0;
  }
  params[0] = OSSL_PARAM_construct_size_t(OSSL_DIGEST_PARAM_xoflen, &ctx->xoflen);
  params[1] = OSSL_PARAM_construct_end();
  return EVP_DigestInit_ex2(ctx->mdctx, ctx->md, params);
}

c_fn static void * cshake_newctx(void * provctx, size_t bitlen) {
  CSHAKE_CTX * ctx;
  if (__builtin_expect(!!(!ossl_prov_is_running()), 0))
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/digests/cshake_prov.c", 208);
  if (ctx != ((void *)0)) {
    ctx->mdctx = EVP_MD_CTX_new();
    if (ctx->mdctx == ((void *)0)) {
      CRYPTO_free(ctx, "providers/implementations/digests/cshake_prov.c", 212);
      return ((void *)0);
    }
    ctx->bitlen = bitlen;
    ctx->libctx = ossl_prov_ctx_get0_libctx((provctx));
  }
  return ctx;
}

c_fn static void cshake_freectx(void * vctx) {
  CSHAKE_CTX * ctx = (CSHAKE_CTX *)vctx;
  CRYPTO_free(ctx->propq, "providers/implementations/digests/cshake_prov.c", 225);
  EVP_MD_free(ctx->md);
  EVP_MD_CTX_free((ctx->mdctx));
  CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/digests/cshake_prov.c", 228);
}

c_fn static void * cshake_dupctx(void * ctx) {
  CSHAKE_CTX * src = (CSHAKE_CTX *)ctx;
  CSHAKE_CTX * ret = ossl_prov_is_running() ? CRYPTO_malloc((sizeof((*ret))), "providers/implementations/digests/cshake_prov.c", 234) : ((void *)0);
  if (ret != ((void *)0)) {
    *ret = *src;
    ret->md = ((void *)0);
    ret->mdctx = ((void *)0);
    ret->propq = ((void *)0);
    if (src->md != ((void *)0) && !EVP_MD_up_ref(src->md))
      goto err;
    ret->md = src->md;
    if (src->mdctx != ((void *)0)) {
      ret->mdctx = EVP_MD_CTX_new();
      if (ret->mdctx == ((void *)0) || !EVP_MD_CTX_copy_ex(ret->mdctx, src->mdctx))
        goto err;
    }
    if (src->propq != ((void *)0)) {
      ret->propq = CRYPTO_strdup(src->propq, "providers/implementations/digests/cshake_prov.c", 254);
      if (ret->propq == ((void *)0))
        goto err;
    }
  }
  return ret;
  err:
  cshake_freectx(ret);
  return ((void *)0);
}

c_fn static int cshake_init(void * vctx, const OSSL_PARAM * params) {
  CSHAKE_CTX * ctx = (CSHAKE_CTX *)vctx;
  if (__builtin_expect(!!(!ossl_prov_is_running()), 0))
    return 0;
  ctx->inited = 0;
  ctx->xoflen = (ctx->bitlen == 128) ? 32 : 64;
  if (!cshake_set_func_encode_string(((void *)0), &ctx->func, &ctx->funclen) || !cshake_set_encode_string(((void *)0), ctx->custom, (sizeof((ctx->custom))), &ctx->customlen))
    return 0;
  return cshake_set_ctx_params(vctx, params);
}

c_fn static const OSSL_PARAM * cshake_settable_ctx_params(void * ctx, void * provctx) {
  return cshake_set_ctx_params_list;
}

c_fn static int set_property_query(CSHAKE_CTX * ctx, const char * propq) {
  CRYPTO_free(ctx->propq, "providers/implementations/digests/cshake_prov.c", 288);
  ctx->propq = ((void *)0);
  if (propq != ((void *)0)) {
    ctx->propq = CRYPTO_strdup(propq, "providers/implementations/digests/cshake_prov.c", 291);
    if (ctx->propq == ((void *)0))
      return 0;
  }
  return 1;
}

c_fn static int cshake_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  CSHAKE_CTX * ctx = (CSHAKE_CTX *)vctx;
  struct cshake_set_ctx_params_st p;
  if (ctx == ((void *)0) || !cshake_set_ctx_params_decoder(params, &p))
    return 0;
  if (p.xoflen != ((void *)0)) {
    size_t xoflen;
    if (!OSSL_PARAM_get_size_t(p.xoflen, &xoflen) || !cshake_set_xoflen(ctx, xoflen)) {
      (ERR_new(), ERR_set_debug("providers/implementations/digests/cshake_prov.c", 311, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
  }
  if (p.func != ((void *)0)) {
    if (p.func->data_type != 4)
      return 0;
    if (!cshake_set_func_encode_string(p.func->data, &ctx->func, &ctx->funclen)) {
      (ERR_new(), ERR_set_debug("providers/implementations/digests/cshake_prov.c", 319, __func__), ERR_set_error)((57), (258), ((void *)0));
      return 0;
    }
  }
  if (p.custom != ((void *)0)) {
    if (p.custom->data_type != 4)
      return 0;
    if (!cshake_set_encode_string(p.custom->data, ctx->custom, (sizeof((ctx->custom))), &ctx->customlen))
      return 0;
  }
  if (p.propq != ((void *)0)) {
    if (p.propq->data_type != 4 || !set_property_query(ctx, p.propq->data))
      return 0;
  }
  return 1;
}

c_fn static int cshake_absorb_bytepad_strings(CSHAKE_CTX * ctx) {
  const uint8_t zeros[168] = { 0 };
  uint8_t bytepad_header[2] = { 1, 0 };
  const uint8_t * n = ctx->func;
  const uint8_t * s = ctx->custom;
  size_t nlen = ctx->funclen;
  size_t slen = ctx->customlen;
  size_t zlen;
  size_t w = (1600 - ctx->bitlen * 2) / 8;
  bytepad_header[1] = (uint8_t)w;
  if (nlen == 0) {
    n = empty_encoded_string;
    nlen = (sizeof((empty_encoded_string)));
  }
  if (slen == 0) {
    s = empty_encoded_string;
    slen = (sizeof((empty_encoded_string)));
  }
  zlen = (((sizeof((bytepad_header))) + nlen + slen) % w);
  if (zlen != 0)
    zlen = w - zlen;
  return EVP_DigestUpdate(ctx->mdctx, bytepad_header, (sizeof((bytepad_header)))) && EVP_DigestUpdate(ctx->mdctx, n, nlen) && EVP_DigestUpdate(ctx->mdctx, s, slen) && EVP_DigestUpdate(ctx->mdctx, zeros, zlen);
}

c_fn static int check_init(CSHAKE_CTX * ctx) {
  if (ctx->inited == 0) {
    if (ctx->funclen != 0 || ctx->customlen != 0) {
      if (!cshake_set_shake_mode(ctx, 0) || !cshake_absorb_bytepad_strings(ctx))
        return 0;
    } else {
      if (!cshake_set_shake_mode(ctx, 1))
        return 0;
    }
    ctx->inited = 1;
  }
  return 1;
}

c_fn static int cshake_update(void * vctx, const unsigned char * in, size_t inlen) {
  CSHAKE_CTX * ctx = (CSHAKE_CTX *)vctx;
  return check_init(ctx) && EVP_DigestUpdate(ctx->mdctx, in, inlen);
}

c_fn static int cshake_final(void * vctx, uint8_t * out, size_t * outl, size_t outsz) {
  CSHAKE_CTX * ctx = (CSHAKE_CTX *)vctx;
  unsigned int der = (unsigned int)(*outl);
  int ret = 1;
  if (__builtin_expect(!!(!ossl_prov_is_running()), 0))
    return 0;
  if (outsz > 0)
    ret = check_init(ctx) && EVP_DigestFinal_ex(ctx->mdctx, out, &der);
  *outl = der;
  return ret;
}

c_fn static int cshake_squeeze(void * vctx, uint8_t * out, size_t * outl, size_t outsz) {
  CSHAKE_CTX * ctx = (CSHAKE_CTX *)vctx;
  int ret = 1;
  if (__builtin_expect(!!(!ossl_prov_is_running()), 0))
    return 0;
  if (outsz > 0)
    ret = check_init(ctx) && EVP_DigestSqueeze(ctx->mdctx, out, outsz);
  if (ret && outl != ((void *)0))
    *outl = outsz;
  return ret;
}

c_fn static const OSSL_PARAM * cshake_gettable_ctx_params(void * ctx, void * provctx) {
  return cshake_get_ctx_params_list;
}

c_fn static int cshake_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  CSHAKE_CTX * ctx = (CSHAKE_CTX *)vctx;
  struct cshake_get_ctx_params_st p;
  if (ctx == ((void *)0) || !cshake_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.xoflen != ((void *)0) || p.size != ((void *)0)) {
    size_t xoflen = ctx->xoflen;
    if (ctx->md != ((void *)0))
      xoflen = EVP_MD_CTX_get_size_ex(ctx->mdctx);
    if (p.size != ((void *)0) && !OSSL_PARAM_set_size_t(p.size, xoflen)) {
      (ERR_new(), ERR_set_debug("providers/implementations/digests/cshake_prov.c", 467, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (p.xoflen != ((void *)0) && !OSSL_PARAM_set_size_t(p.xoflen, xoflen)) {
      (ERR_new(), ERR_set_debug("providers/implementations/digests/cshake_prov.c", 471, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_proto static void * cshake_128_newctx(void * arg0);

c_fn static void * cshake_128_newctx(void * provctx) {
  return cshake_newctx(provctx, 128);
}

c_proto static int cshake_128_get_params(OSSL_PARAM * arg0);

c_fn static int cshake_128_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, (1600 - 128 * 2) / 8, 2 * (128 / 8), (1 | 2));
}

c_global const OSSL_DISPATCH ossl_cshake_128_functions[14] = {
  { 1, (void (*)(void))cshake_128_newctx }, { 2, (void (*)(void))cshake_init }, { 3, (void (*)(void))cshake_update }, { 4, (void (*)(void))cshake_final }, { 14, (void (*)(void))cshake_squeeze }, { 6, (void (*)(void))cshake_freectx }, { 7, (void (*)(void))cshake_dupctx }, { 9, (void (*)(void))cshake_set_ctx_params },
  { 12, (void (*)(void))cshake_settable_ctx_params }, { 10, (void (*)(void))cshake_get_ctx_params }, { 13, (void (*)(void))cshake_gettable_ctx_params }, { 8, (void (*)(void))cshake_128_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params }, { 0, ((void *)0) }
};

c_proto static void * cshake_256_newctx(void * arg0);

c_fn static void * cshake_256_newctx(void * provctx) {
  return cshake_newctx(provctx, 256);
}

c_proto static int cshake_256_get_params(OSSL_PARAM * arg0);

c_fn static int cshake_256_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, (1600 - 256 * 2) / 8, 2 * (256 / 8), (1 | 2));
}

c_global const OSSL_DISPATCH ossl_cshake_256_functions[14] = {
  { 1, (void (*)(void))cshake_256_newctx }, { 2, (void (*)(void))cshake_init }, { 3, (void (*)(void))cshake_update }, { 4, (void (*)(void))cshake_final }, { 14, (void (*)(void))cshake_squeeze }, { 6, (void (*)(void))cshake_freectx }, { 7, (void (*)(void))cshake_dupctx }, { 9, (void (*)(void))cshake_set_ctx_params },
  { 12, (void (*)(void))cshake_settable_ctx_params }, { 10, (void (*)(void))cshake_get_ctx_params }, { 13, (void (*)(void))cshake_gettable_ctx_params }, { 8, (void (*)(void))cshake_256_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsDigests.CshakeProv
