import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsDigests.Blake2Prov

open C99

c_tu_begin sourceTU "providers/implementations/digests/blake2_prov.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_fwd struct ossl_dispatch_st;

c_typedef struct ossl_dispatch_st OSSL_DISPATCH;

c_fwd struct ossl_param_st;

c_typedef struct ossl_param_st OSSL_PARAM;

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

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_global extern const char *const OSSL_DIGEST_PARAM_size;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_uint(const OSSL_PARAM * p, unsigned int * val);

c_proto int OSSL_PARAM_set_uint(OSSL_PARAM * p, unsigned int val);

c_typedef_fn void * OSSL_FUNC_digest_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_digest_init_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn void OSSL_FUNC_digest_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_digest_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_digest_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_gettable_ctx_params_fn(void *, void *);

c_struct blake2s_param_st {
  uint8_t digest_length;
  uint8_t key_length;
  uint8_t fanout;
  uint8_t depth;
  uint8_t leaf_length[4];
  uint8_t node_offset[6];
  uint8_t node_depth;
  uint8_t inner_length;
  uint8_t salt[8];
  uint8_t personal[8];
};

c_typedef struct blake2s_param_st BLAKE2S_PARAM;

c_struct blake2s_ctx_st {
  uint32_t h[8];
  uint32_t t[2];
  uint32_t f[2];
  uint8_t buf[64];
  size_t buflen;
  size_t outlen;
};

c_struct blake2b_param_st {
  uint8_t digest_length;
  uint8_t key_length;
  uint8_t fanout;
  uint8_t depth;
  uint8_t leaf_length[4];
  uint8_t node_offset[8];
  uint8_t node_depth;
  uint8_t inner_length;
  uint8_t reserved[14];
  uint8_t salt[16];
  uint8_t personal[16];
};

c_typedef struct blake2b_param_st BLAKE2B_PARAM;

c_struct blake2b_ctx_st {
  uint64_t h[8];
  uint64_t t[2];
  uint64_t f[2];
  uint8_t buf[128];
  size_t buflen;
  size_t outlen;
};

c_typedef struct blake2s_ctx_st BLAKE2S_CTX;

c_typedef struct blake2b_ctx_st BLAKE2B_CTX;

c_struct blake2b_md_data_st {
  BLAKE2B_CTX ctx;
  BLAKE2B_PARAM params;
};

c_struct blake2s_md_data_st {
  BLAKE2S_CTX ctx;
  BLAKE2S_PARAM params;
};

c_proto int ossl_blake2b_init(BLAKE2B_CTX * c, const BLAKE2B_PARAM * P);

c_proto int ossl_blake2b_update(BLAKE2B_CTX * c, const void * data, size_t datalen);

c_proto int ossl_blake2b_final(unsigned char * md, BLAKE2B_CTX * c);

c_proto int ossl_blake2b_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto int ossl_blake2b_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto void ossl_blake2b_param_init(BLAKE2B_PARAM * P);

c_proto void ossl_blake2b_param_set_digest_length(BLAKE2B_PARAM * P, uint8_t outlen);

c_proto int ossl_blake2s_init(BLAKE2S_CTX * c, const BLAKE2S_PARAM * P);

c_proto int ossl_blake2s_update(BLAKE2S_CTX * c, const void * data, size_t datalen);

c_proto int ossl_blake2s_final(unsigned char * md, BLAKE2S_CTX * c);

c_proto void ossl_blake2s_param_init(BLAKE2S_PARAM * P);

c_proto void ossl_blake2s_param_set_digest_length(BLAKE2S_PARAM * P, uint8_t outlen);

c_proto int ossl_blake2s_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto int ossl_blake2s_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto int ossl_prov_is_running(void);

c_proto const OSSL_PARAM * ossl_digest_default_gettable_params(void * provctx);

c_proto int ossl_digest_default_get_params(OSSL_PARAM * params, size_t blksz, size_t paramsz, unsigned long flags);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM blake_get_ctx_params_list[2] = { { (("size")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct blake_get_ctx_params_st {
  OSSL_PARAM * size;
};

c_pp "__attribute__((unused))"
c_fn static int blake_get_ctx_params_decoder(const OSSL_PARAM * p, struct blake_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_DIGEST_PARAM_size ? 2294 : -1) {
        default:
          break;
        case 2294:
          goto ossl_digest_param_size;
        }
      if (__builtin_expect(!!(strcmp("size", s + 0) == 0), 1)) {
        ossl_digest_param_size:
        if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
          (ERR_new(), ERR_set_debug("./providers/implementations/digests/blake2_prov.inc", 55, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->size = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM blake_set_ctx_params_list[2] = { { (("size")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct blake_set_ctx_params_st {
  OSSL_PARAM * size;
};

c_pp "__attribute__((unused))"
c_fn static int blake_set_ctx_params_decoder(const OSSL_PARAM * p, struct blake_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_DIGEST_PARAM_size ? 2294 : -1) {
        default:
          break;
        case 2294:
          goto ossl_digest_param_size;
        }
      if (__builtin_expect(!!(strcmp("size", s + 0) == 0), 1)) {
        ossl_digest_param_size:
        if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
          (ERR_new(), ERR_set_debug("./providers/implementations/digests/blake2_prov.inc", 102, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->size = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_proto static const OSSL_PARAM * blake_gettable_ctx_params(void * arg0, void * arg1);

c_proto static const OSSL_PARAM * blake_settable_ctx_params(void * arg0, void * arg1);

c_fn static const OSSL_PARAM * blake_gettable_ctx_params(void * ctx, void * pctx) {
  return blake_get_ctx_params_list;
}

c_fn static const OSSL_PARAM * blake_settable_ctx_params(void * ctx, void * pctx) {
  return blake_set_ctx_params_list;
}

c_fn int ossl_blake2s_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  struct blake2s_md_data_st * mdctx = vctx;
  struct blake_get_ctx_params_st p;
  BLAKE2S_CTX * ctx = &mdctx->ctx;
  if (ctx == ((void *)0) || !blake_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.size != ((void *)0) && !OSSL_PARAM_set_uint(p.size, (unsigned int)mdctx->params.digest_length)) {
    (ERR_new(), ERR_set_debug("providers/implementations/digests/blake2_prov.c", 192, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int ossl_blake2s_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  unsigned int size;
  struct blake2s_md_data_st * mdctx = vctx;
  struct blake_set_ctx_params_st p;
  BLAKE2S_CTX * ctx = &mdctx->ctx;
  if (ctx == ((void *)0) || !blake_set_ctx_params_decoder(params, &p))
    return 0;
  if (p.size != ((void *)0)) {
    if (!OSSL_PARAM_get_uint(p.size, &size)) {
      (ERR_new(), ERR_set_debug("providers/implementations/digests/blake2_prov.c", 192, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (size < 1 || size > 32) {
      (ERR_new(), ERR_set_debug("providers/implementations/digests/blake2_prov.c", 192, __func__), ERR_set_error)((57), (218), ((void *)0));
      return 0;
    }
    ossl_blake2s_param_set_digest_length(&mdctx->params, (uint8_t)size);
  }
  return 1;
}

c_fn static int ossl_blake2s256_init(void * ctx) {
  struct blake2s_md_data_st * mdctx = ctx;
  uint8_t digest_length = mdctx->params.digest_length;
  ossl_blake2s_param_init(&mdctx->params);
  if (digest_length != 0)
    mdctx->params.digest_length = digest_length;
  return ossl_blake2s_init(&mdctx->ctx, &mdctx->params);
}

c_proto static int blake2s256_internal_init(void * arg0, const OSSL_PARAM * arg1);

c_proto static void * blake2s256_newctx(void * arg0);

c_proto static void blake2s256_freectx(void * arg0);

c_proto static void * blake2s256_dupctx(void * arg0);

c_proto static int blake2s256_internal_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto static int blake2s256_get_params(OSSL_PARAM * arg0);

c_fn static int blake2s256_internal_init(void * ctx, const OSSL_PARAM * params) {
  return ossl_prov_is_running() && ossl_blake2s_set_ctx_params(ctx, params) && ossl_blake2s256_init(ctx);
}

c_fn static void * blake2s256_newctx(void * prov_ctx) {
  struct blake2s_md_data_st * ctx;
  ctx = ossl_prov_is_running() ? CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/digests/blake2_prov.c", 192) : ((void *)0);
  return ctx;
}

c_fn static void blake2s256_freectx(void * vctx) {
  struct blake2s_md_data_st * ctx;
  ctx = (struct blake2s_md_data_st *)vctx;
  CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/digests/blake2_prov.c", 192);
}

c_fn static void * blake2s256_dupctx(void * ctx) {
  struct blake2s_md_data_st * in;
  struct blake2s_md_data_st * ret;
  in = (struct blake2s_md_data_st *)ctx;
  ret = ossl_prov_is_running() ? CRYPTO_malloc((sizeof((*ret))), "providers/implementations/digests/blake2_prov.c", 192) : ((void *)0);
  if (ret != ((void *)0))
    *ret = *in;
  return ret;
}

c_fn static void blake2s256_copyctx(void * voutctx, void * vinctx) {
  struct blake2s_md_data_st * inctx;
  struct blake2s_md_data_st * outctx;
  outctx = (struct blake2s_md_data_st *)voutctx;
  inctx = (struct blake2s_md_data_st *)vinctx;
  *outctx = *inctx;
}

c_fn static int blake2s256_internal_final(void * ctx, unsigned char * out, size_t * outl, size_t outsz) {
  struct blake2s_md_data_st * b_ctx;
  b_ctx = (struct blake2s_md_data_st *)ctx;
  if (!ossl_prov_is_running())
    return 0;
  *outl = b_ctx->ctx.outlen;
  if (outsz == 0)
    return 1;
  if (outsz < *outl) {
    (ERR_new(), ERR_set_debug("providers/implementations/digests/blake2_prov.c", 192, __func__), ERR_set_error)((57), (218), ((void *)0));
    return 0;
  }
  return ossl_blake2s_final(out, ctx);
}

c_fn static int blake2s256_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, 64, 32, 0);
}

c_global const OSSL_DISPATCH ossl_blake2s256_functions[14] = {
  { 1, (void (*)(void))blake2s256_newctx }, { 3, (void (*)(void))ossl_blake2s_update }, { 4, (void (*)(void))blake2s256_internal_final }, { 6, (void (*)(void))blake2s256_freectx }, { 7, (void (*)(void))blake2s256_dupctx }, { 15, (void (*)(void))blake2s256_copyctx }, { 8, (void (*)(void))blake2s256_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params },
  { 2, (void (*)(void))blake2s256_internal_init }, { 13, (void (*)(void))blake_gettable_ctx_params }, { 12, (void (*)(void))blake_settable_ctx_params }, { 10, (void (*)(void))ossl_blake2s_get_ctx_params }, { 9, (void (*)(void))ossl_blake2s_set_ctx_params }, { 0, ((void *)0) }
};

c_fn int ossl_blake2b_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  struct blake2b_md_data_st * mdctx = vctx;
  struct blake_get_ctx_params_st p;
  BLAKE2B_CTX * ctx = &mdctx->ctx;
  if (ctx == ((void *)0) || !blake_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.size != ((void *)0) && !OSSL_PARAM_set_uint(p.size, (unsigned int)mdctx->params.digest_length)) {
    (ERR_new(), ERR_set_debug("providers/implementations/digests/blake2_prov.c", 193, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn int ossl_blake2b_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  unsigned int size;
  struct blake2b_md_data_st * mdctx = vctx;
  struct blake_set_ctx_params_st p;
  BLAKE2B_CTX * ctx = &mdctx->ctx;
  if (ctx == ((void *)0) || !blake_set_ctx_params_decoder(params, &p))
    return 0;
  if (p.size != ((void *)0)) {
    if (!OSSL_PARAM_get_uint(p.size, &size)) {
      (ERR_new(), ERR_set_debug("providers/implementations/digests/blake2_prov.c", 193, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (size < 1 || size > 64) {
      (ERR_new(), ERR_set_debug("providers/implementations/digests/blake2_prov.c", 193, __func__), ERR_set_error)((57), (218), ((void *)0));
      return 0;
    }
    ossl_blake2b_param_set_digest_length(&mdctx->params, (uint8_t)size);
  }
  return 1;
}

c_fn static int ossl_blake2b512_init(void * ctx) {
  struct blake2b_md_data_st * mdctx = ctx;
  uint8_t digest_length = mdctx->params.digest_length;
  ossl_blake2b_param_init(&mdctx->params);
  if (digest_length != 0)
    mdctx->params.digest_length = digest_length;
  return ossl_blake2b_init(&mdctx->ctx, &mdctx->params);
}

c_proto static int blake2b512_internal_init(void * arg0, const OSSL_PARAM * arg1);

c_proto static void * blake2b512_newctx(void * arg0);

c_proto static void blake2b512_freectx(void * arg0);

c_proto static void * blake2b512_dupctx(void * arg0);

c_proto static int blake2b512_internal_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto static int blake2b512_get_params(OSSL_PARAM * arg0);

c_fn static int blake2b512_internal_init(void * ctx, const OSSL_PARAM * params) {
  return ossl_prov_is_running() && ossl_blake2b_set_ctx_params(ctx, params) && ossl_blake2b512_init(ctx);
}

c_fn static void * blake2b512_newctx(void * prov_ctx) {
  struct blake2b_md_data_st * ctx;
  ctx = ossl_prov_is_running() ? CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/digests/blake2_prov.c", 193) : ((void *)0);
  return ctx;
}

c_fn static void blake2b512_freectx(void * vctx) {
  struct blake2b_md_data_st * ctx;
  ctx = (struct blake2b_md_data_st *)vctx;
  CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/digests/blake2_prov.c", 193);
}

c_fn static void * blake2b512_dupctx(void * ctx) {
  struct blake2b_md_data_st * in;
  struct blake2b_md_data_st * ret;
  in = (struct blake2b_md_data_st *)ctx;
  ret = ossl_prov_is_running() ? CRYPTO_malloc((sizeof((*ret))), "providers/implementations/digests/blake2_prov.c", 193) : ((void *)0);
  if (ret != ((void *)0))
    *ret = *in;
  return ret;
}

c_fn static void blake2b512_copyctx(void * voutctx, void * vinctx) {
  struct blake2b_md_data_st * inctx;
  struct blake2b_md_data_st * outctx;
  outctx = (struct blake2b_md_data_st *)voutctx;
  inctx = (struct blake2b_md_data_st *)vinctx;
  *outctx = *inctx;
}

c_fn static int blake2b512_internal_final(void * ctx, unsigned char * out, size_t * outl, size_t outsz) {
  struct blake2b_md_data_st * b_ctx;
  b_ctx = (struct blake2b_md_data_st *)ctx;
  if (!ossl_prov_is_running())
    return 0;
  *outl = b_ctx->ctx.outlen;
  if (outsz == 0)
    return 1;
  if (outsz < *outl) {
    (ERR_new(), ERR_set_debug("providers/implementations/digests/blake2_prov.c", 193, __func__), ERR_set_error)((57), (218), ((void *)0));
    return 0;
  }
  return ossl_blake2b_final(out, ctx);
}

c_fn static int blake2b512_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, 128, 64, 0);
}

c_global const OSSL_DISPATCH ossl_blake2b512_functions[14] = {
  { 1, (void (*)(void))blake2b512_newctx }, { 3, (void (*)(void))ossl_blake2b_update }, { 4, (void (*)(void))blake2b512_internal_final }, { 6, (void (*)(void))blake2b512_freectx }, { 7, (void (*)(void))blake2b512_dupctx }, { 15, (void (*)(void))blake2b512_copyctx }, { 8, (void (*)(void))blake2b512_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params },
  { 2, (void (*)(void))blake2b512_internal_init }, { 13, (void (*)(void))blake_gettable_ctx_params }, { 12, (void (*)(void))blake_settable_ctx_params }, { 10, (void (*)(void))ossl_blake2b_get_ctx_params }, { 9, (void (*)(void))ossl_blake2b_set_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsDigests.Blake2Prov
