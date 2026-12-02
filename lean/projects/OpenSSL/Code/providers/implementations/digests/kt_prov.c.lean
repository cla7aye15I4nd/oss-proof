import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsDigests.KtProv

open C99

c_tu_begin sourceTU "providers/implementations/digests/kt_prov.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_typedef unsigned long __uint64_t;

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

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto void OPENSSL_cleanse(void * ptr, size_t len);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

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

c_global extern const char *const OSSL_DIGEST_PARAM_customization;

c_global extern const char *const OSSL_DIGEST_PARAM_size;

c_global extern const char *const OSSL_DIGEST_PARAM_xoflen;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_fwd struct keccak_st;

c_typedef struct keccak_st KECCAK1600_CTX;

c_typedef_fn size_t sha3_absorb_fn(KECCAK1600_CTX *, const unsigned char *, size_t);

c_typedef_fn int sha3_final_fn(KECCAK1600_CTX *, unsigned char *, size_t);

c_typedef_fn int sha3_squeeze_fn(KECCAK1600_CTX *, unsigned char *, size_t);

c_struct prov_sha3_meth_st {
  sha3_absorb_fn * absorb;
  sha3_final_fn * final;
  sha3_squeeze_fn * squeeze;
};

c_typedef struct prov_sha3_meth_st PROV_SHA3_METHOD;

c_struct keccak_st {
  uint64_t A[5][5];
  unsigned char buf[168];
  size_t block_size;
  size_t md_size;
  size_t bufsz;
  unsigned char pad;
  PROV_SHA3_METHOD meth;
  int xof_state;
};

c_proto int ossl_sha3_absorb(KECCAK1600_CTX * ctx, const unsigned char * in, size_t len);

c_proto int ossl_sha3_final(KECCAK1600_CTX * ctx, unsigned char * out, size_t outlen);

c_proto int ossl_sha3_squeeze(KECCAK1600_CTX * ctx, unsigned char * out, size_t outlen);

c_proto int ossl_prov_is_running(void);

c_proto const OSSL_PARAM * ossl_digest_default_gettable_params(void * provctx);

c_proto int ossl_digest_default_get_params(OSSL_PARAM * params, size_t blksz, size_t paramsz, unsigned long flags);

c_proto int ossl_turboshake_init_keccak(KECCAK1600_CTX * ctx, size_t bitlen, unsigned int domain, size_t xoflen);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM kt_get_ctx_params_list[3] = { { (("xoflen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct kt_get_ctx_params_st {
  OSSL_PARAM * size;
  OSSL_PARAM * xoflen;
};

c_pp "__attribute__((unused))"
c_fn static int kt_get_ctx_params_decoder(const OSSL_PARAM * p, struct kt_get_ctx_params_st * r) {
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
      case 's':
        if (__builtin_expect(!!(strcmp("ize", s + 1) == 0), 1)) {
          ossl_digest_param_size:
          if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/digests/kt_prov.inc", 63, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->size = (OSSL_PARAM *)p;
        }
      break;
      case 'x':
        if (__builtin_expect(!!(strcmp("oflen", s + 1) == 0), 1)) {
          ossl_digest_param_xoflen:
          if (__builtin_expect(!!(r->xoflen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/digests/kt_prov.inc", 75, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->xoflen = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM kt_set_ctx_params_list[4] = { { (("xoflen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("customization")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct kt_set_ctx_params_st {
  OSSL_PARAM * custom;
  OSSL_PARAM * xoflen;
};

c_pp "__attribute__((unused))"
c_fn static int kt_set_ctx_params_decoder(const OSSL_PARAM * p, struct kt_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_DIGEST_PARAM_customization ? 2159 : s == OSSL_DIGEST_PARAM_size ? 2294 : s == OSSL_DIGEST_PARAM_xoflen ? 3844 : -1) {
        default:
          break;
        case 2159:
          goto ossl_digest_param_customization;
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
            (ERR_new(), ERR_set_debug("./providers/implementations/digests/kt_prov.inc", 136, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->custom = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("ize", s + 1) == 0), 1)) {
          ossl_digest_param_size:
          if (__builtin_expect(!!(r->xoflen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/digests/kt_prov.inc", 148, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->xoflen = (OSSL_PARAM *)p;
        }
      break;
      case 'x':
        if (__builtin_expect(!!(strcmp("oflen", s + 1) == 0), 1)) {
          ossl_digest_param_xoflen:
          if (__builtin_expect(!!(r->xoflen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/digests/kt_prov.inc", 160, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->xoflen = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_struct kt_ctx_st {
  size_t bitlen;
  size_t xoflen;
  size_t cvlen;
  unsigned char * custom;
  size_t custom_len;
  KECCAK1600_CTX root;
  KECCAK1600_CTX leaf;
  size_t chunk_len;
  size_t cv_count;
  int tree_started;
  int finalized;
};

c_typedef struct kt_ctx_st KT_CTX;

c_proto static int kt_init(void * arg0, const OSSL_PARAM * arg1);

c_proto static int kt_update(void * arg0, const unsigned char * arg1, size_t arg2);

c_proto static int kt_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto static int kt_squeeze(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto static void kt_freectx(void * arg0);

c_proto static void * kt_dupctx(void * arg0);

c_proto static int kt_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * kt_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int kt_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * kt_settable_ctx_params(void * arg0, void * arg1);

c_fn static size_t kt_length_encode(size_t x, unsigned char * out) {
  size_t n = 0;
  size_t t = x;
  size_t i;
  while (t > 0 && n < (sizeof((t)))) {
    n++;
    t >>= 8;
  }
  for (i = 0; i < n; i++)
    out[n - i - 1] = (unsigned char)(x >> (8 * i));
  out[n] = (unsigned char)n;
  return n + 1;
}

c_fn static int kt_start_tree(KT_CTX * ctx) {
  static const unsigned char kt_tree_marker[8] = { 3, 0, 0, 0, 0, 0, 0, 0 };
  if (ctx->tree_started)
    return 1;
  ctx->root.pad = 6;
  if (!ossl_sha3_absorb(&ctx->root, kt_tree_marker, (sizeof((kt_tree_marker)))) || !ossl_turboshake_init_keccak(&ctx->leaf, ctx->bitlen, 11, ctx->cvlen))
    return 0;
  ctx->tree_started = 1;
  ctx->chunk_len = 0;
  return 1;
}

c_fn static int kt_finish_leaf(KT_CTX * ctx) {
  unsigned char cv[64];
  int ret = 0;
  if (ctx->cv_count == (18446744073709551615UL)) {
    (ERR_new(), ERR_set_debug("providers/implementations/digests/kt_prov.c", 107, __func__), ERR_set_error)((57), (202), ((void *)0));
    return 0;
  }
  if (!ossl_sha3_final(&ctx->leaf, cv, ctx->cvlen) || !ossl_sha3_absorb(&ctx->root, cv, ctx->cvlen))
    goto err;
  ctx->cv_count++;
  ctx->chunk_len = 0;
  ret = ossl_turboshake_init_keccak(&ctx->leaf, ctx->bitlen, 11, ctx->cvlen);
  err:
  OPENSSL_cleanse(cv, (sizeof((cv))));
  return ret;
}

c_fn static int kt_absorb_s(KT_CTX * ctx, const unsigned char * in, size_t inlen) {
  size_t len;
  if (inlen == 0)
    return 1;
  if (ctx->finalized)
    return 0;
  while (inlen > 0) {
    if (!ctx->tree_started && ctx->chunk_len == 8192 && !kt_start_tree(ctx))
      return 0;
    len = 8192 - ctx->chunk_len;
    if (len > inlen)
      len = inlen;
    if (!ossl_sha3_absorb(ctx->tree_started ? &ctx->leaf : &ctx->root, in, len))
      return 0;
    ctx->chunk_len += len;
    in += len;
    inlen -= len;
    if (ctx->tree_started && ctx->chunk_len == 8192 && !kt_finish_leaf(ctx))
      return 0;
  }
  return 1;
}

c_fn static int kt_final_absorb(KT_CTX * ctx) {
  unsigned char enc[9];
  size_t enclen;
  static const unsigned char kt_final_suffix[2] = { 255, 255 };
  if (ctx->finalized)
    return 1;
  enclen = kt_length_encode(ctx->custom_len, enc);
  if (!kt_absorb_s(ctx, ctx->custom, ctx->custom_len) || !kt_absorb_s(ctx, enc, enclen))
    return 0;
  if (ctx->tree_started) {
    if (ctx->chunk_len > 0 && !kt_finish_leaf(ctx))
      return 0;
    enclen = kt_length_encode(ctx->cv_count, enc);
    if (!ossl_sha3_absorb(&ctx->root, enc, enclen) || !ossl_sha3_absorb(&ctx->root, kt_final_suffix, (sizeof((kt_final_suffix)))))
      return 0;
  }
  ctx->finalized = 1;
  return 1;
}

c_fn static void * kt_newctx(void * provctx, size_t bitlen) {
  KT_CTX * ctx;
  if (__builtin_expect(!!(!ossl_prov_is_running()), 0))
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/digests/kt_prov.c", 186);
  if (ctx == ((void *)0))
    return ((void *)0);
  ctx->bitlen = bitlen;
  ctx->cvlen = bitlen == 128 ? 32 : 64;
  ctx->xoflen = ctx->cvlen;
  return ctx;
}

c_fn static int kt_init(void * vctx, const OSSL_PARAM * params) {
  KT_CTX * ctx = vctx;
  if (__builtin_expect(!!(!ossl_prov_is_running()), 0))
    return 0;
  CRYPTO_clear_free(ctx->custom, ctx->custom_len, "providers/implementations/digests/kt_prov.c", 201);
  ctx->custom = ((void *)0);
  ctx->custom_len = 0;
  ctx->xoflen = ctx->cvlen;
  ctx->chunk_len = 0;
  ctx->cv_count = 0;
  ctx->tree_started = 0;
  ctx->finalized = 0;
  memset(&ctx->leaf, 0, (sizeof((ctx->leaf))));
  if (!ossl_turboshake_init_keccak(&ctx->root, ctx->bitlen, 7, ctx->xoflen))
    return 0;
  return kt_set_ctx_params(vctx, params);
}

c_fn static int kt_update(void * vctx, const unsigned char * in, size_t inlen) {
  KT_CTX * ctx = vctx;
  return kt_absorb_s(ctx, in, inlen);
}

c_fn static int kt_final(void * vctx, unsigned char * out, size_t * outl, size_t outsz) {
  KT_CTX * ctx = vctx;
  if (__builtin_expect(!!(!ossl_prov_is_running()), 0))
    return 0;
  if (outsz < ctx->xoflen)
    return 0;
  if (ctx->xoflen > 0 && (!kt_final_absorb(ctx) || !ossl_sha3_final(&ctx->root, out, ctx->xoflen)))
    return 0;
  if (outl != ((void *)0))
    *outl = ctx->xoflen;
  return 1;
}

c_fn static int kt_squeeze(void * vctx, unsigned char * out, size_t * outl, size_t outsz) {
  KT_CTX * ctx = vctx;
  if (__builtin_expect(!!(!ossl_prov_is_running()), 0))
    return 0;
  if (outsz > 0 && (!kt_final_absorb(ctx) || !ossl_sha3_squeeze(&ctx->root, out, outsz)))
    return 0;
  if (outl != ((void *)0))
    *outl = outsz;
  return 1;
}

c_fn static void kt_freectx(void * vctx) {
  KT_CTX * ctx = vctx;
  if (ctx != ((void *)0))
    CRYPTO_clear_free(ctx->custom, ctx->custom_len, "providers/implementations/digests/kt_prov.c", 262);
  CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/digests/kt_prov.c", 263);
}

c_fn static void * kt_dupctx(void * vctx) {
  KT_CTX * in = vctx;
  KT_CTX * ret = ossl_prov_is_running() ? CRYPTO_malloc((sizeof((*ret))), "providers/implementations/digests/kt_prov.c", 269) : ((void *)0);
  if (ret == ((void *)0))
    return ((void *)0);
  *ret = *in;
  ret->custom = ((void *)0);
  if (in->custom_len > 0) {
    ret->custom = CRYPTO_memdup((in->custom), in->custom_len, "providers/implementations/digests/kt_prov.c", 276);
    if (ret->custom == ((void *)0)) {
      CRYPTO_clear_free(ret, (sizeof((*ret))), "providers/implementations/digests/kt_prov.c", 278);
      return ((void *)0);
    }
  }
  return ret;
}

c_fn static const OSSL_PARAM * kt_gettable_ctx_params(void * ctx, void * provctx) {
  return kt_get_ctx_params_list;
}

c_fn static int kt_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  KT_CTX * ctx = vctx;
  struct kt_get_ctx_params_st p;
  if (ctx == ((void *)0) || !kt_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.size != ((void *)0) && !OSSL_PARAM_set_size_t(p.size, ctx->xoflen)) {
    (ERR_new(), ERR_set_debug("providers/implementations/digests/kt_prov.c", 300, __func__), ERR_set_error)((57), (103), ((void *)0));
    return 0;
  }
  if (p.xoflen != ((void *)0) && !OSSL_PARAM_set_size_t(p.xoflen, ctx->xoflen)) {
    (ERR_new(), ERR_set_debug("providers/implementations/digests/kt_prov.c", 304, __func__), ERR_set_error)((57), (103), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static const OSSL_PARAM * kt_settable_ctx_params(void * ctx, void * provctx) {
  return kt_set_ctx_params_list;
}

c_fn static int kt_set_custom(KT_CTX * ctx, const OSSL_PARAM * p) {
  const unsigned char * data = p->data;
  unsigned char * custom = ((void *)0);
  size_t custom_len;
  if (p->data_type != 5)
    return 0;
  custom_len = p->data_size;
  if (custom_len > 512) {
    (ERR_new(), ERR_set_debug("providers/implementations/digests/kt_prov.c", 328, __func__), ERR_set_error)((57), (111), ((void *)0));
    return 0;
  }
  if (custom_len > 0) {
    if (data == ((void *)0))
      return 0;
    custom = CRYPTO_memdup((data), custom_len, "providers/implementations/digests/kt_prov.c", 335);
    if (custom == ((void *)0))
      return 0;
  }
  CRYPTO_clear_free(ctx->custom, ctx->custom_len, "providers/implementations/digests/kt_prov.c", 339);
  ctx->custom = custom;
  ctx->custom_len = custom_len;
  return 1;
}

c_fn static int kt_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  KT_CTX * ctx = vctx;
  struct kt_set_ctx_params_st p;
  size_t xoflen;
  int has_change = 0;
  if (ctx == ((void *)0) || !kt_set_ctx_params_decoder(params, &p))
    return 0;
  has_change = p.xoflen != ((void *)0) || p.custom != ((void *)0);
  if (has_change && ctx->finalized)
    return 0;
  xoflen = ctx->xoflen;
  if (p.xoflen != ((void *)0) && !OSSL_PARAM_get_size_t(p.xoflen, &xoflen)) {
    (ERR_new(), ERR_set_debug("providers/implementations/digests/kt_prov.c", 362, __func__), ERR_set_error)((57), (103), ((void *)0));
    return 0;
  }
  if (p.custom != ((void *)0) && !kt_set_custom(ctx, p.custom))
    return 0;
  ctx->xoflen = xoflen;
  ctx->root.md_size = xoflen;
  return 1;
}

c_proto static void * kt_128_newctx(void * arg0);

c_fn static void * kt_128_newctx(void * provctx) {
  return kt_newctx(provctx, 128);
}

c_proto static int kt_128_get_params(OSSL_PARAM * arg0);

c_fn static int kt_128_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, (1600 - 128 * 2) / 8, 128 == 128 ? 32 : 64, (1 | 2));
}

c_global const OSSL_DISPATCH ossl_kt_128_functions[14] = {
  { 1, (void (*)(void))kt_128_newctx }, { 2, (void (*)(void))kt_init }, { 3, (void (*)(void))kt_update }, { 4, (void (*)(void))kt_final }, { 14, (void (*)(void))kt_squeeze }, { 6, (void (*)(void))kt_freectx }, { 7, (void (*)(void))kt_dupctx }, { 9, (void (*)(void))kt_set_ctx_params },
  { 12, (void (*)(void))kt_settable_ctx_params }, { 10, (void (*)(void))kt_get_ctx_params }, { 13, (void (*)(void))kt_gettable_ctx_params }, { 8, (void (*)(void))kt_128_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params }, { 0, ((void *)0) }
};

c_proto static void * kt_256_newctx(void * arg0);

c_fn static void * kt_256_newctx(void * provctx) {
  return kt_newctx(provctx, 256);
}

c_proto static int kt_256_get_params(OSSL_PARAM * arg0);

c_fn static int kt_256_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, (1600 - 256 * 2) / 8, 256 == 128 ? 32 : 64, (1 | 2));
}

c_global const OSSL_DISPATCH ossl_kt_256_functions[14] = {
  { 1, (void (*)(void))kt_256_newctx }, { 2, (void (*)(void))kt_init }, { 3, (void (*)(void))kt_update }, { 4, (void (*)(void))kt_final }, { 14, (void (*)(void))kt_squeeze }, { 6, (void (*)(void))kt_freectx }, { 7, (void (*)(void))kt_dupctx }, { 9, (void (*)(void))kt_set_ctx_params },
  { 12, (void (*)(void))kt_settable_ctx_params }, { 10, (void (*)(void))kt_get_ctx_params }, { 13, (void (*)(void))kt_gettable_ctx_params }, { 8, (void (*)(void))kt_256_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsDigests.KtProv
