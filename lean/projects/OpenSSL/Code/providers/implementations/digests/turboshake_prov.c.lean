import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsDigests.TurboshakeProv

open C99

c_tu_begin sourceTU "providers/implementations/digests/turboshake_prov.c"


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

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_uint(const OSSL_PARAM * p, unsigned int * val);

c_proto int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val);

c_proto int OSSL_PARAM_set_uint(OSSL_PARAM * p, unsigned int val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_typedef_fn void * OSSL_FUNC_digest_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_digest_init_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_digest_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_digest_squeeze_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn void OSSL_FUNC_digest_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_digest_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_digest_copyctx_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_digest_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_digest_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_digest_gettable_ctx_params_fn(void *, void *);

c_global extern const char *const OSSL_DIGEST_PARAM_domain_separator;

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

c_typedef uint64_t c2lean_arr_1[5];

c_typedef_fn size_t keccak_absorb_fn(c2lean_arr_1 *, const unsigned char *, size_t, size_t);

c_typedef_fn void keccak_squeeze_fn(c2lean_arr_1 *, unsigned char *, size_t, size_t, int);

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

c_proto int ossl_sha3_init(KECCAK1600_CTX * ctx, unsigned char pad, size_t bitlen);

c_proto int ossl_sha3_absorb(KECCAK1600_CTX * ctx, const unsigned char * in, size_t len);

c_proto int ossl_sha3_final(KECCAK1600_CTX * ctx, unsigned char * out, size_t outlen);

c_proto int ossl_sha3_squeeze(KECCAK1600_CTX * ctx, unsigned char * out, size_t outlen);

c_proto int ossl_keccak_block_squeeze(KECCAK1600_CTX * ctx, unsigned char * out, size_t outlen, keccak_absorb_fn * absorb, keccak_squeeze_fn * squeeze);

c_proto size_t ossl_keccak1600_p12_absorb(c2lean_arr_1 *A, const unsigned char * inp, size_t len, size_t r);

c_proto void ossl_keccak1600_p12_squeeze(c2lean_arr_1 *A, unsigned char * out, size_t len, size_t r, int next);

c_proto int ossl_prov_is_running(void);

c_proto const OSSL_PARAM * ossl_digest_default_gettable_params(void * provctx);

c_proto int ossl_digest_default_get_params(OSSL_PARAM * params, size_t blksz, size_t paramsz, unsigned long flags);

c_proto int ossl_turboshake_init_keccak(KECCAK1600_CTX * ctx, size_t bitlen, unsigned int domain, size_t xoflen);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM turboshake_get_ctx_params_list[4] = { { (("xoflen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("domain-separator")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct turboshake_get_ctx_params_st {
  OSSL_PARAM * domain;
  OSSL_PARAM * size;
  OSSL_PARAM * xoflen;
};

c_pp "__attribute__((unused))"
c_fn static int turboshake_get_ctx_params_decoder(const OSSL_PARAM * p, struct turboshake_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_DIGEST_PARAM_domain_separator ? 1305 : s == OSSL_DIGEST_PARAM_size ? 2294 : s == OSSL_DIGEST_PARAM_xoflen ? 3844 : -1) {
        default:
          break;
        case 1305:
          goto ossl_digest_param_domain_separator;
        case 2294:
          goto ossl_digest_param_size;
        case 3844:
          goto ossl_digest_param_xoflen;
        }
      switch (s[0]) {
      default:
        break;
      case 'd':
        if (__builtin_expect(!!(strcmp("omain-separator", s + 1) == 0), 1)) {
          ossl_digest_param_domain_separator:
          if (__builtin_expect(!!(r->domain != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/digests/turboshake_prov.inc", 68, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->domain = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("ize", s + 1) == 0), 1)) {
          ossl_digest_param_size:
          if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/digests/turboshake_prov.inc", 80, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->size = (OSSL_PARAM *)p;
        }
      break;
      case 'x':
        if (__builtin_expect(!!(strcmp("oflen", s + 1) == 0), 1)) {
          ossl_digest_param_xoflen:
          if (__builtin_expect(!!(r->xoflen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/digests/turboshake_prov.inc", 92, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->xoflen = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM turboshake_set_ctx_params_list[4] = { { (("xoflen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("domain-separator")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct turboshake_set_ctx_params_st {
  OSSL_PARAM * domain;
  OSSL_PARAM * xoflen;
};

c_pp "__attribute__((unused))"
c_fn static int turboshake_set_ctx_params_decoder(const OSSL_PARAM * p, struct turboshake_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_DIGEST_PARAM_domain_separator ? 1305 : s == OSSL_DIGEST_PARAM_size ? 2294 : s == OSSL_DIGEST_PARAM_xoflen ? 3844 : -1) {
        default:
          break;
        case 1305:
          goto ossl_digest_param_domain_separator;
        case 2294:
          goto ossl_digest_param_size;
        case 3844:
          goto ossl_digest_param_xoflen;
        }
      switch (s[0]) {
      default:
        break;
      case 'd':
        if (__builtin_expect(!!(strcmp("omain-separator", s + 1) == 0), 1)) {
          ossl_digest_param_domain_separator:
          if (__builtin_expect(!!(r->domain != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/digests/turboshake_prov.inc", 153, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->domain = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("ize", s + 1) == 0), 1)) {
          ossl_digest_param_size:
          if (__builtin_expect(!!(r->xoflen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/digests/turboshake_prov.inc", 165, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->xoflen = (OSSL_PARAM *)p;
        }
      break;
      case 'x':
        if (__builtin_expect(!!(strcmp("oflen", s + 1) == 0), 1)) {
          ossl_digest_param_xoflen:
          if (__builtin_expect(!!(r->xoflen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/digests/turboshake_prov.inc", 177, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->xoflen = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_struct turboshake_ctx_st {
  KECCAK1600_CTX kctx;
  size_t bitlen;
};

c_typedef struct turboshake_ctx_st TURBOSHAKE_CTX;

c_proto static int turboshake_init(void * arg0, const OSSL_PARAM * arg1);

c_proto static int turboshake_update(void * arg0, const unsigned char * arg1, size_t arg2);

c_proto static int turboshake_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto static int turboshake_squeeze(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto static void turboshake_freectx(void * arg0);

c_proto static void * turboshake_dupctx(void * arg0);

c_proto static void turboshake_copyctx(void * arg0, void * arg1);

c_proto static int turboshake_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * turboshake_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int turboshake_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * turboshake_settable_ctx_params(void * arg0, void * arg1);

c_fn static size_t turboshake_absorb_p12(KECCAK1600_CTX * ctx, const unsigned char * inp, size_t len) {
  return ossl_keccak1600_p12_absorb(ctx->A, inp, len, ctx->block_size);
}

c_fn static int turboshake_final_p12(KECCAK1600_CTX * ctx, unsigned char * out, size_t outlen) {
  size_t bsz = ctx->block_size;
  size_t num = ctx->bufsz;
  memset(ctx->buf + num, 0, bsz - num);
  ctx->buf[num] = ctx->pad;
  ctx->buf[bsz - 1] |= 128;
  (void)ossl_keccak1600_p12_absorb(ctx->A, ctx->buf, bsz, bsz);
  ossl_keccak1600_p12_squeeze(ctx->A, out, outlen, bsz, 0);
  return 1;
}

c_fn static int turboshake_squeeze_p12(KECCAK1600_CTX * ctx, unsigned char * out, size_t outlen) {
  return ossl_keccak_block_squeeze(ctx, out, outlen, ossl_keccak1600_p12_absorb, ossl_keccak1600_p12_squeeze);
}

c_global static PROV_SHA3_METHOD turboshake_p12_md = { turboshake_absorb_p12, turboshake_final_p12, turboshake_squeeze_p12 };

c_fn int ossl_turboshake_init_keccak(KECCAK1600_CTX * ctx, size_t bitlen, unsigned int domain, size_t xoflen) {
  if (domain < 1 || domain > 127)
    return 0;
  if (!ossl_sha3_init(ctx, (unsigned char)domain, bitlen))
    return 0;
  memset(ctx->A, 0, (sizeof((ctx->A))));
  ctx->md_size = xoflen;
  ctx->meth = turboshake_p12_md;
  return 1;
}

c_fn static void * turboshake_newctx(void * provctx, size_t bitlen) {
  TURBOSHAKE_CTX * ctx;
  if (__builtin_expect(!!(!ossl_prov_is_running()), 0))
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/digests/turboshake_prov.c", 101);
  if (ctx == ((void *)0))
    return ((void *)0);
  ctx->bitlen = bitlen;
  if (!ossl_turboshake_init_keccak(&ctx->kctx, bitlen, 31, bitlen == 128 ? 32 : 64)) {
    CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/digests/turboshake_prov.c", 107);
    return ((void *)0);
  }
  return ctx;
}

c_fn static int turboshake_init(void * vctx, const OSSL_PARAM * params) {
  TURBOSHAKE_CTX * ctx = vctx;
  if (__builtin_expect(!!(!ossl_prov_is_running()), 0))
    return 0;
  return ossl_turboshake_init_keccak(&ctx->kctx, ctx->bitlen, 31, ctx->bitlen == 128 ? 32 : 64) && turboshake_set_ctx_params(vctx, params);
}

c_fn static int turboshake_update(void * vctx, const unsigned char * inp, size_t len) {
  TURBOSHAKE_CTX * ctx = vctx;
  return ossl_sha3_absorb(&ctx->kctx, inp, len);
}

c_fn static int turboshake_final(void * vctx, unsigned char * out, size_t * outl, size_t outsz) {
  TURBOSHAKE_CTX * ctx = vctx;
  size_t xoflen = ctx->kctx.md_size;
  if (__builtin_expect(!!(!ossl_prov_is_running()), 0))
    return 0;
  if (outsz < xoflen)
    return 0;
  if (xoflen > 0 && !ossl_sha3_final(&ctx->kctx, out, xoflen))
    return 0;
  if (outl != ((void *)0))
    *outl = xoflen;
  return 1;
}

c_fn static int turboshake_squeeze(void * vctx, unsigned char * out, size_t * outl, size_t outsz) {
  TURBOSHAKE_CTX * ctx = vctx;
  if (__builtin_expect(!!(!ossl_prov_is_running()), 0))
    return 0;
  if (outsz > 0 && !ossl_sha3_squeeze(&ctx->kctx, out, outsz))
    return 0;
  if (outl != ((void *)0))
    *outl = outsz;
  return 1;
}

c_fn static void turboshake_freectx(void * vctx) {
  TURBOSHAKE_CTX * ctx = vctx;
  CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/digests/turboshake_prov.c", 166);
}

c_fn static void * turboshake_dupctx(void * vctx) {
  TURBOSHAKE_CTX * in = vctx;
  TURBOSHAKE_CTX * ret = ossl_prov_is_running() ? CRYPTO_malloc((sizeof((*ret))), "providers/implementations/digests/turboshake_prov.c", 172) : ((void *)0);
  if (ret != ((void *)0))
    *ret = *in;
  return ret;
}

c_fn static void turboshake_copyctx(void * voutctx, void * vinctx) {
  TURBOSHAKE_CTX * outctx = voutctx;
  TURBOSHAKE_CTX * inctx = vinctx;
  *outctx = *inctx;
}

c_fn static const OSSL_PARAM * turboshake_gettable_ctx_params(void * ctx, void * provctx) {
  return turboshake_get_ctx_params_list;
}

c_fn static int turboshake_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  TURBOSHAKE_CTX * ctx = vctx;
  struct turboshake_get_ctx_params_st p;
  size_t xoflen;
  unsigned int domain;
  if (ctx == ((void *)0) || !turboshake_get_ctx_params_decoder(params, &p))
    return 0;
  xoflen = ctx->kctx.md_size;
  if (p.size != ((void *)0) && !OSSL_PARAM_set_size_t(p.size, xoflen)) {
    (ERR_new(), ERR_set_debug("providers/implementations/digests/turboshake_prov.c", 206, __func__), ERR_set_error)((57), (103), ((void *)0));
    return 0;
  }
  if (p.xoflen != ((void *)0) && !OSSL_PARAM_set_size_t(p.xoflen, xoflen)) {
    (ERR_new(), ERR_set_debug("providers/implementations/digests/turboshake_prov.c", 210, __func__), ERR_set_error)((57), (103), ((void *)0));
    return 0;
  }
  domain = ctx->kctx.pad;
  if (p.domain != ((void *)0) && !OSSL_PARAM_set_uint(p.domain, domain)) {
    (ERR_new(), ERR_set_debug("providers/implementations/digests/turboshake_prov.c", 215, __func__), ERR_set_error)((57), (103), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static const OSSL_PARAM * turboshake_settable_ctx_params(void * ctx, void * provctx) {
  return turboshake_set_ctx_params_list;
}

c_fn static int turboshake_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  TURBOSHAKE_CTX * ctx = vctx;
  struct turboshake_set_ctx_params_st p;
  int has_change = 0;
  if (ctx == ((void *)0) || !turboshake_set_ctx_params_decoder(params, &p))
    return 0;
  has_change = p.xoflen != ((void *)0) || p.domain != ((void *)0);
  if (has_change && (ctx->kctx.xof_state == 2 || ctx->kctx.xof_state == 3))
    return 0;
  if (p.xoflen != ((void *)0) && !OSSL_PARAM_get_size_t(p.xoflen, &ctx->kctx.md_size)) {
    (ERR_new(), ERR_set_debug("providers/implementations/digests/turboshake_prov.c", 242, __func__), ERR_set_error)((57), (103), ((void *)0));
    return 0;
  }
  if (p.domain != ((void *)0)) {
    unsigned int domain;
    if (!OSSL_PARAM_get_uint(p.domain, &domain)) {
      (ERR_new(), ERR_set_debug("providers/implementations/digests/turboshake_prov.c", 249, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (domain < 1 || domain > 127) {
      (ERR_new(), ERR_set_debug("providers/implementations/digests/turboshake_prov.c", 253, __func__), ERR_set_error)((57), (138), ((void *)0));
      return 0;
    }
    ctx->kctx.pad = (unsigned char)domain;
  }
  return 1;
}

c_proto static void * turboshake_128_newctx(void * arg0);

c_fn static void * turboshake_128_newctx(void * provctx) {
  return turboshake_newctx(provctx, 128);
}

c_proto static int turboshake_128_get_params(OSSL_PARAM * arg0);

c_fn static int turboshake_128_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, (1600 - 128 * 2) / 8, 128 == 128 ? 32 : 64, (1 | 2));
}

c_global const OSSL_DISPATCH ossl_turboshake_128_functions[15] = {
  { 1, (void (*)(void))turboshake_128_newctx }, { 2, (void (*)(void))turboshake_init }, { 3, (void (*)(void))turboshake_update }, { 4, (void (*)(void))turboshake_final }, { 14, (void (*)(void))turboshake_squeeze }, { 6, (void (*)(void))turboshake_freectx }, { 7, (void (*)(void))turboshake_dupctx }, { 15, (void (*)(void))turboshake_copyctx },
  { 9, (void (*)(void))turboshake_set_ctx_params }, { 12, (void (*)(void))turboshake_settable_ctx_params }, { 10, (void (*)(void))turboshake_get_ctx_params }, { 13, (void (*)(void))turboshake_gettable_ctx_params }, { 8, (void (*)(void))turboshake_128_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params }, { 0, ((void *)0) }
};

c_proto static void * turboshake_256_newctx(void * arg0);

c_fn static void * turboshake_256_newctx(void * provctx) {
  return turboshake_newctx(provctx, 256);
}

c_proto static int turboshake_256_get_params(OSSL_PARAM * arg0);

c_fn static int turboshake_256_get_params(OSSL_PARAM * params) {
  return ossl_digest_default_get_params(params, (1600 - 256 * 2) / 8, 256 == 128 ? 32 : 64, (1 | 2));
}

c_global const OSSL_DISPATCH ossl_turboshake_256_functions[15] = {
  { 1, (void (*)(void))turboshake_256_newctx }, { 2, (void (*)(void))turboshake_init }, { 3, (void (*)(void))turboshake_update }, { 4, (void (*)(void))turboshake_final }, { 14, (void (*)(void))turboshake_squeeze }, { 6, (void (*)(void))turboshake_freectx }, { 7, (void (*)(void))turboshake_dupctx }, { 15, (void (*)(void))turboshake_copyctx },
  { 9, (void (*)(void))turboshake_set_ctx_params }, { 12, (void (*)(void))turboshake_settable_ctx_params }, { 10, (void (*)(void))turboshake_get_ctx_params }, { 13, (void (*)(void))turboshake_gettable_ctx_params }, { 8, (void (*)(void))turboshake_256_get_params }, { 11, (void (*)(void))ossl_digest_default_gettable_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsDigests.TurboshakeProv
