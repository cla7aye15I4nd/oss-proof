import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsMacs.SiphashProv

open C99

c_tu_begin sourceTU "providers/implementations/macs/siphash_prov.c"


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

c_proto void CRYPTO_free(void * ptr, const char * file, int line);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_uint(const OSSL_PARAM * p, unsigned int * val);

c_proto int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val);

c_proto int OSSL_PARAM_set_uint(OSSL_PARAM * p, unsigned int val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_typedef_fn void * OSSL_FUNC_mac_newctx_fn(void *);

c_typedef_fn void * OSSL_FUNC_mac_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_mac_freectx_fn(void *);

c_typedef_fn int OSSL_FUNC_mac_init_fn(void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_mac_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_mac_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_mac_gettable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_mac_settable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_mac_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_mac_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_global extern const char *const OSSL_MAC_PARAM_c_rounds;

c_global extern const char *const OSSL_MAC_PARAM_d_rounds;

c_global extern const char *const OSSL_MAC_PARAM_key;

c_global extern const char *const OSSL_MAC_PARAM_size;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_fwd struct siphash_st;

c_typedef struct siphash_st SIPHASH;

c_proto size_t SipHash_hash_size(SIPHASH * ctx);

c_proto int SipHash_set_hash_size(SIPHASH * ctx, size_t hash_size);

c_proto int SipHash_Init(SIPHASH * ctx, const unsigned char * k, int crounds, int drounds);

c_proto void SipHash_Update(SIPHASH * ctx, const unsigned char * in, size_t inlen);

c_proto int SipHash_Final(SIPHASH * ctx, unsigned char * out, size_t outlen);

c_struct siphash_st {
  uint64_t total_inlen;
  uint64_t v0;
  uint64_t v1;
  uint64_t v2;
  uint64_t v3;
  unsigned int len;
  unsigned int hash_size;
  unsigned int crounds;
  unsigned int drounds;
  unsigned char leavings[8];
};

c_proto int ossl_prov_is_running(void);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM siphash_get_ctx_params_list[4] = { { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("c-rounds")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("d-rounds")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct siphash_get_ctx_params_st {
  OSSL_PARAM * c;
  OSSL_PARAM * d;
  OSSL_PARAM * size;
};

c_pp "__attribute__((unused))"
c_fn static int siphash_get_ctx_params_decoder(const OSSL_PARAM * p, struct siphash_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_MAC_PARAM_c_rounds ? 3600 : s == OSSL_MAC_PARAM_d_rounds ? 3609 : s == OSSL_MAC_PARAM_size ? 2294 : -1) {
        default:
          break;
        case 3600:
          goto ossl_mac_param_c_rounds;
        case 3609:
          goto ossl_mac_param_d_rounds;
        case 2294:
          goto ossl_mac_param_size;
        }
      switch (s[0]) {
      default:
        break;
      case 'c':
        if (__builtin_expect(!!(strcmp("-rounds", s + 1) == 0), 1)) {
          ossl_mac_param_c_rounds:
          if (__builtin_expect(!!(r->c != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/macs/siphash_prov.inc", 69, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->c = (OSSL_PARAM *)p;
        }
      break;
      case 'd':
        if (__builtin_expect(!!(strcmp("-rounds", s + 1) == 0), 1)) {
          ossl_mac_param_d_rounds:
          if (__builtin_expect(!!(r->d != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/macs/siphash_prov.inc", 81, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->d = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("ize", s + 1) == 0), 1)) {
          ossl_mac_param_size:
          if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/macs/siphash_prov.inc", 93, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->size = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM siphash_set_params_list[5] = { { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("key")), (5), ((((void *)0))), (0), ((size_t)-1) }, { (("c-rounds")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { (("d-rounds")), (2), ((((void *)0))), ((sizeof(unsigned int))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct siphash_set_params_st {
  OSSL_PARAM * c;
  OSSL_PARAM * d;
  OSSL_PARAM * key;
  OSSL_PARAM * size;
};

c_pp "__attribute__((unused))"
c_fn static int siphash_set_params_decoder(const OSSL_PARAM * p, struct siphash_set_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_MAC_PARAM_c_rounds ? 3600 : s == OSSL_MAC_PARAM_d_rounds ? 3609 : s == OSSL_MAC_PARAM_key ? 1142 : s == OSSL_MAC_PARAM_size ? 2294 : -1) {
        default:
          break;
        case 3600:
          goto ossl_mac_param_c_rounds;
        case 3609:
          goto ossl_mac_param_d_rounds;
        case 1142:
          goto ossl_mac_param_key;
        case 2294:
          goto ossl_mac_param_size;
        }
      switch (s[0]) {
      default:
        break;
      case 'c':
        if (__builtin_expect(!!(strcmp("-rounds", s + 1) == 0), 1)) {
          ossl_mac_param_c_rounds:
          if (__builtin_expect(!!(r->c != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/macs/siphash_prov.inc", 160, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->c = (OSSL_PARAM *)p;
        }
      break;
      case 'd':
        if (__builtin_expect(!!(strcmp("-rounds", s + 1) == 0), 1)) {
          ossl_mac_param_d_rounds:
          if (__builtin_expect(!!(r->d != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/macs/siphash_prov.inc", 172, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->d = (OSSL_PARAM *)p;
        }
      break;
      case 'k':
        if (__builtin_expect(!!(strcmp("ey", s + 1) == 0), 1)) {
          ossl_mac_param_key:
          if (__builtin_expect(!!(r->key != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/macs/siphash_prov.inc", 184, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->key = (OSSL_PARAM *)p;
        }
      break;
      case 's':
        if (__builtin_expect(!!(strcmp("ize", s + 1) == 0), 1)) {
          ossl_mac_param_size:
          if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/macs/siphash_prov.inc", 196, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->size = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_proto static void * siphash_new(void * arg0);

c_proto static void * siphash_dup(void * arg0);

c_proto static void siphash_free(void * arg0);

c_proto static const OSSL_PARAM * siphash_gettable_ctx_params(void * arg0, void * arg1);

c_proto static int siphash_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * siphash_settable_ctx_params(void * arg0, void * arg1);

c_proto static int siphash_set_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static int siphash_init(void * arg0, const unsigned char * arg1, size_t arg2, const OSSL_PARAM * arg3);

c_proto static int siphash_update(void * arg0, const unsigned char * arg1, size_t arg2);

c_proto static int siphash_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_struct siphash_data_st {
  void * provctx;
  SIPHASH siphash;
  SIPHASH sipcopy;
  unsigned int crounds;
  unsigned int drounds;
};

c_fn static unsigned int crounds(struct siphash_data_st * ctx) {
  return ctx->crounds != 0 ? ctx->crounds : 2;
}

c_fn static unsigned int drounds(struct siphash_data_st * ctx) {
  return ctx->drounds != 0 ? ctx->drounds : 4;
}

c_fn static void * siphash_new(void * provctx) {
  struct siphash_data_st * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/macs/siphash_prov.c", 64);
  if (ctx != ((void *)0))
    ctx->provctx = provctx;
  return ctx;
}

c_fn static void siphash_free(void * vmacctx) {
  CRYPTO_free(vmacctx, "providers/implementations/macs/siphash_prov.c", 72);
}

c_fn static void * siphash_dup(void * vsrc) {
  struct siphash_data_st * ssrc = vsrc;
  struct siphash_data_st * sdst;
  if (!ossl_prov_is_running())
    return ((void *)0);
  sdst = CRYPTO_malloc((sizeof((*sdst))), "providers/implementations/macs/siphash_prov.c", 82);
  if (sdst == ((void *)0))
    return ((void *)0);
  *sdst = *ssrc;
  return sdst;
}

c_fn static size_t siphash_size(void * vmacctx) {
  struct siphash_data_st * ctx = vmacctx;
  return SipHash_hash_size(&ctx->siphash);
}

c_fn static int siphash_setkey(struct siphash_data_st * ctx, const unsigned char * key, size_t keylen) {
  int ret;
  if (keylen != 16)
    return 0;
  ret = SipHash_Init(&ctx->siphash, key, crounds(ctx), drounds(ctx));
  if (ret)
    ctx->sipcopy = ctx->siphash;
  return ret;
}

c_fn static int siphash_init(void * vmacctx, const unsigned char * key, size_t keylen, const OSSL_PARAM * params) {
  struct siphash_data_st * ctx = vmacctx;
  if (!ossl_prov_is_running() || !siphash_set_params(ctx, params))
    return 0;
  if (key == ((void *)0)) {
    ctx->siphash = ctx->sipcopy;
    return 1;
  }
  return siphash_setkey(ctx, key, keylen);
}

c_fn static int siphash_update(void * vmacctx, const unsigned char * data, size_t datalen) {
  struct siphash_data_st * ctx = vmacctx;
  if (datalen == 0)
    return 1;
  SipHash_Update(&ctx->siphash, data, datalen);
  return 1;
}

c_fn static int siphash_final(void * vmacctx, unsigned char * out, size_t * outl, size_t outsize) {
  struct siphash_data_st * ctx = vmacctx;
  size_t hlen = siphash_size(ctx);
  if (!ossl_prov_is_running() || outsize < hlen)
    return 0;
  *outl = hlen;
  return SipHash_Final(&ctx->siphash, out, hlen);
}

c_fn static const OSSL_PARAM * siphash_gettable_ctx_params(void * ctx, void * provctx) {
  return siphash_get_ctx_params_list;
}

c_fn static int siphash_get_ctx_params(void * vmacctx, OSSL_PARAM * params) {
  struct siphash_data_st * ctx = vmacctx;
  struct siphash_get_ctx_params_st p;
  if (ctx == ((void *)0) || !siphash_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.size != ((void *)0) && !OSSL_PARAM_set_size_t(p.size, siphash_size(vmacctx)))
    return 0;
  if (p.c != ((void *)0) && !OSSL_PARAM_set_uint(p.c, crounds(ctx)))
    return 0;
  if (p.d != ((void *)0) && !OSSL_PARAM_set_uint(p.d, drounds(ctx)))
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * siphash_settable_ctx_params(void * ctx, void * provctx) {
  return siphash_set_params_list;
}

c_fn static int siphash_set_params(void * vmacctx, const OSSL_PARAM * params) {
  struct siphash_data_st * ctx = vmacctx;
  struct siphash_set_params_st p;
  size_t size;
  if (ctx == ((void *)0) || !siphash_set_params_decoder(params, &p))
    return 0;
  if (p.size != ((void *)0)) {
    if (!OSSL_PARAM_get_size_t(p.size, &size) || !SipHash_set_hash_size(&ctx->siphash, size) || !SipHash_set_hash_size(&ctx->sipcopy, size))
      return 0;
  }
  if (p.c != ((void *)0) && !OSSL_PARAM_get_uint(p.c, &ctx->crounds))
    return 0;
  if (p.d != ((void *)0) && !OSSL_PARAM_get_uint(p.d, &ctx->drounds))
    return 0;
  if (p.key != ((void *)0))
    if (p.key->data_type != 5 || !siphash_setkey(ctx, p.key->data, p.key->data_size))
      return 0;
  return 1;
}

c_global const OSSL_DISPATCH ossl_siphash_functions[11] = {
  { 1, (void (*)(void))siphash_new }, { 2, (void (*)(void))siphash_dup }, { 3, (void (*)(void))siphash_free }, { 4, (void (*)(void))siphash_init }, { 5, (void (*)(void))siphash_update }, { 6, (void (*)(void))siphash_final }, { 11, (void (*)(void))siphash_gettable_ctx_params }, { 8, (void (*)(void))siphash_get_ctx_params },
  { 12, (void (*)(void))siphash_settable_ctx_params }, { 9, (void (*)(void))siphash_set_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsMacs.SiphashProv
