import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsMacs.Poly1305Prov

open C99

c_tu_begin sourceTU "providers/implementations/macs/poly1305_prov.c"


c_typedef unsigned long size_t;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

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

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_typedef_fn void * OSSL_FUNC_mac_newctx_fn(void *);

c_typedef_fn void * OSSL_FUNC_mac_dupctx_fn(void *);

c_typedef_fn void OSSL_FUNC_mac_freectx_fn(void *);

c_typedef_fn int OSSL_FUNC_mac_init_fn(void *, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_mac_update_fn(void *, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_mac_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_mac_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_mac_settable_ctx_params_fn(void *, void *);

c_typedef_fn int OSSL_FUNC_mac_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_mac_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_global extern const char *const OSSL_MAC_PARAM_key;

c_global extern const char *const OSSL_MAC_PARAM_size;

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_fwd struct poly1305_context;

c_typedef struct poly1305_context POLY1305;

c_typedef void (*poly1305_blocks_f)(void *, const unsigned char *, size_t, unsigned int);

c_typedef void (*poly1305_emit_f)(void *, unsigned char *, const unsigned int *);

c_struct poly1305_context {
  double opaque[24];
  unsigned int nonce[4];
  unsigned char data[16];
  size_t num;
  struct {
    poly1305_blocks_f blocks;
    poly1305_emit_f emit;
  } func;
};

c_proto void Poly1305_Init(POLY1305 * ctx, const unsigned char * key);

c_proto void Poly1305_Update(POLY1305 * ctx, const unsigned char * inp, size_t len);

c_proto void Poly1305_Final(POLY1305 * ctx, unsigned char * mac);

c_proto int ossl_prov_is_running(void);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM poly1305_get_params_list[2] = { { (("size")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct poly1305_get_params_st {
  OSSL_PARAM * size;
};

c_pp "__attribute__((unused))"
c_fn static int poly1305_get_params_decoder(const OSSL_PARAM * p, struct poly1305_get_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_MAC_PARAM_size ? 2294 : -1) {
        default:
          break;
        case 2294:
          goto ossl_mac_param_size;
        }
      if (__builtin_expect(!!(strcmp("size", s + 0) == 0), 1)) {
        ossl_mac_param_size:
        if (__builtin_expect(!!(r->size != ((void *)0)), 0)) {
          (ERR_new(), ERR_set_debug("./providers/implementations/macs/poly1305_prov.inc", 55, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->size = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM poly1305_set_ctx_params_list[2] = { { (("key")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct poly1305_set_ctx_params_st {
  OSSL_PARAM * key;
};

c_pp "__attribute__((unused))"
c_fn static int poly1305_set_ctx_params_decoder(const OSSL_PARAM * p, struct poly1305_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_MAC_PARAM_key ? 1142 : -1) {
        default:
          break;
        case 1142:
          goto ossl_mac_param_key;
        }
      if (__builtin_expect(!!(strcmp("key", s + 0) == 0), 1)) {
        ossl_mac_param_key:
        if (__builtin_expect(!!(r->key != ((void *)0)), 0)) {
          (ERR_new(), ERR_set_debug("./providers/implementations/macs/poly1305_prov.inc", 102, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->key = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_proto static void * poly1305_new(void * arg0);

c_proto static void * poly1305_dup(void * arg0);

c_proto static void poly1305_free(void * arg0);

c_proto static const OSSL_PARAM * poly1305_gettable_params(void * arg0);

c_proto static int poly1305_get_params(OSSL_PARAM * arg0);

c_proto static const OSSL_PARAM * poly1305_settable_ctx_params(void * arg0, void * arg1);

c_proto static int poly1305_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static int poly1305_init(void * arg0, const unsigned char * arg1, size_t arg2, const OSSL_PARAM * arg3);

c_proto static int poly1305_update(void * arg0, const unsigned char * arg1, size_t arg2);

c_proto static int poly1305_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_struct poly1305_data_st {
  void * provctx;
  int updated;
  int key_set;
  POLY1305 poly1305;
};

c_fn static void * poly1305_new(void * provctx) {
  struct poly1305_data_st * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/macs/poly1305_prov.c", 55);
  if (ctx != ((void *)0))
    ctx->provctx = provctx;
  return ctx;
}

c_fn static void poly1305_free(void * vmacctx) {
  CRYPTO_free(vmacctx, "providers/implementations/macs/poly1305_prov.c", 63);
}

c_fn static void * poly1305_dup(void * vsrc) {
  struct poly1305_data_st * src = vsrc;
  struct poly1305_data_st * dst;
  if (!ossl_prov_is_running())
    return ((void *)0);
  dst = CRYPTO_malloc((sizeof((*dst))), "providers/implementations/macs/poly1305_prov.c", 73);
  if (dst == ((void *)0))
    return ((void *)0);
  *dst = *src;
  return dst;
}

c_fn static size_t poly1305_size(void) {
  return 16;
}

c_fn static int poly1305_setkey(struct poly1305_data_st * ctx, const unsigned char * key, size_t keylen) {
  if (key == ((void *)0) || keylen != 32) {
    (ERR_new(), ERR_set_debug("providers/implementations/macs/poly1305_prov.c", 90, __func__), ERR_set_error)((57), (105), ((void *)0));
    return 0;
  }
  Poly1305_Init(&ctx->poly1305, key);
  ctx->updated = 0;
  ctx->key_set = 1;
  return 1;
}

c_fn static int poly1305_init(void * vmacctx, const unsigned char * key, size_t keylen, const OSSL_PARAM * params) {
  struct poly1305_data_st * ctx = vmacctx;
  if (!ossl_prov_is_running() || !poly1305_set_ctx_params(ctx, params))
    return 0;
  if (key != ((void *)0))
    return poly1305_setkey(ctx, key, keylen);
  return ctx->updated == 0;
}

c_fn static int poly1305_update(void * vmacctx, const unsigned char * data, size_t datalen) {
  struct poly1305_data_st * ctx = vmacctx;
  if (!ctx->key_set) {
    (ERR_new(), ERR_set_debug("providers/implementations/macs/poly1305_prov.c", 119, __func__), ERR_set_error)((57), (114), ((void *)0));
    return 0;
  }
  ctx->updated = 1;
  if (datalen == 0)
    return 1;
  Poly1305_Update(&ctx->poly1305, data, datalen);
  return 1;
}

c_fn static int poly1305_final(void * vmacctx, unsigned char * out, size_t * outl, size_t outsize) {
  struct poly1305_data_st * ctx = vmacctx;
  if (!ossl_prov_is_running())
    return 0;
  if (!ctx->key_set) {
    (ERR_new(), ERR_set_debug("providers/implementations/macs/poly1305_prov.c", 139, __func__), ERR_set_error)((57), (114), ((void *)0));
    return 0;
  }
  ctx->updated = 1;
  Poly1305_Final(&ctx->poly1305, out);
  *outl = poly1305_size();
  return 1;
}

c_fn static const OSSL_PARAM * poly1305_gettable_params(void * provctx) {
  return poly1305_get_params_list;
}

c_fn static int poly1305_get_params(OSSL_PARAM * params) {
  struct poly1305_get_params_st p;
  if (!poly1305_get_params_decoder(params, &p))
    return 0;
  if (p.size != ((void *)0) && !OSSL_PARAM_set_size_t(p.size, poly1305_size()))
    return 0;
  return 1;
}

c_fn static const OSSL_PARAM * poly1305_settable_ctx_params(void * ctx, void * provctx) {
  return poly1305_set_ctx_params_list;
}

c_fn static int poly1305_set_ctx_params(void * vmacctx, const OSSL_PARAM * params) {
  struct poly1305_data_st * ctx = vmacctx;
  struct poly1305_set_ctx_params_st p;
  if (ctx == ((void *)0) || !poly1305_set_ctx_params_decoder(params, &p))
    return 0;
  if (p.key != ((void *)0))
    if (p.key->data_type != 5 || !poly1305_setkey(ctx, p.key->data, p.key->data_size))
      return 0;
  return 1;
}

c_global const OSSL_DISPATCH ossl_poly1305_functions[11] = {
  { 1, (void (*)(void))poly1305_new }, { 2, (void (*)(void))poly1305_dup }, { 3, (void (*)(void))poly1305_free }, { 4, (void (*)(void))poly1305_init }, { 5, (void (*)(void))poly1305_update }, { 6, (void (*)(void))poly1305_final }, { 10, (void (*)(void))poly1305_gettable_params }, { 7, (void (*)(void))poly1305_get_params },
  { 12, (void (*)(void))poly1305_settable_ctx_params }, { 9, (void (*)(void))poly1305_set_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsMacs.Poly1305Prov
