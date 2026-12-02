import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherSm4Xts

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_sm4_xts.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned int __uint32_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned long __uintmax_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint32_t uint32_t;

c_typedef __uint64_t uint64_t;

c_typedef __uintmax_t uintmax_t;

c_typedef unsigned long size_t;

c_typedef uintmax_t ossl_uintmax_t;

c_struct SM4_KEY_st {
  uint32_t rk[32];
};

c_typedef struct SM4_KEY_st SM4_KEY;

c_fwd struct ossl_lib_ctx_st;

c_typedef struct ossl_lib_ctx_st OSSL_LIB_CTX;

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

c_proto int OPENSSL_strcasecmp(const char * s1, const char * s2);

c_pp "void * CRYPTO_malloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_malloc(size_t num, const char * file, int line);

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_utf8_string_ptr(const OSSL_PARAM * p, const char * * val);

c_typedef_fn void * OSSL_FUNC_cipher_newctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_encrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_decrypt_init_fn(void *, const unsigned char *, size_t, const unsigned char *, size_t, const OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_update_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_final_fn(void *, unsigned char *, size_t *, size_t);

c_typedef_fn int OSSL_FUNC_cipher_cipher_fn(void *, unsigned char *, size_t *, size_t, const unsigned char *, size_t);

c_typedef_fn void OSSL_FUNC_cipher_freectx_fn(void *);

c_typedef_fn void * OSSL_FUNC_cipher_dupctx_fn(void *);

c_typedef_fn int OSSL_FUNC_cipher_get_params_fn(OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_get_ctx_params_fn(void *, OSSL_PARAM *);

c_typedef_fn int OSSL_FUNC_cipher_set_ctx_params_fn(void *, const OSSL_PARAM *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_params_fn(void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_settable_ctx_params_fn(void *, void *);

c_typedef_fn const OSSL_PARAM * OSSL_FUNC_cipher_gettable_ctx_params_fn(void *, void *);

c_global extern const char *const OSSL_CIPHER_PARAM_xts_standard;

c_pp "extern void * memset(void *, int, size_t) __attribute__((nothrow, nonnull(1)));"
c_proto extern void * memset(void * __s, int __c, size_t __n);

c_pp "extern int strcmp(const char *, const char *) __attribute__((nothrow, pure, nonnull(1, 2)));"
c_proto extern int strcmp(const char * __s1, const char * __s2);

c_proto void ERR_new(void);

c_proto void ERR_set_debug(const char * file, int line, const char * func);

c_proto void ERR_set_error(int lib, int reason, const char * fmt, ...);

c_typedef void (*block128_f)(const unsigned char *, unsigned char *, const void *);

c_typedef void (*cbc128_f)(const unsigned char *, unsigned char *, size_t, const void *, unsigned char *, int);

c_typedef void (*ecb128_f)(const unsigned char *, unsigned char *, size_t, const void *, int);

c_typedef void (*ctr128_f)(const unsigned char *, unsigned char *, size_t, const void *, const unsigned char *);

c_fwd struct xts128_context;

c_typedef struct xts128_context XTS128_CONTEXT;

c_proto int CRYPTO_xts128_encrypt(const XTS128_CONTEXT * ctx, const unsigned char * iv, const unsigned char * inp, unsigned char * out, size_t len, int enc);

c_struct xts128_context {
  void * key1;
  void * key2;
  block128_f block1;
  block128_f block2;
};

c_proto int ossl_crypto_xts128gb_encrypt(const XTS128_CONTEXT * ctx, const unsigned char * iv, const unsigned char * inp, unsigned char * out, size_t len, int enc);

c_fwd struct prov_cipher_hw_st;

c_typedef struct prov_cipher_hw_st PROV_CIPHER_HW;

c_fwd struct prov_cipher_ctx_st;

c_typedef struct prov_cipher_ctx_st PROV_CIPHER_CTX;

c_typedef_fn int PROV_CIPHER_HW_FN(PROV_CIPHER_CTX *, unsigned char *, const unsigned char *, size_t);

c_struct prov_cipher_ctx_st {
  unsigned char oiv[16];
  unsigned char buf[16];
  unsigned char iv[16];
  block128_f block;
  union {
    cbc128_f cbc;
    ctr128_f ctr;
    ecb128_f ecb;
  } stream;
  unsigned int mode;
  size_t keylen;
  size_t ivlen;
  size_t blocksize;
  size_t bufsz;
  unsigned int cts_mode;
  unsigned int pad : 1;
  unsigned int enc : 1;
  unsigned int iv_set : 1;
  unsigned int key_set : 1;
  unsigned int updated : 1;
  unsigned int variable_keylength : 1;
  unsigned int inverse_cipher : 1;
  unsigned int use_bits : 1;
  unsigned int tlsversion;
  unsigned char * tlsmac;
  int alloced;
  size_t tlsmacsize;
  int removetlspad;
  size_t removetlsfixed;
  unsigned int num;
  const PROV_CIPHER_HW * hw;
  const void * ks;
  OSSL_LIB_CTX * libctx;
};

c_struct prov_cipher_hw_st {
  int (*init)(PROV_CIPHER_CTX *, const uint8_t *, size_t);
  PROV_CIPHER_HW_FN * cipher;
  void (*copyctx)(PROV_CIPHER_CTX *, const PROV_CIPHER_CTX *);
};

c_proto void ossl_cipher_generic_reset_ctx(PROV_CIPHER_CTX * ctx);

c_proto int ossl_cipher_generic_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto const OSSL_PARAM * ossl_cipher_generic_gettable_params(void * arg0);

c_proto const OSSL_PARAM * ossl_cipher_generic_gettable_ctx_params(void * arg0, void * arg1);

c_proto int ossl_cipher_generic_get_params(OSSL_PARAM * params, unsigned int md, uint64_t flags, size_t kbits, size_t blkbits, size_t ivbits);

c_proto void ossl_cipher_generic_initkey(void * vctx, size_t kbits, size_t blkbits, size_t ivbits, unsigned int mode, uint64_t flags, const PROV_CIPHER_HW * hw, void * provctx);

c_proto int ossl_cipher_generic_initiv(PROV_CIPHER_CTX * ctx, const unsigned char * iv, size_t ivlen);

c_typedef void (*OSSL_xts_stream_fn)(const unsigned char *, unsigned char *, size_t, const SM4_KEY *, const SM4_KEY *, const unsigned char *, const int);

c_struct prov_sm4_xts_ctx_st {
  PROV_CIPHER_CTX base;
  union {
    double align;
    ossl_uintmax_t align_int;
    void * align_ptr;
    SM4_KEY ks;
  } ks1;
  union {
    double align;
    ossl_uintmax_t align_int;
    void * align_ptr;
    SM4_KEY ks;
  } ks2;
  int xts_standard;
  XTS128_CONTEXT xts;
  OSSL_xts_stream_fn stream_gb;
  OSSL_xts_stream_fn stream;
};

c_typedef struct prov_sm4_xts_ctx_st PROV_SM4_XTS_CTX;

c_proto const PROV_CIPHER_HW * ossl_prov_cipher_hw_sm4_xts(size_t keybits);

c_proto int ossl_prov_is_running(void);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM sm4_xts_set_ctx_params_list[2] = { { (("xts_standard")), (4), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct sm4_xts_set_ctx_params_st {
  OSSL_PARAM * std;
};

c_pp "__attribute__((unused))"
c_fn static int sm4_xts_set_ctx_params_decoder(const OSSL_PARAM * p, struct sm4_xts_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CIPHER_PARAM_xts_standard ? 2598 : -1) {
        default:
          break;
        case 2598:
          goto ossl_cipher_param_xts_standard;
        }
      if (__builtin_expect(!!(strcmp("xts_standard", s + 0) == 0), 1)) {
        ossl_cipher_param_xts_standard:
        if (__builtin_expect(!!(r->std != ((void *)0)), 0)) {
          (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_sm4_xts.inc", 55, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
          return 0;
        }
        r->std = (OSSL_PARAM *)p;
      }
    }
  return 1;
}

c_proto static int sm4_xts_einit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto static int sm4_xts_dinit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto static int sm4_xts_stream_update(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto static int sm4_xts_stream_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto static int sm4_xts_cipher(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto static void sm4_xts_freectx(void * arg0);

c_proto static void * sm4_xts_dupctx(void * arg0);

c_proto static int sm4_xts_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * sm4_xts_settable_ctx_params(void * arg0, void * arg1);

c_fn static int sm4_xts_init(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params, int enc) {
  PROV_SM4_XTS_CTX * xctx = (PROV_SM4_XTS_CTX *)vctx;
  PROV_CIPHER_CTX * ctx = &xctx->base;
  if (!ossl_prov_is_running())
    return 0;
  ctx->enc = enc;
  if (iv != ((void *)0)) {
    if (!ossl_cipher_generic_initiv(vctx, iv, ivlen))
      return 0;
  }
  if (key != ((void *)0)) {
    if (keylen != ctx->keylen) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_sm4_xts.c", 54, __func__), ERR_set_error)((57), (105), ((void *)0));
      return 0;
    }
    if (!ctx->hw->init(ctx, key, keylen))
      return 0;
  }
  return sm4_xts_set_ctx_params(xctx, params);
}

c_fn static int sm4_xts_einit(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  return sm4_xts_init(vctx, key, keylen, iv, ivlen, params, 1);
}

c_fn static int sm4_xts_dinit(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  return sm4_xts_init(vctx, key, keylen, iv, ivlen, params, 0);
}

c_fn static void * sm4_xts_newctx(void * provctx, unsigned int mode, uint64_t flags, size_t kbits, size_t blkbits, size_t ivbits) {
  PROV_SM4_XTS_CTX * ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_sm4_xts.c", 80);
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_initkey(&ctx->base, kbits, blkbits, ivbits, mode, flags, ossl_prov_cipher_hw_sm4_xts(kbits), ((void *)0));
  }
  return ctx;
}

c_fn static void sm4_xts_freectx(void * vctx) {
  PROV_SM4_XTS_CTX * ctx = (PROV_SM4_XTS_CTX *)vctx;
  ossl_cipher_generic_reset_ctx((PROV_CIPHER_CTX *)vctx);
  CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/ciphers/cipher_sm4_xts.c", 95);
}

c_fn static void * sm4_xts_dupctx(void * vctx) {
  PROV_SM4_XTS_CTX * in = (PROV_SM4_XTS_CTX *)vctx;
  PROV_SM4_XTS_CTX * ret = ((void *)0);
  if (!ossl_prov_is_running())
    return ((void *)0);
  if (in->xts.key1 != ((void *)0)) {
    if (in->xts.key1 != &in->ks1)
      return ((void *)0);
  }
  if (in->xts.key2 != ((void *)0)) {
    if (in->xts.key2 != &in->ks2)
      return ((void *)0);
  }
  ret = CRYPTO_malloc((sizeof((*ret))), "providers/implementations/ciphers/cipher_sm4_xts.c", 114);
  if (ret == ((void *)0))
    return ((void *)0);
  in->base.hw->copyctx(&ret->base, &in->base);
  return ret;
}

c_fn static int sm4_xts_cipher(void * vctx, unsigned char * out, size_t * outl, size_t outsize, const unsigned char * in, size_t inl) {
  PROV_SM4_XTS_CTX * ctx = (PROV_SM4_XTS_CTX *)vctx;
  if (!ossl_prov_is_running() || ctx->xts.key1 == ((void *)0) || ctx->xts.key2 == ((void *)0) || !ctx->base.iv_set || out == ((void *)0) || in == ((void *)0) || inl < 16)
    return 0;
  if (inl > (1 << 20) * 16) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_sm4_xts.c", 142, __func__), ERR_set_error)((57), (148), ((void *)0));
    return 0;
  }
  if (ctx->xts_standard) {
    if (ctx->stream != ((void *)0))
      (*ctx->stream)(in, out, inl, ctx->xts.key1, ctx->xts.key2, ctx->base.iv, ctx->base.enc);
    else
      if (CRYPTO_xts128_encrypt(&ctx->xts, ctx->base.iv, in, out, inl, ctx->base.enc))
        return 0;
  } else {
    if (ctx->stream_gb != ((void *)0))
      (*ctx->stream_gb)(in, out, inl, ctx->xts.key1, ctx->xts.key2, ctx->base.iv, ctx->base.enc);
    else
      if (ossl_crypto_xts128gb_encrypt(&ctx->xts, ctx->base.iv, in, out, inl, ctx->base.enc))
        return 0;
  }
  *outl = inl;
  return 1;
}

c_fn static int sm4_xts_stream_update(void * vctx, unsigned char * out, size_t * outl, size_t outsize, const unsigned char * in, size_t inl) {
  PROV_SM4_XTS_CTX * ctx = (PROV_SM4_XTS_CTX *)vctx;
  if (outsize < inl) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_sm4_xts.c", 171, __func__), ERR_set_error)((57), (106), ((void *)0));
    return 0;
  }
  if (!sm4_xts_cipher(ctx, out, outl, outsize, in, inl)) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_sm4_xts.c", 176, __func__), ERR_set_error)((57), (102), ((void *)0));
    return 0;
  }
  return 1;
}

c_fn static int sm4_xts_stream_final(void * vctx, unsigned char * out, size_t * outl, size_t outsize) {
  if (!ossl_prov_is_running())
    return 0;
  *outl = 0;
  return 1;
}

c_fn static const OSSL_PARAM * sm4_xts_settable_ctx_params(void * cctx, void * provctx) {
  return sm4_xts_set_ctx_params_list;
}

c_fn static int sm4_xts_set_ctx_params(void * vxctx, const OSSL_PARAM * params) {
  PROV_SM4_XTS_CTX * xctx = (PROV_SM4_XTS_CTX *)vxctx;
  struct sm4_xts_set_ctx_params_st p;
  if (xctx == ((void *)0) || !sm4_xts_set_ctx_params_decoder(params, &p))
    return 0;
  if (p.std != ((void *)0)) {
    const char * xts_standard = ((void *)0);
    if (p.std->data_type != 4)
      return 0;
    if (!OSSL_PARAM_get_utf8_string_ptr(p.std, &xts_standard)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_sm4_xts.c", 220, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (OPENSSL_strcasecmp(xts_standard, "GB") == 0) {
      xctx->xts_standard = 0;
    } else
      if (OPENSSL_strcasecmp(xts_standard, "IEEE") == 0) {
        xctx->xts_standard = 1;
      } else {
        (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_sm4_xts.c", 228, __func__), ERR_set_error)((57), (104), ((void *)0));
        return 0;
      }
  }
  return 1;
}

c_proto static int sm4_128_xts_get_params(OSSL_PARAM * arg0);

c_fn static int sm4_128_xts_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, 65537, 2, 2 * 128, 8, 128);
}

c_proto static void * sm4_128_xts_newctx(void * arg0);

c_fn static void * sm4_128_xts_newctx(void * provctx) {
  return sm4_xts_newctx(provctx, 65537, 2, 2 * 128, 8, 128);
}

c_global const OSSL_DISPATCH ossl_sm4128xts_functions[15] = {
  { 1, (void (*)(void))sm4_128_xts_newctx }, { 2, (void (*)(void))sm4_xts_einit }, { 3, (void (*)(void))sm4_xts_dinit }, { 4, (void (*)(void))sm4_xts_stream_update }, { 5, (void (*)(void))sm4_xts_stream_final }, { 6, (void (*)(void))sm4_xts_cipher }, { 7, (void (*)(void))sm4_xts_freectx }, { 8, (void (*)(void))sm4_xts_dupctx },
  { 9, (void (*)(void))sm4_128_xts_get_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 10, (void (*)(void))ossl_cipher_generic_get_ctx_params }, { 13, (void (*)(void))ossl_cipher_generic_gettable_ctx_params }, { 11, (void (*)(void))sm4_xts_set_ctx_params }, { 14, (void (*)(void))sm4_xts_settable_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherSm4Xts
