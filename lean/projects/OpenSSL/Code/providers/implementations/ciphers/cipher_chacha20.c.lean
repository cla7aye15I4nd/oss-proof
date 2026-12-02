import C99.DSL

set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace OpenSSL.ProvidersImplementationsCiphers.CipherChacha20

open C99

c_tu_begin sourceTU "providers/implementations/ciphers/cipher_chacha20.c"


c_typedef unsigned char __uint8_t;

c_typedef unsigned long __uint64_t;

c_typedef unsigned long __uintmax_t;

c_typedef __uint8_t uint8_t;

c_typedef __uint64_t uint64_t;

c_typedef __uintmax_t uintmax_t;

c_typedef unsigned long size_t;

c_typedef uintmax_t ossl_uintmax_t;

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

c_pp "void * CRYPTO_zalloc(size_t, const char *, int) __attribute__((malloc));"
c_proto void * CRYPTO_zalloc(size_t num, const char * file, int line);

c_proto void * CRYPTO_memdup(const void * str, size_t siz, const char * file, int line);

c_proto void CRYPTO_clear_free(void * ptr, size_t num, const char * file, int line);

c_proto int OSSL_PARAM_is_internal_name(const void * ptr);

c_proto int OSSL_PARAM_get_size_t(const OSSL_PARAM * p, size_t * val);

c_proto int OSSL_PARAM_set_size_t(OSSL_PARAM * p, size_t val);

c_proto int OSSL_PARAM_set_octet_string(OSSL_PARAM * p, const void * val, size_t len);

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

c_global extern const char *const OSSL_CIPHER_PARAM_ivlen;

c_global extern const char *const OSSL_CIPHER_PARAM_keylen;

c_global extern const char *const OSSL_CIPHER_PARAM_updated_iv;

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

c_proto int ossl_cipher_generic_dupctx_tlsmac(PROV_CIPHER_CTX * dst, const PROV_CIPHER_CTX * src);

c_proto int ossl_cipher_generic_einit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto int ossl_cipher_generic_dinit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto int ossl_cipher_generic_stream_update(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto int ossl_cipher_generic_stream_final(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3);

c_proto int ossl_cipher_generic_cipher(void * arg0, unsigned char * arg1, size_t * arg2, size_t arg3, const unsigned char * arg4, size_t arg5);

c_proto const OSSL_PARAM * ossl_cipher_generic_gettable_params(void * arg0);

c_proto int ossl_cipher_generic_get_params(OSSL_PARAM * params, unsigned int md, uint64_t flags, size_t kbits, size_t blkbits, size_t ivbits);

c_proto void ossl_cipher_generic_initkey(void * vctx, size_t kbits, size_t blkbits, size_t ivbits, unsigned int mode, uint64_t flags, const PROV_CIPHER_HW * hw, void * provctx);

c_typedef struct {
  PROV_CIPHER_CTX base;
  union {
    double align;
    ossl_uintmax_t align_int;
    void * align_ptr;
    unsigned int d[8];
  } key;
  unsigned int counter[4];
  unsigned char buf[64];
  unsigned int partial_len;
} PROV_CHACHA20_CTX;

c_struct prov_cipher_hw_chacha20_st {
  PROV_CIPHER_HW base;
  int (*initiv)(PROV_CIPHER_CTX *);
};

c_typedef struct prov_cipher_hw_chacha20_st PROV_CIPHER_HW_CHACHA20;

c_proto const PROV_CIPHER_HW * ossl_prov_cipher_hw_chacha20(size_t keybits);

c_proto int ossl_chacha20_einit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto int ossl_chacha20_dinit(void * arg0, const unsigned char * arg1, size_t arg2, const unsigned char * arg3, size_t arg4, const OSSL_PARAM * arg5);

c_proto void ossl_chacha20_initctx(PROV_CHACHA20_CTX * ctx);

c_proto int ossl_prov_is_running(void);

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM chacha20_get_ctx_params_list[4] = { { (("keylen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("ivlen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("updated-iv")), (5), ((((void *)0))), (0), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct chacha20_get_ctx_params_st {
  OSSL_PARAM * ivlen;
  OSSL_PARAM * keylen;
  OSSL_PARAM * upd_iv;
};

c_pp "__attribute__((unused))"
c_fn static int chacha20_get_ctx_params_decoder(const OSSL_PARAM * p, struct chacha20_get_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CIPHER_PARAM_ivlen ? 3935 : s == OSSL_CIPHER_PARAM_keylen ? 3830 : s == OSSL_CIPHER_PARAM_updated_iv ? 3138 : -1) {
        default:
          break;
        case 3935:
          goto ossl_cipher_param_ivlen;
        case 3830:
          goto ossl_cipher_param_keylen;
        case 3138:
          goto ossl_cipher_param_updated_iv;
        }
      switch (s[0]) {
      default:
        break;
      case 'i':
        if (__builtin_expect(!!(strcmp("vlen", s + 1) == 0), 1)) {
          ossl_cipher_param_ivlen:
          if (__builtin_expect(!!(r->ivlen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_chacha20.inc", 69, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->ivlen = (OSSL_PARAM *)p;
        }
      break;
      case 'k':
        if (__builtin_expect(!!(strcmp("eylen", s + 1) == 0), 1)) {
          ossl_cipher_param_keylen:
          if (__builtin_expect(!!(r->keylen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_chacha20.inc", 81, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->keylen = (OSSL_PARAM *)p;
        }
      break;
      case 'u':
        if (__builtin_expect(!!(strcmp("pdated-iv", s + 1) == 0), 1)) {
          ossl_cipher_param_updated_iv:
          if (__builtin_expect(!!(r->upd_iv != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_chacha20.inc", 93, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->upd_iv = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_pp "__attribute__((unused))"
c_global static const OSSL_PARAM chacha20_set_ctx_params_list[3] = { { (("keylen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { (("ivlen")), (2), ((((void *)0))), ((sizeof(size_t))), ((size_t)-1) }, { ((void *)0), 0, ((void *)0), 0, 0 } };

c_struct chacha20_set_ctx_params_st {
  OSSL_PARAM * ivlen;
  OSSL_PARAM * keylen;
};

c_pp "__attribute__((unused))"
c_fn static int chacha20_set_ctx_params_decoder(const OSSL_PARAM * p, struct chacha20_set_ctx_params_st * r) {
  const char * s;
  memset(r, 0, (sizeof((*r))));
  if (p != ((void *)0))
    for (; (s = p->key) != ((void *)0); p++) {
      if (OSSL_PARAM_is_internal_name(s))
        switch (s == OSSL_CIPHER_PARAM_ivlen ? 3935 : s == OSSL_CIPHER_PARAM_keylen ? 3830 : -1) {
        default:
          break;
        case 3935:
          goto ossl_cipher_param_ivlen;
        case 3830:
          goto ossl_cipher_param_keylen;
        }
      switch (s[0]) {
      default:
        break;
      case 'i':
        if (__builtin_expect(!!(strcmp("vlen", s + 1) == 0), 1)) {
          ossl_cipher_param_ivlen:
          if (__builtin_expect(!!(r->ivlen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_chacha20.inc", 150, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->ivlen = (OSSL_PARAM *)p;
        }
      break;
      case 'k':
        if (__builtin_expect(!!(strcmp("eylen", s + 1) == 0), 1)) {
          ossl_cipher_param_keylen:
          if (__builtin_expect(!!(r->keylen != ((void *)0)), 0)) {
            (ERR_new(), ERR_set_debug("./providers/implementations/ciphers/cipher_chacha20.inc", 162, __func__), ERR_set_error)(57, 252, "param %s is repeated", s);
            return 0;
          }
          r->keylen = (OSSL_PARAM *)p;
        }
      }
    }
  return 1;
}

c_proto static void * chacha20_newctx(void * arg0);

c_proto static void chacha20_freectx(void * arg0);

c_proto static void * chacha20_dupctx(void * arg0);

c_proto static int chacha20_get_params(OSSL_PARAM * arg0);

c_proto static int chacha20_get_ctx_params(void * arg0, OSSL_PARAM * arg1);

c_proto static int chacha20_set_ctx_params(void * arg0, const OSSL_PARAM * arg1);

c_proto static const OSSL_PARAM * chacha20_gettable_ctx_params(void * arg0, void * arg1);

c_proto static const OSSL_PARAM * chacha20_settable_ctx_params(void * arg0, void * arg1);

c_fn void ossl_chacha20_initctx(PROV_CHACHA20_CTX * ctx) {
  ossl_cipher_generic_initkey(ctx, (32) * 8, (1) * 8, (16) * 8, (0), (2), ossl_prov_cipher_hw_chacha20((32) * 8), ((void *)0));
}

c_fn static void * chacha20_newctx(void * provctx) {
  PROV_CHACHA20_CTX * ctx;
  if (!ossl_prov_is_running())
    return ((void *)0);
  ctx = CRYPTO_zalloc((sizeof((*ctx))), "providers/implementations/ciphers/cipher_chacha20.c", 62);
  if (ctx != ((void *)0))
    ossl_chacha20_initctx(ctx);
  return ctx;
}

c_fn static void chacha20_freectx(void * vctx) {
  PROV_CHACHA20_CTX * ctx = (PROV_CHACHA20_CTX *)vctx;
  if (ctx != ((void *)0)) {
    ossl_cipher_generic_reset_ctx((PROV_CIPHER_CTX *)vctx);
    CRYPTO_clear_free(ctx, (sizeof((*ctx))), "providers/implementations/ciphers/cipher_chacha20.c", 74);
  }
}

c_fn static void * chacha20_dupctx(void * vctx) {
  PROV_CHACHA20_CTX * ctx = (PROV_CHACHA20_CTX *)vctx;
  PROV_CHACHA20_CTX * dupctx = ((void *)0);
  if (ctx == ((void *)0))
    return ((void *)0);
  dupctx = CRYPTO_memdup((ctx), (sizeof((*dupctx))), "providers/implementations/ciphers/cipher_chacha20.c", 86);
  if (dupctx != ((void *)0) && !ossl_cipher_generic_dupctx_tlsmac(&dupctx->base, &ctx->base)) {
    CRYPTO_clear_free(dupctx, (sizeof((*dupctx))), "providers/implementations/ciphers/cipher_chacha20.c", 89);
    return ((void *)0);
  }
  return dupctx;
}

c_fn static int chacha20_get_params(OSSL_PARAM * params) {
  return ossl_cipher_generic_get_params(params, (0), (2), (32) * 8, (1) * 8, (16) * 8);
}

c_fn static int chacha20_get_ctx_params(void * vctx, OSSL_PARAM * params) {
  PROV_CHACHA20_CTX * ctx = (PROV_CHACHA20_CTX *)vctx;
  unsigned char ivbuf[16];
  struct chacha20_get_ctx_params_st p;
  if (ctx == ((void *)0) || !chacha20_get_ctx_params_decoder(params, &p))
    return 0;
  if (p.ivlen != ((void *)0) && !OSSL_PARAM_set_size_t(p.ivlen, (16))) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20.c", 114, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.keylen != ((void *)0) && !OSSL_PARAM_set_size_t(p.keylen, (32))) {
    (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20.c", 119, __func__), ERR_set_error)((57), (104), ((void *)0));
    return 0;
  }
  if (p.upd_iv != ((void *)0)) {
    do {
      (ivbuf)[3] = (unsigned char)((ctx->counter[0]) >> 24);
      (ivbuf)[2] = (unsigned char)((ctx->counter[0]) >> 16);
      (ivbuf)[1] = (unsigned char)((ctx->counter[0]) >> 8);
      (ivbuf)[0] = (unsigned char)(ctx->counter[0]);
    } while (0);
    do {
      (ivbuf + 4)[3] = (unsigned char)((ctx->counter[1]) >> 24);
      (ivbuf + 4)[2] = (unsigned char)((ctx->counter[1]) >> 16);
      (ivbuf + 4)[1] = (unsigned char)((ctx->counter[1]) >> 8);
      (ivbuf + 4)[0] = (unsigned char)(ctx->counter[1]);
    } while (0);
    do {
      (ivbuf + 8)[3] = (unsigned char)((ctx->counter[2]) >> 24);
      (ivbuf + 8)[2] = (unsigned char)((ctx->counter[2]) >> 16);
      (ivbuf + 8)[1] = (unsigned char)((ctx->counter[2]) >> 8);
      (ivbuf + 8)[0] = (unsigned char)(ctx->counter[2]);
    } while (0);
    do {
      (ivbuf + 12)[3] = (unsigned char)((ctx->counter[3]) >> 24);
      (ivbuf + 12)[2] = (unsigned char)((ctx->counter[3]) >> 16);
      (ivbuf + 12)[1] = (unsigned char)((ctx->counter[3]) >> 8);
      (ivbuf + 12)[0] = (unsigned char)(ctx->counter[3]);
    } while (0);
    if (!OSSL_PARAM_set_octet_string(p.upd_iv, ivbuf, (16))) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20.c", 129, __func__), ERR_set_error)((57), (104), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_fn static const OSSL_PARAM * chacha20_gettable_ctx_params(void * cctx, void * provctx) {
  return chacha20_get_ctx_params_list;
}

c_fn static int chacha20_set_ctx_params(void * vctx, const OSSL_PARAM * params) {
  PROV_CHACHA20_CTX * ctx = (PROV_CHACHA20_CTX *)vctx;
  struct chacha20_set_ctx_params_st p;
  size_t len;
  if (ctx == ((void *)0) || !chacha20_set_ctx_params_decoder(params, &p))
    return 0;
  if (p.keylen != ((void *)0)) {
    if (!OSSL_PARAM_get_size_t(p.keylen, &len)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20.c", 153, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (len != (32)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20.c", 157, __func__), ERR_set_error)((57), (105), ((void *)0));
      return 0;
    }
  }
  if (p.ivlen != ((void *)0)) {
    if (!OSSL_PARAM_get_size_t(p.ivlen, &len)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20.c", 164, __func__), ERR_set_error)((57), (103), ((void *)0));
      return 0;
    }
    if (len != (16)) {
      (ERR_new(), ERR_set_debug("providers/implementations/ciphers/cipher_chacha20.c", 168, __func__), ERR_set_error)((57), (109), ((void *)0));
      return 0;
    }
  }
  return 1;
}

c_fn static const OSSL_PARAM * chacha20_settable_ctx_params(void * cctx, void * provctx) {
  return chacha20_set_ctx_params_list;
}

c_fn int ossl_chacha20_einit(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  int ret;
  ret = ossl_cipher_generic_einit(vctx, key, keylen, iv, ivlen, ((void *)0));
  if (ret && iv != ((void *)0)) {
    PROV_CIPHER_CTX * ctx = (PROV_CIPHER_CTX *)vctx;
    PROV_CIPHER_HW_CHACHA20 * hw = (PROV_CIPHER_HW_CHACHA20 *)ctx->hw;
    hw->initiv(ctx);
  }
  if (ret && !chacha20_set_ctx_params(vctx, params))
    ret = 0;
  return ret;
}

c_fn int ossl_chacha20_dinit(void * vctx, const unsigned char * key, size_t keylen, const unsigned char * iv, size_t ivlen, const OSSL_PARAM * params) {
  int ret;
  ret = ossl_cipher_generic_dinit(vctx, key, keylen, iv, ivlen, ((void *)0));
  if (ret && iv != ((void *)0)) {
    PROV_CIPHER_CTX * ctx = (PROV_CIPHER_CTX *)vctx;
    PROV_CIPHER_HW_CHACHA20 * hw = (PROV_CIPHER_HW_CHACHA20 *)ctx->hw;
    hw->initiv(ctx);
  }
  if (ret && !chacha20_set_ctx_params(vctx, params))
    ret = 0;
  return ret;
}

c_global const OSSL_DISPATCH ossl_chacha20_functions[15] = {
  { 1, (void (*)(void))chacha20_newctx }, { 7, (void (*)(void))chacha20_freectx }, { 8, (void (*)(void))chacha20_dupctx }, { 2, (void (*)(void))ossl_chacha20_einit }, { 3, (void (*)(void))ossl_chacha20_dinit }, { 4, (void (*)(void))ossl_cipher_generic_stream_update }, { 5, (void (*)(void))ossl_cipher_generic_stream_final }, { 6, (void (*)(void))ossl_cipher_generic_cipher },
  { 9, (void (*)(void))chacha20_get_params }, { 12, (void (*)(void))ossl_cipher_generic_gettable_params }, { 10, (void (*)(void))chacha20_get_ctx_params }, { 13, (void (*)(void))chacha20_gettable_ctx_params }, { 11, (void (*)(void))chacha20_set_ctx_params }, { 14, (void (*)(void))chacha20_settable_ctx_params }, { 0, ((void *)0) }
};

c_tu_end sourceTU

end OpenSSL.ProvidersImplementationsCiphers.CipherChacha20
